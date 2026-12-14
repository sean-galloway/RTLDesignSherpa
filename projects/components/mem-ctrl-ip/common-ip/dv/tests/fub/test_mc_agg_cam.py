# SPDX-License-Identifier: MIT
# SPDX-FileCopyrightText: 2026 sean galloway
"""
FUB test: the aggregation CAM (memory-controllers MC-044, common-ip/docs/mc_agg_cam.md)
-- mc_agg_cam under mc_agg_wr and mc_agg_rd, through dv/rtl/mc_agg_tb_top.sv.

The CAM gathers consecutive same-id sub-burst AXI transactions to one DRAM burst
into one downstream transaction: writes merge by byte (strobes ORed, the later
member's bytes win) and the downstream B is repeated once per member; reads
become one AR whose member-boundary mask (m_ar_mlast) the record store turns
into an RLAST per member (the bench top models that return contract).

Bench: AXI4 master BFMs on the host side (s_axi_*), AXI4 slave BFMs with a
memory model on the memory side (m_axi_*). A Python byte image mirrors every
write by the AXI lane rules; every read byte is checked against it.

Phases (each level scales the counts):
  1. gather: per id, back-to-back one-beat writes, then reads, walking
     consecutive beats of consecutive bursts, several ids at once, backlog
     held -- the traffic the CAM exists for. Merges must happen (both sides).
  2. mixed: random ids, full-width and single-beat narrow transfers, random
     lengths and offsets (sub-burst, whole-burst and multi-burst), random
     backlog -- correctness under everything the CAM must pass through.
  3. idle evict (back-to-back cells): a lone sub-burst write, the age at 63
     and the backlog held, must leave within AGG.idle + 3 cycles of its AW,
     for AGG.idle = 1, 2 and 4.
  4. off: AGG.enable = 0 -- no merge may happen; data still correct.
Checks: every read byte; one B per AW and one RLAST per AR (the BFMs complete
each transaction exactly once, a missing or extra response times out or
mis-frames); merge counts.

Production changes that fail it: merging across ids (wrong data / B order),
dropping the close rule (a same-id write overtaken: stale bytes read back),
first-writer-wins strobe merge (stale bytes), a B repeated one time too few
(the BFM times out), an RLAST mask bit at the wrong beat (mis-framed reads).

Cells: AXI_BEATS_PER_BURST 2 and 4, depth 2 and 4, timing backtoback and
gaxi_realistic. Levels: gate / func / full (TEST_LEVEL).
"""
import os
import random

import pytest
import cocotb
from cocotb.triggers import FallingEdge, ReadOnly

from TBClasses.shared.tbbase import TBBase
from TBClasses.shared.utilities import get_paths, sim_build_path
from TBClasses.shared.filelist_utils import get_sources_from_filelist
from TBClasses.amba.amba_random_configs import GAXI_RANDOMIZER_CONFIGS

from CocoTBFramework.components.axi4.axi4_factories import (
    create_axi4_master_rd, create_axi4_master_wr,
    create_axi4_slave_rd, create_axi4_slave_wr)
from CocoTBFramework.components.shared.memory_model import MemoryModel
from CocoTBFramework.components.shared.axi_burst import beat_addr, beat_lanes
from CocoTBFramework.components.shared.flex_randomizer import FlexRandomizer

_FILELIST = "projects/components/mem-ctrl-ip/common-ip/dv/filelists/mc_agg_fub.f"

IW = 4
AW = 32
DW = 64
SW = DW // 8
FULL = SW.bit_length() - 1
MEM_BYTES = 1 << 14
INCR = 1
WINDOW_RUN = 8                  # gather: beats per stream in flight at once
LEVEL = {"gate": dict(streams=4, run=8, mixed=60),
         "func": dict(streams=8, run=16, mixed=300),
         "full": dict(streams=16, run=32, mixed=1200)}


class AggTB(TBBase):
    """Host masters and memory slaves around the aggregation CAM."""

    def __init__(self, dut):
        super().__init__(dut)
        self.beats = int(os.environ.get("AGG_BEATS", "2"))
        self.burst_bytes = self.beats * SW
        self.profile = os.environ.get("AGG_PROFILE", "backtoback")
        self.image = bytearray(MEM_BYTES)
        self.wr_merges = 0
        self.rd_merges = 0
        self.down_aw = 0
        self.down_ar = 0
        self.cyc = 0
        self.t_up_aw = []                # cycle of each host AW handshake
        self.t_dn_aw = []                # cycle of each downstream AW handshake

    async def setup_clocks_and_reset(self):
        d = self.dut
        d.cfg_enable.value = 1
        d.cfg_age.value = 16
        d.cfg_idle.value = 2           # AGG.idle reset
        d.wr_backlog.value = 1
        d.rd_backlog.value = 1
        await self.start_clock("aclk", 10, "ns")
        await self.assert_reset()
        self._create_bfms()
        await self.wait_clocks("aclk", 5)
        await self.deassert_reset()
        await self.wait_clocks("aclk", 2)
        cocotb.start_soon(self._monitor())

    async def assert_reset(self):
        self.dut.aresetn.value = 0

    async def deassert_reset(self):
        self.dut.aresetn.value = 1

    def _create_bfms(self):
        kw = dict(data_width=DW, id_width=IW, addr_width=AW, user_width=1, multi_sig=True)
        self.mem = MemoryModel(num_lines=MEM_BYTES // SW, bytes_per_line=SW, log=self.log)
        self.mwr = create_axi4_master_wr(self.dut, self.dut.aclk, prefix="s_axi_", log=self.log,
                                         ifc_name="host_wr", pipelined=True, **kw)
        self.mrd = create_axi4_master_rd(self.dut, self.dut.aclk, prefix="s_axi_", log=self.log,
                                         ifc_name="host_rd", **kw)
        self.swr = create_axi4_slave_wr(self.dut, self.dut.aclk, prefix="m_axi_", log=self.log,
                                        ifc_name="mem_wr", memory_model=self.mem, **kw)
        self.srd = create_axi4_slave_rd(self.dut, self.dut.aclk, prefix="m_axi_", log=self.log,
                                        ifc_name="mem_rd", memory_model=self.mem, **kw)
        cfg = GAXI_RANDOMIZER_CONFIGS[self.profile]
        for bfm, chans, role in ((self.mwr, ("AW", "W"), "master"), (self.mrd, ("AR",), "master"),
                                 (self.swr, ("AW", "W"), "slave"), (self.srd, ("AR",), "slave"),
                                 (self.swr, ("B",), "master"), (self.srd, ("R",), "master"),
                                 (self.mwr, ("B",), "slave"), (self.mrd, ("R",), "slave")):
            for ch in chans:
                comp = bfm.get(ch)
                if comp is not None and hasattr(comp, "randomizer"):
                    comp.randomizer = FlexRandomizer(cfg[role])

    # Sampled mid-cycle: the BFMs drive after the rising edge, so a read just
    # after it sees a mix of this cycle's and last cycle's handshake signals.
    async def _monitor(self):
        d = self.dut
        while True:
            await FallingEdge(d.aclk)
            await ReadOnly()
            if int(d.aresetn.value) == 0:
                continue
            self.cyc += 1
            if int(d.s_axi_awvalid.value) & int(d.s_axi_awready.value):
                self.t_up_aw.append(self.cyc)
            if int(d.m_axi_awvalid.value) & int(d.m_axi_awready.value):
                self.t_dn_aw.append(self.cyc)
            self.wr_merges += int(d.dbg_wr_merge.value)
            self.rd_merges += int(d.dbg_rd_merge.value)
            self.down_aw += int(d.m_axi_awvalid.value) & int(d.m_axi_awready.value)
            self.down_ar += int(d.m_axi_arvalid.value) & int(d.m_axi_arready.value)

    # ---- transactions ----
    def _beats(self, addr, length, size):
        for i in range(length + 1):
            strb, lane = beat_lanes(addr, i, size, INCR, length, SW)
            a = beat_addr(addr, i, size, INCR, length)
            yield i, strb, lane, a - (a % SW)

    async def write(self, rng, addr, length, size, txn_id):
        nb = 1 << size
        data = [rng.getrandbits(8 * min(nb, SW)) for _ in range(length + 1)]
        # the image is updated in issue order, the AXI order the CAM must keep
        for i, strb, lane, word in self._beats(addr, length, size):
            value = data[i] << (8 * lane) if nb < SW else data[i]
            for b in range(SW):
                if (strb >> b) & 1:
                    self.image[word + b] = (value >> (8 * b)) & 0xFF
        await self.mwr["interface"].write_transaction(
            addr, data, burst_len=length + 1, id=txn_id, size=size, burst_type=INCR)

    async def read_check(self, addr, length, size, txn_id, expect=None):
        exp = expect if expect is not None else bytes(self.image)
        got = await self.mrd["interface"].read_transaction(
            addr, burst_len=length + 1, id=txn_id, size=size, burst_type=INCR)
        bad = 0
        for i, strb, _lane, word in self._beats(addr, length, size):
            for b in range(SW):
                if (strb >> b) & 1 and ((got[i] >> (8 * b)) & 0xFF) != exp[word + b]:
                    bad += 1
                    if bad <= 4:
                        self.log.error(f"read 0x{addr:x} len {length} size {size} id {txn_id}: "
                                       f"beat {i} byte {b} got 0x{(got[i] >> (8 * b)) & 0xFF:02x} "
                                       f"expected 0x{exp[word + b]:02x}")
        return bad

    # ---- phases ----
    async def gather(self, rng, streams, run):
        """Per id, back-to-back one-beat transactions over consecutive beats."""
        region = MEM_BYTES // streams
        bases = [(s * region) // self.burst_bytes * self.burst_bytes for s in range(streams)]
        ids = [s % (1 << IW) for s in range(streams)]
        # Bounded windows of WINDOW_RUN beats per stream: the BFM times a
        # transaction from its issue, so launching a level's whole run at once
        # under random host timing outlasts its B / R timeout (5,000 cycles)
        # with nothing wrong in the DUT. Inside a window every stream still
        # issues back to back, in order (one task per transaction, started in
        # issue order so the BFM queues them back to back).
        bad = 0
        for k0 in range(0, run, WINDOW_RUN):
            ks = range(k0, min(run, k0 + WINDOW_RUN))
            tasks = []
            for k in ks:
                for s in range(streams):
                    tasks.append(cocotb.start_soon(self.write(rng, bases[s] + k * SW, 0, FULL, ids[s])))
            for t in tasks:
                await t
            snap = bytes(self.image)
            tasks = []
            for k in ks:
                for s in range(streams):
                    tasks.append(cocotb.start_soon(
                        self.read_check(bases[s] + k * SW, 0, FULL, ids[s], expect=snap)))
            for t in tasks:
                bad += await t
        return bad

    def rand_cmd(self, rng):
        """(addr, len, size): full-width or single-beat narrow, inside memory,
        not crossing 4 KB; lengths from sub-burst to several bursts."""
        if rng.random() < 0.3:
            size, length = rng.randrange(FULL), 0
        else:
            size = FULL
            length = rng.choice([0, 0, 1, self.beats - 1, self.beats, rng.randint(0, 3 * self.beats)])
        nb = 1 << size
        span = (length + 1) * nb
        while True:
            addr = rng.randrange(0, MEM_BYTES - span - SW) & ~(nb - 1)
            if (addr >> 12) == ((addr + span - 1) >> 12):
                return addr, length, size

    async def mixed(self, rng, n):
        bad = 0
        live = []
        for _ in range(n):
            if rng.random() < 0.2:
                self.dut.wr_backlog.value = rng.randint(0, 1)
                self.dut.rd_backlog.value = rng.randint(0, 1)
            cmd = self.rand_cmd(rng)
            tid = rng.randrange(1 << IW)
            lo, hi = cmd[0] // SW, (cmd[0] + ((cmd[1] + 1) << cmd[2]) - 1) // SW
            if rng.random() < 0.6:
                # AXI orders writes of one id only: an in-flight write of
                # ANOTHER id to the same words may legally land after this
                # one, so the image (issue order) would be wrong. Drain first.
                if any(i != tid and l <= hi and lo <= h for _, l, h, i in live):
                    for t, *_ in live:
                        await t
                    live = []
                live.append((cocotb.start_soon(self.write(rng, *cmd, tid)), lo, hi, tid))
            else:
                # a read checks against the image at issue; drain earlier
                # writes first (AXI gives a read no order against a write)
                for t, *_ in live:
                    await t
                live = []
                bad += await self.read_check(*cmd, tid)
            if len(live) > 6:
                for t, *_ in live:
                    await t
                live = []
        for t, *_ in live:
            await t
        self.dut.wr_backlog.value = 1
        self.dut.rd_backlog.value = 1
        return bad


@cocotb.test(timeout_time=50, timeout_unit="ms")
async def cocotb_test_agg_cam(dut):
    tb = AggTB(dut)
    rng = random.Random(int(os.environ.get("SEED", "44")))
    lv = LEVEL[os.environ.get("TEST_LEVEL", "gate").lower()]
    await tb.setup_clocks_and_reset()

    # 1. gather
    streams = min(lv["streams"], 1 << IW)
    bad = await tb.gather(rng, streams, lv["run"])
    host_txn = streams * lv["run"]
    g_wm, g_rm, g_aw, g_ar = tb.wr_merges, tb.rd_merges, tb.down_aw, tb.down_ar
    tb.log.info(f"gather: {host_txn} writes -> {g_aw} downstream AWs ({g_wm} merges), "
                f"{host_txn} reads -> {g_ar} downstream ARs ({g_rm} merges)")
    assert bad == 0, f"gather: {bad} bad read bytes"
    # Under random host timing a member can arrive after its entry's age ran
    # out; the accounting below must still hold. Back-to-back traffic must merge.
    if tb.profile == "backtoback":
        assert g_wm > 0 and g_aw < host_txn, "gather: no write was aggregated"
        assert g_rm > 0 and g_ar < host_txn, "gather: no read was aggregated"
    assert g_wm + g_aw == host_txn and g_rm + g_ar == host_txn, \
        "gather: members + downstream commands must equal host commands (none lost or duplicated)"

    # 2. mixed
    bad = await tb.mixed(rng, lv["mixed"])
    tb.log.info(f"mixed: {lv['mixed']} transactions, merges wr {tb.wr_merges - g_wm} "
                f"rd {tb.rd_merges - g_rm}")
    assert bad == 0, f"mixed: {bad} bad read bytes"

    # 3. idle evict: a lone sub-burst write with the age at its maximum and
    # the backlog held leaves once the host has been idle AGG.idle cycles
    # (the age bound alone would hold it 63 cycles)
    if tb.profile == "backtoback":
        dut.cfg_age.value = 63
        for k_idle in (1, 2, 4):
            dut.cfg_idle.value = k_idle
            await tb.wait_clocks("aclk", 80)
            n_up, n_dn = len(tb.t_up_aw), len(tb.t_dn_aw)
            await tb.write(rng, 0x40 + 64 * k_idle, 0, FULL - 1, 3)
            up, dn = tb.t_up_aw[n_up], tb.t_dn_aw[n_dn]
            tb.log.info(f"idle evict K={k_idle}: host AW @ {up}, downstream AW @ {dn} "
                        f"({dn - up} cycles)")
            assert dn - up <= k_idle + 3, \
                f"idle evict K={k_idle}: the lone write left {dn - up} cycles after its AW"
        dut.cfg_age.value = 16
        dut.cfg_idle.value = 2

    # 4. off
    dut.cfg_enable.value = 0
    await tb.wait_clocks("aclk", 40)
    m0 = (tb.wr_merges, tb.rd_merges)
    bad = await tb.gather(rng, streams, max(4, lv["run"] // 2))
    assert bad == 0, f"off: {bad} bad read bytes"
    assert (tb.wr_merges, tb.rd_merges) == m0, "off: a merge happened with AGG.enable = 0"
    await tb.wait_clocks("aclk", 20)


@pytest.mark.parametrize("profile", ["backtoback", "gaxi_realistic"])
@pytest.mark.parametrize("depth", [2, 4])
@pytest.mark.parametrize("beats", [2, 4])
def test_mc_agg_cam(request, beats, depth, profile):
    from cocotb_test.simulator import run
    module, repo_root, tests_dir, log_dir, _ = get_paths({})
    dut_name = "mc_agg_tb_top"
    verilog_sources, includes = get_sources_from_filelist(
        repo_root=repo_root, filelist_path=_FILELIST)
    tag = request.node.name.replace("[", "_").replace("]", "").replace("-", "_")
    sim_build = sim_build_path(tests_dir, tag)
    os.makedirs(sim_build, exist_ok=True)
    os.makedirs(log_dir, exist_ok=True)
    params = {"NUM_ENTRIES": str(depth), "AXI_ID_WIDTH": str(IW), "AXI_ADDR_WIDTH": str(AW),
              "AXI_DATA_WIDTH": str(DW), "AXI_USER_WIDTH": "1",
              "AXI_BEATS_PER_BURST": str(beats)}
    extra_env = {"DUT": dut_name,
                 "COCOTB_LOG_LEVEL": "INFO",
                 "COCOTB_RESULTS_FILE": os.path.join(log_dir, f"results_{tag}.xml"),
                 # the area Makefile sets REG_LEVEL; TEST_LEVEL wins when given
                 "TEST_LEVEL": (os.environ.get("TEST_LEVEL") or os.environ.get("REG_LEVEL")
                                or "gate").lower(),
                 "SEED": os.environ.get("SEED", "44"),
                 "AGG_BEATS": str(beats),
                 "AGG_PROFILE": profile}
    run(python_search=[tests_dir], verilog_sources=verilog_sources, includes=includes,
        toplevel=dut_name, module=module, testcase="cocotb_test_agg_cam",
        sim_build=sim_build, simulator="verilator", extra_env=extra_env, parameters=params,
        compile_args=["+define+USE_ASYNC_RESET", "--assert",
                      "-Wno-WIDTHEXPAND", "-Wno-WIDTHTRUNC"],
        waves=bool(int(os.environ.get("WAVES", "0"))),
        plus_args=(["--trace"] if int(os.environ.get("WAVES", "0")) else []),
        keep_files=True, timescale="1ns/1ps")
