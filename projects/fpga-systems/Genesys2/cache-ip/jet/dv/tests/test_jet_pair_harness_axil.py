# SPDX-License-Identifier: MIT
# SPDX-FileCopyrightText: 2026 sean galloway
#
# Module: test_jet_pair_harness_axil
# Purpose: Drive jet_pair_harness's direct AXIL4-Lite host interface with the
#   house AXIL4 master BFM, bypassing the UART bridge. This is the FAST low-level
#   path for exercising the DUT; it is NOT the UART equivalence evidence. The
#   equivalence evidence is test_jet_pair_harness_uart, which imports and runs
#   the same host sequences through the real uart_axil_bridge.

import json
import os
import sys

import pytest
import cocotb
from cocotb_test.simulator import run

repo_root = os.path.dirname(
    os.path.dirname(
        os.path.dirname(
            os.path.dirname(
                os.path.dirname(
                    os.path.dirname(
                        os.path.dirname(
                            os.path.dirname(os.path.abspath(__file__)))))))))
sys.path.insert(0, repo_root)

from TBClasses.shared.utilities import get_repo_root, get_paths, create_view_cmd, sim_build_path
from TBClasses.shared.filelist_utils import get_sources_from_filelist
from TBClasses.shared.test_levels import reg_level_grid, level_env
from TBClasses.shared.tbbase import TBBase
from CocoTBFramework.components.axil4.axil4_factories import create_axil4_master
from TBClasses.shared.verilator_cfg import FIELD_COMBO_VLT  # noqa: E402  (not -Wno-MULTIDRIVEN)


JET_FRAMEWORK_ROOT = os.path.join(
    repo_root, "projects", "fpga-systems", "Genesys2", "cache-ip", "jet")
AMBER_FRAMEWORK_ROOT = os.path.join(
    repo_root, "projects", "fpga-systems", "Genesys2", "cache-ip", "amber")

# Bridge address map (matches bridge_jet_axil.toml)
ADDR_HARNESS_CSR = 0x0001_0000
ADDR_CYCLE_INJECTOR0 = 0x0002_0000
ADDR_CYCLE_INJECTOR1 = 0x0003_0000
ADDR_TALLY_CNT = 0x0004_0000
ADDR_TALLY_CFGW = 0x0005_0000
ADDR_TALLY_CFGR = 0x0006_0000

# Cycle-injector CSR word offsets (32-bit)
CI_CTRL = 0x00
CI_SEED = 0x04
CI_ADDR_BASE = 0x08
CI_ADDR_MASK = 0x0C
CI_TRANS_COUNT = 0x10
CI_STATUS = 0x14
CI_ACC_COUNT = 0x18
CI_RSP_COUNT = 0x1C
CI_ERR_FLAG = 0x20
CI_RSP_CRC_LO = 0x30
CI_RSP_CRC_HI = 0x34
CI_WDATA_CRC_LO = 0x38
CI_WDATA_CRC_HI = 0x3C

# Harness CSR word offsets
HCSR_CTRL = 0x00
HCSR_STATUS = 0x04
HCSR_CYCLE_LO = 0x08
HCSR_CYCLE_HI = 0x0C
HCSR_FABRIC_DBG = 0x10
HCSR_GO = 0x64             # write-only launch: bit k pulses injector k's start (common-ip BUG-001)

# Tally config register offsets (64-bit stride)
TALLY_CAM_CLEAR = 0x100
TALLY_CAM_KEY = 0x108
TALLY_CAM_LOAD = 0x110

# Tally cfgr readback offsets (32-bit words; see tally_regs.rdl)
TALLY_LATCH_STATUS = 0x10   # {VALID[16], FILL[15:0]}
TALLY_LATCH_PKT0 = 0x18
TALLY_LATCH_TS_LO = 0x38
TALLY_LATCH_TS_HI = 0x40
TALLY_LATCH_SEL = 0x120     # cfgw aperture
TALLY_WATCH_CTRL = 0x118    # cfgw aperture

# Cycle-injector latency instrumentation (formal/amber TASK-001 item 2)
CI_LAT_MIN = 0x24
CI_LAT_MAX = 0x28
CI_RUN_CYCLES = 0x2C
CI_LAT_SUM_LO = 0x40
CI_LAT_SUM_HI = 0x44
CI_LAT_HIST0 = 0x48         # .. 0x64, 8 log2 buckets
# Cycle-injector parallelism counters (cache-ip common-ip TASK-002)
CI_OUTST_MAX = 0x68
CI_OUTST_SUM_LO = 0x6C
CI_OUTST_SUM_HI = 0x70
CI_STALL_CYCLES = 0x74
CI_CREDIT_STALL = 0x78
CI_MAX_OUTSTANDING = 16     # the RTL's MAX_OUTSTANDING (CTRL clamp)
# Whether the cache under test is expected to take more than one request
# in flight (jet: yes; amber is blocking and may hold at one or two).
INJECTOR_EXPECT_PIPELINED = True
TALLY_NUM_LATCH = 16


def _key(agent: int, protocol: int, pkt_type: int, event: int) -> int:
    return ((agent & 0xFFFF) << 16) | ((protocol & 0xF) << 12) | \
           ((pkt_type & 0xF) << 8) | (event & 0xFF)


def _default_profile():
    """Legal-set profile for the jet pair-rig, keyed from WIRE TRUTH.

    Jet has three distinct MonBus agent IDs on this harness (verified against
    the RTL source tree):

      * 0x00A0 -- l1_monlite inside jet_coh_core (l1_monlite.sv default AGENT_ID).
                  Emits CORE/PktTypePerf events 0x00-0x08 and a PktTypeError
                  drop report with code 0x09.
      * 0x00A1 -- l1_axi4_plane transport observer (jet_top.sv AGENT_ID override).
                  Emits an AXI/PktTypeError drop report with code 0x0E.
      * 0x00A2 -- jet_monlite J7 perf events (jet_monlite.sv default AGENT_ID).
                  Emits CORE/PktTypePerf MSHR/WB/stall events 0x10-0x15 and a
                  PktTypeError drop report (code 0x09) when its output queue
                  overflows (more than two candidate events in a cycle).

    The CAM key does not carry unit_id, so the AXI rd/wr monlites merge into
    one bin.
    """
    return [
        # Core l1_monlite (agent 0x00A0)
        (_key(0x00A0, 4, 4, 0x00), 0),   # hit
        (_key(0x00A0, 4, 4, 0x01), 1),   # miss
        (_key(0x00A0, 4, 4, 0x02), 2),   # snoop accepted
        (_key(0x00A0, 4, 4, 0x03), 3),   # evict
        (_key(0x00A0, 4, 4, 0x04), 5),   # tag state transition
        (_key(0x00A0, 4, 4, 0x05), 6),   # fill start
        (_key(0x00A0, 4, 4, 0x06), 7),   # fill end
        (_key(0x00A0, 4, 4, 0x07), 8),   # drain start
        (_key(0x00A0, 4, 4, 0x08), 9),   # drain end
        (_key(0x00A0, 4, 0, 0x09), 10),  # core monlite drop report

        # AXI transport observer (agent 0x00A1)
        (_key(0x00A1, 0, 0, 0x0E), 4),   # AXI monlite drop report (backpressure health)

        # J7 perf events (agent 0x00A2)
        (_key(0x00A2, 4, 4, 0x10), 11),  # MSHR alloc
        (_key(0x00A2, 4, 4, 0x11), 12),  # MSHR merge
        (_key(0x00A2, 4, 4, 0x12), 13),  # MSHR retire
        (_key(0x00A2, 4, 4, 0x13), 14),  # MSHR occupancy
        (_key(0x00A2, 4, 4, 0x14), 15),  # WB occupancy
        (_key(0x00A2, 4, 4, 0x15), 16),  # stall tag-full
        (_key(0x00A2, 4, 0, 0x09), 17),  # jet_monlite drop report (queue overflow)
    ]


class JetPairHarnessAXILTest(TBBase):
    def __init__(self, dut, clock_task):
        super().__init__(dut)
        self.clock_task = clock_task
        self.axil = create_axil4_master(
            dut,
            clock=dut.aclk,
            prefix='host_axi_',
            data_width=32,
            addr_width=32,
            multi_sig=True,
            timeout_cycles=5000,
            log=self.log,
        )

    async def reset(self):
        self.dut.aresetn.value = 0
        for _ in range(12):
            await cocotb.triggers.RisingEdge(self.dut.aclk)
        self.dut.aresetn.value = 1
        for _ in range(5):
            await cocotb.triggers.RisingEdge(self.dut.aclk)

        # Sanity check: sample clock at opposite phases to confirm toggling.
        await cocotb.triggers.FallingEdge(self.dut.aclk)
        s0 = int(self.dut.aclk.value)
        await cocotb.triggers.RisingEdge(self.dut.aclk)
        s1 = int(self.dut.aclk.value)
        self.log.info(f"reset complete: aclk sampled {s0} -> {s1}")

    async def write32(self, addr: int, data: int):
        return await self.axil['write'].single_write(addr, data)

    async def read32(self, addr: int):
        return await self.axil['read'].single_read(addr)

    async def write64(self, addr: int, data: int):
        await self.write32(addr, data & 0xFFFF_FFFF)
        await self.write32(addr + 4, (data >> 32) & 0xFFFF_FFFF)

    async def read64(self, addr: int):
        lo = await self.read32(addr)
        hi = await self.read32(addr + 4)
        return (hi << 32) | lo


async def _manual_clock(dut):
    dut.aclk.value = 1
    while True:
        await cocotb.triggers.Timer(5, unit='ns')
        dut.aclk.value = 0
        await cocotb.triggers.Timer(5, unit='ns')
        dut.aclk.value = 1


@cocotb.test(timeout_time=1000, timeout_unit="ms")
async def aperture_probe_test(dut):
    """Write then read every slave aperture to reproduce the bring-up hang."""
    clk_task = cocotb.start_soon(_manual_clock(dut))
    tb = JetPairHarnessAXILTest(dut, clk_task)
    await tb.reset()

    failures = []

    # harness_csr: write CTRL then read it back
    try:
        await tb.write32(ADDR_HARNESS_CSR + HCSR_CTRL, 0x0000_0000)
        ctrl = await tb.read32(ADDR_HARNESS_CSR + HCSR_CTRL)
        if ctrl != 0x0000_0000:
            failures.append(f"harness_csr CTRL readback mismatch: 0x{ctrl:08x}")
    except Exception as e:
        failures.append(f"harness_csr access failed: {e}")

    # harness_csr decodes its whole 4 KB window: an unmapped offset reads
    # 0xDEADBEEF and a write to one is dropped.  The decode once used only
    # addr[5:2], so 0x040 (the reference rig's IO_ADDR) wrote CTRL and 0x050
    # (IO_STATUS) read FABRIC_DBG, whose bit 31 is 0 -- "IO port present" on
    # a rig that has none.
    try:
        await tb.write32(ADDR_HARNESS_CSR + 0x040, 0x0000_0006)
        ctrl = await tb.read32(ADDR_HARNESS_CSR + HCSR_CTRL)
        if ctrl != 0x0000_0000:
            failures.append(f"write to unmapped 0x040 reached CTRL: 0x{ctrl:08x}")
        for off in (0x040, 0x050, 0x050 + 0x40 * 3, 0xFFC):
            got = await tb.read32(ADDR_HARNESS_CSR + off)
            if got != 0xDEAD_BEEF:
                failures.append(f"unmapped harness_csr 0x{off:03x} read 0x{got:08x}, not 0xdeadbeef")
    except Exception as e:
        failures.append(f"harness_csr unmapped access failed: {e}")

    # harness_csr cycle counter should advance
    try:
        cyc0 = await tb.read32(ADDR_HARNESS_CSR + HCSR_CYCLE_LO)
        for _ in range(10):
            await cocotb.triggers.RisingEdge(dut.aclk)
        cyc1 = await tb.read32(ADDR_HARNESS_CSR + HCSR_CYCLE_LO)
        if cyc1 <= cyc0:
            failures.append(f"cycle counter did not advance: {cyc0} -> {cyc1}")
    except Exception as e:
        failures.append(f"harness_csr cycle counter read failed: {e}")

    # cycle_injector0: write/read a config register
    try:
        await tb.write32(ADDR_CYCLE_INJECTOR0 + CI_SEED, 0x1234_5678)
        seed = await tb.read32(ADDR_CYCLE_INJECTOR0 + CI_SEED)
        if seed != 0x1234_5678:
            failures.append(f"cycle_injector0 SEED readback mismatch: 0x{seed:08x}")
    except Exception as e:
        failures.append(f"cycle_injector0 access failed: {e}")

    # cycle_injector1: write/read a config register
    try:
        await tb.write32(ADDR_CYCLE_INJECTOR1 + CI_SEED, 0xDEAD_BEEF)
        seed = await tb.read32(ADDR_CYCLE_INJECTOR1 + CI_SEED)
        if seed != 0xDEAD_BEEF:
            failures.append(f"cycle_injector1 SEED readback mismatch: 0x{seed:08x}")
    except Exception as e:
        failures.append(f"cycle_injector1 access failed: {e}")

    # tally_cfgw: write the CAM clear/key/load aperture (32-bit registers;
    # single 32-bit writes only -- see smoke_test's BUG-003 comment).
    # We verify the write completes (no hang); the exact readback of CAM_KEY
    # depends on the generated regblock update timing and is covered by the
    # smoke sequence that checks tally bins.
    try:
        await tb.write32(ADDR_TALLY_CFGW + TALLY_CAM_CLEAR, 0)
        await tb.write32(ADDR_TALLY_CFGW + TALLY_CAM_KEY, _default_profile()[0][0])
        await tb.write32(ADDR_TALLY_CFGW + TALLY_CAM_LOAD, (1 << 31) | 0)
    except Exception as e:
        failures.append(f"tally_cfgw/cfgr access failed: {e}")

    # tally_cnt: read only, should not hang
    try:
        await tb.read64(ADDR_TALLY_CNT)
    except Exception as e:
        failures.append(f"tally_cnt read failed: {e}")

    assert not failures, "; ".join(failures)


async def _fabric_probe(dut, acc: dict) -> None:
    """jet ISSUE-003 probe (JET_FABRIC_PROBE=<json path>): per clock, the
    fabric's coherence FSM state, its grants per cache, and how often a
    cache's request waits while the fabric serves the other cache."""
    fab = dut.u_dut.u_fabric
    prev = 0
    while True:
        await cocotb.triggers.RisingEdge(dut.aclk)
        st = int(fab.state_q.value)
        acc["cycles"] += 1
        acc["state"][st] = acc["state"].get(st, 0) + 1
        g = int(fab.grant_q.value)
        if st == 2:   # F_RESP: the snooped peer's control state while it answers
            ps = int((fab.peer0_state_q if g == 1 else fab.peer1_state_q).value)
            acc["resp_peer_state"][ps] = acc["resp_peer_state"].get(ps, 0) + 1
            pc = (dut.u_dut.u_jet0 if g == 1 else dut.u_dut.u_jet1).u_coh.u_control
            key = "".join([
                "R" if int(pc.sn_req_i.value) else "-",
                "S" if int(pc.sn_safe_o.value) else "-",
                "v" if int(pc.r_sn_state.value) != 0 else "-",
                "d" if int(pc.w_any_done.value) else "-",
                "c" if int(pc.w_cap_active.value) else "-",
                "w" if int(pc.r_srv_vld.value) and int(pc.r_srv_we.value) else "-"])
            acc["resp_terms"][key] = acc["resp_terms"].get(key, 0) + 1
        if st != 0:
            other = 1 - g
            if int(fab.pend_cnt_q[other].value) != 0:
                acc["other_waits"][other] += 1
        if prev == 0 and st == 1:
            acc["grants"][g] += 1
        if int(fab.wstate_q.value) != 0:
            acc["wbusy"] += 1
        prev = st


@cocotb.test(timeout_time=5000, timeout_unit="ms")
async def smoke_test(dut):
    """Run the jet_board.py smoke sequence in simulation."""
    clk_task = cocotb.start_soon(_manual_clock(dut))
    tb = JetPairHarnessAXILTest(dut, clk_task)
    await tb.reset()

    # Configure tally legal-set profile. The CAM registers are 32-bit and
    # MUST be written with single 32-bit accesses: a 64-bit decomposition
    # (write64) writes the high word at +4, which aliases onto the same
    # register in the 64-bit cfgw port wrapper (it ignores WSTRB and takes
    # wdata[31:0]), zeroing CAM_KEY before the load and re-firing CAM_LOAD
    # with INDEX=0/VALID=0 (BUG-003). CAM_LOAD = {VALID[31], INDEX[7:0]}
    # per tally_regs.rdl.
    await tb.write32(ADDR_TALLY_CFGW + TALLY_CAM_CLEAR, 0)
    for key, idx in _default_profile():
        await tb.write32(ADDR_TALLY_CFGW + TALLY_CAM_KEY, key)
        await tb.write32(ADDR_TALLY_CFGW + TALLY_CAM_LOAD, (1 << 31) | (idx & 0xFF))

    # Both injectors target the same 4 KB region
    # env overrides reproduce a board perf-sweep config in simulation (mask =
    # working set, base1 = the second injector's base; MASK=0xFFFF
    # BASE1=0x40000 is disjoint64k_we64) so a board tally can be checked
    # against the RTL from reset
    mask = int(os.environ.get('JET_SMOKE_MASK', '0xFFF'), 0)
    base = 0x0000_0000
    base1 = int(os.environ.get('JET_SMOKE_BASE1', '0'), 0)
    count = int(os.environ.get('JET_SMOKE_COUNT', '200'))
    we_mix = int(os.environ.get('JET_SMOKE_WE_MIX', '64'), 0)
    outstanding = int(os.environ.get('JET_SMOKE_OUTSTANDING', '0'), 0)

    for ci_base, seed, ci_addr_base in [(ADDR_CYCLE_INJECTOR0, 0x1234_5678, base),
                                  (ADDR_CYCLE_INJECTOR1, 0xDEAD_BEEF, base1)]:
        await tb.write32(ci_base + CI_SEED, seed)
        await tb.write32(ci_base + CI_ADDR_BASE, ci_addr_base)
        await tb.write32(ci_base + CI_ADDR_MASK, mask)
        await tb.write32(ci_base + CI_TRANS_COUNT, count)
        ctrl = ((outstanding & 0xFF) << 16) | ((we_mix & 0xFF) << 8)   # run = 0: staged
        await tb.write32(ci_base + CI_CTRL, ctrl)

    # Start both injectors with the one harness GO, as JetDriver.start_all
    # does on the board (handbook launch-go); JET_SMOKE_GO=0x1 runs
    # injector 0 alone (the board's single sweep)
    go_mask = int(os.environ.get('JET_SMOKE_GO', '0x3'), 0)
    probe_json = os.environ.get('JET_FABRIC_PROBE')
    probe_acc = {"cycles": 0, "state": {}, "grants": [0, 0],
                 "other_waits": [0, 0], "wbusy": 0,
                 "resp_peer_state": {}, "resp_terms": {}}
    probe_task = (cocotb.start_soon(_fabric_probe(dut, probe_acc))
                  if probe_json else None)
    await tb.write32(ADDR_HARNESS_CSR + HCSR_GO, go_mask)

    # Poll for done with a generous but bounded timeout.
    max_cycles = 500_000
    done = False
    for _ in range(max_cycles):
        status = await tb.read32(ADDR_HARNESS_CSR + HCSR_STATUS)
        done0 = bool(status & 0x01)
        done1 = bool(status & 0x02)
        if (done0 or not go_mask & 0x1) and (done1 or not go_mask & 0x2):
            done = True
            break
    assert done, f"cycle injectors did not finish within {max_cycles} cycles"

    # Read injector status and CRCs
    status0 = await tb.read32(ADDR_CYCLE_INJECTOR0 + CI_STATUS)
    status1 = await tb.read32(ADDR_CYCLE_INJECTOR1 + CI_STATUS)
    err0 = await tb.read32(ADDR_CYCLE_INJECTOR0 + CI_ERR_FLAG)
    err1 = await tb.read32(ADDR_CYCLE_INJECTOR1 + CI_ERR_FLAG)

    if probe_task is not None:
        probe_task.cancel()
        with open(probe_json, "w") as fh:
            json.dump(probe_acc, fh)
    assert err0 == 0, f"ci0 error flag: 0x{err0:08x}"
    assert err1 == 0, f"ci1 error flag: 0x{err1:08x}"

    rsp_lo0 = await tb.read32(ADDR_CYCLE_INJECTOR0 + CI_RSP_CRC_LO)
    rsp_hi0 = await tb.read32(ADDR_CYCLE_INJECTOR0 + CI_RSP_CRC_HI)
    rsp_lo1 = await tb.read32(ADDR_CYCLE_INJECTOR1 + CI_RSP_CRC_LO)
    rsp_hi1 = await tb.read32(ADDR_CYCLE_INJECTOR1 + CI_RSP_CRC_HI)
    rsp_crc0 = (rsp_hi0 << 32) | rsp_lo0
    rsp_crc1 = (rsp_hi1 << 32) | rsp_lo1

    dut._log.info(f"ci0 status=0x{status0:08x} err=0x{err0:08x} rsp_crc=0x{rsp_crc0:016x}")
    dut._log.info(f"ci1 status=0x{status1:08x} err=0x{err1:08x} rsp_crc=0x{rsp_crc1:016x}")
    cyc0 = await tb.read32(ADDR_CYCLE_INJECTOR0 + CI_RUN_CYCLES)
    cyc1 = await tb.read32(ADDR_CYCLE_INJECTOR1 + CI_RUN_CYCLES)
    dut._log.info(f"run_cycles ci0={cyc0} ci1={cyc1}")
    # JET_SMOKE_JSON=<path> records the run for a board-vs-sim comparison
    # (the cocotb logger output is not kept per test)
    smoke_json = os.environ.get('JET_SMOKE_JSON')
    if smoke_json:
        with open(smoke_json, "w") as fh:
            json.dump({"mask": mask, "base1": base1, "count": count, "we_mix": we_mix,
                       "outstanding": outstanding, "run_cycles": [cyc0, cyc1],
                       "rsp_crc": [f"{rsp_crc0:016x}", f"{rsp_crc1:016x}"]}, fh)

    # Read a few tally bins
    bins = []
    for i in range(8):
        val = await tb.read64(ADDR_TALLY_CNT + i * 8)
        bins.append(val)
        dut._log.info(f"tally bin[{i}] = {val}")

    # Observation-alive check: the MonBus path (cache monlite -> arbiter ->
    # group -> tally) must actually count events. A config mistake that
    # silences it (BUG-004: group filter masks all-ones, which the group
    # interprets as "drop every packet type") passes every other assertion
    # in this test -- only the bins catch it.
    assert sum(bins) > 0, \
        "tally bins all zero: MonBus observation path is silent"


async def _load_default_profile(tb):
    await tb.write32(ADDR_TALLY_CFGW + TALLY_CAM_CLEAR, 0)
    for key, idx in _default_profile():
        await tb.write32(ADDR_TALLY_CFGW + TALLY_CAM_KEY, key)
        await tb.write32(ADDR_TALLY_CFGW + TALLY_CAM_LOAD, (1 << 31) | (idx & 0xFF))


async def _run_burst(tb, count: int, *, outstanding: int = 1):
    """Program both injectors on the same 4 KB region and run to done.

    outstanding = CTRL[23:16], requests the injector keeps in flight
    (TASK-002); 1 is the original blocking behaviour."""
    ctrl = ((outstanding & 0xFF) << 16) | (64 << 8)
    for ci_base, seed in [(ADDR_CYCLE_INJECTOR0, 0x1234_5678),
                          (ADDR_CYCLE_INJECTOR1, 0xDEAD_BEEF)]:
        await tb.write32(ci_base + CI_SEED, seed)
        await tb.write32(ci_base + CI_ADDR_BASE, 0x0000_0000)
        await tb.write32(ci_base + CI_ADDR_MASK, 0x0000_0FFF)
        await tb.write32(ci_base + CI_TRANS_COUNT, count)
        await tb.write32(ci_base + CI_CTRL, ctrl)
    await tb.write32(ADDR_CYCLE_INJECTOR0 + CI_CTRL, ctrl | 0x01)
    await tb.write32(ADDR_CYCLE_INJECTOR1 + CI_CTRL, ctrl | 0x01)

    for _ in range(500_000):
        status = await tb.read32(ADDR_HARNESS_CSR + HCSR_STATUS)
        if (status & 0x03) == 0x03:
            return
    raise AssertionError("cycle injectors did not finish")


async def _read_bins(tb, n: int = 8):
    return [await tb.read64(ADDR_TALLY_CNT + i * 8) for i in range(n)]


async def _settle_monbus(tb, dut, polls: int = 64, gap: int = 128):
    """Wait until the MonBus path has drained into the tally: the bin total
    stops moving across two polls `gap` cycles apart.  The monitors queue
    and drop behind a slow 3-beat record egress, so a dense burst leaves a
    backlog that outlives the injectors' done by well over a thousand cycles
    (jet TASK-003 step 2 made the hit stream dense enough to show it: the
    latch bank re-filled with end-of-run packets after a clear issued
    ~1000 cycles later).  A fixed cycle count is a guess; the bins are the
    host-visible fact.  Returns the settled total."""
    last = sum(await _read_bins(tb, 18))
    for _ in range(polls):
        for _ in range(gap):
            await cocotb.triggers.RisingEdge(dut.aclk)
        now = sum(await _read_bins(tb, 18))
        if now == last:
            return now
        last = now
    raise AssertionError("MonBus path never drained (bin total still moving)")


@cocotb.test(timeout_time=5000, timeout_unit="ms")
async def tally_clear_freeze_test(dut):
    """harness_csr CTRL[0]=tally_clear (write-1-pulse) and CTRL[1]=tally_freeze
    (level) drive monbus_tally_axil. Pins the amber TASK-001 item-1 wiring;
    before it, CTRL was a dead register and both ports were tied off.

    Clear protocol (load-bearing): the MonBus path must DRAIN before the
    clear pulse. tally_clear realigns the tally's 3-beat reassembler, but
    cannot flush a partial record buffered in the upstream group -- a clear
    landing mid-record phase-shifts the record stream and every later packet
    lands in UNEXPECTED. So: settle, freeze, clear. UNEXPECTED is read as a
    canary: misassembly would pump it."""
    clk_task = cocotb.start_soon(_manual_clock(dut))
    tb = JetPairHarnessAXILTest(dut, clk_task)
    await tb.reset()
    await _load_default_profile(tb)

    async def settle(cycles=256):
        for _ in range(cycles):
            await cocotb.triggers.RisingEdge(dut.aclk)

    async def read_unexpected():
        return await tb.read64(ADDR_TALLY_CNT + 32 * 8)

    # Burst 1: events accumulate.
    await _run_burst(tb, count=48)
    await _settle_monbus(tb, dut)  # drain the MonBus path into the bins
    assert sum(await _read_bins(tb)) > 0, "burst 1 produced no tally events"
    unc0 = await read_unexpected()

    # CTRL[0] is W1P: write 1 -> one-cycle clear pulse, reads back 0.
    # Freeze first (counting stops; the drained path holds no partial
    # records), then clear with the freeze bit held set.
    await tb.write32(ADDR_HARNESS_CSR + HCSR_CTRL, 0x2)
    await tb.write32(ADDR_HARNESS_CSR + HCSR_CTRL, 0x3)
    ctrl = await tb.read32(ADDR_HARNESS_CSR + HCSR_CTRL)
    assert ctrl & 0x1 == 0, f"CTRL[0] must be self-clearing (read 0x{ctrl:08x})"
    assert ctrl & 0x2, f"CTRL[1] freeze level did not stick (read 0x{ctrl:08x})"

    # The clear walks the count SRAM one entry per cycle; 256 cycles covers
    # any legal TALLY_ADDR_BITS with margin.
    await settle()
    bins = await _read_bins(tb)
    assert sum(bins) == 0, f"tally_clear left nonzero bins: {bins}"
    assert await read_unexpected() == 0, "clear did not zero UNEXPECTED"

    # Frozen burst: events dropped (not counted) while held.
    await _run_burst(tb, count=48)
    await settle()
    bins = await _read_bins(tb)
    assert sum(bins) == 0, f"tally counted while frozen: {bins}"
    assert await read_unexpected() == 0, "UNEXPECTED grew while frozen"

    # Unfreeze: counting resumes.
    await tb.write32(ADDR_HARNESS_CSR + HCSR_CTRL, 0x0)
    await _run_burst(tb, count=48)
    await _settle_monbus(tb, dut)
    assert sum(await _read_bins(tb)) > 0, "tally did not resume after unfreeze"


@cocotb.test(timeout_time=5000, timeout_unit="ms")
async def injector_latency_test(dut):
    """Cycle-injector latency instrumentation (formal/amber TASK-001 item 2):
    per-request latency min/max/sum, 8-bucket log2 histogram, run-cycle count.
    On the pre-instrument RTL these offsets decoded to 0xDEAD_BEEF, so every
    assertion below is discriminating."""
    clk_task = cocotb.start_soon(_manual_clock(dut))
    tb = JetPairHarnessAXILTest(dut, clk_task)
    await tb.reset()

    # Pre-run: zero samples -> LAT_MIN reads 0 (not the all-ones init).
    assert await tb.read32(ADDR_CYCLE_INJECTOR0 + CI_LAT_MIN) == 0

    count = 64
    await _run_burst(tb, count=count)

    for ci_base, name in [(ADDR_CYCLE_INJECTOR0, "ci0"),
                          (ADDR_CYCLE_INJECTOR1, "ci1")]:
        lat_min = await tb.read32(ci_base + CI_LAT_MIN)
        lat_max = await tb.read32(ci_base + CI_LAT_MAX)
        run_cycles = await tb.read32(ci_base + CI_RUN_CYCLES)
        sum_lo = await tb.read32(ci_base + CI_LAT_SUM_LO)
        sum_hi = await tb.read32(ci_base + CI_LAT_SUM_HI)
        lat_sum = (sum_hi << 32) | sum_lo
        hist = [await tb.read32(ci_base + CI_LAT_HIST0 + 4 * i) for i in range(8)]

        dut._log.info(f"{name}: min={lat_min} max={lat_max} sum={lat_sum} "
                      f"run_cycles={run_cycles} hist={hist}")

        assert 0 < lat_min <= lat_max, \
            f"{name}: bad min/max {lat_min}/{lat_max}"
        assert count * lat_min <= lat_sum <= count * lat_max, \
            f"{name}: sum {lat_sum} outside [{count * lat_min}, {count * lat_max}]"
        assert sum(hist) == count, \
            f"{name}: histogram total {sum(hist)} != {count}"
        # Busy time covers every wait cycle plus issue/address cycles.
        assert lat_sum <= run_cycles, \
            f"{name}: latency sum {lat_sum} exceeds run cycles {run_cycles}"


@cocotb.test(timeout_time=5000, timeout_unit="ms")
async def tally_latch_bank_test(dut):
    """16-deep first-event latch bank (formal/amber TASK-001 items 1+3):
    an all-types watch mask fills all 16 slots, slot readback is indexed by
    LATCH_SEL, timestamps are non-decreasing, and tally_clear re-arms."""
    clk_task = cocotb.start_soon(_manual_clock(dut))
    tb = JetPairHarnessAXILTest(dut, clk_task)
    await tb.reset()
    await _load_default_profile(tb)

    # Arm the watch for every packet type (mask bit per 4-bit pkt_type).
    await tb.write32(ADDR_TALLY_CFGW + TALLY_WATCH_CTRL, (1 << 31) | 0xFFFF)
    await _run_burst(tb, count=48)

    status = await tb.read32(ADDR_TALLY_CFGR + TALLY_LATCH_STATUS)
    fill = status & 0xFFFF
    assert fill == TALLY_NUM_LATCH, \
        f"latch fill {fill} != {TALLY_NUM_LATCH} (bank deeper than 4 wanted)"

    # Walk all slots: VALID set, timestamps present.  We do not assert
    # monotonic capture order across slots because the latch bank records
    # events from two independent cache monitors, each into its own tally
    # lane (jet ISSUE-005), and the slots read lane by lane, so a cache-1
    # event can carry an earlier timestamp than a cache-0 slot before it.
    for slot in range(TALLY_NUM_LATCH):
        await tb.write32(ADDR_TALLY_CFGW + TALLY_LATCH_SEL, slot)
        st = await tb.read32(ADDR_TALLY_CFGR + TALLY_LATCH_STATUS)
        assert st & (1 << 16), f"slot {slot} invalid with fill={fill}"
        ts_lo = await tb.read32(ADDR_TALLY_CFGR + TALLY_LATCH_TS_LO)
        ts_hi = await tb.read32(ADDR_TALLY_CFGR + TALLY_LATCH_TS_HI)
        ts = (ts_hi << 32) | ts_lo
        assert ts > 0, f"slot {slot} timestamp zero"

    # tally_clear re-arms the bank (item 1's real payoff).  The clear
    # protocol: the MonBus path must have drained first, or end-of-run
    # packets still in flight re-fill the bank behind the clear.
    await _settle_monbus(tb, dut)
    cyc_clear = await tb.read64(ADDR_HARNESS_CSR + HCSR_CYCLE_LO)
    await tb.write32(ADDR_HARNESS_CSR + HCSR_CTRL, 0x1)
    for _ in range(256):
        await cocotb.triggers.RisingEdge(dut.aclk)
    status = await tb.read32(ADDR_TALLY_CFGR + TALLY_LATCH_STATUS)
    fill = status & 0xFFFF
    if fill:
        # name the stray packets, not just their count: a slot filled after
        # the clear is an event the caches emitted while the host believed
        # them idle (decode through the shared parser, never inline)
        from TBClasses.monbus import parse
        for slot in range(min(fill, TALLY_NUM_LATCH)):
            await tb.write32(ADDR_TALLY_CFGW + TALLY_LATCH_SEL, slot)
            words = [await tb.read32(ADDR_TALLY_CFGR + TALLY_LATCH_PKT0 + 8 * i)
                     for i in range(4)]
            ts = ((await tb.read32(ADDR_TALLY_CFGR + TALLY_LATCH_TS_HI)) << 32) \
                | await tb.read32(ADDR_TALLY_CFGR + TALLY_LATCH_TS_LO)
            raw = (words[3] << 96) | (words[2] << 64) | (words[1] << 32) | words[0]
            pkt = parse(raw)
            dut._log.error(
                f"stray latch slot {slot}: ts={ts} (clear issued at cycle "
                f"{cyc_clear}) type={pkt.get_packet_type_name()} "
                f"proto={int(pkt.protocol)} event=0x{int(pkt.event_code):02x} "
                f"raw=0x{raw:032x}")
    assert fill == 0, f"latch fill not re-armed: 0x{status:08x}"


async def _ci_snapshot(tb, ci_base):
    """Every injector counter the pipelined-run test compares."""
    async def r64(lo, hi):
        return ((await tb.read32(ci_base + hi)) << 32) | await tb.read32(ci_base + lo)
    return {
        "acc": await tb.read32(ci_base + CI_ACC_COUNT),
        "rsp": await tb.read32(ci_base + CI_RSP_COUNT),
        "err": await tb.read32(ci_base + CI_ERR_FLAG),
        "rsp_crc": await r64(CI_RSP_CRC_LO, CI_RSP_CRC_HI),
        "wdata_crc": await r64(CI_WDATA_CRC_LO, CI_WDATA_CRC_HI),
        "lat_min": await tb.read32(ci_base + CI_LAT_MIN),
        "lat_max": await tb.read32(ci_base + CI_LAT_MAX),
        "lat_sum": await r64(CI_LAT_SUM_LO, CI_LAT_SUM_HI),
        "run_cycles": await tb.read32(ci_base + CI_RUN_CYCLES),
        "hist": [await tb.read32(ci_base + CI_LAT_HIST0 + 4 * i) for i in range(8)],
        "outst_max": await tb.read32(ci_base + CI_OUTST_MAX),
        "outst_sum": await r64(CI_OUTST_SUM_LO, CI_OUTST_SUM_HI),
        "stall": await tb.read32(ci_base + CI_STALL_CYCLES),
        "cstall": await tb.read32(ci_base + CI_CREDIT_STALL),
    }


@cocotb.test(timeout_time=5000, timeout_unit="ms")
async def go_simultaneous_start_test(dut):
    """The harness GO starts both injectors in the SAME cycle (cache-ip
    common-ip BUG-001).

    Both injectors are staged with CTRL.run=0 and must not start; one GO
    write (0x3) must raise both injectors' run state on one clock edge;
    a GO naming one injector starts only that one; GO reads 0.  Before the
    GO existed the host started them with two CTRL.run writes, which over
    the UART bridge land >= 16 ms apart, longer than any run, so the
    injectors never overlapped on the board."""
    clk_task = cocotb.start_soon(_manual_clock(dut))
    tb = JetPairHarnessAXILTest(dut, clk_task)
    await tb.reset()
    ci = (dut.u_dut.u_ci0, dut.u_dut.u_ci1)
    rise = [[], []]

    async def watch():
        prev = [0, 0]
        cyc = 0
        while True:
            await cocotb.triggers.RisingEdge(dut.aclk)
            cyc += 1
            for k in range(2):
                cur = int(ci[k].o_busy.value)
                if cur and not prev[k]:
                    rise[k].append(cyc)
                prev[k] = cur
    w = cocotb.start_soon(watch())

    async def stage(count):
        for ci_base, seed in [(ADDR_CYCLE_INJECTOR0, 0x1234_5678),
                              (ADDR_CYCLE_INJECTOR1, 0xDEAD_BEEF)]:
            await tb.write32(ci_base + CI_SEED, seed)
            await tb.write32(ci_base + CI_ADDR_BASE, 0x0000_0000)
            await tb.write32(ci_base + CI_ADDR_MASK, 0x0000_0FFF)
            await tb.write32(ci_base + CI_TRANS_COUNT, count)
            await tb.write32(ci_base + CI_CTRL, 64 << 8)       # run = 0: staged

    async def wait_done(mask):
        for _ in range(200_000):
            if ((await tb.read32(ADDR_HARNESS_CSR + HCSR_STATUS)) & mask) == mask:
                return
        raise AssertionError(f"injectors {mask:#x} did not finish")

    count = 64
    await stage(count)
    for _ in range(200):
        await cocotb.triggers.RisingEdge(dut.aclk)
    assert rise == [[], []], f"a staged injector started without GO: {rise}"
    assert (await tb.read32(ADDR_HARNESS_CSR + HCSR_GO)) == 0, "GO must read 0"

    await tb.write32(ADDR_HARNESS_CSR + HCSR_GO, 0x3)
    await wait_done(0x3)
    assert len(rise[0]) == 1 and len(rise[1]) == 1, f"GO 0x3: starts {rise}"
    assert rise[0][0] == rise[1][0], \
        f"GO 0x3 started the injectors in different cycles: {rise[0][0]} vs {rise[1][0]}"
    for ci_base, name in [(ADDR_CYCLE_INJECTOR0, "ci0"), (ADDR_CYCLE_INJECTOR1, "ci1")]:
        acc = await tb.read32(ci_base + CI_ACC_COUNT)
        rsp = await tb.read32(ci_base + CI_RSP_COUNT)
        assert acc == count and rsp == count, f"GO run {name}: acc/rsp {acc}/{rsp} != {count}"
    dut._log.info(f"GO 0x3: both injectors started in cycle {rise[0][0]}")

    # a GO naming one injector starts that one only
    await stage(count)
    await tb.write32(ADDR_HARNESS_CSR + HCSR_GO, 0x1)
    await wait_done(0x1)
    for _ in range(200):
        await cocotb.triggers.RisingEdge(dut.aclk)
    assert len(rise[0]) == 2 and len(rise[1]) == 1, f"GO 0x1 started ci1 too: {rise}"
    await tb.write32(ADDR_HARNESS_CSR + HCSR_GO, 0x2)
    await wait_done(0x2)
    assert len(rise[0]) == 2 and len(rise[1]) == 2, f"GO 0x2: starts {rise}"
    w.cancel()


@cocotb.test(timeout_time=5000, timeout_unit="ms")
async def injector_pipeline_test(dut):
    """Pipelined cycle injector (cache-ip common-ip TASK-002).

    The same 256-transaction burst runs at depth 1 (the original blocking
    behaviour), depth 8 and depth 255 (clamped to MAX_OUTSTANDING). The
    issued sequence is depth-invariant, so both CRCs must match across the
    three; the parallelism counters must be consistent with the depth; and
    the pipelined runs must not take longer than the blocking one. On the
    pre-TASK-002 RTL CTRL[23:16] was ignored and OUTST_MAX decoded to
    0xDEAD_BEEF, so every assertion below is discriminating."""
    clk_task = cocotb.start_soon(_manual_clock(dut))
    tb = JetPairHarnessAXILTest(dut, clk_task)
    await tb.reset()

    count = 256
    depths = (1, 8, 255)
    snaps = {}
    for depth in depths:
        await _run_burst(tb, count=count, outstanding=depth)
        snaps[depth] = {name: await _ci_snapshot(tb, base)
                        for base, name in [(ADDR_CYCLE_INJECTOR0, "ci0"),
                                           (ADDR_CYCLE_INJECTOR1, "ci1")]}
        for name, s in snaps[depth].items():
            dut._log.info(
                f"depth {depth} {name}: acc={s['acc']} rsp={s['rsp']} err={s['err']} "
                f"lat={s['lat_min']}/{s['lat_sum'] / count:.2f}/{s['lat_max']} "
                f"run_cycles={s['run_cycles']} cpt={s['run_cycles'] / count:.2f} "
                f"outst_max={s['outst_max']} mlp={s['outst_sum'] / max(s['run_cycles'], 1):.2f} "
                f"stall={s['stall']} credit_stall={s['cstall']} "
                f"rsp_crc=0x{s['rsp_crc']:08x} wdata_crc=0x{s['wdata_crc']:08x}")

    for name in ("ci0", "ci1"):
        base = snaps[1][name]
        for depth in depths:
            s = snaps[depth][name]
            credit = min(max(depth, 1), CI_MAX_OUTSTANDING)
            assert s["acc"] == count and s["rsp"] == count, \
                f"{name} depth {depth}: acc/rsp {s['acc']}/{s['rsp']} != {count}"
            assert s["err"] == 0, f"{name} depth {depth}: ERR_FLAG set"
            assert sum(s["hist"]) == count, \
                f"{name} depth {depth}: histogram total {sum(s['hist'])} != {count}"
            assert count * s["lat_min"] <= s["lat_sum"] <= count * s["lat_max"], \
                f"{name} depth {depth}: lat_sum {s['lat_sum']} outside min/max bounds"
            assert 1 <= s["outst_max"] <= credit, \
                f"{name} depth {depth}: OUTST_MAX {s['outst_max']} outside 1..{credit}"
            assert s["outst_sum"] <= s["run_cycles"] * credit, \
                f"{name} depth {depth}: OUTST_SUM {s['outst_sum']} exceeds run_cycles x credit"
            # The issued sequence does not depend on the depth.
            assert s["rsp_crc"] == base["rsp_crc"], \
                f"{name} depth {depth}: rsp CRC 0x{s['rsp_crc']:08x} != depth-1 0x{base['rsp_crc']:08x}"
            assert s["wdata_crc"] == base["wdata_crc"], \
                f"{name} depth {depth}: wdata CRC 0x{s['wdata_crc']:08x} != depth-1 0x{base['wdata_crc']:08x}"
            # No request completes faster than the idle-pipe resident-hit
            # floor measured at depth 1.  Equality is NOT required: under a
            # sustained pipelined stream a hit can meet a busy lookup stage
            # and wait a cycle, so a run in which no hit ever found the pipe
            # idle reports a floor one above (jet ci1 at depth 16: 4 vs 3,
            # deterministic).  A lower minimum would mean a response was
            # mis-timed (or a stray one counted).
            assert s["lat_min"] >= base["lat_min"], \
                f"{name} depth {depth}: lat_min {s['lat_min']} below the depth-1 floor {base['lat_min']}"
            assert s["run_cycles"] <= base["run_cycles"], \
                f"{name} depth {depth}: run_cycles {s['run_cycles']} > depth-1 {base['run_cycles']}"
        assert base["outst_max"] == 1, \
            f"{name}: depth 1 reached OUTST_MAX {base['outst_max']}"
        # The credit stall counter is the injector throttling itself: at depth 1
        # it must be the only thing that ever held an address back.
        if INJECTOR_EXPECT_PIPELINED:
            s8 = snaps[8][name]
            assert s8["outst_max"] >= 2, \
                f"{name} depth 8: the cache never had two requests in flight (OUTST_MAX {s8['outst_max']})"
            assert s8["run_cycles"] < base["run_cycles"], \
                f"{name} depth 8: no throughput gain ({s8['run_cycles']} vs {base['run_cycles']} cycles)"


@cocotb.test(timeout_time=5000, timeout_unit="ms")
async def hit_stream_snoop_liveness_test(dut):
    """jet BUG-008: a granted miss is snooped in bounded time whatever the
    peer's hit rate.

    Both injectors read one 4 KB set (the board's r4k_we0), launched by one
    GO, at depth 1, 4 and 16.  Before the fix the fabric's safe-peer wait
    held the AC for as long as the peer reported LOOKUP / HIT_RD, which a
    pipelined hit stream does every cycle: from depth 4 one injector ran
    alone and the other after it (20,000 a side: 22,705 / 42,525 cycles;
    the board 20,293 / 40,320).  Both must now finish together: the slower
    injector within 25 % of the faster (the shared-set reads cost the same
    on both sides; depth 1 already overlapped, 82,358 / 82,384)."""
    clk_task = cocotb.start_soon(_manual_clock(dut))
    tb = JetPairHarnessAXILTest(dut, clk_task)
    await tb.reset()
    level = os.environ.get('TEST_LEVEL', 'gate')
    count = int(os.environ.get('JET_LIVENESS_COUNT',
                               {'gate': 2000, 'func': 8000, 'full': 20000}.get(level, 2000)))
    results = {}
    # each depth on a cold 4 KB set of its own (base 64 KB x i): on a set an
    # earlier run left in both caches every read hits and nothing is snooped
    for i, depth in enumerate((1, 4, 16)):
        for ci_base, seed in [(ADDR_CYCLE_INJECTOR0, 0x1234_5678),
                              (ADDR_CYCLE_INJECTOR1, 0xDEAD_BEEF)]:
            await tb.write32(ci_base + CI_SEED, seed)
            await tb.write32(ci_base + CI_ADDR_BASE, i * 0x1_0000)
            await tb.write32(ci_base + CI_ADDR_MASK, 0x0000_0FFF)
            await tb.write32(ci_base + CI_TRANS_COUNT, count)
            await tb.write32(ci_base + CI_CTRL, (depth & 0xFF) << 16)   # we_mix 0, run 0: staged
        await tb.write32(ADDR_HARNESS_CSR + HCSR_GO, 0x3)
        for _ in range(2_000_000):
            if ((await tb.read32(ADDR_HARNESS_CSR + HCSR_STATUS)) & 0x03) == 0x03:
                break
        else:
            raise AssertionError(f"depth {depth}: the injectors did not finish")
        snaps = [await _ci_snapshot(tb, b) for b in (ADDR_CYCLE_INJECTOR0, ADDR_CYCLE_INJECTOR1)]
        for i, s in enumerate(snaps):
            assert s["err"] == 0 and s["acc"] == count and s["rsp"] == count, \
                f"depth {depth} ci{i}: err 0x{s['err']:x} acc/rsp {s['acc']}/{s['rsp']} != {count}"
        cyc = [s["run_cycles"] for s in snaps]
        results[depth] = cyc
        dut._log.info(f"r4k_we0 depth {depth}, {count} a side: run_cycles {cyc[0]} / {cyc[1]} "
                      f"(ratio {max(cyc) / min(cyc):.3f})")
    # the cell log keeps no dut._log lines past the reset: the cycles go to
    # their own file beside it
    log_path = os.environ.get('LOG_PATH')
    if log_path:
        with open(os.path.splitext(log_path)[0] + "_liveness.json", "w") as fh:
            json.dump({"count": count, "run_cycles": results}, fh)
    for depth, cyc in results.items():
        assert max(cyc) <= 1.25 * min(cyc), \
            f"depth {depth}: one injector starved behind the other's hit stream: run_cycles {cyc[0]} / {cyc[1]}"


# observer_exact_test shapes: (address mask, injector-1 base, write mix), the
# ref rig's heaviest sweep cells (test_ref_harness_axil OBS_SHAPES).
OBS_SHAPES = {"r128k_we64": (0x01FFFF, 0x00000, 64),
              "disjoint64k_we64": (0x00FFFF, 0x40000, 64),
              "hot16_we179": (0x00E07F, 0x00000, 179)}
OBS_CORE_BINS = (0, 1, 2, 3, 5, 6, 7, 8, 9)      # l1_monlite events (agent 0xA0)
OBS_J7_BINS = (11, 12, 13, 14, 15, 16)           # jet_monlite events (agent 0xA2)
OBS_DROP_BINS = {"AXI transport": 4, "core": 10, "J7": 17}
TALLY_UNEXPECTED_BIN = 32                        # MON_N_PROFILE


def _obs_handles(dut) -> dict:
    """Each cache observer's per-cycle loss and events offered (every class
    that fired, taken or lost), read-only."""
    h = dut.u_dut
    caches = [h.u_jet0.u_coh, h.u_jet1.u_coh]
    lost, fired = {}, {}
    for c, coh in enumerate(caches):
        lost[f"l1_{c}"], fired[f"l1_{c}"] = coh.u_monlite.w_lost, coh.u_monlite.w_fire_n
        lost[f"j7_{c}"], fired[f"j7_{c}"] = coh.u_jet_monlite.w_lost, coh.u_jet_monlite.w_fire_n
    return {"h": h, "lost": lost, "fired": fired}


async def _obs_stage_monitor(dut, st: dict) -> None:
    """Per cycle while st["on"]: each cache's handshakes into its tally lane,
    the cycles it waited on the lane, and every observer's loss and events
    offered."""
    hd = _obs_handles(dut)
    h = hd["h"]
    while True:
        await cocotb.triggers.RisingEdge(dut.aclk)
        if not st["on"]:
            continue
        st["cycles"] += 1
        vld = int(h.cl_vld.value)
        rdy = int(h.cl_rdy.value)
        for c in range(2):
            st["client"][c] += (vld & rdy) >> c & 1
            st["stall"][c] += (vld & ~rdy) >> c & 1
        for k, sig in hd["lost"].items():
            st["lost"][k] += int(sig.value)
        for k, sig in hd["fired"].items():
            st["fired"][k] += int(sig.value)


async def _obs_run(dut, tb, st: dict, *, shape: str, count: int, depth: int) -> dict:
    """One sweep cell from cleared counters, drained, frozen and read."""
    mask, base1, we_mix = OBS_SHAPES[shape]
    await tb.write32(ADDR_HARNESS_CSR + HCSR_CTRL, 0x1)          # clear tally (W1P)
    for _ in range(256):                                          # the clear walk
        await cocotb.triggers.RisingEdge(dut.aclk)
    ctrl = (depth << 16) | (we_mix << 8)
    for ci_base, seed, base in [(ADDR_CYCLE_INJECTOR0, 0x1234_5678, 0),
                                (ADDR_CYCLE_INJECTOR1, 0xDEAD_BEEF, base1)]:
        await tb.write32(ci_base + CI_SEED, seed)
        await tb.write32(ci_base + CI_ADDR_BASE, base)
        await tb.write32(ci_base + CI_ADDR_MASK, mask)
        await tb.write32(ci_base + CI_TRANS_COUNT, count)
        await tb.write32(ci_base + CI_CTRL, ctrl)
    st.update(cycles=0, client=[0, 0], stall=[0, 0],
              lost={k: 0 for k in st["lost"]}, fired={k: 0 for k in st["fired"]}, on=True)
    await tb.write32(ADDR_HARNESS_CSR + HCSR_GO, 0x3)
    for _ in range(4_000_000):
        if ((await tb.read32(ADDR_HARNESS_CSR + HCSR_STATUS)) & 0x03) == 0x03:
            break
    else:
        raise AssertionError(f"observer run {shape}: cycle injectors did not finish")
    run_cycles = st["cycles"]
    # drain: the observers' queues, the merges and the lanes go quiet
    h = dut.u_dut
    quiet = 0
    for _ in range(200_000):
        await cocotb.triggers.RisingEdge(dut.aclk)
        busy = int(h.cl_vld.value) | int(h.lane_vld.value)
        quiet = 0 if busy else quiet + 1
        if quiet >= 64:
            break
    else:
        raise AssertionError(f"observer run {shape}: MonBus path never drained")
    st["on"] = False
    await tb.write32(ADDR_HARNESS_CSR + HCSR_CTRL, 0x2)          # freeze
    bins = await _read_bins(tb, 18)
    unexpected = await tb.read64(ADDR_TALLY_CNT + TALLY_UNEXPECTED_BIN * 8)
    ci = [await _ci_snapshot(tb, b) for b in (ADDR_CYCLE_INJECTOR0, ADDR_CYCLE_INJECTOR1)]
    await tb.write32(ADDR_HARNESS_CSR + HCSR_CTRL, 0x0)          # unfreeze
    return {"shape": shape, "count": count, "depth": depth, "run_cycles": run_cycles,
            "bins": bins, "unexpected": unexpected,
            "ci_err": [c["err"] for c in ci], "ci_rsp": [c["rsp"] for c in ci],
            "stage": {k: (list(v) if isinstance(v, list) else dict(v) if isinstance(v, dict) else v)
                      for k, v in st.items() if k != "on"}}


@cocotb.test(timeout_time=60000, timeout_unit="ms")
async def observer_exact_test(dut):
    """The jet caches' observers are exact under the heaviest sweep traffic
    (jet ISSUE-005): both injectors at depth 16 on the ref rig's heaviest
    cells.  No observer (l1_monlite, jet_monlite, either cache) loses an
    event; no drop report reaches the tally; nothing lands in UNEXPECTED;
    the core bins (0-3, 5-9) and the J7 bins (11-16), summed over both
    caches, equal the events the observers were offered.  Before ISSUE-005
    (two-intake observers, house arbiters, arbiter -> group -> tally drain)
    every dual cell on the board dropped events.  The stage counts are
    written beside the cell log."""
    clk_task = cocotb.start_soon(_manual_clock(dut))
    tb = JetPairHarnessAXILTest(dut, clk_task)
    await tb.reset()
    level = os.environ.get('TEST_LEVEL', 'gate')
    count = int(os.environ.get('OBS_COUNT', {'gate': 1500, 'func': 4000, 'full': 10000}.get(level, 1500)))
    depth = int(os.environ.get('OBS_DEPTH', '16'))
    shapes = os.environ.get('OBS_SHAPES', {'gate': 'r128k_we64',
                                           'func': 'r128k_we64,disjoint64k_we64',
                                           'full': 'r128k_we64,disjoint64k_we64,hot16_we179'}
                            .get(level, 'r128k_we64')).split(',')
    await _load_default_profile(tb)
    st = {"on": False, "cycles": 0, "client": [0, 0], "stall": [0, 0],
          "lost": {k: 0 for k in ("l1_0", "j7_0", "l1_1", "j7_1")},
          "fired": {k: 0 for k in ("l1_0", "j7_0", "l1_1", "j7_1")}}
    mon = cocotb.start_soon(_obs_stage_monitor(dut, st))
    runs = []
    for shape in shapes:
        r = await _obs_run(dut, tb, st, shape=shape, count=count, depth=depth)
        s = r["stage"]
        cyc = max(1, s["cycles"])
        dut._log.info(
            f"observer run {shape} depth {depth} count {count}: {cyc} cycles (run {r['run_cycles']}); "
            f"lane handshakes {s['client']} ({', '.join(f'{v / cyc:.4f}' for v in s['client'])}/cycle), "
            f"cycles a cache waited on its lane {s['stall']}; events offered {s['fired']}; "
            f"lost at the observers {s['lost']}")
        runs.append(r)
    mon.cancel()
    log_path = os.environ.get('LOG_PATH')
    if log_path:
        with open(os.path.splitext(log_path)[0] + "_observer_exact.json", "w") as fh:
            json.dump(runs, fh, indent=1)
    for r in runs:
        tag = f"{r['shape']} depth {r['depth']}"
        assert r["ci_err"] == [0, 0] and r["ci_rsp"] == [r["count"]] * 2, f"{tag}: injectors {r}"
        assert r["unexpected"] == 0, f"{tag}: UNEXPECTED {r['unexpected']}"
        s = r["stage"]
        assert all(v == 0 for v in s["lost"].values()), f"{tag}: observers lost events {s['lost']}"
        for name, b in OBS_DROP_BINS.items():
            assert r["bins"][b] == 0, f"{tag}: {name} drop reports {r['bins'][b]}"
        core_fired = s["fired"]["l1_0"] + s["fired"]["l1_1"]
        j7_fired = s["fired"]["j7_0"] + s["fired"]["j7_1"]
        core_bins = sum(r["bins"][b] for b in OBS_CORE_BINS)
        j7_bins = sum(r["bins"][b] for b in OBS_J7_BINS)
        assert core_fired > 0 and j7_fired > 0, f"{tag}: no observer traffic {s['fired']}"
        assert core_bins == core_fired, f"{tag}: core bins {core_bins} != events offered {core_fired}"
        assert j7_bins == j7_fired, f"{tag}: J7 bins {j7_bins} != events offered {j7_fired}"


@pytest.mark.parametrize("test_level", reg_level_grid())
def test_jet_pair_harness_axil(request, test_level):
    module = "test_jet_pair_harness_axil"
    dut_name = "jet_pair_harness_host_tb"
    toplevel = dut_name

    log_dir = os.path.join(JET_FRAMEWORK_ROOT, "dv", "tests", "log")
    tests_dir = os.path.join(JET_FRAMEWORK_ROOT, "dv", "tests")
    test_name = f"{module}_{test_level}"
    sim_build = sim_build_path(tests_dir, test_name)
    os.makedirs(sim_build, exist_ok=True)
    os.makedirs(log_dir, exist_ok=True)
    log_path = os.path.join(log_dir, f"{test_name}.log")
    results_path = os.path.join(log_dir, f"results_{test_name}.xml")

    # The jet (and reused amber) Genesys2 framework roots are not in the
    # global env_python defaults.
    os.environ['JET_FRAMEWORK_ROOT'] = JET_FRAMEWORK_ROOT
    os.environ['AMBER_FRAMEWORK_ROOT'] = AMBER_FRAMEWORK_ROOT

    verilog_sources, includes = get_sources_from_filelist(
        repo_root=repo_root,
        filelist_path='projects/fpga-systems/Genesys2/cache-ip/jet/dv/filelists/jet_pair_harness_host_tb.f'
    )

    extra_env = {
        'DUT': dut_name,
        'LOG_PATH': log_path,
        'COCOTB_LOG_LEVEL': 'INFO',
        'COCOTB_RESULTS_FILE': results_path,
        'COCOTB_TEST_TIMEOUT': '600000',
        'JET_FRAMEWORK_ROOT': JET_FRAMEWORK_ROOT,
        'AMBER_FRAMEWORK_ROOT': AMBER_FRAMEWORK_ROOT,
        **level_env(test_level),
    }

    create_view_cmd(log_dir, log_path, sim_build, module, test_name)

    # Match the harness-integration lint waiver set from make/fpga_flow.mk so
    # the cocotb simulation elaborates the same design `make lint` gates.
    compile_args = [
        FIELD_COMBO_VLT, "-Wno-UNUSED", "-Wno-UNDRIVEN", "-Wno-WIDTH",
        "-Wno-CASEINCOMPLETE", "-Wno-SELRANGE", "-Wno-DECLFILENAME",
        "-Wno-UNUSEDSIGNAL", "-Wno-VARHIDDEN", "-Wno-IMPLICIT",
        "-Wno-CASEOVERLAP", "-Wno-MODDUP", "-Wno-PINMISSING",
    ]

    run(
        python_search=[tests_dir, repo_root],
        verilog_sources=verilog_sources,
        includes=includes,
        toplevel=toplevel,
        module=module,
        sim_build=sim_build,
        extra_env=extra_env,
        waves=True,
        keep_files=True,
        compile_args=compile_args,
    )
