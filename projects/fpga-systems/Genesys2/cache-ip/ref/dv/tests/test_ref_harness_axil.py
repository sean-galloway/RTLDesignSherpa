# SPDX-License-Identifier: MIT
# SPDX-FileCopyrightText: 2026 sean galloway
#
# Module: test_ref_harness_axil
# Purpose: Drive ref_harness's direct AXIL4-Lite host interface with the house
#   AXIL4 master BFM, bypassing the UART bridge (cache-ip common-ip TASK-003).
#   The reference rig is the jet pair harness with the vendored OpenHW HPDcache
#   in the cache slot behind injector 0, a null responder behind injector 1 and
#   no MonBus tally (its three apertures are stubs) for REF_CACHE_SEL 0-2, so
#   there this is the jet AXIL test minus the tally checks: aperture probe,
#   smoke (counts and CRCs), injector latency instrumentation and the
#   pipelined-depth run. The pair selections (3: jet-prime pair fabric; 4 and
#   5: onyx, read alongside the snoop / deferred -- onyx TASK-001) carry two
#   jet-primes and a real tally chain, and 4 and 5 expose onyx's six exact
#   counters at harness CSR 0x020-0x034; the smoke checks those.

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


REF_FRAMEWORK_ROOT = os.path.join(
    repo_root, "projects", "fpga-systems", "Genesys2", "cache-ip", "ref")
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
HCSR_ONYX_CNT0 = 0x20       # six onyx counters, 0x20..0x34 (REF_CACHE_SEL 4/5; 0 elsewhere)
HCSR_ONYX_CNT_CU_DT = 0x5C  # onyx's corner counters (SEL 4/5; 0 elsewhere): CleanUnique slots that ended with data
HCSR_ONYX_CNT_OLD_WB = 0x60 # ... and cache writes first presented on a line a slot still gathers
HCSR_ONYX_MON_CTRL = 0x38   # the onyx observer's masks: [0] enable [1] error [2] perf [5:4] port mask [31:16] class mask
HCSR_ONYX_MON_MASK = 0x3C   # [15:0] packet-type mask, [31:16] error-code mask
HCSR_ONYX_MON_WIN_LOW = 0x14    # the observer's inclusive address window (CTRL[3] enables)
HCSR_ONYX_MON_WIN_HIGH = 0x18
# the IO doorbell (onyx TASK-001 step 7): one single-beat access on onyx's
# ACE-Lite IO port per IO_CTRL.go; IO_STATUS[31] (absent) reads 1 without onyx
HCSR_IO_ADDR = 0x40
HCSR_IO_WDATA_LO = 0x44
HCSR_IO_WDATA_HI = 0x48
HCSR_IO_CTRL = 0x4C             # [0] go (W1) [1] write [2] shareable [15:8] wstrb
HCSR_IO_STATUS = 0x50           # [0] busy [1] done [3:2] resp [31] absent
HCSR_IO_RDATA_LO = 0x54
HCSR_IO_RDATA_HI = 0x58
# basalt TASK-001 step 6: the memory read latency (SEL 4 to 6; [31] reads 1
# where the stage is built), the memory port's AR / AW handshake counts, and
# basalt's sixteen counters through a select (SEL 6; [31] reads 1 there)
HCSR_MEM_LAT = 0x68
HCSR_MEM_CNT_RD = 0x6C
HCSR_MEM_CNT_WR = 0x70
HCSR_L2_CNT_SEL = 0x74
HCSR_L2_CNT = 0x78
L2_CNT_SEL_L2_MON_LOST = 16     # L2_CNT_SEL 16 / 17: the observers' lost-event counts (basalt, onyx)
L2_CNT_SEL_ONYX_MON_LOST = 17
HCSR_L2_MON_CTRL = 0x1C   # basalt's observer: [0] enable [1] error [2] perf [3] window [31:16] class mask
HCSR_L2_MON_MASK = 0x7C   # [15:0] packet-type mask, [31:16] error-code mask
L2_MON_CTRL_RESET = 0x00FF_0007   # enabled, the eight per-transaction classes masked, 8-10 open
# basalt's observer classes (agent 0x00A4, codes 0x30-0x3A) and the ref-l2
# profile's bins: 26 + code[3:0]; the drop report is bin 37
L2_MON_CLASSES = ("RD_HIT", "RD_MISS", "WR_ALLOC", "WR_MERGE", "PASS", "EVICT", "FILL",
                  "VICTIM", "VICT_ERR", "MSHR_FULL", "VICT_FULL")
L2_MON_BIN0 = 26
L2_MON_DROP_BIN = 37
# the jet-prime caches' bins in the ref-onyx / ref-l2 profiles (both caches
# share the agent ids): core l1_monlite 0-3, 5-9 (bin 4 is the transport
# observers' drop report), its drop report 10; J7 19-24, its drop report 25
CACHE_CORE_BINS = (0, 1, 2, 3, 5, 6, 7, 8, 9)
CACHE_CORE_DROP_BIN = 10
CACHE_J7_BINS = (19, 20, 21, 22, 23, 24)
CACHE_J7_DROP_BIN = 25
L2_CNT_NAMES = ("rd_hit", "rd_miss", "wr_alloc", "wr_hit", "wr_merge", "pass_rd", "pass_wr",
                "evict_dev", "mem_rd", "mem_wr", "mshr_full", "vict_full", "repl_fallback",
                "vict_err", "mshr_occ_sum", "mshr_occ_max")
ONYX_MON_CTRL_RESET = 0x007D_0007   # everything enabled, the six per-transaction classes masked, LOCK_WAIT open
ONYX_MON_BIN = {"TXN_START": 11, "MEM_READ": 12, "GATHER_DONE": 13, "READ_WASTED": 14,
                "ABSORB": 15, "WRITEBACK": 16, "DROP": 17}   # the ref-onyx profile's bins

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
TALLY_UNEXPECTED_BIN = 48   # the catch-all bin (N_PROFILE 48 in this rig): jet_tally_cnt48_regmap UNEXPECTED at 0x180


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


class RefHarnessAXILTest(TBBase):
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
    tb = RefHarnessAXILTest(dut, clk_task)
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


@cocotb.test(timeout_time=5000, timeout_unit="ms")
async def smoke_test(dut):
    """Run the jet_board.py smoke sequence in simulation against the
    reference cache (ci0) and the null responder (ci1)."""
    clk_task = cocotb.start_soon(_manual_clock(dut))
    tb = RefHarnessAXILTest(dut, clk_task)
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

    for ci_base, seed, ci_addr_base in [(ADDR_CYCLE_INJECTOR0, 0x1234_5678, base),
                                  (ADDR_CYCLE_INJECTOR1, 0xDEAD_BEEF, base1)]:
        await tb.write32(ci_base + CI_SEED, seed)
        await tb.write32(ci_base + CI_ADDR_BASE, ci_addr_base)
        await tb.write32(ci_base + CI_ADDR_MASK, mask)
        await tb.write32(ci_base + CI_TRANS_COUNT, count)
        ctrl = (64 << 8) | 0x00
        await tb.write32(ci_base + CI_CTRL, ctrl)

    # Start both injectors
    await tb.write32(ADDR_CYCLE_INJECTOR0 + CI_CTRL, (64 << 8) | 0x01)
    await tb.write32(ADDR_CYCLE_INJECTOR1 + CI_CTRL, (64 << 8) | 0x01)

    # Poll for done with a generous but bounded timeout.
    max_cycles = 500_000
    done = False
    for _ in range(max_cycles):
        status = await tb.read32(ADDR_HARNESS_CSR + HCSR_STATUS)
        done0 = bool(status & 0x01)
        done1 = bool(status & 0x02)
        if done0 and done1:
            done = True
            break
    assert done, f"cycle injectors did not finish within {max_cycles} cycles"

    # Read injector status and CRCs
    status0 = await tb.read32(ADDR_CYCLE_INJECTOR0 + CI_STATUS)
    status1 = await tb.read32(ADDR_CYCLE_INJECTOR1 + CI_STATUS)
    err0 = await tb.read32(ADDR_CYCLE_INJECTOR0 + CI_ERR_FLAG)
    err1 = await tb.read32(ADDR_CYCLE_INJECTOR1 + CI_ERR_FLAG)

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

    # REF_CACHE_SEL 0-2: no tally, the apertures are stubs that read 0.
    # 3-5: the pair block's tally counts the two caches' observers, so the
    # bins carry the smoke's cache events; 4-5 add onyx's exact counters.
    sel = int(os.environ.get('REF_CACHE_SEL', '0'))
    bins = [await tb.read64(ADDR_TALLY_CNT + i * 8) for i in range(8)]
    if sel < 3:
        assert sum(bins) == 0, f"tally stub returned non-zero: {bins}"
    else:
        assert sum(bins) > 0, f"pair-block tally saw no cache event: {bins}"
    onyx = [await tb.read32(ADDR_HARNESS_CSR + HCSR_ONYX_CNT0 + 4 * i) for i in range(6)]
    txn, supplied, mem_read, read_wasted, absorb, wb = onyx
    dut._log.info(f"onyx counters (SEL {sel}): txn={txn} supplied={supplied} mem_read={mem_read} "
                  f"read_wasted={read_wasted} absorb={absorb} wb={wb}")
    cu_dt = await tb.read32(ADDR_HARNESS_CSR + HCSR_ONYX_CNT_CU_DT)
    old_wb = await tb.read32(ADDR_HARNESS_CSR + HCSR_ONYX_CNT_OLD_WB)
    dut._log.info(f"onyx corner counters (SEL {sel}): cu_dt={cu_dt} old_wb={old_wb}")
    if sel < 4:
        assert onyx == [0] * 6, f"onyx counters must read 0 without onyx: {onyx}"
        assert (cu_dt, old_wb) == (0, 0), f"onyx corner counters must read 0 without onyx: {cu_dt}, {old_wb}"
    else:
        assert cu_dt <= supplied, f"cu_dt {cu_dt} > supplied {supplied}: a CU-with-data is a supplied line"
        assert txn > 0 and mem_read > 0, f"onyx counted no transactions: {onyx}"
        if sel in (4, 6):
            # the read alongside the snoop: every supplied line is a wasted read
            assert read_wasted == supplied, f"SEL 4: wasted {read_wasted} != supplied {supplied}"
        else:
            # the read deferred: never a wasted one
            assert read_wasted == 0, f"SEL 5: wasted {read_wasted} != 0"
    # The reference cache answered every request of injector 0 and the null
    # responder every request of injector 1.
    for ci_base, name in [(ADDR_CYCLE_INJECTOR0, "ci0"), (ADDR_CYCLE_INJECTOR1, "ci1")]:
        acc = await tb.read32(ci_base + CI_ACC_COUNT)
        rsp = await tb.read32(ci_base + CI_RSP_COUNT)
        assert acc == count and rsp == count, f"{name}: acc/rsp {acc}/{rsp} != {count}"
    # Data integrity through the reference cache: a read-only burst (we_mix
    # 0) over the written region on a fixed seed reads a deterministic
    # image, so two back-to-back runs must report the same read CRC, and a
    # write-free run cannot change it.
    crcs = []
    for _ in range(2):
        await tb.write32(ADDR_CYCLE_INJECTOR0 + CI_SEED, 0x0BAD_CAFE)
        await tb.write32(ADDR_CYCLE_INJECTOR0 + CI_ADDR_BASE, base)
        await tb.write32(ADDR_CYCLE_INJECTOR0 + CI_ADDR_MASK, mask)
        await tb.write32(ADDR_CYCLE_INJECTOR0 + CI_TRANS_COUNT, count)
        await tb.write32(ADDR_CYCLE_INJECTOR0 + CI_CTRL, 0)
        await tb.write32(ADDR_CYCLE_INJECTOR0 + CI_CTRL, 0x01)
        for _ in range(max_cycles):
            if (await tb.read32(ADDR_HARNESS_CSR + HCSR_STATUS)) & 0x01:
                break
        lo = await tb.read32(ADDR_CYCLE_INJECTOR0 + CI_RSP_CRC_LO)
        hi = await tb.read32(ADDR_CYCLE_INJECTOR0 + CI_RSP_CRC_HI)
        crcs.append((hi << 32) | lo)
        assert (await tb.read32(ADDR_CYCLE_INJECTOR0 + CI_ERR_FLAG)) == 0, "ci0 error flag on the read-only run"
    dut._log.info(f"ci0 read-only CRCs: {[hex(c) for c in crcs]}")
    assert crcs[0] == crcs[1], "read-only re-run of the same stream changed its CRC"

    # The onyx observer's mask layers (onyx ISSUE-001): the CSR resets to
    # "everything enabled, the per-transaction classes masked" in every
    # selection; with onyx present, opening one class transmits exactly that
    # class -- its bin equals its counter (or the observer reported the loss)
    # and the masked classes' bins stay at zero.
    mon_ctrl = await tb.read32(ADDR_HARNESS_CSR + HCSR_ONYX_MON_CTRL)
    mon_mask = await tb.read32(ADDR_HARNESS_CSR + HCSR_ONYX_MON_MASK)
    assert mon_ctrl == ONYX_MON_CTRL_RESET, f"ONYX_MON_CTRL reset 0x{mon_ctrl:08x} != 0x{ONYX_MON_CTRL_RESET:08x}"
    assert mon_mask == 0, f"ONYX_MON_MASK reset 0x{mon_mask:08x} != 0"
    for off in (HCSR_ONYX_MON_WIN_LOW, HCSR_ONYX_MON_WIN_HIGH):
        v = await tb.read32(ADDR_HARNESS_CSR + off)
        assert v == 0, f"ONYX_MON_WIN at 0x{off:02x} reset 0x{v:08x} != 0"
    if sel >= 4:
        await _load_onyx_profile(tb)
        # open TXN_START (code 0x20) and MEM_READ (0x23) only; on the warm
        # shared set the deferred read (SEL 5) issues no memory read at all
        # (every line a peer supplies), so TXN_START is the class that fires
        open_two = ((0xFFFF & ~((1 << 0) | (1 << 3))) << 16) | 0x7
        await tb.write32(ADDR_HARNESS_CSR + HCSR_ONYX_MON_CTRL, open_two)
        assert (await tb.read32(ADDR_HARNESS_CSR + HCSR_ONYX_MON_CTRL)) == open_two
        await tb.write32(ADDR_HARNESS_CSR + HCSR_CTRL, 0x1)      # clear the tally and the counters
        await _run_burst(tb, count)
        for _ in range(64):
            await tb.read32(ADDR_HARNESS_CSR + HCSR_STATUS)       # let the chain drain
        await tb.write32(ADDR_HARNESS_CSR + HCSR_CTRL, 0x2)      # freeze
        bins = await _read_bins(tb, 18)
        txn = await tb.read32(ADDR_HARNESS_CSR + HCSR_ONYX_CNT0)
        mem_read = await tb.read32(ADDR_HARNESS_CSR + HCSR_ONYX_CNT0 + 4 * 2)
        dut._log.info(f"onyx observer, TXN_START + MEM_READ only: bins 11-17 {bins[11:18]} "
                      f"counters txn={txn} mem_read={mem_read}")
        assert txn > 0, "the masked burst allocated no transaction"
        for name in ("GATHER_DONE", "READ_WASTED", "ABSORB", "WRITEBACK"):
            assert bins[ONYX_MON_BIN[name]] == 0, f"masked class {name} reached the tally: {bins[ONYX_MON_BIN[name]]}"
        for name, cnt_ in (("TXN_START", txn), ("MEM_READ", mem_read)):
            b = bins[ONYX_MON_BIN[name]]
            assert b <= cnt_, f"{name} bin {b} above its counter {cnt_}"
            assert b == cnt_ or bins[ONYX_MON_BIN["DROP"]] > 0, \
                f"{name} bin {b} short of its counter {cnt_} with no drop report"
        # The content filter: TXN_START alone through an address window on
        # the upper half of the 4 KB region transmits exactly the grants whose
        # line falls in the window (counted here from the observer's grant
        # tap, so the check holds at any seed); the whole address space
        # transmits them all.
        open_txn = ((0xFFFF & ~(1 << 0)) << 16) | 0x7
        results = {}
        mon = dut.u_dut.gen_ref_jetpp.gen_onyx.u_onyx.u_mon
        win_cnt = {"lo": 0, "hi": 0, "n": 0}

        async def _count_in_window():
            while True:
                await cocotb.triggers.RisingEdge(dut.aclk)
                if int(mon.evt_grant_i.value):
                    addr = int(mon.evt_grant_addr_i.value)
                    if win_cnt["lo"] <= addr <= win_cnt["hi"]:
                        win_cnt["n"] += 1
        win_task = cocotb.start_soon(_count_in_window())
        for name, lo, hi in (("upper half", 0x800, 0xFFF), ("everything", 0x0, 0xFFFF_FFFF)):
            await tb.write32(ADDR_HARNESS_CSR + HCSR_ONYX_MON_WIN_LOW, lo)
            await tb.write32(ADDR_HARNESS_CSR + HCSR_ONYX_MON_WIN_HIGH, hi)
            await tb.write32(ADDR_HARNESS_CSR + HCSR_ONYX_MON_CTRL, open_txn | (1 << 3))
            assert (await tb.read32(ADDR_HARNESS_CSR + HCSR_ONYX_MON_WIN_LOW)) == lo
            assert (await tb.read32(ADDR_HARNESS_CSR + HCSR_ONYX_MON_WIN_HIGH)) == hi
            win_cnt.update(lo=lo, hi=hi, n=0)
            await tb.write32(ADDR_HARNESS_CSR + HCSR_CTRL, 0x1)
            await _run_burst(tb, count)
            for _ in range(64):
                await tb.read32(ADDR_HARNESS_CSR + HCSR_STATUS)
            await tb.write32(ADDR_HARNESS_CSR + HCSR_CTRL, 0x2)
            bins = await _read_bins(tb, 18)
            txn = await tb.read32(ADDR_HARNESS_CSR + HCSR_ONYX_CNT0)
            results[name] = (bins[ONYX_MON_BIN["TXN_START"]], txn, bins[ONYX_MON_BIN["DROP"]], win_cnt["n"])
            dut._log.info(f"onyx observer window {name} [0x{lo:x}, 0x{hi:x}]: TXN_START bin {results[name][0]} "
                          f"of {txn} transactions, {win_cnt['n']} granted in the window, "
                          f"drop reports {results[name][2]}")
            await tb.write32(ADDR_HARNESS_CSR + HCSR_CTRL, 0x0)
        win_task.cancel()
        b, txn, drops, inwin = results["upper half"]
        assert txn > 0, "the windowed burst allocated no transaction"
        assert b <= inwin and (b == inwin or drops > 0), \
            f"windowed TXN_START bin {b} != the {inwin} of {txn} grants in the window (drop reports {drops})"
        b, txn, drops, inwin = results["everything"]
        assert inwin == txn, f"whole-space window: {inwin} grants counted in it, {txn} transactions"
        assert b == txn or drops > 0, f"whole-space window: TXN_START bin {b} short of {txn} with no drop report"
        await tb.write32(ADDR_HARNESS_CSR + HCSR_ONYX_MON_CTRL, ONYX_MON_CTRL_RESET)
        await tb.write32(ADDR_HARNESS_CSR + HCSR_ONYX_MON_WIN_LOW, 0)
        await tb.write32(ADDR_HARNESS_CSR + HCSR_ONYX_MON_WIN_HIGH, 0)


    # The IO doorbell (onyx TASK-001 step 7, D1): the host's hand on onyx's
    # ACE-Lite IO port.  Without onyx the doorbell reads absent and nothing
    # moves; with onyx: a line of its own written and read back no-snoop and
    # ReadOnce, then a line the caches hold -- ReadOnce (a dirty holder
    # passes it and is absorbed), WriteUnique of a pattern (the holders
    # invalidate), ReadOnce and ReadNoSnoop read the pattern (it is in
    # memory and no cache kept a copy), a partial WriteUnique merges.
    st = await tb.read32(ADDR_HARNESS_CSR + HCSR_IO_STATUS)
    if sel < 4:
        assert st >> 31 == 1, f"IO_STATUS must read absent without onyx: 0x{st:08x}"
    else:
        assert st >> 31 == 0 and st & 0x3 == 0, f"IO_STATUS at rest with onyx: 0x{st:08x}"
        txn0 = await tb.read32(ADDR_HARNESS_CSR + HCSR_ONYX_CNT0)
        supplied0 = await tb.read32(ADDR_HARNESS_CSR + HCSR_ONYX_CNT0 + 4)
        a_out, p1 = 0x0002_0040, 0x0123_4567_89AB_CDEF
        assert (await _io_access(tb, write=True, shareable=False, addr=a_out, wdata=p1))["resp"] == 0
        assert (await _io_access(tb, write=False, shareable=False, addr=a_out))["data"] == p1, "ReadNoSnoop readback"
        assert (await _io_access(tb, write=False, shareable=True, addr=a_out))["data"] == p1, "ReadOnce readback (no holder)"
        a_in = 0x0000_0440
        r = await _io_access(tb, write=False, shareable=True, addr=a_in)
        assert r["resp"] == 0
        dut._log.info(f"io: ReadOnce of the cached line 0x{a_in:x} = 0x{r['data']:016x}")
        p2 = 0xFEED_FACE_0BAD_F00D
        assert (await _io_access(tb, write=True, shareable=True, addr=a_in, wdata=p2))["resp"] == 0
        assert (await _io_access(tb, write=False, shareable=True, addr=a_in))["data"] == p2, "ReadOnce after WriteUnique"
        assert (await _io_access(tb, write=False, shareable=False, addr=a_in))["data"] == p2, "ReadNoSnoop after WriteUnique"
        # a partial WriteUnique (the low word strobed): the port carries the
        # strobes through, but the rig's memory is block RAM with write
        # strobes disabled (USE_WSTRB 0: the caches only ever write whole
        # beats), so only the strobed bytes are checked here; the byte merge
        # itself is the pair rig's (onyx_pair_rig_tb scenario IoWriteUnique a)
        p3 = 0x0000_0000_CAFE_1234
        assert (await _io_access(tb, write=True, shareable=True, addr=a_in, wdata=p3, wstrb=0x0F))["resp"] == 0
        got = (await _io_access(tb, write=False, shareable=True, addr=a_in))["data"]
        assert got & 0xFFFF_FFFF == p3 & 0xFFFF_FFFF, f"ReadOnce after the partial WriteUnique: 0x{got:016x}"
        txn1 = await tb.read32(ADDR_HARNESS_CSR + HCSR_ONYX_CNT0)
        supplied1 = await tb.read32(ADDR_HARNESS_CSR + HCSR_ONYX_CNT0 + 4)
        dut._log.info(f"io: shareable accesses took {txn1 - txn0} transactions, {supplied1 - supplied0} supplied by a cache")
        assert txn1 - txn0 >= 6, f"the shareable IO accesses took no slots: {txn1 - txn0}"
        # the caches re-read the IO's line through the injector: a read-only
        # burst over the region still CRCs deterministically (the line they
        # fetch is the IO's, the same each time)
        crcs = []
        for _ in range(2):
            await tb.write32(ADDR_CYCLE_INJECTOR0 + CI_SEED, 0x0BAD_CAFE)
            await tb.write32(ADDR_CYCLE_INJECTOR0 + CI_ADDR_BASE, base)
            await tb.write32(ADDR_CYCLE_INJECTOR0 + CI_ADDR_MASK, mask)
            await tb.write32(ADDR_CYCLE_INJECTOR0 + CI_TRANS_COUNT, count)
            await tb.write32(ADDR_CYCLE_INJECTOR0 + CI_CTRL, 0)
            await tb.write32(ADDR_CYCLE_INJECTOR0 + CI_CTRL, 0x01)
            for _ in range(max_cycles):
                if (await tb.read32(ADDR_HARNESS_CSR + HCSR_STATUS)) & 0x01:
                    break
            lo = await tb.read32(ADDR_CYCLE_INJECTOR0 + CI_RSP_CRC_LO)
            hi = await tb.read32(ADDR_CYCLE_INJECTOR0 + CI_RSP_CRC_HI)
            crcs.append((hi << 32) | lo)
            assert (await tb.read32(ADDR_CYCLE_INJECTOR0 + CI_ERR_FLAG)) == 0, "ci0 error flag after the IO phase"
        assert crcs[0] == crcs[1], "read-only re-run after the IO phase changed its CRC"

def _onyx_profile():
    """The reference rig's ref-onyx profile (jet_board.build_ref_onyx_profile):
    the caches' core events in bins 0-10, onyx's classes (agent 0x00A3,
    onyx_pkg codes) in 11-18, the caches' J7 events (agent 0x00A2) in
    19-25.  Every key the rig emits has a bin (onyx_profile_unbinned_test)."""
    core = [(key, idx) for key, idx in _default_profile() if idx <= 10]
    j7 = [(key, idx + 8) for key, idx in _default_profile() if idx >= 11]
    return core + [
        (_key(0x00A3, 4, 4, 0x20), 11),  # TXN_START
        (_key(0x00A3, 4, 4, 0x23), 12),  # MEM_READ
        (_key(0x00A3, 4, 4, 0x22), 13),  # GATHER_DONE
        (_key(0x00A3, 4, 4, 0x24), 14),  # READ_WASTED
        (_key(0x00A3, 4, 4, 0x25), 15),  # ABSORB
        (_key(0x00A3, 4, 4, 0x26), 16),  # WRITEBACK
        (_key(0x00A3, 4, 0, 0x09), 17),  # onyx monlite drop report
        (_key(0x00A3, 4, 4, 0x27), 18),  # LOCK_WAIT
    ] + j7


def _l2_profile():
    """The reference rig's ref-l2 profile (jet_board.build_ref_l2_profile):
    ref-onyx's bins 0-25 and basalt's observer (agent 0x00A4) in 26-37,
    class code 0x30 + i in bin 26 + i, the drop report in 37."""
    return _onyx_profile() + [
        (_key(0x00A4, 4, 4, 0x30 + i), L2_MON_BIN0 + i) for i in range(len(L2_MON_CLASSES))
    ] + [(_key(0x00A4, 4, 0, 0x09), L2_MON_DROP_BIN)]


async def _io_access(tb, *, write: bool, shareable: bool, addr: int, wdata: int = 0,
                     wstrb: int = 0xFF, max_polls: int = 20000) -> dict:
    """One IO doorbell access: program, go, poll done, read back."""
    await tb.write32(ADDR_HARNESS_CSR + HCSR_IO_ADDR, addr & 0xFFFF_FFFF)
    await tb.write32(ADDR_HARNESS_CSR + HCSR_IO_WDATA_LO, wdata & 0xFFFF_FFFF)
    await tb.write32(ADDR_HARNESS_CSR + HCSR_IO_WDATA_HI, (wdata >> 32) & 0xFFFF_FFFF)
    ctrl = 0x1 | (0x2 if write else 0) | (0x4 if shareable else 0) | ((wstrb & 0xFF) << 8)
    await tb.write32(ADDR_HARNESS_CSR + HCSR_IO_CTRL, ctrl)
    st = 0
    for _ in range(max_polls):
        st = await tb.read32(ADDR_HARNESS_CSR + HCSR_IO_STATUS)
        if st & 0x2:
            break
    assert st & 0x2, f"IO doorbell did not finish: IO_STATUS 0x{st:08x} (ctrl 0x{ctrl:08x} addr 0x{addr:08x})"
    out = {"resp": (st >> 2) & 0x3}
    if not write:
        lo = await tb.read32(ADDR_HARNESS_CSR + HCSR_IO_RDATA_LO)
        hi = await tb.read32(ADDR_HARNESS_CSR + HCSR_IO_RDATA_HI)
        out["data"] = (hi << 32) | lo
    return out


async def _load_onyx_profile(tb):
    await tb.write32(ADDR_TALLY_CFGW + TALLY_CAM_CLEAR, 0)
    for key, idx in _onyx_profile():
        await tb.write32(ADDR_TALLY_CFGW + TALLY_CAM_KEY, key)
        await tb.write32(ADDR_TALLY_CFGW + TALLY_CAM_LOAD, (1 << 31) | (idx & 0xFF))


async def _load_l2_profile(tb):
    await tb.write32(ADDR_TALLY_CFGW + TALLY_CAM_CLEAR, 0)
    for key, idx in _l2_profile():
        await tb.write32(ADDR_TALLY_CFGW + TALLY_CAM_KEY, key)
        await tb.write32(ADDR_TALLY_CFGW + TALLY_CAM_LOAD, (1 << 31) | (idx & 0xFF))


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


@cocotb.test(timeout_time=5000, timeout_unit="ms")
async def injector_latency_test(dut):
    """Cycle-injector latency instrumentation (formal/amber TASK-001 item 2):
    per-request latency min/max/sum, 8-bucket log2 histogram, run-cycle count.
    On the pre-instrument RTL these offsets decoded to 0xDEAD_BEEF, so every
    assertion below is discriminating."""
    clk_task = cocotb.start_soon(_manual_clock(dut))
    tb = RefHarnessAXILTest(dut, clk_task)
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


@cocotb.test(timeout_time=20000, timeout_unit="ms")
async def onyx_hot_set_test(dut):
    """The board sweep's hot16_we179 cell in sim (onyx TASK-001; SEL 4/5).

    Both injectors on 16 lines -- 8 tags x 2 sets against 4 ways, ~70%
    writes -- so every miss evicts a dirty line and the peer's misses snoop
    lines in write-back buffers.  This is the config the board runs to
    reach onyx BUG-001's corner (a CleanUnique slot that ends with data) and
    BUG-003's (a write presented on a line a slot still gathers): it must
    reach both here, deterministically, or the board cell measures
    nothing.  The memory content is not checked here (the injector's CRCs
    have no golden); the onyx and pair rigs check every byte."""
    sel = int(os.environ.get('REF_CACHE_SEL', '0'))
    if sel < 4:
        dut._log.info(f"onyx_hot_set_test: SEL {sel} has no onyx, skipped")
        return
    clk_task = cocotb.start_soon(_manual_clock(dut))
    tb = RefHarnessAXILTest(dut, clk_task)
    await tb.reset()
    level = os.environ.get('TEST_LEVEL', 'gate')
    count = {'gate': 1000, 'func': 4000, 'full': 20000}.get(level, 1000)
    outstanding = 8
    # a board cell reproduced exactly: HOT_COUNT / HOT_OUTSTANDING
    count = int(os.environ.get('HOT_COUNT', count))
    outstanding = int(os.environ.get('HOT_OUTSTANDING', outstanding))
    mask = int(os.environ.get('HOT_MASK', '0xE07F'), 0)
    we_mix = int(os.environ.get('HOT_WE_MIX', '179'), 0)
    ctrl = (outstanding << 16) | (we_mix << 8)     # we_mix 179 of 256 by default
    for ci_base, seed in [(ADDR_CYCLE_INJECTOR0, 0x1234_5678),
                          (ADDR_CYCLE_INJECTOR1, 0xDEAD_BEEF)]:
        await tb.write32(ci_base + CI_SEED, seed)
        await tb.write32(ci_base + CI_ADDR_BASE, 0x0000_0000)
        await tb.write32(ci_base + CI_ADDR_MASK, mask)
        await tb.write32(ci_base + CI_TRANS_COUNT, count)
        await tb.write32(ci_base + CI_CTRL, ctrl)
    if int(os.environ.get('HOT_SEQUENTIAL', '0')):
        # the board before the harness GO (common-ip BUG-001): the host's
        # second start write landed ~16 ms (1.6M cycles) after the first,
        # after injector 0 was done
        await tb.write32(ADDR_CYCLE_INJECTOR0 + CI_CTRL, ctrl | 0x01)
        for _ in range(2_000_000):
            if (await tb.read32(ADDR_HARNESS_CSR + HCSR_STATUS)) & 0x01:
                break
        await tb.write32(ADDR_CYCLE_INJECTOR1 + CI_CTRL, ctrl | 0x01)
    else:
        # as the host starts them: one GO write, both in the same cycle
        await tb.write32(ADDR_HARNESS_CSR + HCSR_GO, 0x3)
    for _ in range(2_000_000):
        status = await tb.read32(ADDR_HARNESS_CSR + HCSR_STATUS)
        if (status & 0x03) == 0x03:
            break
    else:
        raise AssertionError("hot set: cycle injectors did not finish")
    for ci_base, name in [(ADDR_CYCLE_INJECTOR0, "ci0"), (ADDR_CYCLE_INJECTOR1, "ci1")]:
        err = await tb.read32(ci_base + CI_ERR_FLAG)
        acc = await tb.read32(ci_base + CI_ACC_COUNT)
        rsp = await tb.read32(ci_base + CI_RSP_COUNT)
        assert err == 0, f"hot set {name}: error flag 0x{err:08x}"
        assert acc == count and rsp == count, f"hot set {name}: acc/rsp {acc}/{rsp} != {count}"
    onyx = [await tb.read32(ADDR_HARNESS_CSR + HCSR_ONYX_CNT0 + 4 * i) for i in range(6)]
    txn, supplied, mem_read, read_wasted, absorb, wb = onyx
    cu_dt = await tb.read32(ADDR_HARNESS_CSR + HCSR_ONYX_CNT_CU_DT)
    old_wb = await tb.read32(ADDR_HARNESS_CSR + HCSR_ONYX_CNT_OLD_WB)
    run_cycles = [await tb.read32(b + CI_RUN_CYCLES) for b in (ADDR_CYCLE_INJECTOR0, ADDR_CYCLE_INJECTOR1)]
    dut._log.info(f"hot set (SEL {sel}, {count} per injector): txn={txn} supplied={supplied} "
                  f"mem_read={mem_read} read_wasted={read_wasted} absorb={absorb} wb={wb} "
                  f"cu_dt={cu_dt} old_wb={old_wb}")
    # the cell log is rewritten by every cocotb test in the module: the
    # counts go to their own file beside it
    log_path = os.environ.get('LOG_PATH')
    if log_path:
        with open(os.path.splitext(log_path)[0] + "_hot_set.json", "w") as fh:
            json.dump({"sel": sel, "count": count, "outstanding": outstanding, "txn": txn, "supplied": supplied,
                       "mem_read": mem_read, "read_wasted": read_wasted, "absorb": absorb,
                       "wb": wb, "cu_dt": cu_dt, "old_wb": old_wb, "run_cycles": run_cycles}, fh)
    assert wb > 0 and supplied > 0, f"hot set: no write-backs or no supplied lines: {onyx}"
    assert cu_dt <= supplied, f"hot set: cu_dt {cu_dt} > supplied {supplied}"
    if sel in (4, 6):
        # the read alongside the snoop: a supplied line wastes its read
        # unless it is a CleanUnique's (no read) or the answer beat the
        # read's issue (at depth 1, 51 of 12,380 at 20,000 a side)
        assert read_wasted <= supplied - cu_dt, \
            f"SEL 4 hot set: wasted {read_wasted} > supplied {supplied} - cu_dt {cu_dt}"
    else:
        assert read_wasted == 0, f"SEL 5 hot set: wasted {read_wasted} != 0"
    assert old_wb > 0, "hot set: no write was presented on a line a slot still gathers"
    assert cu_dt > 0, "hot set: no CleanUnique slot ended with data"


def _tally_lanes(dut):
    """The monbus_pkt_tally of each MonBus client's lane in the reference
    rig's tally block (one lane per client since the observer drain fix)."""
    t = dut.u_dut.gen_ref_jetpp.u_tally
    return [t.gen_lane[i].u_tally for i in range(4)]


async def _watch_unbinned(dut, lanes, hist):
    """Count, per CAM key, every packet a lane accepts into UNEXPECTED."""
    while True:
        await cocotb.triggers.RisingEdge(dut.aclk)
        for tally in lanes:
            if int(tally.w_accept.value) and int(tally.w_prof_miss.value):
                k = int(tally.w_in_key.value)
                hist[k] = hist.get(k, 0) + 1


@cocotb.test(timeout_time=5000, timeout_unit="ms")
async def onyx_profile_unbinned_test(dut):
    """The board's ref-onyx sweep setup in sim (SEL 4/5): the ref-onyx
    profile loaded, every onyx class open (perf_mask 0, as the sweep's
    default 'all' writes it), both injectors on one GO.  Every packet the
    tally takes must land in a profile bin: UNEXPECTED stays 0, and a key
    that misses is named here.  Defaults are the board's smoke4k_we64 cell
    at depth 1; PROBE_COUNT / PROBE_MASK / PROBE_WE_MIX / PROBE_OUTSTANDING
    reproduce another."""
    sel = int(os.environ.get('REF_CACHE_SEL', '0'))
    if sel < 4:
        dut._log.info(f"onyx_profile_unbinned_test: SEL {sel} has no onyx, skipped")
        return
    clk_task = cocotb.start_soon(_manual_clock(dut))
    tb = RefHarnessAXILTest(dut, clk_task)
    await tb.reset()
    level = os.environ.get('TEST_LEVEL', 'gate')
    count = int(os.environ.get('PROBE_COUNT', {'gate': 2000, 'func': 8000, 'full': 20000}.get(level, 2000)))
    mask = int(os.environ.get('PROBE_MASK', '0xFFF'), 0)
    we_mix = int(os.environ.get('PROBE_WE_MIX', '64'), 0)
    outstanding = int(os.environ.get('PROBE_OUTSTANDING', '1'))
    if sel == 6:
        # the ref-l2 sweep: onyx's and basalt's observers, every class open
        await _load_l2_profile(tb)
        await tb.write32(ADDR_HARNESS_CSR + HCSR_L2_MON_CTRL, 0x7)
    else:
        await _load_onyx_profile(tb)
    # jet_perf_sweep.run_sweep's ONYX_MON_CTRL: enable, error, perf; no
    # window, no port mask, perf_mask 0 (every class)
    await tb.write32(ADDR_HARNESS_CSR + HCSR_ONYX_MON_CTRL, 0x7)
    await tb.write32(ADDR_HARNESS_CSR + HCSR_CTRL, 0x1)          # clear tally + counters
    hist = {}
    watcher = cocotb.start_soon(_watch_unbinned(dut, _tally_lanes(dut), hist))
    ctrl = (outstanding << 16) | (we_mix << 8)
    for ci_base, seed in [(ADDR_CYCLE_INJECTOR0, 0x1234_5678),
                          (ADDR_CYCLE_INJECTOR1, 0xDEAD_BEEF)]:
        await tb.write32(ci_base + CI_SEED, seed)
        await tb.write32(ci_base + CI_ADDR_BASE, 0x0000_0000)
        await tb.write32(ci_base + CI_ADDR_MASK, mask)
        await tb.write32(ci_base + CI_TRANS_COUNT, count)
        await tb.write32(ci_base + CI_CTRL, ctrl)
    await tb.write32(ADDR_HARNESS_CSR + HCSR_GO, 0x3)
    for _ in range(2_000_000):
        if ((await tb.read32(ADDR_HARNESS_CSR + HCSR_STATUS)) & 0x03) == 0x03:
            break
    else:
        raise AssertionError("profile probe: cycle injectors did not finish")
    for _ in range(256):
        await tb.read32(ADDR_HARNESS_CSR + HCSR_STATUS)            # let the chain drain
    await tb.write32(ADDR_HARNESS_CSR + HCSR_CTRL, 0x2)          # freeze
    bins = await _read_bins(tb, 38 if sel == 6 else 26)
    unexpected = await tb.read64(ADDR_TALLY_CNT + TALLY_UNEXPECTED_BIN * 8)
    watcher.cancel()
    named = {f"agent 0x{k >> 16:04x} proto {(k >> 12) & 0xF} type {(k >> 8) & 0xF} "
             f"code 0x{k & 0xFF:02x}": n for k, n in sorted(hist.items())}
    dut._log.info(f"profile probe (SEL {sel}, {count} per injector, mask 0x{mask:x}, we_mix {we_mix}, "
                  f"depth {outstanding}): bins {bins} UNEXPECTED {unexpected} unbinned keys {named}")
    log_path = os.environ.get('LOG_PATH')
    if log_path:
        with open(os.path.splitext(log_path)[0] + "_unbinned.json", "w") as fh:
            json.dump({"sel": sel, "count": count, "mask": mask, "we_mix": we_mix,
                       "outstanding": outstanding, "bins": bins, "unexpected": unexpected,
                       "unbinned": named}, fh)
    assert unexpected == sum(hist.values()), \
        f"UNEXPECTED {unexpected} != the {sum(hist.values())} misses the probe saw"
    assert unexpected == 0, f"the ref-onyx profile leaves keys unbinned: {named}"
    if sel == 6:
        # basalt's observer reaches the tally: with every class open the
        # injectors' misses and fills show (drops are allowed and counted)
        l2b = {c: bins[L2_MON_BIN0 + i] for i, c in enumerate(L2_MON_CLASSES)}
        dut._log.info(f"basalt observer bins: {l2b} drop reports {bins[L2_MON_DROP_BIN]}")
        assert l2b["RD_MISS"] > 0 and l2b["FILL"] > 0, f"basalt's observer reached no bin: {l2b}"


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
    tb = RefHarnessAXILTest(dut, clk_task)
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
    tb = RefHarnessAXILTest(dut, clk_task)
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
        # Only ci0 sits behind the reference cache; ci1 talks to the one-deep
        # null responder, which can never hold two requests.
        if INJECTOR_EXPECT_PIPELINED and name == "ci0":
            s8 = snaps[8][name]
            assert s8["outst_max"] >= 2, \
                f"{name} depth 8: the cache never had two requests in flight (OUTST_MAX {s8['outst_max']})"
            assert s8["run_cycles"] < base["run_cycles"], \
                f"{name} depth 8: no throughput gain ({s8['run_cycles']} vs {base['run_cycles']} cycles)"


async def _l2_counters(tb) -> dict:
    out = {}
    for i, name in enumerate(L2_CNT_NAMES):
        await tb.write32(ADDR_HARNESS_CSR + HCSR_L2_CNT_SEL, i)
        out[name] = await tb.read32(ADDR_HARNESS_CSR + HCSR_L2_CNT)
    return out


async def _single_pass(tb, *, count: int, mask: int, lat: int, max_polls: int = 500_000) -> dict:
    """One single-core read-only pass (injector 1 idle) at memory latency
    `lat`, from cleared counters: the injector's CRC and cycles, the memory
    port's counts, and (SEL 6) basalt's counters."""
    await tb.write32(ADDR_HARNESS_CSR + HCSR_MEM_LAT, lat)
    await tb.write32(ADDR_HARNESS_CSR + HCSR_CTRL, 0x1)       # clear the tally and every counter
    ctrl = (1 << 16) | (0 << 8)                               # depth 1, we_mix 0
    for ci_base, n in [(ADDR_CYCLE_INJECTOR0, count), (ADDR_CYCLE_INJECTOR1, 0)]:
        await tb.write32(ci_base + CI_SEED, 0x0BAD_CAFE)
        await tb.write32(ci_base + CI_ADDR_BASE, 0)
        await tb.write32(ci_base + CI_ADDR_MASK, mask)
        await tb.write32(ci_base + CI_TRANS_COUNT, n)
        await tb.write32(ci_base + CI_CTRL, ctrl)
    await tb.write32(ADDR_HARNESS_CSR + HCSR_GO, 0x3)
    for _ in range(max_polls):
        if ((await tb.read32(ADDR_HARNESS_CSR + HCSR_STATUS)) & 0x3) == 0x3:
            break
    else:
        raise AssertionError(f"single pass at MEM_LAT {lat} did not finish")
    snap = await _ci_snapshot(tb, ADDR_CYCLE_INJECTOR0)
    assert snap["err"] == 0 and snap["rsp"] == count, f"MEM_LAT {lat}: {snap}"
    return {"lat": lat, "crc": snap["rsp_crc"], "cycles": snap["run_cycles"],
            "mem_rd": await tb.read32(ADDR_HARNESS_CSR + HCSR_MEM_CNT_RD),
            "mem_wr": await tb.read32(ADDR_HARNESS_CSR + HCSR_MEM_CNT_WR),
            "onyx_mem_read": await tb.read32(ADDR_HARNESS_CSR + HCSR_ONYX_CNT0 + 8),
            "l2": await _l2_counters(tb)}


@cocotb.test(timeout_time=20000, timeout_unit="ms")
async def mem_lat_test(dut):
    """The memory read latency and the L2 counters (basalt TASK-001 step 6).

    MEM_LAT and L2_CNT_SEL report where their blocks are built.  With the
    stage (SEL 4 to 6): a read-only single-core stream over 64 KB (twice the
    L1, half of basalt) returns the same CRC at every latency, and a higher
    latency costs SEL 4 / 5 cycles.  The memory port counts every read and
    write; in SEL 6 those counts equal basalt's own (cnt_mem_rd / cnt_mem_wr),
    the second pass hits in basalt, and nothing is lost on the drain."""
    clk_task = cocotb.start_soon(_manual_clock(dut))
    tb = RefHarnessAXILTest(dut, clk_task)
    await tb.reset()
    sel = int(os.environ.get('REF_CACHE_SEL', '0'))
    lat_reg = await tb.read32(ADDR_HARNESS_CSR + HCSR_MEM_LAT)
    sel_reg = await tb.read32(ADDR_HARNESS_CSR + HCSR_L2_CNT_SEL)
    assert (lat_reg >> 31) == (1 if sel >= 4 else 0), f"MEM_LAT present bit: 0x{lat_reg:08x}"
    assert lat_reg & 0xFFF == 0, f"MEM_LAT reset 0x{lat_reg:08x}"
    assert (sel_reg >> 31) == (1 if sel == 6 else 0), f"L2_CNT_SEL present bit: 0x{sel_reg:08x}"
    await tb.write32(ADDR_HARNESS_CSR + HCSR_MEM_LAT, 0xABC)
    assert (await tb.read32(ADDR_HARNESS_CSR + HCSR_MEM_LAT)) & 0xFFF == 0xABC
    # basalt's observer registers exist in every selection (they drive
    # nothing outside SEL 6): reset values, then a write / read-back
    l2_ctrl = await tb.read32(ADDR_HARNESS_CSR + HCSR_L2_MON_CTRL)
    l2_mask = await tb.read32(ADDR_HARNESS_CSR + HCSR_L2_MON_MASK)
    assert l2_ctrl == L2_MON_CTRL_RESET, f"L2_MON_CTRL reset 0x{l2_ctrl:08x} != 0x{L2_MON_CTRL_RESET:08x}"
    assert l2_mask == 0, f"L2_MON_MASK reset 0x{l2_mask:08x} != 0"
    for off, val in ((HCSR_L2_MON_CTRL, 0xA5C3_0005), (HCSR_L2_MON_MASK, 0x5A3C_00F0)):
        await tb.write32(ADDR_HARNESS_CSR + off, val)
        got = await tb.read32(ADDR_HARNESS_CSR + off)
        assert got == val, f"CSR 0x{off:02x} wrote 0x{val:08x} read 0x{got:08x}"
    await tb.write32(ADDR_HARNESS_CSR + HCSR_L2_MON_CTRL, L2_MON_CTRL_RESET)
    await tb.write32(ADDR_HARNESS_CSR + HCSR_L2_MON_MASK, 0)
    if sel == 6:
        await _load_l2_profile(tb)
    if sel < 4:
        dut._log.info(f"mem_lat_test: SEL {sel} has no latency stage; register checks only")
        return

    level = os.environ.get('TEST_LEVEL', 'gate')
    count = {'gate': 1500, 'func': 3000, 'full': 6000}.get(level, 1500)
    hi_lat = 80
    passes = []
    for lat in (0, 0, hi_lat):
        p = await _single_pass(tb, count=count, mask=0x0_FFFF, lat=lat)
        dut._log.info(f"SEL {sel} MEM_LAT {lat}: crc=0x{p['crc']:016x} cycles={p['cycles']} "
                      f"mem_rd={p['mem_rd']} mem_wr={p['mem_wr']} onyx_mem_read={p['onyx_mem_read']}"
                      + (f" l2={p['l2']}" if sel == 6 else ""))
        passes.append(p)
    log_path = os.environ.get('LOG_PATH')
    if log_path:
        with open(os.path.splitext(log_path)[0] + "_mem_lat.json", "w") as fh:
            json.dump({"sel": sel, "count": count, "passes": passes}, fh, indent=1)
    crcs = {p["crc"] for p in passes}
    assert len(crcs) == 1, f"the read CRC moved with the memory latency: {[hex(c) for c in crcs]}"
    for p in passes:
        assert p["mem_rd"] > 0 or sel == 6, f"no memory read at MEM_LAT {p['lat']}"
        if sel == 6:
            l2 = p["l2"]
            assert (p["mem_rd"], p["mem_wr"]) == (l2["mem_rd"], l2["mem_wr"]), \
                f"memory port {p['mem_rd']}/{p['mem_wr']} != basalt {l2['mem_rd']}/{l2['mem_wr']}"
            assert l2["vict_err"] == 0, f"basalt drain errors: {l2}"
        else:
            assert all(v == 0 for v in p["l2"].values()), f"L2_CNT without basalt: {p['l2']}"
    if sel == 6:
        assert passes[1]["l2"]["rd_hit"] > 0, f"second pass never hit in basalt: {passes[1]['l2']}"
        # the reset masks: basalt's eight per-transaction classes reach no
        # bin while its exact counters count them (the last pass's window)
        await tb.write32(ADDR_HARNESS_CSR + HCSR_CTRL, 0x2)    # freeze
        bins = await _read_bins(tb, 38)
        per_txn = bins[L2_MON_BIN0:L2_MON_BIN0 + 8]
        assert sum(per_txn) == 0, f"masked basalt classes reached the tally: {per_txn}"
        assert passes[2]["l2"]["rd_hit"] + passes[2]["l2"]["rd_miss"] > 0, passes[2]["l2"]
        await tb.write32(ADDR_HARNESS_CSR + HCSR_CTRL, 0x0)
    else:
        assert passes[2]["cycles"] > passes[1]["cycles"], \
            f"MEM_LAT {hi_lat} cost no cycles: {passes[2]['cycles']} vs {passes[1]['cycles']}"


# ---------------------------------------------------------------------------
# The observers' drain (basalt TASK-001, "basalt's observer on in both rigs"):
# every packet the four MonBus clients offer must reach a bin.  The stage
# monitor below counts handshakes at each stage of the drain and every event
# each observer loses at its own intake, so a run reports the offered rate,
# the delivered rate and where the packets went.
# ---------------------------------------------------------------------------
# the board sweep's heaviest cells (jet_perf_sweep CONFIGS): name ->
# (mask, base1, we_mix); the l2f board run lost most at r128k_we64 and
# disjoint64k_we64 (0.16 basalt events / cycle)
OBS_SHAPES = {"r128k_we64": (0x01FFFF, 0x00000, 64),
              "disjoint64k_we64": (0x00FFFF, 0x40000, 64),
              "hot16_we179": (0x00E07F, 0x00000, 179),
              "smoke4k_we64": (0x000FFF, 0x00000, 64)}


def _obs_handles(dut):
    """The drain's stage nets and each observer's per-cycle loss."""
    h = dut.u_dut
    g = h.gen_ref_jetpp
    caches = [g.u_ref0.u_coh, g.u_ref1.u_coh]
    return {
        "h": h, "g": g,
        "lost": {"l1_0": caches[0].u_monlite.w_lost, "j7_0": caches[0].u_jet_prime_monlite.w_lost,
                 "l1_1": caches[1].u_monlite.w_lost, "j7_1": caches[1].u_jet_prime_monlite.w_lost,
                 "onyx": g.gen_onyx.u_onyx.u_mon.w_lost, "basalt": h.gen_l2.u_l2.u_mon.w_lost},
        # the caches' events offered to their observers this cycle (every
        # class that fired, taken or lost)
        "fired": {"l1_0": caches[0].u_monlite.w_fire_n, "j7_0": caches[0].u_jet_prime_monlite.w_fire_n,
                  "l1_1": caches[1].u_monlite.w_fire_n, "j7_1": caches[1].u_jet_prime_monlite.w_fire_n},
    }


async def _obs_stage_monitor(dut, st):
    """Per cycle: each client's handshakes into its tally lane, the lanes'
    tally ingest, and the observers' losses (all read-only).

    Before the lanes (arbiter -> monbus_axil4_group_1wr -> monbus_tally_axil,
    build l2f), this monitor measured r128k_we64 at depth 16, 1,500 a side:
    1.71 packets / cycle offered (cache 0 0.55, cache 1 0.55, onyx 0.38,
    basalt 0.23), 0.216 / cycle out of the arbiter and into the tally, and
    every observer losing about three packets in four."""
    hd = _obs_handles(dut)
    g = hd["g"]
    lanes = _tally_lanes(dut)
    while True:
        await cocotb.triggers.RisingEdge(dut.aclk)
        if not st["on"]:
            continue
        st["cycles"] += 1
        vld = int(g.cl_vld.value)
        rdy = int(g.cl_rdy.value)
        for c in range(4):
            st["client"][c] += (vld & rdy) >> c & 1
            st["stall"][c] += (vld & ~rdy) >> c & 1
        for t in lanes:
            st["tally"] += int(t.w_accept.value)
        for k, sig in hd["lost"].items():
            st["lost"][k] += int(sig.value)
        for k, sig in hd["fired"].items():
            st["fired"][k] += int(sig.value)


L1_MON_CLASSES = ("EVICT", "SNOOP", "HIT_RD", "HIT_WR", "MISS", "FILL_START",
                  "DRAIN_START", "FILL_END", "DRAIN_END", "TRANSITION")
J7_MON_CLASSES = ("RETIRE", "MERGE", "ALLOC", "STALL", "MSHR_OCC", "WB_OCC")


def _diag_new():
    obs = {}
    for c in range(2):
        for name, classes in (("l1", L1_MON_CLASSES), ("j7", J7_MON_CLASSES)):
            obs[f"{name}_{c}"] = {
                "fired": {k: 0 for k in classes}, "lost": {k: 0 for k in classes},
                "lost_room": 0, "lost_pend": 0, "lost_excess": 0,
                "fire_hist": {}, "run": 0, "max_run": 0, "max_occ": 0,
                "win64_max": 0, "_win": [], "full_cycles": 0, "out": 0}
    arb = {c: {"vld": [0, 0, 0], "hs": [0, 0, 0], "wait": [0, 0, 0], "out": 0,
               "out_idle_with_req": 0} for c in range(2)}
    return {"obs": obs, "arb": arb}


async def _obs_diag_monitor(dut, st, diag):
    """OBS_DIAG=1: per cycle, every cache observer's fired / lost classes,
    why each loss happened (no queue room, the deferral register busy, or
    more than two events in the cycle), burst runs, peak occupancy, and each
    jet_prime_top's internal MonBus arbiter: per client offered (valid at
    its input), handshakes and wait cycles; output beats."""
    g = dut.u_dut.gen_ref_jetpp
    tops = [g.u_ref0, g.u_ref1]
    mons = []
    for c, top in enumerate(tops):
        for key, m, classes in ((f"l1_{c}", top.u_coh.u_monlite, L1_MON_CLASSES),
                                (f"j7_{c}", top.u_coh.u_jet_prime_monlite, J7_MON_CLASSES)):
            try:
                grp = m.gen_group_queue.u_grp      # GROUP_QUEUE=1 (jet-prime delta 07)
            except AttributeError:
                grp = None
            mons.append((key, m, classes, grp))
    while True:
        await cocotb.triggers.RisingEdge(dut.aclk)
        if not st["on"]:
            continue
        for key, m, classes, grp in mons:
            d = diag["obs"][key]
            n = int(m.w_fire_n.value)
            if grp is not None:
                occ = int(grp.w_q_count.value)
                d["out"] += int(m.monbus_valid.value) & int(m.monbus_ready.value)
            else:
                occ = int(m.r_eff_q.value) + int(m.r_pend_q.value)
                d["out"] += int(m.fifo_rd_valid.value) & int(m.fifo_rd_ready.value)
            d["max_occ"] = max(d["max_occ"], occ)
            d["_win"].append(n)
            if len(d["_win"]) > 64:
                d["_win"].pop(0)
            if n:
                d["win64_max"] = max(d["win64_max"], sum(d["_win"]))
                d["run"] += 1
                d["max_run"] = max(d["max_run"], d["run"])
            else:
                d["run"] = 0
            d["fire_hist"][n] = d["fire_hist"].get(n, 0) + 1
            if grp is not None:
                if not int(grp.w_q_wr_ready.value):
                    d["full_cycles"] += 1
            elif not int(m.w_room1.value):
                d["full_cycles"] += 1
            if n == 0:
                continue
            fired = [i for i in range(len(classes)) if int(m.c_fire[i].value)]
            if "_trace" in diag:
                diag["_trace"].setdefault(key, {})[st["cycles"]] = sum(1 << i for i in fired)
            for i in fired:
                d["fired"][classes[i]] += 1
            if grp is not None:
                # a group is written whole or lost whole (queue full)
                if int(m.w_lost.value):
                    d["lost_room"] += n
                    for i in fired:
                        d["lost"][classes[i]] += 1
                continue
            take1, take2 = int(m.w_take1.value), int(m.w_take2.value)
            fire2 = int(m.w_fire2.value)
            taken = set()
            if take1:
                taken.add(int(m.w_p1_idx.value))
            else:
                d["lost_room"] += 1
            if take2:
                taken.add(int(m.w_p2_idx.value))
            elif fire2:
                if int(m.r_pend_q.value):
                    d["lost_pend"] += 1
                else:
                    d["lost_room"] += 1
            d["lost_excess"] += max(0, n - 2)
            for i in fired:
                if i not in taken:
                    d["lost"][classes[i]] += 1
        for c, top in enumerate(tops):
            a = diag["arb"][c]
            vl = (int(top.core_mon_valid.value), int(top.fab_mon_valid.value), int(top.j7_mon_valid.value))
            rd = (int(top.core_mon_ready.value), int(top.fab_mon_ready.value), int(top.j7_mon_ready.value))
            for i in range(3):
                a["vld"][i] += vl[i]
                a["hs"][i] += vl[i] & rd[i]
                a["wait"][i] += vl[i] & (1 - rd[i])
            a["out"] += int(top.mon_valid.value) & int(top.mon_ready.value)
            # a client offering while no client is taken: the merge idled
            if any(vl) and not any(v & r for v, r in zip(vl, rd)):
                a["out_idle_with_req"] += 1


def _diag_report(diag, cycles):
    out = {"obs": {}, "arb": diag["arb"]}
    for k, d in diag["obs"].items():
        out["obs"][k] = {kk: vv for kk, vv in d.items() if not kk.startswith("_")}
        out["obs"][k]["fired_total"] = sum(d["fired"].values())
        out["obs"][k]["lost_total"] = sum(d["lost"].values())
        out["obs"][k]["rate"] = round(sum(d["fired"].values()) / max(1, cycles), 4)
    return out


def _obs_stats():
    return {"on": False, "cycles": 0, "client": [0, 0, 0, 0], "stall": [0, 0, 0, 0], "tally": 0,
            "lost": {k: 0 for k in ("l1_0", "j7_0", "l1_1", "j7_1", "onyx", "basalt")},
            "fired": {k: 0 for k in ("l1_0", "j7_0", "l1_1", "j7_1")}}


def _l2_expected_bins(l2: dict) -> dict:
    """basalt's counters paired to its observer's classes (basalt_top wires
    evt_wr_hit = wr_hit | wr_merge and evt_pass = pass_rd | pass_wr; FILL is
    an AR that is not a pass read, VICTIM a drain B that is not a pass
    write)."""
    return {"RD_HIT": l2["rd_hit"], "RD_MISS": l2["rd_miss"], "WR_ALLOC": l2["wr_alloc"],
            "WR_MERGE": l2["wr_hit"] + l2["wr_merge"], "PASS": l2["pass_rd"] + l2["pass_wr"],
            "EVICT": l2["evict_dev"], "FILL": l2["mem_rd"] - l2["pass_rd"],
            "VICTIM": l2["mem_wr"] - l2["pass_wr"], "VICT_ERR": l2["vict_err"],
            "MSHR_FULL": l2["mshr_full"], "VICT_FULL": l2["vict_full"]}


async def _obs_run(dut, tb, st, *, shape: str, count: int, depth: int) -> dict:
    """One sweep cell from cleared counters with every class of onyx's and
    basalt's observers open (the board sweep's 'all'), drained, frozen and
    read: the bins, basalt's counters, onyx's and the stage counts."""
    mask, base1, we_mix = OBS_SHAPES[shape]
    await tb.write32(ADDR_HARNESS_CSR + HCSR_CTRL, 0x1)          # clear tally + counters
    ctrl = (depth << 16) | (we_mix << 8)
    for ci_base, seed, base in [(ADDR_CYCLE_INJECTOR0, 0x1234_5678, 0),
                                (ADDR_CYCLE_INJECTOR1, 0xDEAD_BEEF, base1)]:
        await tb.write32(ci_base + CI_SEED, seed)
        await tb.write32(ci_base + CI_ADDR_BASE, base)
        await tb.write32(ci_base + CI_ADDR_MASK, mask)
        await tb.write32(ci_base + CI_TRANS_COUNT, count)
        await tb.write32(ci_base + CI_CTRL, ctrl)
    for k in ("cycles", "tally"):
        st[k] = 0
    st["client"] = [0, 0, 0, 0]
    st["stall"] = [0, 0, 0, 0]
    st["lost"] = {k: 0 for k in st["lost"]}
    st["fired"] = {k: 0 for k in st["fired"]}
    st["on"] = True
    await tb.write32(ADDR_HARNESS_CSR + HCSR_GO, 0x3)
    for _ in range(4_000_000):
        if ((await tb.read32(ADDR_HARNESS_CSR + HCSR_STATUS)) & 0x03) == 0x03:
            break
    else:
        raise AssertionError(f"observer run {shape}: cycle injectors did not finish")
    run_cycles = st["cycles"]
    # drain: the observers' queues, the arbiter and the tally go quiet
    g = dut.u_dut.gen_ref_jetpp
    quiet = 0
    for _ in range(200_000):
        await cocotb.triggers.RisingEdge(dut.aclk)
        busy = int(g.cl_vld.value) | int(g.lane_vld.value)
        quiet = 0 if busy else quiet + 1
        if quiet >= 64:
            break
    st["on"] = False
    await tb.write32(ADDR_HARNESS_CSR + HCSR_CTRL, 0x2)          # freeze
    bins = await _read_bins(tb, 38)
    unexpected = await tb.read64(ADDR_TALLY_CNT + TALLY_UNEXPECTED_BIN * 8)
    l2 = await _l2_counters(tb)
    mon_lost = []
    for sel in (L2_CNT_SEL_L2_MON_LOST, L2_CNT_SEL_ONYX_MON_LOST):
        await tb.write32(ADDR_HARNESS_CSR + HCSR_L2_CNT_SEL, sel)
        mon_lost.append(await tb.read32(ADDR_HARNESS_CSR + HCSR_L2_CNT))
    onyx = [await tb.read32(ADDR_HARNESS_CSR + HCSR_ONYX_CNT0 + 4 * i) for i in range(6)]
    ci = [await _ci_snapshot(tb, b) for b in (ADDR_CYCLE_INJECTOR0, ADDR_CYCLE_INJECTOR1)]
    await tb.write32(ADDR_HARNESS_CSR + HCSR_CTRL, 0x0)          # unfreeze
    return {"shape": shape, "count": count, "depth": depth, "run_cycles": run_cycles,
            "bins": bins, "unexpected": unexpected, "l2": l2, "mon_lost": mon_lost,
            "onyx": dict(zip(("txn", "supplied", "mem_read", "read_wasted", "absorb", "wb"), onyx)),
            "ci_err": [c["err"] for c in ci], "ci_rsp": [c["rsp"] for c in ci],
            "stage": {k: (list(v) if isinstance(v, list) else dict(v) if isinstance(v, dict) else v)
                      for k, v in st.items() if k != "on"}}


@cocotb.test(timeout_time=60000, timeout_unit="ms")
async def observer_exact_test(dut):
    """basalt's observer is exact under the heaviest sweep traffic (SEL 6):
    every class open, both injectors at depth 16 on the board sweep's
    heaviest cells.  basalt's bins equal its own counters, it loses no event
    at its intake, its lost-event count (L2_CNT_SEL 16) reads 0 and no drop
    report of its reaches the tally.  For every client: the drain never
    refuses a packet (no cycle with valid and not ready on any lane) and
    the tally takes every packet handed over.  The jet-prime caches'
    observers (l1_monlite and jet_prime_monlite, cycle-group queues behind
    jet_prime_top's one-packet-a-cycle merge since jet-prime delta 07) lose
    no event on either cache, no drop report of theirs reaches the tally,
    and their bins hold every event they were offered (summed over both
    caches: the core bins 0-3 and 5-9, the J7 bins 19-24).  onyx's observer
    loses events at its own intake (more events in a burst than its holders
    take, with the drain ready every cycle); those losses are logged, and
    onyx's lost-event count (L2_CNT_SEL 17) must equal the losses its
    intake made, event for event.  The stage counts are written beside the
    cell log; OBS_DIAG=1 adds the per-class breakdown of every cache
    observer and its merge (OBS_DIAG_TRACE=<prefix> the per-cycle classes)."""
    sel = int(os.environ.get('REF_CACHE_SEL', '0'))
    if sel != 6:
        dut._log.info(f"observer_exact_test: SEL {sel} has no basalt, skipped")
        return
    clk_task = cocotb.start_soon(_manual_clock(dut))
    tb = RefHarnessAXILTest(dut, clk_task)
    await tb.reset()
    level = os.environ.get('TEST_LEVEL', 'gate')
    count = int(os.environ.get('OBS_COUNT', {'gate': 1500, 'func': 4000, 'full': 10000}.get(level, 1500)))
    depth = int(os.environ.get('OBS_DEPTH', '16'))
    shapes = os.environ.get('OBS_SHAPES', {'gate': 'r128k_we64',
                                           'func': 'r128k_we64,disjoint64k_we64',
                                           'full': 'r128k_we64,disjoint64k_we64,hot16_we179'}
                            .get(level, 'r128k_we64')).split(',')
    await _load_l2_profile(tb)
    await tb.write32(ADDR_HARNESS_CSR + HCSR_ONYX_MON_CTRL, 0x7)   # every onyx class open
    await tb.write32(ADDR_HARNESS_CSR + HCSR_L2_MON_CTRL, 0x7)     # every basalt class open
    st = _obs_stats()
    mon = cocotb.start_soon(_obs_stage_monitor(dut, st))
    want_diag = os.environ.get('OBS_DIAG', '0') == '1'
    runs = []
    for shape in shapes:
        diag = _diag_new()
        if os.environ.get('OBS_DIAG_TRACE'):
            diag["_trace"] = {}
        dmon = cocotb.start_soon(_obs_diag_monitor(dut, st, diag)) if want_diag else None
        r = await _obs_run(dut, tb, st, shape=shape, count=count, depth=depth)
        if dmon is not None:
            dmon.cancel()
            r["diag"] = _diag_report(diag, r["stage"]["cycles"])
            if "_trace" in diag:
                with open(f"{os.environ['OBS_DIAG_TRACE']}_{shape}.json", "w") as fh:
                    json.dump({"cycles": r["stage"]["cycles"], "trace": diag["_trace"]}, fh)
        s = r["stage"]
        cyc = max(1, s["cycles"])
        offered = sum(s["client"]) + sum(s["lost"].values())
        dut._log.info(
            f"observer run {shape} depth {depth} count {count}: {cyc} cycles (run {r['run_cycles']}); "
            f"client handshakes {s['client']} = {sum(s['client']) / cyc:.4f}/cycle "
            f"({', '.join(f'{v / cyc:.4f}' for v in s['client'])}), "
            f"tally ingest {s['tally'] / cyc:.4f}/cycle, cycles a client waited on its lane {s['stall']}; "
            f"lost at the observers {s['lost']}; cache events offered {s['fired']}; "
            f"offered {offered / cyc:.4f}/cycle; "
            f"basalt lost (L2_CNT_SEL 16) {r['mon_lost'][0]}, onyx (17) {r['mon_lost'][1]}")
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
        got = {c: r["bins"][L2_MON_BIN0 + i] for i, c in enumerate(L2_MON_CLASSES)}
        exp = _l2_expected_bins(r["l2"])
        assert sum(exp.values()) > 0, f"{tag}: basalt saw no traffic: {r['l2']}"
        assert got == exp, f"{tag}: basalt's bins != its counters: " + \
            str({c: (got[c], exp[c]) for c in exp if got[c] != exp[c]})
        lost = r["stage"]["lost"]
        assert lost["basalt"] == 0, f"{tag}: basalt's observer lost {lost['basalt']} events at intake"
        assert r["bins"][L2_MON_DROP_BIN] == 0, f"{tag}: basalt drop reports {r['bins'][L2_MON_DROP_BIN]}"
        assert r["stage"]["stall"] == [0, 0, 0, 0], \
            f"{tag}: the drain refused packets (cycles waiting per client) {r['stage']['stall']}"
        assert r["mon_lost"][1] == lost["onyx"], \
            f"{tag}: onyx's lost-event count {r['mon_lost'][1]} != its intake's losses {lost['onyx']}"
        assert r["stage"]["tally"] == sum(r["stage"]["client"]), \
            f"{tag}: the tally took {r['stage']['tally']} of {sum(r['stage']['client'])} packets"
        assert r["mon_lost"][0] == 0, f"{tag}: basalt's lost-event count {r['mon_lost'][0]}"
        cache_lost = {k: lost[k] for k in ("l1_0", "j7_0", "l1_1", "j7_1")}
        assert all(v == 0 for v in cache_lost.values()), \
            f"{tag}: the caches' observers lost events at intake {cache_lost}"
        assert r["bins"][CACHE_CORE_DROP_BIN] == 0 and r["bins"][CACHE_J7_DROP_BIN] == 0, \
            f"{tag}: cache drop reports core {r['bins'][CACHE_CORE_DROP_BIN]} J7 {r['bins'][CACHE_J7_DROP_BIN]}"
        fired = r["stage"]["fired"]
        core_got = sum(r["bins"][b] for b in CACHE_CORE_BINS)
        j7_got = sum(r["bins"][b] for b in CACHE_J7_BINS)
        assert core_got == fired["l1_0"] + fired["l1_1"], \
            f"{tag}: core bins {core_got} != events offered {fired['l1_0'] + fired['l1_1']}"
        assert j7_got == fired["j7_0"] + fired["j7_1"], \
            f"{tag}: J7 bins {j7_got} != events offered {fired['j7_0'] + fired['j7_1']}"
        # onyx's observer (per-class 32-deep queues, 12-05): no intake loss,
        # no drop report, and every class with an exact counter equal to it
        # (GATHER_DONE has none: 'supplied' counts only its DataTransfer subset).
        assert lost["onyx"] == 0, f"{tag}: onyx's observer lost {lost['onyx']} events at intake"
        assert r["bins"][ONYX_MON_BIN["DROP"]] == 0, \
            f"{tag}: onyx drop reports {r['bins'][ONYX_MON_BIN['DROP']]}"
        onyx_pairs = {"TXN_START": "txn", "MEM_READ": "mem_read", "READ_WASTED": "read_wasted",
                      "ABSORB": "absorb", "WRITEBACK": "wb"}
        onyx_diff = {c: (r["bins"][ONYX_MON_BIN[c]], r["onyx"][k]) for c, k in onyx_pairs.items()
                     if r["bins"][ONYX_MON_BIN[c]] != r["onyx"][k]}
        assert not onyx_diff, f"{tag}: onyx's bins != its counters (bin, counter): {onyx_diff}"


REF_CACHES = {"hpd": 0, "cva6": 1, "jetp": 2, "jetpp": 3, "onyx": 4, "onyxd": 5,
              "onyxl2": 6}   # REF_CACHE_SEL: HPDcache, CVA6 write-back dcache, jet-prime direct, jet-prime pair, onyx (read alongside the snoop), onyx (read deferred), onyx + basalt


@pytest.mark.parametrize("ref_cache", list(REF_CACHES), ids=list(REF_CACHES))
@pytest.mark.parametrize("test_level", reg_level_grid())
def test_ref_harness_axil(request, test_level, ref_cache):
    module = "test_ref_harness_axil"
    dut_name = "ref_harness_host_tb"
    toplevel = dut_name

    log_dir = os.path.join(REF_FRAMEWORK_ROOT, "dv", "tests", "log")
    tests_dir = os.path.join(REF_FRAMEWORK_ROOT, "dv", "tests")
    test_name = f"{module}_{ref_cache}_{test_level}"
    sim_build = sim_build_path(tests_dir, test_name)
    os.makedirs(sim_build, exist_ok=True)
    os.makedirs(log_dir, exist_ok=True)
    log_path = os.path.join(log_dir, f"{test_name}.log")
    results_path = os.path.join(log_dir, f"results_{test_name}.xml")

    # The jet (and reused amber) Genesys2 framework roots are not in the
    # global env_python defaults.
    os.environ['REF_FRAMEWORK_ROOT'] = REF_FRAMEWORK_ROOT
    os.environ['JET_FRAMEWORK_ROOT'] = JET_FRAMEWORK_ROOT
    os.environ['AMBER_FRAMEWORK_ROOT'] = AMBER_FRAMEWORK_ROOT

    verilog_sources, includes = get_sources_from_filelist(
        repo_root=repo_root,
        filelist_path='projects/fpga-systems/Genesys2/cache-ip/ref/dv/filelists/ref_harness_host_tb.f'
    )

    extra_env = {
        'DUT': dut_name,
        'LOG_PATH': log_path,
        'COCOTB_LOG_LEVEL': 'INFO',
        'COCOTB_RESULTS_FILE': results_path,
        'COCOTB_TEST_TIMEOUT': '600000',
        'REF_FRAMEWORK_ROOT': REF_FRAMEWORK_ROOT,
        'JET_FRAMEWORK_ROOT': JET_FRAMEWORK_ROOT,
        'AMBER_FRAMEWORK_ROOT': AMBER_FRAMEWORK_ROOT,
        'REF_CACHE_SEL': str(REF_CACHES[ref_cache]),
        **level_env(test_level),
    }

    create_view_cmd(log_dir, log_path, sim_build, module, test_name)

    # Match the harness-integration lint waiver set from make/fpga_flow.mk so
    # the cocotb simulation elaborates the same design `make lint` gates.
    compile_args = [
        FIELD_COMBO_VLT, "--timescale", "1ns/1ps", "-Wno-UNUSED", "-Wno-UNDRIVEN", "-Wno-WIDTH",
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
        parameters={"REF_CACHE_SEL": REF_CACHES[ref_cache]},
    )
