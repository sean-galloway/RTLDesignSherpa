# SPDX-License-Identifier: MIT
# SPDX-FileCopyrightText: 2026 sean galloway
"""Granite whole-harness UART equivalence — the blen>=2 split-burst repro.

Clone of the pumice ddr2_char_uart smoke against the GRANITE harness: the
same host program the FPGA receives over ttyUSB3, driven through a cocotb
UART into the REAL uart_axil_bridge + harness_csr + AXIL bridge + char
engines + storage-less granite controller, with the framework DFISlavePHY +
MemoryModel loopback on the DFI pins.

Why this exists (2026-10-12): on the Nexys A7 the fixed granite bit passes
blen=1 engine traffic but ANY multi-beat burst (blen>=2, chopped by
mc_wr_splitter into 1-beat sub-bursts at x16) wedges — zero DFI commands,
engine crc_valid set, host B never returns. The BFM-based granite_top_geared
smoke passes at the identical geometry, so the last unmodeled variable is
the REAL ENGINES' AXI flavor. This TB drives those engines.

Pass condition mirrors the board: engines finish, CRC matches, zero beats
mismatched. A hang here is the reproduction the bring-up needs.
"""

import os
import sys

import pytest
import cocotb
from cocotb.triggers import ReadOnly, ClockCycles, RisingEdge
from cocotb._bridge import bridge
from cocotb_test.simulator import run

from TBClasses.shared.utilities import get_paths, sim_build_path
from TBClasses.shared.filelist_utils import get_sources_from_filelist

from CocoTBFramework.components.dfi.dfi_signals import DFIVersion, MemoryType
from CocoTBFramework.components.dfi.dfi_slave_phy import DFISlavePHY
from CocoTBFramework.components.dfi.dfi_base import DFIBase
from CocoTBFramework.components.dfi.dram_state import (
    AddressMapping, DramStateModel, ViolationPolicy,
)
from CocoTBFramework.components.dfi.jedec_timings import builtin_timings
from CocoTBFramework.components.shared.memory_model import MemoryModel

_REPO = os.environ["REPO_ROOT"]
_HOST = os.path.join(_REPO, "projects/fpga-systems/NexysA7/mem-ctrl-ip-ddr2/"
                            "build-perf/host")
_TBC = os.path.join(_REPO, "projects/fpga-systems/rtl/mem_char_framework/dv/tbclasses")
for _p in (_HOST, _TBC):
    if _p not in sys.path:
        sys.path.insert(0, _p)

from TBClasses.harness.harness import UartSimHarness      # noqa: E402
import ddr2_char as dc                                  # noqa: E402
import pumice_master as pm                              # noqa: E402
from TBClasses.shared.verilator_cfg import FIELD_COMBO_VLT  # noqa: E402  (not -Wno-MULTIDRIVEN)

_SEQ = os.path.join(_REPO, "projects/fpga-systems/NexysA7/mem-ctrl-ip-ddr2/bin")
if _SEQ not in sys.path:
    sys.path.insert(0, _SEQ)
import seq_ocelus as so                                 # noqa: E402  (the board's own checks)

# UART bit rate in system clocks (measured floor 4 on the pumice TB).
CLKS_PER_BIT   = int(os.environ.get("TEST_CLKS_PER_BIT", "4"))
FPGA_CLK_HZ    = 100_000_000
UART_BAUD      = FPGA_CLK_HZ // CLKS_PER_BIT
# Board geometry: rate-2 / 32b beat / x16 device / BL4. This is the
# combination that makes the splitter chop every multi-beat host burst into
# 1-beat DRAM sub-bursts — the board-failing shape.
ROW_W, COL_W   = 13, 10
NUM_BANKS      = 8
DRAM_BL        = int(os.environ.get("TEST_DRAM_BL", "4"))
DFI_RATE        = int(os.environ.get("TEST_DFI_RATE", "2"))
DRAM_BEAT_BYTES = int(os.environ.get("TEST_DRAM_BEAT_BYTES", "4"))   # 32b
GEAR_RATIO      = DFI_RATE.bit_length() - 1
DRAM_DEVICE_BYTES = int(os.environ.get("TEST_DRAM_DEVICE_BYTES", "2"))  # x16
BEATS_PER_BURST  = DRAM_BL


def _make_dfi_slave(dut):
    num_lines = NUM_BANKS * (1 << ROW_W) * (1 << COL_W)
    memory = MemoryModel(num_lines=num_lines, bytes_per_line=DRAM_DEVICE_BYTES,
                         log=dut._log)
    mapping = AddressMapping(num_ranks=1, num_banks=NUM_BANKS,
                             num_rows=1 << ROW_W, num_cols=1 << COL_W,
                             mapping="row|bank|col")
    base = DFIBase(dfi_version=DFIVersion.V2_1, memory_type=MemoryType.DDR2,
                   timings=builtin_timings("ddr2-650-mt47h64m16hr"),
                   mapping=mapping, beats_per_burst=BEATS_PER_BURST)
    _strict = os.environ.get("TEST_STRICT_WRITE_TIMING", "0") == "1"
    _wrlat = int(os.environ.get("TEST_WRITE_LATENCY", "0"))
    _strict_rd = os.environ.get("TEST_STRICT_READ_TIMING", "0") == "1"
    _rdlat = int(os.environ.get("TEST_READ_LATENCY", "8"))
    slave = DFISlavePHY(dut, dut.aclk, base=base, memory=memory,
                        strict_write_timing=_strict, write_latency=_wrlat,
                        strict_read_timing=_strict_rd, read_latency=_rdlat,
                        dfi_phase_bytes=DRAM_BEAT_BYTES)
    # Demote HARD JEDEC violations to SOFT: we validate data loopback, not
    # the controller's exact tRCD/tFAW here. Soft violations are COUNTED and
    # LOGGED (visible in results["viol"]) -- silent without the logger.
    slave.dram = DramStateModel(timings=base.timings, num_banks=NUM_BANKS,
                                policy=ViolationPolicy(hard=frozenset()),
                                log=dut._log)
    return slave, memory


async def _bringup(dut, *, init_complete_delay: int = 20):
    h = UartSimHarness(dut, clks_per_bit=CLKS_PER_BIT,
                       idle_inputs={"phy_dfi_init_complete": 0,
                                    "phy_dfi_ctrlupd_ack": 0,
                                    "phy_dfi_phyupd_req": 0,
                                    "phy_dfi_phyupd_type": 0})
    chan = await h.start()

    dfi_slave, memory = _make_dfi_slave(dut)
    if os.environ.get("DFI_RD_TRACE", "0") == "1":
        cocotb.start_soon(_dfi_rd_trace_granite(dut, _DFI_LOG))

    async def _assert_init_complete():
        await ClockCycles(dut.aclk, init_complete_delay)
        dut.phy_dfi_init_complete.value = 1
    cocotb.start_soon(_assert_init_complete())

    drv = dc.DDR2CharDriver(bridge=h.make_bridge(), controller="granite")
    return drv, chan, dfi_slave, memory


_DFI_LOG = []   # filled by _dfi_rd_trace_granite (DFI_RD_TRACE=1), dumped by the smoke


async def _dfi_rd_trace_granite(dut, log, limit=60):
    """DFI_RD_TRACE=1: cycle-stamped timeline of granite's read return -- RD
    commands on the DFI pins per phase, the rd aligner's admit / enable /
    valid / capture strobes, outstanding and credit. First `limit` events of
    each kind, printed at the end of the smoke whatever its verdict."""
    try:
        cs, ras, cas, we = dut.phy_dfi_cs_n, dut.phy_dfi_ras_n, dut.phy_dfi_cas_n, dut.phy_dfi_we_n
        rdv, rde = dut.phy_dfi_rddata_valid, dut.phy_dfi_rddata_en
        al = dut.u_dut.u_dut.u_ctrl.u_core.u_dfi_plane.u_rd
        adm, en, cap, outst, cred = al.w_admit, al.w_en, al.w_cap_fire, al.r_outstanding, al.w_credit_avail
        rdy = al.rd_ready_i
    except AttributeError as e:
        dut._log.info("DFI_RD_TRACE: probe absent (%r)", e)
        return
    rate = DFI_RATE
    cyc = 0
    counts = {}
    def put(kind, info=""):
        n = counts.get(kind, 0)
        if n < limit:
            log.append((cyc, kind, info))
        counts[kind] = n + 1
    while True:
        await RisingEdge(dut.aclk)
        await ReadOnly()
        cyc += 1
        try:
            c, r, ca, w = int(cs.value), int(ras.value), int(cas.value), int(we.value)
            for p in range(rate):
                if (c >> p) & 1:
                    continue
                key = ((r >> p) & 1, (ca >> p) & 1, (w >> p) & 1)
                if key == (1, 0, 1):
                    put("RD_pin", f"ph{p}")
                elif key == (1, 0, 0):
                    put("WR_pin", f"ph{p}")
                elif key == (0, 1, 1):
                    put("ACT_pin", f"ph{p}")
            if int(adm.value):
                put("admit", f"outst={int(outst.value)}")
            if int(en.value):
                put("en", f"pins_en={int(rde.value):0{rate}b} credit={int(cred.value)}")
            if int(rdv.value):
                put("valid", f"{int(rdv.value):0{rate}b} credit={int(cred.value)} outst={int(outst.value)} rdy={int(rdy.value)}")
            if int(cap.value):
                put("capture", f"outst={int(outst.value)}")
        except ValueError:
            pass


@cocotb.test(timeout_time=50, timeout_unit="ms")
async def cocotb_test_granite_uart_smoke(dut):
    if os.environ.get("TEST_APLITE") == "1":
        # a lost APLITE define would build granite and pass everything below
        assert int(dut.u_dut.u_dut.u_ctrl.u_granite.STORE_QUEUES.value) == 2, "not an aplite build"
    """Board-failing shape: multi-beat (blen=4) wr+rd through the REAL
    engines and the REAL UART path. On the A7 this wedges with zero DFI
    commands; here it must pass once the entry-store seam is fixed."""
    drv, chan, _dfi, _mem = await _bringup(dut)

    def prog():
        results = {}
        results["build_id"] = drv.build_id()
        results["scratch"] = drv.scratch(0x00C0FFEE)
        drv.soft_reset()
        drv.set_dfi_cmd_delay(int(os.environ.get("TEST_CMD_DELAY", "0")))
        drv.set_controller_cfg(memtype=dc.MEMTYPE_DDR2,
                               t_phy_wrlat=int(os.environ.get("TEST_T_PHY_WRLAT", "0")),
                               t_rddata_en=int(os.environ.get("TEST_T_RDDATA_EN", "4")),
                               rd_in_order=True)
        drv.set_dfi_phase(rd_phase=int(os.environ.get("TEST_RD_PHASE", "0")),
                          wr_phase=int(os.environ.get("TEST_WR_PHASE", "0")),
                          gear_ratio=GEAR_RATIO, bl=DRAM_BL)
        if os.environ.get("TEST_FIXED_TIMINGS", "0") == "1":
            row = drv.pumice.get_dfi_phase()[2]
            assert row == drv.FIXED_ROW_PHASE, f"row_phase {row} on a FIXED_TIMINGS build"
            # raises unless the controller holds the set the board host derives
            # for the phases it reads back (75 MHz, the board's alignment)
            drv.set_jedec_timings(75e6, t_rddata_en=1, rddata_delay=2, t_phy_wrlat=1, cmd_delay=1)
        seed = 0xABCD1234
        stride = 4 * 8
        drv.program_wr_engine(start_addr=0x0, burst_len=4, txn_count=4,
                              stride_0=stride, lfsr_seed=seed,
                              axi_size=dc.AXI_SIZE_8)
        drv.start_wr(); results["wr"] = pm.wait_engine(drv, "wr", timeout_s=30)
        results["wr_gen0_status"] = drv.chargen.read("WR_GEN0_STATUS")
        results["done"] = drv.chargen.read("DONE")
        results["errors"] = drv.chargen.read("ERRORS")
        drv.program_rd_engine(start_addr=0x0, burst_len=4, txn_count=4,
                              stride_0=stride, lfsr_seed=seed,
                              axi_size=dc.AXI_SIZE_8)
        drv.start_rd(); results["rd"] = pm.wait_engine(drv, "rd", timeout_s=30)
        exp, act, match, valid = drv.crc()
        results.update(exp=exp, act=act, match=match, valid=valid,
                       mism=drv.beats_mismatched())
        return results

    r = await bridge(prog)()
    dut._log.info("granite smoke results: %s", {k: v for k, v in r.items() if k != "trace"})
    if _DFI_LOG:
        dut._log.info("DFI_RD_TRACE (cycle, kind, info), first %d per kind:", 60)
        for cyc, kind, info in _DFI_LOG:
            dut._log.info("  %7d %-8s %s", cyc, kind, info)
    assert r["build_id"] == 0x44445232, f"BUILD_ID mismatch: 0x{r['build_id']:08X}"
    assert r["scratch"] == 0x00C0FFEE, f"SCRATCH round-trip failed: {r['scratch']:#x}"
    assert r["wr"] and r["rd"], f"engine did not finish (board wedges here): {r}"
    assert r["valid"] and r["match"] and r["mism"] == 0, f"CRC/data mismatch: {r}"
    tx = chan.tx_bytes()
    assert tx.count(b"\n") >= 10, "too few UART commands captured"
    assert tx.startswith((b"R ", b"W ")), f"unexpected first bytes: {tx[:8]!r}"


@cocotb.test(timeout_time=50, timeout_unit="ms")
async def cocotb_test_granite_uart_ocelus(dut):
    """HAS_MON = 1: the board's `ocelus` sequence checks (seq_ocelus.py) on the
    smoke's write-then-read pass, through the real UART path. The packet
    writer lands on granite_char_macro's write-ack sink, as on the board."""
    drv, _chan, _dfi, _mem = await _bringup(dut)
    txn = 4

    def prog():
        r = {}
        drv.soft_reset()
        drv.set_dfi_cmd_delay(int(os.environ.get("TEST_CMD_DELAY", "0")))
        drv.set_controller_cfg(memtype=dc.MEMTYPE_DDR2,
                               t_phy_wrlat=int(os.environ.get("TEST_T_PHY_WRLAT", "0")),
                               t_rddata_en=int(os.environ.get("TEST_T_RDDATA_EN", "4")),
                               rd_in_order=True)
        drv.set_dfi_phase(rd_phase=int(os.environ.get("TEST_RD_PHASE", "0")),
                          wr_phase=int(os.environ.get("TEST_WR_PHASE", "0")),
                          gear_ratio=GEAR_RATIO, bl=DRAM_BL)
        dev = drv.pumice.regs
        so.program_monitors(dev)
        before = so.read_stats(dev)
        seed, stride = 0x5EED0CE1, 4 * 8
        drv.program_wr_engine(start_addr=0x0, burst_len=4, txn_count=txn,
                              stride_0=stride, lfsr_seed=seed, axi_size=dc.AXI_SIZE_8)
        drv.start_wr(); r["wr"] = pm.wait_engine(drv, "wr", timeout_s=30)
        drv.program_rd_engine(start_addr=0x0, burst_len=4, txn_count=txn,
                              stride_0=stride, lfsr_seed=seed, axi_size=dc.AXI_SIZE_8)
        drv.start_rd(); r["rd"] = pm.wait_engine(drv, "rd", timeout_s=30)
        exp, act, match, valid = drv.crc()
        r.update(match=match, valid=valid, mism=drv.beats_mismatched())
        r["d"] = so.window(before, so.read_stats(dev))
        return r

    r = await bridge(prog)()
    dut._log.info("granite ocelus results: %s", r)
    assert r["wr"] and r["rd"], f"engine did not finish: {r}"
    assert r["valid"] and r["match"] and r["mism"] == 0, f"CRC/data mismatch: {r}"
    bad = so.problems(r["d"], txn, txn)
    assert not bad, f"ocelus: {bad} (window {r['d']})"


# =============================================================================
# pytest wrapper
# =============================================================================
def test_granite_uart_smoke(request):
    _run(request, "cocotb_test_granite_uart_smoke", {})


def test_granite_uart_smoke_fixed_timings(request):
    """The shipped FIXED_TIMINGS bitstream (memory-controllers MC-051) through the
    smoke's own reset path: the geometry step must bring the row phase the
    constants were derived for, and the board host must then accept them."""
    _run(request, "cocotb_test_granite_uart_smoke", {"FIXED_TIMINGS": "1"},
         {"TEST_FIXED_TIMINGS": "1"})


def test_aplite_uart_smoke(request):
    """aplite (memory-controllers MC-051): the same harness and host program with
    aplite_top_geared as the controller, its timings fixed."""
    _run(request, "cocotb_test_granite_uart_smoke", {"FIXED_TIMINGS": "1"},
         {"TEST_FIXED_TIMINGS": "1", "TEST_APLITE": "1"}, controller="aplite")


def test_granite_uart_ocelus(request):
    """The Ocelus plane on the board harness (HAS_MON = 1); its OFF state is the smoke."""
    _run(request, "cocotb_test_granite_uart_ocelus", {"HAS_MON": "1"})


def _run(request, testcase, extra_params, more_env=None, controller="granite"):
    module, repo_root, tests_dir, log_dir, _ = get_paths({})
    dut_name = "granite_char_uart_tb_top"
    filelist_path = ("projects/fpga-systems/NexysA7/mem-ctrl-ip-ddr2/"
                     f"ddr2_char_framework/dv/filelists/{controller}_char_uart_tb_top.f")
    verilog_sources, includes = get_sources_from_filelist(
        repo_root=repo_root, filelist_path=filelist_path)

    tag = request.node.name.replace("[", "_").replace("]", "").replace("-", "_")
    sim_build = sim_build_path(tests_dir, tag)
    os.makedirs(sim_build, exist_ok=True)
    os.makedirs(log_dir, exist_ok=True)

    extra_env = {
        "TEST_T_PHY_WRLAT": os.environ.get("TEST_T_PHY_WRLAT", "0"),
        "TEST_RDDATA_DELAY": os.environ.get("TEST_RDDATA_DELAY", "0"),
        "DUT": dut_name,
        "COCOTB_LOG_LEVEL": "INFO",
        "COCOTB_RESULTS_FILE": os.path.join(log_dir, f"results_{tag}.xml"),
        "TEST_DFI_RATE": str(DFI_RATE),
        "TEST_GEAR_RATIO": str(GEAR_RATIO),
        "TEST_DRAM_BL": str(DRAM_BL),
        "TEST_DRAM_BEAT_BYTES": str(DRAM_BEAT_BYTES),
        "TEST_DRAM_DEVICE_BYTES": str(DRAM_DEVICE_BYTES),
        "TEST_STRICT_WRITE_TIMING": os.environ.get("TEST_STRICT_WRITE_TIMING", "0"),
        "TEST_WRITE_LATENCY": os.environ.get("TEST_WRITE_LATENCY", "0"),
        "TEST_CMD_DELAY": os.environ.get("TEST_CMD_DELAY", "0"),
        "TEST_STRICT_READ_TIMING": os.environ.get("TEST_STRICT_READ_TIMING", "0"),
        "TEST_READ_LATENCY": os.environ.get("TEST_READ_LATENCY", "8"),
        "TEST_RD_PHASE": os.environ.get("TEST_RD_PHASE", "0"),
        "TEST_WR_PHASE": os.environ.get("TEST_WR_PHASE", "0"),
        "TEST_T_RDDATA_EN": os.environ.get("TEST_T_RDDATA_EN", "4"),
        **(more_env or {}),
    }
    params = {"FPGA_CLK_HZ": str(FPGA_CLK_HZ),
              "UART_BAUD": str(UART_BAUD),
              "ROW_WIDTH": str(ROW_W),
              "DRAM_BEAT_WIDTH": str(DRAM_BEAT_BYTES * 8),
              "DRAM_DEVICE_WIDTH": str(DRAM_DEVICE_BYTES * 8),
              "DFI_RATE": str(DFI_RATE),
              "DRAM_BL": str(DRAM_BL), **extra_params}
    compile_args = [
        "+define+USE_ASYNC_RESET", *(["+define+APLITE"] if controller == "aplite" else []),
        FIELD_COMBO_VLT, "-Wno-UNUSED", "-Wno-UNDRIVEN", "-Wno-WIDTH",
        "-Wno-CASEINCOMPLETE", "-Wno-SELRANGE", "-Wno-DECLFILENAME",
        "-Wno-UNUSEDSIGNAL", "-Wno-VARHIDDEN", "-Wno-IMPLICIT",
        "-Wno-CASEOVERLAP", "-Wno-MODDUP", "-Wno-PINMISSING",
    ]
    run(python_search=[tests_dir], verilog_sources=verilog_sources, includes=includes,
        toplevel=dut_name, module=module,
        testcase=testcase,
        sim_build=sim_build, simulator="verilator", extra_env=extra_env,
        parameters=params,
        compile_args=compile_args,
        waves=bool(int(os.environ.get("WAVES", "0"))),
        plus_args=(["--trace"] if int(os.environ.get("WAVES", "0")) else []),
        keep_files=True, timescale="1ns/1ps")
