# SPDX-License-Identifier: MIT
# SPDX-FileCopyrightText: 2026 sean galloway

"""
aplite_top_geared (memory-controllers MC-051): granite's RTL with aplite's build
options, so this runs granite's own bench (dv/tb/granite_top_tb_top.sv, golden
DFISlavePHY + MemoryModel) around aplite and adds what only aplite has.

  cocotb_test_aplite_config          the options really are built (two queues per
      direction, no row lane, no page-policy engine, no age, ring of 32), and the
      timing registers read back the constants, drop writes, and leave tREFI
      writable.
  cocotb_test_granite_top_unaligned  granite's data-integrity test, unchanged:
      every start offset and length against a reference memory, one burst at a time.
  cocotb_test_aplite_outstanding     many reads outstanding in both read queues
      while writes compete, ids mixed: every beat against a reference, and proof
      that both queues and both directions were busy together.

The timing constants are the DDR2-300 board point for the cell's burst length
(pumice_dram_configs.dram_config), passed as T_*. Every cell arms the golden DRAM's
hard JEDEC checks. At BL8 only tWR comes near its limit on the wire (WRITE to PRE 10 CK,
legal 9): a tWR one cycle short fails the outstanding cell. tRCD and tRP never get
below 4 CK (legal 3) whatever the constant, and no cell reads a bank it just wrote, so
those constants are covered by the register read-back in the config test, not here.
"""

import os
import random
import sys

import pytest
import cocotb
from cocotb.triggers import ClockCycles, Combine, RisingEdge
from cocotb_test.simulator import run

from TBClasses.shared.utilities import get_paths, sim_build_path
from TBClasses.shared.filelist_utils import get_sources_from_filelist
from TBClasses.shared.test_levels import level_env, reg_level_grid
from TBClasses.shared.verilator_cfg import FIELD_COMBO_VLT

_HERE = os.path.dirname(os.path.abspath(__file__))
_GRANITE_TESTS = os.path.abspath(os.path.join(
    _HERE, "..", "..", "..", "..", "..", "perf-efficient-ip", "granite-ddr2-lpddr2",
    "dv", "tests", "top"))
if _GRANITE_TESTS not in sys.path:
    sys.path.insert(0, _GRANITE_TESTS)

from CocoTBFramework.components.axi4.axi4_sequence import (  # noqa: E402
    AXI4Sequence, run_axi4_sequence_engine)
# also puts pumice's dv on the path, for tbclasses
from test_granite_top_unaligned import (  # noqa: E402,F401
    _CELLS, _GEOM, _bringup, BL_WORDS, BPW, COL_WIDTH, DW, NUM_BANKS, ROW_WIDTH,
    cocotb_test_granite_top_unaligned)
from tbclasses.pumice_dram_configs import dram_config  # noqa: E402

_FILELIST = ("projects/components/mem-ctrl-ip/budget-ip/aplite-ddr2-lpddr2/"
             "dv/filelists/aplite_top_tb_top.f")

# aplite's definition; a change here is a change of product
_OPTIONS = {"STORE_QUEUES": 2, "NUM_ENTRIES": 8, "DUAL_ISSUE": 0, "HAS_PAGE_POLICY": 0,
            "HAS_AGE": 0, "RD_RET_DEPTH": 32, "FIXED_TIMINGS": 1}

# T_* constant -> its register field
_FIELDS = {
    "RCD": ("TIMINGS_RC_RCD_RP_RAS", "tRCD"), "RP": ("TIMINGS_RC_RCD_RP_RAS", "tRP"),
    "RAS": ("TIMINGS_RC_RCD_RP_RAS", "tRAS"), "RC": ("TIMINGS_RC_RCD_RP_RAS", "tRC"),
    "WR": ("TIMINGS_CL_CWL_WR", "tWR"), "RTP": ("TIMINGS_RTP_RTW", "tRTP"),
    "RTW": ("TIMINGS_RTP_RTW", "tRTW"), "FAW": ("TIMINGS_RRD_FAW_WTR_CCD", "tFAW"),
    "RRD": ("TIMINGS_RRD_FAW_WTR_CCD", "tRRD"), "WTR": ("TIMINGS_RRD_FAW_WTR_CCD", "tWTR"),
    "CCD": ("TIMINGS_RRD_FAW_WTR_CCD", "tCCD"), "RFC": ("TIMINGS_RFC_REFI", "tRFC"),
    "RP_AP_RD": ("TIMINGS_RP_AP", "tRP_AP_RD"), "RP_AP_WR": ("TIMINGS_RP_AP", "tRP_AP_WR"),
}


# DRAM burst length -> the board's DDR2-300 point
_CONFIG = {4: "board_ddr2_300", 8: "board_ddr2_300_bl8"}


def _constants(name=None):
    """T_* for an operating point (default: DRAM_CONFIG). tRTW takes the register
    reset where the point does not name it."""
    _, ctrl, _ = dram_config(name)
    return {"RTW": 6, **{k: int(ctrl[f]) for k, (_, f) in _FIELDS.items() if f in ctrl}}


@cocotb.test(timeout_time=20, timeout_unit="ms")
async def cocotb_test_aplite_config(dut):
    top = dut.u_top.u_granite
    built = {k: int(getattr(top, k).value) for k in _OPTIONS}
    assert built == _OPTIONS, f"aplite built {built}, defined as {_OPTIONS}"
    tb = await _bringup(dut)
    bad = []
    for k, want in _constants().items():
        reg, fld = _FIELDS[k]
        if await tb.csr_read_field(reg, fld) != want:
            bad.append(f"{reg}.{fld} reads {await tb.csr_read_field(reg, fld)}, built {want}")
        await tb.csr_write_field(reg, fld, want ^ 1)
        got = await tb.csr_read_field(reg, fld)
        if got != want:
            bad.append(f"{reg}.{fld} took a write: {got}, built {want}")
    assert not bad, "; ".join(bad)
    await tb.csr_write_field("TIMINGS_RFC_REFI", "tREFI", 0x321)
    assert await tb.csr_read_field("TIMINGS_RFC_REFI", "tREFI") == 0x321, \
        "tREFI must stay a register"
    tb.log.info("PASS aplite config: %d options, %d constants", len(built), len(_FIELDS))


@cocotb.test(timeout_time=100, timeout_unit="ms")
async def cocotb_test_aplite_outstanding(dut):
    """Reads in flight in both queues while writes compete.

    Each round launches 32 reads of a filled region and 32 writes of a second
    region together, over three banks and four ids, then reads the writes back.
    Three banks on two queues also makes the queues rebind."""
    tb = await _bringup(dut)
    rng = random.Random(int(os.environ.get("SEED", "1")))
    store = dut.u_top.u_granite.u_core.g_fifo_store.u_fifo_store.u_store.g_tagq
    seen = {"both_rd": 0, "both_wr": 0, "rd_and_wr": 0}

    async def _watch():
        while True:
            await RisingEdge(dut.aclk)
            rc = [int(store.r_rcnt[q].value) for q in range(2)]
            wc = [int(store.r_wcnt[q].value) for q in range(2)]
            seen["both_rd"] += all(rc)
            seen["both_wr"] += all(wc)
            seen["rd_and_wr"] += any(rc) and any(wc)
    watcher = cocotb.start_soon(_watch())

    beats = 2 * BL_WORDS
    size = beats * BPW
    row = (1 << COL_WIDTH) * (int(os.environ["DRAM_BEAT_WIDTH"]) // 8)   # one page of one bank

    def _slots(region):                     # 48 bursts over three banks
        return [region * row * NUM_BANKS + b * row + i * size for b in range(3) for i in range(16)]

    async def _go(wr=None, rd=None):
        jobs = {k: cocotb.start_soon(run_axi4_sequence_engine(
                    s, master_wr=tb.axi_master_wr if k == "wr" else None,
                    master_rd=tb.axi_master_rd if k == "rd" else None, raise_on_error=True))
                for k, s in (("wr", wr), ("rd", rd)) if s is not None}
        await Combine(*jobs.values())
        return jobs["rd"].result() if rd is not None else None

    def _writes(addrs, ref):
        s = AXI4Sequence(name="w", data_width=DW)
        for a in addrs:
            ref[a] = [rng.randrange(1 << DW) for _ in range(beats)]
            s.add_write(a, ref[a], axid=rng.randrange(4))
        return s

    def _reads(addrs):
        s = AXI4Sequence(name="r", data_width=DW)
        for a in addrs:
            s.add_read(a, beats, axid=rng.randrange(4))
        return s

    def _check(res, ref, what):
        assert len(res) == 32, f"{what}: {len(res)} results for 32 reads"
        for r in res:
            assert r["data"] == ref[r["addr"]], \
                f"{what} @ {r['addr']:#x} id {r['axid']}: {r['data']} != {ref[r['addr']]}"

    ref = {}
    await _go(wr=_writes(_slots(1), ref))
    await ClockCycles(dut.aclk, 200)
    rounds = {"gate": 2, "func": 6, "full": 20}[os.environ.get("TEST_LEVEL", "gate").lower()]
    for n in range(rounds):
        rd_addr, wr_addr = rng.sample(_slots(1), 32), rng.sample(_slots(2), 32)
        res = await _go(wr=_writes(wr_addr, ref), rd=_reads(rd_addr))
        _check(res, ref, f"round {n} read under writes")
        _check(await _go(rd=_reads(wr_addr)), ref, f"round {n} write read back")
    watcher.kill()
    tb.log.info("outstanding: %d rounds, cycles seen %s", rounds, seen)
    assert min(seen.values()) > 50, f"the queues were never busy together: {seen}"


def _run(testcase, geom, tag, env_extra, test_level):
    rate, beat, dev, bl = _GEOM[geom]
    module, repo_root, tests_dir, log_dir, _ = get_paths({})
    dut_name = "granite_top_tb_top"
    verilog_sources, includes = get_sources_from_filelist(
        repo_root=repo_root, filelist_path=_FILELIST)
    os.makedirs(log_dir, exist_ok=True)
    params = {"AXI_ID_WIDTH": "8", "AXI_ADDR_WIDTH": "32", "NUM_RANKS": "1",
              "NUM_BANKS": str(NUM_BANKS), "ROW_WIDTH": str(ROW_WIDTH),
              "COL_WIDTH": str(COL_WIDTH), "DFI_RATE": str(rate),
              "DRAM_BEAT_WIDTH": str(beat), "DRAM_DEVICE_WIDTH": str(dev),
              "DRAM_BL": str(bl), "FIXED_TIMINGS": "1",
              **{f"T_{k}": str(v) for k, v in _constants(_CONFIG[bl]).items()}}
    worker = os.environ.get("PYTEST_XDIST_WORKER", "")
    sim_build = sim_build_path(tests_dir, f"aplite_{geom}" + (f"_{worker}" if worker else ""))
    os.makedirs(sim_build, exist_ok=True)
    env = {"DUT": dut_name, "LOG_PATH": os.path.join(log_dir, f"{tag}.log"),
           "COCOTB_LOG_LEVEL": "INFO",
           "COCOTB_RESULTS_FILE": os.path.join(log_dir, f"results_{tag}.xml"),
           "DRAM_CONFIG": _CONFIG[bl], "DFI_STRICT_VIOLATIONS": "1",
           **env_extra, **level_env(test_level), **params}
    print(f"[seed] {tag} SEED={env['SEED']}")
    waves = os.environ.get("WAVES", "0") == "1"
    run(python_search=[tests_dir, _GRANITE_TESTS], verilog_sources=verilog_sources,
        includes=includes, toplevel=dut_name, module=module, testcase=testcase,
        sim_build=sim_build, simulator="verilator", extra_env=env, parameters=params,
        compile_args=["+define+USE_ASYNC_RESET", "+define+APLITE", "--assert",
                      "--public-flat-rw", FIELD_COMBO_VLT,
                      "-Wno-WIDTHEXPAND", "-Wno-WIDTHTRUNC"],
        waves=waves, plus_args=(["--trace"] if waves else []),
        keep_files=True, timescale="1ns/1ps")


def test_aplite_config(request):
    _run("cocotb_test_aplite_config", "bl4x16", "test_aplite_config", {},
         reg_level_grid()[0])


@pytest.mark.parametrize("test_level", reg_level_grid())
@pytest.mark.parametrize("geom", ["bl4x16", "bl8"])
def test_aplite_outstanding(request, geom, test_level):
    _run("cocotb_test_aplite_outstanding", geom,
         f"test_aplite_outstanding_{geom}_{test_level}", {}, test_level)


@pytest.mark.parametrize("test_level", reg_level_grid())
@pytest.mark.parametrize("cell", list(_CELLS))
def test_aplite_top_unaligned(request, cell, test_level):
    geom, bank_lsb, page, policy = _CELLS[cell]
    _run("cocotb_test_granite_top_unaligned", geom,
         f"test_aplite_top_unaligned_{cell}_{test_level}",
         {"BANK_LSB": str(bank_lsb), "PAGE_BYTES": hex(page), "PAGE_POLICY": str(policy)},
         test_level)
