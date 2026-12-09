# SPDX-License-Identifier: MIT
# SPDX-FileCopyrightText: 2026 sean galloway
"""gabbro on the Genesys 2: granite's char profiles, end to end, in sim.

The host program the board runs for the gabbro-vs-granite comparison
(host/gabbro_char_profiles.py: bring_up() then run_profiles(), i.e.
pumice_char.run_profile against GabbroCharDriver) drives the FULL
gabbro_char_harness over the cocotb UART, on the same k7ddrphy DFI model as
the board gate (test_gabbro_char_uart._k7ddrphy_bfm, imported, not copied).
Only txn_scale (1) and the UART divisor differ from the board run; the cell
narrows a profile with pumice_char's own CHAR_CONFIGS / CHAR_FAMILIES knobs,
passed explicitly through the runner's environment.

PERF_* counters (the board build's GABBRO_PERF_CNT = 1, so this gate too):
every timed phase has a window, and in every window hit + empty + conflict ==
RD. On `every` (sequential phases, full 32-byte beats, one DRAM burst a beat)
the counters must also agree with the cell's own transfer counts: write phase
WR x 32 B == bytes written and no RD; read phase RD x 32 B == bytes read, one
AR per transaction (PERF_RD_LAT_CNT == txn_count) and no WR.

Pass, per cell: every record ok with 0 mismatched beats; both directions
timed by the harness timer (wr / rd cycles > 0) and no faster than the port
(one full AXI beat -- 32 bytes on the 256-bit build -- per clock); the clock the records were scaled by is
the bitstream's; and the CSV carries granite's columns exactly (the header of
granite's sku100head board CSV), so compare_gabbro_granite.py reads the two
the same way.

Pattern B: cocotb_test_* function, pytest wrapper launches it.
"""

import csv
import os
import random
import sys

import cocotb
import pytest
from cocotb._bridge import bridge
from cocotb_test.simulator import run

from TBClasses.shared.filelist_utils import get_sources_from_filelist
from TBClasses.shared.utilities import get_paths, sim_build_path
from TBClasses.shared.verilator_cfg import FIELD_COMBO_VLT
from TBClasses.harness.harness import UartSimHarness

_REPO = os.environ["REPO_ROOT"]
_AREA = os.path.join(_REPO, "projects/fpga-systems/Genesys2/mem-ctrl-ip/gabbro")
_TESTS = os.path.dirname(os.path.abspath(__file__))
for _p in (_TESTS, os.path.join(_AREA, "host"),
           os.path.join(_REPO, "projects/fpga-systems/bin")):
    if _p not in sys.path:
        sys.path.insert(0, _p)

# The board build constants and the k7ddrphy model: ONE definition, the gate's.
from test_gabbro_char_uart import (  # noqa: E402
    AXI_DATA_WIDTH, CLK_HZ, CLKS_PER_BIT, MC_NS, _k7ddrphy_bfm)
from gabbro_char import GabbroCharDriver  # noqa: E402
from gabbro_char_profiles import bring_up, run_profiles  # noqa: E402

#: granite's board CSV: the header gabbro's CSV must reproduce column for column.
GRANITE_CSV = os.path.join(
    _REPO, "projects/fpga-systems/NexysA7/mem-ctrl-ip-ddr2/ddr2-characterization",
    "char_results/csv/char_granite_sku100head_every_2026-11-29.csv")

_CELLS = {
    # name: env for pumice_char (profiles run in order, one bring-up)
    # `every` (18 scenarios: the four families at bl 4 / 8 / 16 plus the
    # multi-id and gapped variants) on the shipped config and on the
    # bank-interleaved map (the address-map switch). CHAR_FAMILIES cannot
    # narrow it: pumice_char applies that knob only to a profile that pins
    # its families, and `every` does not.
    "char_every": {"CHAR_PROFILES": "every",
                   "CHAR_CONFIGS": "defaults,bank_interleave"},
    # the profiles that use the other measure paths: half-burst (narrow 16-byte
    # halves of gabbro's 32-byte BL8 burst), the window families on four
    # injectors (mixed: one GO, both directions) and one writer + one reader.
    # txn_count 32 for every scenario (pumice_char's CHAR_SC_OVER): at
    # txn_scale 1 the half-burst families get 8 transactions, 4 bursts per
    # thread, and half_oct's walk needs 8 (granite's board runs scale 4000).
    "char_paths": {"CHAR_PROFILES": "half_burst,windows,concurrent",
                   "CHAR_CONFIGS": "defaults",
                   "CHAR_SC_OVER": "txn_count=32"},
}


def _check_perf(drv, recs_by_prof, log):
    """The PERF_* windows against each cell's transfer counts (module doc)."""
    fails, n = [], 0
    burst = 32                     # BL8 on the 32-bit DQ: one full 256-bit beat
    for prof, rows in drv.perf_rows.items():
        recs = recs_by_prof[prof]
        if len(rows) < len(recs):
            fails.append(f"{prof}: {len(rows)} PERF windows for {len(recs)} cells")
        for row in rows:
            n += 1
            tag = f"{prof}/{row['config']}/{row['scenario']}/{row['phase']}"
            rd, wr = int(row["cmd_rd"]), int(row["cmd_wr"])
            rows_sum = int(row["row_hit"]) + int(row["row_empty"]) + int(row["row_conflict"])
            if rows_sum != rd:
                fails.append(f"{tag}: hit + empty + conflict {rows_sum} != RD {rd}")
            if prof != "every":
                continue
            nbytes, txns = int(row["bytes_moved"]), int(row["txn_count"])
            if row["phase"] == "wr" and (wr * burst != nbytes or rd):
                fails.append(f"{tag}: WR {wr} x {burst} B != {nbytes} B written (RD {rd})")
            if row["phase"] == "rd" and (rd * burst != nbytes or wr
                                         or int(row["rd_lat_cnt"]) != txns):
                fails.append(f"{tag}: RD {rd} x {burst} B != {nbytes} B read, or "
                             f"{row['rd_lat_cnt']} ARs for {txns} transactions (WR {wr})")
            log(f"[perf] {tag}: RD {rd} WR {wr} ACT {row['cmd_act']} PRE "
                f"{row['cmd_pre']} hit/empty/conf {row['row_hit']}/{row['row_empty']}/"
                f"{row['row_conflict']} lat {row['rd_lat_avg_cyc']} q "
                f"{row['rdq_depth_avg']} bytes {nbytes}")
    if n == 0:
        fails.append("no PERF_* windows: the counters are not built or never read")
    return n, fails


def _check(recs_by_prof, csv_paths, log):
    fails = []
    peak = (AXI_DATA_WIDTH // 8) * CLK_HZ / 1e6
    n = 0
    for prof, recs in recs_by_prof.items():
        if not recs:
            fails.append(f"{prof}: no records")
        for r in recs:
            n += 1
            tag = f"{prof}/{r.config}/{r.scenario.name}"
            if not r.ok or r.mismatched:
                fails.append(f"{tag}: ok={r.ok} mismatched={r.mismatched} {r.notes}")
            if r.wr_cycles <= 0 or r.rd_cycles <= 0:
                fails.append(f"{tag}: untimed (wr {r.wr_cycles} rd {r.rd_cycles} cycles)")
            if abs(r.clk_mhz - CLK_HZ / 1e6) > 1e-6:
                fails.append(f"{tag}: scaled by {r.clk_mhz} MHz, the build is {CLK_HZ / 1e6}")
            if r.peak_mb_s != peak and (1 << r.scenario.axi_size) == AXI_DATA_WIDTH // 8:
                fails.append(f"{tag}: port peak {r.peak_mb_s} != {peak}")
            for d, bw in (("wr", r.wr_bw_mb_s), ("rd", r.rd_bw_mb_s)):
                if bw > peak * 1.0001:
                    fails.append(f"{tag}: {d} {bw:.1f} MB/s above the {peak:.0f} MB/s port")
            log(f"[cell] {tag}: wr {r.wr_bw_mb_s:.1f} rd {r.rd_bw_mb_s:.1f} MB/s "
                f"({r.wr_cycles}/{r.rd_cycles} cycles, axi_size {r.scenario.axi_size})")
    with open(GRANITE_CSV, newline="") as f:
        want = next(csv.reader(f))
    for prof, path in csv_paths.items():
        with open(path, newline="") as f:
            rows = list(csv.reader(f))
        if rows[0] != want:
            fails.append(f"{prof}: CSV columns {rows[0]} != granite's {want}")
        if len(rows) - 1 != len(recs_by_prof[prof]):
            fails.append(f"{prof}: CSV has {len(rows) - 1} rows for "
                         f"{len(recs_by_prof[prof])} records")
    return n, fails


@cocotb.test(timeout_time=4000, timeout_unit="ms")
async def cocotb_test_gabbro_char_profiles(dut):
    cell = os.environ["TEST_CELL"]
    profiles = os.environ["CHAR_PROFILES"].split(",")
    csv_template = os.environ["CHAR_CSV"]
    h = UartSimHarness(dut, clk_period_ns=MC_NS, clks_per_bit=CLKS_PER_BIT,
                       idle_inputs={"phy_dfi_init_complete": 0,
                                    "phy_dfi_ctrlupd_ack": 0,
                                    "phy_dfi_phyupd_req": 0,
                                    "phy_dfi_phyupd_type": 0})
    await h.start()
    _slave, _mem = _k7ddrphy_bfm(dut, dut._log)
    drv = GabbroCharDriver(bridge=h.make_bridge(), board=None)

    def prog():
        info = bring_up(drv, level_json=None, log=dut._log.info)
        recs = run_profiles(drv, profiles, txn_scale=1, csv_template=csv_template,
                            report=False,
                            progress=lambda nm, i, n: dut._log.info(f"[char {i}/{n}] {nm}"))
        return info, recs

    info, recs = await bridge(prog)()
    dut._log.info(f"BRING-UP {cell}: {info}")
    n, fails = _check(recs, {p: csv_template.format(profile=p) for p in profiles},
                      dut._log.info)
    npw, pfails = _check_perf(drv, recs, dut._log.info)
    fails += pfails
    dut._log.info(f"{cell}: {npw} PERF windows checked")
    dut._log.info(f"{cell}: {n} records over {profiles}")
    assert not fails, "\n  ".join(fails)


_FUNC = list(_CELLS)
_LEVEL = (os.environ.get("REG_LEVEL") or os.environ.get("TEST_LEVEL") or "FUNC").upper()
_PARAMS = {"GATE": ["char_every"], "FUNC": _FUNC, "FULL": _FUNC}.get(_LEVEL, _FUNC)


@pytest.mark.parametrize("cell", _PARAMS)
def test_gabbro_char_profiles(request, cell):
    module, repo_root, tests_dir, log_dir, _ = get_paths({})
    dut_name = "gabbro_char_uart_tb_top"
    test_name = f"test_gabbro_char_profiles_{cell}"
    verilog_sources, includes = get_sources_from_filelist(
        repo_root=repo_root,
        filelist_path=("projects/fpga-systems/Genesys2/mem-ctrl-ip/gabbro/"
                       "dv/filelists/gabbro_char_uart_tb_top.f"))
    sim_build = sim_build_path(tests_dir, test_name)
    os.makedirs(sim_build, exist_ok=True)
    os.makedirs(log_dir, exist_ok=True)
    csv_template = os.path.join(log_dir, f"char_gabbro_sim_{cell}_{{profile}}.csv")
    run(python_search=[tests_dir], verilog_sources=verilog_sources,
        includes=includes, toplevel=dut_name, module=module,
        testcase="cocotb_test_gabbro_char_profiles",
        sim_build=sim_build, simulator="verilator",
        parameters={"CLKS_PER_BIT": str(CLKS_PER_BIT), "CLK_HZ": str(CLK_HZ),
                    "AXI_DATA_WIDTH": str(AXI_DATA_WIDTH)},
        extra_env={"DUT": dut_name, "TEST_CELL": cell, "TEST_LEVEL": _LEVEL,
                   "COCOTB_LOG_LEVEL": "INFO", "CHAR_CSV": csv_template,
                   **_CELLS[cell],
                   "SEED": os.environ.get("SEED", str(random.randint(0, 99999))),
                   "COCOTB_RESULTS_FILE": os.path.join(log_dir, f"results_{test_name}.xml")},
        compile_args=["+define+USE_ASYNC_RESET", FIELD_COMBO_VLT,
                      "-Wno-UNUSED", "-Wno-UNDRIVEN", "-Wno-CASEINCOMPLETE",
                      "-Wno-SELRANGE", "-Wno-DECLFILENAME", "-Wno-UNUSEDSIGNAL",
                      "-Wno-VARHIDDEN", "-Wno-CASEOVERLAP", "-Wno-MODDUP",
                      "-Wno-PINMISSING"],
        waves=bool(int(os.environ.get("WAVES", "0"))),
        keep_files=True, timescale="1ns/1ps")
