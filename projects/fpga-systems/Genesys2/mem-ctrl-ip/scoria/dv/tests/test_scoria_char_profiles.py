# SPDX-License-Identifier: MIT
# SPDX-FileCopyrightText: 2026 sean galloway
"""scoria on the Genesys 2: gabbro's char profiles, end to end, in sim.

gabbro's profile sim test (gabbro/dv/tests/test_gabbro_char_profiles.py) on
scoria: the host program the board runs for the scoria-vs-gabbro comparison
(host/scoria_char_profiles.py: gabbro_char_profiles.bring_up() then
run_profiles(), i.e. pumice_char.run_profile against ScoriaCharDriver) drives
the FULL scoria_char_harness over the cocotb UART, on the same k7ddrphy DFI
model as the scoria board gate (test_scoria_char_uart._k7ddrphy_bfm,
imported, not copied). All four of gabbro's configs (defaults,
bank_interleave, open_page, close_page) are programmed by name on scoria's
map here before any board run.
Only txn_scale (1) and the UART divisor differ from the board run; the cell
narrows a profile with pumice_char's own CHAR_CONFIGS / CHAR_FAMILIES knobs,
passed explicitly through the runner's environment.

Pass, per cell: every record ok with 0 mismatched beats; both directions
timed by the harness timer (wr / rd cycles > 0) and no faster than the port
(one full AXI beat -- 32 bytes on the 256-bit build -- per clock); the clock the records were scaled by is
the bitstream's; and the CSV carries granite's columns exactly (the header of
granite's sku100head board CSV), so compare_gabbro_granite.py reads the two
the same way. (Granite's header file is the reference
gabbro's test uses; scoria's CSV must match it too.)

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
_AREA = os.path.join(_REPO, "projects/fpga-systems/Genesys2/mem-ctrl-ip/scoria")
_GABBRO = os.path.join(_REPO, "projects/fpga-systems/Genesys2/mem-ctrl-ip/gabbro")
_TESTS = os.path.dirname(os.path.abspath(__file__))
for _p in (_TESTS, os.path.join(_AREA, "host"), os.path.join(_GABBRO, "host"),
           os.path.join(_REPO, "projects/fpga-systems/bin")):
    if _p not in sys.path:
        sys.path.insert(0, _p)

# The board build constants and the k7ddrphy model: ONE definition, the gate's.
from test_scoria_char_uart import (  # noqa: E402
    AXI_DATA_WIDTH, CLK_HZ, CLKS_PER_BIT, MC_NS, _k7ddrphy_bfm)
from scoria_g2 import ScoriaCharDriver  # noqa: E402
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
    # the other two presets (static open / close page on the row-major map)
    # through the multi-generator path (scoria addition).
    "char_open_close": {"CHAR_PROFILES": "multigen",
                        "CHAR_CONFIGS": "open_page,close_page",
                        "CHAR_SC_OVER": "txn_count=32"},
}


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
async def cocotb_test_scoria_char_profiles(dut):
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
    drv = ScoriaCharDriver(bridge=h.make_bridge(), board=None)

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
    dut._log.info(f"{cell}: {n} records over {profiles}")
    assert not fails, "\n  ".join(fails)


_FUNC = list(_CELLS)
_LEVEL = (os.environ.get("REG_LEVEL") or os.environ.get("TEST_LEVEL") or "FUNC").upper()
_PARAMS = {"GATE": ["char_every"], "FUNC": _FUNC, "FULL": _FUNC}.get(_LEVEL, _FUNC)


@pytest.mark.parametrize("cell", _PARAMS)
def test_scoria_char_profiles(request, cell):
    module, repo_root, tests_dir, log_dir, _ = get_paths({})
    dut_name = "scoria_char_uart_tb_top"
    test_name = f"test_scoria_char_profiles_{cell}"
    verilog_sources, includes = get_sources_from_filelist(
        repo_root=repo_root,
        filelist_path=("projects/fpga-systems/Genesys2/mem-ctrl-ip/scoria/"
                       "dv/filelists/scoria_char_uart_tb_top.f"))
    sim_build = sim_build_path(tests_dir, test_name)
    os.makedirs(sim_build, exist_ok=True)
    os.makedirs(log_dir, exist_ok=True)
    csv_template = os.path.join(log_dir, f"char_scoria_sim_{cell}_{{profile}}.csv")
    run(python_search=[tests_dir], verilog_sources=verilog_sources,
        includes=includes, toplevel=dut_name, module=module,
        testcase="cocotb_test_scoria_char_profiles",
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
