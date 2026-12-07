# SPDX-License-Identifier: MIT
# SPDX-FileCopyrightText: 2026 sean galloway
"""LiteDRAM DDR3 yardstick: the board's host program against the board's
harness, in sim, before anyone programs the Genesys 2.

The tb top wraps litedram_ddr3_char_harness (unchanged) around LiteX's
simulation core litedram_genesys2_ddr3_sim -- the same yml as the board core
(controller, 256-bit AXI frontend, VexRiscv BIOS), SDRAMPHYModel in place of
the k7ddrphy. The host is the board's: litedram_char.smoke() and
gabbro_char_profiles.run_profiles() against LiteDramCharDriver over the
cocotb UART (UARTAxiBridge(channel=...)). Only txn_scale (1) and the UART
divisor differ from the board run.

What the sim does NOT cover: the k7ddrphy, its BIOS leveling and the pads
(Xilinx primitives; the board smoke is their gate).

Cells:
  smoke       write / read-back at address 0 and high in the 1 GiB
  char_every  `every` on gabbro's shipped config (defaults)
  char_paths  half_burst (narrow 16-byte beats), windows, concurrent

Pass, per record: ok with 0 mismatched beats, both directions timed, no
faster than the 3200 MB/s port, and the CSV in granite's / gabbro's columns.

Pattern B: cocotb_test_* function, pytest wrapper launches it.
"""

import csv
import os
import random
import shutil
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
_AREA = os.path.join(_REPO, "projects/fpga-systems/Genesys2/mem-ctrl-ip/litedram")
_TESTS = os.path.dirname(os.path.abspath(__file__))
for _p in (_TESTS, os.path.join(_AREA, "host"),
           os.path.join(_REPO, "projects/fpga-systems/bin")):
    if _p not in sys.path:
        sys.path.insert(0, _p)

from litedram_char import LiteDramCharDriver, bring_up, smoke  # noqa: E402
from gabbro_char_profiles import run_profiles  # noqa: E402

CLK_HZ = 100_000_000
CLK_NS = 10.0
CLKS_PER_BIT = int(os.environ.get("TEST_CLKS_PER_BIT", "4"))   # sim UART only
AXI_BEAT = 32
_SIM_GW = os.path.join(_AREA, "build-litedram-char/gen/sim/gateware")
_SIM_CORE = os.path.join(_SIM_GW, "litedram_genesys2_ddr3_sim.v")
_SIM_INIT = [os.path.join(_SIM_GW, f) for f in
             ("litedram_genesys2_ddr3_sim_rom.init", "litedram_genesys2_ddr3_sim_sram.init")]
GRANITE_CSV = os.path.join(
    _REPO, "projects/fpga-systems/NexysA7/mem-ctrl-ip-ddr2/ddr2-characterization",
    "char_results/csv/char_granite_sku100head_every_2026-11-29.csv")

_CELLS = {
    "smoke": {},
    "char_every": {"CHAR_PROFILES": "every", "CHAR_CONFIGS": "defaults"},
    "char_paths": {"CHAR_PROFILES": "half_burst,windows,concurrent",
                   "CHAR_CONFIGS": "defaults", "CHAR_SC_OVER": "txn_count=32"},
}


def _check(recs_by_prof, csv_paths, log):
    fails = []
    peak = AXI_BEAT * CLK_HZ / 1e6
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
                fails.append(f"{tag}: untimed (wr {r.wr_cycles} rd {r.rd_cycles})")
            if abs(r.clk_mhz - CLK_HZ / 1e6) > 1e-6:
                fails.append(f"{tag}: scaled by {r.clk_mhz} MHz")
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
            fails.append(f"{prof}: CSV rows {len(rows) - 1} != records")
    return n, fails


@cocotb.test(timeout_time=20000, timeout_unit="ms")
async def cocotb_test_litedram_ddr3_char(dut):
    cell = os.environ["TEST_CELL"]
    h = UartSimHarness(dut, clk_period_ns=CLK_NS, clks_per_bit=CLKS_PER_BIT)
    await h.start()
    drv = LiteDramCharDriver(bridge=h.make_bridge(), board=None)

    if cell == "smoke":
        def prog():
            info = bring_up(drv, log=dut._log.info)
            r0 = smoke(drv, txns=16, burst_len=4, log=dut._log.info)
            # high in the device: the top address bits reach the core
            r1 = smoke(drv, txns=32, burst_len=8, start_addr=0x3FF0_0000,
                       seed=0x5EED0001, log=dut._log.info)
            return info, [r0, r1]
        info, rs = await bridge(prog)()
        dut._log.info(f"BRING-UP: {info}")
        assert all(r.passed for r in rs), [(r.start_addr, r.beats_mismatched, r.errors, r.crc)
                                           for r in rs]
        return

    profiles = os.environ["CHAR_PROFILES"].split(",")
    csv_template = os.environ["CHAR_CSV"]

    def prog():
        info = bring_up(drv, log=dut._log.info)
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


_LEVEL = (os.environ.get("REG_LEVEL") or os.environ.get("TEST_LEVEL") or "FUNC").upper()
_PARAMS = {"GATE": ["smoke"]}.get(_LEVEL, list(_CELLS))


@pytest.mark.parametrize("cell", _PARAMS)
def test_litedram_ddr3_char(request, cell):
    module, repo_root, tests_dir, log_dir, _ = get_paths({})
    if not os.path.exists(_SIM_CORE) or os.path.getsize(_SIM_INIT[0]) == 0:
        pytest.skip("LiteDRAM sim core / BIOS ROM not generated: "
                    "build-litedram-char/regen.sh")
    dut_name = "litedram_ddr3_char_uart_tb_top"
    test_name = f"test_litedram_ddr3_char_{cell}"
    verilog_sources, includes = get_sources_from_filelist(
        repo_root=repo_root,
        filelist_path=("projects/fpga-systems/Genesys2/mem-ctrl-ip/litedram/"
                       "dv/filelists/litedram_ddr3_char_uart_tb_top.f"))
    sim_build = sim_build_path(tests_dir, test_name)
    os.makedirs(sim_build, exist_ok=True)
    for f in _SIM_INIT:        # the core's $readmemh names are bare: the sim's cwd
        shutil.copy(f, sim_build)
    os.makedirs(log_dir, exist_ok=True)
    csv_template = os.path.join(log_dir, f"char_litedram_sim_{cell}_{{profile}}.csv")
    run(python_search=[tests_dir], verilog_sources=verilog_sources,
        includes=includes, toplevel=dut_name, module=module,
        testcase="cocotb_test_litedram_ddr3_char",
        sim_build=sim_build, simulator="verilator",
        parameters={"CLKS_PER_BIT": str(CLKS_PER_BIT), "CLK_HZ": str(CLK_HZ)},
        extra_env={"DUT": dut_name, "TEST_CELL": cell, "TEST_LEVEL": _LEVEL,
                   "COCOTB_LOG_LEVEL": "INFO", "CHAR_CSV": csv_template,
                   **_CELLS[cell],
                   "SEED": os.environ.get("SEED", str(random.randint(0, 99999))),
                   "COCOTB_RESULTS_FILE": os.path.join(log_dir, f"results_{test_name}.xml")},
        compile_args=["+define+USE_ASYNC_RESET", FIELD_COMBO_VLT,
                      "-Wno-UNUSED", "-Wno-UNDRIVEN", "-Wno-CASEINCOMPLETE",
                      "-Wno-SELRANGE", "-Wno-DECLFILENAME", "-Wno-UNUSEDSIGNAL",
                      "-Wno-VARHIDDEN", "-Wno-CASEOVERLAP", "-Wno-MODDUP",
                      "-Wno-PINMISSING", "-Wno-WIDTH", "-Wno-IMPLICIT",
                      "-Wno-fatal", "-Wno-WIDTHTRUNC", "-Wno-WIDTHEXPAND",
                      "-Wno-UNOPTFLAT"],
        waves=bool(int(os.environ.get("WAVES", "0"))),
        keep_files=True, timescale="1ns/1ps")
