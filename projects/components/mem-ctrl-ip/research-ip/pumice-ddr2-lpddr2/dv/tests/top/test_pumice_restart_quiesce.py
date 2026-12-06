# SPDX-License-Identifier: MIT
# SPDX-FileCopyrightText: 2026 sean galloway

"""pumice_top: the quiescing runtime restart (memory-controllers MC-041).

Pumice parity with scoria TASK-012 (the Micro Architect, 2026-12-06: "pumice
should have any programming guards that scoria is getting"). Built with
RESTART_QUIESCE = 1 (pumice_top's default is 0, so the shipping build is
bit-identical); the runtime enable is CTRL.restart_quiesce_en (reset 0).

* ``quiesce_under_traffic`` -- CTRL.restart_quiesce_en = 1, then
  CTRL.init_force_restart pulsed while eight AXI ids write and read across
  every bank with rows open. init_done must drop and come back, every open
  bank must be closed in the DFI model's bank image when init completes again
  (the controller's image and the device agree), and every transaction must
  complete with the right data, before and after the restart.
* ``legacy_idle`` -- CTRL.restart_quiesce_en = 0 (reset): a restart of an
  idle controller with nothing open re-runs the init chain at once and the
  controller works after it, as before.
"""

import os
import random
import sys

import cocotb
import pytest
from cocotb.triggers import RisingEdge
from cocotb_test.simulator import run

from TBClasses.shared.filelist_utils import get_sources_from_filelist
from TBClasses.shared.utilities import get_paths, sim_build_path
from TBClasses.shared.verilator_cfg import FIELD_COMBO_VLT

_DV_DIR = os.path.abspath(os.path.join(os.path.dirname(__file__), "../.."))
if _DV_DIR not in sys.path:
    sys.path.insert(0, _DV_DIR)

from tbclasses.pumice_top_csr_tb import PumiceTopCsrTB  # noqa: E402

_FILELIST = ("projects/components/mem-ctrl-ip/research-ip/pumice-ddr2-lpddr2/"
             "dv/filelists/pumice_top_csr_tb_top.f")
DFI_RATE, DRAM_BEAT, BL = 2, 64, 8
NUM_BANKS, ROW_WIDTH, COL_WIDTH = 8, 14, 10
DW = DRAM_BEAT * DFI_RATE
BEAT_BYTES = DW // 8
BURST_BYTES = BEAT_BYTES * max(1, (BL * DRAM_BEAT) // DW)   # one DRAM burst


def _addr(rng):
    # bank_lsb 10 (program_defaults): [burst offset | col | bank | row]
    col_burst = rng.randrange(0, 1 << COL_WIDTH, BL)
    bank = rng.randrange(NUM_BANKS)
    row = rng.randrange(4)
    word = col_burst | (bank << COL_WIDTH) | (row << (COL_WIDTH + 3))
    return (word * (DRAM_BEAT // 8)) & ~(BEAT_BYTES - 1)


def _pattern(rng):
    return rng.getrandbits(DW)


async def _idle(dut, n):
    for _ in range(n):
        await RisingEdge(dut.aclk)


async def _traffic(tb, fails, *, seed, n, rounds=1, width=8):
    rng = random.Random(seed)
    addrs = list(dict.fromkeys(_addr(rng) for _ in range(n)))
    wr, rd = tb.axi_master_wr, tb.axi_master_rd

    async def _batch(coros):
        tasks = [cocotb.start_soon(c) for c in coros]
        return [await t for t in tasks]

    for r in range(rounds):
        wrote = {a: _pattern(rng) for a in addrs}
        for i in range(0, len(addrs), width):
            grp = addrs[i:i + width]
            await _batch([wr.single_write(a, wrote[a], id=j) for j, a in enumerate(grp)])
        order = addrs[:]
        rng.shuffle(order)
        for i in range(0, len(order), width):
            grp = order[i:i + width]
            vals = await _batch([rd.single_read(a, id=j) for j, a in enumerate(grp)])
            for a, got in zip(grp, vals):
                if got != wrote[a]:
                    fails.append(f"round {r}: 0x{a:08X} wrote 0x{wrote[a]:X}, read 0x{got:X}")
                    tb.log.error(fails[-1])


@cocotb.test(timeout_time=400, timeout_unit="ms")
async def cocotb_test_pumice_restart_quiesce(dut):
    tt = os.environ.get("TEST_TYPE", "quiesce_under_traffic")
    random.seed(int(os.environ.get("SEED", "1")))
    tb = PumiceTopCsrTB(dut, dram_beat_width=DRAM_BEAT, dfi_rate=DFI_RATE,
                        dram_bl=BL, num_ranks=1, num_banks=NUM_BANKS,
                        row_width=ROW_WIDTH, col_width=COL_WIDTH, mem_type="DDR2")
    await tb.reset()
    tb.init_dfi_slave()
    # page_policy 1 = OPEN: rows stay open, which is what a restart must close
    await tb.program_defaults(page_policy=1, mem_type="DDR2")
    await tb.wait_for_init_done()
    tb.init_axi_masters()
    tb.set_axi_timing_profile("backtoback")
    fails = []

    def chk(c, m):
        if not c:
            fails.append(m)
            tb.log.error(m)

    async def _restart_and_wait():
        await tb.csr_write_field("CTRL", "init_force_restart", 1)
        dropped = False
        for _ in range(2000):
            await RisingEdge(dut.aclk)
            if not int(dut.init_done_o.value):
                dropped = True
                break
        back = False
        for _ in range(400000):
            await RisingEdge(dut.aclk)
            if int(dut.init_done_o.value):
                back = True
                break
        clean = all(b.row is None for b in tb.dfi_slave.dram.banks)
        await tb.csr_write_field("CTRL", "init_force_restart", 0)
        return dropped, back, clean

    if tt == "quiesce_under_traffic":
        await tb.csr_write_field("CTRL", "restart_quiesce_en", 1)
        await _traffic(tb, fails, seed=3, n=32)          # rows open before the restart
        st = {}

        async def restarter():
            await _idle(dut, 300)
            st["r"] = await _restart_and_wait()
        rt = cocotb.start_soon(restarter())
        await _traffic(tb, fails, seed=5, n=96, rounds=3)
        await rt
        dropped, back, clean = st["r"]
        chk(dropped, "init_done never dropped after the restart")
        chk(back, "init never completed again after the quiescing restart")
        chk(clean, "a bank was still open in the DFI model when init completed "
                   "again: the quiesce did not close every bank before the init "
                   "chain re-ran, so the controller's bank image and the device "
                   "disagree")
        await _traffic(tb, fails, seed=6, n=32)
    elif tt == "legacy_idle":
        # CTRL.restart_quiesce_en at reset (0); nothing has opened a row
        dropped, back, _ = await _restart_and_wait()
        chk(dropped, "init_done never dropped after the restart")
        chk(back, "init never completed again after the restart")
        await _traffic(tb, fails, seed=7, n=48)
    else:
        raise ValueError(f"Unknown TEST_TYPE: {tt}")

    await _idle(dut, 20)
    assert not fails, f"{len(fails)} check(s) failed:\n  " + "\n  ".join(fails[:20])


_LEVEL = (os.environ.get("REG_LEVEL") or os.environ.get("TEST_LEVEL") or "FUNC").upper()
_GATE = ["quiesce_under_traffic"]
_FUNC = _GATE + ["legacy_idle"]
_PARAMS = {"GATE": _GATE, "FUNC": _FUNC, "FULL": _FUNC}.get(_LEVEL, _FUNC)


@pytest.mark.parametrize("test_type", _PARAMS)
def test_pumice_restart_quiesce(request, test_type):
    module, repo_root, tests_dir, log_dir, _ = get_paths({})
    dut_name = "pumice_top_csr_tb_top"
    test_name = f"test_pumice_restart_quiesce_{test_type}"
    verilog_sources, includes = get_sources_from_filelist(
        repo_root=repo_root, filelist_path=_FILELIST)
    sim_build = sim_build_path(tests_dir, test_name)
    os.makedirs(sim_build, exist_ok=True)
    os.makedirs(log_dir, exist_ok=True)
    params = {"AXI_ID_WIDTH": "8", "AXI_ADDR_WIDTH": "32", "NUM_RANKS": "1",
              "NUM_BANKS": str(NUM_BANKS), "ROW_WIDTH": str(ROW_WIDTH),
              "COL_WIDTH": str(COL_WIDTH), "DFI_RATE": str(DFI_RATE),
              "DRAM_BEAT_WIDTH": str(DRAM_BEAT), "DRAM_BL": str(BL),
              "NUM_ENTRIES": "8", "N_SRAM_SLOTS": "8",
              "RESTART_QUIESCE": "1"}
    env = {"DUT": dut_name, "TEST_TYPE": test_type, "TEST_LEVEL": _LEVEL,
           "COCOTB_LOG_LEVEL": "INFO",
           "SEED": os.environ.get("SEED", str(random.randint(0, 99999))),
           "COCOTB_RESULTS_FILE": os.path.join(log_dir, f"results_{test_name}.xml"),
           "DFI_RATE": str(DFI_RATE), "DRAM_BEAT_WIDTH": str(DRAM_BEAT),
           "DRAM_BL": str(BL), "NUM_RANKS": "1"}
    run(python_search=[tests_dir], verilog_sources=verilog_sources,
        includes=includes, toplevel=dut_name, module=module,
        testcase="cocotb_test_pumice_restart_quiesce",
        sim_build=sim_build, simulator="verilator",
        extra_env=env, parameters=params,
        compile_args=["+define+USE_ASYNC_RESET", "--public-flat-rw", FIELD_COMBO_VLT],
        keep_files=True, timescale="1ns/1ps")
