# SPDX-License-Identifier: MIT
# SPDX-FileCopyrightText: 2026 sean galloway

"""pumice_top: no demand command fires while init_done is low
(memory-controllers BUG-016).

BANK_PICK gated demand with ``w_dmd_en = !w_rq_en || init_done_i``: on a
build with RESTART_QUIESCE 0 (pumice's and granite's default, both Nexys A7
board SKUs) demand was enabled during init, and the init override wins only
in the cycles its command is valid, so a queued ACT / RD / WR (or the
idle-timeout PRE) could fire in the waits between init commands and break the
JEDEC init sequence. The FR-FCFS core never allowed it.

Built with RESTART_QUIESCE 0 (the default) on BANK_PICK (the default). The
init waits are made non-zero so the init sequence has gaps a demand command
could fall into. The check is taken at the arbiter's fire stage every aclk:
while init_done is low the only command that may fire is the override (the
init sequencer's own command); a demand fire (main lane, the row lane, or the
idle-timeout PRE) is a failure. Every AXI transaction must complete with the
right data afterwards.

* ``traffic_before_init`` -- AXI writes (then reads) are issued before the
  init sequence has run, so they sit in the record store while it runs.
* ``restart_with_traffic`` -- CTRL.init_force_restart is pulsed on an idle
  close-page controller and eight AXI ids then write and read across every
  bank while the init sequence re-runs (RESTART_QUIESCE is not built).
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
# gaps between the init commands (aclk); the sequence stays JEDEC-legal
INIT_WAITS = {"t_init_wait": 64, "t_dll_wait": 64, "t_mrd_wait": 24,
              "t_rp_wait": 24, "t_rfc_wait": 48}


def _addr(rng):
    # bank_lsb 10 (program_defaults): [burst offset | col | bank | row]
    col_burst = rng.randrange(0, 1 << COL_WIDTH, BL)
    bank = rng.randrange(NUM_BANKS)
    row = rng.randrange(4)
    word = col_burst | (bank << COL_WIDTH) | (row << (COL_WIDTH + 3))
    return (word * (DRAM_BEAT // 8)) & ~(BEAT_BYTES - 1)


async def _idle(dut, n):
    for _ in range(n):
        await RisingEdge(dut.aclk)


async def _batch(coros):
    tasks = [cocotb.start_soon(c) for c in coros]
    return [await t for t in tasks]


async def _traffic(tb, fails, *, seed, n, rounds=1, width=8):
    rng = random.Random(seed)
    addrs = list(dict.fromkeys(_addr(rng) for _ in range(n)))
    wr, rd = tb.axi_master_wr, tb.axi_master_rd
    for r in range(rounds):
        wrote = {a: rng.getrandbits(DW) for a in addrs}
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
                    fails.append(f"seed {seed} round {r}: 0x{a:08X} wrote 0x{wrote[a]:X}, read 0x{got:X}")
                    tb.log.error(fails[-1])


class _InitDemandWatch:
    """Every aclk: with init_done low, nothing but the override may fire."""

    def __init__(self, dut, fails):
        self.arb = dut.u_top.u_core.u_sched_plane.g_bank_pick.u_bank_pick
        self.dut, self.fails = dut, fails
        self.bad = 0
        self.init_low_cycles = 0
        self._stop = False

    async def run(self):
        a = self.arb
        cyc = 0
        while not self._stop:
            await RisingEdge(self.dut.aclk)
            cyc += 1
            if int(a.init_done_i.value):
                continue
            self.init_low_cycles += 1
            main = int(a.w_fire.value) and not int(a.w_ovr_vld.value)
            lane = int(a.w2_fire.value)
            if main or lane:
                self.bad += 1
                if self.bad <= 10:
                    kind = ("timeout PRE" if main and not int(a.w_dmd_ok.value)
                            else "row lane" if lane and not main else "demand")
                    msg = (f"cycle {cyc}: {kind} command fired with init_done low "
                           f"(evt act={int(a.evt_act_o.value)} rd={int(a.evt_rd_o.value)} "
                           f"wr={int(a.evt_wr_o.value)} pre={int(a.evt_pre_o.value)})")
                    self.fails.append(msg)
                    self.dut._log.error(msg)

    def stop(self):
        self._stop = True


@cocotb.test(timeout_time=400, timeout_unit="ms")
async def cocotb_test_pumice_init_demand_gate(dut):
    tt = os.environ.get("TEST_TYPE", "traffic_before_init")
    random.seed(int(os.environ.get("SEED", "1")))
    tb = PumiceTopCsrTB(dut, dram_beat_width=DRAM_BEAT, dfi_rate=DFI_RATE,
                        dram_bl=BL, num_ranks=1, num_banks=NUM_BANKS,
                        row_width=ROW_WIDTH, col_width=COL_WIDTH, mem_type="DDR2")
    await tb.reset()
    tb.init_dfi_slave()
    fails = []
    watch = _InitDemandWatch(dut, fails)
    wt = cocotb.start_soon(watch.run())

    if tt == "traffic_before_init":
        tb.init_axi_masters()
        tb.set_axi_timing_profile("backtoback")
        # these wait out the CSR programming and the whole init sequence
        for m in (tb.axi_master_wr, tb.axi_master_rd):
            m.timeout_cycles = 50000
        early = cocotb.start_soon(_traffic(tb, fails, seed=41, n=24, rounds=2))
        await _idle(dut, 30)       # the AWs / ARs are in before init runs
        await tb.program_defaults(page_policy=1, mem_type="DDR2", init_waits=INIT_WAITS)
        await tb.wait_for_init_done(timeout_cycles=20000)
        await early
        await _traffic(tb, fails, seed=42, n=48)
    elif tt == "restart_with_traffic":
        # CLOSE page: every column auto-precharges, so no row is left open
        # when the restart lands. A non-quiescing restart with rows open is
        # outside the contract (that is what RESTART_QUIESCE / MC-041 is for):
        # the init PREs close the device's rows behind the controller's image.
        await tb.program_defaults(page_policy=2, mem_type="DDR2")
        await tb.wait_for_init_done()
        tb.init_axi_masters()
        tb.set_axi_timing_profile("backtoback")
        await _traffic(tb, fails, seed=51, n=32)
        await tb.program_init_waits(INIT_WAITS)
        # no row open when the restart lands (the controller's bank image)
        arb = dut.u_top.u_core.u_sched_plane.g_bank_pick.u_bank_pick
        for _ in range(4000):
            await RisingEdge(dut.aclk)
            if int(arb.bank_row_active_i.value) == 0:
                break
        else:
            fails.append("a row was still open 4000 aclk after the traffic "
                         f"(bank_row_active 0x{int(arb.bank_row_active_i.value):X})")
        await _idle(dut, 20)
        await tb.csr_write_field("CTRL", "init_force_restart", 1)
        dropped = back = False
        for _ in range(2000):
            await RisingEdge(dut.aclk)
            if not int(dut.init_done_o.value):
                dropped = True
                tb.log.info("restart: init_done dropped")
                break
        # traffic queued while the init sequence re-runs
        queued = cocotb.start_soon(_traffic(tb, fails, seed=52, n=96, rounds=2))
        for _ in range(100000):
            await RisingEdge(dut.aclk)
            if int(dut.init_done_o.value):
                back = True
                tb.log.info("restart: init_done back")
                break
        await tb.csr_write_field("CTRL", "init_force_restart", 0)
        await queued
        if not dropped:
            fails.append("init_done never dropped after the restart")
        if not back:
            fails.append("init never completed after the restart")
        await _traffic(tb, fails, seed=53, n=32)
    else:
        raise ValueError(f"Unknown TEST_TYPE: {tt}")

    await _idle(dut, 20)
    watch.stop()
    await wt
    tb.log.info(f"init_done low for {watch.init_low_cycles} aclk; "
                f"{watch.bad} demand fire(s) in that time")
    assert not fails, f"{len(fails)} check(s) failed:\n  " + "\n  ".join(fails[:20])


_LEVEL = (os.environ.get("REG_LEVEL") or os.environ.get("TEST_LEVEL") or "FUNC").upper()
_GATE = ["restart_with_traffic"]
_FUNC = _GATE + ["traffic_before_init"]
_PARAMS = {"GATE": _GATE, "FUNC": _FUNC, "FULL": _FUNC}.get(_LEVEL, _FUNC)


@pytest.mark.parametrize("test_type", _PARAMS)
def test_pumice_init_demand_gate(request, test_type):
    module, repo_root, tests_dir, log_dir, _ = get_paths({})
    dut_name = "pumice_top_csr_tb_top"
    test_name = f"test_pumice_init_demand_gate_{test_type}"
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
              "RESTART_QUIESCE": "0"}
    env = {"DUT": dut_name, "TEST_TYPE": test_type, "TEST_LEVEL": _LEVEL,
           "COCOTB_LOG_LEVEL": "INFO",
           "SEED": os.environ.get("SEED", str(random.randint(0, 99999))),
           "COCOTB_RESULTS_FILE": os.path.join(log_dir, f"results_{test_name}.xml"),
           "DFI_RATE": str(DFI_RATE), "DRAM_BEAT_WIDTH": str(DRAM_BEAT),
           "DRAM_BL": str(BL), "NUM_RANKS": "1"}
    run(python_search=[tests_dir], verilog_sources=verilog_sources,
        includes=includes, toplevel=dut_name, module=module,
        testcase="cocotb_test_pumice_init_demand_gate",
        sim_build=sim_build, simulator="verilator",
        extra_env=env, parameters=params,
        compile_args=["+define+USE_ASYNC_RESET", "--public-flat-rw", FIELD_COMBO_VLT],
        keep_files=True, timescale="1ns/1ps")
