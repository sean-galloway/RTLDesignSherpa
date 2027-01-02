# SPDX-License-Identifier: MIT
# SPDX-FileCopyrightText: 2027 sean galloway

"""gabbro_core: the runtime restart and the ZQ placement policy, under load.

  restart_*     memory-controllers BUG-022. CTRL.init_force_restart is pulsed
                eight times under live traffic with t_init_wait SHORTER than the
                scheduler's command release line. RESET# must not fall with a
                bank open, a burst in flight or a command still to come. Before
                the fix the quiesce looked at the bank image only, which clears
                at the pick, CMD_DELAY cycles before the PRE reaches the wire.
  zq_immediate  placement 0: a ZQCS goes out with demand pending (the control
                for the two cells below; without it they prove nothing).
  zq_defer      memory-controllers BUG-008. placement 1, no cap: no ZQCS is
                granted while demand is pending, and it goes out once demand stops.
  zq_defer_cap  placement 1 with ZQ overdue_max: the deferral ends at the cap
                with demand still pending.

Pattern B: cocotb_test_* functions, pytest wrappers launch them.
"""

import json
import os
import random
import sys

import cocotb
import pytest
from cocotb.triggers import FallingEdge, RisingEdge
from cocotb_test.simulator import run

from TBClasses.shared.filelist_utils import get_sources_from_filelist
from TBClasses.shared.utilities import get_paths, sim_build_path

_DV_DIR = os.path.abspath(os.path.join(os.path.dirname(__file__), "../.."))
if _DV_DIR not in sys.path:
    sys.path.insert(0, _DV_DIR)

from tbclasses.gabbro_core_tb import GabbroCoreTB  # noqa: E402

ROW_WIDTH, COL_WIDTH, NUM_BANKS = 15, 10, 8
DFI_RATE, DRAM_BL = 4, 8
DRAM_BEAT_WIDTH, DRAM_DEVICE_WIDTH = 64, 32

RESTARTS = 8
ZQ_INTERVAL, ZQ_CAP = 150, 200

# t_init covers the DFI plane's own latency (longer through the clock crossing)
# but not the release line in front of it.
_CELLS = {
    "restart_1clk": {"cdc": 0, "knobs": {"t_init": 0}},
    "restart_cdc": {"cdc": 1, "knobs": {"t_init": 2}},
    # the board build: one clock, the row lane on, the k7ddrphy phases
    "restart_lane": {"cdc": 0, "knobs": {"t_init": 0, "dual_issue": 1, "rd_phase": 2,
                                         "wr_phase": 3, "row_phase": 0}},
    "zq_immediate": {"cdc": 1, "knobs": {"zq_en": 1, "zq_interval": ZQ_INTERVAL}},
    "zq_defer": {"cdc": 1, "knobs": {"zq_en": 1, "zq_interval": ZQ_INTERVAL,
                                     "zq_placement": 1}},
    "zq_defer_cap": {"cdc": 1, "knobs": {"zq_en": 1, "zq_interval": ZQ_INTERVAL,
                                         "zq_placement": 1,
                                         "zq_overdue_max": ZQ_CAP}},
}


async def _restart_cell(tb, chk, seed):
    dut, slave = tb.dut, tb.dfi_slave
    rng = random.Random(seed)
    tb.start_wire_trace()
    tb.start_restart_watch(dut.u_core)
    rec, open_at_restart = tb.rst, []

    async def restarter():
        for k in range(RESTARTS):
            for _ in range(rng.randrange(60, 200)):
                await RisingEdge(dut.aclk)
            # restart on a cycle with a row open, so there is a PRE to wait for
            for _ in range(2000):
                if any(b.row is not None for b in slave.dram.banks):
                    break
                await RisingEdge(dut.aclk)
            open_at_restart.append(
                [i for i, b in enumerate(slave.dram.banks) if b.row is not None])
            dut.init_restart_i.value = 1
            for _ in range(4):
                await RisingEdge(dut.aclk)
            dut.init_restart_i.value = 0
            for _ in range(5000):
                await RisingEdge(dut.aclk)
                if len(rec["init_done_rises"]) > k:
                    break
            else:
                chk(False, f"init_done never rose after restart {k}")
                return

    task = cocotb.start_soon(restarter())
    fails, st = await tb.run_traffic(240, seed)
    await task
    for f in fails:
        chk(False, f)
    tb.log.info(f"RESTART CHECK: {len(rec['reset_falls'])} RESET# falls, banks "
                f"open at the restart {open_at_restart}, at the fall "
                f"{rec['open_at_fall']}, (reads, writes) in flight at the fall "
                f"{rec['pending_at_fall']}, commands with RESET#/CKE low "
                f"{len(rec['low_cmds'])}; traffic {st}")
    last = [max(w[0] for w in tb.wire if w[0] <= f) for f in rec["reset_falls"]]
    margin = [f - c for f, c in zip(rec["reset_falls"], last)]
    tb.log.info(f"RESTART MARGIN: cycles from the last command on the wire to "
                f"RESET# falling {margin}, t_init_wait {tb.wait['t_init']}")
    if tb.knobs.get("dual_issue"):
        lane = tb.dual_words()
        tb.log.info(f"LANE: {lane}")
        chk(lane["words"] >= 8, f"the row lane rode only {lane['words']} words")
    chk(len(rec["reset_falls"]) == RESTARTS,
        f"RESET# fell {len(rec['reset_falls'])} times for {RESTARTS} restarts")
    chk(all(open_at_restart), f"a restart found no bank open: {open_at_restart}")
    bad = [i for i, b in enumerate(rec["open_at_fall"]) if b]
    chk(not bad, f"restarts {bad}: RESET# fell with banks open "
                 f"{[rec['open_at_fall'][i] for i in bad]}")
    busy = [p for p in rec["pending_at_fall"] if p != (0, 0)]
    chk(not busy, f"RESET# fell with (reads, writes) in flight: {busy}")
    chk(not rec["low_cmds"], f"{len(rec['low_cmds'])} command cycles while RESET# "
                             f"or CKE was low, first {rec['low_cmds'][:3]}")
    chk(not rec["dmd_while_init"], f"demand accepted while init_done was low: "
                                   f"{rec['dmd_while_init'][:3]}")
    chk(st["mismatch"] == 0 and st["bad_placement"] == 0, f"data: {st}")
    chk(not slave.jedec_violations,
        f"{len(slave.jedec_violations)} JEDEC violations, first "
        f"{slave.jedec_violations[:2]}")


async def _zq_cell(tb, chk, tt, seed):
    """Keep the store occupied with reads, and record the demand history at
    every ZQCS the controller counts."""
    dut, core = tb.dut, tb.dut.u_core
    # one bank, a new row every time: each read costs a whole row cycle, so the
    # queue stays occupied
    word = tb.dram_device_bytes
    row0 = random.Random(seed).randrange(1 << (ROW_WIDTH - 1))
    addrs = [(((row0 + i) * NUM_BANKS) << COL_WIDTH) * word for i in range(64)]
    grants = []                      # unbroken demand cycles before each ZQCS
    seen = {"run": 0, "longest": 0}

    async def watch():
        total = int(dut.zq_total_o.value)
        while True:
            await FallingEdge(dut.aclk)
            now = int(dut.zq_total_o.value)
            if now != total:
                grants.append(seen["run"])
                total = now
            seen["run"] = seen["run"] + 1 if int(core.w_demand.value) else 0
            seen["longest"] = max(seen["longest"], seen["run"])

    async def reader(aid):
        await tb._batch([tb._read(aid % 8, addrs[(aid * 7 + k) % len(addrs)])
                         for k in range(12)], "zq reads", timeout_us=2000)

    cocotb.start_soon(watch())
    await tb._batch([reader(i) for i in range(48)], "zq load")
    loaded = list(grants)
    for _ in range(2 * ZQ_INTERVAL + 100):
        await RisingEdge(dut.aclk)
    idle = len(grants) - len(loaded)
    tb.log.info(f"ZQ CHECK {tt}: demand-run length at each ZQCS {loaded}, longest "
                f"run {seen['longest']}, {idle} ZQCS after the load")

    # a request needs a few cycles from the policy to the grant, and the scheduler
    # closes the banks first; `slack` keeps that out of the verdict
    slack = 40
    need = ZQ_INTERVAL + ZQ_CAP + 2 * slack
    chk(seen["longest"] > need, f"demand was never pending for {need} cycles "
                                f"(longest {seen['longest']}): nothing was tested")
    chk(idle >= 1, "no ZQCS went out once the load stopped")
    under = [g for g in loaded if g > slack]
    if tt == "zq_immediate":
        chk(under, "placement 0 never calibrated under demand")
    elif tt == "zq_defer":
        chk(not under, f"placement 1 calibrated after {under} cycles of unbroken "
                       f"demand; it must wait for demand to drop")
    else:
        chk(under, "the cap never forced a ZQCS under demand")
        chk(all(g >= ZQ_CAP for g in under),
            f"a ZQCS went out before the {ZQ_CAP}-cycle cap: {under}")
    chk(not tb.dfi_slave.jedec_violations,
        f"JEDEC violations, first {tb.dfi_slave.jedec_violations[:2]}")


@cocotb.test(timeout_time=60, timeout_unit="sec")
async def cocotb_test_gabbro_core_maint(dut):
    tt = os.environ["TEST_TYPE"]
    seed = int(os.environ["SEED"])
    tb = GabbroCoreTB(dut, row_width=ROW_WIDTH, col_width=COL_WIDTH,
                      num_banks=NUM_BANKS, dram_beat_width=DRAM_BEAT_WIDTH,
                      dram_device_width=DRAM_DEVICE_WIDTH, dfi_rate=DFI_RATE,
                      dram_bl=DRAM_BL,
                      overrides=json.loads(os.environ["GABBRO_KNOBS"]))
    fails = []

    def chk(c, m):
        if not c:
            fails.append(m)
            tb.log.error(m)

    tb.log.info(f"cell {tt} seed {seed}")
    await tb.start()
    assert await tb.complete_init(), "init never completed"
    if tt.startswith("restart"):
        await _restart_cell(tb, chk, seed)
    else:
        await _zq_cell(tb, chk, tt, seed)
    assert not fails, f"{len(fails)} check(s) failed:\n  " + "\n  ".join(fails[:12])


_GATE = ["restart_cdc", "zq_defer"]
_LEVEL = (os.environ.get("REG_LEVEL") or os.environ.get("TEST_LEVEL")
          or "FUNC").upper()


@pytest.mark.parametrize("test_type", _GATE if _LEVEL == "GATE" else list(_CELLS))
def test_gabbro_core_maint(request, test_type):
    module, repo_root, tests_dir, log_dir, _ = get_paths({})
    dut_name = "gabbro_core_tb"          # the DV wrapper, not gabbro_core
    test_name = f"test_gabbro_core_maint_{test_type}"
    cell = _CELLS[test_type]
    verilog_sources, includes = get_sources_from_filelist(
        repo_root=repo_root,
        filelist_path=("projects/components/mem-ctrl-ip/perf-efficient-ip/"
                       "gabbro-ddr3-lpddr3/dv/filelists/gabbro_core_tb.f"))
    sim_build = sim_build_path(tests_dir, test_name)
    os.makedirs(sim_build, exist_ok=True)
    os.makedirs(log_dir, exist_ok=True)
    run(python_search=[tests_dir], verilog_sources=verilog_sources,
        includes=includes, toplevel=dut_name, module=module,
        testcase="cocotb_test_gabbro_core_maint",
        sim_build=sim_build, simulator="verilator",
        parameters={"ROW_WIDTH": str(ROW_WIDTH), "COL_WIDTH": str(COL_WIDTH),
                    "NUM_BANKS": str(NUM_BANKS),
                    "DRAM_BEAT_WIDTH": str(DRAM_BEAT_WIDTH),
                    "DRAM_DEVICE_WIDTH": str(DRAM_DEVICE_WIDTH),
                    "DFI_RATE": str(DFI_RATE), "DRAM_BL": str(DRAM_BL),
                    "DFI_CDC_EN": str(cell["cdc"])},
        extra_env={"DUT": dut_name, "TEST_TYPE": test_type,
                   "TEST_LEVEL": _LEVEL, "COCOTB_LOG_LEVEL": "INFO",
                   "GABBRO_KNOBS": json.dumps(cell["knobs"]),
                   "SEED": os.environ.get("SEED", str(random.randint(0, 99999))),
                   "COCOTB_RESULTS_FILE":
                       os.path.join(log_dir, f"results_{test_name}.xml")},
        compile_args=["+define+USE_ASYNC_RESET", "--assert",
                      "--public-flat-rw"],
        keep_files=True, timescale="1ns/1ps")
