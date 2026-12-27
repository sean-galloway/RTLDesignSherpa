# SPDX-License-Identifier: MIT
# SPDX-FileCopyrightText: 2026 sean galloway

"""mc_age_perf_counters: every counter against a cycle model, across snaps.

The block accumulates the per-bank FIFO store's pool-age events (memory-
controllers MC-058): retirements, retirements of a head not at age 0 (out of
age order), retirements of a head at age 0 while two or more heads were at
age 0, cycles with one-or-more and two-or-more heads at age 0, and the most
heads at age 0 in a cycle. One snap pulse copies the live counters to the
shadows and restarts each live counter from that cycle's increment.

The input is a registered event word (mc_age_evt_t: ret, ret_at0, heads0),
not a handshake: there is no valid / ready pair, so no protocol BFM applies
and the test drives the word itself, every cycle, with the snap at random
intervals. Three phases per cell:

  orderly   exactly one head at age 0 and every retirement takes it: ret
            counts, ret_ooo / ret_tie / cyc_multi0 stay 0
  random    heads0 0 .. 16 (weighted to 0 .. 3), retirements with either flag
  full      heads0 held at 2 * NUM_BANKS = 16, the top of the range

Every drive is on a falling edge; the model steps with the values the next
rising edge takes. After every snap all six shadows are compared.

Cells:
  basic  the three phases, random snaps
  sat    the live counters deposited a few counts below 2^32 - 1 (a 32-bit
         counter does not saturate in a simulation's length otherwise), then
         driven past it: every counter must hold at 0xFFFFFFFF

TEST_LEVEL gate / func / full scales the cycle count.

Pattern B: cocotb_test_* function, pytest wrapper launches it.
"""

import os
import random
import sys

import cocotb
import pytest
from cocotb.clock import Clock
from cocotb.triggers import FallingEdge, RisingEdge
from cocotb_test.simulator import run

from TBClasses.shared.filelist_utils import get_sources_from_filelist
from TBClasses.shared.utilities import get_paths, sim_build_path

_COMMON_TB = os.path.abspath(os.path.join(os.path.dirname(os.path.abspath(__file__)),
                                          "..", "..", "tbclasses"))
if _COMMON_TB not in sys.path:
    sys.path.insert(0, _COMMON_TB)

from mc_age_perf_model import (AGE_KEYS as KEYS, TOP32, AgePerfModel as Model,  # noqa: E402
                               unpack_age_stat as _unpack)

_LIVE = {"ret": "r_ret", "ret_ooo": "r_ooo", "ret_none0": "r_none0", "ret_tie": "r_tie",
         "cyc_any0": "r_any0", "cyc_multi0": "r_multi0",
         "ret_h2_0": "r_rh2", "cyc_h2_0": "r_ch2",
         "wq_over": "r_wover", "rq_over": "r_rover"}
_CYCLES = {"GATE": 3000, "FUNC": 20000, "FULL": 80000}
_CELLS = {"basic": {"sat": False}, "sat": {"sat": True}}


@cocotb.test(timeout_time=1200, timeout_unit="sec")
async def cocotb_test_mc_age_perf_counters(dut):
    cell = _CELLS[os.environ["TEST_CELL"]]
    seed = int(os.environ.get("SEED", "1"))
    rng = random.Random(seed)
    cycles = _CYCLES[os.environ.get("TEST_LEVEL", "FUNC").upper()]
    dut._log.info(f"cell {os.environ['TEST_CELL']} seed {seed} cycles {cycles}")

    cocotb.start_soon(Clock(dut.aclk, 10, unit="ns").start())
    dut.aresetn.value = 0
    dut.snap_i.value = 0
    dut.evt_i.value = 0
    dut.wr_thresh_i.value = 8
    dut.rd_thresh_i.value = 8
    for _ in range(5):
        await RisingEdge(dut.aclk)
    await RisingEdge(dut.aclk)
    dut.aresetn.value = 1

    model = Model()
    fails = []
    seen = {k: 0 for k in KEYS}

    def event(t):
        third = cycles // 3
        if t < third:                               # orderly
            return int(rng.random() < 0.3), 1, 1
        if t < 2 * third:                           # random
            h = rng.choices(range(17), [30, 30, 15, 8] + [1] * 13)[0]
            return int(rng.random() < 0.35), int(rng.random() < 0.6), h
        return int(rng.random() < 0.5), int(rng.random() < 0.5), 16   # full

    def compare(tag):
        got = _unpack(int(dut.stat_o.value))
        for k in KEYS:
            seen[k] = max(seen[k], got[k])
            if got[k] != model.shadow[k]:
                fails.append(f"{tag}: {k} DUT {got[k]} model {model.shadow[k]}")

    # every drive is on a falling edge, so the next rising edge takes it and
    # the falling edge after that reads what the edge loaded
    await FallingEdge(dut.aclk)
    if cell["sat"]:
        # a few counts below the top (no clocked write races a falling-edge
        # deposit), mirrored in the model
        for k, sig in _LIVE.items():
            getattr(dut, sig).value = TOP32 - 40
            model.live[k] = TOP32 - 40

    next_snap = cycles - 5 if cell["sat"] else rng.randint(50, 400)
    snaps = 0
    orderly_ok = True
    for t in range(cycles):
        ret, at0, h = event(t) if not cell["sat"] else (1, t & 1, (t >> 1) % 3)
        snap = int(t == next_snap)
        dut.snap_i.value = snap
        # the second-record flags: off in the orderly phase, random after it
        rh2 = int(t >= cycles // 3 and rng.random() < 0.4) if not cell["sat"] else (t >> 2) & 1
        h2 = int(t >= cycles // 3 and rng.random() < 0.5) if not cell["sat"] else (t >> 1) & 1
        # queue depth: the deepest queue per direction, pushes and the pushed
        # queue's occupancy; the depth under test moves with the window
        if cell["sat"]:
            wqd, rqd, wpush, wpd, rpush, rpd = 16, 16, 1, 16, 1, 16
        else:
            wqd, rqd = rng.randint(0, 16), rng.randint(0, 16)
            wpush, rpush = int(rng.random() < 0.4), int(rng.random() < 0.4)
            wpd, rpd = rng.randint(0, 15), rng.randint(0, 15)
        dut.wr_thresh_i.value = model.wr_thresh
        dut.rd_thresh_i.value = model.rd_thresh
        dut.evt_i.value = ((rpush << 35) | (rpd << 29) | (wpush << 28) | (wpd << 22)
                           | (rqd << 16) | (wqd << 10)
                           | (rh2 << 9) | (h2 << 8) | (ret << 7) | (at0 << 6) | h)
        await RisingEdge(dut.aclk)
        model.step(snap, ret, at0, h, rh2, h2, wqd, rqd, wpush, wpd, rpush, rpd)
        await FallingEdge(dut.aclk)
        if not snap:
            continue
        snaps += 1
        compare(f"snap {snaps} at cycle {t}")
        if not cell["sat"] and t < cycles // 3:
            s = model.shadow
            orderly_ok &= (s["ret_ooo"] == 0 and s["ret_none0"] == 0 and s["ret_tie"] == 0
                           and s["ret_h2_0"] == 0 and s["cyc_h2_0"] == 0
                           and s["cyc_multi0"] == 0 and s["heads0_max"] <= 1)
        if snaps <= 3 or snaps % 20 == 0:
            dut._log.info(f"snap {snaps} @ {t}: " + ", ".join(
                f"{k} {model.shadow[k]}" for k in KEYS))
        if not cell["sat"]:
            next_snap = t + rng.randint(50, 400)
            # a new depth under test per window, 0 (every push) .. 17 (none)
            model.wr_thresh, model.rd_thresh = rng.randint(0, 17), rng.randint(0, 17)
    dut.snap_i.value = 0

    dut._log.info(f"{snaps} snaps compared, {len(fails)} mismatches; largest shadows "
                  + ", ".join(f"{k} {seen[k]}" for k in KEYS))
    assert snaps >= 1 and not fails, "\n  ".join(fails[:20])
    if cell["sat"]:
        got = _unpack(int(dut.stat_o.value))
        # ret and both cycle counters take an increment every cycle; ooo and
        # tie every other cycle: all five pass the top within the run
        for k in _LIVE:
            assert got[k] == TOP32, f"sat: {k} {got[k]:#x} did not hold at {TOP32:#x}"
    else:
        assert orderly_ok, "orderly phase: an out-of-order / multi-head counter moved"
        # the checker is armed: every counter was seen non-zero in a shadow
        zero = [k for k in KEYS if seen[k] == 0]
        assert not zero, f"counters never seen non-zero: {zero}"
        assert seen["heads0_max"] == 16, f"heads0_max peaked at {seen['heads0_max']}, not 16"


@pytest.mark.parametrize("cell", list(_CELLS))
def test_mc_age_perf_counters(request, cell):
    module, repo_root, tests_dir, log_dir, _ = get_paths({})
    dut_name = "mc_age_perf_counters"
    test_name = f"test_mc_age_perf_counters_{cell}"
    verilog_sources, includes = get_sources_from_filelist(
        repo_root=repo_root,
        filelist_path="projects/components/mem-ctrl-ip/common-ip/rtl/filelists/fub/"
                      "mc_age_perf_counters.f")
    sim_build = sim_build_path(tests_dir, test_name)
    os.makedirs(sim_build, exist_ok=True)
    os.makedirs(log_dir, exist_ok=True)
    run(python_search=[tests_dir], verilog_sources=verilog_sources,
        includes=includes, toplevel=dut_name, module=module,
        testcase="cocotb_test_mc_age_perf_counters", sim_build=sim_build,
        simulator="verilator",
        extra_env={"TEST_CELL": cell,
                   "SEED": os.environ.get("SEED", str(random.randint(0, 99999))),
                   "COCOTB_RESULTS_FILE": os.path.join(log_dir, f"results_{test_name}.xml")},
        compile_args=["+define+USE_ASYNC_RESET", "--public-flat-rw",
                      "-Wno-UNUSEDPARAM"],
        keep_files=True, timescale="1ns/1ps")
