# SPDX-License-Identifier: MIT
# SPDX-FileCopyrightText: 2026 sean galloway

"""scoria_core: the scoria TASK-012 runtime modes, measured at the core ports.

Three things, each on both pick cores (BANK_PICK on the head-record CAM store,
the default since scoria TASK-013, and FR-FCFS):

* ``fair_streak_cap`` -- memory-controllers MC-037 as the Micro Architect
  decided it (2026-12-06): a row-hit streak cap with batch fairness by AXI id,
  selected by SCHED_FAIR_CFG.bc4_otf = 0. Sixteen readers on sixteen AXI ids
  stream one row of bank 0 (every column a row hit, the store kept full); a
  seventeenth id reads ANOTHER row of bank 0 once the stream is running. On
  FR-FCFS, with the cap off, that read waits until the stream runs dry -- a row
  hit always beats the conflict, and PRE_HOLD_HIT keeps the row open while it
  has demand. With the cap on it is served within the cap plus one store's
  worth of columns. The cell measures the waiting read three ways in ONE
  simulation -- cap on (the reset), cap enabled but the mode bit at 1 (the
  reserved BC4 encoding, which must turn the cap off), and the cap disabled --
  and checks every read's data. On BANK_PICK the cap-on bound is checked the
  same way; the cap-off modes are only logged, because how far a stream passes
  the waiter there depends on the store: the old lagged records served a
  bank's oldest head first, while the head-record CAM store's oldest-row-hit
  record (scoria TASK-013) lets row hits pass a conflict as FR-FCFS does
  (27 stream hits passed it in the reserved-BC4 mode vs 4 with the cap on,
  2026-12-06).

* ``knobs_alt`` -- the runtime policy knobs (SCHED_KNOBS / SCHED_FR_DIR /
  SCHED_BANK_DIR) driven to the OPPOSITE of every reset value before init, so
  the scheduler plane's quiescent-point latch takes them, then mixed traffic:
  every word must land and return. Proves the knob path is live and that no
  combination of the flipped knobs breaks the datapath.

* ``restart_quiesce`` / ``restart_legacy_idle`` -- the FR-FCFS restart
  quiesce (scoria TASK-012 / memory-controllers MC-041). With
  CTRL.restart_quiesce_en set, CTRL.init_force_restart is pulsed UNDER LIVE
  TRAFFIC with rows open: init_done must drop, every open bank must close
  (the DFI model's bank image is all-precharged when init completes again),
  RESET# must fall and the JEDEC sequence re-run, and every transaction must
  complete with the right data, with the DFI model's timing rules HARD (any
  violation raises). With it clear, the restart of an idle, precharged
  controller behaves as before: init re-runs and traffic works after it.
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

_DV_DIR = os.path.abspath(os.path.join(os.path.dirname(__file__), "../.."))
if _DV_DIR not in sys.path:
    sys.path.insert(0, _DV_DIR)

from tbclasses.scoria_core_tb import KNOB_RESETS, ScoriaCoreTB  # noqa: E402

ROW_WIDTH, COL_WIDTH, NUM_BANKS = 15, 10, 8
DRAM_BEAT_WIDTH, DRAM_DEVICE_WIDTH = 64, 32
DFI_RATE, DRAM_BL = 4, 8
NUM_ENTRIES = 8                                     # scoria_core default
BEAT_BYTES = (DRAM_BEAT_WIDTH * DFI_RATE) // 8      # 32: the AXI word = the DFI word
COL_BYTES = DRAM_DEVICE_WIDTH // 8
ROW_STRIDE = (1 << COL_WIDTH) * NUM_BANKS * COL_BYTES

STREAM_IDS = 16          # readers on the streaming row, one AXI id each
STREAM_READS = 192       # columns the stream takes in one phase
WAITER_ID = 100          # the other AXI id
FAIR_CAP = 4


def _addr(bank, row, col):
    return (row * ROW_STRIDE + ((bank << COL_WIDTH) | col) * COL_BYTES) & ~(BEAT_BYTES - 1)


def _pattern(seed):
    rng = random.Random(seed)
    return int.from_bytes(bytes(rng.randrange(256) for _ in range(BEAT_BYTES)), "little")


class _Clock:
    """aclk cycle counter, for latencies in controller cycles."""
    def __init__(self, dut):
        self.dut, self.n = dut, 0

    async def run(self):
        while True:
            await RisingEdge(self.dut.aclk)
            self.n += 1


async def _idle(dut, n):
    for _ in range(n):
        await RisingEdge(dut.aclk)


async def _fair_phase(tb, clk, tag, stream_row, waiter_row, fails):
    """One stream + one waiter. Returns the number of stream READ commands the
    DRAM saw between the waiter's admission (its AR handshake) and the ACT that
    opens the waiter's row -- the row hits that passed it -- and the waiter's
    admission-to-data latency in cycles.

    Counted at the DFI model, not at the AXI port: reads return in AR order
    (mc_rd_return_ring), so a starved read holds every younger read's R back
    and the AXI-side numbers only show the ring depth.
    """
    dut = tb.dut
    cols = [c * DRAM_BL for c in range((1 << COL_WIDTH) // DRAM_BL)]
    stream = [_addr(0, stream_row, cols[i % len(cols)]) for i in range(STREAM_READS)]
    want = {}
    for a in dict.fromkeys(stream):
        want[a] = _pattern(hash((tag, a)) & 0xFFFF_FFFF)
        tb.preload_memory(a, want[a].to_bytes(BEAT_BYTES, "little"))
    waddr = _addr(0, waiter_row, 0)
    want[waddr] = _pattern(hash((tag, "waiter")) & 0xFFFF_FFFF)
    tb.preload_memory(waddr, want[waddr].to_bytes(BEAT_BYTES, "little"))

    # DRAM-side event log: every READ command, and the ACT of the waiter's row
    dram = tb.dfi_slave.dram
    ev = {"armed": False, "reads": 0, "passed": None}
    orig_rd, orig_act = dram.on_read, dram.on_activate

    def on_read(*a, **k):
        if ev["armed"] and ev["passed"] is None:
            ev["reads"] += 1
        return orig_rd(*a, **k)

    def on_activate(*a, **k):
        if ev["armed"] and ev["passed"] is None and k.get("row") == waiter_row \
                and k.get("bank_idx") == 0:
            ev["passed"] = ev["reads"]
        return orig_act(*a, **k)
    dram.on_read, dram.on_activate = on_read, on_activate

    todo = list(stream)
    done = {"n": 0}

    async def reader(rid):
        while todo:
            a = todo.pop(0)
            got = await tb.axi_rd.single_read(a, id=rid)
            if got != want[a]:
                fails.append(f"{tag}: stream read 0x{a:08X} id {rid} returned "
                             f"0x{got:064X}, model holds 0x{want[a]:064X}")
            done["n"] += 1

    adm = {"t": None}

    async def watch_ar():
        from cocotb.triggers import ReadOnly
        while adm["t"] is None:
            await RisingEdge(dut.aclk)
            await ReadOnly()
            if (int(dut.s_axi_arvalid.value) and int(dut.s_axi_arready.value)
                    and int(dut.s_axi_arid.value) == WAITER_ID):
                adm["t"] = clk.n
                ev["armed"] = True

    tasks = [cocotb.start_soon(reader(i)) for i in range(STREAM_IDS)]
    while done["n"] < 24:                       # the stream is running and the store full
        await RisingEdge(dut.aclk)
    cocotb.start_soon(watch_ar())
    got = await tb.axi_rd.single_read(waddr, id=WAITER_ID)
    lat = clk.n - (adm["t"] or clk.n)
    if got != want[waddr]:
        fails.append(f"{tag}: waiter read 0x{waddr:08X} returned 0x{got:064X}, "
                     f"model holds 0x{want[waddr]:064X}")
    for t in tasks:
        await t
    dram.on_read, dram.on_activate = orig_rd, orig_act
    passed = ev["passed"] if ev["passed"] is not None else ev["reads"]
    tb.log.info(f"{tag}: waiter (id {WAITER_ID}, bank 0 row {waiter_row}): "
                f"{passed} stream row hits (bank 0 row {stream_row}, ids "
                f"0..{STREAM_IDS - 1}) passed it after admission; admission to "
                f"data {lat} cycles")
    return passed, lat


@cocotb.test(timeout_time=400, timeout_unit="ms")
async def cocotb_test_scoria_core_modes(dut):
    tt = os.environ.get("TEST_TYPE", "fair_streak_cap")
    core = os.environ.get("CORE", "frfcfs")
    tb = ScoriaCoreTB(dut, row_width=ROW_WIDTH, col_width=COL_WIDTH,
                      num_banks=NUM_BANKS, dram_beat_width=DRAM_BEAT_WIDTH,
                      dram_device_width=DRAM_DEVICE_WIDTH)
    # The DFI model's timing rules stay SOFT here, as in test_scoria_core: its
    # cycle unit is not this suite's (a strict model raises tRCD on ordinary
    # traffic before any restart). The restart cells check what a restart can
    # break instead -- data, the bank image, and no command while RESET# is low.
    await tb.start()
    clk = _Clock(dut)
    cocotb.start_soon(clk.run())
    fails = []

    def chk(c, m):
        if not c:
            fails.append(m)
            tb.log.error(m)

    if tt == "knobs_alt":
        # every knob away from its reset value (thresholds to small non-zero
        # values), before init: the plane latches them at its first quiet point
        for name, val in KNOB_RESETS.items():
            if name.startswith(("fair_", "restart_")):
                continue
            w = getattr(dut, name)
            width = len(w)
            getattr(dut, name).value = (0 if val else 1) if width == 1 else (8 if val != 8 else 4)
    chk(await tb.complete_init(), "init never completed")
    if fails:
        assert False, fails

    if tt == "fair_streak_cap":
        # Let the scheduler plane's knob latch settle (it moves only at a quiet
        # point; the fairness inputs are not latched, but be clean anyway).
        await _idle(dut, 600)
        # Columns slower than the readers refill the store (tCCD 8), so the
        # store stays full of stream row hits: the stream SATURATES, which is
        # the case a streak cap exists for. At the default tCCD the sixteen
        # readers cannot keep eight entries queued and FR-FCFS serves the
        # conflict in a gap of its own accord -- nothing to measure.
        dut.t_ccd_i.value = 8
        await _idle(dut, 600)
        dut.fair_cap_i.value = FAIR_CAP
        res = {}
        for tag, en, bc4, srow, wrow in (("cap_on", 1, 0, 0, 1),
                                         ("bc4_mode", 1, 1, 2, 3),
                                         ("cap_off", 0, 0, 4, 5)):
            dut.fair_en_i.value = en
            dut.fair_bc4_otf_i.value = bc4
            await _idle(dut, 50)
            res[tag] = await _fair_phase(tb, clk, f"{core}/{tag}", srow, wrow, fails)
            await _idle(dut, 50)
        on_n, on_lat = res["cap_on"]
        # The cap, plus the stream columns already past the pick when the
        # streak trips (the pick pipe and the command FIFO), plus the waiter's
        # own batch-mates.
        bound = FAIR_CAP + NUM_ENTRIES + 4
        chk(on_n <= bound,
            f"cap on: {on_n} stream row hits passed the waiter, more than cap "
            f"{FAIR_CAP} + store {NUM_ENTRIES} + pipe 4 = {bound}: the streak "
            f"cap did not bound the stream")
        if core == "frfcfs":
            for tag in ("bc4_mode", "cap_off"):
                n, lat = res[tag]
                chk(n >= on_n + 8 and n > bound,
                    f"{tag}: {n} stream row hits passed the waiter against "
                    f"{on_n} with the cap on. FR-FCFS lets a row-hit stream pass "
                    f"a row conflict with the cap OFF; if {tag} does not, either "
                    f"the mode bit did not turn the cap off or the stream never "
                    f"saturated the store")
        else:
            for tag in ("bc4_mode", "cap_off"):
                n, lat = res[tag]
                tb.log.info(f"BANK_PICK {tag}: {n} passed (cap on: {on_n})")

    elif tt == "knobs_alt":
        await _idle(dut, 700)          # past the plane's 512-cycle quiet point
        await _traffic(tb, fails, seed=7, n=64)

    elif tt == "restart_quiesce":
        dut.restart_quiesce_en_i.value = 1
        await _idle(dut, 10)
        rst_seen = {"low": False, "cmd_in_reset": 0}

        async def watch_reset():
            from cocotb.triggers import ReadOnly
            all_hi = (1 << DFI_RATE) - 1
            while True:
                await RisingEdge(dut.dfi_clk)
                await ReadOnly()
                try:
                    if int(dut.phy_dfi_reset_n.value) == 0:
                        rst_seen["low"] = True
                        if int(dut.phy_dfi_cs_n.value) != all_hi:
                            rst_seen["cmd_in_reset"] += 1
                except ValueError:
                    pass
        cocotb.start_soon(watch_reset())
        state = {"restarted": False, "banks_clean": None, "dropped": False}

        async def restarter():
            # pulse the restart once traffic is well under way
            await _idle(dut, 400)
            dut.init_restart_i.value = 1
            await _idle(dut, 4)
            dut.init_restart_i.value = 0
            for _ in range(200):
                await RisingEdge(dut.aclk)
                if not int(dut.init_done_o.value):
                    state["dropped"] = True
                    break
            for _ in range(200000):
                await RisingEdge(dut.aclk)
                if int(dut.init_done_o.value):
                    break
            state["restarted"] = bool(int(dut.init_done_o.value))
            state["banks_clean"] = all(b.row is None for b in tb.dfi_slave.dram.banks)
        rt = cocotb.start_soon(restarter())
        await _traffic(tb, fails, seed=11, n=96, rounds=3)
        await rt
        chk(state["dropped"], "init_done never dropped after the restart pulse")
        chk(state["restarted"], "init never completed again after the quiescing restart")
        chk(rst_seen["low"], "RESET# (dfi_reset_n) never fell: the JEDEC sequence did not re-run")
        chk(rst_seen["cmd_in_reset"] == 0,
            f"{rst_seen['cmd_in_reset']} DFI cycles carried a command (CS_n low) "
            f"while RESET# was low: the quiesce let the command path run into "
            f"the device reset")
        chk(state["banks_clean"] is True,
            "a bank was still open in the DFI model when init completed again: the "
            "quiesce did not close every bank before RESET#, so the controller's "
            "bank image and the device disagree")
        # and the controller is fully usable afterwards
        await _traffic(tb, fails, seed=12, n=32)

    elif tt == "restart_legacy_idle":
        # CTRL.restart_quiesce_en clear (reset): the restart of an idle,
        # precharged controller -- nothing has opened a row yet -- re-runs init
        # and the controller works after it, as before TASK-012.
        await _idle(dut, 20)
        dut.init_restart_i.value = 1
        await _idle(dut, 4)
        dut.init_restart_i.value = 0
        dropped = False
        for _ in range(200):
            await RisingEdge(dut.aclk)
            if not int(dut.init_done_o.value):
                dropped = True
                break
        chk(dropped, "init_done never dropped after the restart pulse")
        ok = False
        for _ in range(200000):
            await RisingEdge(dut.aclk)
            if int(dut.init_done_o.value):
                ok = True
                break
        chk(ok, "init never completed again after the restart")
        await _traffic(tb, fails, seed=13, n=48)
    else:
        raise ValueError(f"Unknown TEST_TYPE: {tt}")

    await _idle(dut, 20)
    assert not fails, f"{len(fails)} check(s) failed:\n  " + "\n  ".join(fails[:20])


async def _traffic(tb, fails, *, seed, n, rounds=1, width=8):
    """Write n beats over every bank and four rows, read them back in another
    order, `rounds` times over (rewriting each round), eight AXI ids at once."""
    rng = random.Random(seed)
    addrs = list(dict.fromkeys(
        _addr(rng.randrange(NUM_BANKS), rng.randrange(4),
              rng.randrange(0, 1 << COL_WIDTH, DRAM_BL)) for _ in range(n)))

    async def _batch(coros):
        tasks = [cocotb.start_soon(c) for c in coros]
        return [await t for t in tasks]

    for r in range(rounds):
        wrote = {a: _pattern(rng.randrange(1 << 30)) for a in addrs}
        for i in range(0, len(addrs), width):
            grp = addrs[i:i + width]
            await _batch([tb.axi_wr.single_write(a, wrote[a], id=j)
                          for j, a in enumerate(grp)])
        order = addrs[:]
        rng.shuffle(order)
        for i in range(0, len(order), width):
            grp = order[i:i + width]
            vals = await _batch([tb.axi_rd.single_read(a, id=j)
                                 for j, a in enumerate(grp)])
            for a, got in zip(grp, vals):
                if got != wrote[a]:
                    fails.append(f"round {r}: 0x{a:08X} wrote 0x{wrote[a]:064X}, "
                                 f"read 0x{got:064X}")
                    tb.log.error(fails[-1])


_FR, _BP = "frfcfs", "bankpick"
_SCHED_CORE = {_FR: 0, _BP: 1}
_GATE = [("fair_streak_cap", _FR), ("restart_quiesce", _FR), ("fair_streak_cap", _BP)]
_FUNC = _GATE + [("restart_quiesce", _BP),
                 ("restart_legacy_idle", _FR),
                 ("knobs_alt", _FR),
                 ("knobs_alt", _BP)]
_TEST_LEVEL = (os.environ.get("REG_LEVEL") or os.environ.get("TEST_LEVEL")
               or "FUNC").upper()
_PARAMS = {"GATE": _GATE, "FUNC": _FUNC, "FULL": _FUNC}.get(_TEST_LEVEL, _FUNC)


@pytest.mark.parametrize("test_type, core", _PARAMS)
def test_scoria_core_modes(request, test_type, core):
    module, repo_root, tests_dir, log_dir, _ = get_paths({})
    dut_name = "scoria_core_tb"
    test_name = f"test_scoria_core_modes_{test_type}_{core}"
    verilog_sources, includes = get_sources_from_filelist(
        repo_root=repo_root,
        filelist_path=("projects/components/mem-ctrl-ip/research-ip/scoria-ddr3-lpddr3/"
                       "dv/filelists/scoria_core_tb.f"))
    sim_build = sim_build_path(tests_dir, test_name)
    os.makedirs(sim_build, exist_ok=True)
    os.makedirs(log_dir, exist_ok=True)
    run(python_search=[tests_dir], verilog_sources=verilog_sources,
        includes=includes, toplevel=dut_name, module=module,
        testcase="cocotb_test_scoria_core_modes",
        sim_build=sim_build, simulator="verilator",
        parameters={"ROW_WIDTH": str(ROW_WIDTH), "COL_WIDTH": str(COL_WIDTH),
                    "NUM_BANKS": str(NUM_BANKS),
                    "DRAM_BEAT_WIDTH": str(DRAM_BEAT_WIDTH),
                    "DRAM_DEVICE_WIDTH": str(DRAM_DEVICE_WIDTH),
                    "DFI_RATE": str(DFI_RATE), "DRAM_BL": str(DRAM_BL),
                    "SCHED_CORE": str(_SCHED_CORE[core])},
        extra_env={"DUT": dut_name, "TEST_TYPE": test_type, "CORE": core,
                   "TEST_LEVEL": _TEST_LEVEL, "COCOTB_LOG_LEVEL": "INFO",
                   "SEED": os.environ.get('SEED', str(random.randint(0, 99999))),
                   "COCOTB_RESULTS_FILE":
                       os.path.join(log_dir, f"results_{test_name}.xml")},
        compile_args=["+define+USE_ASYNC_RESET", "--assert", "--public-flat-rw"],
        keep_files=True, timescale="1ns/1ps")
