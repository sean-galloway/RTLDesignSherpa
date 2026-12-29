# SPDX-License-Identifier: MIT
# SPDX-FileCopyrightText: 2026 sean galloway
"""The knob latch of mc_scheduler_plane (g_knob_latch) takes a write at the
first moment outside a refresh window after 512 demand-free cycles, at any
refresh interval (memory-controllers BUG-023).

Bench: the shared store + scheduler-plane bench (mc_store_sched_planes_tb_top,
class McStoreSchedPlanesTB), built for every controller whose settings build
the latch (CFG_RUNTIME_POLICY_KNOBS 1). The bench gives the latch one drivable
input (the write-burst input, sched_wr_burst_i, through knob_wr_burst_ovr_*)
and shows the value the plane runs on (knob_wr_burst_lat), the pick core's
accepted commands (pick_accept, pick_accept_op) and the stores' demand
(sch_demand). Every field of the latch is taken by the same term, so one
field shows the take.

KnobWatch samples those every cycle and holds two rules on EVERY take, in
every case below:
  quiet    the take is at least 512 demand-free cycles after the last cycle
           with demand or a command that is not periodic maintenance;
  window   the take is not in the cycle a REF / REFPB / ZQCS is accepted nor
           in the tRFC / tZQCS cycles behind it.

Cases (one cocotb test each, from reset):
  long_refi     tREFI above 512 + tRFC, idle: a changed input is latched
                within one interval.
  short_refi_*  tREFI 300 and 390 cycles (the two board points of BUG-023),
                idle: a changed input is latched within 512 + tREFI cycles.
                Fails on the RTL before the fix (the take never came).
  ref_window    the input changed at every offset from a REF, from the cycle
                it is accepted to past the end of tRFC: the take is exactly
                the first cycle outside the window.
  demand        the input changed under traffic: the value holds until the
                stores have drained and 512 quiet cycles have passed.
  zqcs_*        (scoria and andesite: the bench built with the plane's ZQ
                port, as their cores build it; pumice has no ZQ command)
                ZQCS every 200 cycles, idle: a changed input is latched, and
                the take is exactly the first cycle outside tZQCS.

Not a case here: a command that is not maintenance and comes with no demand
(an idle page-close PRE, a refresh closing an open row). This bench cannot
make one for these controllers: their settings close a row with the last
column queued on it (CLOSE_ON_DRAIN), the bench ties ap_mode_en_i and
timeout_pre_req_i low, and after every traffic shape tried (page modes
FIXED_OPEN with a 60-cycle timeout and STATIC_OPEN) bank_row_active was 0 with
no command behind the last demand cycle. The `quiet` rule still counts such a
command if one appears.
"""
import os
import random
import sys

import cocotb
import pytest
from cocotb.triggers import FallingEdge, ReadOnly, RisingEdge

from TBClasses.shared.test_levels import reg_level_grid

sys.path.insert(0, os.path.abspath(os.path.join(
    os.path.dirname(__file__), "..", "..", "tbclasses")))
from mc_store_sched_planes_tb import (  # noqa: E402
    POINTS, McStoreSchedPlanesTB, level_scale, run_sim, setting, shape_random_mix)

KNOB_QUIET = 512                      # mc_scheduler_plane KNOB_QUIET
OP_REF, OP_REFPB, OP_ZQCS = 0x08, 0x09, 0x0B
MAINT_OPS = {OP_REF: "REF", OP_REFPB: "REFPB", OP_ZQCS: "ZQCS"}
T_ZQCS = 40                           # the ZQ cases' tZQCS, in controller cycles
ZQ_PERIOD = 200                       # ... and the interval of their ZQCS requests
MARGIN = 16

# the controllers that build the latch
ROCKS = [r for r in sorted(POINTS) if setting(r, "CFG_RUNTIME_POLICY_KNOBS")]
# ZQ is a DDR3 / DDR4 command: the ZQ cases run where a core builds HAS_ZQ
ZQ_ROCKS = [r for r in ROCKS if r != "pumice"]


class KnobWatch:
    """Samples the latch and what may hold it, one sample per cycle.

    Cycle c is the clock period sampled at the c-th falling edge after reset.
    A value the latch shows changed in cycle c was taken in cycle c - 1."""

    def __init__(self, tb, t_rfc, t_zqcs=0):
        self.tb, self.dut, self.log = tb, tb.dut, tb.log
        self.win = {OP_REF: t_rfc, OP_REFPB: t_rfc, OP_ZQCS: t_zqcs}
        self.cyc = 0
        self.lat = None
        self.maint = []               # (cycle accepted, op, window in cycles)
        self.takes = []               # dict(cyc, old, new, busy, maint)
        self.last_busy = 0            # last cycle that restarts the count (0 = reset)
        self.last_demand = 0
        self.last_cmd = None          # (cycle, op) of the last command that is not maintenance
        self.cmds = []                # every command that is not maintenance: (cycle, op, demand)
        self.errors = []

    async def run(self):
        d = self.dut
        while True:
            await FallingEdge(d.aclk)
            await ReadOnly()
            if int(d.aresetn.value) == 0:
                continue
            self.cyc += 1
            c = self.cyc
            lat = int(d.knob_wr_burst_lat.value)
            if self.lat is not None and lat != self.lat:
                self._on_take(c - 1, self.lat, lat)
            self.lat = lat
            dem = int(d.sch_demand.value)
            if dem:
                self.last_demand = self.last_busy = c
            if int(d.pick_accept.value):
                op = int(d.pick_accept_op.value)
                if op in MAINT_OPS:
                    self.maint.append((c, op, self.win[op]))
                else:
                    self.last_cmd = (c, op)
                    self.last_busy = c
                    self.cmds.append((c, op, dem))

    def in_window(self, cyc):
        """The maintenance command whose window holds `cyc`, or None."""
        for t, op, w in reversed(self.maint[-8:]):
            if t <= cyc <= t + w:
                return (t, op, w)
        return None

    def _on_take(self, cyc, old, new):
        rec = dict(cyc=cyc, old=old, new=new, busy=self.last_busy,
                   maint=self.maint[-1] if self.maint else None)
        self.takes.append(rec)
        self.log.info(f"knob latch: take in cycle {cyc}: {old:#x} -> {new:#x}; last demand or "
                      f"command cycle {self.last_busy}, last maintenance {rec['maint']}")
        if cyc - self.last_busy < KNOB_QUIET + 1:
            self._err(f"[quiet] take in cycle {cyc}, {cyc - self.last_busy} cycles after the "
                      f"last demand or command (cycle {self.last_busy}): fewer than "
                      f"{KNOB_QUIET} quiet cycles")
        hit = self.in_window(cyc)
        if hit:
            self._err(f"[window] take in cycle {cyc}, {cyc - hit[0]} cycles after the "
                      f"{MAINT_OPS[hit[1]]} accepted in cycle {hit[0]}: inside its window of "
                      f"{hit[2]} cycles")

    def _err(self, msg):
        self.errors.append(msg)
        self.log.error(f"knob latch {msg}")

    def first_free(self, cyc):
        """The first cycle at or after `cyc` in which the rule lets the latch
        take, from what was observed (call after the take)."""
        exp = max(cyc, self.last_busy + KNOB_QUIET + 1)
        hit = self.in_window(exp)
        while hit:
            exp = hit[0] + hit[2] + 1
            hit = self.in_window(exp)
        return exp

    # ------------------------------------------------------------- stimulus
    async def set_knob(self, value, now=False):
        """Change the latch's input at the next rising edge (`now`: in the
        cycle that has just begun); returns the first cycle the latch sees it."""
        if not now:
            await RisingEdge(self.dut.aclk)
        self.dut.knob_wr_burst_ovr_i.value = value
        self.dut.knob_wr_burst_ovr_en_i.value = 1
        return self.cyc + 1

    def other(self):
        """A value the latch does not hold."""
        return (self.lat + 0x25) & 0xFF

    async def wait_cycles(self, n):
        for _ in range(n):
            await RisingEdge(self.dut.aclk)

    async def wait_take(self, value, limit):
        """Wait until the latch shows `value`; the take, or None after `limit` cycles."""
        c0 = self.cyc
        while self.cyc - c0 <= limit:
            await RisingEdge(self.dut.aclk)
            if self.lat == value:
                return self.takes[-1]
        return None

    async def wait_maint(self, limit, op=None):
        """Wait for the next maintenance command accepted (of `op`, if given);
        returns after the rising edge that ends its cycle."""
        n0, c0 = len(self.maint), self.cyc
        while self.cyc - c0 <= limit:
            await RisingEdge(self.dut.aclk)
            if len(self.maint) > n0 and self.maint[-1][0] == self.cyc \
                    and (op is None or self.maint[-1][1] == op):
                return self.maint[-1]
        raise AssertionError(f"no {MAINT_OPS.get(op, 'maintenance')} command in {limit} cycles "
                             f"(cycle {self.cyc})")

    def check(self):
        assert not self.errors, (f"{len(self.errors)} knob latch rule errors; first 5:\n  "
                                 + "\n  ".join(self.errors[:5]))


async def _start(dut, t_zqcs=0, **cfg_over):
    rock = os.environ["MC_BENCH_ROCK"]
    tb = McStoreSchedPlanesTB(dut, rock, int(os.environ.get("SEED", "1")))
    tb.cfg_over = dict(cfg_over)
    dut.t_zqcs_i.value = t_zqcs
    t = dict(tb.pt["timings"], **cfg_over)
    w = KnobWatch(tb, t["tRFC"], t_zqcs)
    await tb.setup_clocks_and_reset()
    cocotb.start_soon(w.run())
    await w.wait_cycles(4)
    tb.log.info(f"knob latch bench: {rock}, tREFI {t['tREFI']}, tRFC {t['tRFC']}, "
                f"tZQCS {t_zqcs}, latch reset value {w.lat:#x}")
    return tb, w, t


async def _idle_refs(w, t_refi, n):
    """Wait for `n` refreshes with no traffic; returns their spacings."""
    refs = [(await w.wait_maint(2 * t_refi + 200, OP_REF))[0] for _ in range(n)]
    return [b - a for a, b in zip(refs, refs[1:])]


async def _follow(w, limit, what):
    """Change the input, wait for the take, hold the bound. Returns (set, take)."""
    value = w.other()
    c_set = await w.set_knob(value)
    take = await w.wait_take(value, limit)
    assert take is not None, (
        f"{what}: the input changed to {value:#x} in cycle {c_set} and the latch still "
        f"holds {w.lat:#x} after {limit} cycles: the write was never taken "
        f"(maintenance commands seen: {len(w.maint)}, the last three {w.maint[-3:]})")
    w.log.info(f"{what}: input changed in cycle {c_set}, taken in cycle {take['cyc']} "
               f"({take['cyc'] - c_set} cycles)")
    return c_set, take["cyc"]


# ---------------------------------------------------------------- case a
@cocotb.test(timeout_time=2000, timeout_unit="ms")
async def cocotb_test_knob_latch_long_refi(dut):
    tb, w, t = await _start(dut)
    assert t["tREFI"] > KNOB_QUIET + t["tRFC"] + 8, "the point's tREFI is not a long interval"
    gaps = await _idle_refs(w, t["tREFI"], 3)
    assert all(g > KNOB_QUIET + t["tRFC"] for g in gaps), f"refresh spacing {gaps}"
    for off in (1, t["tREFI"] // 2, t["tREFI"] - 5):
        await w.wait_maint(2 * t["tREFI"], OP_REF)
        await w.wait_cycles(off)
        await _follow(w, t["tREFI"] + MARGIN, f"long tREFI {t['tREFI']}, {off} cycles after a REF")
    assert len(w.takes) == 3, w.takes
    w.check()


# ---------------------------------------------------------------- case b
async def _short_refi(dut, t_refi):
    tb, w, t = await _start(dut, tREFI=t_refi)
    gaps = await _idle_refs(w, t_refi, 4)
    # the condition of BUG-023: a refresh at least every KNOB_QUIET cycles
    assert all(g <= KNOB_QUIET for g in gaps), f"refresh spacing {gaps} is not a short interval"
    bound = KNOB_QUIET + t_refi + MARGIN
    n_ref = len(w.maint)
    for i in range(3):
        await w.wait_cycles((t_refi // 2 + 17) * i)
        await _follow(w, bound, f"short tREFI {t_refi}, change {i}")
    assert len(w.takes) == 3, w.takes
    assert len(w.maint) > n_ref, "no refresh while the changes were made"
    w.check()


@cocotb.test(timeout_time=2000, timeout_unit="ms")
async def cocotb_test_knob_latch_short_refi_300(dut):
    await _short_refi(dut, 300)


@cocotb.test(timeout_time=2000, timeout_unit="ms")
async def cocotb_test_knob_latch_short_refi_390(dut):
    await _short_refi(dut, 390)


# ---------------------------------------------------------------- case c
async def _window_sweep(w, op, period, win, offsets):
    """For each offset: change the input `off` cycles after the cycle a
    maintenance command `op` is accepted (0 = that cycle, by its period);
    the take must be exactly the first cycle the rule allows."""
    name = MAINT_OPS[op]
    in_win = 0
    for off in offsets:
        # back from wait_maint the cycle behind the command's has just begun.
        # Offset 0: the command comes every `period` cycles when idle, so the
        # next one's own cycle is `period` behind this one's (checked below).
        await w.wait_maint(4 * period, op)
        n = (off if off >= 1 else period) - 1
        value = w.other()
        if n:
            await w.wait_cycles(n - 1)
        c_set = await w.set_knob(value, now=not n)
        take = await w.wait_take(value, 2 * period + win + MARGIN)
        assert take is not None, (f"{name} + {off}: input changed in cycle {c_set}, never taken")
        last = [m for m in w.maint if m[1] == op and m[0] <= c_set][-1][0]
        if off < 1:
            assert c_set == last, (
                f"bench: the {name} expected in cycle {c_set} was accepted in cycle {last} "
                f"(not periodic at {period}); the offset-0 point was not made")
        else:
            assert c_set - last == off, (c_set, last, off)
        exp = w.first_free(c_set)
        in_win += exp != c_set
        assert take["cyc"] == exp, (
            f"{name} accepted in cycle {last}, input changed {c_set - last} cycles later "
            f"(cycle {c_set}): taken in cycle {take['cyc']}, the first cycle outside the "
            f"window of {win} is {exp}")
    return in_win


@cocotb.test(timeout_time=2000, timeout_unit="ms")
async def cocotb_test_knob_latch_ref_window(dut):
    t_refi = 300
    tb, w, t = await _start(dut, tREFI=t_refi)
    gaps = await _idle_refs(w, t_refi, 4)
    assert gaps == [t_refi] * 3, f"refresh spacing {gaps}: the bench expects one REF per tREFI"
    await w.wait_cycles(KNOB_QUIET)              # the count is full from here on
    rfc = t["tRFC"]
    offs = list(range(0, rfc + 4))
    if level_scale() == "gate":
        offs = sorted({0, 1, 2, rfc // 2, rfc - 1, rfc, rfc + 1, rfc + 2})
    in_win = await _window_sweep(w, OP_REF, t_refi, rfc, offs)
    # offsets 0 .. tRFC change the input inside the window: each was held
    assert in_win == len([o for o in offs if o <= rfc]), (in_win, offs)
    assert len(w.takes) == len(offs)
    w.check()


# ---------------------------------------------------------------- case d
@cocotb.test(timeout_time=2000, timeout_unit="ms")
async def cocotb_test_knob_latch_demand(dut):
    tb, w, t = await _start(dut)
    await w.wait_cycles(KNOB_QUIET + 8)
    rng = random.Random(tb.seed)
    n = {"gate": 64, "func": 160, "full": 320}[level_scale()]
    phase = cocotb.start_soon(tb.run_phase("knob_latch_demand", shape_random_mix(tb, n, rng),
                                           drive="constrained", sink="fast"))
    while not w.last_demand:
        await RisingEdge(dut.aclk)
    await w.wait_cycles(20)
    old, value = w.lat, w.other()
    c_set = await w.set_knob(value)
    assert int(dut.sch_demand.value), "bench: the input was not changed under demand"
    await phase
    assert not tb.errors, tb.errors[:5]
    c_end = w.cyc
    assert w.last_demand > c_set + 100, (c_set, w.last_demand)
    # the phase ends 40 cycles after its last burst: nothing can have been quiet for 512
    assert w.lat == old and not w.takes, (
        f"the latch took {w.takes} under traffic (input changed in cycle {c_set}, traffic to "
        f"cycle {w.last_demand})")
    take = await w.wait_take(value, KNOB_QUIET + t["tREFI"] + 2 * MARGIN)
    assert take is not None, f"never taken after the traffic ended (cycle {c_end})"
    assert take["cyc"] - w.last_demand >= KNOB_QUIET + 1, (take, w.last_demand)
    assert take["cyc"] - take["busy"] >= KNOB_QUIET + 1, take
    tb.log.info(f"demand: input changed in cycle {c_set} under traffic; last demand cycle "
                f"{w.last_demand}, last command cycle {w.last_cmd}; taken in cycle {take['cyc']}")
    w.check()


# ---------------------------------------------------------------- ZQ cases
async def _zq_requester(dut, w, period):
    """A ZQCS request every `period` cycles, held until granted."""
    while True:
        await w.wait_cycles(period - 1)
        dut.zq_req_i.value = 1
        while True:
            await RisingEdge(dut.aclk)
            if w.maint and w.maint[-1][1] == OP_ZQCS and w.maint[-1][0] == w.cyc:
                break
        dut.zq_req_i.value = 0


def _no_zq(dut):
    """True (and logged) where the controller has no ZQ command."""
    if int(os.environ["MC_BENCH_HAS_ZQ"]):
        return False
    dut._log.info(f"ZQCS case: not applicable to {os.environ['MC_BENCH_ROCK']} (its core "
                  f"builds the plane without the ZQ port; no ZQCS is ever issued)")
    return True


@cocotb.test(timeout_time=2000, timeout_unit="ms")
async def cocotb_test_knob_latch_zqcs_short_interval(dut):
    """ZQCS every 200 cycles and a long tREFI: before BUG-023's fix each ZQCS
    restarted the count and the take never came."""
    if _no_zq(dut):
        return
    tb, w, t = await _start(dut, t_zqcs=T_ZQCS)
    assert t["tREFI"] > KNOB_QUIET + t["tRFC"] + 8
    cocotb.start_soon(_zq_requester(dut, w, ZQ_PERIOD))
    zq = [(await w.wait_maint(3 * ZQ_PERIOD, OP_ZQCS))[0] for _ in range(4)]
    gaps = [b - a for a, b in zip(zq, zq[1:])]
    assert all(g <= KNOB_QUIET for g in gaps), f"ZQCS spacing {gaps}"
    for i in range(3):
        await w.wait_cycles(41 * i)
        await _follow(w, KNOB_QUIET + ZQ_PERIOD + t["tRFC"] + MARGIN,
                      f"ZQCS every {ZQ_PERIOD}, change {i}")
    assert len(w.takes) == 3, w.takes
    w.check()


@cocotb.test(timeout_time=2000, timeout_unit="ms")
async def cocotb_test_knob_latch_zqcs_window(dut):
    if _no_zq(dut):
        return
    tb, w, t = await _start(dut, t_zqcs=T_ZQCS)
    cocotb.start_soon(_zq_requester(dut, w, ZQ_PERIOD))
    await w.wait_cycles(KNOB_QUIET + ZQ_PERIOD)
    offs = list(range(1, T_ZQCS + 4))
    if level_scale() == "gate":
        offs = sorted({1, 2, T_ZQCS // 2, T_ZQCS - 1, T_ZQCS, T_ZQCS + 1, T_ZQCS + 2})
    in_win = await _window_sweep(w, OP_ZQCS, ZQ_PERIOD, T_ZQCS, offs)
    # a REF's window may also hold a change made behind tZQCS, never fewer
    assert in_win >= len([o for o in offs if o <= T_ZQCS]), (in_win, offs)
    assert len(w.takes) == len(offs)
    w.check()


# ------------------------------------------------------------------ pytest
@pytest.mark.parametrize("rock", ROCKS)
@pytest.mark.parametrize("test_level", reg_level_grid())
def test_mc_sched_knob_latch(request, rock, test_level):
    # testcase None: every cocotb test of this module, in one build. The
    # bench is built with the ZQ port where the controller's core builds it
    # (the request is held low outside the ZQ cases).
    zq = rock in ZQ_ROCKS
    run_sim(__file__, rock, test_level, None,
            env={"MC_BENCH_ROCK": rock, "MC_BENCH_HAS_ZQ": str(int(zq))},
            params={"BENCH_HAS_ZQ": str(int(zq))})
