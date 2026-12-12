# SPDX-License-Identifier: MIT
# SPDX-FileCopyrightText: 2026 sean galloway
"""
FUB test: the BANK_PICK record lock (memory-controllers MC-043 package 4) --
mc_cmd_arb_bank REC_LOCK on the record store (mc_rec_rd_cam / mc_rec_wr_cam
-> mc_bank_head_records RECORD), closed through the real bank and global
timers (dv/rtl/mc_rec_pick_tb_top.sv, tbclasses/mc_rec_pick_tb.py).

Always on, every column fire of every test (the TB class):
  * no auto-precharge on a burst with more of its record behind it;
  * no read column through a closed same-id gate.

Scenarios (one cocotb test each):
  stream   three read records on three banks: each streams its bursts back
           to back (one run per record, one column per cycle at tCCD 1; at
           tCCD 2, where the speculation cannot land, the registered lock
           holds the search on the record: at most one foreign column per
           record). Two write records likewise.
  release  the lock ends on each of its five conditions, and on nothing
           else:
             end      a record's last burst: a waiting other bank goes before
                      the next record on the SAME row (the lock never chains);
             cap      the direction batch cap with a write waiting;
             aged     an age-exceeded request elsewhere;
             refresh  a refresh request (the stream stops: refresh blocks
                      demand) and a maintenance request (the lock lets go;
                      maintenance waits for idle banks, as without records);
             streak   the MC-037 streak block (the plane's block change and
                      lock break, emulated as the plane drives them).
  bound    saturating random records, reads and writes, batch cap 8: while a
           pair's column request waits, another pair of its direction fires
           at most one record's run (the one it holds, or the one the round
           robin hands it), never a second; each turn of the other direction
           during the wait is at most the batch cap plus the pipe.

  handoff  (MC-043 fix round, round 11 cause 2) back-to-back 8-burst records
           on different banks, every row already open: the next record's
           first column follows the locked record's last burst at tCCD (1
           cycle at tCCD 1) in >= 95% of hand-offs. Round 11 measured 3 on
           records against 1 on the per-entry and the pre-record BANK_PICK
           cores: the successor search started only after the last burst.
           Reads, then writes (data all in up front).

REC_LOCK = 0 is the RED reference (the core without the lock): stream and
release-end fail on it. Levels: gate = stream + release; func/full add bound
(full: 4x the traffic) and the tCCD 2 / 4-bank cells.
"""
import os
import random
import sys

import cocotb
import pytest

from TBClasses.shared.filelist_utils import get_sources_from_filelist
from TBClasses.shared.utilities import get_paths, sim_build_path
from TBClasses.shared.verilator_cfg import FIELD_COMBO_VLT  # noqa: E402

_HERE = os.path.dirname(os.path.abspath(__file__))
_TBC = os.path.abspath(os.path.join(_HERE, "..", "..", "tbclasses"))
if _TBC not in sys.path:
    sys.path.insert(0, _TBC)

from mc_rec_pick_tb import McRecPickTB, Rec  # noqa: E402

_FILELIST = "projects/components/mem-ctrl-ip/common-ip/dv/filelists/mc_rec_pick_fub.f"
ROW = 0x123


def _level():
    return os.environ.get("TEST_LEVEL", "gate").lower()


async def _tb(dut):
    tb = McRecPickTB(dut)
    tb.TIMING = dict(tb.TIMING, t_ccd=int(os.environ.get("T_CCD", "1")))
    await tb.setup_clocks_and_reset()
    return tb


# ----------------------------------------------------------------- stream
@cocotb.test(timeout_time=200, timeout_unit="ms")
async def cocotb_test_stream(dut):
    tb = await _tb(dut)
    tccd = tb.TIMING["t_ccd"]
    recs = [tb.add(Rec(f"R{b}", 0, b, ROW + b, 8, rid=b)) for b in (0, 1, 2)]
    await tb.until(tb.all_done, what="read records done")
    runs = tb.runs()
    dut._log.info(f"stream reads tCCD {tccd}: runs {runs}")
    for r in recs:
        mine = [n for t, n in runs if t == r.tag]
        if tccd <= 1:
            assert mine == [8], f"{r.tag} did not stream as one run: {runs}"
            gaps = [b - a for a, b in zip(r.fires, r.fires[1:])]
            assert all(g == 1 for g in gaps), f"{r.tag} not back to back: fires {r.fires}"
        else:
            assert len(mine) <= 2, f"{r.tag} split {len(mine)} ways at tCCD {tccd}: {runs}"
    # writes: two records within the 16-slot pool, all W up front
    wrecs = [tb.add(Rec(f"W{b}", 1, b, ROW + b, 8, rid=b)) for b in (3, 4)]
    await tb.until(tb.all_done, what="write records done")
    wruns = [x for x in tb.runs() if x[0].startswith("W")]
    dut._log.info(f"stream writes: runs {wruns}")
    for r in wrecs:
        mine = [n for t, n in wruns if t == r.tag]
        assert len(mine) <= (1 if tccd <= 1 else 2), f"{r.tag} split: {wruns}"
    # close page (the runtime policy's per-bank close): the records still
    # stream, AP only on each record's last burst (the TB's invariant checks
    # every fire), and there it does close the row
    tb.set(ap_mode_en=1, ap_close=(1 << tb.nb) - 1)
    crecs = [tb.add(Rec(f"C{b}", 0, b, ROW + 7, 6, rid=b)) for b in (5, 6)]
    await tb.until(tb.all_done, what="close-page records done")
    caps = [(e[3], e[4], e[5]) for e in tb.log if e[3].startswith("C")]
    dut._log.info(f"stream close page: (tag, left, ap) {caps}")
    for r in crecs:
        last = [ap for t, left, ap in caps if t == r.tag and left == 1]
        assert last == [1], f"{r.tag}: no AP on the last burst under close page: {caps}"
        mine = [n for t, n in tb.runs() if t == r.tag]
        assert len(mine) <= (1 if tccd <= 1 else 2), f"{r.tag} split under close page"
    tb.set(ap_mode_en=0, ap_close=0)


# ----------------------------------------------------------------- release
async def _start_stream(tb, tag, bank, left, **kw):
    a = tb.add(Rec(tag, 0, bank, ROW, left, **kw))
    await tb.until(lambda: len(a.fires) >= 2, what=f"{tag} streaming")
    return a


async def _rel_end(tb, dut):
    # A1 and A2 on the SAME bank and row, B on another bank: after A1's last
    # burst B goes before A2 (the lock ends at the record, it never chains)
    a1 = tb.add(Rec("A1", 0, 0, ROW, 16, rid=0))
    a2 = tb.add(Rec("A2", 0, 0, ROW, 4, rid=1))
    await tb.until(lambda: len(a1.fires) >= 1, what="A1 starts")
    b = tb.add(Rec("B", 0, 1, ROW, 4, rid=2))
    await tb.until(tb.all_done, what="end: records done")
    runs = tb.runs()
    dut._log.info(f"release end: runs {runs}")
    assert [t for t, _ in runs[:3]] == ["A1", "B", "A2"] and runs[0][1] == 16, (
        f"lock did not end at A1's last burst (or did not hold it): {runs}")
    assert b.fires[0] > a1.fires[-1]


async def _rel_cap(tb, dut):
    tb.set(dir_batch_max=4)
    a = await _start_stream(tb, "A", 0, 40)
    w = tb.add(Rec("W", 1, 1, ROW, 2, rid=1))
    pair_w = w.pair
    await tb.until(lambda: (tb.col_req[-1] >> pair_w) & 1, what="W column request")
    t_req = tb.cyc
    await tb.until(lambda: w.fires, what="W fires")
    a_during = sum(1 for c in a.fires if t_req <= c < w.fires[0])
    # the cap: once W's column request is registered (the batch is long past
    # its cap of 4), the read stream lets go within the turn's pipe
    held = [x for x in tb.lk if x[0] > t_req and x[1] and x[2] == a.pair]
    dut._log.info(f"release cap: A columns while W waited {a_during}, W at {w.fires[0]}, "
                  f"A done at {a.fires[-1] if a.done else 'not yet'}")
    assert a_during <= 3, f"batch cap did not end the lock: {a_during} A columns while W waited"
    assert not held, f"the lock held A past the cap: {held}"
    assert not a.done or w.fires[0] < a.fires[-1]
    await tb.until(tb.all_done, what="cap: records done")
    tb.set(dir_batch_max=0)


async def _rel_aged(tb, dut):
    tb.set(age_thresh=1)              # 16 cycles
    a = await _start_stream(tb, "A", 0, 96)
    b = tb.add(Rec("B", 0, 1, ROW, 2, rid=1))
    await tb.until(lambda: b.fires, what="B fires")
    wait = b.fires[0] - b.ins_cycle
    dut._log.info(f"release aged: B waited {wait} cycles, A had {len(a.fires)} of 96")
    assert not a.done and len(a.fires) < 96, "B waited for the whole record"
    assert wait <= 16 + 16, f"aged B waited {wait} cycles"
    await tb.until(tb.all_done, what="aged: records done")
    tb.set(age_thresh=0)


async def _rel_refresh(tb, dut):
    for kind in ("refresh_req", "maint_req"):
        a = await _start_stream(tb, f"A_{kind}", 0, 64)
        await tb.until(lambda: tb.lk[-1][1] == 1, what="lock set")
        tb.set(**{kind: 1})
        t0 = tb.cyc
        grant = "refresh_grant" if kind == "refresh_req" else "maint_grant"
        await tb.cycles(3)
        assert all(v == 0 for c, v, _ in tb.lk if c >= t0 + 1), (
            f"{kind}: lock held {[x for x in tb.lk if x[0] >= t0 - 1]}")
        if kind == "refresh_req":
            # refresh blocks demand on every bank: the stream stops
            late = [c for c in a.fires if c >= t0 + 2]
            assert not late, f"{kind}: columns fired under the demand: {late}"
        else:
            # maintenance waits for all banks idle and does not block demand:
            # the lock lets go (above) and the record runs out as round robin
            pass
        await tb.until(lambda: int(getattr(tb.dut, grant).value), what=f"{grant}")
        tb.set(**{kind: 0})
        await tb.until(tb.all_done, what=f"{kind}: records done")
        dut._log.info(f"release {kind}: lock dropped, A completed after the {grant}")


async def _rel_streak(tb, dut):
    a = await _start_stream(tb, "A", 0, 64, rid=0)
    b = tb.add(Rec("B", 0, 1, ROW, 3, rid=1))
    await tb.until(lambda: b.slot is not None and (tb.col_req[-1] >> b.pair) & 1,
                   what="B column request")
    assert not b.fires, "B fired while A held the lock (no streak yet)"
    full = (1 << tb.n) - 1
    # the plane's trigger: block change (+ lock break) for one cycle, then
    # the batch {B} active, everything else blocked
    tb.set(blk_chg=1)
    await tb.cycles(1)
    t0 = tb.cyc
    tb.set(blk_chg=0, blk_act=1, rd_blk=full & ~(1 << b.slot), wr_blk=full)
    await tb.until(lambda: b.done, what="B served in the batch")
    a_after = [c for c in a.fires if c > t0 + 1 and c < b.fires[-1]]
    dut._log.info(f"release streak: B at {b.fires}, A columns in the batch {a_after}")
    assert not a_after, f"A fired during the batch: {a_after}"
    assert b.fires[0] - t0 <= 8, f"B waited {b.fires[0] - t0} cycles after the trigger"
    held = [(c, v, pr) for c, v, pr in tb.lk if t0 <= c <= t0 + 2 and v and pr == a.pair]
    assert not held, f"the lock still held A's pair after the streak break: {held}"
    tb.set(blk_chg=1)
    await tb.cycles(1)
    tb.set(blk_chg=0, blk_act=0, rd_blk=0, wr_blk=0)
    await tb.until(tb.all_done, what="streak: records done")


@cocotb.test(timeout_time=400, timeout_unit="ms")
async def cocotb_test_release(dut):
    tb = await _tb(dut)
    for name, fn in (("end", _rel_end), ("cap", _rel_cap), ("aged", _rel_aged),
                     ("refresh", _rel_refresh), ("streak", _rel_streak)):
        tb.log.clear()
        await fn(tb, dut)
        await tb.cycles(20)
        dut._log.info(f"release {name}: PASS")


# ------------------------------------------------------------------ bound
@cocotb.test(timeout_time=900, timeout_unit="ms")
async def cocotb_test_bound(dut):
    tb = await _tb(dut)
    rng = random.Random(int(os.environ.get("SEED", "1")))
    cap = 8
    tb.set(dir_batch_max=cap)
    nrec = {"gate": 60, "func": 120, "full": 480}.get(_level(), 60)
    nb = tb.nb
    # keep the CAMs busy: a refill hook adds records while the queues are short
    made = [0]

    def refill(t):
        for d in (0, 1):
            while len(t.q[d]) < 2 and made[0] < nrec:
                b = rng.randrange(nb)
                r = Rec(f"{'RW'[d]}{made[0]}", d, b, ROW + rng.randrange(2),
                        rng.choice([1, 2, 4, 8, 12]), rid=made[0] % 16)
                t.add(r)
                made[0] += 1
    tb.on_cycle = refill
    # per waiting pair: start cycle, and the other pairs' fires since
    waits = {}
    worst = {"run": 0, "xdir": 0}

    def check():
        req = tb.col_req[-1]
        fired = tb.log[-1] if tb.log and tb.log[-1][0] == tb.cyc - 1 else None
        for p in range(2 * nb):
            on = (req >> p) & 1
            if on and p not in waits:
                # the left each other pair's current record has at this moment
                lefts = {}
                for d in (0, 1):
                    for s, r in tb.live[d].items():
                        if r.fires and not r.done:
                            lefts[r.pair] = (r.tag, r.left - len(r.fires))
                waits[p] = dict(start=tb.cyc, lefts=lefts, by={}, tags={})
            elif not on and p in waits:
                del waits[p]
        if fired is None:
            return
        _, d, pp, tag, _, _ = fired
        if pp in waits:
            del waits[pp]               # it fired: the wait is over
        for p, w in waits.items():
            if (p & 1) == (pp & 1):
                w["xrun"] = 0           # p's direction holds the bus again
        for p, w in waits.items():
            if p == pp:
                continue
            w["by"][pp] = w["by"].get(pp, 0) + 1
            w["tags"].setdefault(pp, set()).add(tag)
            same_dir = (p & 1) == (pp & 1)
            if same_dir:
                tc = w.setdefault("tcnt", {})
                tc[tag] = tc.get(tag, 0) + 1
                # (1) the lock holder at the wait's start: at most its run
                held = w["lefts"].get(pp)
                if held is not None and held[0] == tag:
                    run = held[1]
                    worst["run"] = max(worst["run"], tc[tag] - run)
                    assert tc[tag] <= run + 1, (
                        f"cyc {tb.cyc}: pair {p} waited (since {w['start']}) while the lock "
                        f"holder pair {pp} fired {tc[tag]} columns of {tag}, which had {run} "
                        f"to run")
                # (2) the lock never chains: pp's next record does not follow
                # its last burst in the very next cycle while p waits (the
                # search in the last burst's cycle starts past pp). A later
                # return to pp is the round robin's: a winner between them
                # (a hinted column, a row command) moved the search start.
                prev = tb.log[-2] if len(tb.log) >= 2 else None
                if prev is not None and prev[2] == pp and prev[3] != tag and prev[4] == 1 \
                        and prev[0] == tb.cyc - 2 and w["start"] <= prev[0] - 1:
                    raise AssertionError(
                        f"cyc {tb.cyc}: pair {pp} chained {prev[3]} -> {tag} past waiting "
                        f"pair {p} (waiting since {w['start']}); recent "
                        f"{[(e[0], e[2], e[3], e[4]) for e in tb.log[-12:]]}; cmds "
                        f"{tb.cmds[-6:]}; lock {tb.lk[-6:]}; req[{p}] "
                        f"{[(c, (tb.col_req[c] >> p) & 1) for c in range(tb.cyc - 6, tb.cyc)]}")
            else:
                # the batch cap bounds each run of the other direction's
                # columns while p waits (a wait may span several turns: the
                # cap is per turn)
                w["xrun"] = w.get("xrun", 0) + 1
                n_x = w["xrun"]
                worst["xdir"] = max(worst["xdir"], n_x)
                assert n_x <= cap + 4, (
                    f"cyc {tb.cyc}: pair {p} (other direction) waited {n_x} columns "
                    f"since cycle {w['start']}, cap {cap}; recent columns "
                    f"{[(e[0], e[2], e[3]) for e in tb.log[-16:]]}")

    async def watch():
        last = -1
        while True:
            await tb.cycles(1)
            if tb.cyc != last:
                last = tb.cyc
                check()
    cocotb.start_soon(watch())
    await tb.until(lambda: made[0] >= nrec and tb.all_done(), limit=60 * nrec,
                   what="bound: traffic done")
    runs = tb.runs()
    dut._log.info(f"bound: {nrec} records, {len(tb.log)} columns, {len(runs)} runs, "
                  f"worst holder excess over its run {worst['run']}, worst other-dir wait {worst['xdir']}")


# ---------------------------------------------------------------- handoff
HANDOFF_MIN = 0.95


async def _handoff_dir(tb, dut, d, tag, n_rec, rid_fn):
    """col_major_interleaved in miniature: record k on bank k % nb, row
    ROW + 16 + k // nb (every bank walks rows), 8 bursts. While bank b
    streams, bank b+1's row is opened beside it; at bank b's last burst the
    next column is bank b+1's, while bank b wants its next row (PRE / ACT)."""
    nb = tb.nb
    first = len(tb.log)
    recs = [tb.add(Rec(f"{tag}{k}", d, k % nb, ROW + 16 + k // nb, 8, rid=rid_fn(k)))
            for k in range(n_rec)]
    await tb.until(tb.all_done, limit=40000, what=f"{tag} records done")
    log = tb.log[first:]
    tccd = tb.TIMING["t_ccd"]
    gaps, inner = [], []
    for (c0, _d0, _p0, t0, l0, _a0), (c1, _d1, _p1, t1, _l1, _a1) in zip(log, log[1:]):
        if t1 != t0 and l0 == 1:          # a record's last burst, then another record
            gaps.append(c1 - c0)
        elif t1 == t0:
            inner.append(c1 - c0)
    # the first round opens every bank's first row in the open: judged from
    # the second round on (the steady walk)
    gaps = gaps[nb:]
    # writes are sink-paced in this bench (the drain fetch), so a hand-off
    # is on time at the record's own cadence: no worse than its slowest
    # in-record step; reads at tCCD
    lim = tccd if d == 0 else max(tccd, max(inner) if inner else tccd)
    ok = sum(1 for g in gaps if g <= lim)
    hist = {g: gaps.count(g) for g in sorted(set(gaps))}
    dut._log.info(f"HANDOFF {tag}: {len(gaps)} steady hand-offs, gap histogram {hist}, "
                  f"in-record steps {sorted(set(inner))}, {ok} within {lim} "
                  f"({100.0 * ok / max(1, len(gaps)):.1f}%)")
    assert len(gaps) >= n_rec - nb - 2, f"{tag}: only {len(gaps)} hand-offs seen of {n_rec} records"
    assert all(len(r.fires) == 8 for r in recs)
    return ok, len(gaps)


@cocotb.test(timeout_time=900, timeout_unit="ms")
async def cocotb_test_handoff(dut):
    tb = await _tb(dut)
    tb.set(dir_batch_max=0)
    n = 6 * tb.nb
    res = [await _handoff_dir(tb, dut, 0, "HR", n, lambda k: k & 0xF),
           await _handoff_dir(tb, dut, 0, "HR1", n, lambda k: 3),
           await _handoff_dir(tb, dut, 1, "HW", n, lambda k: k & 0xF),
           await _handoff_dir(tb, dut, 1, "HW1", n, lambda k: 3)]
    for (ok, cnt), tag in zip(res, ("reads", "reads one id", "writes", "writes one id")):
        assert ok >= HANDOFF_MIN * cnt, (
            f"{tag}: {ok} of {cnt} hand-offs on time ({100.0 * ok / cnt:.1f}% < {100 * HANDOFF_MIN:.0f}%)")


# ------------------------------------------------------------------ runners
_CELLS = {
    # name: (testcase, NUM_BANKS, REC_LOCK, T_CCD)
    "stream_b8": ("cocotb_test_stream", 8, 1, 1),
    "release_b8": ("cocotb_test_release", 8, 1, 1),
    "bound_b8": ("cocotb_test_bound", 8, 1, 1),
    "stream_b8_tccd2": ("cocotb_test_stream", 8, 1, 2),
    "bound_b4": ("cocotb_test_bound", 4, 1, 1),
    "release_b4_tccd2": ("cocotb_test_release", 4, 1, 2),
    "handoff_b8": ("cocotb_test_handoff", 8, 1, 1),
    "handoff_b8_tccd2": ("cocotb_test_handoff", 8, 1, 2),
}
_GATE = ["stream_b8", "release_b8", "handoff_b8"]
_FUNC = _GATE + ["bound_b8", "stream_b8_tccd2", "handoff_b8_tccd2"]
_LEVEL = (os.environ.get("REG_LEVEL") or os.environ.get("TEST_LEVEL") or "FUNC").upper()
_PARAMS = {"GATE": _GATE, "FUNC": _FUNC}.get(_LEVEL, list(_CELLS))
if os.environ.get("REC_LOCK_RED"):          # the RED reference: the core without the lock
    _CELLS = {k: (t, nb, 0, c) for k, (t, nb, _, c) in _CELLS.items()}


@pytest.mark.parametrize("cell", _PARAMS)
def test_mc_rec_pick_lock(request, cell):
    from cocotb_test.simulator import run
    testcase, nb, lock, tccd = _CELLS[cell]
    module, repo_root, tests_dir, log_dir, _ = get_paths({})
    dut_name = "mc_rec_pick_tb_top"
    verilog_sources, includes = get_sources_from_filelist(
        repo_root=repo_root, filelist_path=_FILELIST)
    tag = f"test_mc_rec_pick_lock_{cell}"
    sim_build = sim_build_path(tests_dir, tag)
    os.makedirs(sim_build, exist_ok=True)
    os.makedirs(log_dir, exist_ok=True)
    params = {"NUM_BANKS": str(nb), "REC_LOCK": str(lock)}
    extra_env = {"DUT": dut_name, "COCOTB_LOG_LEVEL": "INFO",
                 "COCOTB_RESULTS_FILE": os.path.join(log_dir, f"results_{tag}.xml"),
                 "TEST_LEVEL": _LEVEL.lower(),
                 "SEED": os.environ.get("SEED", str(random.randint(0, 99999))),
                 "NUM_BANKS": str(nb), "NUM_ENTRIES": "16", "T_CCD": str(tccd)}
    run(python_search=[tests_dir], verilog_sources=verilog_sources, includes=includes,
        toplevel=dut_name, module=module, testcase=testcase,
        sim_build=sim_build, simulator="verilator", extra_env=extra_env, parameters=params,
        compile_args=["+define+USE_ASYNC_RESET", FIELD_COMBO_VLT, "--public-flat-rw",
                      "-Wno-WIDTHEXPAND", "-Wno-WIDTHTRUNC", "-Wno-PINMISSING"],
        waves=bool(int(os.environ.get("WAVES", "0"))),
        plus_args=(["--trace"] if int(os.environ.get("WAVES", "0")) else []),
        keep_files=True, timescale="1ns/1ps")
