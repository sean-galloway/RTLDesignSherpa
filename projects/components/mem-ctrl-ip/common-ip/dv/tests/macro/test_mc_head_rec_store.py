# SPDX-License-Identifier: MIT
# SPDX-FileCopyrightText: 2026 sean galloway
"""
MACRO test: the head-record CAM store (scoria TASK-013) -- mc_storage_plane
with HEAD_EXACT, HEAD_HIT_REC and BANK_CNT on, i.e. both pooled CAMs plus the
exact per-bank records and counts.

What is checked, EVERY cycle, against a reference built from the DUT's own
per-entry vectors of the SAME cycle (the CAM flops are the ground truth):

* head / head2 of every bank and direction are the oldest and second-oldest
  schedulable, unblocked entries of that bank NOW -- not one cycle ago. Slot,
  row, col and behind_empty exact; behind_same_row exact (a younger live
  same-bank same-row entry, schedulable or pending); hit and age_exceed are
  the previous cycle's row image / aging flag (one cycle stale by contract).
* hit (the third record, the MC_LU_ROW_HIT CAM lookup lane) ranks on a HELD
  per-slot hit (pumice TASK-063, FR-FCFS's MC-033 held hit ported to the
  lane): among the candidates both last cycle and now (neither just popped
  nor just inserted), the oldest whose slot was live the cycle before and
  whose row then hit that cycle's row image; the lane is valid only if that
  entry still hits the image of record time. When valid it is never a stale
  or issued slot and never a miss.
* the per-bank counts equal the popcount of each CAM's ALLOCATED entries of
  that bank (writes: pending data included) -- the reference reads the CAM's
  r_valid vector directly.
* the one legal deviation: a bank resync (a write merge's first / last beat,
  a merge build's out-of-age fill, or a streak-block change) shows that bank
  (every bank, for a block change) invalid for one cycle. It is legal only in
  the cycle after the event, and a cell without merges must see no write
  rsync at all.

Stimulus: random AW / W / AR admission over a hot-bank mix (so a bank holds
0, 1, 2 and many entries), random commits and issues of live slots including
bursts of back-to-back pops on ONE bank, inserts landing on the bank popped
in the same cycle, a moving row image, a small aging threshold, and an
emulated MC-037 streak block (batch snapshot, block, release, as
mc_scheduler_plane drives it). Coverage counters for back-to-back same-bank
pops, same-bank pop+insert, block changes and (merge cells) resyncs must be
non-zero at the end, or the cell did not test what it claims.

Production changes that fail this test: the one-cycle lag of the old
records, a pop of head that does not promote head2 / fetch rank 2, an insert
that skips the empty record, a missed resync, a blocked entry shown valid,
a count that misses a write's pending phase or its eviction.

Cells: NUM_BANKS 4 / 8 / 16 x NUM_ENTRIES 8 / 16, merges off and on.
Levels: TEST_LEVEL gate = 400 cycles, func = 3000, full = 12000.
"""
import os
import random

import pytest
import cocotb
from cocotb.clock import Clock
from cocotb.triggers import FallingEdge, RisingEdge, ReadOnly, Timer

from TBClasses.shared.utilities import get_paths, sim_build_path
from TBClasses.shared.filelist_utils import get_sources_from_filelist
from TBClasses.shared.verilator_cfg import FIELD_COMBO_VLT  # noqa: E402

_FILELIST = ("projects/components/mem-ctrl-ip/common-ip/dv/filelists/"
             "mc_head_rec_store_macro.f")

ROW_WIDTH, COL_WIDTH, BEATS, IW, TW = 14, 10, 2, 4, 5
HEAD_ROW_W, HEAD_COL_W, HEAD_SLOT_W = 18, 14, 8   # mc_common_pkg MC_HEAD_*
NR = 3


def _env_int(name, default):
    return int(os.environ.get(name, str(default)))


def _f(vec, idx, width):
    return (int(vec) >> (idx * width)) & ((1 << width) - 1)


class _View:
    """One cycle's per-entry vectors of one CAM, decoded."""

    def __init__(self, dut, d, n, bkw):
        p = "rd_" if d == 0 else "wr_"
        self.n = n
        self.valid = int(getattr(dut, p + "valid").value)
        self.pend = int(dut.wr_pend.value) if d == 1 else 0
        bank = int(getattr(dut, p + "bank").value)
        row = int(getattr(dut, p + "row").value)
        col = int(getattr(dut, p + "col").value)
        older = int(getattr(dut, p + "older").value)
        self.agex = int(getattr(dut, p + "agex").value)
        self.alloc = int(dut.wr_alloc.value) if d == 1 else self.valid
        self.bank = [_f(bank, i, bkw) for i in range(n)]
        self.row = [_f(row, i, ROW_WIDTH) for i in range(n)]
        self.col = [_f(col, i, COL_WIDTH) for i in range(n)]
        self.older = [[(older >> (i * n + j)) & 1 for j in range(n)] for i in range(n)]

    def v(self, i):
        return (self.valid >> i) & 1

    def live(self, i):
        return ((self.valid | self.pend) >> i) & 1


def _rank(view, cands):
    # n_older within cands
    return sorted(cands, key=lambda i: sum(1 for j in cands if j != i and view.older[j][i]))


def _read_recs(dut, nb):
    vld = int(dut.rec_vld.value)
    slot = int(dut.rec_slot.value)
    be = int(dut.rec_bempty.value)
    bsr = int(dut.rec_bsr.value)
    age = int(dut.rec_age.value)
    hit = int(dut.rec_hit.value)
    out = {}
    for d in range(2):
        for r in range(NR):
            for b in range(nb):
                k = (d * NR + r) * nb + b
                v = (vld >> k) & 1
                out[(d, r, b)] = dict(
                    vld=v,
                    slot=_f(slot, k, HEAD_SLOT_W) if v else 0,
                    be=((be >> k) & 1) if v else 0,
                    bsr=((bsr >> k) & 1) if v else 0,
                    age=((age >> k) & 1) if v else 0,
                    hit=((hit >> k) & 1) if v else 0)
    return out


@cocotb.test(timeout_time=600, timeout_unit="ms")
async def cocotb_test_head_rec_store(dut):
    nb = _env_int("NUM_BANKS", 8)
    n = _env_int("NUM_ENTRIES", 16)
    merge = _env_int("MERGE", 0)
    bkw = max(1, (nb - 1).bit_length())
    cntw = n.bit_length()
    level = os.environ.get("TEST_LEVEL", "gate").lower()
    cycles = {"gate": 400, "func": 3000, "full": 12000}.get(level, 400)
    rng = random.Random(_env_int("SEED", 7))

    cocotb.start_soon(Clock(dut.clk, 10, unit="ns").start())
    zero = ["aw_valid", "aw_bank", "aw_row", "aw_col", "aw_id", "wd_valid", "wd_last",
            "ar_valid", "ar_bank", "ar_row", "ar_col", "ar_id", "ar_ticket",
            "commit_valid", "commit_slot", "issue_valid", "issue_slot",
            "row_active", "open_row", "wr_blk", "rd_blk", "blk_act", "blk_chg"]
    for s in zero:
        getattr(dut, s).value = 0
    dut.age_thresh.value = 0
    dut.iss_ready.value = 1
    dut.cm_ready.value = 1
    dut.rst_n.value = 0
    for _ in range(5):
        await RisingEdge(dut.clk)
    dut.rst_n.value = 1
    await RisingEdge(dut.clk)
    await Timer(1, "ns")

    hot = rng.sample(range(nb), min(2, nb))
    # merge cells: few distinct keys, so a write often finds a live twin
    rows = [rng.randrange(1 << ROW_WIDTH) for _ in range(2 if merge else 3)]
    cols = [rng.randrange(0, 1 << COL_WIDTH, 8) for _ in range(2 if merge else 64)]
    ids = list(range(16))

    # streak-block emulation (mc_scheduler_plane g_streak_cap semantics)
    blk = {"act": 0, "bat": [0, 0], "esc": 0}
    w_owed = 0            # AWs admitted whose W bursts have not been sent
    w_beat = 0
    row_active = [0] * nb
    open_row = [0] * nb
    burst_bank = None     # back-to-back pops on one bank
    cov = dict(b2b_same_bank=0, pop_ins_same_bank=0, blk_chg=0, rsync=0,
               checks=0, two_plus=0, hit_rec=0)

    last_pop = {0: None, 1: None}

    def bank_choice():
        return rng.choice(hot) if rng.random() < 0.6 else rng.randrange(nb)

    prev_views, prev_ra, prev_orow = None, None, None   # the cycle before (held lane hit)
    for cyc in range(cycles):
        # ---------------- sample this cycle's state (pre-edge) ----------------
        views = [_View(dut, 0, n, bkw), _View(dut, 1, n, bkw)]

        # ---------------- stimulus ----------------
        aw_v = int(rng.random() < 0.45)
        dut.aw_valid.value = aw_v
        aw_key = (bank_choice(), rng.choice(rows), rng.choice(cols))
        dut.aw_bank.value, dut.aw_row.value, dut.aw_col.value = aw_key
        # merge cells: the id follows the key, so a write's only same-id live
        # peer is its twin (the CAM refuses a merge across a same-id clash)
        dut.aw_id.value = (hash(aw_key) % 16) if merge else rng.choice(ids)
        wd_v = int(w_owed > 0 and rng.random() < 0.7)
        dut.wd_valid.value = wd_v
        dut.wd_last.value = int(w_beat == BEATS - 1)
        ar_v = int(rng.random() < 0.45)
        ar_bank = bank_choice()
        dut.ar_valid.value = ar_v
        dut.ar_bank.value = ar_bank
        dut.ar_row.value = rng.choice(rows)
        dut.ar_col.value = rng.choice(cols)
        dut.ar_id.value = rng.choice(ids)
        dut.ar_ticket.value = rng.randrange(1 << TW)
        dut.age_thresh.value = 2 if (cyc // 500) % 2 else 0
        dut.cm_ready.value = int(rng.random() < 0.8)
        dut.iss_ready.value = int(rng.random() < 0.85)

        # pops: pick live, unblocked slots; sometimes keep hammering one bank
        if burst_bank is None and rng.random() < 0.05:
            burst_bank = (bank_choice(), 6)
        pops = {}
        for d in range(2):
            v = views[d]
            bb = blk["bat"][d]
            live = [i for i in range(n) if v.v(i)
                    and not (blk["act"] and not (bb >> i) & 1)]
            if burst_bank is not None:
                live_b = [i for i in live if v.bank[i] == burst_bank[0]]
                if live_b:
                    live = live_b
            pv = int(bool(live) and rng.random() < (0.9 if burst_bank else 0.35))
            slot = rng.choice(live) if live else 0
            # mostly the oldest of its bank (a scheduler pops heads), sometimes deeper
            if live and rng.random() < 0.6:
                b = v.bank[slot]
                slot = _rank(v, [i for i in live if v.bank[i] == b])[0]
            pops[d] = (pv, slot)
        if burst_bank is not None:
            burst_bank = (burst_bank[0], burst_bank[1] - 1) if burst_bank[1] > 1 else None
        dut.issue_valid.value = pops[0][0]
        dut.issue_slot.value = pops[0][1]
        dut.commit_valid.value = pops[1][0]
        dut.commit_slot.value = pops[1][1]

        # row image moves
        if rng.random() < 0.1:
            b = rng.randrange(nb)
            if rng.random() < 0.7:
                row_active[b] = 1
                open_row[b] = rng.choice(rows)
            else:
                row_active[b] = 0
        ra = sum(row_active[b] << b for b in range(nb))
        orow = sum(open_row[b] << (b * ROW_WIDTH) for b in range(nb))
        dut.row_active.value = ra
        dut.open_row.value = orow

        # streak block: drive this cycle's mask (registers) and the change strobe
        dut.blk_act.value = blk["act"]
        mask = (1 << n) - 1
        dut.rd_blk.value = (~blk["bat"][0] & mask) if blk["act"] else 0
        dut.wr_blk.value = (~blk["bat"][1] & mask) if blk["act"] else 0
        chg = 0
        if not blk["act"] and rng.random() < 0.02:
            chg = 1   # trigger: snapshot a batch of half the live entries
            nbat = []
            for d in range(2):
                v = views[d]
                nbat.append(sum(1 << i for i in range(n) if v.v(i) and rng.random() < 0.5))
            nxt = dict(act=1, bat=nbat, esc=0)
        elif blk["act"] and (rng.random() < 0.05 or blk["esc"] > 60):
            chg = 1   # release
            nxt = dict(act=0, bat=[0, 0], esc=0)
        else:
            nxt = None
        dut.blk_chg.value = chg

        # ---------------- the edge: sample the handshakes as they settle ------
        await FallingEdge(dut.clk)
        aw_ready = int(dut.aw_ready.value)
        ar_ready = int(dut.ar_ready.value)
        wd_ready = int(dut.wd_ready.value)
        rdy = {0: int(dut.issue_ready.value), 1: int(dut.commit_ready.value)}
        rs_bank = int(dut.wr_rsync_bank.value) if int(dut.wr_rsync.value) else None
        ra_used, orow_used = list(row_active), list(open_row)
        await RisingEdge(dut.clk)
        await ReadOnly()

        # fired handshakes of the edge just taken
        if aw_v and aw_ready:
            w_owed += 1
        if wd_v and wd_ready:
            if w_beat == BEATS - 1:
                w_beat = 0
                w_owed -= 1
            else:
                w_beat += 1
        # streak state after the edge (the plane's r_bat &= valid)
        nowv = [_View(dut, 0, n, bkw), _View(dut, 1, n, bkw)]
        if nxt is not None:
            blk = nxt
        elif blk["act"]:
            blk["esc"] += 1
            blk["bat"] = [blk["bat"][d] & views[d].valid for d in range(2)]
        if chg:
            cov["blk_chg"] += 1

        # ---------------- check: records vs the post-edge state ----------------
        got = _read_recs(dut, nb)
        for d in range(2):
            v = nowv[d]
            pv_ = views[d]       # the pre-edge view (aging flags of record time)
            mask_now = ((~blk["bat"][d]) & ((1 << n) - 1)) if blk["act"] else 0
            for b in range(nb):
                cands = [i for i in range(n) if v.v(i) and v.bank[i] == b
                         and not (mask_now >> i) & 1]
                order = _rank(v, cands)
                if len(order) >= 2:
                    cov["two_plus"] += 1
                resync = chg or (d == 1 and rs_bank is not None and rs_bank == b)
                for r in range(2):
                    g = got[(d, r, b)]
                    if resync:
                        assert g["vld"] == 0, (
                            f"cyc {cyc} dir {d} bank {b} rec {r}: valid in a resync cycle: {g}")
                        continue
                    if r < len(order):
                        i = order[r]
                        was = pv_.v(i)
                        exp = dict(
                            vld=1, slot=i,
                            be=int(len(order) == r + 1),
                            bsr=int(any(j != i and v.live(j) and v.older[i][j]
                                        and v.bank[j] == b and v.row[j] == v.row[i]
                                        for j in range(n))),
                            age=((pv_.agex >> i) & 1) if was else 0,
                            hit=int(ra_used[b] and orow_used[b] == v.row[i]))
                    else:
                        exp = dict(vld=0, slot=0, be=0, bsr=0, age=0, hit=0)
                    assert g == exp, (
                        f"cyc {cyc} dir {d} bank {b} {('head', 'head2')[r]}: got {g} "
                        f"expected {exp}; order={order} cands={cands}")
                # the hit record: candidates both before and after the edge
                g = got[(d, 2, b)]
                if resync:
                    assert g["vld"] == 0, f"cyc {cyc} dir {d} bank {b} hit rec valid in resync"
                    continue
                def held(i, d=d):
                    if prev_views is None:
                        return False
                    p = prev_views[d]
                    return bool(p.live(i) and prev_ra[p.bank[i]]
                                and prev_orow[p.bank[i]] == p.row[i])
                stay = [i for i in cands if pv_.v(i) and held(i)]
                i = _rank(v, stay)[0] if stay else None
                if i is not None and ra_used[b] and orow_used[b] == v.row[i]:
                    cov["hit_rec"] += 1
                    assert g["vld"] == 1 and g["slot"] == i and g["hit"] == 1 \
                        and g["be"] == int(len(cands) == 1), (
                        f"cyc {cyc} dir {d} bank {b} hit rec: got {g} expected slot {i}")
                else:
                    assert g["vld"] == 0, (
                        f"cyc {cyc} dir {d} bank {b} hit rec: got {g}, expected none "
                        f"(cands {cands})")
            # counts: popcount of allocated entries per bank
            cnt = int((dut.rd_cnt if d == 0 else dut.wr_cnt).value)
            for b in range(nb):
                exp_c = sum(1 for i in range(n) if (v.alloc >> i) & 1 and v.bank[i] == b)
                assert _f(cnt, b, cntw) == exp_c, (
                    f"cyc {cyc} dir {d} bank {b} count {_f(cnt, b, cntw)} expected {exp_c}")
        cov["checks"] += 1
        prev_views, prev_ra, prev_orow = views, ra_used, orow_used
        if rs_bank is not None:
            cov["rsync"] += 1
            assert merge, f"cyc {cyc}: write rsync in a cell without merges"

        # coverage of the corner cases the exact rules exist for
        for d in range(2):
            pv, slot = pops[d]
            if pv and views[d].v(slot) and rdy[d]:
                pb = views[d].bank[slot]
                if last_pop[d] == pb:
                    cov["b2b_same_bank"] += 1
                if d == 0 and ar_v and ar_ready and ar_bank == pb:
                    cov["pop_ins_same_bank"] += 1
                last_pop[d] = pb
            else:
                last_pop[d] = None

        await Timer(1, "ns")

    dut._log.info(f"head-record CAM store: {cycles} cycles, coverage {cov}")
    for k in ("checks", "b2b_same_bank", "pop_ins_same_bank", "blk_chg", "two_plus", "hit_rec"):
        assert cov[k] > 0, f"coverage hole: {k} = 0 ({cov})"
    if merge:
        assert cov["rsync"] > 0, f"merge cell saw no write rsync ({cov})"


_CELLS = {
    # name: (NUM_BANKS, NUM_ENTRIES, MERGE)
    "b8_e16": (8, 16, 0),
    "b4_e8_merge": (4, 8, 1),
    "b16_e16": (16, 16, 0),
    "b4_e16": (4, 16, 0),
    "b8_e8": (8, 8, 0),
    "b16_e8_merge": (16, 8, 1),
    "b8_e16_merge": (8, 16, 1),
}
_GATE = ["b8_e16", "b4_e8_merge"]
_LEVEL = (os.environ.get("REG_LEVEL") or os.environ.get("TEST_LEVEL") or "FUNC").upper()
_PARAMS = {"GATE": _GATE}.get(_LEVEL, list(_CELLS))


@pytest.mark.parametrize("cell", _PARAMS)
def test_mc_head_rec_store(request, cell):
    from cocotb_test.simulator import run
    nb, n, merge = _CELLS[cell]
    module, repo_root, tests_dir, log_dir, _ = get_paths({})
    dut_name = "mc_head_rec_store_tb_top"
    verilog_sources, includes = get_sources_from_filelist(
        repo_root=repo_root, filelist_path=_FILELIST)
    tag = f"test_mc_head_rec_store_{cell}"
    sim_build = sim_build_path(tests_dir, tag)
    os.makedirs(sim_build, exist_ok=True)
    os.makedirs(log_dir, exist_ok=True)
    params = {"NUM_ENTRIES": str(n), "NUM_BANKS": str(nb), "ROW_WIDTH": str(ROW_WIDTH),
              "COL_WIDTH": str(COL_WIDTH), "BEATS": str(BEATS),
              "WR_MERGE_EN": str(merge), "RD_MERGE_EN": str(merge)}
    extra_env = {"DUT": dut_name, "COCOTB_LOG_LEVEL": "INFO",
                 "COCOTB_RESULTS_FILE": os.path.join(log_dir, f"results_{tag}.xml"),
                 "TEST_LEVEL": _LEVEL.lower(),
                 "SEED": os.environ.get("SEED", str(random.randint(0, 99999))),
                 "NUM_BANKS": str(nb), "NUM_ENTRIES": str(n), "MERGE": str(merge)}
    run(python_search=[tests_dir], verilog_sources=verilog_sources, includes=includes,
        toplevel=dut_name, module=module, testcase="cocotb_test_head_rec_store",
        sim_build=sim_build, simulator="verilator", extra_env=extra_env, parameters=params,
        compile_args=["+define+USE_ASYNC_RESET", FIELD_COMBO_VLT,
                      "-Wno-WIDTHEXPAND", "-Wno-WIDTHTRUNC"],
        waves=bool(int(os.environ.get("WAVES", "0"))),
        plus_args=(["--trace"] if int(os.environ.get("WAVES", "0")) else []),
        keep_files=True, timescale="1ns/1ps")
