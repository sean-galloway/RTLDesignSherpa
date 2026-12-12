# SPDX-License-Identifier: MIT
# SPDX-FileCopyrightText: 2026 sean galloway
"""
FUB test: the record-store head records (memory-controllers MC-043 package 4)
-- mc_bank_head_records with HEAD_EXACT + CAM_LOOKUP (MC_LU_ROW_HIT) + RECORD,
driven by the REAL record CAMs (mc_rec_rd_cam, mc_rec_wr_cam).

What is checked, EVERY cycle, for both directions and every bank, against a
reference built from the CAMs' own per-entry vectors of the cycle AFTER the
edge (the registered record must describe the post-edge state, no lag):

* head / head2: the oldest and second-oldest schedulable, unblocked records
  of the bank. slot, behind_empty exact. A STEP (a non-last burst issued)
  must leave them in place.
* behind_same_row (the AP-suppress term): the record's OWN left > 1 OR a
  younger live record of the same bank and row (schedulable or pending, so a
  write record waiting on W data still counts: BUG-027).
* the row-hit lane: ranks only COLUMN candidates (a same-id-gated read never
  takes it), held hit as in test_mc_head_rec_store.
* hit / age_exceed: the row image / aging flag of the record's cycle.
* gated / more / more2 / gsoon (MC-043 timing round 1): the record's own read
  same-id gate, left > 1, left > 2 and gate-soon hint after the edge, exact.
* a write record that runs out of filled W mid-record leaves the rank at the
  edge (sch_drop_o), with no resync.
* the one legal deviation: a resync (a write record's out-of-order return, or
  a streak-block change) shows the bank (every bank for a block change)
  invalid for one cycle, records and extension bits 0.

Stimulus: random multi-burst read and write records over a hot-bank mix with
few AXI ids (so the read same-id gate engages), issues/commits that mostly
STREAM one record (back-to-back STEPs) and sometimes interleave, W beats
throttled so write records go pending mid-record, a moving row image and an
emulated MC-037 streak block. Coverage counters must be non-zero at the end.

Cells: NUM_BANKS 4 / 8 x NUM_ENTRIES 8 / 16. Levels: gate 600 cycles,
func 3000, full 12000.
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
             "mc_rec_head_records_fub.f")

ROW_WIDTH, COL_WIDTH, BEATS, IW, LW = 14, 10, 2, 4, 9
SLOT_W = 8                   # mc_common_pkg MC_HEAD_SLOT_W
NR = 3


def _env_int(name, default):
    return int(os.environ.get(name, str(default)))


def _f(vec, idx, width):
    return (int(vec) >> (idx * width)) & ((1 << width) - 1)


class _View:
    """One cycle's per-entry vectors of one record CAM."""

    def __init__(self, dut, d, n, bkw):
        p = "rd_" if d == 0 else "wr_"
        self.n = n
        self.valid = int(getattr(dut, p + "valid").value)
        self.pend = int(dut.wr_pend.value) if d == 1 else 0
        self.colok = int(dut.rd_colok.value) if d == 0 else self.valid
        self.gsoon = int(dut.rd_gsoon.value) if d == 0 else 0
        bank = int(getattr(dut, p + "bank").value)
        row = int(getattr(dut, p + "row").value)
        left = int(getattr(dut, p + "left").value)
        older = int(getattr(dut, p + "older").value)
        self.agex = int(getattr(dut, p + "agex").value)
        self.bank = [_f(bank, i, bkw) for i in range(n)]
        self.row = [_f(row, i, ROW_WIDTH) for i in range(n)]
        self.left = [_f(left, i, LW) for i in range(n)]
        self.older = [[(older >> (i * n + j)) & 1 for j in range(n)] for i in range(n)]

    def v(self, i):
        return (self.valid >> i) & 1

    def live(self, i):
        return ((self.valid | self.pend) >> i) & 1

    def ok(self, i):
        return (self.colok >> i) & 1

    def lft(self, i):
        return self.left[i] if self.live(i) else 0


def _xexp(v, d, i):
    """The record's RECORD fields after the edge (MC-043 timing round 1):
    the read same-id gate, left > 1, left > 2, the gate-soon hint."""
    return dict(gated=int(d == 0 and not v.ok(i)), more=int(v.lft(i) > 1),
                more2=int(v.lft(i) > 2), gsoon=int(d == 0 and bool((v.gsoon >> i) & 1)))


def _rank(view, cands):
    return sorted(cands, key=lambda i: sum(1 for j in cands if j != i and view.older[j][i]))


def _read_recs(dut, nb):
    vld = int(dut.rec_vld.value)
    slot = int(dut.rec_slot.value)
    be = int(dut.rec_bempty.value)
    bsr = int(dut.rec_bsr.value)
    age = int(dut.rec_age.value)
    hit = int(dut.rec_hit.value)
    gat = int(dut.rec_gated.value)
    mo1 = int(dut.rec_more.value)
    mo2 = int(dut.rec_more2.value)
    gso = int(dut.rec_gsoon.value)
    out = {}
    for d in range(2):
        for r in range(NR):
            for b in range(nb):
                k = (d * NR + r) * nb + b
                v = (vld >> k) & 1
                out[(d, r, b)] = dict(
                    vld=v, slot=_f(slot, k, SLOT_W) if v else 0,
                    be=((be >> k) & 1) if v else 0, bsr=((bsr >> k) & 1) if v else 0,
                    age=((age >> k) & 1) if v else 0, hit=((hit >> k) & 1) if v else 0,
                    gated=((gat >> k) & 1) if v else 0, more=((mo1 >> k) & 1) if v else 0,
                    more2=((mo2 >> k) & 1) if v else 0, gsoon=((gso >> k) & 1) if v else 0)
    return out


@cocotb.test(timeout_time=900, timeout_unit="ms")
async def cocotb_test_rec_head_records(dut):
    nb = _env_int("NUM_BANKS", 8)
    n = _env_int("NUM_ENTRIES", 16)
    bkw = max(1, (nb - 1).bit_length())
    level = os.environ.get("TEST_LEVEL", "gate").lower()
    cycles = {"gate": 600, "func": 3000, "full": 12000}.get(level, 600)
    rng = random.Random(_env_int("SEED", 7))

    cocotb.start_soon(Clock(dut.clk, 10, unit="ns").start())
    for s in ("ar_valid", "ar_bank", "ar_row", "ar_col", "ar_id", "ar_left",
              "aw_valid", "aw_bank", "aw_row", "aw_col", "aw_id", "aw_left", "wd_valid",
              "issue_valid", "issue_slot", "commit_valid", "commit_slot",
              "row_active", "open_row", "wr_blk", "rd_blk", "blk_act", "blk_chg"):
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
    rows = [rng.randrange(1 << ROW_WIDTH) for _ in range(3)]
    ids = [0, 1, 2]          # few ids: the read same-id gate engages often
    blk = {"act": 0, "bat": [0, 0], "esc": 0}
    w_owed = 0
    row_active = [0] * nb
    open_row = [0] * nb
    stream = {0: None, 1: None}        # the slot each direction is streaming
    cov = dict(checks=0, rd_step=0, wr_step=0, wr_step_drop=0, wr_ins=0, blk_chg=0,
               rsync=0, two_plus=0, hit_rec=0, bsr_own=0, gated=0, step_3to2=0,
               fresh_rd=0, more2=0, gsoon=0)

    def bank_choice():
        return rng.choice(hot) if rng.random() < 0.6 else rng.randrange(nb)

    prev_views, prev_ra, prev_orow = None, None, None
    for cyc in range(cycles):
        views = [_View(dut, 0, n, bkw), _View(dut, 1, n, bkw)]

        # ---------------- stimulus ----------------
        ar_v = int(rng.random() < 0.3)
        ar_left = rng.choice([1, 1, 2, 3, 4, 6])
        ar_bank = bank_choice()
        dut.ar_valid.value = ar_v
        dut.ar_bank.value = ar_bank
        dut.ar_row.value = rng.choice(rows)
        dut.ar_col.value = rng.randrange(0, 1 << COL_WIDTH, BEATS)
        dut.ar_id.value = rng.choice(ids)
        dut.ar_left.value = ar_left
        aw_v = int(rng.random() < 0.25)
        aw_left = rng.choice([1, 2, 3, 5])
        dut.aw_valid.value = aw_v
        dut.aw_bank.value = bank_choice()
        dut.aw_row.value = rng.choice(rows)
        dut.aw_col.value = rng.randrange(0, 1 << COL_WIDTH, BEATS)
        dut.aw_id.value = rng.choice(ids)
        dut.aw_left.value = aw_left
        # W throttled in phases: slow phases leave write records pending mid-record
        wd_p = 0.25 if (cyc // 200) % 2 else 0.9
        wd_v = int(w_owed > 0 and rng.random() < wd_p)
        dut.wd_valid.value = wd_v
        dut.age_thresh.value = 2 if (cyc // 500) % 2 else 0
        dut.cm_ready.value = int(rng.random() < 0.8)
        iss_rdy = int(rng.random() < 0.85)
        dut.iss_ready.value = iss_rdy

        # issues / commits: STREAM a record mostly (back-to-back STEPs)
        pops = {}
        for d in range(2):
            v = views[d]
            mask = blk["bat"][d]
            elig = [i for i in range(n) if v.v(i) and (d == 1 or v.ok(i))
                    and not (blk["act"] and not (mask >> i) & 1)]
            s = stream[d]
            if s is not None and s in elig and rng.random() < 0.9:
                slot = s
            elif elig:
                slot = rng.choice(elig)
                if rng.random() < 0.6:
                    b = v.bank[slot]
                    slot = _rank(v, [i for i in elig if v.bank[i] == b])[0]
                stream[d] = slot
            else:
                slot = 0
            pv = int(bool(elig) and rng.random() < 0.7)
            pops[d] = (pv, slot)
        dut.issue_valid.value = pops[0][0]
        dut.issue_slot.value = pops[0][1]
        dut.commit_valid.value = pops[1][0]
        dut.commit_slot.value = pops[1][1]

        if rng.random() < 0.1:
            b = rng.randrange(nb)
            if rng.random() < 0.7:
                row_active[b] = 1
                open_row[b] = rng.choice(rows)
            else:
                row_active[b] = 0
        dut.row_active.value = sum(row_active[b] << b for b in range(nb))
        dut.open_row.value = sum(open_row[b] << (b * ROW_WIDTH) for b in range(nb))

        dut.blk_act.value = blk["act"]
        full = (1 << n) - 1
        dut.rd_blk.value = (~blk["bat"][0] & full) if blk["act"] else 0
        dut.wr_blk.value = (~blk["bat"][1] & full) if blk["act"] else 0
        chg, nxt = 0, None
        if not blk["act"] and rng.random() < 0.015:
            chg = 1
            nxt = dict(act=1, esc=0, bat=[sum(1 << i for i in range(n)
                                             if views[d].v(i) and rng.random() < 0.5)
                                         for d in range(2)])
        elif blk["act"] and (rng.random() < 0.05 or blk["esc"] > 60):
            chg = 1
            nxt = dict(act=0, bat=[0, 0], esc=0)
        dut.blk_chg.value = chg

        # ---------------- the edge ----------------
        await FallingEdge(dut.clk)
        ar_rdy = int(dut.ar_ready.value)
        aw_rdy = int(dut.aw_ready.value)
        wd_rdy = int(dut.wd_ready.value)
        rd_step = int(dut.rd_step.value)
        wr_step = int(dut.wr_step.value)
        wr_ins = int(dut.wr_ins.value)
        rs_bank = int(dut.wr_rsync_bank.value) if int(dut.wr_rsync.value) else None
        ra_used, orow_used = list(row_active), list(open_row)
        await RisingEdge(dut.clk)
        await ReadOnly()

        if aw_v and aw_rdy:
            w_owed += aw_left * BEATS
        if wd_v and wd_rdy:
            w_owed -= 1
        nowv = [_View(dut, 0, n, bkw), _View(dut, 1, n, bkw)]
        if nxt is not None:
            blk = nxt
        elif blk["act"]:
            blk["esc"] += 1
            blk["bat"] = [blk["bat"][d] & views[d].valid for d in range(2)]
        cov["blk_chg"] += chg
        cov["rd_step"] += rd_step
        cov["wr_step"] += wr_step
        cov["wr_ins"] += wr_ins
        if rs_bank is not None:
            cov["rsync"] += 1
        # a write STEP into pending (MC-043 timing round 1: the head records
        # drop it through sch_drop_i, no resync)
        if wr_step and nowv[1].live(pops[1][1]) and not nowv[1].v(pops[1][1]):
            cov["wr_step_drop"] += 1

        # ---------------- check ----------------
        got = _read_recs(dut, nb)
        for d in range(2):
            v, pv_ = nowv[d], views[d]
            mask_now = ((~blk["bat"][d]) & ((1 << n) - 1)) if blk["act"] else 0
            for b in range(nb):
                cands = [i for i in range(n) if v.v(i) and v.bank[i] == b
                         and not (mask_now >> i) & 1]
                order = _rank(v, cands)
                if len(order) >= 2:
                    cov["two_plus"] += 1
                resync = chg or (d == 1 and rs_bank == b)
                if resync:
                    for r in range(NR):
                        g = got[(d, r, b)]
                        assert g["vld"] == 0, (
                            f"cyc {cyc} dir {d} bank {b} rec {r}: shown in a resync cycle: {g}")
                    continue
                for r in range(2):
                    g = got[(d, r, b)]
                    if r < len(order):
                        i = order[r]
                        was = pv_.v(i)
                        fresh = d == 0 and not pv_.v(i)
                        own = int(v.lft(i) > 1)
                        younger = int(any(j != i and v.live(j) and v.older[i][j]
                                          and v.bank[j] == b and v.row[j] == v.row[i]
                                          for j in range(n)))
                        exp = dict(
                            vld=1, slot=i, be=int(len(order) == r + 1),
                            bsr=int(own or younger),
                            age=((pv_.agex >> i) & 1) if was else 0,
                            hit=int(ra_used[b] and orow_used[b] == v.row[i]),
                            **_xexp(v, d, i))
                        if exp["more2"]:
                            cov["more2"] += 1
                        if exp["gsoon"]:
                            cov["gsoon"] += 1
                        if own and not younger:
                            cov["bsr_own"] += 1
                        if fresh:
                            cov["fresh_rd"] += 1
                        if d == 0 and not v.ok(i):
                            cov["gated"] += 1
                        if pv_.lft(i) == 3 and v.lft(i) == 2:
                            cov["step_3to2"] += 1
                    else:
                        exp = dict(vld=0, slot=0, be=0, bsr=0, age=0, hit=0,
                                   gated=0, more=0, more2=0, gsoon=0)
                    assert g == exp, (
                        f"cyc {cyc} dir {d} bank {b} {('head', 'head2')[r]}: got {g} "
                        f"expected {exp}; order={order}")
                # the row-hit lane: column candidates (gate open at record time)
                g = got[(d, 2, b)]

                def held(i, d=d):
                    if prev_views is None:
                        return False
                    p = prev_views[d]
                    return bool(p.live(i) and prev_ra[p.bank[i]]
                                and prev_orow[p.bank[i]] == p.row[i])
                stay = [i for i in cands if pv_.v(i) and pv_.ok(i) and held(i)]
                i = _rank(v, stay)[0] if stay else None
                if i is not None and ra_used[b] and orow_used[b] == v.row[i]:
                    cov["hit_rec"] += 1
                    xe = _xexp(v, 0 if d == 0 else 1, i)
                    assert (g["vld"], g["slot"], g["hit"], g["be"], g["gated"], g["more"],
                            g["more2"], g["gsoon"]) == \
                        (1, i, 1, int(len(cands) == 1), xe["gated"], xe["more"],
                         xe["more2"], xe["gsoon"]), (
                        f"cyc {cyc} dir {d} bank {b} lane: got {g} expected slot {i}")
                else:
                    assert g["vld"] == 0, (
                        f"cyc {cyc} dir {d} bank {b} lane: got {g}, expected none")
        cov["checks"] += 1
        prev_views, prev_ra, prev_orow = views, ra_used, orow_used
        for d in range(2):
            if stream[d] is not None and not nowv[d].v(stream[d]):
                stream[d] = None
        await Timer(1, "ns")

    dut._log.info(f"record head records: {cycles} cycles, coverage {cov}")
    for k in ("checks", "rd_step", "wr_step", "wr_step_drop", "wr_ins", "blk_chg",
              "two_plus", "hit_rec", "bsr_own", "gated", "step_3to2", "fresh_rd",
              "more2", "gsoon"):
        assert cov[k] > 0, f"coverage hole: {k} = 0 ({cov})"


_CELLS = {
    # name: (NUM_BANKS, NUM_ENTRIES)
    "b8_e16": (8, 16),
    "b4_e8": (4, 8),
    "b4_e16": (4, 16),
    "b8_e8": (8, 8),
}
_GATE = ["b8_e16", "b4_e8"]
_LEVEL = (os.environ.get("REG_LEVEL") or os.environ.get("TEST_LEVEL") or "FUNC").upper()
_PARAMS = {"GATE": _GATE}.get(_LEVEL, list(_CELLS))


@pytest.mark.parametrize("cell", _PARAMS)
def test_mc_rec_head_records(request, cell):
    from cocotb_test.simulator import run
    nb, n = _CELLS[cell]
    module, repo_root, tests_dir, log_dir, _ = get_paths({})
    dut_name = "mc_rec_head_records_tb_top"
    verilog_sources, includes = get_sources_from_filelist(
        repo_root=repo_root, filelist_path=_FILELIST)
    tag = f"test_mc_rec_head_records_{cell}"
    sim_build = sim_build_path(tests_dir, tag)
    os.makedirs(sim_build, exist_ok=True)
    os.makedirs(log_dir, exist_ok=True)
    params = {"NUM_ENTRIES": str(n), "NUM_BANKS": str(nb), "ROW_WIDTH": str(ROW_WIDTH),
              "COL_WIDTH": str(COL_WIDTH), "BEATS": str(BEATS), "IW": str(IW)}
    extra_env = {"DUT": dut_name, "COCOTB_LOG_LEVEL": "INFO",
                 "COCOTB_RESULTS_FILE": os.path.join(log_dir, f"results_{tag}.xml"),
                 "TEST_LEVEL": _LEVEL.lower(),
                 "SEED": os.environ.get("SEED", str(random.randint(0, 99999))),
                 "NUM_BANKS": str(nb), "NUM_ENTRIES": str(n)}
    run(python_search=[tests_dir], verilog_sources=verilog_sources, includes=includes,
        toplevel=dut_name, module=module, testcase="cocotb_test_rec_head_records",
        sim_build=sim_build, simulator="verilator", extra_env=extra_env, parameters=params,
        compile_args=["+define+USE_ASYNC_RESET", FIELD_COMBO_VLT,
                      "-Wno-WIDTHEXPAND", "-Wno-WIDTHTRUNC"],
        waves=bool(int(os.environ.get("WAVES", "0"))),
        plus_args=(["--trace"] if int(os.environ.get("WAVES", "0")) else []),
        keep_files=True, timescale="1ns/1ps")
