# SPDX-License-Identifier: MIT
# SPDX-FileCopyrightText: 2026 sean galloway
"""Reference model of mc_rec_wr_cam (memory-controllers MC-043 package 2).

Written from common-ip/docs/mc_record_store.md sections 1, 3 and 4, not from
the RTL. Two halves:

  * stimulus: an AW (beat-aligned start, any length) split into page-chunk
    records the way the record intake presents them (mc_rec_pkg mc_rec_wr_t),
    with the host W beats it owes and, per record, the padded DRAM bursts the
    pool must drain (zero-strobe, zero-data filler for the `skip` leading
    beats of the first burst and the beats past `keep` in the last);
  * contract: a per-cycle checker fed with the pins sampled at the falling
    edge. It owns the CAM's state at transaction level (which record sits in
    which entry, bursts issued, W beats taken) and checks every per-entry
    vector, every event of mc_rec_pkg mc_rec_ev_t against the vectors it
    announces, the drained data, and the B release (one per AW, AW order,
    only after the AW's last record has drained, carrying its record count).

The checker does not model the fill engine's cycle timing. Eligibility is
checked as a necessary condition (a burst is never schedulable before every
host beat it holds has been taken) and as data (a burst drained before its
beats landed, or after its slot was refilled, drains the wrong bytes).
"""
from collections import deque
from dataclasses import dataclass, field
from typing import List, Optional, Tuple


@dataclass
class Rec:
    """One record, plus what the checker tracks about it."""
    bank: int
    row: int
    col: int
    id: int
    qos: int
    left: int
    skip: int
    keep: int
    first: int
    last: int
    beats: List[Tuple[int, int]]          # host W beats this record holds
    bursts: List[List[Tuple[int, int]]]   # the padded bursts it drains
    aw: "Aw" = None
    slot: int = -1
    age: int = -1
    issued: int = 0
    w_got: int = 0                        # host beats of this record taken
    drained: int = 0                      # bursts drained (consumed) to DFI

    def fields(self) -> dict:
        return dict(bank=self.bank, row=self.row, col=self.col, id=self.id,
                    qos=self.qos, left=self.left, skip=self.skip, keep=self.keep,
                    first=self.first, last=self.last)

    def beats_through(self, k: int) -> int:
        """Host beats of this record that lie in bursts 0..k."""
        end = (k + 1) * self.bpb
        return max(0, min(end, self.skip + len(self.beats)) - self.skip)


@dataclass
class Aw:
    idx: int
    id: int
    recs: List[Rec] = field(default_factory=list)


class Geometry:
    def __init__(self, bpb, stride, nb, rows, chunk_bursts, colw, idw, dwb):
        self.bpb, self.stride, self.nb, self.dwb = bpb, stride, nb, dwb
        self.rows, self.chunk_bursts, self.colw, self.idw = rows, chunk_bursts, colw, idw
        assert chunk_bursts * stride <= (1 << colw)


def split_aw(g: Geometry, idx: int, start: int, n: int, awid: int, qos: int,
             rng) -> Aw:
    """An AW of n beats from beat address `start`, split at chunk boundaries.

    A chunk is `chunk_bursts` DRAM bursts; its (bank, row) is a fixed function
    of the chunk index, so AWs over a small address range revisit the same
    (bank, row) and give the head records' behind_same_row something to see.
    """
    aw = Aw(idx=idx, id=awid)
    chunk = g.chunk_bursts * g.bpb
    beats = [(rng.getrandbits(8 * g.dwb), rng.getrandbits(g.dwb) or 1)
             for _ in range(n)]
    cur, rem, taken = start, n, 0
    while rem:
        c = cur // chunk
        off = cur % chunk
        skip = off % g.bpb
        this = min(rem, chunk - off)
        span = skip + this
        left = (span + g.bpb - 1) // g.bpb
        keep = (span - 1) % g.bpb
        mine = beats[taken:taken + this]
        bursts = []
        for k in range(left):
            bl = []
            for b in range(g.bpb):
                pos = k * g.bpb + b
                bl.append(mine[pos - skip] if skip <= pos < skip + this else (0, 0))
            bursts.append(bl)
        r = Rec(bank=(c * 5 + 3) % g.nb, row=(c // g.nb) % g.rows,
                col=((off - skip) // g.bpb) * g.stride, id=awid, qos=qos,
                left=left, skip=skip, keep=keep, first=int(not aw.recs),
                last=int(this == rem), beats=mine, bursts=bursts, aw=aw)
        r.bpb = g.bpb
        aw.recs.append(r)
        cur += this
        rem -= this
        taken += this
    return aw


class RecWrChecker:
    """The CAM's contract, one call to step() per cycle."""

    def __init__(self, p, log):
        self.p, self.log = p, log
        self.ne, self.nb = p["NUM_ENTRIES"], p["NUM_BANKS"]
        self.stride, self.lw = p["COL_STRIDE"], p["LW"]
        self.slots: List[Optional[Rec]] = [None] * self.ne
        self.ins_q = deque()        # records in insert order, not yet inserted
        self.fill_q = deque()       # inserted records whose host beats are still owed
        self.aw_q = deque()         # AWs owing a B, AW order
        self.drain_q = deque()      # (rec, burst) committed, drain order
        self.free_q = deque()       # records fully issued, not yet freed (commit order)
        self.drain_beat = 0
        self.age = 0
        self.prev = None
        self.fails = []
        self.stat = dict(commits=0, steps=0, pops=0, step_pend=0, ins=0, rsync=0,
                         bs=0, beats=0, pads=0, b=0, hr_bsr=0, hr_bsr_pend=0,
                         w_wait_aw=0, pool_full=0, commit_in_full=0, multi_aw=0)

    def fail(self, msg):
        if len(self.fails) < 40:
            self.fails.append(msg)

    def push_aw(self, aw: Aw):
        self.aw_q.append(aw)
        if len(aw.recs) > 1:
            self.stat["multi_aw"] += 1
        for r in aw.recs:
            self.ins_q.append(r)

    # ---- helpers --------------------------------------------------------
    def _bank_of(self, i):
        return self.slots[i].bank if self.slots[i] else None

    def _cands(self, s):
        return [i for i in range(self.ne) if s["sch_valid"][i]]

    def _older(self, s, i, j):
        return s["sch_older"][i][j]

    # ---- the per-cycle step ----------------------------------------------
    def step(self, s, t):
        ne = self.ne
        prev = self.prev
        # ---- events of the last edge against the vectors now --------------
        if prev is not None:
            self._check_transitions(prev, s, t)
            self._check_head_records(prev, s, t)
        # ---- per-entry vectors --------------------------------------------
        self._check_vectors(s, t)
        # ---- handshakes of this cycle (they land at the next edge) ----------
        if s["b_valid"] and s["b_ready"]:
            self._on_b(s, t)
        if s["cm_valid"] and s["cm_ready"]:
            self._on_cm(s, t)
        if s["wd_valid"] and not s["wd_ready"] and not self.fill_q:
            self.stat["w_wait_aw"] += 1
        if s["pool_fill"] - s["pool_head"] == self.p["N_SRAM_SLOTS"]:
            self.stat["pool_full"] += 1
            if s["commit_fire"]:
                self.stat["commit_in_full"] += 1
        if s["wd_valid"] and s["wd_ready"]:
            self._on_wd(s, t)
        if s["commit_fire"]:
            self._on_commit(s, t)
        if s["ev_free"]:
            self._on_free(s, t)
        if s["ins_valid"] and s["ins_ready"]:
            self._on_ins(s, t)
        elif s["ev_alloc"]:
            self.fail(f"t{t}: alloc event without an insert")
        self.prev = s

    def _check_vectors(self, s, t):
        for i in range(self.ne):
            r = self.slots[i]
            v, pd = s["sch_valid"][i], s["sch_pend"][i]
            if r is None or r.issued == r.left:
                if v or pd:
                    self.fail(f"t{t}: slot {i} valid {v} pend {pd} with no record to issue")
                continue
            if v and pd:
                self.fail(f"t{t}: slot {i} both valid and pending")
            if not v and not pd:
                self.fail(f"t{t}: slot {i} live (issued {r.issued}/{r.left}) but neither valid nor pending")
            if v and r.w_got < r.beats_through(r.issued):
                self.fail(f"t{t}: slot {i} schedulable at burst {r.issued} with "
                          f"{r.w_got} of {r.beats_through(r.issued)} host beats taken")
            want = dict(bank=r.bank, row=r.row, col=r.col + r.issued * self.stride,
                        qos=r.qos, left=r.left - r.issued,
                        more=int(r.left - r.issued > 1))
            for k, w in want.items():
                if s[f"sch_{k}"][i] != w:
                    self.fail(f"t{t}: slot {i} sch_{k} {s[f'sch_{k}'][i]} expected {w}")
            if s["sch_age_exceed"][i] and not v:
                self.fail(f"t{t}: slot {i} age_exceed while not schedulable")
        live = [i for i in range(self.ne) if self.slots[i] is not None]
        for i in live:
            for j in live:
                if i != j and s["sch_older"][i][j] != int(self.slots[i].age < self.slots[j].age):
                    self.fail(f"t{t}: older[{i}][{j}] {s['sch_older'][i][j]} wrong")

    def _check_transitions(self, pv, s, t):
        ne = self.ne
        for i in range(ne):
            was, now = pv["sch_valid"][i], s["sch_valid"][i]
            bank = self.slots[i].bank if self.slots[i] else None
            rs = pv["ev_rsync"] and bank is not None and pv["ev_rsync_bank"] == bank
            if not was and now:
                ins = pv["ev_ins"] and pv["ev_ins_slot"] == i
                if not (ins or rs):
                    self.fail(f"t{t}: slot {i} became schedulable unannounced")
            if was and not now:
                pop = pv["ev_pop"] and pv["ev_pop_slot"] == i
                # a step into pending: announced by the step and the CAM's
                # per-entry drop flag (MC-043 timing round 1; was step+rsync)
                stp = (pv["ev_step"] and pv["ev_step_slot"] == i and pv["sch_drop"][i]
                       and s["sch_pend"][i])
                if not (pop or stp):
                    self.fail(f"t{t}: slot {i} left the schedulable set unannounced")
        if pv["ev_ins"]:
            i = pv["ev_ins_slot"]
            r = self.slots[i] if i < ne else None
            if r is None or pv["sch_valid"][i] or not s["sch_valid"][i]:
                self.fail(f"t{t}: ins of slot {i} is not a 0->1 candidacy")
            else:
                if pv["ev_ins_bank"] != r.bank:
                    self.fail(f"t{t}: ins bank {pv['ev_ins_bank']} != {r.bank}")
                for j in range(ne):
                    if (j != i and s["sch_valid"][j] and self.slots[j].bank == r.bank
                            and s["sch_older"][i][j]):
                        self.fail(f"t{t}: ins of slot {i} is not the youngest of bank {r.bank}")
        for k, n in (("ins", "ev_ins"), ("rsync", "ev_rsync"), ("pops", "ev_pop"),
                     ("steps", "ev_step")):
            self.stat[k] += int(pv[n])
        if pv["ev_step"] and s["sch_pend"][pv["ev_step_slot"]]:
            self.stat["step_pend"] += 1
        # the drop flag is exact: a commit's step leaves the record pending
        # exactly when the CAM flagged it
        if pv["commit_fire"] and pv["ev_step"]:
            i = pv["ev_step_slot"]
            if bool(pv["sch_drop"][i]) != bool(s["sch_pend"][i]):
                self.fail(f"t{t}: step of slot {i}: drop {pv['sch_drop'][i]} but pending "
                          f"after {s['sch_pend'][i]}")
        if pv["commit_fire"]:
            i = pv["commit_slot"]
            n = int(pv["ev_pop"]) + int(pv["ev_step"])
            if n != 1:
                self.fail(f"t{t}: commit of slot {i} gave pop {pv['ev_pop']} step {pv['ev_step']}")
            r = self.slots[i]
            if pv["ev_pop"] and (pv["ev_pop_slot"] != i or r.issued != r.left):
                self.fail(f"t{t}: pop of {pv['ev_pop_slot']} for commit of {i} issued {r.issued}/{r.left}")
            if pv["ev_step"] and (pv["ev_step_slot"] != i or r.issued == r.left):
                self.fail(f"t{t}: step of {pv['ev_step_slot']} for commit of {i}")
        elif pv["ev_pop"] or pv["ev_step"]:
            self.fail(f"t{t}: pop/step without a commit")

    def _check_head_records(self, pv, s, t):
        """HEAD_EXACT registers the post-edge state: the records now must be
        the oldest candidate of each bank in this cycle's vectors."""
        for b in range(self.nb):
            if pv["ev_rsync"] and pv["ev_rsync_bank"] == b:
                if s["hr_vld"][b]:
                    self.fail(f"t{t}: bank {b} head valid in its rsync cycle")
                continue
            cands = [i for i in range(self.ne)
                     if s["sch_valid"][i] and self.slots[i].bank == b]
            head = None
            for i in cands:
                if all(j == i or s["sch_older"][i][j] for j in cands):
                    head = i
            if bool(s["hr_vld"][b]) != (head is not None):
                self.fail(f"t{t}: bank {b} head vld {s['hr_vld'][b]}, model head {head}")
                continue
            if head is None:
                continue
            if s["hr_slot"][b] != head:
                self.fail(f"t{t}: bank {b} head slot {s['hr_slot'][b]} != {head}")
                continue
            hr = self.slots[head]
            # RECORD head records: the record's own later bursts count too
            bsr = (hr.left - hr.issued > 1) or any(j != head and self.slots[j] is not None
                      and self.slots[j].bank == b and self.slots[j].row == hr.row
                      and (s["sch_valid"][j] or s["sch_pend"][j])
                      and s["sch_older"][head][j] for j in range(self.ne))
            if bool(s["hr_bsr"][b]) != bsr:
                self.fail(f"t{t}: bank {b} head {head} behind_same_row {s['hr_bsr'][b]} != {bsr}")
            if bsr:
                self.stat["hr_bsr"] += 1
                if any(j != head and self.slots[j] is not None and self.slots[j].bank == b
                       and self.slots[j].row == hr.row and s["sch_pend"][j]
                       and s["sch_older"][head][j] for j in range(self.ne)):
                    self.stat["hr_bsr_pend"] += 1

    # ---- handshakes -------------------------------------------------------
    def _on_ins(self, s, t):
        if not self.ins_q:
            self.fail(f"t{t}: insert with nothing presented")
            return
        r = self.ins_q.popleft()
        got = {k: s[f"ins_{k}"] for k in r.fields()}
        if got != r.fields():
            self.fail(f"t{t}: insert pins {got} != record {r.fields()}")
        if not s["ev_alloc"]:
            self.fail(f"t{t}: insert without an alloc event")
            return
        i = s["ev_alloc_slot"]
        if i >= self.ne or self.slots[i] is not None:
            self.fail(f"t{t}: alloc into slot {i}, not free")
            return
        r.slot, r.age = i, self.age
        self.age += 1
        self.slots[i] = r
        self.fill_q.append(r)

    def _on_wd(self, s, t):
        while self.fill_q and self.fill_q[0].w_got == len(self.fill_q[0].beats):
            self.fill_q.popleft()
        if not self.fill_q:
            self.fail(f"t{t}: W beat taken with no inserted record owing one")
            return
        r = self.fill_q[0]
        exp = r.beats[r.w_got]
        if (s["wd_data"], s["wd_strb"]) != exp:
            self.fail(f"t{t}: W pins {s['wd_data']:#x}/{s['wd_strb']:#x} != stream {exp}")
        r.w_got += 1
        while self.fill_q and self.fill_q[0].w_got == len(self.fill_q[0].beats):
            self.fill_q.popleft()

    def _on_commit(self, s, t):
        i = s["commit_slot"]
        r = self.slots[i]
        if r is None or not s["sch_valid"][i]:
            self.fail(f"t{t}: commit of slot {i} that is not schedulable (test bug)")
            return
        self.drain_q.append((r, r.issued))
        r.issued += 1
        if r.issued == r.left:
            self.free_q.append(r)
        self.stat["commits"] += 1

    def _on_free(self, s, t):
        # the CAM frees a record at the fetch of its last burst; fetches run
        # in commit order, so the freed record is the oldest whose last burst
        # has been committed and that is still allocated
        if not self.free_q:
            self.fail(f"t{t}: free on bank {s['ev_free_bank']} with no fully issued record")
            return
        r = self.free_q.popleft()
        if r.bank != s["ev_free_bank"]:
            self.fail(f"t{t}: free bank {s['ev_free_bank']} != slot {r.slot}'s bank {r.bank}")
        self.slots[r.slot] = None

    def _on_cm(self, s, t):
        if not self.drain_q:
            self.fail(f"t{t}: drain beat with nothing committed")
            return
        r, k = self.drain_q[0]
        exp = r.bursts[k][self.drain_beat]
        got = (s["cm_data"], s["cm_strb"])
        last = self.drain_beat == len(r.bursts[k]) - 1
        if got != exp or bool(s["cm_last"]) != last:
            self.fail(f"t{t}: drain rec@slot{r.slot} burst {k} beat {self.drain_beat}: "
                      f"got {got[0]:#x}/{got[1]:#x}/{s['cm_last']} expected "
                      f"{exp[0]:#x}/{exp[1]:#x}/{int(last)}")
        self.stat["beats"] += 1
        self.stat["pads"] += int(exp[1] == 0)
        self.drain_beat += 1
        if last:
            self.drain_beat = 0
            self.drain_q.popleft()
            r.drained += 1
            self.stat["bs"] += 1

    def _on_b(self, s, t):
        if not self.aw_q:
            self.fail(f"t{t}: B with no AW owing one")
            return
        aw = self.aw_q.popleft()
        if s["b_id"] != aw.id or s["b_nrec"] != len(aw.recs):
            self.fail(f"t{t}: B id {s['b_id']} nrec {s['b_nrec']}, expected AW {aw.idx} "
                      f"id {aw.id} nrec {len(aw.recs)}")
        undrained = [r for r in aw.recs if r.drained != r.left]
        if undrained:
            self.fail(f"t{t}: B of AW {aw.idx} before {len(undrained)} of its records drained")
        self.stat["b"] += 1

    def done(self) -> bool:
        return not self.aw_q and not self.ins_q and not self.drain_q and not self.free_q
