# SPDX-License-Identifier: MIT
# SPDX-FileCopyrightText: 2026 sean galloway
"""Reference model of the record store's read side (memory-controllers MC-043,
common-ip/docs/mc_record_store.md sections 1, 4 and 6).

It models what mc_rec_rd_cam and mc_rec_rd_return owe their ports, from the
records alone, independently of how the RTL holds them:

  * the live record set, by CAM slot, with each record's next burst (k);
  * the same-id gate: a record is a column candidate only when no OLDER live
    record has its id (records are older by insert order);
  * a burst issue: the column it must name (col0 + k * stride), whether it is
    a STEP (the record stays) or the record's last burst (a pop), and the
    burst's beat window and RLAST;
  * the R stream per AXI id: every record of an id, in insert (AR) order,
    each burst's beats skip..keep, RLAST on the AR's last beat.

Data is a pure function of (record uid, burst, beat), so the DFI return model
and the R checker agree on it without sharing state.
"""
from collections import deque, defaultdict


def beat_data(uid, k, b, width=32):
    """The DRAM data of beat b of burst k of record uid."""
    x = (uid * 0x9E3779B1 + k * 0x85EBCA77 + b * 0xC2B2AE3D + 0x27D4EB2F) & 0xFFFFFFFF
    x ^= x >> 15
    x = (x * 0x2C1B3C6D) & 0xFFFFFFFF
    x ^= x >> 12
    return x & ((1 << width) - 1)


def burst_resp(uid, k):
    """DFI resp of a burst: mostly OKAY, now and then SLVERR."""
    return 2 if ((uid * 7 + k * 13) % 23) == 0 else 0


class Record:
    __slots__ = ("uid", "bank", "row", "col", "id", "qos", "left", "skip", "keep",
                 "rlast", "slot", "k", "seq")

    def __init__(self, uid, bank, row, col, rid, left, skip, keep, rlast, qos=0):
        assert left >= 1
        self.uid, self.bank, self.row, self.col = uid, bank, row, col
        self.id, self.qos, self.left = rid, qos, left
        self.skip, self.keep, self.rlast = skip, keep, rlast
        self.slot = None
        self.k = 0            # bursts issued
        self.seq = None       # insert order

    def window(self, k, bpb):
        lo = self.skip if k == 0 else 0
        hi = self.keep if k == self.left - 1 else bpb - 1
        return lo, hi

    def fields(self):
        return dict(bank=self.bank, row=self.row, col=self.col, id=self.id, qos=self.qos,
                    left=self.left, skip=self.skip, keep=self.keep, rlast=int(self.rlast))


class RecRdModel:
    def __init__(self, num_entries, bpb, stride, col_width, dw=32):
        self.n = num_entries
        self.bpb = bpb
        self.stride = stride
        self.colmask = (1 << col_width) - 1
        self.dw = dw
        self.slots = [None] * num_entries      # slot -> live Record
        self.seq = 0
        self.expect = defaultdict(deque)       # id -> (data, resp, last, uid) in AR order
        self.iss_expect = deque()              # (data, uid, k) of every kept beat in ISSUE order:
                                               # the return is a plain FIFO (MC-043 ruling 2026-12-10)
        self.ar_open = defaultdict(int)        # id -> ARs expected (RLAST count owed)
        self.rlast_seen = defaultdict(int)
        self.beats_out = 0
        self.bursts_issued = 0
        self.retired = 0
        # witnesses (each scenario must make them non-zero where it claims them)
        self.w_gated_ins = 0         # inserts behind a live same-id record
        self.w_gated_xbank = 0       # ... in a different bank
        self.w_id_pass = 0           # an R beat of an id while an older record of another id owes beats
        self.w_multi = 0             # records with more than one burst retired
        self.w_window = 0            # bursts with a non-full window
        self.w_long = 0              # records longer than the ring (set by the caller's depth)

    # ---- insert --------------------------------------------------------
    def insert(self, rec, slot):
        assert self.slots[slot] is None, f"insert into live slot {slot}"
        for o in self.live():
            if o.id == rec.id:
                self.w_gated_ins += 1
                if o.bank != rec.bank:
                    self.w_gated_xbank += 1
                break
        rec.slot = slot
        rec.seq = self.seq
        self.seq += 1
        self.slots[slot] = rec
        for k in range(rec.left):
            lo, hi = rec.window(k, self.bpb)
            if (lo, hi) != (0, self.bpb - 1):
                self.w_window += 1
            for b in range(lo, hi + 1):
                last = int(rec.rlast and k == rec.left - 1 and b == rec.keep)
                self.expect[rec.id].append((beat_data(rec.uid, k, b, self.dw),
                                            burst_resp(rec.uid, k), last, rec.uid, rec.seq))
        if rec.rlast:
            self.ar_open[rec.id] += 1

    def live(self):
        return [r for r in self.slots if r is not None]

    # ---- the gate ------------------------------------------------------
    def sid(self, slot):
        r = self.slots[slot]
        return any(o is not r and o.id == r.id and o.seq < r.seq for o in self.live())

    def vectors(self):
        """(valid, col_ok, sid, more) as bit vectors."""
        valid = col_ok = sid = more = 0
        for s, r in enumerate(self.slots):
            if r is None:
                continue
            valid |= 1 << s
            g = self.sid(s)
            sid |= int(g) << s
            col_ok |= int(not g) << s
            more |= int(r.left - r.k > 1) << s
        return valid, col_ok, sid, more

    # ---- issue ---------------------------------------------------------
    def issue(self, slot):
        """A burst of `slot` issued. Returns (record, k, is_last)."""
        r = self.slots[slot]
        assert r is not None, f"issue of dead slot {slot}"
        assert not self.sid(slot), (
            f"same-id order: slot {slot} (uid {r.uid}, id {r.id}) issued while an older "
            f"record of its id is live")
        k = r.k
        r.k += 1
        self.bursts_issued += 1
        lo, hi = r.window(k, self.bpb)
        for b in range(lo, hi + 1):
            self.iss_expect.append((beat_data(r.uid, k, b, self.dw), r.uid, k))
        last = r.k == r.left
        if last:
            self.slots[slot] = None
            self.retired += 1
            if r.left > 1:
                self.w_multi += 1
        return r, k, last

    def expected_col(self, r, k):
        return (r.col + k * self.stride) & self.colmask

    # ---- R -------------------------------------------------------------
    def r_beat(self, rid, data, resp, last):
        q = self.expect[rid]
        assert q, f"R beat for id {rid} with nothing owed (data {data:#x} last {last})"
        e_data, e_resp, e_last, uid, seq = q.popleft()
        assert self.iss_expect, f"R beat for id {rid} with no burst issued (data {data:#x})"
        i_data, i_uid, i_k = self.iss_expect.popleft()
        assert data == i_data, (
            f"R id {rid}: got data {data:#x}, the return FIFO owes {i_data:#x} "
            f"(uid {i_uid} burst {i_k}) next in issue order")
        assert (data, resp, last) == (e_data, e_resp, e_last), (
            f"R id {rid} beat of record uid {uid}: got data {data:#x} resp {resp} last {last}, "
            f"expected {e_data:#x} / {e_resp} / {e_last}")
        # an id passing: another id still owes a beat of an OLDER record
        for oid, oq in self.expect.items():
            if oid != rid and oq and oq[0][4] < seq:
                self.w_id_pass += 1
                break
        self.beats_out += 1
        if last:
            self.rlast_seen[rid] += 1
            assert self.rlast_seen[rid] <= self.ar_open[rid], f"extra RLAST on id {rid}"

    def drained(self):
        return all(not q for q in self.expect.values()) and not self.live()

    def owed(self):
        return sum(len(q) for q in self.expect.values())
