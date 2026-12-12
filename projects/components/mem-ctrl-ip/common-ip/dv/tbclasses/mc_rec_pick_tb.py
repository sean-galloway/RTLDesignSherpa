# SPDX-License-Identifier: MIT
# SPDX-FileCopyrightText: 2026 sean galloway
"""
Testbench class for the record lock (memory-controllers MC-043 package 4):
drives mc_rec_pick_tb_top (record CAMs + exact head records + mc_cmd_arb_bank
REC_LOCK + the real bank / global timers) and keeps a cycle log of every
column fire with the record it came from.

One driver coroutine owns every input pin. Each cycle, after the falling edge
plus a settle delay, it samples what fires at the NEXT rising edge (the
column issue / commit, the command, the handshakes), logs it, checks the
always-on invariants, then presents the next inputs:

* AP: a column whose record has bursts after it (left > 1 at the fire)
  never carries auto-precharge (mc_record_store.md section 10 item 9).
* Same-id gate: a read column only from a record whose gate is open
  (sch_col_ok at the fire).

Records are identified as (dir, slot, generation): a slot's generation steps
when it goes live; the insert queue's tag is bound to the slot that goes
live in the cycle after its handshake.
"""
import os
import sys
from collections import deque

import cocotb
from cocotb.clock import Clock
from cocotb.triggers import FallingEdge, RisingEdge, Timer

from TBClasses.shared.tbbase import TBBase

ROW_WIDTH, LW, BEATS = 14, 9, 2
OP_RDA, OP_WRA = 0x03, 0x05


def _f(vec, idx, width):
    return (int(vec) >> (idx * width)) & ((1 << width) - 1)


class Rec:
    """One record the test inserts (a tag the fire log refers back to)."""

    def __init__(self, tag, d, bank, row, left, rid=0, col=0):
        self.tag, self.d, self.bank, self.row = tag, d, bank, row
        self.left, self.id, self.col = left, rid, col
        self.slot = None
        self.fires = []          # cycles of its column fires
        self.ins_cycle = None

    @property
    def pair(self):
        return 2 * self.bank + self.d

    @property
    def done(self):
        return len(self.fires) >= self.left


class McRecPickTB(TBBase):
    """mc_rec_pick_tb_top driver, fire log and invariant checks."""

    TIMING = dict(t_rcd=2, t_rp=2, t_ras=4, t_rc=6, t_wr=3, t_rtp=2,
                  t_faw=8, t_rrd=1, t_wtr=3, t_rtw=4, t_ccd=1)

    def __init__(self, dut):
        super().__init__(dut)
        self.dut = dut
        self.nb = int(os.environ.get("NUM_BANKS", "8"))
        self.n = int(os.environ.get("NUM_ENTRIES", "16"))
        self.bkw = max(1, (self.nb - 1).bit_length())
        self.cyc = 0
        self.q = {0: deque(), 1: deque()}      # records waiting to be inserted
        self.live = {0: {}, 1: {}}             # slot -> Rec
        self.pending_bind = {0: None, 1: None}
        self.w_owed = 0
        self.log = []                          # (cycle, dir, pair, tag, left_at_fire, ap)
        self.pins = {}                         # pins the test sets (held until changed)
        self.lk = []                           # (cycle, lk_vld, lk_pair)
        self.col_req = []                      # per cycle: registered column requests (bits)
        self.cmds = []                         # (cycle, op, bank) of every main-lane command
        self.on_cycle = None                   # optional per-cycle hook(tb)
        self.records = []

    # ---- the three mandatory methods -----------------------------------
    async def setup_clocks_and_reset(self):
        cocotb.start_soon(Clock(self.dut.clk, 10, unit="ns").start())
        for s in ("ar_valid", "ar_bank", "ar_row", "ar_col", "ar_id", "ar_left",
                  "aw_valid", "aw_bank", "aw_row", "aw_col", "aw_id", "aw_left", "wd_valid",
                  "age_thresh", "dir_batch_max", "ap_mode_en", "ap_close", "refresh_req",
                  "refresh_drain", "maint_req", "rd_blk", "wr_blk", "blk_act", "blk_chg"):
            getattr(self.dut, s).value = 0
        for s in ("iss_ready", "cm_ready", "cmd_ready", "dual_issue_en"):
            getattr(self.dut, s).value = 1
        for k, v in self.TIMING.items():
            getattr(self.dut, k).value = v
        await self.assert_reset()
        for _ in range(5):
            await RisingEdge(self.dut.clk)
        await self.deassert_reset()
        await RisingEdge(self.dut.clk)
        cocotb.start_soon(self._driver())

    async def assert_reset(self):
        self.dut.rst_n.value = 0

    async def deassert_reset(self):
        self.dut.rst_n.value = 1

    # ---- stimulus API ----------------------------------------------------
    def add(self, rec):
        self.q[rec.d].append(rec)
        self.records.append(rec)
        return rec

    def set(self, **pins):
        for k, v in pins.items():
            self.pins[k] = v

    async def cycles(self, k):
        for _ in range(k):
            await RisingEdge(self.dut.clk)

    async def until(self, pred, limit=4000, what="condition"):
        for _ in range(limit):
            if pred():
                return
            await RisingEdge(self.dut.clk)
        raise AssertionError(f"timeout after {limit} cycles waiting for {what}")

    def all_done(self):
        return all(r.done for r in self.records) and not self.q[0] and not self.q[1]

    # ---- the driver --------------------------------------------------------
    def _live_mask(self, d):
        if d == 0:
            return int(self.dut.rd_valid.value)
        return int(self.dut.wr_valid.value) | int(self.dut.wr_pend.value)

    async def _driver(self):
        dut = self.dut
        prev_live = {0: 0, 1: 0}
        while True:
            await FallingEdge(dut.clk)
            # bind a record inserted at the last edge to the slot that went live
            for d in (0, 1):
                lv = self._live_mask(d)
                newly = lv & ~prev_live[d]
                rec = self.pending_bind[d]
                if rec is not None:
                    assert newly, f"cyc {self.cyc}: inserted {rec.tag} but no slot went live"
                    slot = (newly & -newly).bit_length() - 1
                    rec.slot = slot
                    self.live[d][slot] = rec
                    self.pending_bind[d] = None
                prev_live[d] = lv
            # present this cycle's inputs
            for k, v in self.pins.items():
                getattr(dut, k).value = v
            for d, p in ((0, "ar_"), (1, "aw_")):
                if self.q[d]:
                    r = self.q[d][0]
                    getattr(dut, p + "valid").value = 1
                    getattr(dut, p + "bank").value = r.bank
                    getattr(dut, p + "row").value = r.row
                    getattr(dut, p + "col").value = r.col
                    getattr(dut, p + "id").value = r.id
                    getattr(dut, p + "left").value = r.left
                else:
                    getattr(dut, p + "valid").value = 0
            dut.wd_valid.value = int(self.w_owed > 0)
            if self.on_cycle is not None:
                self.on_cycle(self)
            await Timer(1, "ns")
            self._sample()
            self.cyc += 1

    def _sample(self):
        dut = self.dut
        # handshakes taken at the coming edge
        for d, p in ((0, "ar_"), (1, "aw_")):
            if int(getattr(dut, p + "valid").value) and int(getattr(dut, p + "ready").value):
                r = self.q[d].popleft()
                r.ins_cycle = self.cyc
                self.pending_bind[d] = r
                if d == 1:
                    self.w_owed += r.left * BEATS
        if int(dut.wd_valid.value) and int(dut.wd_ready.value):
            self.w_owed -= 1
        # column fires
        ap = int(dut.cmd_ap.value)
        for d, fire, slot, left_v in ((0, "rd_fire", "rd_fire_slot", "rd_left"),
                                      (1, "wr_fire", "wr_fire_slot", "wr_left")):
            if not int(getattr(dut, fire).value):
                continue
            s = int(getattr(dut, slot).value)
            left = _f(getattr(dut, left_v).value, s, LW)
            rec = self.live[d].get(s)
            assert rec is not None, f"cyc {self.cyc}: dir {d} fire of unknown slot {s}"
            rec.fires.append(self.cyc)
            if left > 1:
                assert not ap, (f"cyc {self.cyc}: AP on {rec.tag} with {left} bursts left "
                                f"(burst {len(rec.fires)} of {rec.left})")
            if d == 0:
                assert (int(dut.rd_colok.value) >> s) & 1, (
                    f"cyc {self.cyc}: read column of {rec.tag} through a closed same-id gate")
            self.log.append((self.cyc, d, rec.pair, rec.tag, left, ap))
            if left == 1:
                del self.live[d][s]
        self.lk.append((self.cyc, int(self.dut.lk_vld.value), int(self.dut.lk_pair.value)))
        if int(dut.cmd_valid.value) and int(dut.cmd_ready.value):
            self.cmds.append((self.cyc, int(dut.cmd_op.value), int(dut.cmd_bank.value)))
        self.col_req.append(int(self.dut.pair_col_req.value))

    # ---- analysis -----------------------------------------------------------
    def column_tags(self):
        return [e[3] for e in self.log]

    def runs(self, tags=None):
        seq = self.column_tags() if tags is None else tags
        out = []
        for t in seq:
            if out and out[-1][0] == t:
                out[-1][1] += 1
            else:
                out.append([t, 1])
        return out
