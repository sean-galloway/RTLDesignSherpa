# SPDX-License-Identifier: MIT
# SPDX-FileCopyrightText: 2026 sean galloway
"""basalt_top write re-block probe (basalt ISSUE-001; MAS 2.2, the write claim).

A write sent back to WAIT holds a claim until its next verdict: while it
holds it, no read-table lookup may reserve a way in its set (G2), and once
its wait clears the write takes the next pick (G1). Without the claim, reads
to the same set can keep winning the lookup race and send the write back to
WAIT again, without bound (the formal cover cp_ws_relost).

The random transparency test never builds this case, and neither does the
board rig (it writes and reads in separate phases). This probe builds it on
purpose, in a 2-way cache with a slow memory, so the set's ways stay reserved
by fills in flight:

  per trial, in one set S: RB_READERS readers each issue RB_READS read misses
  to fresh lines of S, back to back; after a delay that the trials sweep, one
  whole-line allocating write to another fresh line of S. Both ways of S are
  reserved by fills, so the write is told WAIT (no way); the readers' queued
  misses race it for each way a fill frees.

Each cycle the probe reads the lookup's verdict (u_ctrl: r_lk_c, r_lk_kind,
w_act, r_lk_line) and counts, per write:

  rounds   the write's WAIT verdicts
  relost   read ALLOC verdicts in the write's set while the write waits
           (between a WAIT verdict of the write and its next verdict)

With the claim, relost is 0 on every write (the sim form of ab_claim_set)
and rounds stays within RB_MAX_ROUNDS. Without it (before efca479a7) the
same traffic re-blocks the write; the test was checked against that RTL.

The end-point trials (run_ep) build the second race: a Device read walks a
range in the read slot, a write to a line of that range waits on the slot,
and Device reads to other lines from more readers race the write for the
slot when it frees. Every cycle of every trial the probe also checks the
sticky wake: a slot whose wait has cleared (u_ctrl.w_wsq_cand with
r_ws_wt) stays a pick candidate until its next lookup starts (woke_lost 0).
Without the sticky wake (efca479a7 alone) a new owner can take the freed bit
first and leave the slot waiting again.
Data is checked by the shadow as in the transparency test, and every touched
line is read back at the end.
"""
import cocotb
from cocotb.triggers import RisingEdge

from .basalt_top_tb import BasaltTopTB, LINE, INCR, CACHE_WB

K_RT, K_WS = 0, 1
A_WAIT, A_ALLOC = 1, 3

RB_READERS = (2, 3)        # readers per trial, one pass each
RB_READS = 4               # read misses per reader per trial
RB_DELAYS = range(0, 48, 3)  # the write's launch delay after the readers', cycles
# The claim bounds the write's WAIT rounds (MAS 2.2): the first wait (no
# way), then at most an owner or reservation already in place and one victim
# round. One writer, so no wait on an older write slot; whole-line writes
# whose beats arrive before the no-way verdict, so no DEFER after it.
RB_MAX_ROUNDS = 3
# the end-point trials: the other readers' start delay sweep, readers, reads each
RB_EP_DELAYS = range(0, 64)   # one cycle at a time across the slot's release
RB_EP_OTHERS = 1
RB_EP_READS = 1


class BasaltReblockTB(BasaltTopTB):

    def __init__(self, dut):
        super().__init__(dut)
        self.sets = self.cache_kb * 1024 // (LINE * self.ways)
        self.w_set = None          # the set of the write in flight
        self.w_waiting = False
        self.rounds = 0
        self.relost = 0
        self.results = []          # (readers, delay, set, rounds, relost, aw_b)
        self.woken = 0             # write slots whose wait cleared before a lookup
        self.woke_lost = 0         # of those, back to waiting before the lookup
        self.rt_woken = 0          # read-table entries likewise (basalt_rtab r_wt / elig)
        self.rt_woke_lost = 0

    async def setup_clocks_and_reset(self):
        await super().setup_clocks_and_reset()
        cocotb.start_soon(self._probe())

    async def _probe(self):
        c = self.dut.u_ctrl
        rt = self.dut.u_rtab
        nws = len(c.r_ws_wt.value)
        nrt = len(rt.r_wt.value)
        seen = 0
        rt_seen = 0
        while True:
            await RisingEdge(self.dut.aclk)
            # the sticky wake, every slot: once a waiting slot is a candidate
            # it stays one until its own lookup starts
            wt, cand = int(c.r_ws_wt.value), int(c.w_wsq_cand.value)
            own = 0
            if int(c.r_lk_b.value) or int(c.r_lk_c.value):
                if int(c.r_lk_kind.value) == K_WS:
                    own = 1 << int(c.r_lk_ws.value)
            lost = seen & wt & ~cand & ~own & ((1 << nws) - 1)
            if lost:
                self.woke_lost += bin(lost).count('1')
                self.log.warning(f"cycle {self.now}: write slot mask {lost:b} woke, "
                                 f"then waits again before its lookup")
            new = wt & cand & ~own & ~seen
            self.woken += bin(new).count('1')
            seen = (seen | (wt & cand)) & wt & ~own & ~lost
            # the same for read-table entries: an entry offered after a wait
            # stays offered until its lookup starts
            rwt, relig = int(rt.r_wt.value), int(self.dut.elig.value)
            rown = 0
            if int(c.r_lk_b.value) or int(c.r_lk_c.value):
                if int(c.r_lk_kind.value) == K_RT:
                    rown = 1 << int(c.r_lk_e.value)
            rlost = rt_seen & rwt & ~relig & ~rown & ((1 << nrt) - 1)
            if rlost:
                self.rt_woke_lost += bin(rlost).count('1')
                self.log.warning(f"cycle {self.now}: read entry mask {rlost:b} woke, "
                                 f"then waits again before its lookup")
            self.rt_woken += bin(rwt & relig & ~rown & ~rt_seen).count('1')
            rt_seen = (rt_seen | (rwt & relig)) & rwt & ~rown & ~rlost
            if self.w_set is None or not int(c.r_lk_c.value):
                continue
            kind, act = int(c.r_lk_kind.value), int(c.w_act.value)
            if kind == K_WS:
                if act == A_WAIT:
                    self.rounds += 1
                self.w_waiting = act == A_WAIT
            elif (kind == K_RT and act == A_ALLOC and self.w_waiting
                  and (int(c.r_lk_line.value) % self.sets) == self.w_set):
                self.relost += 1
                self.log.warning(f"cycle {self.now}: read ALLOC in set {self.w_set} "
                                 f"while its write waits (round {self.rounds})")

    def _line(self, s: int, tag: int) -> int:
        return (s + tag * self.sets) * LINE

    async def _trial(self, readers: int, delay: int, s: int, tag0: int) -> int:
        shape = lambda a: ('line', a, 7, 3, INCR, CACHE_WB)  # noqa: E731

        async def reader(q):
            for k in range(RB_READS):
                await self._read(1 + q, shape=shape(self._line(s, tag0 + q * RB_READS + k)))

        async def writer():
            await self.wait_clocks('aclk', delay)
            self.w_set, self.w_waiting, self.rounds, self.relost = s, False, 0, 0
            t0 = self.now
            await self._write(0, shape=shape(self._line(s, tag0 + readers * RB_READS)), strb=0xFF)
            self.results.append((readers, delay, s, self.rounds, self.relost, self.now - t0))
            self.w_set = None

        tasks = [cocotb.start_soon(reader(q)) for q in range(readers)]
        tasks.append(cocotb.start_soon(writer()))
        for t in tasks:
            await t
        await self.wait_clocks('aclk', 60)
        return tag0 + readers * RB_READS + 1

    async def run_ep(self) -> bool:
        """End-point trials: a write waits on the read slot while Device
        reads elsewhere race it for the slot."""
        while not int(self.dut.u_ctrl.r_init_done.value):
            await RisingEdge(self.dut.aclk)
        sets = self.sets
        tag = 0
        for delay in RB_EP_DELAYS:
            base = (3 + tag) * sets * LINE          # a fresh 2-line Device range
            others = [(3 + tag + 1 + k) * sets * LINE + 8 * LINE for k in range(RB_EP_OTHERS)]
            tag += 1 + RB_EP_OTHERS

            async def walker(base=base):
                await self._read(1, shape=('dev', base, 15, 3, INCR, 0x0))

            async def other(k, base=base, delay=delay, others=others):
                await self.wait_clocks('aclk', delay)
                for j in range(RB_EP_READS):
                    await self._read(2 + k, shape=('dev', others[k] + j * LINE, 7, 3, INCR, 0x0))

            async def writer(base=base, delay=delay):
                await self.wait_clocks('aclk', 2)
                self.w_set, self.w_waiting, self.rounds, self.relost = base // LINE % sets, False, 0, 0
                t0 = self.now
                await self._write(0, shape=('line', base, 7, 3, INCR, CACHE_WB), strb=0xFF)
                self.results.append(('ep', delay, self.w_set, self.rounds, self.relost,
                                     self.now - t0))
                self.w_set = None

            tasks = [cocotb.start_soon(walker()), cocotb.start_soon(writer())]
            tasks += [cocotb.start_soon(other(k)) for k in range(RB_EP_OTHERS)]
            for t in tasks:
                await t
            await self.wait_clocks('aclk', 60)
        await self._readback()
        return not self.errors and self.mismatches == 0

    async def run(self) -> bool:
        while not int(self.dut.u_ctrl.r_init_done.value):
            await RisingEdge(self.dut.aclk)
        tags = [0] * self.sets
        n = 0
        for readers in RB_READERS:
            for delay in RB_DELAYS:
                s = (5 + 7 * n) % self.sets
                tags[s] = await self._trial(readers, delay, s, tags[s])
                n += 1
        await self._readback()
        return not self.errors and self.mismatches == 0
