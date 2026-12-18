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
The walk trials (run_walk) build the third race: an end-point (Device)
write walks two dirty lines while readers' misses evict dirty lines of other
sets, so the victim entries stay taken. A walk step that finds a dirty line
with no free entry is told WAIT on the victim entries; with the walking
write's victim claim (ISSUE-001, W_WALK) no read may take a victim entry
until the walk's next verdict. Per walk the probe counts

  vrounds  the walk's WAIT verdicts for a free victim entry (w_why_vic)
  vlost    read verdicts that take a victim entry (ALLOC with a dirty
           victim, or TAKE_EP) while the walk waits for one

vlost is 0 with the claim. Without it (before the W_WALK claim) reads take
the freed entries ahead of the walk; the test was checked against that RTL.
The G1 trials (run_g1) build the fourth race: two line reads reserve both
ways of a set, an end-point write walks a line one of them fills (it waits on
that MSHR, holding no claim), and a younger whole-line write to the set
waits on both MSHRs, holding one. When the first fill ends both wake in the
same cycle. Every cycle the probe checks each write pick:

  g1pass   write picks that went to a slot younger than a walking candidate
  g1walk   G1 picks (a claim forced the write kind) that took an unclaimed
           walking slot

g1pass is 0 when the slot G1 takes is the oldest claimed or walking
candidate (ISSUE-001, W_WALK). Before that change G1 took the oldest claimed
one and the younger write won the pick in every trial; the test was checked
against that RTL.
Data is checked by the shadow as in the transparency test, and every touched
line is read back at the end.
"""
import cocotb
from cocotb.triggers import RisingEdge

from .basalt_top_tb import BasaltTopTB, LINE, INCR, CACHE_WB

K_RT, K_WS, K_RS = 0, 1, 2
A_WAIT, A_ALLOC, A_TAKE_EP = 1, 3, 5
W_WALK = 2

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
# the walk trials: the walk's launch delay sweep, the sets the readers evict
# dirty lines from, readers, and the bound on the walk's victim waits per
# dirty line (the first, and one more for a lookup already in flight)
RB_WALK_DELAYS = range(0, 40, 2)
RB_WALK_PSETS = 6
RB_WALK_READERS = 3
RB_WALK_LINES = 2
RB_WALK_MAX_VROUNDS = 2 * RB_WALK_LINES
RB_G1_DELAYS = range(0, 32)   # the walk's start across the fills' verdicts
RB_RSTURN_DELAYS = range(0, 64)  # the Device read's start (8) x the writes' (8); two sets in turn keep the lines inside the span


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
        self.walking = False       # a walk trial's write is in flight
        self.rs_walking = False    # the walk is the read slot's (a Device read)
        self.w_vwait = False       # the walk waits for a free victim entry
        self.vrounds = 0
        self.vlost = 0
        self.walks = []            # (delay, vrounds, vlost, aw_b)
        self.yv = {}               # younger-write verdicts while the walk waits, by action
        self.g1pass = 0            # write picks that passed over an older walking candidate
        self.g1walk = 0            # G1 picks that took an unclaimed walking slot
        self.rs_turn = 0           # picks on the read slot's turn with it a candidate
        self.rs_turn_lost = 0      # of those, picks that went to a claimed write slot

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
            # G1 and walks (ISSUE-001, W_WALK): a write pick never passes
            # over an older walking candidate for a younger slot's claim
            if int(c.w_pick.value) and int(c.w_pick_kind.value) == K_WS:
                cand, wp = int(c.w_wsq_cand.value), int(c.w_wp.value)
                wb, qp = int(c.r_wb.value), int(c.w_ws_q.value)
                walk = [int(c.r_ws_st[q].value) == W_WALK for q in range(nws)]
                if any((cand >> q) & 1 and walk[q] and (q - wb) % nws < (qp - wb) % nws
                       for q in range(nws)):
                    self.g1pass += 1
                    self.log.warning(f"cycle {self.now}: write slot {qp} picked over an "
                                     f"older walking candidate (claims {wp:b})")
                if int(c.w_ws_pri.value) and walk[qp] and not (wp >> qp) & 1:
                    self.g1walk += 1
            # the read slot keeps its turn (ISSUE-001): a claimed write's
            # priority does not take the pick from a candidate read slot
            # whose turn it is
            if int(c.w_pick.value) and int(c.w_rs_cand.value) and int(c.r_lk_turn.value) == K_RS:
                self.rs_turn += 1
                if int(c.w_pick_kind.value) != K_RS:
                    self.rs_turn_lost += 1
                    self.log.warning(f"cycle {self.now}: the read slot's turn went to a "
                                     f"claimed write slot")
            if self.walking and int(c.r_lk_c.value):
                kind, act = int(c.r_lk_kind.value), int(c.w_act.value)
                walk_lk = (kind == K_RS) if self.rs_walking else \
                    (kind == K_WS and int(c.w_lk_ws_walk.value))
                if walk_lk:
                    self.w_vwait = act == A_WAIT and bool(int(c.w_why_vic.value))
                    self.vrounds += int(self.w_vwait)
                elif kind == K_WS and self.w_vwait:
                    self.yv[act] = self.yv.get(act, 0) + 1
                if kind in (K_RT, K_WS) and not (kind == K_WS and int(c.w_lk_ws_walk.value)
                                                 and not self.rs_walking) \
                        and self.w_vwait and (
                        (act == A_ALLOC and int(c.w_vdirty.value)) or act == A_TAKE_EP):
                    self.vlost += 1
                    who = "a read" if kind == K_RT else "a younger write"
                    self.log.warning(f"cycle {self.now}: {who} takes a victim entry while "
                                     f"the walk waits for one (round {self.vrounds})")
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

    async def run_walk(self, racer: str = 'read', walker_kind: str = 'write') -> bool:
        """Walk trials: an end-point write (walker_kind 'write') or an
        end-point read (walker_kind 'read': the read slot's walk) walks
        dirty lines while reads (racer 'read') or younger writes (racer
        'write') evicting dirty lines race it for the victim entries."""
        while not int(self.dut.u_ctrl.r_init_done.value):
            await RisingEdge(self.dut.aclk)
        shape = lambda a: ('line', a, 7, 3, INCR, CACHE_WB)  # noqa: E731
        psets = [2 * RB_WALK_LINES + k for k in range(RB_WALK_PSETS)]
        tag = 1
        for delay in (RB_WALK_DELAYS if racer == 'read' else range(0, 60)):
            # the walk's range: RB_WALK_LINES consecutive lines, made dirty
            base = self._line(0, tag)
            for i in range(RB_WALK_LINES):
                await self._write(0, shape=shape(base + i * LINE), strb=0xFF)
            # both ways of every pressure set dirty, then fresh misses there
            for s in psets:
                for w in range(self.ways):
                    await self._write(0, shape=shape(self._line(s, tag + w)), strb=0xFF)
            fresh = tag + self.ways
            tag += 2 * self.ways

            async def reader(q, fresh=fresh):
                for k, s in enumerate(psets):
                    if k % RB_WALK_READERS == q:
                        for w in range(self.ways):
                            if racer == 'write':
                                # a random gap moves each write's lookup across
                                # the victim entry's release
                                await self.wait_clocks('aclk', self.rng.randrange(0, 8))
                                await self._write(2 + q, shape=shape(self._line(s, fresh + w)),
                                                  strb=0xFF)
                            else:
                                await self._read(1 + q, shape=shape(self._line(s, fresh + w)))

            async def walker(base=base, delay=delay):
                await self.wait_clocks('aclk', delay)
                self.walking, self.w_vwait, self.vrounds, self.vlost = True, False, 0, 0
                self.rs_walking = walker_kind == 'read'
                t0 = self.now
                dev = ('dev', base, 8 * RB_WALK_LINES - 1, 3, INCR, 0x0)
                if self.rs_walking:
                    await self._read(0, shape=dev)
                else:
                    await self._write(1, shape=dev, strb=0xFF)
                self.walks.append((delay, self.vrounds, self.vlost, self.now - t0))
                self.walking = self.rs_walking = False

            tasks = [cocotb.start_soon(reader(q)) for q in range(RB_WALK_READERS)]
            tasks.append(cocotb.start_soon(walker()))
            for t in tasks:
                await t
            await self.wait_clocks('aclk', 60)
        await self._readback()
        return not self.errors and self.mismatches == 0

    async def run_g1(self) -> bool:
        """G1 trials (ISSUE-001, W_WALK): two line reads fill set S, one of
        them a line an end-point write then walks: the walk waits on that
        MSHR and holds no claim. A younger whole-line write to a third line
        of S finds both ways reserved and waits on both MSHRs, holding a
        claim. When the first fill ends both wake in the same cycle; the
        walk must not be passed over for the younger write (g1pass)."""
        while not int(self.dut.u_ctrl.r_init_done.value):
            await RisingEdge(self.dut.aclk)
        shape = lambda a: ('line', a, 7, 3, INCR, CACHE_WB)  # noqa: E731
        s, tag = 2, 1
        for delay in RB_G1_DELAYS:
            a, b, y = self._line(s, tag), self._line(s, tag + 1), self._line(s, tag + 2)
            tag += 3

            async def fill_a(a=a):
                await self._read(1, shape=shape(a))

            async def fill_b(b=b):
                await self.wait_clocks('aclk', 1)
                await self._read(2, shape=shape(b))

            # reads reach their lookup later than writes: the walk follows
            # the fills by delay (the sweep moves it across their verdicts).
            # The walk is 4 beats across a's end (2 lines, an end point), so
            # the younger write's beats, behind it on W, are all in by its
            # first verdict (else it defers and holds no claim)
            async def walker(a=a, delay=delay):
                await self.wait_clocks('aclk', 6 + delay)
                await self._write(1, shape=('dev', a + 40, 3, 3, INCR, 0x0), strb=0xFF)

            async def young(y=y, delay=delay):
                await self.wait_clocks('aclk', 7 + delay)
                await self._write(2, shape=shape(y), strb=0xFF)

            tasks = [cocotb.start_soon(t()) for t in (fill_a, fill_b, walker, young)]
            for t in tasks:
                await t
            await self.wait_clocks('aclk', 60)
        await self._readback()
        return not self.errors and self.mismatches == 0

    async def run_rsturn(self) -> bool:
        """Read-slot turn trials (ISSUE-001): two line reads fill set S
        (both ways reserved); a Device read of the first line takes the
        read slot and its walk waits on that MSHR; two younger whole-line
        writes to S find no way and wait on both MSHRs, holding claims.
        When the first fill ends all three wake: the first claimed write
        takes the pick, the turn passes to the read slot, and the second
        claimed write must not take it (rs_turn_lost)."""
        while not int(self.dut.u_ctrl.r_init_done.value):
            await RisingEdge(self.dut.aclk)
        shape = lambda a: ('line', a, 7, 3, INCR, CACHE_WB)  # noqa: E731
        tags = {3: 1, 9: 1}
        for delay in RB_RSTURN_DELAYS:
            s = 3 if delay % 2 == 0 else 9
            tag = tags[s]
            a, b = self._line(s, tag), self._line(s, tag + 1)
            y1, y2 = self._line(s, tag + 2), self._line(s, tag + 3)
            tags[s] = tag + 4

            async def fill_a(a=a):
                await self._read(1, shape=shape(a))

            async def fill_b(b=b):
                await self.wait_clocks('aclk', 1)
                await self._read(2, shape=shape(b))

            async def walker(a=a, delay=delay):
                await self.wait_clocks('aclk', 4 + delay % 8)
                await self._read(3, shape=('dev', a, 7, 3, INCR, 0x0))

            async def young(y, wid, gap, delay=delay):
                await self.wait_clocks('aclk', 2 + delay // 8 + gap)
                await self._write(wid, shape=shape(y), strb=0xFF)

            tasks = [cocotb.start_soon(fill_a()), cocotb.start_soon(fill_b()),
                     cocotb.start_soon(walker()), cocotb.start_soon(young(y1, 1, 0)),
                     cocotb.start_soon(young(y2, 2, 1))]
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
