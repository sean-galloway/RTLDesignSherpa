# SPDX-License-Identifier: MIT
# SPDX-FileCopyrightText: 2026 sean galloway
"""basalt_top latency probe (basalt ISSUE-002; MAS Chapter 3.1).

One transaction at a time, the BFMs at zero delay (the 'fast' profile), so
every number is basalt's own path and repeats exactly. Each transaction is
timed at basalt's pins on the cycle edges where the handshakes happen:

- a write: AW handshake to B handshake at the slave port, with the last W
  handshake in between (so `B - WLAST` is what basalt adds after the data is
  in);
- a read: AR handshake to the last R handshake;
- a write basalt passes to memory: the same at the master port, which is
  memory's own AW-to-B (the no-L2 reference for the same burst).

The kinds, in order on a cold cache: a whole-line write that allocates, the
same line written again (a hit), a one-beat partial write to it (a partial
hit), a read of it (a read hit), a Device write elsewhere (passed through),
and a read of a cold line (a miss). Each kind runs on several lines; the
data is checked by the shadow as in the transparency test.

Then a stream (basalt ISSUE-005): STREAM_N whole-line writes to cold lines
from STREAM_Q writers at once, so up to STREAM_Q writes are outstanding;
the sample is the cycles from the first AW handshake to the last B
handshake. With one write slot each allocating write ran to its B before
the next AW was taken; with two, the next write's beats come in and its
lookup runs while the previous one copies.

Each sample is the cycle count between the two handshake edges. The test
compares every kind's value against the expectation in LATENCY (exact: the
profile has no randomness), so a change to a path shows up as a changed
number here before it shows up on a rig.

A read also records its path's stages (basalt TASK-005): AR to the
verdict, then for a hit the verdict to the first R, for a miss the fill AR
at the controller and at the pin, memory's first R beat and the first R
upstream; each is held to its count like the totals.

The dirty stream (run_dirty, basalt TASK-004) measures the steady rate of
allocating writes that each evict a dirty line, against a clean control
stream of the same shape, and logs the occupancy of the array write port,
the victim copy engine and the W channel over the steady window.
"""
import os
import cocotb
from cocotb.triggers import RisingEdge

from .basalt_top_tb import BasaltTopTB, LINE, INCR, CACHE_WB

# Cycles between handshake edges (MAS Chapter 3.1, the default parameters,
# the 'fast' profile: memory's BFM answers after response_delay 1).
#   aw_b    AW handshake to B handshake
#   wl_b    last W handshake to B handshake
#   ar_rl   AR handshake to the last R handshake
#   mem_aw_b  memory's own AW to B at the master port (pass-through only)
# Before ISSUE-002's early lookup a whole-line write hit took 21 / 13
# (lookup after WLAST, then the copy) and a one-beat partial hit 7 / 6.
# 2026-12-06 (basalt TASK-002 perf pass): a write's copy starts at its
# verdict when no dirty victim and no fence holds it, one cycle sooner on
# every write kind that copies (alloc 21 / 13, hit 13 / 5, partial 6 / 5
# before; the stream 183).
LATENCY = {
    'wr_line_alloc': {'aw_b': 20, 'wl_b': 12},
    'wr_line_hit':   {'aw_b': 12, 'wl_b': 4},
    'wr_part_hit':   {'aw_b': 5,  'wl_b': 4},
    'rd_line_hit':   {'ar_rl': 16, 'ar_r0': 9, 'ar_v': 4, 'v_r0': 5, 'ar_pk': 2},
    'wr_dev_pass':   {'aw_b': 21, 'wl_b': 13, 'mem_aw_b': 10},
    # the read path's stages (basalt TASK-005): ar_r0 AR to the first R;
    # ar_v AR to the verdict; v_r0 a hit's verdict to its first R; a miss's
    # v_far verdict to the fill AR at the controller, far_mar that AR to the
    # pin, mar_mr0 memory's own AR to first R, mr0_r0 memory's first R to
    # the first R upstream
    # TASK-005 (2026-12-08): a clean fill's AR leaves a cycle after its
    # verdict (v_far 3, ar_r0 14, ar_rl 21 before)
    'rd_line_miss':  {'ar_rl': 19, 'ar_r0': 12, 'ar_v': 4, 'v_far': 1, 'far_mar': 1,
                      'mar_mr0': 2, 'mr0_r0': 4, 'ar_pk': 2},
    # 16 allocating line writes, 4 writers: 351 with one write slot (each
    # write to its B before the next AW), 183 with two (ISSUE-005), 175 with
    # the copy starting at the verdict; 128 of it is the 16 x 8 W beats
    'wr_alloc_stream': {'aw_b_total': 175},
}
# basalt's own part of a read miss, AR to first R less memory's AR to first R
# (basalt TASK-006): 12 - 2 at the fast profile, and the same at any memory
# delay, which test_basalt_latency_read_sweep checks.
MISS_OWN = 10
# the speculative AR's head start over the fill AR (TASK-006): both go through
# the AR register and the master port's skid, so the head start is the
# verdict + 1 less the pick + 1: 2 cycles. (Step 1 projected 3: it counted
# the speculative AR at the pin a cycle after the pick, without the skid the
# fill AR's time includes; the sweep measured 2 at every memory delay.)
SPEC_HEAD = 2
# The stream by write slots (basalt TASK-003); every one-at-a-time kind above
# is the same at any slot count.
STREAM_BY_SLOTS = {2: 175, 3: 140, 4: 140}
STREAM_N = 16
STREAM_Q = 4

# The dirty stream (basalt TASK-004): DIRTY_SETS sets are first filled with
# WAYS dirty lines each (untimed), then DIRTY_N allocating whole-line writes
# to new lines in those sets, round robin, from DIRTY_Q writers: every one
# evicts a dirty line, so each costs a victim copy and a drain. Samples:
#   total      first AW to last B
#   per_line   x100, the steady rate: B[DIRTY_WARM] to the last B over the
#              writes between (the first writes fill an empty pipeline)
#   slot       mean AW-to-B of a write (one ID, so B is in AW order)
#   drain      mean memory AW-to-B of a drain
# Exact per (write slots, victim depth, memory delay): DIRTY_STREAM.
DIRTY_SETS = 4
DIRTY_N = 64
DIRTY_Q = 5
DIRTY_WARM = 16
DIRTY_STREAM = {
    (2, 2, 1): {'wr_clean_stream': {'per_line': 1045, 'slot': 20, 'total': 679},
               'wr_dirty_stream': {'drain': 10, 'per_line': 1289, 'slot': 25, 'total': 835}},
    (2, 4, 1): {'wr_clean_stream': {'per_line': 1045, 'slot': 20, 'total': 679},
               'wr_dirty_stream': {'drain': 10, 'per_line': 1094, 'slot': 21, 'total': 711}},
    (2, 8, 1): {'wr_clean_stream': {'per_line': 1045, 'slot': 20, 'total': 679},
               'wr_dirty_stream': {'drain': 10, 'per_line': 1094, 'slot': 21, 'total': 711}},
    (3, 2, 1): {'wr_clean_stream': {'per_line': 800, 'slot': 23, 'total': 524},
               'wr_dirty_stream': {'drain': 10, 'per_line': 1289, 'slot': 38, 'total': 835}},
    (3, 4, 1): {'wr_clean_stream': {'per_line': 800, 'slot': 23, 'total': 524},
               'wr_dirty_stream': {'drain': 10, 'per_line': 800, 'slot': 23, 'total': 525}},
    (3, 8, 1): {'wr_clean_stream': {'per_line': 800, 'slot': 23, 'total': 524},
               'wr_dirty_stream': {'drain': 10, 'per_line': 800, 'slot': 23, 'total': 525}},
    (4, 2, 1): {'wr_clean_stream': {'per_line': 800, 'slot': 31, 'total': 524},
               'wr_dirty_stream': {'drain': 10, 'per_line': 1289, 'slot': 50, 'total': 835}},
    (4, 4, 1): {'wr_clean_stream': {'per_line': 800, 'slot': 31, 'total': 524},
               'wr_dirty_stream': {'drain': 10, 'per_line': 800, 'slot': 31, 'total': 525}},
    (4, 8, 1): {'wr_clean_stream': {'per_line': 800, 'slot': 31, 'total': 524},
               'wr_dirty_stream': {'drain': 10, 'per_line': 800, 'slot': 31, 'total': 525}},
    (2, 2, 16): {'wr_clean_stream': {'per_line': 1045, 'slot': 20, 'total': 679},
                'wr_dirty_stream': {'drain': 25, 'per_line': 2023, 'slot': 40, 'total': 1300}},
    (2, 4, 16): {'wr_clean_stream': {'per_line': 1045, 'slot': 20, 'total': 679},
                'wr_dirty_stream': {'drain': 25, 'per_line': 1094, 'slot': 21, 'total': 711}},
    (2, 8, 16): {'wr_clean_stream': {'per_line': 1045, 'slot': 20, 'total': 679},
                'wr_dirty_stream': {'drain': 25, 'per_line': 1094, 'slot': 21, 'total': 711}},
    (3, 2, 16): {'wr_clean_stream': {'per_line': 800, 'slot': 23, 'total': 524},
                'wr_dirty_stream': {'drain': 25, 'per_line': 2023, 'slot': 59, 'total': 1300}},
    (3, 4, 16): {'wr_clean_stream': {'per_line': 800, 'slot': 23, 'total': 524},
                'wr_dirty_stream': {'drain': 25, 'per_line': 1011, 'slot': 30, 'total': 660}},
    (3, 8, 16): {'wr_clean_stream': {'per_line': 800, 'slot': 23, 'total': 524},
                'wr_dirty_stream': {'drain': 25, 'per_line': 800, 'slot': 23, 'total': 525}},
    (4, 2, 16): {'wr_clean_stream': {'per_line': 800, 'slot': 31, 'total': 524},
                'wr_dirty_stream': {'drain': 25, 'per_line': 2023, 'slot': 79, 'total': 1300}},
    (4, 4, 16): {'wr_clean_stream': {'per_line': 800, 'slot': 31, 'total': 524},
                'wr_dirty_stream': {'drain': 25, 'per_line': 1011, 'slot': 39, 'total': 660}},
    (4, 8, 16): {'wr_clean_stream': {'per_line': 800, 'slot': 31, 'total': 524},
                'wr_dirty_stream': {'drain': 25, 'per_line': 800, 'slot': 31, 'total': 525}},
}


# The read-victim probe (basalt TASK-007): read misses whose victim is clean
# (the set was filled by reads) against misses whose victim is dirty (filled
# by writes), so basalt's own victim-path cost on a read is measured apart
# from any DRAM row effect (the memory BFM has none). One probe read at a
# time (the read path's stages), then a stream of RV_N misses from
# TEST_RD_Q readers, one ID each (the board's counter rows), over RV_SETS sets, every miss evicting a
# filled line. Samples (stream): total first AR to last RLAST; per_line x100
# from RLAST[RV_WARM] to the last; ar_rl the mean AR-to-RLAST.
RV_SETS = 8
RV_N = 64
RV_WARM = 16
# Exact per memory delay (the probes) and per (readers, memory delay) (the
# streams); the rig's geometry: 3 write slots, victim depth 8.
_RV_PROBE = {'ar_pk': 2, 'ar_v': 4, 'far_mar': 1, 'mr0_r0': 4}
# TASK-007 step 2: a dirty victim no longer holds its fill's AR for the
# copy-out (11 cycles at every memory delay before: v_far 12, the serial
# streams 3200 / 4700 per line); it now costs what a clean one does. The one
# remaining gap is 4 readers at delay 16, where the copy engine is often busy
# with an earlier victim (its fill's AR waits for its own copy to start).
RV_PROBE = {
    d: {'rd_miss_clean_vic': dict(_RV_PROBE, ar_r0=11 + m, ar_rl=18 + m, mar_mr0=1 + m, v_far=1),
        'rd_miss_dirty_vic': dict(_RV_PROBE, ar_r0=11 + m, ar_rl=18 + m, mar_mr0=1 + m, v_far=1)}
    for d, m in ((1, 1), (16, 16))
}
RV_STREAM = {
    (1, 1): {'rd_clean_stream': {'ar_rl': 19, 'per_line': 2100, 'total': 1342},
             'rd_dirty_stream': {'ar_rl': 19, 'per_line': 2100, 'total': 1342}},
    (1, 16): {'rd_clean_stream': {'ar_rl': 34, 'per_line': 3600, 'total': 2302},
              'rd_dirty_stream': {'ar_rl': 34, 'per_line': 3600, 'total': 2302}},
    (4, 1): {'rd_clean_stream': {'ar_rl': 30, 'per_line': 800, 'total': 523},
             'rd_dirty_stream': {'ar_rl': 30, 'per_line': 800, 'total': 526}},
    (4, 16): {'rd_clean_stream': {'ar_rl': 35, 'per_line': 894, 'total': 598},
              'rd_dirty_stream': {'ar_rl': 36, 'per_line': 934, 'total': 625}},
}


class BasaltLatencyTB(BasaltTopTB):

    # depth: more probe lines / victim probes, each held to the same exact
    # cycle count (a path that only sometimes matches shows as lo != hi)
    LINES_BY_LEVEL = {'gate': 4, 'func': 8, 'full': 16}

    def __init__(self, dut):
        super().__init__(dut)
        self.level = os.environ.get('TEST_LEVEL', 'gate')
        self.lines_n = self.LINES_BY_LEVEL[self.level]
        self.rv_probes = self.LINES_BY_LEVEL[self.level]
        self.log.info("basalt latency depth %s: %d probe lines per kind",
                      self.level, self.lines_n)
        self.ev = {}           # name -> list of cycle numbers, in order
        self.samples = {}      # kind -> list of dicts

    async def setup_clocks_and_reset(self):
        await super().setup_clocks_and_reset()
        cocotb.start_soon(self._probe())

    async def _probe(self):
        d = self.dut
        pairs = {
            'aw': (d.s_axi_awvalid, d.s_axi_awready, None),
            'wl': (d.s_axi_wvalid, d.s_axi_wready, d.s_axi_wlast),
            'b': (d.s_axi_bvalid, d.s_axi_bready, None),
            'ar': (d.s_axi_arvalid, d.s_axi_arready, None),
            'rl': (d.s_axi_rvalid, d.s_axi_rready, d.s_axi_rlast),
            'm_aw': (d.m_axi_awvalid, d.m_axi_awready, None),
            'm_b': (d.m_axi_bvalid, d.m_axi_bready, None),
            # the read path's stages (basalt TASK-005): any R beat at the
            # slave, the verdict, the fill AR at the controller's skid and at
            # the pin, any memory R beat
            'r': (d.s_axi_rvalid, d.s_axi_rready, None),
            'v_hit': (d.ev_rd_hit, None, None),
            'v_miss': (d.ev_rd_miss, None, None),
            'f_ar': (d.f_arvalid, d.f_arready, None),
            'm_ar': (d.m_axi_arvalid, d.m_axi_arready, None),
            'm_r': (d.m_axi_rvalid, d.m_axi_rready, None),
            # the lookup's pick (basalt TASK-006): the earliest cycle the
            # line address is known, where a speculative memory AR could leave
            'pick': (d.u_ctrl.w_pick, None, None),
        }
        # engine occupancy (the dirty stream's bound): the array write port,
        # the victim copy engine's captures, the W channel
        busy = {
            'u_wp': (d.da_wr_en, None, None),
            'u_vc': (d.u_victim.r_ce_cap, None, None),
            'u_w': (d.s_axi_wvalid, d.s_axi_wready, None),
        }
        for k in list(pairs) + list(busy):
            self.ev[k] = []
        while True:
            await RisingEdge(d.aclk)
            for k, (v, r, q) in list(pairs.items()) + list(busy.items()):
                if int(v.value) and (r is None or int(r.value)) and (q is None or int(q.value)):
                    self.ev[k].append(self.now)

    def _mark(self):
        return {k: len(v) for k, v in self.ev.items()}

    def _since(self, mark, k):
        return self.ev[k][mark[k]:]

    def _record(self, kind, mark, write, mem=False):
        s = {}
        if write:
            aw, wl, b = self._since(mark, 'aw'), self._since(mark, 'wl'), self._since(mark, 'b')
            if len(aw) != 1 or len(wl) != 1 or len(b) != 1:
                self._fail(f"{kind}: expected one AW/WLAST/B, saw {len(aw)}/{len(wl)}/{len(b)}")
                return
            s['aw_b'] = b[0] - aw[0]
            s['wl_b'] = b[0] - wl[0]
            if mem:
                maw, mb = self._since(mark, 'm_aw'), self._since(mark, 'm_b')
                if len(maw) != 1 or len(mb) != 1:
                    self._fail(f"{kind}: expected one memory AW/B, saw {len(maw)}/{len(mb)}")
                    return
                s['mem_aw_b'] = mb[0] - maw[0]
        else:
            ar, rl = self._since(mark, 'ar'), self._since(mark, 'rl')
            if len(ar) != 1 or len(rl) != 1:
                self._fail(f"{kind}: expected one AR/RLAST, saw {len(ar)}/{len(rl)}")
                return
            s['ar_rl'] = rl[0] - ar[0]
            r = self._since(mark, 'r')
            s['ar_r0'] = r[0] - ar[0]
            vh, vm = self._since(mark, 'v_hit'), self._since(mark, 'v_miss')
            v = (vh or vm or [None])[0]
            if v is None:
                self._fail(f"{kind}: no read verdict")
                return
            s['ar_v'] = v - ar[0]
            pk = self._since(mark, 'pick')
            if not pk:
                self._fail(f"{kind}: no lookup pick")
                return
            s['ar_pk'] = pk[0] - ar[0]
            if vm:
                far, mar, mr = (self._since(mark, k) for k in ('f_ar', 'm_ar', 'm_r'))
                if len(far) != 1 or len(mar) != 1 or not mr:
                    self._fail(f"{kind}: expected one fill AR and its beats, saw "
                               f"{len(far)}/{len(mar)}/{len(mr)}")
                    return
                s['v_far'] = far[0] - v
                s['far_mar'] = mar[0] - far[0]
                s['mar_mr0'] = mr[0] - mar[0]
                s['mr0_r0'] = r[0] - mr[0]
            else:
                s['v_r0'] = r[0] - v
        self.samples.setdefault(kind, []).append(s)

    async def _settle(self):
        await self.wait_clocks('aclk', 40)

    async def _one(self, kind, shape, write, strb=None, mem=False):
        await self._settle()
        mark = self._mark()
        if write:
            await self._write(1, shape=shape, strb=strb)
        else:
            await self._read(1, shape=shape)
        await self._settle()
        self._record(kind, mark, write, mem)

    async def run(self) -> bool:
        sets = self.cache_kb * 1024 // (LINE * self.ways)
        # lines in distinct sets, so no allocation evicts another probe line
        lines = [(7 + 5 * k) % sets * LINE for k in range(self.lines_n)]
        far = [(3 + 5 * k) % sets * LINE + sets * LINE for k in range(self.lines_n)]
        cold = [(11 + 5 * k) % sets * LINE + 2 * sets * LINE for k in range(self.lines_n)]
        for k in range(self.lines_n):
            x = lines[k]
            await self._one('wr_line_alloc', ('line', x, 7, 3, INCR, CACHE_WB), True, strb=0xFF)
            await self._one('wr_line_hit', ('line', x, 7, 3, INCR, CACHE_WB), True, strb=0xFF)
            await self._one('wr_part_hit', ('part', x + 8, 0, 3, INCR, CACHE_WB), True, strb=0x0F)
            await self._one('rd_line_hit', ('line', x, 7, 3, INCR, CACHE_WB), False)
            await self._one('wr_dev_pass', ('dev', far[k], 7, 3, INCR, 0x0), True, strb=0xFF, mem=True)
            await self._one('rd_line_miss', ('line', cold[k], 7, 3, INCR, CACHE_WB), False)
        await self._stream(sets)
        await self._readback()
        return not self.errors and self.mismatches == 0

    async def run_reads(self) -> bool:
        """The read sweep (basalt TASK-006): one read miss to a cold line,
        then a hit to the same line, LINES times, at TEST_MEM_DELAY. Only the
        read path, so the samples hold for any memory response delay."""
        sets = self.cache_kb * 1024 // (LINE * self.ways)
        cold = [(11 + 5 * k) % sets * LINE + 2 * sets * LINE for k in range(self.lines_n)]
        # the tag array's reset walk (one set a cycle) holds every pick; the
        # first read would time it, not the read path
        while not int(self.dut.u_ctrl.r_init_done.value):
            await RisingEdge(self.dut.aclk)
        for x in cold:
            await self._one('rd_line_miss', ('line', x, 7, 3, INCR, CACHE_WB), False)
            await self._one('rd_line_hit', ('line', x, 7, 3, INCR, CACHE_WB), False)
        return not self.errors and self.mismatches == 0

    async def _stream(self, sets):
        """STREAM_N allocating whole-line writes, STREAM_Q writers at once."""
        await self._settle()
        mark = self._mark()
        base = 3 * sets * LINE
        lines = [base + ((13 + 3 * k) % sets) * LINE + (k // sets) * sets * LINE
                 for k in range(STREAM_N)]

        async def writer(q):
            for k in range(q, STREAM_N, STREAM_Q):
                await self._write(1, shape=('line', lines[k], 7, 3, INCR, CACHE_WB), strb=0xFF)

        tasks = [cocotb.start_soon(writer(q)) for q in range(STREAM_Q)]
        for t in tasks:
            await t
        await self._settle()
        aw, b = self._since(mark, 'aw'), self._since(mark, 'b')
        if len(aw) != STREAM_N or len(b) != STREAM_N:
            self._fail(f"wr_alloc_stream: expected {STREAM_N} AW / B, saw {len(aw)}/{len(b)}")
            return
        self.samples.setdefault('wr_alloc_stream', []).append({'aw_b_total': b[-1] - aw[0]})

    async def run_dirty(self) -> bool:
        sets = self.cache_kb * 1024 // (LINE * self.ways)
        stride = sets * LINE
        ss = [(17 + 9 * k) % sets for k in range(DIRTY_SETS)]
        # the control: the same stream shape into cold sets, no victims
        cs = [(101 + 7 * k) % sets for k in range(DIRTY_N)]
        await self._steady('wr_clean_stream', [c * LINE for c in cs], 0)
        # fill: WAYS dirty lines in each set, one at a time
        for t in range(self.ways):
            for st in ss:
                await self._write(1, shape=('line', st * LINE + t * stride, 7, 3, INCR, CACHE_WB),
                                  strb=0xFF)
        await self._settle()
        await self._settle()
        lines = [ss[k % DIRTY_SETS] * LINE + (self.ways + k // DIRTY_SETS) * stride
                 for k in range(DIRTY_N)]
        if not await self._steady('wr_dirty_stream', lines, DIRTY_N):
            return False
        await self._readback()
        return not self.errors and self.mismatches == 0

    async def _steady(self, kind, lines, drains) -> bool:
        await self._settle()
        mark = self._mark()

        async def writer(q):
            for k in range(q, DIRTY_N, DIRTY_Q):
                await self._write(1, shape=('line', lines[k], 7, 3, INCR, CACHE_WB), strb=0xFF)

        tasks = [cocotb.start_soon(writer(q)) for q in range(DIRTY_Q)]
        for t in tasks:
            await t
        await self._settle()
        await self._settle()
        aw, b = self._since(mark, 'aw'), self._since(mark, 'b')
        maw, mb = self._since(mark, 'm_aw'), self._since(mark, 'm_b')
        if len(aw) != DIRTY_N or len(b) != DIRTY_N:
            self._fail(f"{kind}: expected {DIRTY_N} AW / B, saw {len(aw)}/{len(b)}")
            return False
        if len(maw) != drains or len(mb) != drains:
            self._fail(f"{kind}: expected {drains} drains, saw {len(maw)} AW / {len(mb)} B")
            return False
        n = DIRTY_N - 1 - DIRTY_WARM
        smp = {
            'total': b[-1] - aw[0],
            'per_line': round(100 * (b[-1] - b[DIRTY_WARM]) / n),
            'slot': round(sum(y - x for x, y in zip(aw, b)) / DIRTY_N),
        }
        if drains:
            smp['drain'] = round(sum(y - x for x, y in zip(maw, mb)) / DIRTY_N)
        self.samples.setdefault(kind, []).append(smp)
        lo, hi = b[DIRTY_WARM], b[-1]
        occ = {k: sum(1 for t in self._since(mark, k) if lo < t <= hi) / (hi - lo)
               for k in ('u_wp', 'u_vc', 'u_w')}
        self.log.info("OCCUPANCY %s steady window %d cycles: array write port %.2f, "
                      "victim copy %.2f, W channel %.2f"
                      % (kind, hi - lo, occ['u_wp'], occ['u_vc'], occ['u_w']))
        return True

    async def run_rd_victims(self, readers: int) -> bool:
        """basalt TASK-007: read misses evicting clean vs dirty lines."""
        sets = self.cache_kb * 1024 // (LINE * self.ways)
        stride = sets * LINE
        while not int(self.dut.u_ctrl.r_init_done.value):
            await RisingEdge(self.dut.aclk)
        for kind, base, dirty in (('clean', 31, False), ('dirty', 131, True)):
            ps = [(base + 3 * k) % sets for k in range(self.rv_probes)]
            ss = [(base + 50 + 5 * k) % sets for k in range(RV_SETS)]
            # fill every way of the probe and stream sets (untimed)
            for t in range(self.ways):
                for st in ps + ss:
                    shape = ('line', st * LINE + t * stride, 7, 3, INCR, CACHE_WB)
                    if dirty:
                        await self._write(1, shape=shape, strb=0xFF)
                    else:
                        await self._read(1, shape=shape)
            await self._settle()
            await self._settle()
            for k, st in enumerate(ps):
                await self._one(f'rd_miss_{kind}_vic',
                                ('line', st * LINE + (self.ways + k) * stride, 7, 3, INCR, CACHE_WB),
                                False)
            lines = [ss[k % RV_SETS] * LINE + (self.ways + k // RV_SETS) * stride
                     for k in range(RV_N)]
            if not await self._rd_stream(f'rd_{kind}_stream', lines, readers,
                                         RV_N if dirty else 0):
                return False
        await self._readback()
        return not self.errors and self.mismatches == 0

    async def _rd_stream(self, kind, lines, readers, drains) -> bool:
        await self._settle()
        mark = self._mark()

        async def reader(q):
            for k in range(q, RV_N, readers):
                await self._read(1 + q, shape=('line', lines[k], 7, 3, INCR, CACHE_WB))

        tasks = [cocotb.start_soon(reader(q)) for q in range(readers)]
        for t in tasks:
            await t
        await self._settle()
        await self._settle()
        ar, rl = self._since(mark, 'ar'), self._since(mark, 'rl')
        maw = self._since(mark, 'm_aw')
        if len(ar) != RV_N or len(rl) != RV_N:
            self._fail(f"{kind}: expected {RV_N} AR / RLAST, saw {len(ar)}/{len(rl)}")
            return False
        if len(maw) != drains:
            self._fail(f"{kind}: expected {drains} drains, saw {len(maw)}")
            return False
        n = RV_N - 1 - RV_WARM
        self.samples.setdefault(kind, []).append({
            'total': rl[-1] - ar[0],
            'per_line': round(100 * (rl[-1] - rl[RV_WARM]) / n),
            'ar_rl': round(sum(y - x for x, y in zip(ar, rl)) / RV_N),
        })
        return True

    def table(self):
        rows = []
        for kind, ss in self.samples.items():
            keys = sorted({k for s in ss for k in s})
            vals = {k: sorted(s[k] for s in ss) for k in keys}
            rows.append((kind, {k: (v[0], v[-1]) for k, v in vals.items()}))
        return rows
