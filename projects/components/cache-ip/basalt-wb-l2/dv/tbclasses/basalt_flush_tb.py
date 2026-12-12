# SPDX-License-Identifier: MIT
# SPDX-FileCopyrightText: 2026 sean galloway
"""basalt_top Device-read flush of a dirty region (basalt BUG-001; MAS 2.2
"The walk").

The rigs' flush, standalone: N contiguous lines are written whole (each
allocates dirty), read back twice (hits), then read again with AxCACHE 0000
(Device). Each Device read is an EP access: its walk evicts the dirty line
through a victim entry, waits for memory's BRESP, and passes the read to
memory. The Device reads run from DEPTH workers at once, each burst on a new
AXI ID (a counter, as the engines' counter-ID mode), so up to DEPTH reads
sit in the read table while the walk and the pass-through read run one at a
time. Every beat is checked against the shadow (the transparency test's
oracle, basalt_top_tb.py), matched to its read by RID, and the counters
against the flush: one evict_dev and one pass_rd per line.

The order the bursts come back in is watched too. On distinct IDs basalt
returns them out of AR order, as AXI allows: the read table's pick takes the
lowest eligible entry (MAS 2.2), so a read that lands in a freed low entry
overtakes the older reads waiting for the read slot. On the 256-line
depth-8 counter-ID flush 248 of the 256 bursts complete ahead of an older
AR. BUG-001 was exactly this: the rigs' read checker attributes R bursts to
ARs in AR order (its CRC and its per-beat compare alike), so it counted
8 x 248 = 1,984 correct beats as wrong. The test therefore requires the
reordering on a counter-ID cell at depth 3 or more (one that returned
everything in order would no longer cover the case) and requires none on
one ID (AXI same-ID order).

Why not depth 2 (basalt BUG-002): an overtake needs a newer read to land in
a freed lower entry while an OLDER read is still waiting for the read slot.
At depth 2 the only other read is the one waiting: when the slot's read
completes, that waiting read is the sole eligible entry and the next pick
takes it, and the worker issues its next AR only after it sees the
completed read's last R beat, so the newcomer always arrives after the
slot is taken. Depth 2 therefore completes in AR order by construction
(0 overtakes on all six FULL depth-2 counter-ID cells, every beat clean);
from depth 3 two reads can wait at once and the newcomer overtakes.
Environment (set by the runner): as BasaltTopTB, plus TEST_LINES (the
region), TEST_DEPTH (reads outstanding), TEST_IDMODE (counter | fixed).
"""
import os

import cocotb
from cocotb.triggers import RisingEdge

from .basalt_top_tb import BasaltTopTB, LINE, INCR, CACHE_WB

CACHE_DEVICE = 0x0


class BasaltFlushTB(BasaltTopTB):

    def __init__(self, dut):
        super().__init__(dut)
        env = os.environ
        self.n_lines = int(env.get('TEST_LINES', '64'))
        self.depth = int(env.get('TEST_DEPTH', '8'))
        self.idmode = env.get('TEST_IDMODE', 'counter')
        self.base = 0
        self._next = 0
        self._id = 0
        self.ooo = 0          # R bursts completed ahead of an older AR (any ID)
        self.ooo_ex = []      # the first few: (AR index completed, oldest open AR index)

    async def _watch_order(self):
        """Upstream R completion order against AR order: with distinct IDs
        AXI lets basalt return bursts in any order; count how often it does."""
        d = self.dut
        open_ar = []          # (ar index, id) in AR order
        n = 0
        while True:
            await RisingEdge(d.aclk)
            if int(d.s_axi_arvalid.value) and int(d.s_axi_arready.value):
                open_ar.append((n, int(d.s_axi_arid.value)))
                n += 1
            if int(d.s_axi_rvalid.value) and int(d.s_axi_rready.value) and \
                    int(d.s_axi_rlast.value):
                rid = int(d.s_axi_rid.value)
                for i, (k, aid) in enumerate(open_ar):
                    if aid == rid:
                        if i:
                            self.ooo += 1
                            if len(self.ooo_ex) < 8:
                                self.ooo_ex.append((k, open_ar[0][0]))
                        del open_ar[i]
                        break

    def _take(self):
        """The next line of the phase and the burst's ID, or None when done."""
        if self._next >= self.n_lines:
            return None
        k = self._next
        self._next += 1
        rid = (self._id & 0xFF) if self.idmode == 'counter' else 0x01
        self._id += 1
        return k, rid

    async def _wr_worker(self):
        while not self.mismatches:
            t = self._take()
            if t is None:
                return
            k, wid = t
            await self._write(wid, shape=('line', self.base + k * LINE, 7, 3, INCR, CACHE_WB),
                              strb=0xFF)

    async def _rd_worker(self, cache: int):
        while not self.mismatches:
            t = self._take()
            if t is None:
                return
            k, rid = t
            await self._read(rid, shape=('dev' if cache == CACHE_DEVICE else 'line',
                                         self.base + k * LINE, 7, 3, INCR, cache))

    async def _phase(self, name: str, worker, *args):
        self._next = 0
        tasks = [cocotb.start_soon(worker(*args)) for _ in range(self.depth)]
        for t in tasks:
            await t
        self.log.info(f"{name} done at cycle {self.now}: {self.mismatches} mismatches, "
                      f"{self.ooo} R bursts so far completed ahead of an older AR "
                      f"(first: {self.ooo_ex})")

    async def run(self) -> bool:
        if self.n_lines * LINE > self.span:
            raise ValueError(f"TEST_LINES {self.n_lines} past the {self.span}-byte span")
        cocotb.start_soon(self._watch_order())
        await self._phase('write (allocate dirty)', self._wr_worker)
        before = self._snap()
        await self._phase('read 1 (hits)', self._rd_worker, CACHE_WB)
        await self._phase('read 2 (hits)', self._rd_worker, CACHE_WB)
        hits = self._snap()
        ooo_hits = self.ooo
        await self._phase('flush (Device reads)', self._rd_worker, CACHE_DEVICE)
        after = self._snap()
        if self.mismatches:
            return False
        # every flush read evicted its dirty line and passed to memory
        self.checks += 4
        n = self.n_lines
        if hits['rd_hit'] - before['rd_hit'] != 2 * n:
            self._fail(f"read phases: {hits['rd_hit'] - before['rd_hit']} rd_hit, expected {2 * n}")
        if after['evict_dev'] - hits['evict_dev'] != n:
            self._fail(f"flush: {after['evict_dev'] - hits['evict_dev']} evict_dev, expected {n}")
        if after['pass_rd'] - hits['pass_rd'] != n:
            self._fail(f"flush: {after['pass_rd'] - hits['pass_rd']} pass_rd, expected {n}")
        if after['mem_wr'] - hits['mem_wr'] != n:
            self._fail(f"flush: {after['mem_wr'] - hits['mem_wr']} victim writes, expected {n}")
        # the order the flush came back in (see the module docstring)
        self.checks += 1
        flush_ooo = self.ooo - ooo_hits
        self.log.info(f"flush: {flush_ooo} of {n} bursts completed ahead of an older AR")
        if self.idmode == 'fixed' and self.ooo:
            self._fail(f"{self.ooo} bursts on one ID completed out of AR order (AXI same-ID order)")
        if self.idmode == 'counter' and self.depth > 2 and flush_ooo == 0:
            self._fail("counter-ID flush returned every burst in AR order: the reordering "
                       "case BUG-001 needs is no longer exercised")
        # the region is clean in memory: a write-back read of it now misses
        # and must return what was written
        await self._readback()
        self._check_counters()
        await self._check_mon()
        return self.mismatches == 0

    def _snap(self):
        d = self.dut
        return {n: int(getattr(d, f'cnt_{n}').value)
                for n in ('rd_hit', 'evict_dev', 'pass_rd', 'mem_wr')}
