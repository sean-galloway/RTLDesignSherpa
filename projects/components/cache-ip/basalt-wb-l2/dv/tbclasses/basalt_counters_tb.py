# SPDX-License-Identifier: MIT
# SPDX-FileCopyrightText: 2026 sean galloway
"""basalt counters and observer, directed (basalt TASK-001 step 2; MAS 5.1).

A fixed sequence on the 16-set / 2-way geometry under LRU, one access at a
time, each step with the exact counter deltas and MonBus packets it must
produce, so a wrong verdict, a missed or extra count, or a mislabelled
packet names its step. Data is still checked against the byte shadow of
BasaltTopTB on every read.

Steps: a read miss and its fill; a read hit; a whole-line write hit; a
partial write merge; a write allocation into a clean way; a write
allocation that evicts a dirty line (one drain); a non-cacheable partial
read (pass-through); a Device read over a held dirty line (walk, eviction,
drain, pass-through); a Device write over a held dirty line; an errored
fill (the read gets SLVERR once, the line is not installed, the next read
re-fetches and returns the right bytes); the perf mask (a hit counted, its
packet dropped at the source); the address window (only the line inside
it emits).

With USE_MONITOR = 0 the same counters hold and no packet is seen.
"""
import os
from typing import Dict

from cocotb.triggers import RisingEdge

from projects.components.cache_ip.basalt_wb_l2.dv.tbclasses.basalt_top_tb import (
    BasaltTopTB, LINE, INCR, CACHE_WB,
)

CNT = ('rd_hit', 'rd_miss', 'wr_alloc', 'wr_hit', 'wr_merge', 'pass_rd', 'pass_wr',
       'evict_dev', 'mem_rd', 'mem_wr', 'mshr_full', 'vict_full', 'repl_fallback',
       'vict_err')


class BasaltCountersTB(BasaltTopTB):

    SETS = 16

    def __init__(self, dut):
        os.environ.setdefault('TEST_PROFILE', 'fast')
        super().__init__(dut)
        self.use_monitor = int(os.environ.get('TEST_USE_MONITOR', '1'))
        self.err_line = None

    def L(self, s: int, k: int) -> int:
        """Address of the line in set s with tag k."""
        return (s + k * self.SETS) * LINE

    # ------------------------------------------------------------------
    def _snap(self) -> Dict[str, int]:
        c = {n: int(getattr(self.dut, f'cnt_{n}').value) for n in CNT}
        c.update({f'ev_{k}': v for k, v in self.mon.items()})
        return c

    async def _settle(self):
        """Let the drains and the observer's queue finish."""
        await self.wait_clocks('aclk', 60)
        while int(self.dut.mon_valid.value):
            await self.wait_clocks('aclk', 10)
        await self.wait_clocks('aclk', 10)

    async def _step(self, name: str, coro, cnt: Dict[str, int], ev: Dict[str, int]):
        before = self._snap()
        await coro
        await self._settle()
        after = self._snap()
        exp = {k: 0 for k in before}
        exp.update(cnt)
        if self.use_monitor:
            exp.update({f'ev_{k}': v for k, v in ev.items()})
        for k in before:
            got = after[k] - before[k]
            self.checks += 1
            if got != exp[k]:
                self._fail(f"step '{name}': {k} moved by {got}, expected {exp[k]}")
        self.log.info(f"step '{name}' done")

    def _resp_override(self, addr: int):
        if self.err_line is not None and addr // LINE == self.err_line // LINE:
            return 2            # SLVERR on every beat of the line
        return None

    async def _err_read(self, addr: int):
        try:
            await self.s_rd.read_transaction(addr, burst_len=8, id=0, size=3,
                                             burst_type=INCR, cache=CACHE_WB)
        except RuntimeError as e:
            if 'SLVERR' not in str(e):
                self._fail(f"errored fill answered with {e}, not SLVERR")
            self.checks += 1
            return
        self._fail("errored fill answered OKAY")

    async def _set_mask(self, perf_mask: int):
        self.dut.mon_cfg_perf_mask.value = perf_mask
        await RisingEdge(self.dut.aclk)

    async def _set_window(self, lo, hi):
        d = self.dut
        d.mon_cfg_addr_win_enable.value = 0 if lo is None else 1
        d.mon_cfg_addr_win_low.value = lo or 0
        d.mon_cfg_addr_win_high.value = hi or 0
        await RisingEdge(d.aclk)

    # ------------------------------------------------------------------
    async def run(self) -> bool:
        L = self.L
        rd_line = lambda a: self._read(0, shape=('line', a, 7, 3, INCR, CACHE_WB))  # noqa: E731
        wr_line = lambda a: self._write(0x10, shape=('line', a, 7, 3, INCR, CACHE_WB), strb=0xFF)  # noqa: E731
        self.m_rd.resp_override = self._resp_override

        await self._step('read miss', rd_line(L(0, 0)),
                         {'rd_miss': 1, 'mem_rd': 1}, {'RD_MISS': 1, 'FILL': 1})
        await self._step('read hit', rd_line(L(0, 0)),
                         {'rd_hit': 1}, {'RD_HIT': 1})
        await self._step('write hit', wr_line(L(0, 0)),
                         {'wr_hit': 1}, {'WR_MERGE': 1})
        await self._step('partial merge',
                         self._write(0x10, shape=('part', L(0, 0) + 8, 1, 3, INCR, CACHE_WB), strb=0x0F),
                         {'wr_merge': 1}, {'WR_MERGE': 1})
        await self._step('write alloc, clean way', wr_line(L(0, 1)),
                         {'wr_alloc': 1}, {'WR_ALLOC': 1})
        await self._step('write alloc, dirty victim', wr_line(L(0, 2)),
                         {'wr_alloc': 1, 'mem_wr': 1}, {'WR_ALLOC': 1, 'VICTIM': 1})
        await self._step('non-cacheable partial read',
                         self._read(1, shape=('na', L(1, 0) + 16, 0, 3, INCR, 0x2)),
                         {'pass_rd': 1, 'mem_rd': 1}, {'PASS': 1})
        await self._step('Device read over a dirty line',
                         self._read(2, shape=('dev', L(0, 1), 7, 3, INCR, 0x0)),
                         {'pass_rd': 1, 'evict_dev': 1, 'mem_wr': 1, 'mem_rd': 1},
                         {'PASS': 1, 'EVICT': 1, 'VICTIM': 1})
        await self._step('Device write over a dirty line',
                         self._write(0x11, shape=('dev', L(0, 2), 7, 3, INCR, 0x1), strb=0xFF),
                         {'pass_wr': 1, 'evict_dev': 1, 'mem_wr': 2},
                         {'PASS': 1, 'EVICT': 1, 'VICTIM': 1})
        self.err_line = L(2, 0)
        await self._step('errored fill', self._err_read(L(2, 0)),
                         {'rd_miss': 1, 'mem_rd': 1}, {'RD_MISS': 1, 'FILL': 1})
        self.err_line = None
        await self._step('re-fetch after the error', rd_line(L(2, 0)),
                         {'rd_miss': 1, 'mem_rd': 1}, {'RD_MISS': 1, 'FILL': 1})
        await self._set_mask(1 << 0)                      # RD_HIT
        await self._step('perf mask', rd_line(L(2, 0)), {'rd_hit': 1}, {})
        await self._set_mask(0)
        await self._set_window(L(3, 0), L(3, 0) + LINE - 1)
        await self._step('window: inside', rd_line(L(3, 0)),
                         {'rd_miss': 1, 'mem_rd': 1}, {'RD_MISS': 1, 'FILL': 1})
        await self._step('window: outside', rd_line(L(4, 0)),
                         {'rd_miss': 1, 'mem_rd': 1}, {})
        await self._set_window(None, None)
        if not self.use_monitor:
            self.checks += 1
            if any(self.mon.values()) or self.mon_lost or self.mon_bad:
                self._fail(f"USE_MONITOR=0 emitted packets: {self.mon}")
        self.log.info(f"directed: {self.checks} checks, {self.mismatches} mismatches")
        return self.mismatches == 0
