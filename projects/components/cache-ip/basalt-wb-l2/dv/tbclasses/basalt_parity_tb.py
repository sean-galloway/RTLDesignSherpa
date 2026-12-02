# SPDX-License-Identifier: MIT
# SPDX-FileCopyrightText: 2026 sean galloway
"""basalt cache_sim trace parity (basalt TASK-001 step 3; PRD criterion 2).

Replays a committed cache_sim trace (word addresses, common-ip
dv/traces/) through basalt_top as ONE request stream: each access is a
whole-line, write-back read of the line holding the word, issued only
after the previous one has returned, at MSHR_COUNT = 1. basalt's read
verdicts must then equal the cache_sim JS golden model's hits and misses
exactly (bin/apps/cache_sim/js/model.js through common-ip's
cache_sim_harness; the pytest wrapper runs it and passes the totals in
PARITY_EXPECT): cnt_rd_hit == hits, cnt_rd_miss == misses, and no
replacement fallback (a serial stream never has a way reserved by
another miss, so l1_repl's choice is always taken). RANDOM is the
recorded-LFSR extension, as amber's and jet's grids.

Every read's data is still checked against the byte shadow (BasaltTopTB),
so a parity cell is also a transparency run.
"""
import json
import os

from projects.components.cache_ip.basalt_wb_l2.dv.tbclasses.basalt_top_tb import (
    BasaltTopTB, LINE, INCR, CACHE_WB,
)
from projects.components.cache_ip.common_ip.dv.golden.cache_sim_harness import (
    parse_address_text,
)


class BasaltParityTB(BasaltTopTB):

    def __init__(self, dut):
        os.environ.setdefault('TEST_PROFILE', 'fast')
        super().__init__(dut)
        with open(os.environ['PARITY_TRACE'], 'r', encoding='utf-8') as fh:
            self.words = parse_address_text(fh.read())
        self.expect = json.loads(os.environ['PARITY_EXPECT'])

    async def run(self) -> bool:
        n = len(self.words)
        for i, w in enumerate(self.words):
            line = (w * 4) // LINE * LINE
            if line >= self.span:
                self._fail(f"trace word 0x{w:x} past the memory span 0x{self.span:x}")
                return False
            await self._read(0, shape=('line', line, 7, 3, INCR, CACHE_WB))
            if self.mismatches:
                return False
            if i and i % 5000 == 0:
                self.log.info(f"parity: {i} of {n} accesses")
        await self.wait_clocks('aclk', 20)
        d = self.dut
        got = {'hits': int(d.cnt_rd_hit.value), 'misses': int(d.cnt_rd_miss.value),
               'fallback': int(d.cnt_repl_fallback.value),
               'pass': int(d.cnt_pass_rd.value)}
        exp = self.expect
        self.log.info(f"parity: basalt {got} vs cache_sim hits {exp['hits']} "
                      f"misses {exp['misses']} over {exp['num_accesses']} accesses")
        self.checks += 5
        if n != exp['num_accesses']:
            self._fail(f"trace has {n} accesses, golden {exp['num_accesses']}")
        if got['hits'] != exp['hits']:
            self._fail(f"hits: basalt {got['hits']}, cache_sim {exp['hits']}")
        if got['misses'] != exp['misses']:
            self._fail(f"misses: basalt {got['misses']}, cache_sim {exp['misses']}")
        if got['fallback']:
            self._fail(f"{got['fallback']} replacement fallbacks in a serial stream")
        if got['pass']:
            self._fail(f"{got['pass']} pass-throughs: every parity access is a whole line")
        return self.mismatches == 0
