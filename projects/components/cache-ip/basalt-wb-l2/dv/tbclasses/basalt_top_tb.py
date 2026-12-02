# SPDX-License-Identifier: MIT
# SPDX-FileCopyrightText: 2026 sean galloway
"""basalt_top standalone testbench (basalt TASK-001 step 1; MAS 5.1).

RDS-DV AXI4 master BFMs drive basalt's slave port; RDS-DV AXI4 slave BFMs
with a MemoryModel answer its master port (out of order and interleaved).
The oracle is memory itself (PRD D10): a shadow of every byte, updated at
each write's BRESP, checked on every read beat.

A read may legally return, for each byte, the shadow value at the moment
it was issued, or the value of any write that was in flight while the read
was (AXI does not order a read against a write it overlaps in time). That
set is kept per read; anything outside it is a mismatch.

Traffic covers every class (MAS Table 2.1): whole-line INCR and WRAP 8
reads and writes, partial and WRAP 2 / 4 pieces under every modifiable
AxCACHE, Device bursts crossing lines, narrow, FIXED and line-crossing
bursts, on a hot set that thrashes the configured geometry, from several
readers (some sharing an ID, which exercises the T3 stall) and two writers.

At the end every line ever touched is read back quietly and compared
exactly, and the counters are checked against the issued traffic: every
read takes exactly one of HIT / ALLOC / PASS, every write one of HIT /
MERGE / ALLOC / PASS.

Environment (set by the runner): SEED, TEST_LEVEL, TEST_PROFILE, TEST_MIX,
TEST_CACHE_KB, TEST_WAYS, TEST_OPS, TEST_READERS, TEST_IDS, TEST_SPAN_KB.
"""
import os
import random
from typing import Dict, List, Set, Tuple

import cocotb
from cocotb.triggers import RisingEdge

from TBClasses.shared.tbbase import TBBase
from CocoTBFramework.components.shared.memory_model import MemoryModel
from CocoTBFramework.components.shared.flex_randomizer import FlexRandomizer
from CocoTBFramework.components.axi4.axi4_interfaces import (
    AXI4MasterRead, AXI4MasterWrite, AXI4SlaveRead, AXI4SlaveWrite,
)

LINE = 64
BEAT = 8
INCR, WRAP, FIXED = 1, 2, 0
CACHE_WB = 0xF
CACHE_MOD = [0x2, 0x3, 0x6, 0x7, 0xA, 0xB, 0xE, 0xF]
CACHE_DEV = [0x0, 0x1]


def beat_addrs(addr: int, length: int, size: int, burst: int) -> List[int]:
    """Byte address of every beat (AXI A3.4.1)."""
    n = 1 << size
    aligned = (addr // n) * n
    out = []
    if burst == WRAP:
        total = n * (length + 1)
        bound = (addr // total) * total
        for i in range(length + 1):
            a = aligned + i * n
            if a >= bound + total:
                a -= total
            out.append(a)
    else:
        for i in range(length + 1):
            if burst == FIXED:
                out.append(addr)
            else:
                out.append(addr if i == 0 else aligned + i * n)
    return out


def beat_bytes(baddr: int, size: int) -> List[int]:
    """The byte addresses one beat carries: its address to its window end."""
    n = 1 << size
    end = (baddr // n) * n + n
    return list(range(baddr, end))


class BasaltTopTB(TBBase):

    PROFILES = {
        'fast':   {'valid': ([(0, 0)], [1]), 'ready': ([(0, 0)], [1]),
                   'mem_delay': 1},
        'normal': {'valid': ([(0, 0), (1, 3)], [4, 1]), 'ready': ([(0, 0), (1, 3)], [4, 1]),
                   'mem_delay': 4},
        'stress': {'valid': ([(0, 0), (1, 4), (5, 20)], [5, 3, 1]),
                   'ready': ([(0, 0), (1, 4), (5, 40)], [4, 3, 1]),
                   'mem_delay': 12},
    }
    OPS = {'gate': 400, 'func': 1500, 'full': 6000}

    def __init__(self, dut):
        super().__init__(dut)
        env = os.environ
        self.seed = int(env.get('SEED', '0'))
        self.rng = random.Random(self.seed)
        self.level = env.get('TEST_LEVEL', 'gate')
        self.profile = env.get('TEST_PROFILE', 'normal')
        self.mix = env.get('TEST_MIX', 'all')
        self.cache_kb = int(env.get('TEST_CACHE_KB', '128'))
        self.ways = int(env.get('TEST_WAYS', '8'))
        self.ops = int(env.get('TEST_OPS', str(self.OPS[self.level])))
        self.n_readers = int(env.get('TEST_READERS', '4'))
        self.n_ids = int(env.get('TEST_IDS', '3'))
        span_kb = int(env.get('TEST_SPAN_KB', str(max(4 * self.cache_kb, 16))))
        self.span = span_kb * 1024
        # the hot set: 2 x WAYS lines in each of a few sets, so every
        # geometry evicts and re-fetches inside a short run
        sets = self.cache_kb * 1024 // (LINE * self.ways)
        hot_sets = self.rng.sample(range(sets), min(4, sets))
        self.hot = [(s + k * sets) * LINE for s in hot_sets for k in range(2 * self.ways)
                    if (s + k * sets) * LINE < self.span]

        preset = [self.rng.randrange(256) for _ in range(self.span)]
        self.mem = MemoryModel(num_lines=self.span // BEAT, bytes_per_line=BEAT,
                               log=self.log, preset_values=preset)
        self.shadow = bytearray(preset)

        self.now = 0
        self.checks = 0
        self.mismatches = 0
        self.errors: List[str] = []
        self.touched: Set[int] = set()
        self.n_reads = 0
        self.n_writes = 0
        # in-flight bookkeeping for the acceptable-value sets
        self.open_reads: List[Dict] = []
        self.open_writes: List[Dict[int, int]] = []

    # ------------------------------------------------------------------
    # setup
    # ------------------------------------------------------------------
    async def setup_clocks_and_reset(self):
        dut = self.dut
        await self.start_clock('aclk', freq=10, units='ns')
        dut.aresetn.value = 0
        dut.cnt_clear.value = 0
        prof = self.PROFILES[self.profile]
        kw = dict(data_width=64, addr_width=32, id_width=8, user_width=1)
        ooo = self.profile != 'fast'
        self.m_rd = AXI4SlaveRead(dut, dut.aclk, 'm_axi_', log=self.log, ifc_name='mem',
                                  memory_model=self.mem, interleave_r=ooo,
                                  enable_ooo=ooo, response_delay=prof['mem_delay'], **kw)
        self.m_wr = AXI4SlaveWrite(dut, dut.aclk, 'm_axi_', log=self.log, ifc_name='mem',
                                   memory_model=self.mem, enable_ooo=ooo,
                                   response_delay=prof['mem_delay'], **kw)
        self.s_rd = AXI4MasterRead(dut, dut.aclk, 's_axi_', log=self.log, ifc_name='up',
                                   pipelined=True, timeout_cycles=400000, **kw)
        self.s_wr = AXI4MasterWrite(dut, dut.aclk, 's_axi_', log=self.log, ifc_name='up',
                                    pipelined=True, timeout_cycles=400000, **kw)
        val, rdy = FlexRandomizer({'valid_delay': prof['valid']}), None
        rdy = FlexRandomizer({'ready_delay': prof['ready']})
        self.s_rd.ar_channel.set_randomizer(val)
        self.s_rd.r_channel.set_randomizer(rdy)
        self.s_wr.aw_channel.set_randomizer(FlexRandomizer({'valid_delay': prof['valid']}))
        self.s_wr.w_channel.set_randomizer(FlexRandomizer({'valid_delay': prof['valid']}))
        self.s_wr.b_channel.set_randomizer(FlexRandomizer({'ready_delay': prof['ready']}))
        self.m_rd.ar_channel.set_randomizer(FlexRandomizer({'ready_delay': prof['ready']}))
        self.m_rd.r_channel.set_randomizer(FlexRandomizer({'valid_delay': prof['valid']}))
        self.m_wr.aw_channel.set_randomizer(FlexRandomizer({'ready_delay': prof['ready']}))
        self.m_wr.w_channel.set_randomizer(FlexRandomizer({'ready_delay': prof['ready']}))
        self.m_wr.b_channel.set_randomizer(FlexRandomizer({'valid_delay': prof['valid']}))
        cocotb.start_soon(self._ticker())
        await self.wait_clocks('aclk', 10)
        dut.aresetn.value = 1
        await self.wait_clocks('aclk', 5)

    async def _ticker(self):
        while True:
            await RisingEdge(self.dut.aclk)
            self.now += 1

    # ------------------------------------------------------------------
    # traffic
    # ------------------------------------------------------------------
    def _line(self) -> int:
        """A line base: mostly from the hot set, sometimes anywhere."""
        if self.rng.random() < 0.8:
            return self.rng.choice(self.hot)
        return self.rng.randrange(self.span // LINE) * LINE

    def _shape(self, write: bool) -> Tuple[str, int, int, int, int, int]:
        """(kind, addr, len, size, burst, cache) of one access."""
        r = self.rng
        kinds = ['line'] if self.mix == 'line' else \
            ['line', 'line', 'line', 'wrap8', 'part', 'part', 'wrapsm', 'na',
             'dev', 'narrow', 'fixed', 'multi']
        kind = r.choice(kinds)
        base = self._line()
        if kind == 'line':
            return kind, base, 7, 3, INCR, CACHE_WB
        if kind == 'wrap8':
            return kind, base + 8 * r.randrange(8), 7, 3, WRAP, CACHE_WB
        if kind in ('part', 'na'):
            s = r.randrange(8)
            ln = r.randrange(8 - s)
            cache = CACHE_WB if kind == 'part' else r.choice(CACHE_MOD)
            return kind, base + 8 * s, ln, 3, INCR, cache
        if kind == 'wrapsm':
            ln = r.choice([1, 3])
            return kind, base + 8 * r.randrange(8), ln, 3, WRAP, r.choice(CACHE_MOD)
        if kind == 'dev':
            ln = r.randrange(16)
            addr = base + 8 * r.randrange(8)
            return kind, self._fit4k(addr, ln, 3), ln, 3, INCR, r.choice(CACHE_DEV)
        if kind == 'narrow':
            size = r.randrange(3)
            ln = r.randrange(16)
            addr = base + (r.randrange(LINE) & ~((1 << size) - 1))
            cache = r.choice(CACHE_MOD + CACHE_DEV)
            return kind, self._fit4k(addr, ln, size), ln, size, INCR, cache
        if kind == 'fixed':
            size = r.randrange(4)
            ln = r.randrange(4)
            addr = base + (r.randrange(LINE) & ~((1 << size) - 1))
            return kind, addr, ln, size, FIXED, r.choice(CACHE_MOD + CACHE_DEV)
        # multi: a cacheable INCR that crosses into the next line
        ln = 8 + r.randrange(8)
        addr = base + 8 * r.randrange(8)
        return kind, self._fit4k(addr, ln, 3), ln, 3, INCR, CACHE_WB

    def _fit4k(self, addr: int, ln: int, size: int) -> int:
        """Pull an INCR start back so the burst stays in its 4 KB page and the span."""
        nbytes = (ln + 1) << size
        page = addr & ~0xFFF
        if addr + nbytes > page + 0x1000:
            addr = page + 0x1000 - nbytes
            addr &= ~((1 << size) - 1)
        if addr + nbytes > self.span:
            addr = self.span - nbytes
            addr &= ~((1 << size) - 1)
        return addr

    def _bytes_of(self, addr, ln, size, burst) -> List[List[int]]:
        return [beat_bytes(b, size) for b in beat_addrs(addr, ln, size, burst)]

    # ------------------------------------------------------------------
    # one read
    # ------------------------------------------------------------------
    async def _read(self, rid: int, quiet: bool = False, shape=None):
        kind, addr, ln, size, burst, cache = shape or self._shape(False)
        per_beat = self._bytes_of(addr, ln, size, burst)
        allb = {b for bb in per_beat for b in bb}
        rec = {'bytes': allb,
               'ok': {b: {self.shadow[b]} for b in allb}}
        for w in self.open_writes:
            for b, v in w.items():
                if b in allb:
                    rec['ok'][b].add(v)
        self.open_reads.append(rec)
        self.n_reads += 1
        try:
            data = await self.s_rd.read_transaction(addr, burst_len=ln + 1, id=rid,
                                                    size=size, burst_type=burst, cache=cache)
        except Exception as e:  # an error response or a timeout is a failure
            self._fail(f"read {kind} @0x{addr:x} len {ln} size {size} burst {burst} "
                       f"cache {cache:x} id {rid}: {e}")
            self._drop(self.open_reads, rec)
            return
        self._drop(self.open_reads, rec)
        for i, bb in enumerate(per_beat):
            word = data[i]
            for b in bb:
                got = (word >> (8 * (b % BEAT))) & 0xFF
                self.checks += 1
                if got not in rec['ok'][b]:
                    exp = sorted(rec['ok'][b])
                    self._fail(f"read {kind} @0x{addr:x} len {ln} size {size} burst {burst} "
                               f"cache {cache:x} id {rid} beat {i} byte 0x{b:x}: "
                               f"got {got:02x} expected one of {[f'{x:02x}' for x in exp]}")
                    return

    # ------------------------------------------------------------------
    # one write
    # ------------------------------------------------------------------
    async def _write(self, wid: int, shape=None):
        r = self.rng
        kind, addr, ln, size, burst, cache = shape or self._shape(True)
        words = [r.getrandbits(64) for _ in range(ln + 1)]
        kwargs = dict(id=wid, size=size, burst_type=burst, cache=cache)
        effect: Dict[int, int] = {}
        baddrs = beat_addrs(addr, ln, size, burst)
        if size == 3:
            strb = 0xFF
            if kind in ('part', 'na', 'wrapsm', 'dev', 'fixed') and r.random() < 0.5:
                strb = r.randrange(1, 256)
            if kind in ('line', 'wrap8') and r.random() < 0.15:
                strb = r.randrange(1, 255)          # a whole line short of strobes: PART
            kwargs['strb'] = strb
            for i, ba in enumerate(baddrs):
                for b in beat_bytes(ba, 3):
                    lane = b % BEAT
                    if (strb >> lane) & 1:
                        effect[b] = (words[i] >> (8 * lane)) & 0xFF
        else:
            # narrow, aligned: the BFM places the low bytes in the beat's lanes
            n = 1 << size
            for i, ba in enumerate(baddrs):
                for j in range(n):
                    effect[ba + j] = (words[i] >> (8 * j)) & 0xFF
        for rec in self.open_reads:
            for b, v in effect.items():
                if b in rec['bytes']:
                    rec['ok'][b].add(v)
        self.open_writes.append(effect)
        self.n_writes += 1
        try:
            res = await self.s_wr.write_transaction(addr, words, burst_len=ln + 1, **kwargs)
        except Exception as e:
            self._fail(f"write {kind} @0x{addr:x} len {ln}: {e}")
            self._drop(self.open_writes, effect)
            return
        self._drop(self.open_writes, effect)
        if res.get('response') != 0:
            self._fail(f"write {kind} @0x{addr:x} len {ln} size {size} cache {cache:x}: "
                       f"BRESP {res.get('response')}")
            return
        for b, v in effect.items():
            self.shadow[b] = v
            self.touched.add(b // LINE)

    @staticmethod
    def _drop(lst: list, obj) -> None:
        """Remove obj by identity: two open records can be equal by value."""
        for i, x in enumerate(lst):
            if x is obj:
                del lst[i]
                return

    def _fail(self, msg: str):
        self.mismatches += 1
        if len(self.errors) < 20:
            self.errors.append(msg)
            self.log.error(msg)

    # ------------------------------------------------------------------
    # run
    # ------------------------------------------------------------------
    async def _reader(self, k: int, n: int):
        rid = k % self.n_ids
        for _ in range(n):
            if self.mismatches:
                return
            await self._read(rid)

    async def _writer(self, k: int, n: int):
        for _ in range(n):
            if self.mismatches:
                return
            await self._write(0x10 + k)

    async def run(self) -> bool:
        n_wr = self.ops // 3
        n_rd = self.ops - n_wr
        per_r = max(n_rd // self.n_readers, 1)
        tasks = [cocotb.start_soon(self._reader(k, per_r)) for k in range(self.n_readers)]
        tasks += [cocotb.start_soon(self._writer(k, n_wr // 2)) for k in range(2)]
        for t in tasks:
            await t
        self.log.info(f"traffic done at cycle {self.now}: {self.n_reads} reads, "
                      f"{self.n_writes} writes, {self.checks} byte checks, "
                      f"{self.mismatches} mismatches")
        if self.mismatches:
            return False
        await self._readback()
        self._check_counters()
        return self.mismatches == 0

    async def _readback(self):
        """Every touched line, read whole and quiet: the final state is the shadow."""
        lines = sorted(self.touched)
        for ln in lines:
            await self._read(0, shape=('line', ln * LINE, 7, 3, INCR, CACHE_WB))
            if self.mismatches:
                return
        self.log.info(f"read-back: {len(lines)} lines match")

    def _check_counters(self):
        d = self.dut
        c = {n: int(getattr(d, f'cnt_{n}').value) for n in (
            'rd_hit', 'rd_miss', 'wr_alloc', 'wr_hit', 'wr_merge', 'pass_rd', 'pass_wr',
            'evict_dev', 'mem_rd', 'mem_wr', 'mshr_full', 'vict_full', 'repl_fallback',
            'vict_err', 'mshr_occ_max')}
        self.log.info(f"counters: {c}")
        rd = c['rd_hit'] + c['rd_miss'] + c['pass_rd']
        wr = c['wr_alloc'] + c['wr_hit'] + c['wr_merge'] + c['pass_wr']
        self.checks += 2
        if rd != self.n_reads:
            self._fail(f"read verdicts {rd} != reads issued {self.n_reads}")
        if wr != self.n_writes:
            self._fail(f"write verdicts {wr} != writes issued {self.n_writes}")
        if c['vict_err']:
            self._fail(f"cnt_vict_err {c['vict_err']} with an error-free memory")

    def get_test_report(self) -> dict:
        return {'checks': self.checks, 'mismatches': self.mismatches,
                'reads': self.n_reads, 'writes': self.n_writes, 'cycles': self.now,
                'seed': self.seed}
