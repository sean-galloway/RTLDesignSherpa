# SPDX-License-Identifier: MIT
# SPDX-FileCopyrightText: 2026 sean galloway
"""
Reference model of the MC-043 record intakes' page split
(common-ip/docs/mc_record_store.md sections 1 and 2).

An INCR AR / AW becomes one record per page chunk it touches: the span over
which the address map's (bank, row) is constant, 2^min(bank_lsb, COL_WIDTH)
device words. Each record carries the burst-ALIGNED column of its first DRAM
burst, the number of bursts it covers (`left`), the beat window of its first
burst (`skip`: requested beats start at this index) and of its last burst
(`keep`: index of the last requested beat), and whether it is the first / last
record of its AXI transaction. FIXED and WRAP produce no record (SLVERR).

Written from the spec, not from the RTL: the mapper below is the documented
layout of mc_addr_mapper ([col_lo(bank_lsb) | bank | col_hi | row | rank],
optional bank XOR-hash), and `unmap` is its inverse, so a test can turn a
record's (bank, row, col + k * stride) back into the bytes it must touch.
"""
from dataclasses import dataclass
from typing import List, Optional, Tuple

FIXED, INCR, WRAP = 0, 1, 2


@dataclass(frozen=True)
class Geometry:
    """One controller build, in the intake's parameters."""
    dw: int = 32            # AXI data width, bits
    abpb: int = 4           # AXI beats per DRAM burst (power of 2)
    bow: int = 1            # BYTE_OFFSET_WIDTH: log2(device word bytes)
    cw: int = 10            # COL_WIDTH
    nb: int = 8             # NUM_BANKS
    rw: int = 14            # ROW_WIDTH

    @property
    def beat(self) -> int:
        return self.dw // 8

    @property
    def burst_bytes(self) -> int:
        return self.beat * self.abpb

    @property
    def stride(self) -> int:
        """Column step of one DRAM burst, in device words."""
        return self.burst_bytes >> self.bow

    @property
    def bw(self) -> int:
        return max(1, (self.nb - 1).bit_length())

    def chunk_log2(self, bank_lsb: int) -> int:
        return min(bank_lsb, self.cw) + self.bow

    @property
    def max_rec_bursts(self) -> int:
        return (self.abpb - 1 + 256 + self.abpb - 1) // self.abpb

    @property
    def left_w(self) -> int:
        return self.max_rec_bursts.bit_length()


@dataclass(frozen=True)
class MapCfg:
    bank_lsb: int
    hash_en: int = 0
    hash_seed: int = 0


def _hash_bits(g: Geometry, row: int, seed: int) -> int:
    h = 0
    for i in range(g.bw):
        mid = i + g.bw if i + g.bw < g.rw else g.rw - 1
        h |= (((row >> i) ^ (row >> mid) ^ (seed >> i)) & 1) << i
    return h


def map_addr(g: Geometry, m: MapCfg, addr: int) -> Tuple[int, int, int]:
    """Byte address -> (bank, row, col), as mc_addr_mapper (one rank, no BG)."""
    word = addr >> g.bow
    k = min(m.bank_lsb, g.cw)
    col_lo = word & ((1 << k) - 1)
    bank = (word >> k) & ((1 << g.bw) - 1)
    col_hi = (word >> (k + g.bw)) & ((1 << (g.cw - k)) - 1)
    row = (word >> (g.cw + g.bw)) & ((1 << g.rw) - 1)
    if m.hash_en:
        bank ^= _hash_bits(g, row, m.hash_seed)
    return bank, row, col_lo | (col_hi << k)


def unmap(g: Geometry, m: MapCfg, bank: int, row: int, col: int) -> int:
    """(bank, row, col) -> byte address: the inverse of map_addr."""
    k = min(m.bank_lsb, g.cw)
    raw = bank ^ _hash_bits(g, row, m.hash_seed) if m.hash_en else bank
    word = (col & ((1 << k) - 1)) | (raw << k) | ((col >> k) << (k + g.bw)) \
        | (row << (g.cw + g.bw))
    return word << g.bow


@dataclass(frozen=True)
class Record:
    """One page-chunk record, as the intake must emit it."""
    addr: int        # burst-aligned byte address of the record's first burst
    bank: int
    row: int
    col: int
    left: int        # DRAM bursts covered
    skip: int        # index of the first requested beat in the first burst
    keep: int        # index of the last requested beat in the last burst
    first: int       # first record of its AR / AW
    last: int        # last record (RLAST / the B ride on it)
    beats: int       # requested beats in this record

    def fields(self) -> dict:
        return dict(bank=self.bank, row=self.row, col=self.col, left=self.left,
                    skip=self.skip, keep=self.keep, first=self.first, last=self.last)


def split(g: Geometry, m: MapCfg, addr: int, length: int, burst: int = INCR) -> Optional[List[Record]]:
    """The records of one AR / AW, or None for an SLVERR (FIXED / WRAP)."""
    if burst != INCR:
        return None
    cur = addr - (addr % g.beat)                 # sub-beat starts align down
    rem = length + 1
    chunk = 1 << g.chunk_log2(m.bank_lsb)
    recs: List[Record] = []
    while rem:
        skip = (cur // g.beat) % g.abpb
        to_end = (chunk - (cur % chunk)) // g.beat
        this = min(rem, to_end)
        span = skip + this - 1
        base = cur - skip * g.beat
        bank, row, col = map_addr(g, m, base)
        recs.append(Record(addr=base, bank=bank, row=row, col=col,
                           left=span // g.abpb + 1, skip=skip, keep=span % g.abpb,
                           first=int(not recs), last=int(this == rem), beats=this))
        cur += this * g.beat
        rem -= this
    return recs


def burst_window(g: Geometry, rec: Record, j: int) -> Tuple[int, int, int]:
    """(lo, hi, rlast) of burst j of a record: the beats the host asked for."""
    lo = rec.skip if j == 0 else 0
    hi = rec.keep if j == rec.left - 1 else g.abpb - 1
    return lo, hi, int(rec.last and j == rec.left - 1)


def padded_w(g: Geometry, addr: int, beats: List[Tuple[int, int]]) -> List[Tuple[int, int, int]]:
    """An AW's W beats [(data, strb)] as the intake's burst-padded stream
    [(data, strb, burst_last)]: zero-strobe filler before a burst-unaligned
    start and after WLAST, out to whole DRAM bursts."""
    skip = ((addr - addr % g.beat) // g.beat) % g.abpb
    out = [(0, 0)] * skip + list(beats)
    out += [(0, 0)] * ((-len(out)) % g.abpb)
    return [(d, s, int(i % g.abpb == g.abpb - 1)) for i, (d, s) in enumerate(out)]
