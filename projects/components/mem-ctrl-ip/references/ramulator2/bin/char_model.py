#!/usr/bin/env python3
"""Replay the DDR2 characterization scenarios through Ramulator 2 (MC-012).

The board host program (projects/fpga-systems/NexysA7/mem-ctrl-ip-ddr2/
build-perf/host/pumice_char.py and perf_mixed_family.py) drives granite and
LiteDRAM with named address-walk families. This tool builds the SAME request
streams -- one 8-byte BL4 transaction per MC cycle, the AXI beat rate of the
board's 64-bit port -- as timed traces, runs each through Ramulator's
GenericDDR controller on the DDR2 device class, and writes a CSV whose
bandwidth columns are defined exactly as the board's (bytes moved over the
cycles from the first beat in to the last response out, times the MC clock).
The companion `compare` subcommand puts those cells beside the measured
granite and LiteDRAM columns of an existing char_results CSV set.

Geometry is the Nexys A7 part as the board host sees it (Geometry in
pumice_char.py): x16 MT47H64M16, 10 column bits, 8 banks, 13 row bits, 2 KB
page, ROW_MAJOR address map (row | bank | column | byte), the same order
Ramulator's RoBaRaCoCh mapper gives at one rank and one channel.

Families reproduced (strides from pumice_char.strides_for and
perf_mixed_family.family_programs / programs):
  incremental, row_major, col_major, col_major_interleaved   (one injector)
  row_thrash, random                                         (4 injectors)
  mixed (4 writers + 4 readers concurrent, rows 8 apart)      (4 + 4)
Not reproduced: the half-burst families (half_pair / half_oct), which issue
AXI transactions narrower than a DRAM burst and exist to exercise the read
combiner; Ramulator requests are whole transactions.

The `random` family's LFSR is a stand-in for the injector's (same shape: a
16-bit maximal LFSR indexing bursts inside a two-row-by-all-banks region);
the per-burst order differs from the board, the hit/miss statistics do not.

Run from the repo root with env_python sourced; the vendor build must be in
place (references/ramulator2/fetch.sh):

  python3 projects/components/mem-ctrl-ip/references/ramulator2/bin/char_model.py run \\
      --config open32 --out <dir>/model_ramulator2_ddr2_open32_<date>.csv
  python3 .../char_model.py compare --model <that csv> \\
      --measured projects/fpga-systems/NexysA7/mem-ctrl-ip-ddr2/ddr2-characterization/char_results/csv \\
      --granite sku100_2026-11-09 --litedram hx100_2026-10-31 --out <md>

MC-013 added the controller-side axes the configs below sweep (write-drain
watermarks, refresh scatter, the per-bank FIFO + round-robin scheduler
`BankFIFO-RR` from the overlay) and `run-trace`, which replays a request stream
CAPTURED from a cocotb sim (perf_axi_trace.py in the ddr2_char_framework
tests writes it off the controller's AXI port) instead of one rebuilt here:

  python3 .../char_model.py run-trace --config open32 --name col_ilv_bl8 \\
      --wr <dir>/col_ilv_wr.trace --rd <dir>/col_ilv_rd.trace --out <csv>

MC-018 added the SKU itself: `granite_sku100` runs the overlay's GraniteSKU
controller (granite_sku_controller.cpp: the bank-FIFO store, the pick core's
select, the direction register, the row lane, close-on-drain, one slot per MC
cycle) on the DDR2_GRANITE_SKU100_PX preset (the host's phase-exact MC-cycle
timings in CK, the host default since 2026-11-22; DDR2_GRANITE_SKU100 is the
one-CK-margin set the host derived before, `sku_margin`);
`_bi` / `_close` are the board's bank_interleave (bank_lsb 2 AND close page, as
the host preset programs it) / close_page presets on it, and the `sku_*` configs
each change ONE term. `board-compare` puts the SKU model
beside a board CSV set cell by cell with a per-family tolerance; `sweep` runs a
list of configs over a suite and writes the pattern x variant table. The MC-018
patterns (`patterns` suite): read / write mixes, mixed at 2 / 8 threads and
AxLEN 4 / 16, row-locality sweeps, two- and four-bank interleaves.

MC-021 gave the GraniteSKU controller mc_cmd_arb_bank's pipeline (the request
register, the winner register with hold / speculation / fresh pick, the
self-stale mask, the next-op hint, the lane as a second winner register, the
registered rank ok): `pick_la`, `rank_ok_lag`, and the two RTL questions as
knobs (`ap_act_la`, `ap_stale`). `sku_la0/la1/la3`, `sku_rankok1`, `sku_apactla`,
`sku_apstale` are the one-term variants (model_mc021_pick_pipeline_2026-11-17.md).
The admission is three terms since MC-021 step 7: a pop frees its pool slot to
the host `pool_gate_lag` (2) slots later and its bank-cap room `cap_gate_lag`
(1) slot later, and an accepted beat lands `admit_lag` (1) slot after; the pool
path is the 3 ISSUE-004 measured, the cap path 2, and that one slot is where the
close-page mixed turns fall (`sku_admit3` = one three-slot stage on both paths,
the model before). `close_lag` (2, step 8) is the record's hit flag on the way
down: a head whose row a PRE closed requests its ACT two slots after the PRE
(`sku_closelag0` = before); with it, and the GO swept against the model's
refresh phase (`GRANITE_GO_OFFSET=<ticks>`, the trace frontend's `start_tick`),
the open-page mixed cell shows the board's two modes; `board-compare` reads
such a cell by mode (`--board-also` for the board's reruns, one `--model` CSV
per model phase, each with its `GO offset` in the notes).
The page policy is the RTL's since ISSUE-006 (2026-11-20): `page_mode` 4 is the
hybrid the board's `defaults` preset runs (the drain auto-precharge on a known
conflict, on a drained queue only where the bank's history arms it, else the
idle timeout `tr_init` 2 closes the row as the pick's lowest-priority PRE);
`granite_sku100_open` is mode 0, the flat close-on-drain the board's open_page
preset writes -- and the only policy the model had before, which issued no
demand PRE where the RTL's `defaults` issues ~700 per col_ilv run (MC-019).
`hit_lag` (2) is the record's hit flag: a bank's heads read as row hits two
slots after its ACT, so the column request shows at ACT + 3 where the hinted
column fires at ACT + 2 (MC-021 step 4; `sku_hitlag1` reads the hit live);
`ap_fire_stale` (True) is the step-4 RTL change, the fired auto-precharging
column's pair masked the slot after its fire (`sku_noapfirestale` = the RTL
before it). `wr_fill_lag` (2) is the store's write record: it needs the entry's
data fill and the fill-done register where the read record needs only the
queue, so a write beat entering an empty bank queue is the pick's request two
slots later than a read beat; it sets a new bank's phase against the banks
already cycling under close page, where the ACT collisions under tRRD that
discard the next-op hint come from (MC-021 step 6; `sku_wrfill0` = before).
The auto-precharge self-close is the bank timer's since MC-020 decision 2
(2026-11-22): `ap_seq` (True) fires it the MC cycle both its counters reach
zero -- tRAS from the ACT, tRTP / tWR from the column -- and reloads a tRP of
its own, `t_rp_ap_rd` / `t_rp_ap_wr` (the TIMINGS_RP_AP fields the host
derives: 1 / 2 at the SKU's point, where the shared tRP was 2 / 2 and made the
one-bank chain ACT -> RDA -> ACT 7 MC against the CK-exact 6). `sku_rpshared`
is the RTL before the fields, `sku_noapseq` the model before the term (the
CK-exact DRAM terms alone, 51 / 6 against the board on 2026-11-22).
`GRANITE_SKU_PARAMS="k=v,..."` overrides any knob of the overlay controllers
(GraniteSKU, Rhyolite, Aplite, Pumice) on any config for a run, as
`GRANITE_TIMING_PRESET` does the preset; `GRANITE_SKU_STATS=1` prints each
pass's controller counters.
"""
from __future__ import annotations

import argparse
import csv
import os
import random
import contextlib
import re
import sys
import tempfile
import time
from dataclasses import dataclass, replace
from typing import Dict, Iterable, Iterator, List, Optional, Sequence, Tuple

def _repo_root() -> str:
    d = os.path.dirname(os.path.abspath(__file__))
    for _ in range(10):
        if os.path.isdir(os.path.join(d, ".git")) or os.path.isdir(os.path.join(d, "vendor", "ramulator2")):
            return d
        d = os.path.dirname(d)
    raise RuntimeError("repo root not found above " + __file__)


REPO_ROOT = _repo_root()
# RAMULATOR2_VENDOR: a built tree other than the shared vendor/ramulator2 (fetch.sh honours the same variable)
VENDOR_PY = os.path.join(os.environ.get("RAMULATOR2_VENDOR") or os.path.join(REPO_ROOT, "vendor", "ramulator2"), "python")
if VENDOR_PY not in sys.path:
    sys.path.insert(0, VENDOR_PY)
# the board host, for its per-cell direction-register table (cell_tuning: one table, the host's)
BOARD_HOST = os.path.join(REPO_ROOT, "projects", "fpga-systems", "NexysA7", "mem-ctrl-ip-ddr2", "build-perf", "host")
if BOARD_HOST not in sys.path:
    sys.path.append(BOARD_HOST)
import cell_tuning  # noqa: E402

# ---------------------------------------------------------------------------
# Geometry (pumice_char.Geometry defaults) and the board's injection shape
# ---------------------------------------------------------------------------


@dataclass(frozen=True)
class Geometry:
    col_width: int = 10
    bank_width: int = 3
    row_width: int = 13
    byte_offset: int = 1      # x16 -> 2 bytes per column
    beat_bytes: int = 8       # 64-bit AXI data bus

    @property
    def device_bytes(self) -> int:
        return (1 << (self.col_width + self.bank_width + self.row_width)) << self.byte_offset

    @property
    def page_bytes(self) -> int:
        return (1 << self.col_width) << self.byte_offset

    @property
    def bank_stride(self) -> int:
        return self.page_bytes

    @property
    def row_stride_same_bank(self) -> int:
        return self.page_bytes << self.bank_width


GEOM = Geometry()
TX_BYTES = 8                 # one DDR2 BL4 burst on x16 = one AXI beat
MC_CLK_MHZ = 100.0           # the sku100 board point: MC 100 MHz, CK 200 MHz


@dataclass(frozen=True)
class DramFamily:
    """What changes with the DRAM generation (MC-066, 2026-12-31): the address geometry the stream builder strides over,
    the bytes of one DRAM burst (= one AXI beat of the port the model replays), the CK per MC cycle (the DFI ratio) and
    the board clock, the board's bank_interleave bank_lsb, and the bank-group bits at the bottom of the bank field."""
    name: str
    geom: Geometry
    tx_bytes: int
    ck_per_mc: int
    mc_clk_mhz: float
    bi_bank_lsb: int
    bank_group_bits: int


# DDR2 (the Nexys A7 board): the module constants above, unchanged.
DDR2_FAMILY = DramFamily("DDR2", GEOM, TX_BYTES, 2, MC_CLK_MHZ, 2, 0)
# DDR4 as diorite's PHY sees it: 32 data bits (four x8 devices), BL8 = 32 B = one beat of the 256-bit AXI port, 4 x 4
# banks, a 4 KB page (1K columns x 4 B), 15 row bits (4 Gb x8), the MC at 200 MHz over a DFI 1:4 CK of 800 MHz.
# The bank field is 4 bits, bank group in the LOW two (Ramulator's RoBaRaCoCh order: column, bank group, bank, row), so
# the walks' consecutive banks alternate groups. bank_lsb 3 = one BL8 burst (8 columns) per bank in bank_interleave.
DDR4_FAMILY = DramFamily("DDR4", Geometry(col_width=10, bank_width=4, row_width=15, byte_offset=2, beat_bytes=32),
                         32, 4, 200.0, 3, 2)
FAMILIES = {f.name: f for f in (DDR2_FAMILY, DDR4_FAMILY)}
_ACTIVE_FAMILY = [DDR2_FAMILY]   # the family of the config being run (set by run_scenario / run_trace_files, like _MC_MHZ)


def _geom() -> Geometry:
    return _ACTIVE_FAMILY[0].geom


def _tx_bytes() -> int:
    return _ACTIVE_FAMILY[0].tx_bytes


def _ck_per_mc() -> int:
    return _ACTIVE_FAMILY[0].ck_per_mc
ROW_THRASH_ROW = 0x11        # perf_mixed_family.ROW_THRASH_ROW
RANDOM_ROWS = 2              # perf_mixed_family.RANDOM_ROWS
REGION_ROWS = 8              # perf_mixed_family.REGION_ROWS
WINDOW_GENS = 4              # injectors per direction in the board's window runs


@dataclass(frozen=True)
class Scenario:
    name: str
    family: str
    burst_len: int = 8       # AXI beats of 8 bytes
    txn_count: int = 65535   # AXI bursts per injector (the board's "every" count)
    threads: int = 1
    # family knobs (MC-018 patterns): write fraction of a one-stream mix (rw_mix), the row-hit
    # probability of a locality walk (locality), the bank step of an interleave (bank_step)
    param: float = 0.0
    # two independent in-order streams (writers and readers from one GO, as the AXI port's two
    # channels carry them) rather than one stream: the mixed family
    split: bool = False
    # MC-054 step 2: a non-zero seed moves every injector to a seeded page-aligned base (its walk kept),
    # so a multi-thread cell is not laid out for one address map; 0 = the board's hand placement
    place_seed: int = 0
    # MC-054 step 1, the `evict` family (a write-back cache's refill + write-back pairs): `param` is the
    # dirty fraction, `victim_off` the victim's distance from its fill (same set, other tag), `gap` idle
    # trace ticks after each miss (0 = saturated), `pattern` seq (a sweep) or rand (lines from an LFSR)
    victim_off: int = 128 * 1024
    gap: int = 0
    pattern: str = "seq"

    @property
    def burst_bytes(self) -> int:
        return self.burst_len * _geom().beat_bytes


EVERY = [
    Scenario(f"{fam}_bl{bl}", fam, burst_len=bl)
    for fam in ("incremental", "row_major", "col_major", "col_major_interleaved")
    for bl in (4, 8, 16)
]
WINDOWS = [
    Scenario("mixed_bl8", "mixed", burst_len=8, txn_count=32000, threads=WINDOW_GENS, split=True),
    Scenario("row_thrash_bl8", "row_thrash", burst_len=8, txn_count=32000, threads=WINDOW_GENS),
    Scenario("random_bl8", "random", burst_len=8, txn_count=32000, threads=WINDOW_GENS),
]
# MC-018 item 3: the patterns the char profiles do not cover. txn_count is per injector; the
# mixes and the locality walks run four injectors so the bank parallelism is the window's.
PATTERNS = [
    # the mixed window at 2 and 8 threads (1 + 1 / 4 + 4 injectors) and at AxLEN 4 / 16
    Scenario("mixed_bl8_t2", "mixed", burst_len=8, txn_count=32000, threads=2, split=True),
    Scenario("mixed_bl8_t8", "mixed", burst_len=8, txn_count=32000, threads=8, split=True),
    Scenario("mixed_bl4", "mixed", burst_len=4, txn_count=32000, threads=WINDOW_GENS, split=True),
    Scenario("mixed_bl16", "mixed", burst_len=16, txn_count=32000, threads=WINDOW_GENS, split=True),
    # one in-order stream per injector, each burst a write with probability `param` (70 / 30, 30 / 70),
    # row-hit walks in the injector's own bank: the direction register's turnarounds alone
    Scenario("rw70_bl8", "rw_mix", burst_len=8, txn_count=32000, threads=WINDOW_GENS, param=0.7),
    Scenario("rw30_bl8", "rw_mix", burst_len=8, txn_count=32000, threads=WINDOW_GENS, param=0.3),
    # row locality: each burst stays in the open row with probability `param`, else moves to another
    # of the injector's 8 rows (4 injectors, one bank each)
    *[Scenario(f"locality_h{int(h * 100):02d}_bl8", "locality", burst_len=8, txn_count=32000,
               threads=WINDOW_GENS, param=h) for h in (0.1, 0.3, 0.5, 0.7, 0.9)],
    # interleaves that defeat the rotor: every burst a miss, stepping 2 / 4 banks (4 / 2 banks in play)
    Scenario("col_ilv_s2_bl8", "bank_step", burst_len=8, txn_count=65535, param=2),
    Scenario("col_ilv_s4_bl8", "bank_step", burst_len=8, txn_count=65535, param=4),
]
# memory-controllers MC-024 (the read-priority direction register): one direction outlasting the other, so the
# shorter direction's MB/s is its share while the longer one keeps the bus contended. Not a board suite.
SUSTAINED = [
    Scenario("mixed_rd4_bl8", "mixed", burst_len=8, txn_count=8000, threads=WINDOW_GENS, split=True, param=4),
    # reads 16x: long enough that the writes' share while the reads hold the bus is a steady state
    Scenario("mixed_rd16_bl8", "mixed", burst_len=8, txn_count=8000, threads=WINDOW_GENS, split=True, param=16),
    Scenario("mixed_wr4_bl8", "mixed", burst_len=8, txn_count=8000, threads=WINDOW_GENS, split=True, param=-4),
]
# MC-051 (the Micro Architect, 2026-12-31: aplite "is not built for 8 threads to run at once"): the traffic aplite is
# for, one and two injectors. Two threads walk their own bank (locality, rw_mix) or share banks (random, row_thrash).
FEW_THREADS = [
    replace(sc, name=f"{sc.name}_t{t}", threads=t)
    for sc in PATTERNS + WINDOWS
    if sc.family in ("rw_mix", "random", "row_thrash") or sc.name in ("locality_h50_bl8", "locality_h90_bl8")
    for t in (1, 2)
] + [sc for sc in PATTERNS if sc.name == "mixed_bl8_t2"]
# MC-054 step 1: refill + write-back pairs, 64-byte lines (BL8 at the 8-byte beat), the victim in its fill's
# bank and another row under the row-major map, as basalt's on gabbro (basalt TASK-007). txn_count = misses.
EVICT = [
    Scenario(f"evict_{pat}_v{voff // 1024}k_d{int(d * 100):03d}_g{g}", "evict", burst_len=8, txn_count=4096,
             param=d, victim_off=voff, gap=g, pattern=pat)
    for pat in ("seq", "rand")
    for voff in (16 * 1024, 128 * 1024)
    for d in (1.0, 0.5, 0.0)
    for g in (0, 24)
]
# MC-054 step 2: the hand-placed multi-thread cells again at seeded arbitrary bases, twenty seeds each
PLACED_BASE = ("mixed_bl8", "mixed_bl8_t2", "row_thrash_bl8", "random_bl8", "rw70_bl8", "locality_h50_bl8")
PLACED = [replace(sc, name=f"{sc.name}_p{seed}", place_seed=seed)
          for sc in WINDOWS + PATTERNS if sc.name in PLACED_BASE
          for seed in range(1, 21)]
SUITES = {"few_threads": FEW_THREADS, "every": EVERY, "evict": EVICT, "placed": PLACED, "windows": WINDOWS, "sustained": SUSTAINED, "all": EVERY + WINDOWS, "patterns": PATTERNS,
          "everything": EVERY + WINDOWS + PATTERNS}


# ---------------------------------------------------------------------------
# Address walks -- one list of AXI burst base addresses per injector
# ---------------------------------------------------------------------------


def _walk(start: int, stride: int, wrap_mask: int, count: int) -> Iterator[int]:
    """addr[i] = start + (i*stride & wrap) -- the injector's one-dimensional walk."""
    for i in range(count):
        off = i * stride
        yield start + (off & wrap_mask if wrap_mask else off)


def _lfsr16(seed: int) -> Iterator[int]:
    """Maximal 16-bit Fibonacci LFSR (taps 16, 14, 13, 11); a stand-in for the injector's."""
    s = seed & 0xFFFF or 0xACE1
    while True:
        bit = ((s >> 0) ^ (s >> 2) ^ (s >> 3) ^ (s >> 5)) & 1
        s = (s >> 1) | (bit << 15)
        yield s


def _placed(walks: List[List[int]], seed: int, salt: int) -> List[List[int]]:
    """Each injector's walk moved by its own page-aligned offset from an LFSR (MC-054 step 2): the
    walk inside a page is kept, the bank and row it starts in are arbitrary."""
    pages = _geom().device_bytes // _geom().page_bytes
    rng = random.Random(f"place-{seed}-{salt}")   # str seed: stable across Python runs
    out = []
    for walk in walks:
        delta = rng.randrange(pages) * _geom().page_bytes
        out.append([(a + delta) % _geom().device_bytes for a in walk])
    return out


def injector_walks(sc: Scenario) -> Tuple[List[List[int]], List[List[int]]]:
    """(write walks, read walks): per injector the AXI burst base addresses, in
    issue order. For all but `mixed` the read walk is the write walk. A
    non-zero `place_seed` moves each injector (each direction's own) to a
    seeded base (_placed)."""
    w, r = _injector_walks(sc)
    if not sc.place_seed:
        return w, r
    wp = _placed(w, sc.place_seed, 1)
    return wp, (wp if r is w else _placed(r, sc.place_seed, 2))


def evict_stream(sc: Scenario, *, ids: bool = False) -> Iterator[tuple]:
    """The `evict` family (MC-054 step 1): per miss the refill of a 64-byte line (LD), then with
    probability `param` the write-back of its victim `victim_off` away (ST), then `gap` idle ticks.
    seq sweeps the lines from 0; rand draws them from an LFSR over a 1 MB working set. `ids`: each beat
    is (op, addr, AXI id, first beat of its burst, beats); the refill reader and the victim writer are one
    master each, id 0 (basalt: ARID = MSHR, AWID = victim slot, but the model's cells use one id)."""
    bb = sc.burst_bytes
    rng = random.Random(f"evict-{sc.pattern}")
    lf_dirty = _lfsr16(0xD1A7)
    lines = (1 << 20) // bb
    thresh = int(sc.param * 65536)
    for i in range(sc.txn_count):
        line = i if sc.pattern == "seq" else rng.randrange(lines)
        a = (line * bb) % _geom().device_bytes
        for beat in range(sc.burst_len):
            yield _beat("LD", a + beat * _geom().beat_bytes, 0, beat == 0, sc.burst_len, ids)
        if next(lf_dirty) < thresh:
            v = (a + sc.victim_off) % _geom().device_bytes
            for beat in range(sc.burst_len):
                yield _beat("ST", v + beat * _geom().beat_bytes, 0, beat == 0, sc.burst_len, ids)
        if sc.gap:
            yield "GAP", sc.gap


def _injector_walks(sc: Scenario) -> Tuple[List[List[int]], List[List[int]]]:
    bb, n = sc.burst_bytes, sc.txn_count
    if sc.family == "incremental":
        w = [list(_walk(0, bb, 0, n))]
    elif sc.family == "row_major":
        w = [list(_walk(0, bb, _geom().page_bytes - 1, n))]
    elif sc.family == "col_major":
        w = [list(_walk(0, _geom().row_stride_same_bank, _geom().device_bytes - 1, n))]
    elif sc.family == "col_major_interleaved":
        w = [list(_walk(0, _geom().bank_stride, _geom().device_bytes - 1, n))]
    elif sc.family == "row_thrash":
        # idx bit 0 picks the row (stride one row, two rows), the rest walks bursts in the page
        w = []
        for g in range(sc.threads):
            bank = g % (1 << _geom().bank_width)
            base = bank * _geom().bank_stride + ROW_THRASH_ROW * _geom().row_stride_same_bank
            w.append([base + (i & 1) * _geom().row_stride_same_bank + (((i >> 1) * bb) & (_geom().page_bytes - 1))
                      for i in range(n)])
    elif sc.family == "random":
        region = RANDOM_ROWS * _geom().row_stride_same_bank
        w = []
        for g in range(sc.threads):
            lf = _lfsr16(0xABCD1234 ^ (g * 0x9E37))
            w.append([g * region + ((next(lf) * bb) & (region - 1)) for _ in range(n)])
    elif sc.family == "mixed":
        pairs = max(1, sc.threads // 2)
        layout = [(g % pairs, g // pairs) for g in range(sc.threads)]
        # param (the sustained suite): > 0 lengthens the READ streams by that factor, < 0 the WRITE streams by
        # its magnitude, so one direction runs on after the other's last burst and a share under sustained
        # load shows in the shorter direction's window; 0 = equal streams (the board's cell)
        def region(r: int, k: int) -> List[List[int]]:
            out = []
            for bank, rowgrp in layout:
                row = rowgrp + r * REGION_ROWS
                start = bank * _geom().bank_stride + row * _geom().row_stride_same_bank
                out.append(list(_walk(start, bb, _geom().page_bytes - 1, n * k)))
            return out
        kr = int(sc.param) if sc.param > 0 else 1
        kw = int(-sc.param) if sc.param < 0 else 1
        return region(0, kw), region(1, kr)
    elif sc.family == "rw_mix":
        # one stream per injector in its own bank, a row-hit walk; which bursts are writes is
        # decided below (interleave_mixed_bursts) from the same LFSR, so the walk is shared
        w = []
        for g in range(sc.threads):
            bank = g % (1 << _geom().bank_width)
            start = bank * _geom().bank_stride + ROW_THRASH_ROW * _geom().row_stride_same_bank
            w.append(list(_walk(start, bb, _geom().page_bytes - 1, n)))
    elif sc.family == "locality":
        # per injector one bank, REGION_ROWS rows; a burst stays in the current row with probability
        # param (sequential inside the page, wrapping) or jumps to another of the rows
        w = []
        per_row = _geom().page_bytes // bb
        for g in range(sc.threads):
            bank = g % (1 << _geom().bank_width)
            lf = _lfsr16(0x5EED ^ (g * 0x9E37))
            row, col = 0, 0
            walk = []
            for _ in range(n):
                r = next(lf)
                if (r & 0xFFFF) >= int(sc.param * 65536):
                    row = (row + 1 + ((r >> 4) % (REGION_ROWS - 1))) % REGION_ROWS
                    col = (r >> 8) % per_row
                walk.append(bank * _geom().bank_stride + (ROW_THRASH_ROW + row) * _geom().row_stride_same_bank + col * bb)
                col = (col + 1) % per_row
            w.append(walk)
    elif sc.family == "bank_step":
        # col_major_interleaved stepping `param` banks: with 8 banks only 8 / param of them are in play
        step = int(sc.param)
        w = [list(_walk(0, step * _geom().bank_stride, _geom().device_bytes - 1, n))]
    elif sc.family == "evict":
        w = []   # one combined stream, built by evict_stream
    else:
        raise ValueError(f"unknown family {sc.family!r}")
    return w, w


def _beat(op: str, addr: int, axi_id: int, first: bool, beats: int, ids: bool) -> tuple:
    """One stream item: (op, addr), or with `ids` (op, addr, AXI id, first beat of its burst, the
    burst's beat count)."""
    return (op, addr, axi_id, first, beats) if ids else (op, addr)


def interleave_bursts(walks: Sequence[Sequence[int]], burst_len: int, op: str, *,
                      ids: bool = False) -> Iterator[tuple]:
    """Round-robin the injectors one AXI burst at a time, each burst expanded to
    its 8-byte beats: the stream the board's single AXI port carries. `ids`:
    each injector is one master with one fixed AXI id (the char engine's
    default), its index."""
    idx = [0] * len(walks)
    live = True
    while live:
        live = False
        for g, walk in enumerate(walks):
            if idx[g] < len(walk):
                live = True
                base = walk[idx[g]]
                idx[g] += 1
                for beat in range(burst_len):
                    yield _beat(op, base + beat * _geom().beat_bytes, g, beat == 0, burst_len, ids)


def interleave_mixed_bursts(walks: Sequence[Sequence[int]], burst_len: int, write_frac: float,
                            seed: int = 0x3A5C, *, ids: bool = False) -> Iterator[tuple]:
    """interleave_bursts with each burst a write with probability write_frac (one LFSR for the
    whole stream): the rw_mix family, one in-order stream carrying both directions."""
    lf = _lfsr16(seed)
    thresh = int(write_frac * 65536)
    idx = [0] * len(walks)
    live = True
    while live:
        live = False
        for g, walk in enumerate(walks):
            if idx[g] < len(walk):
                live = True
                base = walk[idx[g]]
                idx[g] += 1
                op = "ST" if next(lf) < thresh else "LD"
                for beat in range(burst_len):
                    yield _beat(op, base + beat * _geom().beat_bytes, g, beat == 0, burst_len, ids)


# ---------------------------------------------------------------------------
# Address maps (the board's ADDR_MAP.bank_lsb presets)
# ---------------------------------------------------------------------------
# The model's mapper is RoBaRaCoCh = the RTL's ROW_MAJOR (bank_lsb = COL_WIDTH).
# The board's `bank_interleave` preset is bank_lsb = log2(burst_cols) = 2 on the
# x16 BL4 build: in device-word units [col_lo(2) | bank(3) | col_hi(8) | row(13)],
# one BL4 burst per bank before the bank field steps. A trace address under that
# map is re-encoded here to the ROW_MAJOR address of the same DRAM location, so
# the model's mapper stays one and the board's preset is a property of the stream.
BI_BANK_LSB = 2


def remap_bank_interleave(addr: int, bank_lsb: Optional[int] = None) -> int:
    bank_lsb = _ACTIVE_FAMILY[0].bi_bank_lsb if bank_lsb is None else bank_lsb
    word = addr >> _geom().byte_offset
    col_lo = word & ((1 << bank_lsb) - 1)
    bank = (word >> bank_lsb) & ((1 << _geom().bank_width) - 1)
    col_hi = (word >> (bank_lsb + _geom().bank_width)) & ((1 << (_geom().col_width - bank_lsb)) - 1)
    row = word >> (_geom().col_width + _geom().bank_width)
    col = (col_hi << bank_lsb) | col_lo
    out = (((row << _geom().bank_width) | bank) << _geom().col_width) | col
    return (out << _geom().byte_offset) | (addr & ((1 << _geom().byte_offset) - 1))


ADDR_MAPS = {"row_major": lambda a: a, "bank_interleave": remap_bank_interleave}


def hash_bank(addr: int, seed: int) -> int:
    """ADDR_MAP.hash_en on a ROW_MAJOR address (mc_addr_mapper.sv g_hash, MC-054):
    bank[i] ^= row[i] ^ row[MID] ^ seed[i], MID = i + BW clamped to RW - 1. The
    bank is the one the preset decoded, so this runs after the ADDR_MAPS remap."""
    bw, cw, rw = _geom().bank_width, _geom().col_width, _geom().row_width
    word = addr >> _geom().byte_offset
    col = word & ((1 << cw) - 1)
    bank = (word >> cw) & ((1 << bw) - 1)
    row = word >> (cw + bw)
    for i in range(bw):
        mid = i + bw if i + bw < rw else rw - 1
        bank ^= (((row >> i) ^ (row >> mid) ^ (seed >> i)) & 1) << i
    out = (((row << bw) | bank) << cw) | col
    return (out << _geom().byte_offset) | (addr & ((1 << _geom().byte_offset) - 1))


def bank_group_high(addr: int) -> int:
    """The bank field of a ROW_MAJOR address from the RTL's order to Ramulator's (MC-066). The streams name a bank by its
    flat index; mc_addr_mapper (HAS_BG 1) lays the field out [ bank(BW) | bg(BGW) ]: the bank within the group in the LOW
    bits, so flat banks 0..3 are one group. Ramulator's RoBaRaCoCh puts the bank GROUP lowest. This swaps the two halves so
    the same flat index reaches the same device bank under the RTL's order (identity where the family has no groups)."""
    fam = _ACTIVE_FAMILY[0]
    gb = fam.bank_group_bits
    if gb == 0:
        return addr
    g = fam.geom
    word = addr >> g.byte_offset
    field = (word >> g.col_width) & ((1 << g.bank_width) - 1)
    low = field & ((1 << (g.bank_width - gb)) - 1)          # the bank within the group
    high = field >> (g.bank_width - gb)                    # the bank group
    swapped = (low << gb) | high
    word = (word & ~(((1 << g.bank_width) - 1) << g.col_width)) | (swapped << g.col_width)
    return (word << g.byte_offset) | (addr & ((1 << g.byte_offset) - 1))


BANK_GROUP_ORDERS = ("bg_low", "bg_high")   # Ramulator's native order (the Micro Architect's choice) / the RTL's mc_addr_mapper order


def write_trace(path: str, streams: Iterable[Iterator[Tuple[str, int]]], *, addr_map: str = "row_major",
                split: bool = False, hash_seed: Optional[int] = None, bg_order: str = "bg_low") -> int:
    """One request per tick; several streams (write + read for `mixed`) are
    interleaved beat by beat. Returns the request count. `split` stamps the
    streams with the SAME ticks (one beat per tick per stream: the frontend's
    split_directions mode offers each direction independently); `addr_map`
    re-encodes every address from that board preset's map (ADDR_MAPS), and a
    `hash_seed` (not None) then applies ADDR_MAP.hash_en (hash_bank). A
    ("GAP", n) item advances the tick by n with no request (the evict family). An item
    (op, addr, id, first, beats) -- a stream built with ids=True -- writes the line's
    three optional fields: the AXI id, the burst's serial number (MC-053 step 2: one
    serial per burst, counted where `first` is set, in file order) and its beat count."""
    n = 0
    base_remap = ADDR_MAPS[addr_map]
    remap = base_remap if hash_seed is None else (lambda a: hash_bank(base_remap(a), hash_seed))
    if bg_order == "bg_high":
        remap = (lambda a, _r=remap: bank_group_high(_r(a)))
    elif bg_order != "bg_low":
        raise ValueError(f"bg_order {bg_order!r}: one of {BANK_GROUP_ORDERS}")
    serial = 0
    with open(path, "w") as f:
        its = [iter(s) for s in streams]
        cur = {id(it): -1 for it in its}   # each stream's current burst serial
        tick = 0
        while its:
            nxt = []
            for it in its:
                try:
                    item = next(it)
                except StopIteration:
                    continue
                op, addr = item[0], item[1]
                if op == "GAP":
                    tick += addr
                    nxt.append(it)
                    continue
                if len(item) == 5:
                    if item[3]:
                        cur[id(it)] = serial
                        serial += 1
                    if cur[id(it)] < 0:
                        raise ValueError("write_trace: an id stream must start on a burst's first beat")
                    f.write(f"{tick} {op} {remap(addr)} {item[2]} {cur[id(it)]} {item[4]}\n")
                else:
                    f.write(f"{tick} {op} {remap(addr)}\n")
                if not split:
                    tick += 1
                n += 1
                nxt.append(it)
            if split:
                tick += 1
            its = nxt
    return n


# ---------------------------------------------------------------------------
# Model configurations (the controller-side axis)
# ---------------------------------------------------------------------------


@dataclass(frozen=True)
class ModelConfig:
    name: str
    timing_preset: str = "DDR2_MT47H64M16_400_CL3"
    org_preset: str = "DDR2_1Gb_x16"
    row_policy: str = "open"           # open | closed_cap
    cap: int = 1
    read_buffer: int = 32
    write_buffer: int = 32
    refresh: bool = True
    scheduler: str = "FRFCFS"          # FRFCFS | FRFCFS-RowHit | BankFIFO-RR (overlay: per-bank FIFOs, rotor across banks)
    column_first: bool = False         # BankFIFO-RR: a ready column command beats a ready row command
    peek_depth: int = 1                # BankFIFO-RR: a bank offers a younger row hit from its first peek_depth entries when its
                                       #   head is a row conflict (1 = the strict FIFO; MC-016's two-head store is 2)
    mc_granular: bool = False          # round every constraint up to 2 CK (the RTL's MC-cycle counters)
    wr_low_wm: float = 0.2             # GenericDDR write-drain hysteresis, fractions of the write queue:
    wr_high_wm: float = 0.8            #   drain writes above high (or when no read waits), back to reads below low
    scatter_interval: int = 0          # AllBank refresh: stagger the scope nodes by this many cycles (0 = all at once)
    ref_burst: int = 1                 # n > 1: n REFs issued back to back every n tREFI (nRFC and nREFI both x n), the
                                       #   JEDEC postpone / pull-in credit (DDR2: up to 8) spent as one burst
    # ---- MC-018: the SKU controller (overlay granite_sku_controller.cpp) ----
    controller: str = "GenericDDR"     # GenericDDR | GraniteSKU
    slot_ticks: int = 2                # GraniteSKU: CK per main command slot (2 = one per MC cycle at DFI 1:2)
    bank_cap_mixed: int = 6            # GraniteSKU: BANK_CAP_MIXED (0 = off)
    cap_per_beat: bool = True          # GraniteSKU: the cap checked on every beat at the store's push (w_rd_cap_ok / w_wr_cap_ok)
    admit_lag: int = 1                 # GraniteSKU: MC cycles from a beat's ACCEPTANCE to its landing in its bank queue (the hold -> FIFO push)
    pool_gate_lag: int = 2             # GraniteSKU: slots after a pop before the freed pool slot is offered to the host (pool path: 2 + 1 = the 3
                                       #   ISSUE-004 measured)
    cap_gate_lag: int = 1              # GraniteSKU: slots after a pop before the bank queue count the BANK_CAP_MIXED check reads shows it (cap
                                       #   path: 1 + 1; MC-021 step 7 -- the one slot that decides which way the mixed close-page turns fall)
    req_bank_timing: bool = True       # GraniteSKU: a request needs the bank's timers only; the rank-level terms hold the fire (ISSUE-004)
    pick_la: int = 2                   # GraniteSKU: the pick pipeline's lookahead / hint reach in slots (LA; 0 = every hop pays the pipe) (MC-021)
    rank_ok_lag: int = 0               # GraniteSKU: the ACT's rank ok seen this many slots late (1 = the N+1 global timers before BUG-004)
    ap_act_la: bool = False            # GraniteSKU: the lookahead reaches the ACT after an auto-precharge (the RTL question; measured: no)
    ap_stale: bool = False             # GraniteSKU: an auto-precharging column's pair is self-stale after its pick (the RTL question)
    hit_lag: int = 2                   # GraniteSKU: slots after a bank's ACT before the decode sees its heads as row hits (the bank
                                       #   timers' registered row image -> the record's hit flag -> the request register; MC-021 step 4)
    ap_fire_stale: bool = True         # GraniteSKU: the pair of a column that fired with auto-precharge is masked the slot after its fire
                                       #   (the RTL since MC-021 step 4; False = the RTL before, whose leftover column request won the select)
    ap_seq: bool = True                # GraniteSKU: the auto-precharge self-close sequenced as the bank timer does -- fire = max(ACT + tRAS,
    ref_drain_pb: bool = True          # GraniteSKU: the refresh drain as the RTL override does it -- one PREpb a slot off the registered
                                       #   row image, a lost slot after each, the REF once the image shows every bank closed (proxy
                                       #   2026-11-25); the SKU default since 2026-11-26 with behind_lag 1 (MC-023 item 4)
    behind_lag: int = 1                # GraniteSKU: slots after a beat lands before the head record sees it behind the head (the
                                       #   store's behind_empty counts schedulable entries: pushed t, counted t + 1, behind t + 2 on the
                                       #   proxy, 2026-11-25); with ref_drain_pb the hybrid's mixed cell leaves the slow mode at the RTL's
                                       #   rate (MC-023 item 4: 63 percent slow over 260 GO phases, the deterministic proxy 10 of 16)
    ap_row_lag: int = 2               # GraniteSKU: a head of the row the self-close closed decodes no ACT before fire + 2, its ACT
                                       #   at fire + 4 as the proxy measures (MC-023 item 1); 0 = the model before (fire + 3)
    rfc_block: bool = True             # GraniteSKU: the pick core's tRFC demand block -- no demand request or fire until the
                                       #   counter the REF grant loads with the CSR tRFC reads zero, the first ACT at grant + 1 +
                                       #   tRFC + 2 (16 at the SKU's 13; the proxy probe 2026-11-24); False = the ACT at the
                                       #   device's tRFC with the lookahead (grant + 13), the model before MC-023 item 4
    dir_mode: int = 0                  # GraniteSKU: 0 = the symmetric direction register (the RTL); 1 = the read-priority register
                                       #   priced for memory-controllers MC-024 (no read cap, writes capped at wr_burst, a write
                                       #   turn forced after wr_starve slots of a starved write head)
    wr_starve: int = 512               # GraniteSKU dir_mode 1: write-starvation bound, MC cycles
    wr_burst: int = 128                # GraniteSKU dir_mode 1: write hold cap, columns (512 / 128 = the CSR reset, the
                                       #   Micro Architect's MC-024 decision 1 of 2026-11-24: 140 MB/s of writes while reads hold the bus)
                                       #   column + tRTP / tWR) in MC cycles, the ACT at fire + t_rp_ap of the column's path (MC-020 decision 2;
                                       #   False = the CK-exact DRAM terms alone, the model before 2026-11-22)
    t_rp_ap_rd: int = 1                # GraniteSKU: TIMINGS_RP_AP.tRP_AP_RD -- the tRP the self-close reloads after an RDA, MC cycles (the host's
                                       #   phase-exact derivation at 100 MHz; -1 = the shared tRP, the RTL before the field)
    t_rp_ap_wr: int = 2                # GraniteSKU: TIMINGS_RP_AP.tRP_AP_WR -- after a WRA (the write's close is WL + BL/2 + tWR after the WR)
    close_lag: int = 2                 # GraniteSKU: slots after a PRE before a head that was hitting the closed row requests its ACT (the record's
                                       #   hit flag against the registered row image, the chain hit_lag counts on the way up; MC-021 item 3)
    wr_fill_lag: int = 2               # GraniteSKU: slots after a WRITE beat lands in its bank queue before it is a head record -- the store's
                                       #   write record needs the entry's data fill and the fill-done register, the read record only the
                                       #   queue (a beat entering an empty write queue is the pick's request 3 cycles after it lands, a read
                                       #   beat 1; MC-021 step 6)
    dir_batch_max: int = 255           # GraniteSKU: DIR_BATCH_MAX (0 = no cap)
    dir_hold_idle: int = 8             # GraniteSKU: DIR_HOLD_IDLE (0 = off)
    dir_owns_rows: bool = True         # GraniteSKU: DIR_OWNS_ROWS
    lane: int = 3                      # GraniteSKU: row lane 0 off / 1 PRE only / 2 ACT only / 3 either (DUAL_ISSUE)
    lane_phys: bool = False            # GraniteSKU: the device is told a lane command's physical CK (one past the slot tick), not the slot tick
                                       #   (False, the DDR2 convention: those presets carry the phase); sent to the controller only when True
    lane_idle: int = 0                 # GraniteSKU: the lane fires into an idle main slot too -- 1 live (the alone-firing lane
                                       #   MC-014 cut for the 100 MHz cone), 2 one slot after a registered idle, the main's row
                                       #   winner yielding that slot (MC-020's candidate form)
    close_on_drain: bool = True        # GraniteSKU: CLOSE_ON_DRAIN auto-precharge
    alternate: bool = True             # GraniteSKU: the row / column alternation of the select
    lane_avoid_main: int = 0           # GraniteSKU PROBE: the lane's pick skips a main-owned bank -- 1 the registered winner, 2 next slot's
    ap_sibling_hold: bool = False      # GraniteSKU: mc_cmd_arb_bank AP_SIBLING_HOLD -- a close-page auto-precharge withheld while the
                                       #   column's queue has the same row behind it or the other direction's head hits the row
    ap_drain_armed: bool = False       # BANK_PICK AP_DRAIN_ARMED (pumice_core forces it on): in the static page modes a column
                                       #   closes on drain where the bank's history arms it (mc_plane_controller.h)
    drain_close_armed: bool = False    # BANK_PICK DRAIN_CLOSE_ARMED (pumice_core forces it on): the legacy close-on-drain needs the arm too
    row_fire_stale: bool = False       # BANK_PICK ROW_FIRE_STALE (pumice_core forces it on): a main-lane row command masks its pair a slot more
    open_drain_arm: bool = False       # mc_page_policy OPEN_DRAIN_ARM (pumice PP_OPEN_DRAIN_ARM 1): the arm history runs in page mode 0
    mc_clk_mhz: float = 100.0          # the MC clock the cycle counts are scaled by (MB/s); the 75 MHz configs set 75
    dram: str = "DDR2"                 # the DRAM generation (FAMILIES): the device class, geometry, burst bytes and CK per MC cycle follow it
    bank_depth: int = 0                # GraniteSKU: BANK_FIFO_DEPTH, entries one bank queue holds (0 = pool-bound only, the DDR2 configs'
                                       #   model; sent to the controller only when non-zero)
    cmd_log: str = ""                  # a file path: every ACT / column / PRE the plane issues is logged there (ddr4_cmd_check.py reads it); one pass per file
    bg_order: str = "bg_low"           # DDR4: bank-group bits LOW in the bank field (Ramulator's order, the stream's consecutive banks
                                       #   alternate groups) or "bg_high" (mc_addr_mapper's: the bank within the group in the low bits)
    page_close: bool = False           # GraniteSKU: every column auto-precharges (the board's close_page preset)
    page_mode: int = 4                 # GraniteSKU: PAGE_POLICY_CFG.policy_mode -- 4 the hybrid (the board's `defaults`, the RDL reset:
                                       #   the drain auto-precharge on a known conflict always, on a drained queue only where the bank's
                                       #   history arms it, else the idle timeout closes the row), 0 the legacy flat rule (close-on-drain
                                       #   everywhere: the board's open_page preset writes mode 0), 1 static_open, 2 static_close,
                                       #   3 fixed_open (ISSUE-006, 2026-11-20)
    tr_init: int = 2                   # GraniteSKU: PAGE_TIMEOUT_CFG.tr_init, idle slots before the background close (the RDL reset 2)
    addr_map: str = "row_major"        # the board's ADDR_MAP preset the stream is encoded under (ADDR_MAPS)
    hash_en: bool = False              # ADDR_MAP.hash_en: the bank XOR fold over the row (hash_bank, MC-054)
    hash_seed: int = 0                 # ADDR_MAP.hash_seed (the fold's low BW bits)
    # ---- MC-053 step 2: rhyolite (overlay rhyolite_controller.cpp, the record FIFO store under BANK_PICK) ----
    axi_ids: bool = False              # the trace carries each beat's AXI id, burst serial and length (the record stores need them)
    rec_pool: int = 16                 # Rhyolite: records per direction in the transaction pool (stage 1)
    pair_depth: int = 2                # Rhyolite: records per bank in its stage-2 pair
    guard: bool = False                # Rhyolite: the MS-PARE guard (a row miss enters only an empty pair); False = PARE
    sid_gate: bool = True              # Rhyolite: the read same-id gate (at pair entry unless sid_col)
    sid_col: bool = False              # Rhyolite: the gate at the column (pumice's COLOK), entry in id order (record_fifo_store.h)
    scan_per_slot: int = 0             # Rhyolite: pool slots the round-robin scan tests per slot (0 = all, the parallel compare)
    pair_lag: int = 1                  # Rhyolite: slots from a record's move into its pair to its first appearance as the head
    gsoon: bool = True                 # Pumice: the read CAM's gate-soon early column request (mc_rec_rd_cam r_gsoon)
    rec_lock: bool = False             # BANK_PICK: pumice's record lock (a record with bursts behind keeps the search; bank_pick_controller.h)
    lookahead: int = 0                 # Aplite: beats behind the direction FIFO head that may prepare their bank (ACT / PRE only)
    la_max: int = 0                    # Aplite: the most lookahead candidates per direction (0 = all; 1 = one bank-prepare register)
    la_skip_open: int = 0              # Aplite: a beat whose row is already open takes no register turn (MC-051)
    num_queues: int = 0                # GraniteSKU: tag-bound bank queues per direction (MC-051 2026-12-24; 0 = one per bank)
    q_any: bool = False                # GraniteSKU: the num_queues queues take any bank (MC-051 2026-12-31; bank_fifo_store.h q_any)
    q_prep: bool = False               # GraniteSKU: with q_any, the entry behind a front may open its own bank (ACT / PRE only)
    q_sid_gate: bool = False           # GraniteSKU: the read same-id gate at the column across queues (needs axi_ids)
    q_sid_soon: int = 0                # GraniteSKU: with q_sid_gate, a gated column head requests only with at most this many older same-id reads queued (0 = always)
    q_sid_soon_all: bool = False       # GraniteSKU: the q_sid_soon hide covers the head's ACT / PRE too
    q_sid_soon_col: bool = False       # GraniteSKU: ... and only while every older same-id read is its bank's head at its column (pumice's gate-soon)
    q_ar_gate: bool = False            # GraniteSKU: read columns in AR order across queues, any id (ACT / PRE free)
    q_ar_hide: bool = False            # GraniteSKU: as q_ar_gate, the out-of-turn read head hidden (no ACT / PRE either)
    has_age: bool = False              # GraniteSKU: the store's pool age (HAS_AGE, MC-058); False = granite as built
    age_thresh: int = 1                # GraniteSKU: SCHED_POLICY.age_thresh, slots an age-0 head waits before it is aged (1 = at once)
    starve_thresh: int = 0             # GraniteSKU: the PRE courtesy lift (MC-058): 0 = on the aged flag (the RTL), N = after N slots at age 0, -1 = never
    age_top: bool = False              # GraniteSKU: aged requests at the TOP of the select (the 2026-10-25 form); False = the RTL's
                                       #   within-class tie-break
    age_scope: int = 0                 # GraniteSKU: 0 the RTL (main column + row sets and the row lane), 1 not the lane, 2 columns only
    ret_mode: int = 0                  # the read return path (mc_plane_controller.h): 0 none, 1 AR-order ring (mc_axi4_plane RD_RETURN_RING 1),
                                       #   2 per-id ring (retired RTL), 3 issue FIFO + same-id issue order (mc_axi4_plane RD_RETURN_RING 0, mc_store_cam)
    ret_depth: int = 32                # RD_RET_DEPTH: read bursts in flight on the return path
    ret_lat: int = 11                  # MC cycles from a read column to its data in the return buffer
    ret_drain: int = 0                 # MC cycles one read burst holds R (0 = nBL / 2, the DDR2 board's one 64-bit beat per cycle; DDR4 sets 1:
                                       #   its burst is one beat of the 256-bit port); sent to the controller only when non-zero
    tune_as: str = ""                  # run the per-cell direction register of this board config (rhyolite and the _pool128
                                       #   twins: their granite base's, so the A/B is the store alone)
    note: str = ""


CONFIGS = {
    # the ideal FR-FCFS open-page controller with Ramulator's default queues
    "open32": ModelConfig("open32", note="FR-FCFS, open page, 32-deep read and write queues, AllBank refresh"),
    # queues the depth of granite's storage-lite seam (GRANITE_SEAM_N = 8 per direction)
    "open8": ModelConfig("open8", read_buffer=8, write_buffer=8,
                         note="as open32 with 8-deep queues (granite's seam depth)"),
    # the MC-015 pool (GRANITE_NUM_ENTRIES=16 on the board build)
    "open16": ModelConfig("open16", read_buffer=16, write_buffer=16,
                          note="as open32 with 16-deep queues (granite's pool at 16, MC-015)"),
    # close the page after every column access: the board's close_page preset
    "closed32": ModelConfig("closed32", row_policy="closed_cap", cap=1,
                            note="FR-FCFS, close after one column access (auto-precharge), 32-deep queues"),
    # refresh off: how much of a gap is refresh
    "open32_noref": ModelConfig("open32_noref", refresh=False, note="as open32 without refresh"),
    # every constraint rounded up to 2 CK: the granularity of the RTL's MC-cycle timers
    "open32_mc2": ModelConfig("open32_mc2", mc_granular=True,
                              note="as open32 with every timing constraint rounded up to 2 CK (MC-cycle granular, as the RTL counts)"),
}


def _wm(base: str, lo: float, hi: float) -> ModelConfig:
    """MC-013 item 2: the write-drain hysteresis at (lo, hi) on an existing config."""
    b = CONFIGS[base]
    name = f"{base}_wm{int(round(lo * 100)):02d}_{int(round(hi * 100)):02d}"
    return replace(b, name=name, wr_low_wm=lo, wr_high_wm=hi,
                   note=f"as {base} with the write drain entered above {hi:.2f} and left below {lo:.2f} of the write queue")


CONFIGS.update({c.name: c for c in [
    # item 2: write drain -- shallow / deep / late / near-full hysteresis on both queue depths
    _wm("open32", 0.05, 0.25), _wm("open32", 0.40, 0.90), _wm("open32", 0.70, 0.95), _wm("open32", 0.03, 0.97),
    _wm("open8", 0.05, 0.25), _wm("open8", 0.40, 0.90), _wm("open8", 0.70, 0.95), _wm("open8", 0.03, 0.97),
    # item 3: refresh placement -- AllBank refresh staggered across the scope nodes by nREFI / 8 (1560 / 8 CK at
    # 200 MHz CK); one rank is one scope node, so this must reproduce open32 exactly (the check that it does)
    replace(CONFIGS["open32"], name="open32_scatter", scatter_interval=195,
            note="as open32 with AllBank refresh scattered across the refresh-scope nodes (one rank: inert by construction)"),
    # the row-hit-first FR-FCFS upstream ships (a pooled queue that will not preempt an open row's hits)
    replace(CONFIGS["open32"], name="open32_rowhit", scheduler="FRFCFS-RowHit",
            note="as open32 with upstream's FRFCFS-RowHit scheduler (a row hit is never preempted by a row miss)"),
    # item 3: eight refreshes as one burst every 8 tREFI -- what REF_CTRL.refresh_burst would buy if it were live:
    # the same tRFC per tREFI, one row close / reopen per eight refreshes instead of per refresh
    replace(CONFIGS["open32"], name="open32_refburst8", ref_burst=8,
            note="as open32 with the refreshes issued eight at a time every 8 tREFI (the DDR2 postpone credit as one burst)"),
    # item 4: per-bank FIFOs with a round-robin pick (granite's store + pick shape) against the pooled FR-FCFS CAM
    replace(CONFIGS["open32"], name="open32_bankrr", scheduler="BankFIFO-RR",
            note="as open32 with per-bank FIFO queues and a round-robin pick across the ready bank heads (BankFIFO-RR)"),
    replace(CONFIGS["open32"], name="open32_bankrr_col", scheduler="BankFIFO-RR", column_first=True,
            note="as open32_bankrr with a ready column command preferred over a ready row command"),
    replace(CONFIGS["open8"], name="open8_bankrr", scheduler="BankFIFO-RR",
            note="as open8 with per-bank FIFO queues and a round-robin pick across the ready bank heads (BankFIFO-RR)"),
    replace(CONFIGS["open8"], name="open8_bankrr_col", scheduler="BankFIFO-RR", column_first=True,
            note="as open8_bankrr with a ready column command preferred over a ready row command"),
]})


def _peek(base: str, depth: int) -> ModelConfig:
    """MC-016: BankFIFO-RR with column_first and a bank head that yields to a younger row hit within its
    first `depth` entries when the head is a row conflict. depth 0 = the whole queue (an upper bound:
    a per-bank pooled hit-first pick); the name carries the depth (`_2h`, `_4h`, `_allh`)."""
    b = CONFIGS[base]
    d = b.read_buffer if depth == 0 else depth
    tag = "allh" if depth == 0 else f"{depth}h"
    what = ("any younger row hit in the queue" if depth == 0
            else f"a younger row hit among its first {depth} entries")
    return replace(b, name=f"{base}_bankrr_{tag}", scheduler="BankFIFO-RR", column_first=True, peek_depth=d,
                   note=f"as {base}_bankrr_col with a bank head that is a row conflict yielding to {what}")


CONFIGS.update({c.name: c for c in [
    # MC-016: the row-hit-first pooled queue and the strict per-bank FIFO at the 16-deep pool too
    replace(CONFIGS["open8"], name="open8_rowhit", scheduler="FRFCFS-RowHit",
            note="as open8 with upstream's FRFCFS-RowHit scheduler"),
    replace(CONFIGS["open16"], name="open16_rowhit", scheduler="FRFCFS-RowHit",
            note="as open16 with upstream's FRFCFS-RowHit scheduler"),
    replace(CONFIGS["open16"], name="open16_bankrr_col", scheduler="BankFIFO-RR", column_first=True,
            note="as open16 with per-bank FIFO queues, a round-robin pick and a ready column preferred over a ready row"),
    # MC-016: the two-head store (a bank's second entry fires when the head is a row conflict and it is a hit),
    # a four-deep peek, and the whole queue as the per-bank upper bound, at every pool depth
    # 8 and 16 bracket the AXI burst: the trace is one request per beat, so at AxLEN 8 the seven entries
    # behind a head are its own burst's beats (the same row); a hit behind a conflict is at least 8 deep
    _peek("open32", 2), _peek("open32", 4), _peek("open32", 8), _peek("open32", 16), _peek("open32", 0),
    _peek("open16", 2), _peek("open16", 4), _peek("open16", 8), _peek("open16", 0),
    _peek("open8", 2), _peek("open8", 4), _peek("open8", 0),
]})


# ---- MC-018: the SKU and its one-term variants -------------------------------
# The read return path is the AXI4 plane's AR-order ring at the board's depth (granite_char_top: RD_RET_DEPTH 64
# unless GRANITE_RD_RET_DEPTH is defined); every granite config inherits it (MC-053, 2026-12-22).
BOARD_RET_DEPTH = 64
SKU = ModelConfig("granite_sku100", timing_preset="DDR2_GRANITE_SKU100_PX", controller="GraniteSKU",
                  read_buffer=16, write_buffer=16, scheduler="FRFCFS", ret_mode=1, ret_depth=BOARD_RET_DEPTH,
                  note="THE SKU: GraniteSKU controller (bank-FIFO store, pick-core select, direction register, "
                       "row lane, the hybrid page policy -- conflict / history-armed drain auto-precharge, idle "
                       "timeout 2 -- one slot per MC cycle) at pool 16, BANK_CAP_MIXED 6, cap 255, hold-idle 8, on "
                       "the host's phase-exact MC-cycle timings (DDR2_GRANITE_SKU100_PX, the default since "
                       "2026-11-22, MC-020): the board's `defaults` preset")


def _sku(tag: str, note: str, **kw) -> ModelConfig:
    return replace(SKU, name=f"sku_{tag}", note=f"as granite_sku100 with {note}", **kw)


CONFIGS.update({c.name: c for c in [
    SKU,
    # the board's other two presets on the SKU
    # The board's `bank_interleave` preset is the map AND close page: pumice_char.py's ControllerConfig programs
    # SCHEME_BANK_INTERLEAVE with PAGE_POLICY_CLOSE (the open-page interleave is its `open_interleave`, which the
    # SKU campaign did not run). Until 2026-11-17 this config was open page and ISSUE-002's factor of three was
    # that configuration error, not the RTL.
    replace(SKU, name="granite_sku100_bi", addr_map="bank_interleave", page_close=True, page_mode=0,
            note="the SKU with the stream encoded under the board's bank_interleave map (bank_lsb 2) and every "
                 "column auto-precharging (the preset programs PAGE_POLICY_CLOSE, policy_mode 0)"),
    replace(SKU, name="granite_sku100_close", page_close=True, page_mode=0,
            note="the SKU with every column auto-precharging (the board's close_page preset, policy_mode 0)"),
    # the board's open_page preset: pumice_char's ControllerConfig writes PAGE_POLICY_OPEN and policy_mode 0, the
    # legacy flat rule -- close-on-drain everywhere, no history gate, no timeout. Until 2026-11-20 this WAS the
    # model's granite_sku100, standing in for `defaults` too (ISSUE-006)
    replace(SKU, name="granite_sku100_open", page_mode=0,
            note="the SKU under the board's open_page preset: policy_mode 0, the flat close-on-drain auto-precharge "
                 "(the model's only page policy before ISSUE-006)"),
    # the ideal at the SKU's timings: what the timing set alone costs (GenericDDR row-hit-first, pool 16)
    replace(SKU, name="sku_ideal16", controller="GenericDDR", scheduler="FRFCFS-RowHit",
            note="GenericDDR FRFCFS-RowHit at pool 16 on the SKU timing preset: the ideal with the SKU's counters"),
    # one-term variants
    _sku("pool8", "pool 8", read_buffer=8, write_buffer=8),
    _sku("pool24", "pool 24", read_buffer=24, write_buffer=24),
    _sku("pool32", "pool 32", read_buffer=32, write_buffer=32),
    _sku("cap0", "BANK_CAP_MIXED off", bank_cap_mixed=0),
    _sku("cap4", "BANK_CAP_MIXED 4", bank_cap_mixed=4),
    _sku("cap8", "BANK_CAP_MIXED 8", bank_cap_mixed=8),
    _sku("capburst", "BANK_CAP_MIXED once per AXI burst, the burst's other beats exempt (the MC-018 form)", cap_per_beat=False),
    _sku("lag0", "a beat is a schedulable head the slot after its acceptance (the MC-018 form)", admit_lag=0),
    _sku("lag2", "admission lag 2 MC cycles", admit_lag=2),
    _sku("lag6", "admission lag 6 MC cycles", admit_lag=6),
    _sku("reqfull", "a request needs every timer, rank-level too (the MC-018 form: no cap flip to a turnaround-blocked column)",
         req_bank_timing=False),
    # MC-021: the pick pipeline's terms, each changed in turn; the two RTL questions priced in the model
    _sku("la0", "no lookahead and no hint: every hop pays the decode and winner registers", pick_la=0),
    _sku("la1", "lookahead / hint reach of one slot", pick_la=1),
    _sku("la3", "lookahead / hint reach of three slots", pick_la=3),
    _sku("rankok1", "the N+1 global timers before memory-controllers BUG-004 (ACT -> ACT at t_rrd + 1)", rank_ok_lag=1),
    _sku("apactla", "the lookahead arms the ACT after an auto-precharge (RTL question 1)", ap_act_la=True),
    _sku("apstale", "an auto-precharging column's pair is stale after its pick (RTL question 2)", ap_stale=True),
    _sku("hitlag1", "the decode reads the row hit live, the slot after the ACT (the step-3 model)", hit_lag=1),
    _sku("noapfirestale", "the stale mask's fire term before MC-021 step 4: a fired pair masked only when its queue emptied", ap_fire_stale=False),
    _sku("wrfill0", "a write beat is a head record the slot it lands, like a read (the model before MC-021 step 6)", wr_fill_lag=0),
    _sku("closelag0", "a head whose row a PRE closed requests its ACT off the live row image (the model before MC-021 step 8)", close_lag=0),
    _sku("admit3", "one three-slot admission stage on every path (the model before MC-021 step 7: the cap path a slot slow)",
         admit_lag=3, pool_gate_lag=0, cap_gate_lag=0),
    _sku("batch64", "DIR_BATCH_MAX 64", dir_batch_max=64),
    _sku("batch128", "DIR_BATCH_MAX 128", dir_batch_max=128),
    _sku("batch0", "no batch cap", dir_batch_max=0),
    _sku("hold0", "DIR_HOLD_IDLE off", dir_hold_idle=0),
    _sku("hold16", "DIR_HOLD_IDLE 16", dir_hold_idle=16),
    _sku("noown", "DIR_OWNS_ROWS off", dir_owns_rows=False),
    _sku("laneoff", "the row lane off (DUAL_ISSUE 0)", lane=0),
    _sku("lanepre", "the row lane carrying PRE only", lane=1),
    _sku("laneact", "the row lane carrying ACT only", lane=2),
    _sku("laneidle", "the row lane also firing into an idle main slot, live (the alone-firing lane MC-014 cut)", lane_idle=1),
    _sku("rpshared", "the auto-precharge self-close reloading the shared tRP (2 / 2): the RTL before the TIMINGS_RP_AP "
         "fields (MC-020 decision 2)", t_rp_ap_rd=2, t_rp_ap_wr=2),
    _sku("rdprio", "the read-priority direction register (memory-controllers MC-024: no read cap, write holds of 16 "
         "columns, a write turn after 512 starved cycles)", dir_mode=1),
    _sku("norfcblock", "the first ACT after a refresh at the device's tRFC with the lookahead, no tRFC demand block: "
         "the model before memory-controllers MC-023 item 4", rfc_block=False),
    _sku("noaprowlag", "a head of the row the self-close closed requesting its ACT at its timer (fire -> ACT 3): the model "
         "before memory-controllers MC-023 item 1, every close_page read side 10 .. 12.5 percent high", ap_row_lag=0),
    _sku("norefdrain", "one PREab before the REF instead of the RTL's per-bank drain, and the entry behind a head seen the "
         "slot it lands: the model before memory-controllers MC-023 item 4 (2026-11-26)", ref_drain_pb=False, behind_lag=0),
    _sku("noapseq", "the auto-precharge path at the CK-exact DRAM terms alone: the model before the sequenced self-close "
         "(MC-020 decision 2)", ap_seq=False),
    _sku("margin", "the SKU's counters under the one-CK phase margin the host derived until 2026-11-22 (tRC 7, tWR 4, "
         "tWTR 4, tRRD 2, tRFC 14: DDR2_GRANITE_SKU100; the board's JEDEC_PHASE_EXACT=0; MC-020), the self-close "
         "reloading the shared tRP as the margin's host programs it",
         timing_preset="DDR2_GRANITE_SKU100", t_rp_ap_rd=2, t_rp_ap_wr=2),
    _sku("laneidle_reg", "the row lane firing alone one slot after a registered idle main slot, the main's row winner yielding (MC-020)", lane_idle=2),
    _sku("noalt", "no row / column alternation (columns first always)", alternate=False),
    _sku("peek16_pool32", "pool 32 and a 16-deep row-hit peek past a conflicting head", read_buffer=32,
         write_buffer=32, peek_depth=16),
    _sku("peek2", "a two-entry peek (the two-head record as a real lookahead)", peek_depth=2),
    _sku("refburst8", "eight refreshes per burst every 8 tREFI", ref_burst=8),
    _sku("slot1", "a command slot every CK (the one-slot-per-MC-cycle cost; the lane is then moot)", slot_ticks=1),
    _sku("jedec", "the JEDEC CK timings (DDR2_MT47H64M16_400_CL3) instead of the host's MC-cycle counters",
         timing_preset="DDR2_MT47H64M16_400_CL3"),
]})

# ---- the 75 MHz board point (2026-12-19): granite as it is built now --------------------------------------
# The board's char runs since 2026-11-07 are at sys 75 MHz (CK 150). Granite builds the read-priority direction
# register (GRANITE_SCHED_RD_PRIO 1) but selects it at run time (SCHED_POLICY.dir_mode, reset 0 = the symmetric
# register), and the board host leaves the reset value: dir_mode 0. (Until 2026-12-20 this config set dir_mode 1;
# the every suite is single-direction and could not tell, windows mixed_bl8 could: board 201 / 201, the symmetric
# model 202 / 205, read priority 219 / 312.) The four board presets again, and each with the pick core's
# AP_SIBLING_HOLD (the granite option-A step 1 question, 2026-12-19).
SKU75 = replace(SKU, name="granite_sku75", timing_preset="DDR2_GRANITE_SKU75_PX", mc_clk_mhz=75.0, dir_mode=0,
                note="the SKU at the 75 MHz board point (DDR2_GRANITE_SKU75_PX), the symmetric direction register "
                     "(SCHED_POLICY.dir_mode at reset): the board's `defaults` preset as granite is built since "
                     "2026-12-18 (959490acf)")
_SKU75_PRESETS = [
    SKU75,
    replace(SKU75, name="granite_sku75_bi", addr_map="bank_interleave", page_close=True, page_mode=0,
            note="granite_sku75 under the board's bank_interleave preset (bank_lsb 2, close page, policy_mode 0)"),
    replace(SKU75, name="granite_sku75_close", page_close=True, page_mode=0,
            note="granite_sku75 under the board's close_page preset (policy_mode 0)"),
    replace(SKU75, name="granite_sku75_open", page_mode=0,
            note="granite_sku75 under the board's open_page preset (policy_mode 0)"),
]
CONFIGS.update({c.name: c for c in _SKU75_PRESETS})
CONFIGS.update({f"{c.name}_sibhold": replace(c, name=f"{c.name}_sibhold", ap_sibling_hold=True,
                                             note=c.note + "; AP_SIBLING_HOLD on") for c in _SKU75_PRESETS})

# MC-053 step 2: rhyolite beside granite on each 75 MHz board preset, sibling hold off and on. A record is one AXI
# burst, so the beat buffer holds rec_pool bursts (RHY_BEATS = 16 x BL8); granite_*_pool128 is granite with the same
# buffer, to part the record store's effect from the capacity's. No rhyolite RTL exists: read the deltas.
RHY_BEATS = 128
_RHY_BASES = [CONFIGS[n] for n in [c.name for c in _SKU75_PRESETS] + [f"{c.name}_sibhold" for c in _SKU75_PRESETS]]
for _b in _RHY_BASES:
    _tail = _b.name[len("granite_"):]
    for _tag, _g in (("pare", False), ("ms", True)):
        CONFIGS[f"rhy_{_tag}_{_tail}"] = replace(
            _b, name=f"rhy_{_tag}_{_tail}", controller="Rhyolite", axi_ids=True, guard=_g, tune_as=_b.name,
            read_buffer=RHY_BEATS, write_buffer=RHY_BEATS, ret_mode=3,
            note=f"rhyolite ({'MS-PARE, guard on' if _g else 'PARE, guard off'}) on {_b.name}'s scheduler and timings: "
                 f"record FIFO store, 16 records per direction, 2-record bank pairs, the record plane's issue FIFO "
                 f"({BOARD_RET_DEPTH} bursts) with the read same-id gate at pair entry")
        # MC-052 option 1: a ring that takes its tickets at admission, so reads issue in any order and no gate is
        # needed -- the AXI4 plane's AR-order ring (granite's) and the per-id ring (mc_rd_return_ring_id)
        for _rt, _rm, _rn in (("arring", 1, "AR-order ring"), ("idring", 2, "per-id ring")):
            CONFIGS[f"rhy_{_tag}_{_rt}_{_tail}"] = replace(
                CONFIGS[f"rhy_{_tag}_{_tail}"], name=f"rhy_{_tag}_{_rt}_{_tail}", ret_mode=_rm, sid_gate=False,
                note=f"rhyolite ({'MS-PARE' if _g else 'PARE'}) on {_b.name}: record FIFO store, the {_rn} "
                     f"({BOARD_RET_DEPTH} reads, tickets at admission), no same-id gate")
        # the Micro Architect 2026-12-22: same-id order is the scheduler's (the 2026-12-10 ruling); R returns tagged,
        # in issue order (mc_rec_rd_return), the gate at the column as pumice's COLOK, rows free
        CONFIGS[f"rhy_{_tag}_colgate_{_tail}"] = replace(
            CONFIGS[f"rhy_{_tag}_{_tail}"], name=f"rhy_{_tag}_colgate_{_tail}", ret_mode=3, sid_gate=True, sid_col=True,
            note=f"rhyolite ({'MS-PARE' if _g else 'PARE'}) on {_b.name}: record FIFO store, R in issue order "
                 f"(the record plane's FIFO), the same-id gate at the column (ACT / PRE free), pairs entered in id order")
    CONFIGS[f"{_b.name}_pool128"] = replace(_b, name=f"{_b.name}_pool128", read_buffer=RHY_BEATS, write_buffer=RHY_BEATS,
                                            tune_as=_b.name,
                                            note=_b.note + f"; pool {RHY_BEATS} beats per direction (rhyolite's buffer)")
RHY_CONFIGS = [n for n in CONFIGS if n.startswith("rhy_")]

# MC-053 step 3: aplite (MC-051, the budget build) beside granite at pool 16 / 8 / 4 / 2 beats per direction, on
# each 75 MHz board preset with the sibling hold. The direction FIFO store (dir_fifo_store.h): one in-order queue
# per direction, only its oldest beat a head, under granite's scheduler and core. Four variants price the two
# options a budget scheduler would keep or drop: the row lane (lane 3, as granite; 0 = off) and a bank-prepare
# lookahead of APL_LA beats behind the head. granite_*_p<N> is granite at the same pool. No aplite RTL: read deltas.
APL_POOLS = (16, 8, 4, 2)
APL_LA = 4
_APL_VARIANTS = (("apl", 0, 0, "lane off, no lookahead (the baseline)"), ("apl_lane", 3, 0, "the row lane, no lookahead"),
                 ("apl_la", 0, APL_LA, f"lane off, a {APL_LA}-beat bank-prepare lookahead"),
                 ("apl_lane_la", 3, APL_LA, f"the row lane and a {APL_LA}-beat bank-prepare lookahead"))
for _b in [CONFIGS[f"{c.name}_sibhold"] for c in _SKU75_PRESETS]:
    _tail = _b.name[len("granite_"):]
    for _n in APL_POOLS:
        if _n != _b.read_buffer:
            CONFIGS[f"{_b.name}_p{_n}"] = replace(_b, name=f"{_b.name}_p{_n}", read_buffer=_n, write_buffer=_n, tune_as=_b.name,
                                                  note=_b.note + f"; pool {_n} beats per direction")
        for _tag, _lane, _la, _what in _APL_VARIANTS:
            CONFIGS[f"{_tag}_{_tail}_p{_n}"] = replace(
                _b, name=f"{_tag}_{_tail}_p{_n}", controller="Aplite", lane=_lane, lookahead=_la, read_buffer=_n,
                write_buffer=_n, tune_as=_b.name,
                note=f"aplite on {_b.name}'s scheduler and timings: direction FIFO store, pool {_n} beats per "
                     f"direction, {_what}")
# the lookahead's depth, the row lane on (the variant that uses it); APL_LA is apl_lane_la itself
APL_LA_DEPTHS = (2, 8, 16)
for _b in [CONFIGS[f"{c.name}_sibhold"] for c in _SKU75_PRESETS]:
    _tail = _b.name[len("granite_"):]
    for _n in APL_POOLS:
        for _la in APL_LA_DEPTHS:
            _base = CONFIGS[f"apl_lane_la_{_tail}_p{_n}"]
            CONFIGS[f"apl_lane_la{_la}_{_tail}_p{_n}"] = replace(
                _base, name=f"apl_lane_la{_la}_{_tail}_p{_n}", lookahead=_la,
                note=_base.note.replace(f"a {APL_LA}-beat", f"a {_la}-beat"))
# one bank-prepare register: the first beat behind the head in another bank (within 16) is the only candidate
for _b in [CONFIGS[f"{c.name}_sibhold"] for c in _SKU75_PRESETS]:
    _tail = _b.name[len("granite_"):]
    for _n in APL_POOLS:
        for _tag, _lane in (("apl_next", 0), ("apl_lane_next", 3)):
            _base = CONFIGS[f"apl_lane_la_{_tail}_p{_n}"]
            CONFIGS[f"{_tag}_{_tail}_p{_n}"] = replace(
                _base, name=f"{_tag}_{_tail}_p{_n}", lane=_lane, lookahead=16, la_max=1,
                note=f"aplite on {_b.name}'s scheduler and timings: direction FIFO store, pool {_n} beats per direction, "
                     f"{'the row lane' if _lane else 'lane off'}, one bank-prepare register (the next bank within 16 beats)")
# MC-051 step 1, the structure proposed: one (reg) or two (reg2) bank-prepare registers per direction armed APL_LA beats ahead (lookahead
# APL_LA with la_max 1). apl_lane_la shows every distinct bank in its 4-beat window; on BL4 cells that is up to four
# candidates, which one register cannot hold. This prices the register as it would be built.
for _b in [CONFIGS[f"{c.name}_sibhold"] for c in _SKU75_PRESETS]:
    _tail = _b.name[len("granite_"):]
    for _n in APL_POOLS:
        _base = CONFIGS[f"apl_lane_la_{_tail}_p{_n}"]
        CONFIGS[f"apl_lane_reg_{_tail}_p{_n}"] = replace(
            _base, name=f"apl_lane_reg_{_tail}_p{_n}", la_max=1,
            note=_base.note.replace(f"a {APL_LA}-beat bank-prepare lookahead",
                                    f"one bank-prepare register per direction armed {APL_LA} beats ahead"))
        CONFIGS[f"apl_lane_regskip_{_tail}_p{_n}"] = replace(
            _base, name=f"apl_lane_regskip_{_tail}_p{_n}", la_max=1, la_skip_open=1,
            note=_base.note.replace(f"a {APL_LA}-beat bank-prepare lookahead",
                                    f"one bank-prepare register per direction armed {APL_LA} beats ahead, skipping open rows"))
        CONFIGS[f"apl_lane_reg2_{_tail}_p{_n}"] = replace(
            _base, name=f"apl_lane_reg2_{_tail}_p{_n}", la_max=2,
            note=_base.note.replace(f"a {APL_LA}-beat bank-prepare lookahead",
                                    f"two bank-prepare registers per direction armed {APL_LA} beats ahead"))
# MC-051 step 2 redirect (the Micro Architect, 2026-12-24): aplite as granite's per-bank FIFO store with NQ tag-bound
# queues per direction (bank_fifo_store.h num_queues) in place of one per bank: an empty queue binds to the next bank,
# a beat for an unbound bank waits until a queue empties. Pool shared, granite's scheduler, row lane and bank cap.
#   aplq<NQ>_ring  granite's AR-order read return ring (ret_mode 1): reads issue in any order
#   aplq<NQ>_gate  aplite's plain read FIFO (R in issue order, ret_mode 3) with the same-id gate at the column
#   aplq<NQ>_gate_cap0  as _gate with BANK_CAP_MIXED off
#   aplq<NQ>_argate[_cap0]  read columns in AR order across the queues, any id (ACT / PRE free): R in AR order, so the
#                    intake's AR-order FIFO and the narrow pack stand (the RTL's constraint, 2026-12-24)
#   aplq<NQ>_arhide  as _argate, the out-of-turn read head HIDDEN (no ACT / PRE either): what the RTL can build on
#                    granite's lagged store, whose pick runs GATED_ROW only on post-edge records (2026-12-24)
# The trace carries the AXI identity (axi_ids) in every one, so the gate has ids to read.
APLQ_POOLS = (16, 8, 4)
for _b in [CONFIGS[f"{c.name}_sibhold"] for c in _SKU75_PRESETS]:
    _tail = _b.name[len("granite_"):]
    for _n in APLQ_POOLS:
        # MC-051 queue sweep (the Micro Architect, 2026-12-25): 4 to 8 queues per direction, pool 8
        # only (the ruled pool); 8 = one queue per bank, granite's store at pool 8 with the tag rule
        for _nq in ((1, 2, 3, 4, 5, 6, 7, 8) if _n == 8 else (1, 2, 3)):
            for _tag, _rm, _sg, _cap in (("ring", 1, False, _b.bank_cap_mixed), ("gate", 3, True, _b.bank_cap_mixed),
                                         ("gate_cap0", 3, True, 0), ("argate", 1, False, _b.bank_cap_mixed),
                                         ("argate_cap0", 1, False, 0), ("arhide", 1, False, _b.bank_cap_mixed)):
                _nm = f"aplq{_nq}_{_tag}_{_tail}_p{_n}"
                CONFIGS[_nm] = replace(
                    _b, name=_nm, num_queues=_nq, q_sid_gate=_sg, q_ar_gate=_tag.startswith("argate") or _tag == "arhide",
                    q_ar_hide=(_tag == "arhide"), ret_mode=_rm,
                    ret_depth=BOARD_RET_DEPTH,
                    axi_ids=True, bank_cap_mixed=_cap, read_buffer=_n, write_buffer=_n, tune_as=_b.name,
                    note=f"aplite as granite's bank FIFO store with {_nq} tag-bound queue(s) per direction on {_b.name}, "
                         f"pool {_n} beats per direction, "
                         + ("read columns in AR order across queues, the out-of-turn read head hidden, R in AR order"
                            if _tag == "arhide" else
                            "read columns in AR order across queues (the AR-order gate), R in AR order"
                            if _tag.startswith("argate") else
                            "the AR-order return ring" if _rm == 1 else "R in issue order with the same-id column gate")
                         + ("" if _cap else ", BANK_CAP_MIXED off"))
# MC-051 (2026-12-31): the same queues with no bank tag -- a beat joins the queue that holds its bank, else the shortest,
# and is never refused for a queue; each entry stores its bank and only a queue's front is a head.
#   apla<NQ>_ring / _gate   as aplq's (the return ring / the plain read FIFO with the same-id gate)
#   apla<NQ>_ring_prep / _gate_prep   the entry behind a front may open its own bank (ACT / PRE only)
for _b in [CONFIGS[f"{c.name}_sibhold"] for c in _SKU75_PRESETS]:
    _tail = _b.name[len("granite_"):]
    for _nq in (1, 2, 3):
        for _ret in ("ring", "gate"):
            for _prep in (False, True):
                _q = CONFIGS[f"aplq{_nq}_{_ret}_{_tail}_p8"]
                _nm = f"apla{_nq}_{_ret}{'_prep' if _prep else ''}_{_tail}_p8"
                CONFIGS[_nm] = replace(
                    _q, name=_nm, q_any=True, q_prep=_prep,
                    note=_q.note.replace("tag-bound queue(s)", "any-bank queue(s)")
                         + (", the entry behind a front may open its own bank" if _prep else ""))
APL_CONFIGS = [n for n in CONFIGS if n.startswith(("apl_", "aplq", "apla"))]

# MC-058 (the Micro Architect, 2026-12-25): oldest-first ACROSS the bank queues. Granite builds HAS_AGE 0, so the pick
# round-robins over the pairs of a class and the oldest head waits behind the rotor. The pool age (one rank space over
# both directions: 0 into an empty pool, else the largest live age + 1, every column issued steps every age toward 0),
# with the age-0 heads masked in and round-robin among them, on each 75 MHz board preset with sibling hold:
#   <base>_age1     the RTL as built at age_thresh 1: the mask refines the set the class choice left (and the row lane's)
#   <base>_age1top  the mask at the TOP of the select (the 2026-10-25 form): an aged request beats direction and alternation
#   <base>_age16    age_thresh 16, the bound measured neutral on 2026-10-29 (granite TASK-003 item 5), for reference
#   <base>_age1nl   as _age1, the row lane round-robin (age_scope 1): the RTL feeds the lane the main row select's aged set,
#                   so both pick the oldest head's ACT and the lane never fires (bank_interleave col_major: lane_act 0)
#   <base>_age1col  as _age1, the column sets only (age_scope 2): row commands round-robin in the main select and the lane
for _b in [CONFIGS[f"{c.name}_sibhold"] for c in _SKU75_PRESETS]:
    for _tag, _th, _top, _sc, _desc in (
            ("age1", 1, False, 0, "the age-0 mask inside the class (the RTL at age_thresh 1)"),
            ("age1top", 1, True, 0, "the age-0 mask at the top of the select"),
            ("age16", 16, False, 0, "the age-0 mask inside the class after 16 slots at age 0"),
            ("age1nl", 1, False, 1, "the age-0 mask inside the class, not in the row lane"),
            ("age1col", 1, False, 2, "the age-0 mask on the column sets only")):
        CONFIGS[f"{_b.name}_{_tag}"] = replace(_b, name=f"{_b.name}_{_tag}", has_age=True, age_thresh=_th, age_top=_top,
                                               age_scope=_sc, tune_as=_b.name, note=_b.note + f"; pool age on, {_desc}")
# MC-058 RTL A/B (2026-12-25): the RTL's aged flag also lifts the PRE courtesy (a miss holding its close while the
# other direction hits the open row), so at age_thresh 1 the oldest miss closes rows the other streams still use
# (RTL concurrent col_major_bl8: ACT 778 -> 2,334, demand PRE 12 -> 1,568, 356 -> 154 MB/s). The model lacked that
# term until now. The split: age 0 is the tie-break only, the courtesy lifted after N slots at age 0 (-1 = never).
#   <base>_age1nl_s<N>   as _age1nl, starve_thresh N
for _b in [CONFIGS[f"{c.name}_sibhold"] for c in _SKU75_PRESETS]:
    for _st, _tag in ((16, "s16"), (64, "s64"), (255, "s255"), (-1, "snever")):
        _nm = f"{_b.name}_age1nl_{_tag}"
        CONFIGS[_nm] = replace(CONFIGS[f"{_b.name}_age1nl"], name=_nm, starve_thresh=_st,
                               note=CONFIGS[f"{_b.name}_age1nl"].note + f"; the PRE courtesy lifted "
                               + ("never" if _st < 0 else f"after {_st} slots at age 0"))
# The Micro Architect's ruling (2026-12-25): granite builds HAS_AGE 1 with age_thresh resetting to 4, the row lane
# and the PRE courtesy blind to age (LANE_AGED 0, PRE_COURTESY_AGED 0). RTL arm C on the 285-cell suite at 4: 0.999x
# bandwidth, 0.955x read latency mean against HAS_AGE 0.
#   <base>_age4nl_snever   granite as built from 2026-12-25
for _b in [CONFIGS[f"{c.name}_sibhold"] for c in _SKU75_PRESETS]:
    _nm = f"{_b.name}_age4nl_snever"
    CONFIGS[_nm] = replace(CONFIGS[f"{_b.name}_age1nl_snever"], name=_nm, age_thresh=4,
                           note=_b.note + "; pool age on at age_thresh 4, not in the row lane, the PRE courtesy never "
                           "lifted (granite's default from 2026-12-25)")
# MC-059 (the Micro Architect, 2026-12-22 ruling applied to granite and gabbro, 2026-12-27): the read return ring
# goes. The id is issued with the read and comes back with the data; R leaves in issue order through a plain FIFO
# (ret_mode 3), and same-id reads issue in AR order by the same-id gate at the column (q_sid_gate).
#   <base>_age4nl_snever_ids      granite as built (AR-order ring), on the trace that carries the AXI ids
#   <base>_age4nl_snever_retfifo  the ring removed: issue-order return FIFO + the same-id column gate
for _b in [CONFIGS[f"{c.name}_sibhold_age4nl_snever"] for c in _SKU75_PRESETS]:
    CONFIGS[f"{_b.name}_ids"] = replace(_b, name=f"{_b.name}_ids", axi_ids=True, tune_as=_b.tune_as or _b.name,
                                        note=_b.note + "; the trace carrying the AXI ids (the ring baseline)")
    CONFIGS[f"{_b.name}_retfifo"] = replace(_b, name=f"{_b.name}_retfifo", axi_ids=True, ret_mode=3, q_sid_gate=True,
                                            tune_as=_b.tune_as or _b.name,
                                            note=_b.note + "; the read return ring removed: R in issue order through "
                                            "a plain FIFO, same-id reads held to AR order by the column gate")
    for _n in (1, 2, 3, 4, 7):
        CONFIGS[f"{_b.name}_retfifo_soon{_n}"] = replace(CONFIGS[f"{_b.name}_retfifo"], name=f"{_b.name}_retfifo_soon{_n}",
                                                         q_sid_soon=_n)
        CONFIGS[f"{_b.name}_retfifo_gs{_n}"] = replace(CONFIGS[f"{_b.name}_retfifo"], name=f"{_b.name}_retfifo_gs{_n}",
                                                       q_sid_soon=_n, q_sid_soon_col=True)
        CONFIGS[f"{_b.name}_retfifo_all{_n}"] = replace(CONFIGS[f"{_b.name}_retfifo"], name=f"{_b.name}_retfifo_all{_n}",
                                                        q_sid_soon=_n, q_sid_soon_all=True)
RETFIFO_CONFIGS = [n for n in CONFIGS if n.endswith("_ids") or "_retfifo" in n]
AGE_CONFIGS = [n for n in CONFIGS if re.search(r"_age(1(top|nl|col)?(_s\w+)?|16|4nl_snever)$", n)]

# MC-053 step 4: pumice (the record store, mc_store_cam) on each 75 MHz board preset, as the board builds it
# (ddr2_char_top: 16 records per direction, N_SRAM_SLOTS 16 write bursts, RD_RET_DEPTH 64, the row lane, close on
# drain, the FPGA SKU's combiners and snarf off). pumice_core forces the BANK_PICK knobs whatever its parameters say
# (BP_AP_SIBLING_HOLD, BP_AP_DRAIN_ARMED, BP_DRAIN_CLOSE_ARMED; PP_OPEN_DRAIN_ARM 1), and its page policy resets to
# policy_mode 3 with tr_init 0 (fixed_open with no idle timer: open page plus the armed close on drain), which is
# what the `defaults` preset leaves. The board host programs no per-cell direction register on pumice (cell_tuning:
# pumice has no dir_mode field), so no tune_as. Checked against the sku75b21 board.
PUMICE_WR_SLOTS = 16
for _b in _SKU75_PRESETS:
    _tail = _b.name[len("granite_"):]
    _page = dict(page_mode=3, tr_init=0) if _tail == "sku75" else {}
    CONFIGS[f"pumice_{_tail}"] = replace(
        _b, name=f"pumice_{_tail}", controller="Pumice", axi_ids=True, rec_lock=True, ret_mode=3,
        ret_depth=BOARD_RET_DEPTH, read_buffer=RHY_BEATS, write_buffer=PUMICE_WR_SLOTS, rec_pool=16, tune_as="",
        ap_sibling_hold=True, ap_drain_armed=True, drain_close_armed=True, open_drain_arm=True, row_fire_stale=True,
        **_page,
        note=f"pumice on {_b.name}'s timings and page preset: the record store (CAM mode, row hit first, the same-id "
             f"gate at the column), the record lock, R in issue order ({BOARD_RET_DEPTH} bursts), 16 records per "
             f"direction, {PUMICE_WR_SLOTS} write-data burst slots, pumice_core's forced pick knobs (sibling hold, "
             f"drain-armed close, row-fire stale)" + (", page mode 3 tr_init 0 (the RDL reset)" if _page else ""))
PUMICE_CONFIGS = [n for n in CONFIGS if n.startswith("pumice_")]

# ---- MC-066 (2026-12-31): diorite, the DDR4 model --------------------------------------------------------------------
# Priced, not board-calibrated: no DDR4 board exists, and the model's pick / timer / page-policy terms were fitted to the DDR2
# board. diorite is granite's core on the shared DFI 4.0 plane, so the base is granite as built from 2026-12-25 (the 75 MHz
# board config with sibling hold, HAS_AGE 1 at age_thresh 4 not in the lane, the PRE courtesy never lifted: `_age4nl_snever`)
# with what the DDR4 build changes, from diorite_pkg.sv / diorite_sched_cfg.svh / diorite_core.sv:
#   pool 16 beats per direction (CFG_NUM_ENTRIES) and 8-deep bank queues (BANK_FIFO_DEPTH 8): read_buffer / write_buffer 16, bank_depth 8
#   MC 200 MHz over DDR4-1600 (DIORITE_ACLK_MHZ 200, DIORITE_DFI_MHZ 800): DFI 1:4, slot_ticks 4, 4 CK per MC cycle
#   the read return ring at RD_RET_DEPTH 32 (the ring stays, the Micro Architect 2026-12-27): ret_mode 1, ret_depth 32
#   R drains one burst per MC cycle (ret_drain 1): the plane's default is nBL / 2, the DDR2 board's 64-bit beat, which would
#     hold a DDR4 burst's R for two cycles though it is one 256-bit beat
#   the self-close tRP the shared tRP (the DDR2 TIMINGS_RP_AP counters are the host's phase-exact DDR2 derivation)
#   no per-cell direction register (tune_as empty: that table is the DDR2 board's)
#   CFG_DUAL_ISSUE 0 = lane 0, the build; lanes 1..3 are the MC-066 step 2 question
# One transaction = one 32-byte DDR4 burst (BL8 on a 32-bit channel) = one beat of the 256-bit AXI port (DDR4_FAMILY).
DIORITE_BINS = {"1600K": 200.0, "1600J": 200.0, "1600L": 200.0, "2400R": 300.0}   # speed bin -> MC MHz (CK = 4 x MC)
DIORITE_PRESETS = {                                    # the board host's page / map presets, on the DDR4 stream
    "defaults": {},
    "close": dict(page_close=True, page_mode=0),
    "open": dict(page_mode=0),
    "bi": dict(addr_map="bank_interleave", page_close=True, page_mode=0),
}
DIORITE_LANES = {"lane0": dict(lane=0), "lane1": dict(lane=1), "lane2": dict(lane=2), "lane3": dict(lane=3),
                 "lane3idle": dict(lane=3, lane_idle=1)}
# The row lane puts its command on the pins one CK after the slot tick the pick chose it on. The DDR2 presets carry that phase
# in their counters (the host's phase-exact derivation); the DDR4 presets are plain JEDEC CK, so the default here tells the device
# the physical CK (lane_phys: every constraint then holds on the pins). `<lane>s` is the DDR2 convention, the slot tick: the
# optimistic bound, which the command checker shows one CK short on the pins at tRAS / tRCD / tRRD that fall on a slot multiple.
DIORITE = replace(CONFIGS["granite_sku75_sibhold_age4nl_snever"], name="diorite_1600k_defaults_lane3", dram="DDR4",
                  org_preset="DDR4_4Gb_x8_w32", timing_preset="DDR4_1600K", slot_ticks=4, mc_clk_mhz=200.0,
                  read_buffer=16, write_buffer=16, bank_depth=8, ret_mode=1, ret_depth=32, ret_lat=12, ret_drain=1,
                  t_rp_ap_rd=-1, t_rp_ap_wr=-1, tune_as="", lane=3, lane_idle=0, lane_phys=True,
                  note="diorite (DDR4-1600K, x8 x4 = 32 bit, 16 banks, MC 200 MHz DFI 1:4): granite as built, pool 16, 8-deep bank "
                       "queues, the row lane on (priced, not board-calibrated)")
for _bin, _mhz in DIORITE_BINS.items():
    for _pre, _pkw in DIORITE_PRESETS.items():
        for _ln, _lkw in DIORITE_LANES.items():
            for _bg in BANK_GROUP_ORDERS:
                for _conv in ("", "s"):
                    if _conv and _ln == "lane0":
                        continue
                    _nm = f"diorite_{_bin.lower()}_{_pre}_{_ln}{_conv}" + ("_bgh" if _bg == "bg_high" else "")
                    CONFIGS[_nm] = replace(
                        DIORITE, name=_nm, timing_preset=f"DDR4_{_bin}", mc_clk_mhz=_mhz, bg_order=_bg, **_pkw, **_lkw,
                        lane_phys=not _conv,
                        note=f"diorite DDR4-{_bin} (MC {_mhz:g} MHz), {_pre} preset, row {_ln}"
                             + (", the lane's command told the slot tick (the DDR2 convention)" if _conv else "") + ", "
                             + ("the bank within the group in the low bank bits (mc_addr_mapper's order)" if _bg == "bg_high"
                                else "the bank group in the low bank bits (Ramulator's order)") + "; priced, not board-calibrated")
DIORITE_CONFIGS = [n for n in CONFIGS if n.startswith("diorite_")]

SKU_VARIANTS = [c for c in CONFIGS if c.startswith("sku_")]


def _mc_granular_class(base):
    """A DDR2 variant whose constraint latencies round up to 2 CK (Ramulator's
    command_slot_cycles). It keeps the base class's name because the C++ side
    is keyed by it and nothing here is codegen'd; it is the RTL's MC-cycle
    counter granularity (DFI 1:2), not a different device."""
    attrs = {"name": base.name, "command_slot_cycles": 2, "__doc__": "DDR2 at 2 CK constraint granularity"}
    cls = type(base.__name__ + "_MC2", (base,), attrs)
    cls.org_presets = base.org_presets
    cls.timing_presets = base.timing_presets
    return cls


def _ref_burst_class(base, n: int):
    """A DDR2 variant whose refresh is n REFab back to back every n tREFI: nRFC and nREFI
    both scaled by n (the class resolves them from the density, so the override lands after
    that). The REF->ACT->RD reopen then happens once per n refreshes; the bus time in REF is
    unchanged. It is the DDR2 postpone credit (JESD79-2F: up to 8 REFs) spent as one burst."""
    def resolve_secondary_timings(cls, timing_dict, org_dict):
        base.resolve_secondary_timings.__func__(cls, timing_dict, org_dict)
        timing_dict["nRFC"] *= n
        timing_dict["nREFI"] *= n
    attrs = {"name": base.name, "resolve_secondary_timings": classmethod(resolve_secondary_timings),
             "__doc__": f"DDR2 with {n} refreshes per burst"}
    cls = type(base.__name__ + f"_REFx{n}", (base,), attrs)
    cls.org_presets = base.org_presets
    cls.timing_presets = base.timing_presets
    return cls


def _sku_param_overrides() -> dict:
    """GRANITE_SKU_PARAMS="t_rp_ap_rd=2,t_rp_ap_wr=2": GraniteSKU controller knobs overridden for this run on
    whatever config is named (MC-020 decision 2 priced the RTL before the TIMINGS_RP_AP fields on the four
    SKU configs this way). Values are ints, or true / false for a bool knob; unset = the config's own."""
    spec = os.environ.get("GRANITE_SKU_PARAMS", "")
    out: dict = {}
    for kv in filter(None, (x.strip() for x in spec.split(","))):
        k, v = (x.strip() for x in kv.split("=", 1))
        out[k] = (v.lower() == "true") if v.lower() in ("true", "false") else int(v, 0)
    return out


def _sku_debug_params() -> dict:
    """GRANITE_SKU_DEBUG=<from_ck>:<to_ck> prints the GraniteSKU controller's slot state, picks, lane
    loads and holds between those CK, and every direction flip of the run, on stdout; unset = silent."""
    spec = os.environ.get("GRANITE_SKU_DEBUG", "")
    if not spec:
        return {}
    lo, hi = (int(x, 0) for x in spec.split(":"))
    return {"debug": True, "debug_from": lo, "debug_to": hi}


def build_sim(cfg: ModelConfig, trace_path: str, *, bl8: bool = False, split: bool = False):
    import ramulator  # noqa: WPS433  (vendor module)

    fam = FAMILIES[cfg.dram]
    if fam.name == "DDR2":
        dram_cls = ramulator.dram.DDR2_BL8 if bl8 else ramulator.dram.DDR2
        if cfg.mc_granular:
            dram_cls = _mc_granular_class(dram_cls)
        if cfg.ref_burst > 1:
            dram_cls = _ref_burst_class(dram_cls, cfg.ref_burst)
    elif fam.name == "DDR4":
        # the overlay's 32-bit-channel DDR4 (ddr4_x32.py); the DDR2-only variants have no DDR4 form here
        if bl8 or cfg.mc_granular or cfg.ref_burst > 1:
            raise ValueError(f"{cfg.name}: bl8 / mc_granular / ref_burst are DDR2 variants")
        dram_cls = ramulator.dram.DDR4_X32
    else:
        raise ValueError(f"{cfg.name}: unknown dram family {cfg.dram!r}")
    # GRANITE_TIMING_PRESET=<name>: run a config on another timing preset (MC-020 priced the phase-exact
    # counters this way before they became the SKU's; DDR2_GRANITE_SKU100 is the margin set, a board run
    # made with JEDEC_PHASE_EXACT=0)
    dram = dram_cls(org_preset=cfg.org_preset,
                    timing_preset=os.environ.get("GRANITE_TIMING_PRESET", "") or cfg.timing_preset)
    if cfg.row_policy == "open":
        row_policy = ramulator.row_policy.Open()
    elif cfg.row_policy == "closed_cap":
        row_policy = ramulator.row_policy.ClosedCAP(cap=cfg.cap)
    else:
        raise ValueError(cfg.row_policy)
    refresh = (ramulator.refresh_manager.AllBank(scope="Rank", scatter_interval=cfg.scatter_interval)
               if cfg.refresh else ramulator.refresh_manager.NoRefresh())
    if cfg.scheduler == "BankFIFO-RR":
        # the overlay's scheduler (overlay/src/.../scheduler/impl/bank_fifo_rr.cpp); codegen names the class
        scheduler = ramulator.scheduler.BankFIFORR(column_first=cfg.column_first, peek_depth=cfg.peek_depth)
    else:
        scheduler = {"FRFCFS": ramulator.scheduler.FRFCFS,
                     "FRFCFS-RowHit": ramulator.scheduler.FRFCFSRowHit}[cfg.scheduler]()
    if cfg.controller in ("GraniteSKU", "Rhyolite", "Aplite", "Pumice"):
        # the overlay's SKU controller (granite_sku_controller.cpp); it picks for itself, so the scheduler and
        # row policy children are the required placeholders and inert
        # the config's knobs, then GRANITE_SKU_PARAMS over them (a run of any config with a knob overridden)
        sku_kw = dict(
            dram=dram, scheduler=scheduler, refresh_manager=refresh, row_policy=row_policy,
            addr_mapper=ramulator.addr_mapper.RoBaRaCoCh(),
            read_buffer_size=cfg.read_buffer, write_buffer_size=cfg.write_buffer,
            slot_ticks=cfg.slot_ticks, admit_lag=cfg.admit_lag, pool_gate_lag=cfg.pool_gate_lag,
            dir_batch_max=cfg.dir_batch_max,
            dir_hold_idle=cfg.dir_hold_idle, dir_owns_rows=cfg.dir_owns_rows, lane=cfg.lane, lane_idle=cfg.lane_idle,
            close_on_drain=cfg.close_on_drain, alternate=cfg.alternate, page_close=cfg.page_close, ap_sibling_hold=cfg.ap_sibling_hold,
            ap_drain_armed=cfg.ap_drain_armed, drain_close_armed=cfg.drain_close_armed, open_drain_arm=cfg.open_drain_arm,
            row_fire_stale=cfg.row_fire_stale,
            lane_avoid_main=cfg.lane_avoid_main,
            page_mode=cfg.page_mode, tr_init=cfg.tr_init,
            ret_mode=cfg.ret_mode, ret_depth=cfg.ret_depth, ret_lat=cfg.ret_lat, rec_lock=cfg.rec_lock,
            req_bank_timing=cfg.req_bank_timing,
            pick_la=cfg.pick_la, rank_ok_lag=cfg.rank_ok_lag, ap_act_la=cfg.ap_act_la, ap_stale=cfg.ap_stale,
            hit_lag=cfg.hit_lag, ap_fire_stale=cfg.ap_fire_stale, wr_fill_lag=cfg.wr_fill_lag, close_lag=cfg.close_lag,
            ap_seq=cfg.ap_seq, t_rp_ap_rd=cfg.t_rp_ap_rd, t_rp_ap_wr=cfg.t_rp_ap_wr, rfc_block=cfg.rfc_block,
            ap_row_lag=cfg.ap_row_lag, ref_drain_pb=cfg.ref_drain_pb,
            dir_mode=cfg.dir_mode, wr_starve=cfg.wr_starve, wr_burst=cfg.wr_burst,
            **_sku_debug_params(),
        )
        if cfg.cmd_log:
            sku_kw["cmd_log"] = cfg.cmd_log
        if cfg.lane_phys:
            sku_kw["lane_phys"] = True
        if cfg.ret_drain:
            sku_kw["ret_drain"] = cfg.ret_drain
        if cfg.controller == "GraniteSKU":
            # the bank-FIFO store's own knobs
            if cfg.bank_depth:
                sku_kw["bank_depth"] = cfg.bank_depth
            sku_kw.update(bank_cap_mixed=cfg.bank_cap_mixed, cap_per_beat=cfg.cap_per_beat, cap_gate_lag=cfg.cap_gate_lag,
                          peek_depth=cfg.peek_depth, behind_lag=cfg.behind_lag, num_queues=cfg.num_queues,
                          q_any=cfg.q_any, q_prep=cfg.q_prep,
                          sid_gate=cfg.q_sid_gate, sid_soon=cfg.q_sid_soon, sid_soon_all=cfg.q_sid_soon_all, sid_soon_col=cfg.q_sid_soon_col, ar_gate=cfg.q_ar_gate, ar_hide=cfg.q_ar_hide,
                          has_age=cfg.has_age, age_thresh=cfg.age_thresh, starve_thresh=cfg.starve_thresh, age_top=cfg.age_top, age_scope=cfg.age_scope)
            sku_kw.update(_sku_param_overrides())
            ctrl = ramulator.controller.GraniteSKU(**sku_kw)
        elif cfg.controller == "Pumice":
            # the record store in its CAM mode (pumice_controller.cpp)
            sku_kw.update(rec_pool=cfg.rec_pool, pair_lag=cfg.pair_lag, gsoon=cfg.gsoon)
            sku_kw.update(_sku_param_overrides())
            ctrl = ramulator.controller.Pumice(**sku_kw)
        elif cfg.controller == "Aplite":
            # the direction FIFO store's (dir_fifo_store.h)
            sku_kw.update(lookahead=cfg.lookahead, la_max=cfg.la_max, la_skip_open=cfg.la_skip_open)
            sku_kw.update(_sku_param_overrides())
            ctrl = ramulator.controller.Aplite(**sku_kw)
        else:
            # the record FIFO store's (record_fifo_store.h)
            sku_kw.update(rec_pool=cfg.rec_pool, pair_depth=cfg.pair_depth, guard=cfg.guard, sid_gate=cfg.sid_gate, sid_col=cfg.sid_col,
                          scan_per_slot=cfg.scan_per_slot, pair_lag=cfg.pair_lag)
            sku_kw.update(_sku_param_overrides())
            ctrl = ramulator.controller.Rhyolite(**sku_kw)
    else:
        ctrl = ramulator.controller.GenericDDR(
            dram=dram, scheduler=scheduler, refresh_manager=refresh, row_policy=row_policy,
            addr_mapper=ramulator.addr_mapper.RoBaRaCoCh(),
            read_buffer_size=cfg.read_buffer, write_buffer_size=cfg.write_buffer,
            wr_low_watermark=cfg.wr_low_wm, wr_high_watermark=cfg.wr_high_wm,
        )
    # frontend = the MC clock (one AXI beat per tick), memory system = CK at 2x
    # GRANITE_GO_OFFSET=<ticks>: the GO against the model's refresh phase (MC-021 item 3; 0 = the run starts at GO)
    frontend = ramulator.frontend.TimedLoadStoreTrace(clock_ratio=1, path=trace_path, split_directions=split,
                                                      start_tick=int(os.environ.get("GRANITE_GO_OFFSET", "0"), 0))
    mem = ramulator.memory_system.GenericDRAM(
        clock_ratio=fam.ck_per_mc, controllers=[ctrl],
        channel_mapper=ramulator.channel_mapper.CacheLineInterleave())
    return ramulator.Simulation(frontend, mem)


# ---------------------------------------------------------------------------
# Running one scenario: a write pass and a read pass (concurrent for `mixed`)
# ---------------------------------------------------------------------------

CSV_FIELDS = [
    "config", "scenario", "family", "burst_len", "txn_count", "threads", "bytes_moved", "clk_mhz",
    "wr_cycles", "wr_bw_mb_s", "rd_cycles", "rd_bw_mb_s", "rd_avg_latency_cyc",
    "wr_row_hits", "wr_row_misses", "wr_row_conflicts",
    "rd_row_hits", "rd_row_misses", "rd_row_conflicts",
    "wr_coalesced", "rd_forwarded", "wr_stall_ticks", "rd_stall_ticks",
    # MC-018: the SKU controller's own counters (0 / empty on GenericDDR). Latencies are MC cycles.
    "rd_lat_max", "wr_wait_max", "dir_flips", "zero_col_turns", "lane_act", "lane_pre", "to_pre", "cap_refused",
    "slot_col_pct", "slot_row_pct",
    # MC-024: the write MB/s while the reads hold the bus (mixed only): the writes completed by the last
    # read completion over the window up to it. wr_bw_mb_s is the write window, which includes any
    # writes-only tail after the reads end.
    "wr_bw_rd_live_mb_s", "elapsed_s", "notes",
    # MC-066: bank-group devices only (empty on DDR2): consecutive ACTs / columns to the same group (tRRD_L / tCCD_L bind)
    # against another group (S), and the row lane's ACTs that followed an ACT of the same group
    "act_same_group", "act_diff_group", "col_same_group", "col_diff_group", "lane_act_same_group",
]
GROUP_COLS = {"act_same_group": "sku_act_same_group", "act_diff_group": "sku_act_diff_group",
              "col_same_group": "sku_col_same_group", "col_diff_group": "sku_col_diff_group",
              "lane_act_same_group": "sku_lane_act_same_group"}


def _sku_cols(c: dict, tag: str = "") -> dict:
    """The GraniteSKU counters of one pass (empty strings on a controller without them)."""
    if "sku_slots" not in c:
        return dict(rd_lat_max="", wr_wait_max="", dir_flips="", zero_col_turns="", lane_act="", lane_pre="",
                    to_pre="", cap_refused="", slot_col_pct="", slot_row_pct="")
    slots = max(int(c["sku_slots"]), 1)
    groups = {k: c[v] for k, v in GROUP_COLS.items()} if "sku_act_same_group" in c else {}
    return dict(**groups, rd_lat_max=round(c["sku_max_read_latency"] / _ck_per_mc(), 1), wr_wait_max=round(c["sku_max_write_wait"] / _ck_per_mc(), 1),
                dir_flips=c["sku_dir_flips"], zero_col_turns=c["sku_zero_col_turns"],
                lane_act=c["sku_lane_act"], lane_pre=c["sku_lane_pre"], to_pre=c.get("sku_to_pre", 0),
                cap_refused=c.get("sku_cap_refused", c.get("rec_pool_refused", 0)),   # rhyolite: pool refusals
                slot_col_pct=round(100.0 * c["sku_main_col"] / slots, 1),
                slot_row_pct=round(100.0 * c["sku_main_row"] / slots, 1))


def _window(fe: dict, kind: str) -> int:
    first, last = fe[f"{kind}_first_send_tick"], fe[f"{kind}_last_complete_tick"]
    return max(int(last) - int(first), 0)


def _wr_bw_rd_live(fe: dict, wr_bytes: int) -> float:
    """MC-024: the write MB/s up to the last read completion (the share the writes get while reads hold
    the bus), from the frontend's writes_at_read_last; the window starts at the first write sent. When
    the writes finish first they were never held behind live reads, and it is their own window."""
    done = int(fe.get("num_writes_completed", 0))
    if not done or "writes_at_read_last" not in fe:
        return 0.0
    if int(fe["write_last_complete_tick"]) <= int(fe["read_last_complete_tick"]):
        return _bw(wr_bytes, _window(fe, "write"))      # the writes finished first: their own window
    live_bytes = wr_bytes * int(fe["writes_at_read_last"]) // done
    return _bw(live_bytes, max(int(fe["read_last_complete_tick"]) - int(fe["write_first_send_tick"]), 0))


_MC_MHZ = [MC_CLK_MHZ]   # the clock of the config being run (set by run_scenario / run_trace_files)


def _bw(bytes_moved: int, cycles: int) -> float:
    return round(bytes_moved / cycles * _MC_MHZ[0], 2) if cycles else 0.0


def run_pass(cfg: ModelConfig, trace_path: str, *, split: bool = False) -> Tuple[dict, dict]:
    sim = build_sim(cfg, trace_path, split=split)
    sim.run()
    st = sim.stats
    ctrl = st["memory_system"]["controller"]
    if os.environ.get("GRANITE_SKU_STATS"):
        # GRANITE_SKU_STATS=1: every controller counter of the pass on stdout (a stall hunt's first look)
        print(f"  [stats {os.path.basename(trace_path)}] " +
              " ".join(f"{k}={v}" for k, v in sorted(ctrl.items()) if not isinstance(v, (dict, list))), flush=True)
    return st["frontend"], ctrl


def _both_dirs_row(fe: dict, c: dict) -> dict:
    """The CSV columns of ONE pass that carried both directions (the mixed family, a captured trace)."""
    return dict(wr_cycles=_window(fe, "write"), rd_cycles=_window(fe, "read"),
                rd_avg_latency_cyc=round(c["avg_read_latency"] / _ck_per_mc(), 2),
                wr_row_hits=c["write_row_hits"], wr_row_misses=c["write_row_misses"],
                wr_row_conflicts=c["write_row_conflicts"],
                rd_row_hits=c["read_row_hits"], rd_row_misses=c["read_row_misses"],
                rd_row_conflicts=c["read_row_conflicts"],
                wr_coalesced=c["num_write_reqs_coalesced"], rd_forwarded=c["num_read_reqs_forwarded"],
                wr_stall_ticks=fe["stall_ticks"], rd_stall_ticks=fe["stall_ticks"], **_sku_cols(c))


def _two_pass_row(wr: Tuple[dict, dict], rd: Tuple[dict, dict]) -> dict:
    """The CSV columns of a write pass and a read pass run separately (the stride families)."""
    (wfe, wc), (rfe, rc) = wr, rd
    return dict(wr_cycles=_window(wfe, "write"), rd_cycles=_window(rfe, "read"),
                rd_avg_latency_cyc=round(rc["avg_read_latency"] / _ck_per_mc(), 2),
                wr_row_hits=wc["write_row_hits"], wr_row_misses=wc["write_row_misses"],
                wr_row_conflicts=wc["write_row_conflicts"],
                rd_row_hits=rc["read_row_hits"], rd_row_misses=rc["read_row_misses"],
                rd_row_conflicts=rc["read_row_conflicts"],
                wr_coalesced=wc["num_write_reqs_coalesced"], rd_forwarded=rc["num_read_reqs_forwarded"],
                wr_stall_ticks=wfe["stall_ticks"], rd_stall_ticks=rfe["stall_ticks"], **_two_pass_sku(wc, rc))


def _two_pass_sku(wc: dict, rc: dict) -> dict:
    """SKU counters of two single-direction passes: the read pass's latency and slot shares (the pass the
    rd_* columns describe), the write pass's wait, the two passes' lane and flip counts summed."""
    w, r = _sku_cols(wc), _sku_cols(rc)
    if r["rd_lat_max"] == "":
        return r
    groups = {k: w[k] + r[k] for k in GROUP_COLS if k in r}
    return dict(**groups, rd_lat_max=r["rd_lat_max"], wr_wait_max=w["wr_wait_max"],
                dir_flips=w["dir_flips"] + r["dir_flips"], zero_col_turns=w["zero_col_turns"] + r["zero_col_turns"],
                lane_act=w["lane_act"] + r["lane_act"], lane_pre=w["lane_pre"] + r["lane_pre"],
                to_pre=w["to_pre"] + r["to_pre"], cap_refused=w["cap_refused"] + r["cap_refused"],
                slot_col_pct=r["slot_col_pct"], slot_row_pct=r["slot_row_pct"])


def trace_bytes(path: str) -> Tuple[int, int]:
    """(store bytes, load bytes) a TimedLoadStoreTrace file moves: one transaction (the family's tx_bytes) per line."""
    st = ld = 0
    with open(path) as f:
        for ln in f:
            parts = ln.split()
            if len(parts) not in (3, 6):
                continue
            if parts[1] == "ST":
                st += 1
            elif parts[1] == "LD":
                ld += 1
    return st * _tx_bytes(), ld * _tx_bytes()


def run_trace_files(cfg: ModelConfig, name: str, *, wr: Optional[str] = None, rd: Optional[str] = None,
                    both: Optional[str] = None, split: bool = False) -> dict:
    """One CSV row from CAPTURED traces (MC-013 item 5): either a write trace and a read trace run as two
    passes, or one trace carrying both directions. The bandwidth definition is unchanged: bytes the trace
    moves per direction over that direction's first-send to last-complete window."""
    with _family_of(cfg):
        return _run_trace_files(cfg, name, wr=wr, rd=rd, both=both, split=split)


def _run_trace_files(cfg: ModelConfig, name: str, *, wr: Optional[str], rd: Optional[str], both: Optional[str],
                     split: bool) -> dict:
    t0 = time.time()
    _MC_MHZ[0] = cfg.mc_clk_mhz
    row = dict(config=cfg.name, scenario=name, family="trace", burst_len=0, threads=0, clk_mhz=cfg.mc_clk_mhz)
    if both:
        wb, rb = trace_bytes(both)
        fe, c = run_pass(cfg, both, split=split)
        row.update(_both_dirs_row(fe, c), txn_count=(wb + rb) // _tx_bytes(), bytes_moved=max(wb, rb))
        notes = [f"captured trace {os.path.basename(both)}: {wb // _tx_bytes()} ST + {rb // _tx_bytes()} LD beats, union "
                 f"{_bw(wb + rb, fe['cycles'])} MB/s over {fe['cycles']} cycles"]
    else:
        if not (wr and rd):
            raise ValueError("run_trace_files needs --both, or --wr and --rd")
        wb, _ = trace_bytes(wr)
        _, rb = trace_bytes(rd)
        row.update(_two_pass_row(run_pass(cfg, wr), run_pass(cfg, rd)),
                   txn_count=(wb + rb) // _tx_bytes(), bytes_moved=max(wb, rb))
        notes = [f"captured traces {os.path.basename(wr)} ({wb // _tx_bytes()} ST beats) and "
                 f"{os.path.basename(rd)} ({rb // _tx_bytes()} LD beats)"]
    row["wr_bw_mb_s"] = _bw(wb, row["wr_cycles"])
    row["rd_bw_mb_s"] = _bw(rb, row["rd_cycles"])
    if row["wr_coalesced"] or row["rd_forwarded"]:
        notes.append(f"controller coalesced {row['wr_coalesced']} writes / forwarded "
                     f"{row['rd_forwarded']} reads (the board does neither)")
    row["elapsed_s"] = round(time.time() - t0, 1)
    row["notes"] = "; ".join(notes)
    return row


def cell_tuned(cfg: ModelConfig, sc: Scenario) -> Tuple[ModelConfig, Optional["cell_tuning.DirTune"]]:
    """The config a board cell actually runs under. Power-up is the symmetric direction register; the board host
    programs read priority on the cells cell_tuning names (the Micro Architect 2026-12-20: each cell at its best
    setting). The model's sequential and window scenarios are the host's "seq" shape, its config the board preset
    BOARD_PRESET_OF maps it to. Only the 75 MHz board configs are tuned; the rest are left as they are."""
    # the table was measured at the board point the host programs it on, 75 MHz (the RTL perf A/B at the SKU75
    # timings); the 100 MHz configs are an earlier board point and keep the register they were calibrated on
    tuned_point = cfg.controller == "GraniteSKU" and cfg.name.startswith("granite_sku75")
    presets = BOARD_PRESET_OF.get(cfg.name) if tuned_point else None
    if cfg.tune_as:
        presets = BOARD_PRESET_OF.get(cfg.tune_as)
    tune = cell_tuning.lookup("granite", "seq", f"{presets[0]}/{sc.name}") if presets else None
    if tune is None:
        return cfg, None
    return replace(cfg, dir_mode=1, wr_burst=tune.wr_burst, wr_starve=tune.wr_starve), tune


@contextlib.contextmanager
def _family_of(cfg: ModelConfig):
    """The cfg's DRAM family active for the run (geometry, burst bytes, CK per MC cycle), the previous one restored after."""
    prev = _ACTIVE_FAMILY[0]
    _ACTIVE_FAMILY[0] = FAMILIES[cfg.dram]
    try:
        yield
    finally:
        _ACTIVE_FAMILY[0] = prev


def run_scenario(cfg: ModelConfig, sc: Scenario, tmpdir: str) -> dict:
    with _family_of(cfg):
        return _run_scenario(cfg, sc, tmpdir)


def _run_scenario(cfg: ModelConfig, sc: Scenario, tmpdir: str) -> dict:
    t0 = time.time()
    cfg, tune = cell_tuned(cfg, sc)
    _MC_MHZ[0] = cfg.mc_clk_mhz
    w_walks, r_walks = injector_walks(sc)
    per_dir_bytes = sum(len(w) for w in w_walks) * sc.burst_bytes
    notes: List[str] = []
    row = dict(config=cfg.name, scenario=sc.name, family=sc.family, burst_len=sc.burst_len,
               txn_count=sc.txn_count, threads=sc.threads, bytes_moved=per_dir_bytes, clk_mhz=cfg.mc_clk_mhz)
    am = cfg.addr_map
    ids = cfg.axi_ids
    hs = cfg.hash_seed if cfg.hash_en else None
    if hs is not None:
        notes.append(f"hash on, seed {hs:#x}")
    if sc.place_seed:
        notes.append(f"threads at seeded bases (place_seed {sc.place_seed})")
    if sc.family == "evict":
        path = os.path.join(tmpdir, f"{sc.name}.trace")
        write_trace(path, [evict_stream(sc, ids=ids)], addr_map=am, hash_seed=hs, bg_order=cfg.bg_order)
        wb, rb = trace_bytes(path)
        fe, c = run_pass(cfg, path)
        row.update(_both_dirs_row(fe, c), bytes_moved=wb + rb)
        row["wr_bw_mb_s"] = _bw(wb, row["wr_cycles"])
        row["rd_bw_mb_s"] = _bw(rb, row["rd_cycles"])
        notes.append(f"{sc.txn_count} misses, {sc.pattern}, dirty {sc.param:.2f}, victim +{sc.victim_off // 1024} KB, "
                     f"gap {sc.gap}; union {_bw(wb + rb, fe['cycles'])} MB/s over {fe['cycles']} cycles")
    elif sc.family == "mixed":
        path = os.path.join(tmpdir, f"{sc.name}.trace")
        write_trace(path, [interleave_bursts(w_walks, sc.burst_len, "ST", ids=ids),
                           interleave_bursts(r_walks, sc.burst_len, "LD", ids=ids)], addr_map=am, split=sc.split,
                    hash_seed=hs, bg_order=cfg.bg_order)
        fe, c = run_pass(cfg, path, split=sc.split)
        row.update(_both_dirs_row(fe, c))
        rd_bytes = sum(len(r) for r in r_walks) * sc.burst_bytes   # = per_dir_bytes unless the sustained suite's param
        notes.append(f"{sc.threads} writers + {sc.threads} readers from one GO, union "
                     f"{_bw(per_dir_bytes + rd_bytes, fe['cycles'])} MB/s over {fe['cycles']} cycles"
                     + ("; two independent streams (split_directions)" if sc.split else "")
                     + (f"; streams {per_dir_bytes} / {rd_bytes} bytes" if rd_bytes != per_dir_bytes else ""))
        row["wr_bw_mb_s"] = _bw(per_dir_bytes, row["wr_cycles"])
        row["rd_bw_mb_s"] = _bw(rd_bytes, row["rd_cycles"])
        row["wr_bw_rd_live_mb_s"] = _wr_bw_rd_live(fe, per_dir_bytes)
    elif sc.family == "rw_mix":
        path = os.path.join(tmpdir, f"{sc.name}.trace")
        write_trace(path, [interleave_mixed_bursts(w_walks, sc.burst_len, sc.param, ids=ids)], addr_map=am, hash_seed=hs, bg_order=cfg.bg_order)
        wb, rb = trace_bytes(path)
        fe, c = run_pass(cfg, path)
        row.update(_both_dirs_row(fe, c), bytes_moved=wb + rb)
        row["wr_bw_mb_s"] = _bw(wb, row["wr_cycles"])
        row["rd_bw_mb_s"] = _bw(rb, row["rd_cycles"])
        notes.append(f"{sc.threads} injectors, {int(sc.param * 100)} percent writes per burst, union "
                     f"{_bw(wb + rb, fe['cycles'])} MB/s over {fe['cycles']} cycles")
    else:
        wpath = os.path.join(tmpdir, f"{sc.name}_wr.trace")
        rpath = os.path.join(tmpdir, f"{sc.name}_rd.trace")
        write_trace(wpath, [interleave_bursts(w_walks, sc.burst_len, "ST", ids=ids)], addr_map=am, hash_seed=hs, bg_order=cfg.bg_order)
        write_trace(rpath, [interleave_bursts(r_walks, sc.burst_len, "LD", ids=ids)], addr_map=am, hash_seed=hs, bg_order=cfg.bg_order)
        row.update(_two_pass_row(run_pass(cfg, wpath), run_pass(cfg, rpath)))
        row["wr_bw_mb_s"] = _bw(per_dir_bytes, row["wr_cycles"])
        row["rd_bw_mb_s"] = _bw(per_dir_bytes, row["rd_cycles"])
        if sc.family == "locality":
            notes.append(f"{sc.threads} injectors, one bank each, row-hit probability {sc.param:.1f} over "
                         f"{REGION_ROWS} rows")
        elif sc.family == "bank_step":
            notes.append(f"every burst a miss, stepping {int(sc.param)} banks ({(1 << _geom().bank_width) // int(sc.param)} banks in play)")
    if row["wr_coalesced"] or row["rd_forwarded"]:
        notes.append(f"controller coalesced {row['wr_coalesced']} writes / forwarded "
                     f"{row['rd_forwarded']} reads (the board does neither)")
    go = int(os.environ.get("GRANITE_GO_OFFSET", "0"), 0)
    if go:
        notes.append(f"GO offset {go} ticks against the refresh phase")
    row["elapsed_s"] = round(time.time() - t0, 1)
    if tune is not None:
        notes.append(f"cell tune: {tune.tag}")
    row["notes"] = "; ".join(notes)
    return row


def with_hash(cfg: ModelConfig, mode: str, seed: int) -> List[ModelConfig]:
    """--hash off / on / both: the config as is, its ADDR_MAP.hash_en variant (named
    <config>_h<seed>), or both, in that order (MC-054)."""
    hashed = replace(cfg, name=f"{cfg.name}_h{seed:x}", hash_en=True, hash_seed=seed)
    return {"off": [cfg], "on": [hashed], "both": [cfg, hashed]}[mode]


def cmd_run(args: argparse.Namespace) -> int:
    cfg = with_hash(CONFIGS[args.config], "on" if args.hash else "off", args.hash_seed)[0]
    scenarios = SUITES[args.suite]
    if args.only:
        scenarios = [s for s in scenarios if s.name in set(args.only)]
    if args.scale != 1.0:
        scenarios = [replace(s, txn_count=max(1, int(s.txn_count * args.scale))) for s in scenarios]
    if args.txn:
        scenarios = [replace(s, txn_count=args.txn) for s in scenarios]
    os.makedirs(os.path.dirname(os.path.abspath(args.out)), exist_ok=True)
    with tempfile.TemporaryDirectory(prefix="char_model_") as tmp, open(args.out, "w", newline="") as f:
        w = csv.DictWriter(f, fieldnames=CSV_FIELDS)
        w.writeheader()
        for i, sc in enumerate(scenarios, 1):
            print(f"[{i}/{len(scenarios)}] {cfg.name} {sc.name} ...", flush=True)
            row = run_scenario(cfg, sc, tmp)
            w.writerow(row)
            f.flush()
            extra = (f", rd_lat_max {row['rd_lat_max']} flips {row['dir_flips']} lane {row['lane_act']}+{row['lane_pre']}"
                     if row["dir_flips"] != "" else "")
            print(f"    wr {row['wr_bw_mb_s']} / rd {row['rd_bw_mb_s']} MB/s  "
                  f"(rd hits/miss/conf {row['rd_row_hits']}/{row['rd_row_misses']}/{row['rd_row_conflicts']}"
                  f"{extra}, {row['elapsed_s']} s)", flush=True)
    print(f"wrote {args.out}")
    return 0


def cmd_run_trace(args: argparse.Namespace) -> int:
    cfg = CONFIGS[args.config]
    os.makedirs(os.path.dirname(os.path.abspath(args.out)), exist_ok=True)
    print(f"{cfg.name} {args.name} ...", flush=True)
    row = run_trace_files(cfg, args.name, wr=args.wr, rd=args.rd, both=args.both, split=args.split)
    new = not os.path.exists(args.out) or args.overwrite
    with open(args.out, "w" if new else "a", newline="") as f:
        w = csv.DictWriter(f, fieldnames=CSV_FIELDS)
        if new:
            w.writeheader()
        w.writerow(row)
    print(f"    wr {row['wr_bw_mb_s']} / rd {row['rd_bw_mb_s']} MB/s  "
          f"(rd hits/miss/conf {row['rd_row_hits']}/{row['rd_row_misses']}/{row['rd_row_conflicts']}, "
          f"{row['elapsed_s']} s)  -> {args.out}", flush=True)
    return 0


# ---------------------------------------------------------------------------
# compare: model cells beside the measured granite / LiteDRAM cells
# ---------------------------------------------------------------------------


def _load_measured(dirpath: str, controller: str, tag: str) -> Dict[Tuple[str, str], dict]:
    """{(config, scenario): row} from char_<controller>_<tag-with-suite>.csv for every suite."""
    out: Dict[Tuple[str, str], dict] = {}
    point, date = tag.rsplit("_", 1)
    for suite in ("every", "windows"):
        path = os.path.join(dirpath, f"char_{controller}_{point}_{suite}_{date}.csv")
        if not os.path.exists(path):
            continue
        with open(path, newline="") as f:
            for r in csv.DictReader(f):
                out[(r["config"], r["scenario"])] = r
    return out


def _cell(r: Optional[dict]) -> str:
    if not r:
        return "-"
    return f"{float(r['wr_bw_mb_s']):.0f} / {float(r['rd_bw_mb_s']):.0f}"


def cmd_compare(args: argparse.Namespace) -> int:
    model: Dict[str, List[dict]] = {}
    for path in args.model:
        with open(path, newline="") as f:
            for r in csv.DictReader(f):
                model.setdefault(r["scenario"], []).append(r)
    granite = _load_measured(args.measured, "granite", args.granite)
    litedram = _load_measured(args.measured, "litedram", args.litedram) if args.litedram else {}
    configs = sorted({r["config"] for rows in model.values() for r in rows})
    gcfgs = [c for c in ("defaults", "open_page", "close_page") if any(k[0] == c for k in granite)]
    lines = [f"# Ramulator 2 DDR2 model beside the measured granite {args.granite} and LiteDRAM {args.litedram or '-'} cells",
             "",
             "Cells are write / read MB/s at the 100 MHz MC clock (DDR2-400 x16 peak 800 MB/s), bandwidth = bytes moved over the",
             "cycles from the first beat in to the last response out, the board host's definition. Model columns are the",
             "Ramulator GenericDDR controller (FR-FCFS) on the DDR2 class at the part's timings (DDR2_MT47H64M16_400_CL3):",
             ""]
    for c in configs:
        lines.append(f"- `{c}`: {CONFIGS[c].note if c in CONFIGS else ''}")
    lines += ["", "| scenario | " + " | ".join(f"model {c}" for c in configs) + " | "
              + " | ".join(f"granite {c}" for c in gcfgs) + (" | LiteDRAM" if litedram else "")
              + " | granite best / model best |",
              "|---|" + "---|" * (len(configs) + len(gcfgs) + (1 if litedram else 0) + 1)]
    for sc in EVERY + WINDOWS:
        if sc.name not in model:
            continue
        mrows = {r["config"]: r for r in model[sc.name]}
        mcells = [_cell(mrows.get(c)) for c in configs]
        gcells = [_cell(granite.get((c, sc.name))) for c in gcfgs]
        lcell = [_cell(litedram.get(("litedram", sc.name)))] if litedram else []
        mbest = max((max(float(r["wr_bw_mb_s"]), float(r["rd_bw_mb_s"])) for r in mrows.values()), default=0.0)
        gbest = max((max(float(granite[(c, sc.name)]["wr_bw_mb_s"]), float(granite[(c, sc.name)]["rd_bw_mb_s"]))
                     for c in gcfgs if (c, sc.name) in granite), default=0.0)
        ratio = f"{gbest:.0f} / {mbest:.0f} = {gbest / mbest:.2f}x" if mbest and gbest else "-"
        lines.append(f"| {sc.name} | " + " | ".join(mcells + gcells + lcell) + f" | {ratio} |")
    lines += ["", "Model row statistics (read pass, per scenario): hits / misses / conflicts, and the read latency the",
              "controller saw (MC cycles, command accept to data return; the board's rd_avg_latency_cyc includes the",
              "AXI and host path).", "",
              "| scenario | " + " | ".join(f"{c} rd hits/miss/conf" for c in configs) + " | "
              + " | ".join(f"{c} rd lat" for c in configs) + " |",
              "|---|" + "---|" * (2 * len(configs))]
    for sc in EVERY + WINDOWS:
        if sc.name not in model:
            continue
        mrows = {r["config"]: r for r in model[sc.name]}
        hm = [f"{r['rd_row_hits']}/{r['rd_row_misses']}/{r['rd_row_conflicts']}" if (r := mrows.get(c)) else "-"
              for c in configs]
        lat = [f"{float(r['rd_avg_latency_cyc']):.1f}" if (r := mrows.get(c)) else "-" for c in configs]
        lines.append(f"| {sc.name} | " + " | ".join(hm + lat) + " |")
    text = "\n".join(lines) + "\n"
    if args.out:
        with open(args.out, "w") as f:
            f.write(text)
        print(f"wrote {args.out}")
    else:
        sys.stdout.write(text)
    return 0


# ---------------------------------------------------------------------------
# board-compare: the SKU model beside a board CSV set, cell by cell, with a tolerance per family (MC-018 item 2)
# ---------------------------------------------------------------------------

# model config -> the board preset it stands for
BOARD_PRESET_OF = {"granite_sku100": ("defaults",), "granite_sku100_open": ("open_page",),
                   "granite_sku100_bi": ("bank_interleave",), "granite_sku100_close": ("close_page",),
                   **{f"granite_sku75{s}{h}": (p,) for s, p in (("", "defaults"), ("_open", "open_page"),
                      ("_bi", "bank_interleave"), ("_close", "close_page")) for h in ("", "_sibhold")},
                   **{f"pumice_sku75{s}": (p,) for s, p in (("", "defaults"), ("_open", "open_page"),
                      ("_bi", "bank_interleave"), ("_close", "close_page"))}}
# percent of the board cell the model must land within, per family. The single-direction row-hit families
# are where the DRAM alone sets the number; random / col_major / mixed are where the SKU terms matter and
# where the match is the test (the task's wording); close_page is timer-bound and host-path heavy.
TOLERANCE_PCT = {"incremental": 2.0, "row_major": 2.0, "col_major_interleaved": 3.0, "row_thrash": 3.0,
                 "col_major": 5.0, "random": 5.0, "mixed": 10.0}
TOLERANCE_PRESET_PCT = {"close_page": 15.0, "bank_interleave": 10.0}


def _pct(model: float, board: float) -> float:
    return (model - board) / board * 100.0 if board else 0.0


def cmd_board_compare(args: argparse.Namespace) -> int:
    model = _load_runs(args.model)
    board = _load_runs(_board_paths(args.measured, args.controller, args.granite) + list(args.board_also or []))
    lines = [f"# The SKU model beside the board: {args.controller} {args.granite}", "",
             "Cells are write / read MB/s at each CSV's clk_mhz (bandwidth = bytes over first-beat-in to last-response-out);",
             "delta = (model - board) / board per direction, and the cell is IN when both directions land within",
             "the family's tolerance. `mixed` compares the union (both directions' bytes over the longer window).",
             "A cell with several board runs (`--board-also`) is read BY MODE: runs within the tolerance of each",
             "other are one mode (`xN` = runs in it), every board mode needs a model run within tolerance (several",
             "`--model` CSVs are the model's GO phases, labelled by their `GO offset`), and a model run in a mode",
             "the board never showed is OUT; the delta column then carries one delta per board mode.",
             "", "| board preset | scenario | board wr / rd | model wr / rd | delta wr / rd | tol | verdict |",
             "|---|---|---|---|---|---|---|"]
    n_in = n_out = 0
    worst: List[Tuple[float, str]] = []
    for mcfg, presets in BOARD_PRESET_OF.items():
        for preset in presets:
            for sc in EVERY + WINDOWS:
                b_rows = board.get((preset, sc.name))
                m_rows = model.get((mcfg, sc.name))
                if not b_rows or not m_rows:
                    continue
                tol = TOLERANCE_PRESET_PCT.get(preset, TOLERANCE_PCT.get(sc.family, 5.0))
                mixed = sc.family == "mixed"
                b_obs = [_board_obs(r) for r in b_rows]
                m_obs = [_model_obs(r) for r in m_rows]
                modes = _modes(b_obs, tol, mixed)
                nearest = [min(m_obs, key=lambda o: _dist(o, mode[0], mixed)) for mode in modes]
                deltas = [_dist(o, mode[0], mixed) for o, mode in zip(nearest, modes)]
                every_mode_met = all(d <= tol for d in deltas)
                no_model_mode_unseen = all(any(_dist(o, mode[0], mixed) <= tol for mode in modes) for o in m_obs)
                verdict = "IN" if every_mode_met and no_model_mode_unseen else "OUT"
                worst.append((max(deltas), f"{preset} {sc.name}"))
                if len(b_obs) == 1 and len(m_obs) == 1:
                    cell = _one_run_cell(preset, sc.name, b_obs[0], m_obs[0], mixed, tol, verdict)
                else:
                    cell = _by_mode_cell(preset, sc.name, modes, m_obs, nearest, mixed, tol, verdict)
                lines.append(cell)
                if verdict == "IN":
                    n_in += 1
                else:
                    n_out += 1
    worst.sort(reverse=True)
    lines += ["", f"{n_in} cells in tolerance, {n_out} out. Largest deltas: "
              + ", ".join(f"{name} ({d:.1f} %)" for d, name in worst[:6]) + "."]
    text = "\n".join(lines) + "\n"
    if args.out:
        with open(args.out, "w") as f:
            f.write(text)
        print(f"wrote {args.out}  ({n_in} in / {n_out} out)")
    else:
        sys.stdout.write(text)
    return 0 if n_out == 0 or not args.strict else 1


# One run of a cell: (write MB/s, read MB/s, union MB/s, label). The union is the board CSV's note for the board
# and both directions' bytes over the longer window for the model; the label is the model's GO phase when set.
Obs = Tuple[float, float, float, str]


def _board_paths(dirpath: str, controller: str, tag: str) -> List[str]:
    point, date = tag.rsplit("_", 1)
    paths = [os.path.join(dirpath, f"char_{controller}_{point}_{suite}_{date}.csv") for suite in ("every", "windows")]
    return [p for p in paths if os.path.exists(p)]


def _load_runs(paths: Sequence[str]) -> Dict[Tuple[str, str], List[dict]]:
    """{(config, scenario): [row, ...]} over every CSV, one row per run of the cell."""
    out: Dict[Tuple[str, str], List[dict]] = {}
    for path in paths:
        with open(path, newline="") as f:
            for r in csv.DictReader(f):
                out.setdefault((r["config"], r["scenario"]), []).append(r)
    return out


def _board_obs(r: dict) -> Obs:
    return float(r["wr_bw_mb_s"]), float(r["rd_bw_mb_s"]), _union_from_notes(r["notes"]), ""


def _model_obs(r: dict) -> Obs:
    import re
    cyc = max(int(r["wr_cycles"]), int(r["rd_cycles"]))
    union = 2 * float(r["bytes_moved"]) / cyc * float(r.get("clk_mhz") or MC_CLK_MHZ) if cyc else 0.0
    m = re.search(r"GO offset (\d+)", r.get("notes", "") or "")
    return float(r["wr_bw_mb_s"]), float(r["rd_bw_mb_s"]), union, (f"GO {m.group(1)}" if m else "")


def _dist(a: Obs, b: Obs, mixed: bool) -> float:
    """The cell's delta of run a against run b in percent: the union for mixed, else the worse direction."""
    if mixed:
        return abs(_pct(a[2], b[2])) if b[2] else 0.0
    return max(abs(_pct(a[0], b[0])), abs(_pct(a[1], b[1])))


def _modes(obs: List[Obs], tol: float, mixed: bool) -> List[List[Obs]]:
    """Board runs grouped by mode: a run joins the first mode whose first run it is within the tolerance of."""
    modes: List[List[Obs]] = []
    for o in obs:
        for mode in modes:
            if _dist(o, mode[0], mixed) <= tol:
                mode.append(o)
                break
        else:
            modes.append([o])
    return modes


def _fmt_obs(o: Obs, mixed: bool) -> str:
    txt = f"{o[0]:.0f} / {o[1]:.0f}" + (f" (union {o[2]:.0f})" if mixed else "")
    return txt + (f" [{o[3]}]" if o[3] else "")


def _one_run_cell(preset: str, name: str, b: Obs, m: Obs, mixed: bool, tol: float, verdict: str) -> str:
    if mixed:
        delta = f"{_pct(m[2], b[2]) if b[2] else 0.0:+.1f} % (union)"
    else:
        delta = f"{_pct(m[0], b[0]):+.1f} / {_pct(m[1], b[1]):+.1f} %"
    return f"| {preset} | {name} | {_fmt_obs(b, mixed)} | {_fmt_obs(m, mixed)} | {delta} | {tol:.0f} % | {verdict} |"


def _by_mode_cell(preset: str, name: str, modes: List[List[Obs]], m_obs: List[Obs], nearest: List[Obs],
                  mixed: bool, tol: float, verdict: str) -> str:
    board = "; ".join(_fmt_obs(mode[0], mixed) + f" x{len(mode)}" for mode in modes)
    model = "; ".join(_fmt_obs(o, mixed) for o in m_obs)
    if mixed:
        delta = "; ".join(f"{_pct(m[2], mode[0][2]) if mode[0][2] else 0.0:+.1f}" for m, mode in zip(nearest, modes))
        delta += " % (union, by mode)"
    else:
        delta = "; ".join(f"{_pct(m[0], mode[0][0]):+.1f} / {_pct(m[1], mode[0][1]):+.1f}"
                          for m, mode in zip(nearest, modes)) + " % (by mode)"
    return f"| {preset} | {name} | {board} | {model} | {delta} | {tol:.0f} % | {verdict} |"


def _union_from_notes(notes: str) -> float:
    """The board CSV's `union NNN.N MB/s` for the mixed family."""
    import re
    m = re.search(r"union ([0-9.]+) MB/s", notes or "")
    return float(m.group(1)) if m else 0.0


# ---------------------------------------------------------------------------
# sweep: the pattern x variant table (MC-018 item 3)
# ---------------------------------------------------------------------------


def cmd_sweep(args: argparse.Namespace) -> int:
    configs = [h for c in args.configs for h in with_hash(CONFIGS[c], args.hash, args.hash_seed)]
    scenarios = SUITES[args.suite]
    if args.only:
        scenarios = [s for s in scenarios if s.name in set(args.only)]
    if args.txn:
        scenarios = [replace(s, txn_count=args.txn) for s in scenarios]
    os.makedirs(os.path.dirname(os.path.abspath(args.out)), exist_ok=True)
    rows: Dict[Tuple[str, str], dict] = {}
    if args.resume and os.path.exists(args.out):
        with open(args.out, newline="") as f:
            for r in csv.DictReader(f):
                rows[(r["config"], r["scenario"])] = r
    with tempfile.TemporaryDirectory(prefix="char_model_") as tmp:
        total = len(configs) * len(scenarios)
        i = 0
        for cfg in configs:
            for sc in scenarios:
                i += 1
                if (cfg.name, sc.name) in rows:
                    continue
                print(f"[{i}/{total}] {cfg.name} {sc.name} ...", flush=True)
                row = run_scenario(cfg, sc, tmp)
                rows[(cfg.name, sc.name)] = row
                print(f"    wr {row['wr_bw_mb_s']} / rd {row['rd_bw_mb_s']} MB/s  rd_lat_max {row['rd_lat_max']} "
                      f"flips {row['dir_flips']} ({row['elapsed_s']} s)", flush=True)
                with open(args.out, "w", newline="") as f:
                    w = csv.DictWriter(f, fieldnames=CSV_FIELDS)
                    w.writeheader()
                    for r in rows.values():
                        w.writerow(r)
    print(f"wrote {args.out}")
    if args.table:
        write_sweep_table(rows, [c.name for c in configs], scenarios, args.table, base=args.base)
        print(f"wrote {args.table}")
    return 0


def _row_cells(r: dict) -> Tuple[float, float, float]:
    """(write MB/s, read MB/s, the window's union MB/s for two-direction rows else the max)."""
    w, rd = float(r["wr_bw_mb_s"]), float(r["rd_bw_mb_s"])
    if r["family"] in ("mixed", "rw_mix", "trace") and int(r["wr_cycles"]) and int(r["rd_cycles"]):
        bytes_total = float(r["bytes_moved"]) * (2 if r["family"] == "mixed" else 1)
        return w, rd, bytes_total / max(int(r["wr_cycles"]), int(r["rd_cycles"])) * float(r.get("clk_mhz") or MC_CLK_MHZ)
    return w, rd, max(w, rd)


def write_sweep_table(rows: Dict[Tuple[str, str], dict], configs: List[str], scenarios: List[Scenario],
                      path: str, *, base: str = "granite_sku100") -> None:
    """pattern x variant: MB/s (write / read, union for two-direction rows) and the worst read wait, each
    variant's delta against the base column."""
    lines = [f"# Pattern x variant on the SKU model (base `{base}`)", "",
             "Each cell: write / read MB/s (two-direction rows add the union over the longer window) and, on the",
             "second line, the delta of the headline number against the base column with the worst read wait in",
             "MC cycles. Headline = the union for two-direction rows, else the larger direction.", ""]
    for c in configs:
        lines.append(f"- `{c}`: {CONFIGS[c].note}")
    lines += ["", "| pattern | " + " | ".join(configs) + " |", "|---|" + "---|" * len(configs)]
    for sc in scenarios:
        cells = []
        b = rows.get((base, sc.name))
        bh = _row_cells(b)[2] if b else 0.0
        for c in configs:
            r = rows.get((c, sc.name))
            if not r:
                cells.append("-")
                continue
            w, rd, head = _row_cells(r)
            txt = f"{w:.0f} / {rd:.0f}" + (f" (u {head:.0f})" if r["family"] in ("mixed", "rw_mix") else "")
            if b and c != base and bh:
                txt += f"<br>{_pct(head, bh):+.1f} %"
            if r.get("rd_lat_max", "") != "":
                txt += f"<br>wait {float(r['rd_lat_max']):.0f}"
            cells.append(txt)
        lines.append(f"| {sc.name} | " + " | ".join(cells) + " |")
    with open(path, "w") as f:
        f.write("\n".join(lines) + "\n")


def main(argv: Optional[Sequence[str]] = None) -> int:
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    sub = ap.add_subparsers(dest="cmd", required=True)
    r = sub.add_parser("run", help="run a suite through one model configuration, write a CSV")
    r.add_argument("--config", choices=sorted(CONFIGS), default="open32")
    r.add_argument("--suite", choices=sorted(SUITES), default="all")
    r.add_argument("--only", nargs="*", help="scenario names to run (default all in the suite)")
    r.add_argument("--scale", type=float, default=1.0, help="multiply every txn_count (1.0 = the board's counts)")
    r.add_argument("--txn", type=int, default=0, help="set every txn_count (e.g. a sim's TEST_TXN); wins over --scale")
    r.add_argument("--hash", action="store_true", help="ADDR_MAP.hash_en on (config named <config>_h<seed>)")
    r.add_argument("--hash-seed", type=lambda v: int(v, 0), default=0, help="ADDR_MAP.hash_seed (default 0)")
    r.add_argument("--out", required=True)
    r.set_defaults(func=cmd_run)
    t = sub.add_parser("run-trace", help="run CAPTURED TimedLoadStoreTrace file(s) through one model configuration")
    t.add_argument("--config", choices=sorted(CONFIGS), default="open32")
    t.add_argument("--name", required=True, help="the scenario name for the CSV row")
    t.add_argument("--wr", help="write-pass trace (with --rd)")
    t.add_argument("--rd", help="read-pass trace (with --wr)")
    t.add_argument("--both", help="one trace carrying both directions (the mixed family)")
    t.add_argument("--split", action="store_true",
                   help="with --both: offer the two directions as independent streams (split_directions)")
    t.add_argument("--out", required=True, help="CSV to append to (created with a header if absent)")
    t.add_argument("--overwrite", action="store_true", help="start the CSV afresh")
    t.set_defaults(func=cmd_run_trace)
    c = sub.add_parser("compare", help="model CSV(s) beside measured granite / LiteDRAM CSVs as markdown")
    c.add_argument("--model", nargs="+", required=True)
    c.add_argument("--measured", required=True, help="the char_results/csv directory")
    c.add_argument("--granite", required=True, help="<point>_<date>, e.g. sku100_2026-11-09")
    c.add_argument("--litedram", default="", help="<point>_<date>, e.g. hx100_2026-10-31")
    c.add_argument("--out", default="")
    c.set_defaults(func=cmd_compare)
    bc = sub.add_parser("board-compare", help="the SKU model CSV(s) beside a board CSV set, cell by cell, with tolerances")
    bc.add_argument("--model", nargs="+", required=True)
    bc.add_argument("--measured", required=True, help="the char_results/csv directory")
    bc.add_argument("--granite", required=True, help="<point>_<date> of the board run, e.g. sku100def_2026-11-16")
    bc.add_argument("--controller", default="granite", help="the board CSVs' controller: granite (default) or pumice")
    bc.add_argument("--board-also", nargs="*", default=[],
                    help="more board CSVs of the same point (reruns); a cell with several runs is read by mode")
    bc.add_argument("--out", default="")
    bc.add_argument("--strict", action="store_true", help="exit 1 when any cell is out of tolerance")
    bc.set_defaults(func=cmd_board_compare)
    sw = sub.add_parser("sweep", help="run several configs over a suite; one CSV, optionally the pattern x variant table")
    sw.add_argument("--configs", nargs="+", required=True, help="config names (see run --config)")
    sw.add_argument("--suite", choices=sorted(SUITES), default="everything")
    sw.add_argument("--only", nargs="*")
    sw.add_argument("--txn", type=int, default=0)
    sw.add_argument("--out", required=True, help="the CSV (rewritten after every cell; --resume skips cells it has)")
    sw.add_argument("--resume", action="store_true")
    sw.add_argument("--table", default="", help="write the pattern x variant markdown table here")
    sw.add_argument("--base", default="granite_sku100", help="the column the deltas are against")
    sw.add_argument("--hash", choices=("off", "on", "both"), default="off",
                    help="ADDR_MAP.hash_en per config: as is, the _h<seed> variant, or both (MC-054)")
    sw.add_argument("--hash-seed", type=lambda v: int(v, 0), default=0, help="ADDR_MAP.hash_seed (default 0)")
    sw.set_defaults(func=cmd_sweep)
    args = ap.parse_args(argv)
    return args.func(args)


if __name__ == "__main__":
    sys.exit(main())
