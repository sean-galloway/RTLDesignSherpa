#!/usr/bin/env python3
# SPDX-License-Identifier: MIT
# SPDX-FileCopyrightText: 2026 sean galloway
"""pumice_char.py -- DDR2/LPDDR2 memory-controller performance characterization.

Access-pattern + mode sweep built on the discrete AXI4 perf collateral the
ddr2-char harness already taps off the controller's AXI port (mirrors the
STREAM characterization host flow, stream_ext_char.py):

  * axi_bus_meter         -> per-cycle {productive, backpressure, starvation,
                             idle} on the R and W data channels
  * axi_perf_latency_hist -> per-transaction log2 latency histogram
                             (AR->firstR and AR->RLAST for reads; AW->B writes)

read back BY NAME through DDR2CharDriver.perf_meters() / perf_hist_dump().

The loop is: program a workload -> clear + un-freeze the perf window -> run ->
FREEZE the window (critical: the meters keep counting during the slow UART
read-back, so a run that reads counters un-frozen inflates `idle` by thousands
of cycles) -> read counters -> derive metrics.

Three access-pattern families, each mapped onto the DDR2 page/bank geometry so
they exercise DISTINCT controller behaviours. The default ROW_MAJOR scheme maps
a byte address as  word = addr >> BYTE_OFFSET ;  col = word[COL_W-1:0] ;
bank = word[COL_W +: BANK_W] ; row = word[COL_W+BANK_W +: ROW_W]  -- so the bank
field sits just above the column and a full page is contiguous:

  incremental           contiguous linear march (stride = one burst). Streams
                        across columns, then banks, then rows. Best-case
                        sequential baseline.
  row_major             march bounded to a single DRAM page (wrap_mask = page-1)
                        so EVERY burst is a guaranteed page HIT. Isolates
                        same-row back-to-back column throughput (no ACT/PRE
                        after the first activate).
  col_major             stride = one row in the SAME bank, so EVERY burst is a
                        guaranteed page MISS (PRE + ACT each time). The classic
                        column-major traversal of a row-major matrix -- worst
                        case, exposes tRC / tRP / tRAS.
  col_major_interleaved stride = one bank instead of one row, so successive
                        bursts hop banks and their activates PIPELINE. The delta
                        vs col_major reveals the controller's bank-level
                        parallelism.

  mixed / row_thrash / random
                        the WINDOW families (profile `windows`, board and proxy
                        alike since 2026-10-29 via measure_window): bank-
                        paired threads one row apart with reads and writes
                        concurrent; one thread alternating two rows of one
                        bank per burst (the textbook row-buffer conflict a
                        window re-orders and an oldest-first picker cannot);
                        an LFSR walk inside a region.

The two headline "perf issue" signals the summary flags:
  * incremental_BW / col_major_BW           -> the page-management penalty
  * col_major_interleaved_BW / col_major_BW -> bank-level parallelism recovered

IMPORTANT -- single address dimension. The harness pattern generator walks ONE
dma_address_gen dimension (index_0; index_1 / stride_1 are held at 0 in a single
instance, see axi4_master_wr_injector.sv). So all families are expressed
through stride_0 + wrap_mask_0 + burst_len, NOT a nested 2D loop.

Sim vs board. Over the DFI-loopback sim there is no a7ddrphy and no DDR2 page
timing modelled, so the families move identical data in identical time -- the
sim validates the *mechanism* (program / run / read-back / integrity), the board
reveals the *timing* separation. See test_ddr2_char_char.py (sim regression) and
the board CLI (pumice_master.py --char).
"""

from __future__ import annotations

import csv as _csv
import os
import re
import io
import sys
from dataclasses import dataclass, replace
from typing import Callable, Dict, List, Optional, Tuple, Sequence

import ddr2_char as dc
from ddr2_char import DDR2CharDriver

# wait-on-one-engine helper (write-then-read is phased). Imported from the
# master program so there is exactly one implementation; pumice_master imports
# this module lazily (in main), so there is no import cycle.
from pumice_master import ensure_leveled, wait_engine
import half_burst_family as hbf
import cell_tuning                       # per-cell direction-register tuning (the Micro Architect 2026-12-20)
import perf_mixed_family as pmf          # the window families' program builders (mixed / row_thrash / random)

# Shared bench leveling cache (bitslip/tap eye), refreshed by any re-level.
DEFAULT_LEVEL_CACHE = os.path.join(os.path.dirname(os.path.abspath(__file__)),
                                   "level_cache.json")


# =============================================================================
# DRAM geometry (byte-address space, ROW_MAJOR scheme)
# =============================================================================
@dataclass(frozen=True)
class Geometry:
    """DDR2 geometry as seen from the AXI byte address, for the ROW_MAJOR
    address-map scheme (the controller's power-on default).

    Defaults match the Nexys A7 board build: MT47H64M16 (1Gb x16), COL_WIDTH=10,
    NUM_BANKS=8, and the x16 device-word column granularity (BYTE_OFFSET_WIDTH =
    log2(DRAM_DEVICE_WIDTH/8) = log2(2) = 1). That yields a 2 KB page. Override
    for a different build; the sweep also *discovers* the real boundaries from
    the bandwidth cliffs, so exact values only sharpen the default strides.
    """
    col_width:     int = 10
    bank_width:    int = 3          # log2(NUM_BANKS=8)
    row_width:     int = 13
    byte_offset:   int = 1          # log2(device bytes); x16 -> 1
    beat_bytes:    int = 8          # AXI data bus = 64b -> 8 bytes/beat (axi_size=3)

    @property
    def device_bytes(self) -> int:
        """Whole-device span: 2^(col+bank+row) addressable words x word size."""
        return (1 << (self.col_width + self.bank_width + self.row_width)) \
               << self.byte_offset

    @property
    def page_bytes(self) -> int:
        """Contiguous span within one open (bank, row) page."""
        return (1 << self.col_width) << self.byte_offset

    @property
    def bank_stride(self) -> int:
        """Address delta that advances the bank field by one (ROW_MAJOR: the
        bank sits just above the column, so this equals one page)."""
        return self.page_bytes

    @property
    def row_stride_same_bank(self) -> int:
        """Address delta to the same column of the NEXT row in the SAME bank
        (must skip past all banks) -> page miss on every step."""
        return self.page_bytes << self.bank_width


DEFAULT_GEOM = Geometry()


def measure_mc_clk_hz(drv, seconds: float = 2.0) -> float:
    """Measure the controller clock from the board's free-running bus meter.

    The meter counts every mc_clk cycle between clear_stats and the read, so
    cycles-over-wall-time IS the clock. Costs a couple of seconds and removes
    the entire class of "the host was told the wrong frequency", which is how
    tREFI ended up 38% long.
    """
    import time
    drv.clear_stats()
    # Timestamp AFTER each read, not before the first and after the second.
    # The meter latches partway through a UART read, so a t0 taken before its
    # read and a t1 taken after its own put ~one extra read of latency into the
    # elapsed time that never appears in the cycle delta -- a FIXED offset that
    # biases the frequency LOW. Measured on 210292BFA3EE at a true 75 MHz:
    # -5.66% over a 2 s window, -3.01% over 4 s, -1.55% over 8 s, -0.79% over
    # 16 s, i.e. error halving with the window, which is the signature of a
    # constant ~0.12 s offset rather than a wrong clock. Sampling both
    # timestamps at the same point relative to their own read cancels it.
    m0 = _read_meter(drv, "rd").total; t0 = time.time()
    time.sleep(seconds)
    m1 = _read_meter(drv, "rd").total; t1 = time.time()
    return (m1 - m0) / (t1 - t0)


def resolve_clk_mhz(drv, claimed=None, tol: float = 0.02) -> float:
    """The clock every bandwidth number is divided by. READ IT FROM THE BOARD.

    `claimed is None` (the normal path) measures it and returns it, so the host
    cannot be told the wrong frequency: there is no constant to get stale when
    a bitstream switches profile, and no second source to disagree with the one
    used for the JEDEC derivation. A caller with no board -- the cocotb model,
    where the meter cannot be timed against a wall clock -- passes the value
    explicitly and gets it back, cross-checked when a board is present.

    Worth the two seconds. A constant 100.0 (the raw board INPUT clock, not the
    75 MHz sys domain the meters count in) put every board bandwidth 4/3 high
    and reported open_page reads at 123% of what the port can physically carry,
    with the run still passing.
    """
    # 1. The bitstream says so. BUILD_CLK_HZ is driven from the harness's own
    #    FPGA_CLK_HZ, the same constant its UART divisor is built from, so it
    #    cannot drift from the hardware. This is the method STREAM already uses
    #    (harness_csr BUILD_CLK_HZ); pumice simply never exposed the register.
    try:
        hz = drv.build_info()["clk_hz"]
        if hz:
            return hz / 1e6
    except Exception:                                          # noqa: BLE001
        pass   # older bitstream without the register -- fall through
    # 2. Otherwise time the free-running meter. Accurate to ~0.01% since the
    #    timestamp asymmetry was fixed, but it needs a board and two seconds.
    got = measure_mc_clk_hz(drv) / 1e6
    if claimed is None:
        return got
    if abs(got - claimed) / claimed > tol:
        print(f"[mc_clk] WARNING: told {claimed:.2f} MHz, board measures "
              f"{got:.2f} MHz -- using the value given, but every bandwidth "
              f"number is scaled by {claimed/got:.3f}x against reality.",
              file=sys.stderr, flush=True)
    return claimed


def check_mc_clk_hz(drv, claimed: int, tol: float = 0.10) -> float:
    """Warn loudly if `claimed` disagrees with the board by more than `tol`.

    A warning rather than an exception: the measurement carries a few percent
    of UART overhead, so it is a smoke alarm for a wrong CONSTANT (100 vs 75 is
    33% out), not a calibration source.
    """
    got = measure_mc_clk_hz(drv)
    if abs(got - claimed) / claimed > tol:
        print(f"[mc_clk] WARNING: configured {claimed/1e6:.2f} MHz but the board "
              f"measures {got/1e6:.2f} MHz. Every JEDEC timing is being computed "
              f"for the wrong clock -- tREFI most dangerously, since a cycle "
              f"count for a FASTER clock refreshes LESS often in real time.",
              file=sys.stderr, flush=True)
    return got


# The seed axis (memory-controllers MC-058, the Micro Architect 2026-12-26).
# CHAR_SEED 0 (the default) is the suite as it has always run: every number on
# record. CHAR_SEED N != 0 gives every scenario a different, still
# reproducible, LFSR / hash stream, so a result can be checked against the
# generators' one realisation per cell. Sim and board read the same variable.
CHAR_SEED = int(os.environ.get("CHAR_SEED", "0") or "0", 0)
if CHAR_SEED:
    print(f"[char] CHAR_SEED={CHAR_SEED}: every scenario seed is re-derived", file=sys.stderr, flush=True)


def _stable_seed(name: str) -> int:
    """Deterministic 32-bit seed from a scenario name (FNV-1a). Python's
    built-in hash() is per-process randomized, which would make runs
    non-reproducible; this keeps the LFSR/hash pattern stable across runs.
    CHAR_SEED != 0 folds the run's seed in (four more FNV rounds)."""
    h = 0x811C_9DC5
    for ch in name.encode():
        h = ((h ^ ch) * 0x0100_0193) & 0xFFFF_FFFF
    if CHAR_SEED:
        for ch in (CHAR_SEED & 0xFFFF_FFFF).to_bytes(4, "little"):
            h = ((h ^ ch) * 0x0100_0193) & 0xFFFF_FFFF
    return h or 0x1EAF_F00D          # never all-zero (LFSR/seed guard)

# Access-pattern families.
FAM_INCREMENTAL   = "incremental"
FAM_ROW_MAJOR     = "row_major"
FAM_COL_MAJOR     = "col_major"
FAM_COL_INTERLEAVE = "col_major_interleaved"
FAMILIES = (FAM_INCREMENTAL, FAM_ROW_MAJOR, FAM_COL_MAJOR, FAM_COL_INTERLEAVE)
# Window families (TASK-046 / TASK-049): the shapes where a scheduling window
# earns its depth. Not in FAMILIES -- the one-dimensional sweeps above cannot
# express them; the perf proxies program them through
# ddr2_char_framework/dv/tests/perf_mixed_family.py (two-dimensional walk and
# LFSR index, injector ADDR fields idx1_shift / addr_lfsr).
FAM_MIXED      = "mixed"        # bank-paired threads one row apart, R and W concurrent
FAM_ROW_THRASH = "row_thrash"   # one thread, one bank, two rows, a burst to each in turn
FAM_RANDOM     = "random"       # LFSR walk inside a region (two rows x all banks per thread)
# MC-054 eviction pairs: one reader walking 64-byte refill lines and one writer
# walking their victims 128 KB on, from one GO (perf_mixed_family.conc_programs).
FAM_EVICT_SEQ  = "evict_seq"
FAM_EVICT_RAND = "evict_rand"
EVICT_FAMILIES = (FAM_EVICT_SEQ, FAM_EVICT_RAND)
# The same pair in basalt-wb-l2's shape (MC-054 ruling 2026-12-21): refills
# capped at 8 in flight, write-backs at 2, distinct ids, victim in the
# refill's set (perf_mixed_family.CACHE_FAMILIES).
FAM_CACHE_SEQ  = "cache_seq"
FAM_CACHE_RAND = "cache_rand"
CACHE_FAMILIES = (FAM_CACHE_SEQ, FAM_CACHE_RAND)
# ... and coupled by the harness's pair gate (chargen PAIR_GATE): a refill
# waits while both victim slots are held, a victim's AW waits for its copy.
FAM_CACHE_SEQ_CP  = "cache_seq_cp"
FAM_CACHE_RAND_CP = "cache_rand_cp"
COUPLED_FAMILIES = (FAM_CACHE_SEQ_CP, FAM_CACHE_RAND_CP)
PAIR_FAMILIES = EVICT_FAMILIES + CACHE_FAMILIES + COUPLED_FAMILIES
WINDOW_FAMILIES = (FAM_MIXED, FAM_ROW_THRASH, FAM_RANDOM) + PAIR_FAMILIES

# Hardware limit: the harness engine's txn_count CSR field is 16-bit
# (WR_BLEN_TXN txn[23:8]). Base suite counts are kept small so a board soak can
# multiply them ~1000x and still fit; a scale that would exceed this is clamped
# (with a note) rather than silently truncated.
TXN_MAX = 0xFFFF


# =============================================================================
# Scenario + result records
# =============================================================================
@dataclass(frozen=True)
class Scenario:
    """One generator setup: an access-pattern family plus generator-side knobs.

    Controller-side knobs (paging scheme, page policy, reorder/OOO, refresh)
    live on ControllerConfig and are crossed against these scenarios by
    run_matrix -- so every generator setup is exercised under every config.
    id_mode stays here because it is how the pattern gen forms AW/AR ids
    (FIXED = single id; LFSR = multi-id traffic); whether the controller then
    schedules those out of order is the config's order_mode (FR-FCFS reorders
    across the whole CAM; in_order does not), and R always returns in AR order.
    """
    name:      str
    family:    str
    burst_len: int = 8
    txn_count: int = 256
    gap:       int = 0
    id_mode:   int = dc.ID_MODE_FIXED       # FIXED single-id; LFSR multi-id
    axi_size:  int = dc.AXI_SIZE_8
    # Per-generator cap on bursts in flight. 0 = as built (GEN_MAX_OUTSTANDING,
    # 32 on the current bitstream). This is the axis for the latency cliff:
    # read bandwidth is bounded by outstanding x AxLEN / (latency + AxLEN), so
    # sweeping it at a fixed AxLEN walks straight up to the knee and flat after
    # it. One bitstream, the whole curve. Values above the built ceiling
    # saturate in RTL, so an over-request reads as a flat tail, not a dip.
    max_outstanding: int = 0
    # Active generator threads. Read only by the half-burst families (TASK-060),
    # whose ordering is defined per thread; the one-dimensional families run
    # one engine and the concurrent runs size themselves from `concurrent`.
    threads:   int = 1
    # Seeded placement (memory-controllers MC-054 step 3): 0 = the hand
    # placement; N moves each injector of a window family to a seeded
    # page-aligned offset (perf_mixed_family.place_offsets, the model's draw).
    place_seed: int = 0

    def burst_bytes(self, geom: Geometry) -> int:
        return self.burst_len * (1 << self.axi_size)


# =============================================================================
# Controller configuration axis (paging / scheduling / refresh)
# =============================================================================
# (There is no reorder-window knob: the CAM+arbiter scheduler reorders across
# every entry under FR-FCFS, and SCHED_POLICY.order_mode is the only lever
# that changes that -- 1 = in_order, 3 = age_threshold.)


@dataclass(frozen=True)
class ControllerConfig:
    """A named preset of the controller's runtime perf knobs (pumice CSRs).

    None = leave at the build-time default. Changing any of these between runs
    is integrity-safe (write and read decode a given address identically), so
    the same data round-trips under every config -- only the *timing* changes.
    """
    name:          str
    scheme:        Optional[int] = None     # dc.SCHEME_* (paging)
    page_policy:   Optional[int] = None     # dc.PAGE_POLICY_*
    order_mode:    Optional[int] = None     # SCHED_POLICY.order_mode (0=FR-FCFS, 1=in_order, 3=age_threshold)
    # TASK-002 axis-1 knobs. These are SCHED_POLICY fields the driver has always
    # accepted and apply() never programmed -- so they INHERITED whatever the
    # previous config left, the exact order-dependence the write-batching
    # comment in apply() warns about. They now go out on every config, default
    # 0 = build default, which is also what makes them sweepable.
    #   prio_sub    0=default 1=none 2=load_over_store 3=age_boost
    #   row_sel     0=oldest  1=most_pending 2=fewest_pending
    #   col_sel     0=oldest  1=most_pending 2=fewest_pending
    #   access_pref 0=default 1=column_first 2=row_first 3=precharge_first
    #   qos_en      1 = factor AxQOS into the pick (age tie-break)
    prio_sub:      Optional[int] = None
    row_sel:       Optional[int] = None
    col_sel:       Optional[int] = None
    access_pref:   Optional[int] = None
    qos_en:        Optional[bool] = None
    age_thresh:    Optional[int] = None     # SCHED_POLICY.age_thresh (MC cycles/16)
    page_mode:     Optional[int] = None     # PAGE_POLICY_CFG.policy_mode (0=legacy)
    page_tr_init:  Optional[int] = None     # PAGE_TIMEOUT_CFG.tr_init
    # page_reset: program the THREE paging fields (page_policy_or,
    # policy_mode, tr_init) to the controller's own RDL reset values, read
    # from its generated regmap -- the power-on state. The resets differ by
    # controller (granite 4/2 since 2026-10-31, pumice 3/0), so a hand-typed copy here cannot
    # be right for both; the regmap is.
    page_reset:    bool = False
    # adapt_time (mode 4) needs ALL of these, and until 2026-09-26 none had a
    # host accessor. TR is clamped to [tr_min, tr_max] on every adjustment, so
    # tr_max=0 pins it to 0 and `tr==0 disables that bank's timeout entirely`;
    # and the whole adjustment is wrapped in `if (check_interval != 0)`, so at
    # the 0 reset TR NEVER MOVES and adapt_time is just fixed_open(tr_init).
    # That is how it has measured on every campaign: "identical to open page".
    # WRITE BATCHING (SCHED_WR_WM) -- TASK-007. Once the write CAM's
    # schedulable occupancy crosses wr_high_wm, writes outrank reads until it
    # falls to wr_low_wm, so a run of writes drains back-to-back and the
    # tWTR/tRTW turnaround is paid ONCE per batch instead of on every direction
    # switch. This is pumice's equivalent of what LiteDRAM does by staying in
    # READ until reads are exhausted (multiplexer.py).
    #
    # The RTL CSR resets to 0 (disabled) and had no host accessor until
    # 6ba9dba62, so this had NEVER run on hardware -- and when first enabled it
    # corrupted, because the DFI-side pacer did not enforce direction
    # turnaround (pumice BUG-017 (was PUMICE-042), fixed 91db52b47).
    #
    # DEFAULT 0 = DISABLED. It was briefly defaulted to 2/1 on the strength of
    # gap 12 and gap 15 being clean (+29.9% / +25.0%, 0 mismatched over 8 reps).
    # Widening the gap coverage immediately found stalls:
    #     hi=2/lo=1  1+1 gap=4   2/4 runs, timeouts=2, [360,0,0,359]
    #     hi=8/lo=4  1+1 gap=11  1/4 runs, timeouts=1, [0,0,1,0]
    # Every failing point has a MATCHING timeout count, so the engines did not
    # complete and the mismatch numbers are partial-run artifacts -- the defect
    # is an intermittent STALL, not (necessarily) corruption. Batching-off is
    # clean at every point tested.
    #
    # This also explains the two bank_gap_sweep runs that died/stalled in the
    # 2+2 stage with batching defaulted on; those were blamed on the sweep
    # script after a gap-12-only check showed no timeouts. Same defect.
    #
    # Do not re-enable by default until the stall is understood. Two gaps is not
    # coverage -- the same sampling error closed pumice BUG-014 (was PUMICE-037) prematurely.
    # TEST_WR_HIGH_WM=2 opts in.
    # Tracks the CSR reset value (2/1, batching ON). Config.apply() PROGRAMS
    # this register, so leaving it at 0/0 would silently defeat the hardware
    # default on every char run. Evidence: 210 concurrent runs at open_page with
    # 0 failures, plus 4 full 14-config matrices (1008 cells) with a single
    # unattributed mismatched beat that never reproduced (BUG-001).
    # Disable per run with TEST_WR_HIGH_WM=0.
    wr_high_wm:    int = int(os.environ.get("TEST_WR_HIGH_WM", "2"))
    wr_low_wm:     int = int(os.environ.get("TEST_WR_LOW_WM", "1"))
    rd_in_order:   bool = True              # HARNESS check-engine R ordering (CTRLR_CFG bit; pumice R is always AR-order)
    refresh:       Optional[Dict[str, int]] = None  # REF_CTRL (set_refresh kw: mode/postpone/pullin)
    # ADDR_MAP.hash_en / hash_seed (memory-controllers MC-054): programmed on
    # EVERY config, 0 when the preset leaves them off, so a hashed cell never
    # leaks into the next one (a scheme write clears hash_en, but the presets
    # with no scheme -- `defaults` -- wrote nothing and inherited it).
    hash_en:       bool = False
    hash_seed:     int = 0
    t_refi:        Optional[int] = None      # refresh interval (MC cycles)
    # PHY data timing: MUST match the board-validated bring-up tuple
    # (TASK-BRINGUP: t_phy_wrlat=1 / t_rddata_en=6; sim loopback overrides via
    # TEST_T_PHY_WRLAT=0). apply() re-programs these EVERY scenario, so a stale
    # hardcode here silently clobbers the leveled value -> writes land shifted
    # -> every read mismatches (0/N integrity). This bit us twice: first with a
    # hardcoded 4, then with the pre-tuple 0.
    t_phy_wrlat:   int = int(os.environ.get("TEST_T_PHY_WRLAT", "1"))
    # Env-overridable, because 6 was never required. A joint
    # (t_rddata_en x rddata_delay) board sweep found EVERY clean pair on the
    # diagonal rddata_delay = t_rddata_en + 1 -- the a7ddrphy's data-vs-valid
    # offset is a fixed 1 cycle, so any rden works if the delay tracks it.
    # rden=6/delay=7 is therefore 5 cycles of avoidable read latency over
    # rden=1/delay=2, and that latency is what inflates tRTW (and cost 17.4%
    # of bus bandwidth at gap 15). A single-axis sweep converges on
    # working-but-slow because a late rddata_en does not corrupt reads -- the
    # a7ddrphy DQ capture free-runs and rddata_en only gates WHEN VALID IS
    # EMITTED, so rddata_delay silently hides the cost.
    t_rddata_en:   int = int(os.environ.get("TEST_T_RDDATA_EN", "1"))
    # rddata_delay slides the read DATA onto the rddata_valid cycle. VERIFIED
    # 75/DDR2-300 value = 7 (ILA 2026-09-05: data arrived 1 cycle after valid
    # at 8; razor-sharp single-cycle optimum 6->fail,7->clean,8->fail). Was
    # MISSING from apply() -> stayed 0 -> every read mismatched.
    # 2, paired with t_rddata_en=1 -- pumice ISSUE-012 (was PUMICE-040).
    #
    # A joint (t_rddata_en x rddata_delay) board sweep found EVERY clean pair on
    # the diagonal rddata_delay = t_rddata_en + 1: the a7ddrphy's data-vs-valid
    # offset is a FIXED 1 cycle, so any t_rddata_en works provided the delay
    # tracks it. The old 6/7 was therefore 5 cycles of read latency buying
    # nothing -- a bring-up artifact, not a feature. A single-axis sweep
    # converges on working-but-slow and nothing flags it: the a7ddrphy DQ
    # capture free-runs and rddata_en only gates WHEN VALID IS EMITTED, so a
    # late rddata_en does not corrupt reads and rddata_delay silently absorbs
    # the cost.
    #
    # MEASURED: single-beat reads 366.8 -> 406.6 MB/s (+10.9%, no overlap
    # across 3 reps each). blen>=2 unchanged (+0.7%, within noise) because
    # those are bandwidth-bound, not latency-bound -- which is exactly the
    # regime ISSUE-001 describes.
    #
    # Does NOT reduce tRTW: occupancy is set by the DRAM driving DQ at CL after
    # the READ command, not by when pumice samples. Proven on the board -- at
    # this alignment with tRTW=8 gaps 13/15 failed exactly as before the
    # pumice BUG-014 (was PUMICE-037) fix, while tRTW=20 is clean at BOTH alignments.
    # None (the default, no TEST_RDDATA_DELAY) = t_rddata_en + the clock plan's
    # data-vs-valid offset, resolved against the bitstream in apply(): 1 + 1
    # at 75 MHz, 1 + 0 at 100 MHz (ddr2_char.read_path_offset; granite
    # ISSUE-002 was this value left at the 75 MHz pair on a 100 MHz board).
    rddata_delay:  Optional[int] = (int(os.environ["TEST_RDDATA_DELAY"])
                                    if "TEST_RDDATA_DELAY" in os.environ else None)
    # Harness DFI command delay (DFI_TUNING.cmd_delay): holds EVERY command,
    # reads included, this many cycles so write data meets the a7ddrphy's
    # write_latency=0. Default 1 = the harness reset value, the value every
    # sweep before 2026-10-31 ran on; programmed every config like the rest.
    cmd_delay:     int = int(os.environ.get("TEST_CMD_DELAY", "1"))
    rd_phase:      int = 0
    wr_phase:      int = 0
    # TASK-047 / MC-014 dual issue: SCHED_POLICY.dual_issue on, and every row
    # command on DFI_PHASE.row_phase (default 1 with the lane, 0 without -- the
    # RDL reset), off both column phases. None (no TEST_DUAL_ISSUE) = the
    # controller's SKU, resolved in apply(): ON for both -- granite since
    # 2026-11-16 (THE FPGA SKU IS THE CONFIGURATION -- the lane is built by
    # default and the MC-014 / MC-017 cells are taken with it), pumice since
    # 2026-11-27 (TASK-047 closed). TEST_DUAL_ISSUE=1 / 0 wins either way;
    # 0 writes the enable off and leaves row_phase at reset. On a bitstream
    # without the lane both fields are inert (DUAL_ISSUE gates them in RTL).
    dual_issue:    Optional[bool] = (os.environ["TEST_DUAL_ISSUE"] != "0"
                                     if "TEST_DUAL_ISSUE" in os.environ else None)
    row_phase:     int = int(os.environ.get("TEST_ROW_PHASE", "1"))
    row_phase_set: bool = "TEST_ROW_PHASE" in os.environ

    def lane_on(self, drv: DDR2CharDriver) -> bool:
        """The runtime row-lane enable this run programs: the explicit
        TEST_DUAL_ISSUE, else the controller's SKU (on for granite and pumice)."""
        if self.dual_issue is not None:
            return self.dual_issue
        return drv.controller in ("granite", "pumice")
    # SCHED_POLICY.fast_rd_release. Reset ON since 2026-11-07 (pumice BUG-033
    # fixed, e91fb524e); TEST_FAST_RD=0 forces it OFF for an A/B, anything
    # else leaves it on. Written explicitly either way so the run's state does
    # not depend on the register's reset value.
    fast_rd:       bool = os.environ.get("TEST_FAST_RD", "1") != "0"
    # SCHED_POLICY.fast_rearm_span (memory-controllers BUG-009): the fast
    # release's re-arm. Unset = left at its reset (the span rule, reset ON
    # since 2026-12-09); TEST_FAST_REARM=0 forces the idle-run rule, =1 the span rule.
    fast_rearm:    Optional[bool] = (None if os.environ.get("TEST_FAST_REARM") in (None, "")
                                     else os.environ.get("TEST_FAST_REARM") != "0")
    # SCHED_POLICY.dir_mode (memory-controllers MC-024; in every controller's
    # map since MC-063): None = the controller's RDL reset (the symmetric
    # direction register on granite / gabbro, the Micro Architect's "power up
    # is the most generic setting"; read priority on pumice / scoria, as their
    # builds ran it before the field existed), False = the symmetric register,
    # True = read priority with SCHED_DIR_RP's wr_starve / wr_burst (None =
    # the reset 512 / 128). Written on every config so a matrix is not
    # order-dependent. TEST_READ_PRIORITY=1 / =0 forces it on / off for every
    # config of a run (an A/B), as TEST_DUAL_ISSUE does the lane; unset = None.
    read_priority: Optional[bool] = (None if os.environ.get("TEST_READ_PRIORITY") in (None, "")
                                     else os.environ.get("TEST_READ_PRIORITY") == "1")
    # TEST_WR_STARVE / TEST_WR_BURST override SCHED_DIR_RP for every config of
    # a run (an A/B, memory-controllers ISSUE-025); unset = the 512 / 128 written below.
    # TEST_DIR_STARVE overrides SCHED_DIR_STARVE.starve (DIR_ADAPT's bound) for
    # every config of a run; unset = not written (reset 512). ISSUE-025 A/B.
    dir_starve:    Optional[int] = (None if os.environ.get("TEST_DIR_STARVE") in (None, "")
                                    else int(os.environ["TEST_DIR_STARVE"], 0))
    wr_starve:     Optional[int] = (None if os.environ.get("TEST_WR_STARVE") in (None, "")
                                    else int(os.environ["TEST_WR_STARVE"], 0))
    wr_burst:      Optional[int] = (None if os.environ.get("TEST_WR_BURST") in (None, "")
                                    else int(os.environ["TEST_WR_BURST"], 0))
    # SCHED_WR_WM.wr_batch_max (the BANK_PICK write-hold cap, pumice reset 16):
    # None = left at its reset; TEST_WR_BATCH_MAX=<n> writes it on every config
    # of a run, as an A/B (memory-controllers ISSUE-025).
    wr_batch_max:  Optional[int] = (None if os.environ.get("TEST_WR_BATCH_MAX") in (None, "")
                                    else int(os.environ["TEST_WR_BATCH_MAX"], 0))
    # JEDEC DDR2 timings (MC cycles) derived from the part + the MC clock.
    # Until 2026-09-08 nothing programmed TIMINGS_*, so every board number was
    # taken on the RDL resets (tRCD/tRP 15 cycles, tCCD 4 = 8 CK, tREFI 1950
    # cycles = 26 us at 75 MHz). Default ON; TEST_JEDEC_TIMINGS=0 restores the
    # reset values for an A/B. PUMICE_MC_CLK_HZ selects the derivation clock;
    # the 100 MHz default is safe (never fewer cycles) on any slower board clock,
    # and the 75 MHz board build should export PUMICE_MC_CLK_HZ=75000000.
    jedec_timings: bool = os.environ.get("TEST_JEDEC_TIMINGS", "1") != "0"
    # The CONTROLLER clock, which is what every JEDEC timing is converted into
    # cycles against. This board is 75 MHz (ddr2_char_top: PUMICE_SYS_75 ->
    # FPGA_CLK_HZ 75_000_000; 66.67 MHz without it) -- it was NEVER 100.
    #
    # The old 100 MHz default silently mis-programmed every timing on every
    # sweep in this area. Most land conservative at a slower clock, because a
    # cycle count computed for a faster clock buys MORE real time -- but tREFI
    # errs the other way: 780 cycles is 7.8 us at 100 MHz and 10.8 us at the
    # measured 72 MHz, so the part was refreshed ~38% less often than JEDEC
    # allows, for the whole pumice BUG-014 (was PUMICE-037) investigation. Deriving it from the
    # board (see check_mc_clk_hz) beats trusting this number.
    # None (the default, no PUMICE_MC_CLK_HZ) = the bitstream's own clock,
    # BUILD_CLK_HZ, read in apply() (2026-11-09; before that a 75 MHz constant
    # that a 100 MHz board had to override by hand -- tRC 5 where 7 is needed
    # when it was not). 75 MHz stays the fallback for a driver with no clock
    # register.
    mc_clk_hz:     Optional[int] = (int(float(os.environ["PUMICE_MC_CLK_HZ"]))
                                    if "PUMICE_MC_CLK_HZ" in os.environ else None)

    def resolved(self, drv: DDR2CharDriver) -> "ControllerConfig":
        """This config with its board-dependent fields filled from the
        bitstream: rddata_delay = t_rddata_en + the data-vs-valid offset
        (``drv.read_path_expected_offset()``: the offset a leveling sweep found
        on this connection when there is one, else the clock plan's table), and
        mc_clk_hz = BUILD_CLK_HZ. An explicit value (a preset, or the
        TEST_RDDATA_DELAY / PUMICE_MC_CLK_HZ environment) wins. A new object:
        presets are frozen."""
        rddly = self.rddata_delay
        if rddly is None:
            rddly = self.t_rddata_en + drv.read_path_expected_offset()
        hz = self.mc_clk_hz
        if hz is None:
            mhz = drv.clk_mhz()
            hz = int(round(mhz * 1e6)) if mhz else 75_000_000
        return replace(self, rddata_delay=rddly, mc_clk_hz=hz)

    def apply(self, drv: DDR2CharDriver) -> None:
        if self.rddata_delay is None or self.mc_clk_hz is None:
            self.resolved(drv).apply(drv)
            return
        # rd_in_order + the DFI latencies live on the harness CTRLR_CFG (one
        # non-rmw write, so always send the known-good latencies with it).
        # The read-path pair (t_rddata_en, rddata_delay) goes out as a unit:
        # soft_reset clears the alignment, a read one cycle off valid
        # mismatches 100%, and the driver's diagonal check must see the pair
        # traffic will run on, not the half-written one.
        drv.set_controller_cfg(memtype=dc.MEMTYPE_DDR2,
                               t_phy_wrlat=self.t_phy_wrlat,
                               t_rddata_en=self.t_rddata_en,
                               rd_in_order=self.rd_in_order,
                               rddata_delay=self.rddata_delay)
        # Program the read-capture phase every scenario for the same reason.
        lane = self.lane_on(drv)
        row_phase = self.row_phase if (lane or self.row_phase_set) else drv.fixed_row_phase()
        drv.set_dfi_phase(rd_phase=self.rd_phase, wr_phase=self.wr_phase,
                          row_phase=row_phase)
        drv.set_dfi_cmd_delay(self.cmd_delay)
        # JEDEC timings BEFORE the per-config refresh override below, so a
        # config's deliberate t_refi (the *_refresh pair) still wins.
        if self.jedec_timings:
            # Derive tRTW from the alignment this config ACTUALLY programs,
            # not from the derivation's defaults.
            applied = drv.set_jedec_timings(
                self.mc_clk_hz, t_rddata_en=self.t_rddata_en,
                rddata_delay=self.rddata_delay,
                t_phy_wrlat=self.t_phy_wrlat, cmd_delay=self.cmd_delay,
                row_phase=row_phase or 0)
            print(f"[config {self.name}] jedec timings @ {self.mc_clk_hz/1e6:.2f} MHz: "
                  + " ".join(f"{k}={v}" for k, v in applied.items()),
                  file=sys.stderr, flush=True)
        # EVERY mode axis is programmed on EVERY config, defaulting to 0 =
        # "build default". Skipping a field when the preset leaves it None
        # makes the matrix ORDER-DEPENDENT: the config inherits whatever the
        # previous one programmed. That is not hypothetical -- on 2026-09-10
        # `refresh_credit` (a CLOSE-page preset) measured 574 MB/s when it ran
        # straight after `rbl_dyn`, because it inherited page_mode=7 and the
        # predictor kept the page open; standalone the same preset measures
        # 33.8. A characterization campaign whose numbers depend on run order
        # is worthless, so nothing is left to inherit.
        if self.scheme is not None:
            drv.set_addr_map_scheme(self.scheme)
        if "hash_en" in drv.pumice.regs.registers.get("ADDR_MAP", {}):
            drv.pumice.set_addr_map(hash_en=int(self.hash_en), hash_seed=self.hash_seed)
        elif self.hash_en:
            raise ValueError(f"[config {self.name}] asks for ADDR_MAP.hash_en; this map has none")
        if self.page_reset:
            dev = drv.pumice
            pol = dev.field_default("REFRESH_TUNING", "page_policy_or")
            tr = dev.field_default("PAGE_TIMEOUT_CFG", "tr_init")
            mode = dev.field_default("PAGE_POLICY_CFG", "policy_mode")
            print(f"[config {self.name}] paging at the RDL resets: page_policy_or={pol} "
                  f"policy_mode={mode} tr_init={tr}", file=sys.stderr, flush=True)
        else:
            pol = self.page_policy if self.page_policy is not None else 0
            tr = self.page_tr_init if self.page_tr_init is not None else 0
            mode = self.page_mode if self.page_mode is not None else 0
        drv.set_page_policy(pol)
        if self.t_refi is not None:
            drv.set_refresh_interval(self.t_refi)
        # REF_CTRL is pumice's (refresh mode / postpone / pull-in credits);
        # granite's map has no such register (pumice TASK-056). A config that
        # ASKS for refresh elasticity on a controller without the register is
        # a mistake and says so; the default is simply not written.
        if drv.pumice.has("REF_CTRL"):
            drv.set_refresh(**(self.refresh if self.refresh is not None
                               else {"mode": 0, "postpone": 0, "pullin": 0}))
        elif self.refresh is not None:
            raise ValueError(f"config asks for refresh={self.refresh} but the "
                             f"{drv.controller} CSR map has no REF_CTRL")
        # The mode-5 predictor table shape used to be programmed here, before
        # the mode select. Paging mode 5 RETIRED 2026-09-27 (TASK-014), so there
        # is no table and no set_page_access_cfg.
        # PAGE_TIMEOUT_CFG, EVERY config, BEFORE the mode select -- and exactly
        # one writer, which is why set_page_mode is called with tr_init=None
        # below.
        #
        # Unconditional, because an unprogrammed field inherits the previous
        # config's value and here that also silently disables the mode: this was
        # once guarded on `page_tr_init is not None`, which left a later config
        # running on an earlier one's TR. Order-dependence is the thing every
        # axis here is written to avoid.
        #
        # tr_init is now the register's ONLY live field: tr_min/tr_max/tr_step
        # were the adapt_time clamps and became reserved 2026-09-27 with mode 4.
        # PAGE_ADAPT_CFG is deleted, so there is no set_page_adapt_cfg either.
        drv.set_page_timeout_cfg(tr_init=tr)
        drv.set_page_mode(mode)
        # Write batching (TASK-007). Programmed on EVERY config for the same
        # reason the other mode axes are: leaving it to inherit whatever the
        # previous config set makes the matrix order-dependent.
        drv.set_sched_wr_wm(self.wr_high_wm, self.wr_low_wm)
        # EVERY axis-1 field, every config -- same rule as the mode axes above.
        # Leaving one unprogrammed makes the matrix order-dependent: a config
        # measured after one that set row_sel would silently inherit it, and
        # the result would depend on suite order rather than on the config.
        drv.set_sched_policy(
            order_mode=self.order_mode if self.order_mode is not None else 0,
            # CHAR_AGE_THRESH=<n> (env) fills the field for every config that
            # leaves it unset: granite's store reads it as the pool-age
            # threshold (HAS_AGE builds, memory-controllers MC-058), pumice
            # as 16*n cycles under order_mode 3. Without it the field gets
            # the controller's own RDL reset (granite 4 since 2026-12-25,
            # pumice 0), read from the regmap like page_reset: until then
            # this wrote 0, which would have turned granite's default off.
            age_thresh=(self.age_thresh if self.age_thresh is not None
                        else int(os.environ["CHAR_AGE_THRESH"], 0)
                        if os.environ.get("CHAR_AGE_THRESH", "").strip()
                        else drv.pumice.field_default("SCHED_POLICY", "age_thresh")),
            prio_sub=self.prio_sub if self.prio_sub is not None else 0,
            row_sel=self.row_sel if self.row_sel is not None else 0,
            col_sel=self.col_sel if self.col_sel is not None else 0,
            access_pref=self.access_pref if self.access_pref is not None else 0,
            qos_en=bool(self.qos_en) if self.qos_en is not None else False,
            dual_issue=lane if (lane or self.dual_issue is not None) else None,
            fast_rd_release=bool(self.fast_rd),
            fast_rearm_span=self.fast_rearm)
        drv.set_dir_mode(read_priority=self.read_priority,
                         wr_starve=self.wr_starve if self.wr_starve is not None else 512,
                         wr_burst=self.wr_burst if self.wr_burst is not None else 128)
        if self.wr_batch_max is not None:
            drv.set_sched_wr_batch_max(self.wr_batch_max)
        if self.dir_starve is not None:
            drv.set_sched_dir_starve(self.dir_starve)


# Presets. Every knob here is a CSR the CURRENT controller reads (2026-09-09
# cleanup: the pre-rearchitecture lookahead / force_inorder knobs and the
# presets that only differed by them -- reorder, lever_* -- are gone; a
# "reorder" run is `open_page`, since FR-FCFS reorders by default).
#
# Levers, one per axis:
#   scheme       ADDR_MAP.bank_lsb        ROW_MAJOR | BANK_INTERLEAVE
#   page_policy  REFRESH_TUNING.policy_or CLOSE | OPEN   (static policies)
#   page_mode    PAGE_POLICY_CFG.mode     4 adapt_time, 5 adapt_access
#   order_mode   SCHED_POLICY.order_mode  0 FR-FCFS | 1 in_order | 3 age_threshold
#   t_refi       TIMINGS_RFC_REFI.tREFI   refresh-bandwidth stress
#   refresh      REF_CTRL                 mode / postpone / pullin credits
# `close_page` = row-major, CLOSE-page, FR-FCFS: the experiment's REFERENCE
# CORNER, deliberately the pessimal one so each axis shows a clean single-lever
# delta. Every other preset changes one lever from it, except the predictor
# set, which sits on open_page (a predictor's job is deciding when to close an
# open row).
#
# It was called `baseline` until 2026-09-25. That name read as "the shipping
# default", which it never was, and the ~34-46 MB/s it reports kept being
# quoted as pumice's default performance -- most recently by the author of the
# fifteen-line warning that used to sit here explaining not to do that. A name
# needing that much defence is the wrong name, so it now says what it is.
#
# Close page at the board geometry costs one ACT per BEAT (one AXI beat is one
# DRAM burst at BL4 x16, and auto-precharge throws the row away after every
# column), hence ~34-46 MB/s. That is a property of the reference corner.
#
# THE SHIPPING DEFAULT IS `defaults` BELOW: 555-572 MB/s measured on the board,
# 92-95% of the 600 MB/s ceiling at 75 MHz.
CONFIGS: Dict[str, ControllerConfig] = {
    # THE POWER-ON STATE: every other lever left None (written 0 = build
    # default) and the paging fields at the controller's RDL resets, read from
    # its regmap (page_reset). Granite resets to the hybrid (policy_mode 4,
    # tr_init 2; fixed_open, mode 3, until 2026-10-31, so a "defaults" column
    # in an earlier granite CSV is fixed_open and one from 2026-10-31 on is
    # the hybrid); pumice to policy_mode 3 with tr_init 0, which disables the
    # timeout. Until 2026-10-30 this row wrote 0/0, so on both controllers it
    # measured open page with the drain AP -- not what the board comes up in.
    # Pumice BUG-003, the reason the reset was once reverted, closed
    # 2026-09-27; granite was re-checked 2026-10-30 at read gaps 0/8/15 and
    # TR 1/2 with zero bank-state violations at the DRAM model.
    "defaults": ControllerConfig("defaults", page_reset=True),
    # the read-priority direction register (memory-controllers MC-024) on the
    # power-on settings: the mixed cells' optimized setting, a CSR write away
    # from `defaults` (granite only; a pumice map raises)
    "rd_priority": ControllerConfig("rd_priority", page_reset=True, read_priority=True),
    "close_page": ControllerConfig(
        "close_page", scheme=dc.SCHEME_ROW_MAJOR, page_policy=dc.PAGE_POLICY_CLOSE,
        order_mode=0, rd_in_order=True),
    # ---- axis: address map ------------------------------------------------
    "bank_interleave": ControllerConfig(
        "bank_interleave", scheme=dc.SCHEME_BANK_INTERLEAVE,
        page_policy=dc.PAGE_POLICY_CLOSE, order_mode=0, rd_in_order=True),
    # ---- axis: page policy (static) --------------------------------------
    "open_page": ControllerConfig(
        "open_page", scheme=dc.SCHEME_ROW_MAJOR, page_policy=dc.PAGE_POLICY_OPEN,
        order_mode=0, rd_in_order=True),
    "open_interleave": ControllerConfig(
        "open_interleave", scheme=dc.SCHEME_BANK_INTERLEAVE,
        page_policy=dc.PAGE_POLICY_OPEN, order_mode=0, rd_in_order=True),
    # ---- axis: scheduling order ------------------------------------------
    # in_order: per-channel FIFO on the base bitstream (each CAM issues its
    # oldest entry; the arbiter's read/write preference picks the side);
    # global read-vs-write age order needs the PUMICE_ENHANCED build.
    "inorder": ControllerConfig(
        "inorder", scheme=dc.SCHEME_ROW_MAJOR, page_policy=dc.PAGE_POLICY_CLOSE,
        order_mode=1, rd_in_order=True),
    # ---- axis 1 sub-policies (TASK-002) ---------------------------------
    # All on OPEN page, because that is what the board ships and because the
    # close-page corner is command-bus bound (~49% ceiling) -- an arbiter
    # tie-break cannot show through a limit set elsewhere. Each changes ONE
    # field from `open_page` so the delta is attributable.
    "prio_load_over_store": ControllerConfig(
        "prio_load_over_store", scheme=dc.SCHEME_ROW_MAJOR,
        page_policy=dc.PAGE_POLICY_OPEN, order_mode=0, prio_sub=2,
        rd_in_order=True),
    "prio_age_boost": ControllerConfig(
        "prio_age_boost", scheme=dc.SCHEME_ROW_MAJOR,
        page_policy=dc.PAGE_POLICY_OPEN, order_mode=0, prio_sub=3,
        rd_in_order=True),
    "row_most_pending": ControllerConfig(
        "row_most_pending", scheme=dc.SCHEME_ROW_MAJOR,
        page_policy=dc.PAGE_POLICY_OPEN, order_mode=0, row_sel=1,
        rd_in_order=True),
    "row_fewest_pending": ControllerConfig(
        "row_fewest_pending", scheme=dc.SCHEME_ROW_MAJOR,
        page_policy=dc.PAGE_POLICY_OPEN, order_mode=0, row_sel=2,
        rd_in_order=True),
    "col_most_pending": ControllerConfig(
        "col_most_pending", scheme=dc.SCHEME_ROW_MAJOR,
        page_policy=dc.PAGE_POLICY_OPEN, order_mode=0, col_sel=1,
        rd_in_order=True),
    "col_fewest_pending": ControllerConfig(
        "col_fewest_pending", scheme=dc.SCHEME_ROW_MAJOR,
        page_policy=dc.PAGE_POLICY_OPEN, order_mode=0, col_sel=2,
        rd_in_order=True),
    "qos_on": ControllerConfig(
        "qos_on", scheme=dc.SCHEME_ROW_MAJOR, page_policy=dc.PAGE_POLICY_OPEN,
        order_mode=0, qos_en=True, rd_in_order=True),
    "pref_column_first": ControllerConfig(
        "pref_column_first", scheme=dc.SCHEME_ROW_MAJOR,
        page_policy=dc.PAGE_POLICY_OPEN, order_mode=0, access_pref=1,
        rd_in_order=True),
    "pref_row_first": ControllerConfig(
        "pref_row_first", scheme=dc.SCHEME_ROW_MAJOR,
        page_policy=dc.PAGE_POLICY_OPEN, order_mode=0, access_pref=2,
        rd_in_order=True),
    "inorder_open": ControllerConfig(
        "inorder_open", scheme=dc.SCHEME_ROW_MAJOR, page_policy=dc.PAGE_POLICY_OPEN,
        order_mode=1, rd_in_order=True),
    # age_threshold: FR-FCFS until a reference is older than 16*age_thresh
    # MC cycles, then only boosted entries issue (a starvation bound).
    "age_thr": ControllerConfig(
        "age_thr", scheme=dc.SCHEME_ROW_MAJOR, page_policy=dc.PAGE_POLICY_OPEN,
        order_mode=3, age_thresh=8, rd_in_order=True),
    # ---- axis: page-policy predictors (Axis 2 modes 4..7, on open_page) --
    # Sim-validated shape: acc ctr_open_max=2/ctr_init=0 (test_pumice_core_acc).
    # ---- TASK-013: predictor configs that actually predict -----------------
    # `adapt_time` above is mode 4 with tr_init and NOTHING ELSE, which is
    # fixed_open(24) wearing mode 4's name: the adjustment is gated on
    # `check_interval != 0` and TR is clamped to [tr_min, tr_max] = [0, 0].
    # Every "adapt_time is identical to open page" result on record was
    # measuring a mode that had never once adapted.
    #
    # tr_min is 2, NOT 0. `tr == 0 disables that bank's timeout entirely`, so
    # a tr_min of 0 lets TR decay to 0 and the mode silently degenerates into
    # plain open page -- the same way it has been failing all along, just by a
    # different route.
    #
    # WHAT MODE 4 CAN AND CANNOT WIN. r_mc is ONE GLOBAL signed counter and
    # the adjust loop applies that single decision to every r_tr[b], all of
    # which start at tr_init -- so all eight per-bank TR registers are
    # provably identical for all time and policy_scope=0's "per-bank TR" is a
    # fiction. Heterogeneous-traffic-across-banks therefore CANNOT be the
    # contrivance. The only honest win left is temporal: converge on the right
    # TR without being told it. That is measured against the ladder below, not
    # against a single fixed point.
    # SIM-SIZED mode 4. At txn_scale=1 a scenario is 8 transactions -- order
    # 70 controller cycles -- and adapt_time_tuned needs 14 check intervals of
    # 1024 to walk TR from tr_init to tr_max: ~14,336 cycles, a factor of ~200
    # more run than exists. The adjustment logic therefore NEVER FIRES in sim,
    # so a sim pass proves the config programs, NOT that the mode adapts, and
    # the bandwidth verdict has to come from the board. This variant shrinks
    # the interval so the adjust path is at least exercised somewhere a
    # waveform can be read; it is not the configuration to quote numbers from.
    # AUTO-PRECHARGE vs BACKGROUND PRECHARGE, mechanism isolated (Sean asked
    # 2026-09-26: "I wouldn't expect auto-precharge to be very performant").
    # close_page closes every row via AP; fixed_open_tr1 closes every row via a
    # background explicit PRE after one idle cycle. Same POLICY (close on
    # sight), different MECHANISM. tr2 already beat close_page 436.8 vs 144.2
    # but spares rows reused within 2 idle cycles, so part of that gap is
    # policy; tr1 removes almost all of the policy difference and leaves the
    # mechanism.
    # MODE 2 PROPER -- the test that close_page is NOT. close_page is
    # page_policy=CLOSE with policy_mode=0, so its auto-precharge comes from the
    # LEGACY w_ap path and ap_mode_en_o is 0: it never exercises `ap_close_o` at
    # all. `ap_close_o` is the port mode 5 drives, and NOTHING has ever driven it
    # on hardware -- no config sets policy_mode=2, and mode 5's close_pred_o
    # does not assert. So "the AP datapath is proven good" was proven about the
    # wrong path.
    #
    # This config sets page_policy=OPEN (legacy AP off) and policy_mode=2, so
    # ap_mode_en_o=1 and ap_close_o={all 1}. Any auto-precharge behaviour it
    # shows comes from ap_close_o and nothing else. If it looks like close_page
    # (ACT ~160k, PRE ~0), ap_close_o works and mode 5's fault is close_pred_o.
    # If it looks like open_page, ap_close_o is broken on the board and THAT is
    # mode 5's real fault.
    "static_close_mode2": ControllerConfig(
        "static_close_mode2", scheme=dc.SCHEME_ROW_MAJOR,
        page_policy=dc.PAGE_POLICY_OPEN, page_mode=2,
        order_mode=0, rd_in_order=True),
    "fixed_open_tr1": ControllerConfig(
        "fixed_open_tr1", scheme=dc.SCHEME_ROW_MAJOR,
        page_policy=dc.PAGE_POLICY_OPEN, page_mode=3, page_tr_init=1,
        order_mode=0, rd_in_order=True),
    # drain_timeout_trN (mode 4 as first built, 2026-10-30: drain AP plus
    # the idle timeout) measured bit-identical to open_page and was REMOVED
    # the same day when mode 4 became the hybrid -- see hybrid_trN below.
    # IS MODE 5's SIM/BOARD DIVERGENCE A REFRESH ARTEFACT? (Sean, 2026-09-26.)
    # Sim converts ~60%% of cold activations, the board ~3%%, on identical
    # stimulus. The refresh PRESSURE differs by 117x between them:
    #   sim   REF=74  vs ACT=26     -> 2.85 refreshes per activation
    #   board REF=810 vs ACT=33427  -> 0.024 refreshes per activation
    # A refresh drains every bank with PREA. PREA does not teach the counter
    # (learning is gated on w_is_pre == OP_PRE), but it DOES claim the fall
    # (w_pre_claims includes w_is_prea), which suppresses auto-precharge-close
    # detection, and it leaves every bank closed so the next ACT reads EMPTY
    # rather than MISS. At 2.85 refreshes per activation that is not a
    # correction on the measurement, it IS the measurement.
    # These vary ONLY t_refi under adapt_access.
    "open_page_fastref": ControllerConfig(
        "open_page_fastref", scheme=dc.SCHEME_ROW_MAJOR,
        page_policy=dc.PAGE_POLICY_OPEN, t_refi=0x0100,
        order_mode=0, rd_in_order=True),
    # DOES MODE 4 ADAPT, OR JUST DECAY TO ITS FLOOR? Every stimulus measured so
    # far has adapt_time_tuned landing EXACTLY on fixed_open_tr2 -- and tr_min
    # is 2. The hypothesis that fits every point is that MC is dominated by
    # "held too long" (a conflict PRE on a bank whose timer had not expired),
    # so TR shrinks monotonically to tr_min and stays, making adapt_time
    # identical to fixed_open(tr_min) by construction rather than by learning.
    #
    # These two move ONLY the floor. If adapt tracks the floor instead of the
    # workload, the adaptation machinery earns nothing and mode 4 is subsumed
    # by mode 3 -- the same verdict RBL's mode 7 got.
    # The fixed-TR ladder mode 4 has to beat. A single fixed_open point is not
    # a fair opponent: the claim for an adaptive TR is that ONE config tracks
    # the per-workload optimum, so the reference is the BEST of this ladder
    # per workload, and the question is whether adapt_time_tuned matches it
    # without retuning.
    # BUG-003 decides between two fixes on this number. TR=2 is the measured
    # optimum (+33%) and TR<=2 is the value that breaks the read return, so the
    # question is whether TR=3 -- the smallest SAFE value -- keeps the win. If it
    # does, clamping the floor to 3 is a complete fix. If it drops toward TR=4's
    # 368.6, the win needs the proper per-bank outstanding-read gate.
    **{f"fixed_open_tr{tr}": ControllerConfig(
        f"fixed_open_tr{tr}", scheme=dc.SCHEME_ROW_MAJOR,
        page_policy=dc.PAGE_POLICY_OPEN, page_mode=3, page_tr_init=tr,
        order_mode=0, rd_in_order=True)
       for tr in (1, 2, 3, 4, 8, 16, 32, 64)},
    # Page mode 4, the HYBRID (2026-10-30): auto-precharge on a known
    # conflict, a drained-queue close only where the bank's history allows
    # it, the idle timeout for the rest. Proxy 75 MHz: col_ilv 504 (drain AP
    # 508, fixed_open 456), half_oct 4 threads 278 (drain AP 236, fixed_open
    # 278) -- each family at the better of the two.
    **{f"hybrid_tr{tr}": ControllerConfig(
        f"hybrid_tr{tr}", scheme=dc.SCHEME_ROW_MAJOR,
        page_policy=dc.PAGE_POLICY_OPEN, page_mode=4, page_tr_init=tr,
        order_mode=0, rd_in_order=True)
       for tr in (1, 2, 4)},
    # ---- axis: refresh ----------------------------------------------------
    "fast_refresh": ControllerConfig(
        "fast_refresh", scheme=dc.SCHEME_ROW_MAJOR,
        page_policy=dc.PAGE_POLICY_CLOSE, order_mode=0, t_refi=0x0100,
        rd_in_order=True),
    "slow_refresh": ControllerConfig(
        "slow_refresh", scheme=dc.SCHEME_ROW_MAJOR,
        page_policy=dc.PAGE_POLICY_CLOSE, order_mode=0, t_refi=0x7FFF,
        rd_in_order=True),
    # JEDEC refresh credits: postpone up to 8 under demand, pull in up to 8
    # on idle (REF_CTRL) -- the refresh-elasticity lever vs strict tREFI.
    # AXIS-3 UNDER OPEN PAGE. The three configs above all pin CLOSE page, so
    # every axis-3 number to date was taken in the ~34 MB/s regime where
    # refresh matters least: the same absolute stall is a far smaller fraction
    # of a 34 MB/s run than of a 554 MB/s one. These are the same three levers
    # on the page policy the board actually ships, which is where a refresh
    # cost is worth knowing. (TASK-002 "what is NOT yet characterized".)
    "refresh_credit_open": ControllerConfig(
        "refresh_credit_open", scheme=dc.SCHEME_ROW_MAJOR,
        page_policy=dc.PAGE_POLICY_OPEN, order_mode=0,
        refresh={"postpone": 8, "pullin": 8}, rd_in_order=True),
    "fast_refresh_open": ControllerConfig(
        "fast_refresh_open", scheme=dc.SCHEME_ROW_MAJOR,
        page_policy=dc.PAGE_POLICY_OPEN, order_mode=0, t_refi=0x0100,
        rd_in_order=True),
    "slow_refresh_open": ControllerConfig(
        "slow_refresh_open", scheme=dc.SCHEME_ROW_MAJOR,
        page_policy=dc.PAGE_POLICY_OPEN, order_mode=0, t_refi=0x7FFF,
        rd_in_order=True),
    "refresh_credit": ControllerConfig(
        "refresh_credit", scheme=dc.SCHEME_ROW_MAJOR,
        page_policy=dc.PAGE_POLICY_CLOSE, order_mode=0,
        refresh={"postpone": 8, "pullin": 8}, rd_in_order=True),
}

# MC-054: the ADDR_MAP.hash_en twin of the three corners, named as the model
# names them (char_model.with_hash: <config>_h<seed hex>), seed 0.
MC054_HASH_SEED = 0
MC054_BASE_CONFIGS = ("defaults", "open_page", "close_page")
CONFIGS.update({f"{n}_h{MC054_HASH_SEED:x}": replace(CONFIGS[n], name=f"{n}_h{MC054_HASH_SEED:x}",
                                                       hash_en=True, hash_seed=MC054_HASH_SEED)
                for n in MC054_BASE_CONFIGS})
CLOSE_PAGE = CONFIGS["close_page"]
# The default matrix isolates one lever per axis (map, page policy, order).
# `defaults` leads: the power-on state is the first thing a reader should see,
# and the reference corner sits next to it for the single-lever delta.
# The write-starvation bound sweep (memory-controllers ISSUE-025, Micro Architect
# 2026-12-17: find where the cliff is, in 8-cycle steps). `defaults` plus one
# write to SCHED_DIR_STARVE.starve (DIR_ADAPT's bound; reset 128, 512 until 2026-12-17). Spec
# "dstarve" in a profile's configs names all of them.
DIR_STARVE_STEPS: Tuple[int, ...] = tuple(range(8, 513, 8))
CONFIGS.update({f"dstarve{v}": ControllerConfig(f"dstarve{v}", page_reset=True, dir_starve=v)
                for v in DIR_STARVE_STEPS})

DEFAULT_MATRIX = ["defaults", "close_page", "bank_interleave", "open_page",
                  "inorder", "age_thr"]


def resolve_configs(spec) -> List[ControllerConfig]:
    """Resolve a config spec to ControllerConfig objects.

    spec may be: a list of names/objects, or a string -- "matrix" (the default
    isolating set), "all" (every preset), or a comma-separated name list.
    """
    if isinstance(spec, str):
        if spec == "matrix":
            names = list(DEFAULT_MATRIX)
        elif spec == "all":
            names = list(CONFIGS)
        else:
            names = [s.strip() for s in spec.split(",") if s.strip()]
    else:
        names = list(spec)
    out: List[ControllerConfig] = []
    for n in names:
        if isinstance(n, ControllerConfig):
            out.append(n)
        elif n in CONFIGS:
            out.append(CONFIGS[n])
        else:
            raise ValueError(f"unknown controller config {n!r}; "
                             f"available: {sorted(CONFIGS)}")
    return out


@dataclass(frozen=True)
class Meter:
    """Immutable snapshot of one axi_bus_meter (R or W data channel)."""
    prod:  int
    bp:    int
    starv: int
    idle:  int

    @property
    def total(self) -> int:
        return self.prod + self.bp + self.starv + self.idle

    @property
    def util(self) -> float:
        return (self.prod / self.total) if self.total else 0.0


@dataclass(frozen=True)
class PageStats:
    """In-controller mode telemetry (pumice CSRs), as a DELTA over one phase.

    These are the counters Sean directed stay inside pumice ("keep tracking
    things like paging results and anything else that is easy but interesting"),
    and they are the PRIMARY signal for [[TASK-002]]: bandwidth says which
    setting won, these say why.

    TWO TRAPS, both of which produce a plausible-looking wrong number:

    1. `PAGE_STATS_HIT` IS NOT HITS. The RTL increments it on `w_is_col` --
       EVERY column op, hit or not (the RDL field says so now; it used to claim
       "column ops issued to an already-open row"). So `hit / (hit+miss+empty)`,
       the obvious reading, is meaningless: it mixes a per-ACCESS count with two
       per-ACT counts.

       `(col_ops - acts) / col_ops` is what this class computes, and it is a
       LOWER BOUND, not the rate. It can go NEGATIVE: under a background-close
       mode a row can be opened, hit by the timeout precharge before its column
       command issues, and reopened -- two activations for one column op
       (measured in sim: 49 ACTs against 48 column ops). `row_hit_rate` clamps
       at zero for that reason, NOT because of a window boundary.

       The SOUND source is `OBS_ROW_HIT[8]` (0x080..0x09C), which counts hits
       per bank directly; it was undriven until pumice BUG-020 and read zero, so
       this bound was all there was. Moving `row_hit_rate` onto it is pumice
       ISSUE-014's remaining item -- it costs eight more register reads per
       snapshot on the board's UART path, which is why it is a deliberate change
       and not a drive-by.

    2. THE SCALE IS PER COLUMN OP, NOT PER AXI BURST, and that sets a FLOOR on
       the hit rate that is easy to mistake for a good result. One AXI burst
       spans several column ops, and every column op after the first lands on
       the row its predecessor just opened, so a workload that misses on EVERY
       burst still reports a high rate.

       THE FLOOR MOVES WITH THE DRAM BURST LENGTH, so it is not a constant to
       memorise:
         board, BL4 x16 (8 B/col op): AxLEN=8 -> 64 B -> 8 col ops, floor 87.5%
         sim default, BL8 (16 B/col op):        -> 4 col ops, floor 75.0%
       Both measured. The board run confirms it exactly -- col_major_interleaved
       reads 87.5% with ACT/txn 1.00 ("every burst missed"), and close page
       reads 0.0% with ACT/txn 8.17, i.e. one activate per column op.

       Only close page reaches 0%, because it auto-precharges after each column
       op. So when comparing paging MODES, read ACT PER TRANSACTION
       (`CharRecord.rd_acts_per_txn`), not the rate: ACT/txn is invariant to
       burst length, while the rate's floor is not, and the rate compresses
       exactly the differences the sweep exists to resolve.

    3. The counters are FREE-RUNNING and clear only on `aresetn`. `clear_stats()`
       is the HARNESS clear (meters, trace pointer) and does not touch them, and
       a soft_reset between points would wipe the config under test. So an
       absolute read accumulates across every scenario in the session and each
       point looks progressively worse than the last. Always take a before/after
       delta -- that is what `__sub__` is for.
    """
    col_ops: Optional[int]  # PAGE_STATS_HIT -- every column op (NOT hits); None on a build without the counter (granite)
    miss:    int        # PAGE_STATS_MISS  -- ACT after a conflict PRE (thrash)
    empty:   int        # PAGE_STATS_EMPTY -- ACT to an idle bank (cold open)
    acts:    int        # SCHED_STATS_ACT  -- == miss + empty
    pres:    int        # SCHED_STATS_PRE  -- PRE + PREA
    refs:    int        # REF_STATS_REF    -- REFab + REFpb (SEE THE WARNING)
    # TASK-012: REFs that issued with work pending. Contamination-free by
    # construction -- the CAMs are empty while the host is idle between reads,
    # so UART round trips are not counted. This is the MEASURED refresh cost;
    # refs_in_window() only ever ESTIMATED it from tREFI.
    refs_busy: int = 0
    # tREFI in MC cycles, as programmed. Carried so `refs` can be judged
    # against the window it is quoted beside -- see refs_are_wall_clock.
    t_refi:  int = 0
    # Direct per-bank row hits, summed (OBS_ROW_HIT[8]). None when the caller
    # did not read them -- older captures and any harness predating pumice
    # BUG-020, where those registers were undriven and read zero. `None` is the
    # important part: a summed zero from a dead counter must not be mistaken for
    # a measured zero (handbook: read the config register, don't default).
    row_hits: Optional[int] = None
    merges:   Optional[int] = None   # STORE_STATS_MERGE (TASK-060): write merges; None on a build without it
    rd_merges: Optional[int] = None  # STORE_STATS_RD_MERGE (TASK-060): read merges; None on a build without it

    def __sub__(self, other: "PageStats") -> "PageStats":
        """Delta across a phase. 32-bit counters, so wrap is masked rather than
        allowed to go negative -- a negative 'count' would sail through every
        downstream ratio as a small positive-looking anomaly."""
        m = lambda a, b: (a - b) & 0xFFFF_FFFF
        return PageStats((None if (self.col_ops is None or other.col_ops is None)
                          else m(self.col_ops, other.col_ops)), m(self.miss, other.miss),
                         m(self.empty, other.empty), m(self.acts, other.acts),
                         m(self.pres, other.pres), m(self.refs, other.refs),
                         refs_busy=m(self.refs_busy, other.refs_busy),
                         t_refi=self.t_refi or other.t_refi,
                         row_hits=(None if (self.row_hits is None or other.row_hits is None)
                                   else m(self.row_hits, other.row_hits)),
                         merges=(None if (self.merges is None or other.merges is None)
                                 else m(self.merges, other.merges)),
                         rd_merges=(None if (self.rd_merges is None or other.rd_merges is None)
                                    else m(self.rd_merges, other.rd_merges)))

    @property
    def row_hit_rate(self) -> Optional[float]:
        """Fraction of column accesses that found their row already open.
        None when nothing was counted -- a vacuous 0.0 here reads as
        'every access missed', which is the opposite of 'we measured nothing'
        (see [[feedback_checker_verdict_needs_a_count]])."""
        if self.col_ops is None or self.col_ops <= 0:
            return None
        if self.row_hits is not None:
            # DIRECT: OBS_ROW_HIT[8] counts hits at the bank, so no clamp is
            # needed and none is applied -- a value out of range here would be a
            # real defect and should not be hidden.
            return self.row_hits / self.col_ops
        # FALLBACK, and it is a LOWER BOUND, not the rate: `col_ops - acts`
        # undercounts whenever a row was opened, closed by the timeout and
        # reopened without a column op in between, which makes acts too large.
        # Measured on the board: 31819 direct hits against a bound of 31817.
        # Clamped because a negative rate propagates as a plausible small number
        # (pumice ISSUE-014).
        return max(0.0, (self.col_ops - self.acts) / self.col_ops)

    @property
    def acts_per_access(self) -> Optional[float]:
        if self.col_ops is None or self.col_ops <= 0:
            return None
        return self.acts / self.col_ops

    @property
    def miss_frac(self) -> Optional[float]:
        """Of the ACTs paid, how many were row THRASH (a conflict close) rather
        than a cold open. Separates 'the mapping conflicts' from 'the page was
        simply shut', which is the distinction a paging mode is trying to move."""
        if self.acts <= 0:
            return None
        return self.miss / self.acts

    def refs_in_window(self, window_cycles: int) -> Optional[float]:
        """Refreshes ATTRIBUTABLE to a measured window of `window_cycles`.

        `refs` itself cannot be: refresh runs off a free-running tREFI timer,
        so the raw delta counts every microsecond between the two host reads
        -- including the UART round trips, which dominate. Measured on the
        board: a 186 us workload window carried a raw delta of 61446, implying
        479 ms, a 2584x overstatement, and the number was near-identical across
        every config precisely because it was timing the HOST, not the DRAM.
        The command counters (col_ops/acts/pres) do not have this problem --
        nothing issues DRAM commands while the host is idle.

        TASK-012 (2026-09-25): REF_STATS_REF_BUSY now counts refreshes that
        issued WITH WORK PENDING, which is contamination-free for the same
        reason the command counters are -- the CAMs are empty while the host is
        idle. When that counter is present and nonzero this returns the MEASURED
        value and `window_cycles` is unused; the tREFI estimate below remains
        the fallback for older bitstreams, which is why it is kept.
        """
        if self.refs_busy > 0:
            return float(self.refs_busy)      # MEASURED (TASK-012), not derived
        if self.t_refi <= 0 or window_cycles <= 0:
            return None
        return window_cycles / self.t_refi

    def refs_are_wall_clock(self, window_cycles: int) -> bool:
        """True when the raw refresh delta is dominated by host idle time and
        must NOT be quoted as the workload's refresh cost."""
        if self.refs_busy > 0:
            return False        # refs_busy cannot include host idle time
        est = self.refs_in_window(window_cycles)
        return est is not None and self.refs > 2 * max(est, 1.0)

    @property
    def counted(self) -> bool:
        # granite carries only the two merge counters (TASK-006): a delta
        # with merges and nothing else is still a measurement, not "no
        # telemetry" (that gate hid every granite merge count, 2026-10-29).
        return ((self.col_ops or 0) > 0 or self.acts > 0 or self.refs > 0
                or (self.merges or 0) > 0 or (self.rd_merges or 0) > 0)


@dataclass(frozen=True)
class StallStats:
    """Stall-cause attribution (TASK-006), as a DELTA over one phase.

    The bus meters classify a cycle as productive/backpressure/starvation/idle,
    which says the controller did not accept a beat but not WHY. These seven
    counters split every stalled cycle by the constraint that caused it, so a
    bandwidth report can say where the missing percent went instead of leaving
    the table out (docs/DDR2_BANDWIDTH_MEASUREMENT.md section 5).

    Every stalled cycle lands in exactly ONE bucket, so the seven sum to the
    stalled-cycle count. That is the property worth checking: a cause the RTL
    forgot to classify inflates a neighbour rather than disappearing, so the
    total is a cross-check on the attribution itself, not just a convenience.

    Free-running like PageStats -- diff a before/after pair, never read absolute.
    """
    bp:         int   # a command was picked and the DFI would not take it
    refresh:    int   # refresh pending/draining owns the bus
    turnaround: int   # tWTR / tRTW
    tccd:       int   # column-to-column spacing
    actlimit:   int   # tFAW / tRRD
    banktimer:  int   # tRCD / tRP / tRAS on the target bank
    noreq:      int   # both CAMs empty: requester-bound, not DRAM-bound

    _F = ("bp", "refresh", "turnaround", "tccd", "actlimit", "banktimer", "noreq")

    def __sub__(self, other: "StallStats") -> "StallStats":
        m = lambda a, b: (a - b) & 0xFFFF_FFFF
        return StallStats(*[m(getattr(self, f), getattr(other, f)) for f in self._F])

    @property
    def total(self) -> int:
        return sum(getattr(self, f) for f in self._F)

    @property
    def counted(self) -> bool:
        return self.total > 0

    @property
    def dram_bound(self) -> Optional[float]:
        """Fraction of stalled cycles the DRAM caused, as opposed to the
        requester having nothing to offer. This is the number the report wants:
        a low value means the workload, not the controller, is the limit."""
        if self.total <= 0:
            return None
        return (self.total - self.noreq) / self.total

    def split(self) -> Dict[str, float]:
        """Cause -> fraction of stalled cycles. Empty when nothing stalled."""
        if self.total <= 0:
            return {}
        return {f: getattr(self, f) / self.total for f in self._F}


def read_stall_stats(drv: DDR2CharDriver) -> StallStats:
    """Snapshot the stall-cause counters. By name via the generated regmap."""
    f = drv.pumice.regs.field
    return StallStats(
        bp=        int(f("STALL_BP",         "VAL")),
        refresh=   int(f("STALL_REFRESH",    "VAL")),
        turnaround=int(f("STALL_TURNAROUND", "VAL")),
        tccd=      int(f("STALL_TCCD",       "VAL")),
        actlimit=  int(f("STALL_ACTLIMIT",   "VAL")),
        banktimer= int(f("STALL_BANKTIMER",  "VAL")),
        noreq=     int(f("STALL_NOREQ",      "VAL")),
    )


def read_page_stats(drv: DDR2CharDriver) -> PageStats:
    """Snapshot the controller-side telemetry. Registers BY NAME via the
    generated regmap ([[feedback_registers_by_name]]) -- these offsets sit in
    the 0x148..0x15C block that has already moved once."""
    f = drv.pumice.regs.field
    has = drv.pumice.has
    # Granite carries the two STORE_STATS_* registers (TASK-006) but none of
    # the PAGE / SCHED / REF research counters: those read as 0 here and the
    # column-op figure as None, so a merge count on granite is reported while
    # its "column ops per write" stays unknown rather than a vacuous 0.
    def opt(reg, fld):
        return int(f(reg, fld)) if has(reg) else None
    def cnt(reg, fld):
        return int(f(reg, fld)) if has(reg) else 0
    return PageStats(
        col_ops=opt("PAGE_STATS_HIT",   "VAL"),
        miss=   cnt("PAGE_STATS_MISS",  "VAL"),
        empty=  cnt("PAGE_STATS_EMPTY", "VAL"),
        acts=   cnt("SCHED_STATS_ACT",  "VAL"),
        pres=   cnt("SCHED_STATS_PRE",  "VAL"),
        refs=   cnt("REF_STATS_REF",    "VAL"),
        refs_busy=cnt("REF_STATS_REF_BUSY", "VAL"),
        t_refi= int(f("TIMINGS_RFC_REFI",  "tREFI")),
        row_hits=(_read_row_hits(drv) if has("OBS_ROW_HIT") else None),
        merges=opt("STORE_STATS_MERGE", "VAL"),
        rd_merges=opt("STORE_STATS_RD_MERGE", "VAL"),
    )


def _read_row_hits(drv: DDR2CharDriver) -> "Optional[int]":
    """Sum OBS_ROW_HIT[8] -- the DIRECT per-bank row-hit count.

    Eight extra register reads per snapshot, which is why this is worth stating:
    it is the only sound hit count. `col_ops - acts` undercounts whenever a row
    was opened, closed by the timeout precharge and reopened without a column op
    in between (pumice ISSUE-014); measured on the board, 31819 direct hits
    against a bound of 31817.

    Returns None rather than 0 if the registers are not present, so a harness
    predating pumice BUG-020 -- where these were undriven and read zero -- does
    not report a confident zero hit rate. A dead counter and a genuine zero must
    not look the same.
    """
    try:
        f = drv.pumice.regs.field
        return sum(int(f(f"OBS_ROW_HIT{b}_ROW_HIT", "VAL")) for b in range(8))
    except Exception:
        return None


@dataclass(frozen=True)
class CharRecord:
    """Full result for one (config, Scenario) point -- W+R phases + metrics."""
    scenario:   Scenario
    config:     str                  # ControllerConfig.name it ran under
    ok:         bool
    mismatched: int
    # write phase
    wr_cycles:  int
    wr_meter:   Meter
    # read phase
    rd_cycles:  int
    rd_meter:   Meter
    rd_hist:    Tuple[int, ...]      # 16-bin log2 histogram, AR->firstR
    rd_hist_total: int
    # context
    bytes_moved: int                 # per phase (wr == rd == txn*blen*beat)
    clk_mhz:     float
    notes:       Tuple[str, ...] = ()
    # Latency-histogram 1:1 gap: reads the host issued minus samples the
    # histogram took (positive = MISSING samples, negative = EXTRA). It is a
    # harness-observability figure, not a data-path one, so it no longer flips
    # `ok` (pumice ISSUE-025: `ok` follows wr/rd done and `mismatched`); it is
    # kept as a note and as its own CSV column so a nonzero gap is still seen.
    rd_hist_gap: int = 0
    # Exact AR->firstR latency (sum/min/max) when the build keeps it; None on
    # a bitstream without the histogram's EXACT_STATS.
    rd_lat: Optional[dc.LatStats] = None
    # The write side of the same histogram: AW->B, exact sum/min/max and the
    # 16 log2 bins. measure_concurrent fills them (the write-starvation bound
    # sweep, memory-controllers ISSUE-025); empty / None elsewhere.
    wr_lat: Optional[dc.LatStats] = None
    wr_hist: Tuple[int, ...] = ()
    # Generators actually programmed. 1/1 on the single-engine path;
    # measure_concurrent fills in the real counts so a caller can scale a
    # per-generator invariant -- the latency histogram holds ONE entry per
    # read command, so its total is txn_count x n_rd_gen, not txn_count.
    n_rd_gen:    int = 1
    n_wr_gen:    int = 1
    # Write-side byte count when it differs from bytes_moved. Sequential
    # phases move the same bytes both ways, so this stays None; a concurrent
    # run with an uneven generator mix (say one writer against two readers)
    # does not, and reusing one count there overstates the smaller side.
    wr_bytes:    Optional[int] = None

    # Per-DIRECTION windows for a concurrent run. wr_cycles/rd_cycles both
    # carry the SHARED window (first kick to last completion), which is the
    # right denominator for bus throughput but hides the case this exists to
    # catch: one direction starved while the other ran. bank_gap_sweep had its
    # own private _point() measuring exactly this, which is why the same 1+1
    # workload could read clean through measure_concurrent and dead through the
    # sweep -- two implementations of one measurement. Folded in here so there
    # is one. None for sequential phases, where the directions never overlap.
    wr_window_cyc: Optional[int] = None
    rd_window_cyc: Optional[int] = None

    # In-controller mode telemetry, as a per-phase DELTA (see PageStats).
    # This is the signal that explains a result rather than just scoring it:
    # two page policies can post the same MB/s for completely different
    # reasons, and only the ACT/PRE/hit-rate split tells them apart. None when
    # the controller CSRs were not readable, or nothing was counted.
    wr_stats: Optional["PageStats"] = None
    rd_stats: Optional["PageStats"] = None
    # Stall-cause attribution over the same window (TASK-006).
    rd_stalls: Optional["StallStats"] = None

    @property
    def peak_mb_s(self) -> float:
        """Theoretical bus ceiling: one AXI beat per controller clock.

        Reported BESIDE every bandwidth number, never on its own. A bare MB/s
        is unreadable without it -- 98.3 looks like a broken controller and
        568.9 looks fine, when the first is one direction of a concurrent run
        on the deliberately page-hostile family and the second is 95% of what
        the bus can physically carry. Sean, 2026-09-24: "list the MB/s then the
        theoretical max MB/s so I can see the context."
        """
        return (1 << self.scenario.axi_size) * self.clk_mhz

    @property
    def rd_frac_peak(self) -> float:
        return self.rd_bw_mb_s / self.peak_mb_s if self.peak_mb_s else 0.0

    @property
    def wr_frac_peak(self) -> float:
        return self.wr_bw_mb_s / self.peak_mb_s if self.peak_mb_s else 0.0

    # ---- derived paging ---------------------------------------------------
    @property
    def rd_acts_per_txn(self) -> Optional[float]:
        """ACTs per AXI transaction on the read phase.

        The figure to compare paging MODES on. `row_hit_rate` is per column op
        and therefore floored by the burst geometry (see PageStats note 2), so
        at AxLEN=8 every open-page mode sits in a narrow 75-100% band and the
        differences between them are squeezed almost flat. ACT/txn is not
        floored: 1.0 means "every burst paid one activate", 0.0 means "the row
        stayed open across bursts", and a good predictor drives it DOWN.
        """
        st = self.rd_stats
        n = self.scenario.txn_count
        if st is None or n <= 0:
            return None
        return st.acts / n

    # ---- derived bandwidth / latency ------------------------------------
    @staticmethod
    def _bw_mb_s(bytes_moved: int, cycles: int, clk_mhz: float) -> float:
        if cycles <= 0:
            return 0.0
        # bytes/cycle * cycles/s  (clk_mhz*1e6)  -> bytes/s  -> /1e6 = MB/s
        return (bytes_moved / cycles) * clk_mhz

    @property
    def wr_bw_mb_s(self) -> float:
        n = self.wr_bytes if self.wr_bytes is not None else self.bytes_moved
        return self._bw_mb_s(n, self.wr_cycles, self.clk_mhz)

    @property
    def rd_bw_mb_s(self) -> float:
        return self._bw_mb_s(self.bytes_moved, self.rd_cycles, self.clk_mhz)

    @property
    def rd_bytes_per_cycle(self) -> float:
        return (self.bytes_moved / self.rd_cycles) if self.rd_cycles else 0.0

    @property
    def util_reliable(self) -> bool:
        """True when the bus-meter window (bucket sum) is close to the measured
        run (hardware timer cycles), so utilization reflects the WORKLOAD rather
        than host UART observation latency (the start command + status polls
        elapse while the free-running meter counts). False for tiny runs -- use
        --char-scale ~1000 on the board. Bandwidth (timer-based) stays reliable
        regardless."""
        rd_ratio = self.rd_meter.total / max(self.rd_cycles, 1)
        wr_ratio = self.wr_meter.total / max(self.wr_cycles, 1)
        return max(rd_ratio, wr_ratio) <= 2.0

    @property
    def rd_avg_latency_cyc(self) -> float:
        """Mean AR->firstR latency (cycles) ESTIMATED from the log2 histogram
        (kept for comparison with older sweeps; rd_lat.mean is exact). Bin b
        counts [2^b, 2^(b+1)); use the geometric-ish midpoint 1.5*2^b (bin 0
        counts latencies <=1 -> weight 1)."""
        if self.rd_hist_total <= 0:
            return 0.0
        acc = 0.0
        for b, cnt in enumerate(self.rd_hist):
            mid = 1.0 if b == 0 else 1.5 * (1 << b)
            acc += cnt * mid
        return acc / self.rd_hist_total


# =============================================================================
# Stride/wrap mapping -- the heart of the three families
# =============================================================================
def strides_for(sc: Scenario, geom: Geometry) -> Tuple[int, int]:
    """Return (stride_0, wrap_mask_0) for a scenario given the DRAM geometry.

    index_1 is inert in the harness pattern-gen, so this single (stride, wrap)
    pair fully defines the address walk: addr[i] = base + (i*stride & wrap-or-all).
    """
    bb = sc.burst_bytes(geom)
    if sc.family == FAM_INCREMENTAL:
        # Contiguous march across the whole address space.
        return bb, 0
    if sc.family == FAM_ROW_MAJOR:
        # Contiguous, but wrapped inside one page -> every burst a page HIT.
        return bb, geom.page_bytes - 1
    if sc.family == FAM_COL_MAJOR:
        # One row in the SAME bank per burst -> page MISS every burst. Wrapped
        # at the DEVICE boundary: at board scale (txn_scale ~1000) the walk is
        # bigger than the device (64000 txn x 16 KiB = 1 GiB vs 128 MiB), and
        # an UNwrapped generator address makes the address-hash checker lie --
        # the DRAM wraps physically while the hash uses the pre-wrap address,
        # so every pre-final pass "mismatches" (2026-08-25 matrix: 26624/
        # 53248/40960 mismatched beats at bl4/8/16 == 55808*BL mod 2^16
        # EXACTLY, all configs identically -- a checker artifact, not
        # corruption; the same artifact was July's "col_major fails only at
        # scale 1000"). Wrapping the GENERATED address keeps hash==cell
        # while changing no DRAM-visible behaviour of the family.
        return geom.row_stride_same_bank, geom.device_bytes - 1
    if sc.family == FAM_COL_INTERLEAVE:
        # One bank per burst -> activates pipeline across banks. Same
        # device-boundary wrap rationale as col_major.
        return geom.bank_stride, geom.device_bytes - 1
    raise ValueError(f"unknown access family: {sc.family!r}")


# =============================================================================
# Measurement
# =============================================================================
def _try_page_stats(drv: DDR2CharDriver) -> Optional[PageStats]:
    """Snapshot controller telemetry, or None if the window is not readable.

    Never fatal: the counters EXPLAIN a measurement, they are not the
    measurement, so a build or bus that cannot serve them degrades to "no
    telemetry" rather than killing a bandwidth run that is otherwise fine.
    The None propagates -- summarize() then prints nothing rather than zeros,
    so a failed read can never be mistaken for a measured 0% hit rate."""
    try:
        return read_page_stats(drv)
    except Exception:
        return None


def _delta_page_stats(before: Optional[PageStats],
                      after: Optional[PageStats]) -> Optional[PageStats]:
    if before is None or after is None:
        return None
    d = after - before
    return d if d.counted else None


def _try_stalls(drv: DDR2CharDriver) -> Optional[StallStats]:
    try:
        return read_stall_stats(drv)
    except Exception:
        return None


def _delta_stalls(before: Optional[StallStats],
                  after: Optional[StallStats]) -> Optional[StallStats]:
    if before is None or after is None:
        return None
    d = after - before
    return d if d.counted else None


def read_verdict(drv: DDR2CharDriver, notes: List[str]) -> Tuple[int, bool]:
    """(beats mismatched, read-side clean) over EVERY reader the cell's read
    launch started, appending failure notes (memory-controllers ISSUE-013).

    The `mismatched` CSV column is the SUM over those readers; `clean` also
    requires no data / rresp / stray error flag on any of them. Every measure
    function uses this so a multi-generator cell can no longer be judged on
    reader 0 alone, which is how 4,186 committed board rows were.
    """
    ri = drv.read_integrity()
    notes.extend(ri.notes())
    return ri.mismatched, ri.ok


def _read_meter(drv: DDR2CharDriver, which: str) -> Meter:
    m = drv.perf_meters()[which]
    return Meter(prod=m.prod, bp=m.bp, starv=m.starv, idle=m.idle)


def measure(drv: DDR2CharDriver, sc: Scenario, *,
            cfg: ControllerConfig = CLOSE_PAGE, geom: Geometry = DEFAULT_GEOM,
            base_addr: int = 0x0, clk_mhz: "Optional[float]" = None,
            timeout_s: float = 20.0) -> CharRecord:
    """Run one (config, scenario) point (write phase then read phase) + perf.

    The controller `cfg` is applied first, then the generator is programmed for
    the scenario. Data integrity uses the address-hashed data mode (data =
    f(byte_addr, seeds)): OOO-safe, so multi-id (id_mode=LFSR) and
    wrapped/overlapping address walks (row_major) still validate per-beat --
    overlapping writes store identical f(addr) values, so the read of any
    address gets its expected value regardless of write/return order.
    """
    # clk_mhz=None means READ IT FROM THE BITSTREAM (BUILD_CLK_HZ).
    # Never default to a constant: bandwidth is (bytes/cycles)*clk_mhz,
    # so a wrong frequency silently rescales every number in the run.
    clk_mhz = resolve_clk_mhz(drv, clk_mhz)

    stride, wrap = strides_for(sc, geom)
    seed = _stable_seed(sc.name)
    beat_bytes = 1 << sc.axi_size
    bytes_moved = sc.txn_count * sc.burst_len * beat_bytes
    notes: List[str] = []

    prog = dict(start_addr=base_addr, burst_len=sc.burst_len,
                txn_count=sc.txn_count, stride_0=stride, wrap_mask_0=wrap,
                gap=sc.gap, id_mode=sc.id_mode, axi_size=sc.axi_size,
                data_mode=True, lfsr_seed=seed, hash_seed0=seed,
                hash_seed1=seed ^ 0x9E37_79B9, hash_seed2=seed ^ 0x85EB_CA6B,
                max_outstanding=sc.max_outstanding)

    cfg.apply(drv)                          # paging / scheduling / refresh

    # Meter window discipline: the bus meter is a free-running counter, and
    # programming an engine is a dozen UART register writes (thousands of sim
    # cycles each) during which the AXI bus is idle. So keep the meter FROZEN
    # while programming, then clear + unfreeze immediately before start -- the
    # window is (start .. done) plus only the one start-command's transport
    # latency, not the whole programming sequence. (Clearing before programming
    # counted that idle as starvation and made util meaningless.)

    # ---- write phase ----
    drv.freeze_trace(True)                  # no counting during programming
    drv.program_wr_engine(**prog)
    drv.clear_stats()                       # zero buckets + errors AFTER program
    # Controller counters are free-running: clear_stats does NOT reach them and
    # a soft_reset here would wipe the cfg under test. Bracket and diff.
    _ps_wr0 = _try_page_stats(drv)
    drv.timer_clear()
    drv.freeze_trace(False)                 # start counting
    drv.start_wr()
    # ignore_error: a data mismatch latches rd_error and the default bail
    # would misreport a completed-but-wrong phase as "did not complete".
    wr_ok = wait_engine(drv, "wr", timeout_s=timeout_s, ignore_error=True)
    drv.freeze_trace(True)                  # stop meters BEFORE slow read-back
    # Window from the WRITE engine's own hardware stamps (w_last-w_first), NOT
    # timer.cycles: the harness timer only stops on wr_done AND rd_done, so in a
    # single-engine phase timer.cycles free-runs (or stops on a stale other-engine
    # done). The per-engine stamps are latched at this engine's start/done and are
    # immune to that. See ddr2_char_harness.sv timer block.
    _tw = drv.timer()
    wr_cycles = max(_tw.w_last - _tw.w_first, 0)
    wr_meter = _read_meter(drv, "wr")
    wr_stats = _delta_page_stats(_ps_wr0, _try_page_stats(drv))

    # ---- read phase ----
    drv.program_rd_engine(**prog)           # (still frozen from above)
    drv.clear_stats()
    _ps_rd0 = _try_page_stats(drv)
    _st_rd0 = _try_stalls(drv)
    drv.timer_clear()
    drv.freeze_trace(False)
    drv.start_rd()
    rd_ok = wait_engine(drv, "rd", timeout_s=timeout_s, ignore_error=True)
    drv.freeze_trace(True)
    _tr = drv.timer()                       # read window from r_last-r_first stamps
    rd_cycles = max(_tr.r_last - _tr.r_first, 0)
    rd_meter = _read_meter(drv, "rd")
    rd_stats = _delta_page_stats(_ps_rd0, _try_page_stats(drv))
    rd_stalls = _delta_stalls(_st_rd0, _try_stalls(drv))
    rd_hist, rd_total = drv.perf_hist_dump(dc.HIST_BUS_RD, dc.HIST_METRIC_0)
    rd_lat = drv.perf_hist_stats(dc.HIST_BUS_RD, dc.HIST_METRIC_0)
    drv.freeze_trace(False)                 # leave running for the next scenario

    mism, rd_clean = read_verdict(drv, notes)
    # 1:1 accounting: the histogram must see EXACTLY txn_count read
    # transactions — too many (stray/duplicate returns) is as much an error
    # as too few.
    ok = wr_ok and rd_ok and rd_clean
    rd_hist_gap = sc.txn_count - rd_total
    if not wr_ok:
        notes.append("write engine did not complete")
    if not rd_ok:
        notes.append("read engine did not complete")
    if rd_total != sc.txn_count:
        notes.append(f"1:1 VIOLATION: hist total {rd_total} != txn_count "
                     f"{sc.txn_count} ({'EXTRA' if rd_total > sc.txn_count else 'MISSING'} returns)")

    return CharRecord(
        scenario=sc, config=cfg.name, ok=ok, mismatched=mism,
        wr_cycles=wr_cycles, wr_meter=wr_meter,
        rd_cycles=rd_cycles, rd_meter=rd_meter,
        rd_hist=tuple(rd_hist), rd_lat=rd_lat, rd_hist_total=rd_total, rd_hist_gap=rd_hist_gap,
        bytes_moved=bytes_moved, clk_mhz=clk_mhz,
        wr_stats=wr_stats, rd_stats=rd_stats, rd_stalls=rd_stalls,
        notes=tuple(notes))


def measure_window(drv: DDR2CharDriver, sc: Scenario, *,
                   cfg: ControllerConfig = CLOSE_PAGE, geom: Geometry = DEFAULT_GEOM,
                   base_addr: int = 0x0, clk_mhz: "Optional[float]" = None,
                   timeout_s: float = 20.0) -> CharRecord:
    """The window families on the BOARD: `row_thrash` and `random` as a write
    pass then a read pass on `threads` injectors at once (each injector its
    own bank / region, the proxy's placement), `mixed` as the proxy's one-GO
    concurrent pass (bank-paired writers and readers one row group apart).
    The injectors have had the two-dimensional walk and the LFSR index since
    pumice TASK-049; what was missing until 2026-10-29 was this program
    builder on the host side, so the three families only ever ran in the
    proxies. Programs come from perf_mixed_family, the same module the
    proxies use, so a board cell and a proxy cell are the same stimulus."""
    clk_mhz = resolve_clk_mhz(drv, clk_mhz)
    try:
        drv.sync_gen_config()
    except Exception:                                      # noqa: BLE001  (sim model without GEN_CONFIG)
        pass
    n_gen = max(1, min(int(sc.threads), drv.num_gen))
    notes: List[str] = []
    if int(sc.threads) > drv.num_gen:
        notes.append(f"threads clamped {int(sc.threads)} -> {n_gen} "
                     f"(build has {drv.num_gen} injectors per direction)")
    blen, txn, gap = sc.burst_len, sc.txn_count, sc.gap
    beat_bytes = 1 << sc.axi_size
    cfg.apply(drv)

    if sc.family in PAIR_FAMILIES:
        if drv.num_gen < 2:
            raise ValueError(f"{sc.family} needs 2 injectors, build has {drv.num_gen}")
        r = pmf.measure_conc(sc.family, drv, dc, _pm_shim, geom, n_gen=2, blen=blen, txn=txn,
                             gap=gap, clk_mhz=clk_mhz, hist_mean=lambda h, t: 0.0,
                             timeout_s=max(timeout_s, 60.0))
        caps = (f" (refills <= {pmf.CACHE_MSHR}, write-backs <= {pmf.CACHE_VICTIM_DEPTH} in flight)"
                if sc.family in CACHE_FAMILIES + COUPLED_FAMILIES else "")
        if sc.family in COUPLED_FAMILIES:
            caps += f", pair gate {pmf.CACHE_VICTIM_DEPTH} slots / {pmf.CACHE_COPY}-cycle copy"
        notes.append(f"{sc.family}: 1 refill reader at {r['rd_start']:#x} + 1 victim writer at "
                     f"{r['wr_start']:#x} from one GO{caps}, union {r['mixed_bw_mb_s']} MB/s over "
                     f"{r['mixed_cycles']} cycles")
        for k, m in (("prepass_ok", "read-region pre-pass did not complete"),
                     ("wr_ok", "write engine did not complete"),
                     ("rd_ok", "read engine did not complete")):
            if not r[k]:
                notes.append(m)
        notes.extend(r["integrity_notes"])
        rd_hist, rd_total = drv.perf_hist_dump(dc.HIST_BUS_RD, dc.HIST_METRIC_0)
        return CharRecord(scenario=sc, config=cfg.name,
                          ok=bool(r["wr_ok"] and r["rd_ok"] and r["rd_clean"]),
                          mismatched=int(r["mismatched"]),
                          wr_cycles=int(r["wr_cycles"]), wr_meter=_read_meter(drv, "wr"),
                          rd_cycles=int(r["rd_cycles"]), rd_meter=_read_meter(drv, "rd"),
                          rd_hist=tuple(rd_hist), rd_hist_total=rd_total,
                          rd_lat=drv.perf_hist_stats(dc.HIST_BUS_RD, dc.HIST_METRIC_0),
                          rd_hist_gap=txn - rd_total,
                          bytes_moved=r["bytes_moved"] // 2, clk_mhz=clk_mhz,
                          n_wr_gen=1, n_rd_gen=1, notes=tuple(notes))

    if sc.family == FAM_MIXED:
        if n_gen < pmf.MIN_GENS:
            notes.append(f"mixed needs {pmf.MIN_GENS} injectors, build has {n_gen}: not run")
            return CharRecord(scenario=sc, config=cfg.name, ok=False, mismatched=0,
                              wr_cycles=0, wr_meter=Meter(0, 0, 0, 0), rd_cycles=0, rd_meter=Meter(0, 0, 0, 0),
                              rd_hist=(0,) * 16, rd_hist_total=0, bytes_moved=0, clk_mhz=clk_mhz,
                              notes=tuple(notes))
        diag: Dict[str, object] = {}
        r = pmf.measure(drv, dc, _pm_shim, geom, n_gen=n_gen, blen=blen, txn=txn, gap=gap,
                        clk_mhz=clk_mhz, hist_mean=lambda h, t: 0.0, diag=diag, host_diag=None,
                        timeout_s=max(timeout_s, 60.0), place_seed=sc.place_seed or CHAR_SEED)
        notes.append(f"mixed: {n_gen} writers + {n_gen} readers from one GO, union "
                     f"{r['mixed_bw_mb_s']} MB/s over {r['mixed_cycles']} cycles; layout {r['layout']}")
        if not r["prepass_ok"]:
            notes.append("read-region pre-pass did not complete")
        if not r["wr_ok"]:
            notes.append("write engines did not complete")
        if not r["rd_ok"]:
            notes.append("read engines did not complete")
        notes.extend(r["integrity_notes"])
        per_dir = r["bytes_moved"] // 2
        rd_hist, rd_total = drv.perf_hist_dump(dc.HIST_BUS_RD, dc.HIST_METRIC_0)
        return CharRecord(scenario=sc, config=cfg.name,
                          ok=bool(r["wr_ok"] and r["rd_ok"] and r["rd_clean"]),
                          mismatched=int(r["mismatched"]),
                          wr_cycles=int(r["wr_cycles"]), wr_meter=_read_meter(drv, "wr"),
                          rd_cycles=int(r["rd_cycles"]), rd_meter=_read_meter(drv, "rd"),
                          rd_hist=tuple(rd_hist), rd_hist_total=rd_total,
                          rd_lat=drv.perf_hist_stats(dc.HIST_BUS_RD, dc.HIST_METRIC_0),
                          rd_hist_gap=txn * n_gen - rd_total,
                          bytes_moved=per_dir, clk_mhz=clk_mhz,
                          n_wr_gen=n_gen, n_rd_gen=n_gen, notes=tuple(notes))

    progs = pmf.family_programs(sc.family, n_gen, geom, dc, blen=blen, txn=txn, gap=gap,
                                place_seed=sc.place_seed or CHAR_SEED)
    if sc.place_seed or CHAR_SEED:
        notes.append(f"place_seed {sc.place_seed or CHAR_SEED}: starts "
                     + " ".join(f"{p['start_addr']:#x}" for p in progs))
    assert progs is not None, f"{sc.family} is not a window family"
    for p in progs:
        p["max_outstanding"] = sc.max_outstanding
        p["axi_size"] = sc.axi_size
    bytes_moved = txn * blen * beat_bytes * n_gen
    mask = (1 << n_gen) - 1

    drv.freeze_trace(True)
    for p in progs:
        drv.program_wr_engine(**p)
    drv.clear_stats()
    _ps_wr0 = _try_page_stats(drv)
    drv.timer_clear()
    drv.freeze_trace(False)
    drv.start_wr(mask)
    wr_ok = wait_engine(drv, "wr", timeout_s=timeout_s, ignore_error=True)
    drv.freeze_trace(True)
    _tw = drv.timer()
    wr_cycles = max(int(_tw.w_last) - int(_tw.w_first), 0)
    wr_meter = _read_meter(drv, "wr")
    wr_stats = _delta_page_stats(_ps_wr0, _try_page_stats(drv))

    for p in progs:
        drv.program_rd_engine(**p)
    drv.clear_stats()
    _ps_rd0 = _try_page_stats(drv)
    _st_rd0 = _try_stalls(drv)
    drv.timer_clear()
    drv.freeze_trace(False)
    drv.start_rd(mask)
    rd_ok = wait_engine(drv, "rd", timeout_s=timeout_s, ignore_error=True)
    drv.freeze_trace(True)
    _tr = drv.timer()
    rd_cycles = max(int(_tr.r_last) - int(_tr.r_first), 0)
    rd_meter = _read_meter(drv, "rd")
    rd_stats = _delta_page_stats(_ps_rd0, _try_page_stats(drv))
    rd_stalls = _delta_stalls(_st_rd0, _try_stalls(drv))
    rd_hist, rd_total = drv.perf_hist_dump(dc.HIST_BUS_RD, dc.HIST_METRIC_0)
    rd_lat = drv.perf_hist_stats(dc.HIST_BUS_RD, dc.HIST_METRIC_0)
    drv.freeze_trace(False)

    mism, rd_clean = read_verdict(drv, notes)
    ok = wr_ok and rd_ok and rd_clean
    if not wr_ok:
        notes.append("write engines did not complete")
    if not rd_ok:
        notes.append("read engines did not complete")
    notes.append(f"{sc.family}: {n_gen} injector(s), " +
                 ("one bank, two rows alternating per burst" if sc.family == FAM_ROW_THRASH
                  else f"LFSR walk in a {pmf.RANDOM_ROWS}-row region per injector"))
    return CharRecord(scenario=sc, config=cfg.name, ok=ok, mismatched=mism,
                      wr_cycles=wr_cycles, wr_meter=wr_meter,
                      rd_cycles=rd_cycles, rd_meter=rd_meter,
                      rd_hist=tuple(rd_hist), rd_lat=rd_lat, rd_hist_total=rd_total,
                      rd_hist_gap=txn * n_gen - rd_total,
                      bytes_moved=bytes_moved, clk_mhz=clk_mhz,
                      wr_stats=wr_stats, rd_stats=rd_stats, rd_stalls=rd_stalls,
                      n_wr_gen=n_gen, n_rd_gen=n_gen, notes=tuple(notes))


class _PmShim:
    """perf_mixed_family.measure takes the pumice_master module for wait_engine."""
    wait_engine = staticmethod(wait_engine)


_pm_shim = _PmShim()


def measure_half_burst(drv: DDR2CharDriver, sc: Scenario, *,
                       cfg: ControllerConfig = CLOSE_PAGE, geom: Geometry = DEFAULT_GEOM,
                       base_addr: int = 0x0, clk_mhz: "Optional[float]" = None,
                       timeout_s: float = 20.0) -> CharRecord:
    """One half-burst family (TASK-060) as a CharRecord: `sc.threads` engines
    programmed from `half_burst_family.programs` (the same walk the proxy
    runs), a write pass, then a read pass that checks every byte. The
    aggregation figures -- write merges and column ops per host write --
    ride in the notes and in wr_stats."""
    clk_mhz = resolve_clk_mhz(drv, clk_mhz)
    burst_bytes = drv.dram_burst_bytes()        # one DRAM burst, from the bitstream
    half = hbf.half_bytes(burst_bytes)
    # the scenario's axi_size names the BL4 board half (a 4-byte narrow beat);
    # the walk takes the size from the build's burst (hbf.programs), so a BL8
    # build issues one 8-byte beat per half (memory-controllers MC-044)
    # the generator count is read off the device (num_gen is only a default):
    # the eight-thread profile was silently a one-thread run before this
    try:
        drv.sync_gen_config()
    except Exception:                                      # noqa: BLE001  (sim model without GEN_CONFIG)
        pass
    threads = max(1, min(int(sc.threads), drv.num_gen))
    n_bursts = max(sc.txn_count // 2, 1)
    seed = _stable_seed(sc.name)
    notes: List[str] = []
    # Say so when the build cannot run what the scenario asks: every board
    # bitstream carries four injectors per direction (TASK-043: eight is 91
    # percent of the part), so a silent clamp made the 2026-10-27 "eight
    # thread" cells four-thread cells. The record carries the clamp now.
    if int(sc.threads) > drv.num_gen:
        notes.append(f"threads clamped {int(sc.threads)} -> {threads} "
                     f"(build has {drv.num_gen} injectors per direction)")
    prog = hbf.programs(sc.family, n_bursts, geom, dc, burst_bytes=burst_bytes,
                        threads=threads, line_base=base_addr, seed=seed,
                        gap=sc.gap, id_mode=sc.id_mode)
    for p in prog:
        p["max_outstanding"] = sc.max_outstanding
    txn_total = sum(p["txn_count"] for p in prog)
    bytes_moved = txn_total * half
    mask = (1 << threads) - 1

    cfg.apply(drv)

    # ---- write phase (the merge happens here) ----
    drv.freeze_trace(True)
    for p in prog:
        drv.program_wr_engine(**dict(p, id_mode=hbf.id_mode_for("wr", dc, sc.id_mode)))
    drv.clear_stats()
    _ps_wr0 = _try_page_stats(drv)
    drv.timer_clear()
    drv.freeze_trace(False)
    drv.start_wr(mask)
    wr_ok = wait_engine(drv, "wr", timeout_s=timeout_s, ignore_error=True)
    drv.freeze_trace(True)
    _tw = drv.timer()
    wr_cycles = max(_tw.w_last - _tw.w_first, 0)
    wr_meter = _read_meter(drv, "wr")
    wr_stats = _delta_page_stats(_ps_wr0, _try_page_stats(drv))

    # ---- read phase ----
    for p in prog:
        drv.program_rd_engine(**dict(p, id_mode=hbf.id_mode_for("rd", dc, sc.id_mode)))
    drv.clear_stats()
    _ps_rd0 = _try_page_stats(drv)
    _st_rd0 = _try_stalls(drv)
    drv.timer_clear()
    drv.freeze_trace(False)
    drv.start_rd(mask)
    rd_ok = wait_engine(drv, "rd", timeout_s=timeout_s, ignore_error=True)
    drv.freeze_trace(True)
    _tr = drv.timer()
    rd_cycles = max(_tr.r_last - _tr.r_first, 0)
    rd_meter = _read_meter(drv, "rd")
    rd_stats = _delta_page_stats(_ps_rd0, _try_page_stats(drv))
    rd_stalls = _delta_stalls(_st_rd0, _try_stalls(drv))
    rd_hist, rd_total = drv.perf_hist_dump(dc.HIST_BUS_RD, dc.HIST_METRIC_0)
    rd_lat = drv.perf_hist_stats(dc.HIST_BUS_RD, dc.HIST_METRIC_0)
    drv.freeze_trace(False)

    mism, rd_clean = read_verdict(drv, notes)
    ok = wr_ok and rd_ok and rd_clean
    rd_hist_gap = txn_total - rd_total
    if not wr_ok:
        notes.append("write engine did not complete")
    if not rd_ok:
        notes.append("read engine did not complete")
    if rd_total != txn_total:
        notes.append(f"1:1 VIOLATION: hist total {rd_total} != host reads {txn_total}")
    agg = hbf.aggregation(wr_stats.merges if wr_stats else None,
                          wr_stats.col_ops if wr_stats else None, txn_total)
    if agg["wr_merges"] is not None:
        notes.append(f"write merges {agg['wr_merges']}/{txn_total} "
                     f"(ratio {agg['wr_merge_ratio']}), column ops per write "
                     f"{agg['wr_col_ops_per_txn']}")
    else:
        notes.append("no merge / column-op telemetry on this build")
    # the read pass has its own combiner (rd CAM + return ring): same two figures
    ragg = hbf.aggregation(rd_stats.rd_merges if rd_stats else None,
                           rd_stats.col_ops if rd_stats else None, txn_total, prefix="rd")
    if ragg["rd_merges"] is not None:
        notes.append(f"read merges {ragg['rd_merges']}/{txn_total} "
                     f"(ratio {ragg['rd_merge_ratio']}), column ops per read "
                     f"{ragg['rd_col_ops_per_txn']}")

    return CharRecord(
        scenario=sc, config=cfg.name, ok=ok, mismatched=mism,
        wr_cycles=wr_cycles, wr_meter=wr_meter,
        rd_cycles=rd_cycles, rd_meter=rd_meter,
        rd_hist=tuple(rd_hist), rd_lat=rd_lat, rd_hist_total=rd_total, rd_hist_gap=rd_hist_gap,
        bytes_moved=bytes_moved, clk_mhz=clk_mhz,
        n_rd_gen=threads, n_wr_gen=threads,
        wr_stats=wr_stats, rd_stats=rd_stats, rd_stalls=rd_stalls,
        notes=tuple(notes))


def hotcold_scenarios(sc: Scenario, n_gen: int,
                      n_hot: "Optional[int]" = None,
                      cold_blen: int = 2) -> List[Scenario]:
    """TASK-011: N-1 HOT generators against 1 COLD one, for RBL.

    Sean 2026-09-24: *"4 generators, offset from each other but hitting the
    same bank. 3 could be 'hot' and one could be 'not'."*

    A DRAM bank holds ONE open row. Put a cold generator walking rows in the
    same bank as several hot ones and every hot access after a cold access
    finds the bank open on the WRONG row -- a conflict, costing PRE + ACT. If
    RBL classifies the cold rows as low-locality and auto-precharges them, that
    hot access finds the bank CLOSED instead: an empty, costing ACT only.

    So the predicted benefit is ONE PRECHARGE PER COLD ACCESS, and it is
    directly observable rather than inferred -- PAGE_STATS_MISS counts
    conflict-ACTs and PAGE_STATS_EMPTY counts cold-ACTs. **RBL winning looks
    like thrash% falling while ACT/txn holds**, not merely a bandwidth number
    moving.

    hot  = row_major, which strides_for() defines as "contiguous, but wrapped
           inside one page -> every burst a page HIT". That is the definition
           of a row worth holding open.
    cold = col_major, whose stride IS one row in the same bank, so every one
           of its bursts is a page MISS by construction.

    The families are FORCED, not inherited from the caller. incremental looks
    like the obvious "hot" choice and is wrong: strides_for gives it wrap 0,
    meaning NO wrap -- a contiguous march across the whole space. Intersected
    with the placement mask that becomes a walk over the entire BANK, so every
    row gets touched once and the generator is not hot at all. It is the exact
    uniformity this workload exists to break.

    This is the first workload on which RBL *could* beat plain open page, and
    therefore the first on which its failure means anything.

    THE COLD BURST MUST BE ONE COLUMN OP, AND THAT IS WHAT THE MODE-5 TABLE
    ACTUALLY KEYS ON (2026-09-26). The predictor votes a row closed only when
    an activation served **<= 1 column op**; at >= 2 it decrements toward open.
    A DRAM column op moves 16 B on this geometry, so the caller's default AXI
    burst of blen=8 (64 B) is FOUR column ops *in one row* -- and the first sim
    measured exactly that: col_ops=128 against ACT=32. Every activation, hot
    or cold, served 4, every counter decremented, and every row voted OPEN.
    `adapt_access` came back bit-identical to `open_page` for a reason that has
    nothing to do with the address walk: **no address pattern whatsoever can
    make mode 5 vote close while the burst is longer than one column op.**

    cold_blen=2 is 16 B, exactly one column op, so a cold activation serves one
    access and the counter increments to the close verdict. This is not a knob
    tuned to flatter the mode -- a short scattered burst IS the access pattern
    a close-on-sight predictor exists to catch. Hot generators keep the
    caller's burst: they are supposed to serve many column ops per activation.

    THE HOT:COLD RATIO IS THE DISCRIMINATION KNOB (n_hot, 2026-09-26). At 3:1
    open page is far ahead of close page before any predictor runs, so mode 5
    is trying to beat a strong opponent with a quarter of the traffic. The
    sharpest test is the ratio where open and close page come out NEAR TIED:
    there neither fixed policy is right about most of the workload, and a
    predictor that gets both classes right wins unambiguously rather than by
    a few percent. n_hot=None keeps the original n_gen-1.
    """
    hot = max(1, min(n_gen - 1, n_hot if n_hot is not None else n_gen - 1))
    out = [replace(sc, name=f"{sc.name}__hot{i}", family=FAM_ROW_MAJOR)
           for i in range(hot)]
    out += [replace(sc, name=f"{sc.name}__cold{i}", family=FAM_COL_MAJOR,
                    burst_len=cold_blen)
            for i in range(n_gen - hot)]
    return out


def confine_mask(stride: int, geom: Geometry, rows: int = 8) -> int:
    """Placement confinement mask for a generator striding by `stride`.

    THE MASK MUST BE COARSER THAN THE STRIDE. The hardware wraps the OFFSET,
    not the address (dma_address_gen: offset = (i*stride) & wrap_mask, then
    addr = base + offset), so a mask with no bits at or above the stride's
    lowest set bit collapses every index onto the base -- the generator emits
    ONE ADDRESS FOREVER, silently, for the whole run.

    That is exactly what `bank_stride - 1` did to every col_major generator
    (2026-09-26): stride 0x4000 & mask 0x7FF == 0. The mask looked like the
    obvious way to say "stay in your bank", and it cannot be, because on this
    geometry the bank bits sit BETWEEN the column and row bits
    (col [10:0], bank [13:11], row [14+]). "One bank" is not a contiguous
    low-order field, so no AND-mask expresses it.

    What an AND-mask CAN express is a bounded row walk that leaves the bank
    bits alone: an offset built from row_stride_same_bank has zero bits below
    0x4000 and zero bank bits, so `rows * row_stride_same_bank - 1` bounds the
    walk to `rows` rows and preserves the bank by construction.

      stride >= bank_stride  -> row-granular walk; bound rows, bank preserved
                                (col_major stays in its bank; col_interleave
                                deliberately does NOT -- walking banks IS that
                                family, and confining it would erase it)
      stride <  bank_stride  -> sub-page walk; the page mask is coarser than
                                the stride and is correct as-is
    """
    if stride >= geom.bank_stride:
        return rows * geom.row_stride_same_bank - 1
    return geom.bank_stride - 1


def measure_concurrent(drv: DDR2CharDriver, sc: Scenario, *,
                      cfg: ControllerConfig = CLOSE_PAGE, geom: Geometry = DEFAULT_GEOM,
                      base_addr: int = 0x0, clk_mhz: "Optional[float]" = None,
                      timeout_s: float = 40.0, n_wr: int = 1, n_rd: int = 1,
                      placement: str = "regions",
                      same_bank_rows: int = 8,
                      bank_spread: int = 1,
                      scenarios: "Optional[Sequence[Scenario]]" = None
                      ) -> CharRecord:
    """Run writers and readers in ONE window instead of back to back.

    Every other measurement here is a write phase followed by a read phase, so
    the controller never sees both directions at once and read/write turnaround
    (tWTR / tRTW) is never paid. That is the workload where a global reorder
    scheduler is supposed to earn its area: it can batch same-direction columns
    and amortise the turnaround, where a per-bank round-robin machine pays it
    per switch. It is also the only way to load more than one generator, which
    is what the generator array and the two crossbars exist for.

    Regions: the device is split into (n_wr + n_rd) equal power-of-two regions
    and every generator gets its own, so concurrent traffic never races on an
    address. The family's own wrap is intersected with the region mask, which
    keeps the access PATTERN (row stride, bank stride) and only shortens the
    walk. Reader regions are pre-filled in a separate untimed pass; because the
    data mode is the address hash f(addr, seeds), a reader validates against
    that pre-fill without any ordering assumption.

    The returned record carries the SHARED window in both cycle fields, so
    wr_bw_mb_s and rd_bw_mb_s are each direction's share of it and their sum is
    the total throughput the controller sustained.
    """
    # clk_mhz=None means READ IT FROM THE BITSTREAM (BUILD_CLK_HZ).
    # Never default to a constant: bandwidth is (bytes/cycles)*clk_mhz,
    # so a wrong frequency silently rescales every number in the run.
    clk_mhz = resolve_clk_mhz(drv, clk_mhz)

    # Never program more generators than the bitstream has. The driver's
    # num_gen is only a default; the board is the authority.
    hw = drv.sync_gen_config()
    if n_wr > hw["num_wr_gen"] or n_rd > hw["num_rd_gen"]:
        n_wr, n_rd = min(n_wr, hw["num_wr_gen"]), min(n_rd, hw["num_rd_gen"])

    n_reg = max(n_wr + n_rd, 1)
    stride, fam_wrap = strides_for(sc, geom)
    beat0 = 1 << sc.axi_size

    # Region placement decides what this measures, so it is chosen, not
    # inherited. Give each generator the SMALLEST power-of-two region that
    # holds its own walk and place them ADJACENTLY, so concurrent generators
    # land in neighbouring banks and the run measures multi-master
    # arbitration. Spacing them far apart instead puts them in different ROWS
    # of the same banks, which measures page thrash and nothing else -- with a
    # device/4 split, two readers on row_major collapsed from 570 to 224 MB/s
    # purely from that (2026-09-10).
    #
    # A family whose natural walk already spans the device (col_major,
    # col_interleave) cannot be placed adjacently; those fall back to an even
    # split of the device, with the family wrap intersected so the pattern is
    # preserved and only the walk shortened.
    span = (fam_wrap + 1) if fam_wrap else (sc.txn_count * sc.burst_len * beat0)
    span = 1 << max(0, (span - 1).bit_length())          # round up to pow2
    if span * n_reg <= geom.device_bytes:
        region, wrap = span, fam_wrap
    else:
        # The n_reg regions must FIT: region * n_reg <= device. The old test,
        # device // (region // 2) <= n_reg, only bounded region below
        # 2 * device / n_reg -- exact for a power-of-two count, but at 3 (one
        # writer + two readers, the multigen profile) it chose device/2, so
        # the last reader's region started AT the end of the device and
        # aliased onto writer 0's. Reader 1 then read writer 0's data: 8064 of
        # 8192 beats wrong on the granite mg_col_ilv proxy, invisible until
        # every reader was checked (memory-controllers ISSUE-013). Power-of-two
        # counts give the same region as before.
        region = geom.device_bytes
        while region * n_reg > geom.device_bytes and region > geom.page_bytes:
            region //= 2
        wrap = (fam_wrap & (region - 1)) if fam_wrap else (region - 1)
    seed = _stable_seed(sc.name)
    beat_bytes = 1 << sc.axi_size
    per_gen_bytes = sc.txn_count * sc.burst_len * beat_bytes
    notes: List[str] = []

    # PLACEMENT is a parameter, not a fork. "regions" is the default above.
    # "banks" gives every engine its own bank, writers on even slots and
    # readers on odd, so the two directions interleave and contend the way a
    # real mix does instead of sitting at opposite ends of the part. That is
    # what the bank-gap sweep needs, and it used to get it by reimplementing
    # this whole function -- which is how the same 1+1 workload came to read
    # clean through here and dead through there.
    if placement == "banks":
        nb = 1 << geom.bank_width
        step = max(nb // (2 * max(n_wr, n_rd)), 1)
        def _slot(idx: int) -> int:
            # idx < n_wr are writers (even slots), the rest readers (odd).
            g = idx if idx < n_wr else idx - n_wr
            return ((2 * g) if idx < n_wr else (2 * g + 1)) * step
        _addr = lambda idx: base_addr + _slot(idx) * geom.bank_stride
        # CONFINE THE WALK TO THE ENGINE'S OWN BANK. The start address alone is
        # not placement: `wrap` above was derived for REGION placement, and at
        # a low generator count a region is many banks wide (n_wr=n_rd=1 gives
        # device/2), so an engine started on its bank would walk straight over
        # the other direction's and the readers return ZERO transactions. It
        # only looks right at the top generator count, where a region happens
        # to be one bank. Intersect with the family wrap so the access PATTERN
        # is preserved and only the walk is shortened -- same rule the region
        # branch uses.
        bank_wrap = confine_mask(stride, geom, same_bank_rows)
        wrap = (fam_wrap & bank_wrap) if fam_wrap else bank_wrap
    elif placement == "same_bank":
        # TASK-011. Every generator on ONE bank, offset from each other -- the
        # opposite of "banks", which gives each its own. A bank holds one open
        # row, so this is the only placement where a cold generator's row walk
        # can evict the row a hot generator is streaming. Spread the starts
        # across DIFFERENT ROWS of that bank so the hot engines are not merely
        # re-reading one row between them.
        #
        # STEP BY row_stride_same_bank, NOT page_bytes. On this geometry
        # bank_stride == page_bytes == 0x800, so stepping a page steps a BANK:
        # four generators at idx*page_bytes land on banks 0,1,2,3 -- separate
        # banks, no shared open row, and the cold engine can never evict a hot
        # one. That is the exact opposite of the workload, and it would have
        # read as "RBL does nothing" for a reason having nothing to do with RBL.
        # row_stride_same_bank (0x4000 here = bank_stride << bank_width) holds
        # the bank and advances the row, which is what col_major strides by.
        #
        # THE WRAP MASK IS NOT bank_stride-1. That was the bug (found
        # 2026-09-26): on this geometry the bank bits sit BETWEEN column and
        # row bits (col [10:0], bank [13:11], row [14+]), so "one bank" is not
        # expressible as a contiguous AND-mask at all. bank_stride-1 = 0x7FF
        # confines to one PAGE, and intersecting col_major's stride of 0x4000
        # with it gives 0x4000 & 0x7FF == 0 -- every index maps to the base and
        # the cold generator emits ONE ADDRESS FOREVER. The hardware masks the
        # OFFSET before adding base (dma_address_gen: offset = (i*stride) &
        # wrap_mask), so this was real in silicon, not a host-model artifact.
        #
        # The offset from a row_stride_same_bank stride has zero bits below
        # 0x4000 and zero bank bits, so a mask of rows*row_stride_same_bank-1
        # cycles the offset through exactly `rows` rows and NEVER disturbs the
        # bank -- confinement and bounding in one mask. The hot (row_major)
        # engines keep their own page wrap, which was always correct.
        #
        # ROW BUDGETS, NOT A FIXED ONE-ROW PITCH. A generator that walks rows
        # needs as many rows of clearance as it walks; one that streams inside
        # a row needs exactly one. At the fixed idx*row_stride pitch two cold
        # engines starting one row apart walk overlapping windows, and a row
        # both of them touch serves TWO column ops per activation -- which the
        # mode-5 table then classifies open, the precise opposite of what a
        # cold row is. Give each generator the span it actually uses.
        # BANK GROUPS (bank_spread). One bank maximises the hot/cold CONFLICT
        # and minimises the pressure auto-precharge actually relieves, which
        # are not the same thing:
        #
        #   On a single bank the ACT -> PRE -> ACT chain binds at tRAS + tRP
        #   either way. bank_timer.sv: "auto-precharge fires once the
        #   read/write recovery (preblk) AND tRAS elapse" -- the AP path waits
        #   tRAS exactly like an explicit precharge. So mode 5 saves the
        #   command-bus SLOT, not the latency; and with one bank active the
        #   command bus is the one resource that is not contended. The
        #   stimulus would be measuring mode 5 where its mechanism cannot pay.
        #
        # Auto-precharge pays when precharges COMPETE for issue slots against
        # other banks' commands, which needs several banks busy at once.
        # bank_spread>1 replicates the whole hot/cold group onto that many
        # banks: each bank still holds one open row and still sees a streamer
        # and a walker fighting over it, and now the precharges those conflicts
        # generate contend for the command bus. bank_spread=1 is exactly the
        # single-bank layout above.
        bank_wrap = confine_mask(stride, geom, same_bank_rows)
        wrap = (fam_wrap & bank_wrap) if fam_wrap else bank_wrap
        _n_all = n_wr + n_rd
        _nbanks = 1 << geom.bank_width
        _spread = max(1, min(bank_spread, _nbanks, _n_all))
        _place: Dict[int, Tuple[int, int]] = {}          # idx -> (bank, row)
        _next_row = [0] * _spread
        for _i in range(_n_all):
            _sc_i = (scenarios[_i] if scenarios and _i < len(scenarios)
                     and scenarios[_i] is not None else sc)
            _g = _i % _spread                            # round-robin bank group
            _place[_i] = (_g, _next_row[_g])
            _st_i, _ = strides_for(_sc_i, geom)
            _next_row[_g] += same_bank_rows if _st_i >= geom.bank_stride else 1
        _addr = lambda idx: (base_addr
                             + _place[idx][0] * geom.bank_stride
                             + _place[idx][1] * geom.row_stride_same_bank)
    elif placement == "regions":
        _addr = lambda idx: base_addr + idx * region
    else:
        raise ValueError(
            f"placement must be 'regions', 'banks' or 'same_bank', got {placement!r}")

    # PER-GENERATOR SCENARIOS (TASK-010). `_prog` used to derive everything
    # from the single `sc`, so N generators were N COPIES at different offsets
    # -- more traffic, not more VARIETY. That is why no workload could ever
    # show RBL a win: a per-row predictor needs some rows hot and others
    # one-shot, and `dma_address_gen` is 2D affine, which is uniform across
    # rows BY CONSTRUCTION. No setting of its four knobs produces the
    # variation; it has to come from generators programmed DIFFERENTLY.
    #
    # The hardware always allowed it -- program_wr_engine/program_rd_engine
    # take gen=N with a full per-generator stride/wrap, and chargen_regs
    # carries sixteen independent config blocks. Only the host collapsed it.
    #
    # `scenarios[idx]` overrides `sc` for that generator; None (the default)
    # reproduces the old behaviour exactly, so every existing profile is
    # unaffected. Indices are writers 0..n_wr-1 then readers, matching _addr().
    def _sc_for(idx: int) -> Scenario:
        if scenarios and idx < len(scenarios) and scenarios[idx] is not None:
            return scenarios[idx]
        return sc

    def _walk_for(idx: int):
        """stride/wrap for this generator's OWN family, intersected with the
        same placement mask the shared path uses -- so per-generator variety
        changes the access PATTERN without letting an engine escape its
        region or bank."""
        sc_i = _sc_for(idx)
        if sc_i is sc:
            return stride, wrap
        stride_i, fam_wrap_i = strides_for(sc_i, geom)
        # Re-derive the confinement from THIS generator's stride. Intersecting
        # with the shared `wrap` is wrong whenever the two families stride at
        # different granularities: the hot engines are row_major (page mask
        # 0x7FF) and the cold one is col_major (stride 0x4000), so the shared
        # mask collapses the cold walk to a single address -- see
        # confine_mask(). The placement is still honoured, just computed per
        # generator instead of inherited.
        if placement in ("banks", "same_bank"):
            conf_i = confine_mask(stride_i, geom, same_bank_rows)
        else:
            conf_i = wrap
        wrap_i = (fam_wrap_i & conf_i) if fam_wrap_i else conf_i
        return stride_i, wrap_i

    def _prog(idx: int) -> dict:
        sc_i = _sc_for(idx)
        stride_i, wrap_i = _walk_for(idx)
        # Seed per SCENARIO NAME, not per call: a reader must validate what the
        # pre-fill wrote, and the pre-fill programs the reader's own index.
        seed_i = _stable_seed(sc_i.name)
        return dict(start_addr=_addr(idx), burst_len=sc_i.burst_len,
                    txn_count=sc_i.txn_count, stride_0=stride_i, wrap_mask_0=wrap_i,
                    gap=sc_i.gap, id_mode=sc_i.id_mode, axi_size=sc_i.axi_size,
                    data_mode=True, lfsr_seed=seed_i, hash_seed0=seed_i,
                    hash_seed1=seed_i ^ 0x9E37_79B9, hash_seed2=seed_i ^ 0x85EB_CA6B,
                    max_outstanding=sc_i.max_outstanding)

    cfg.apply(drv)

    # ---- untimed pre-fill of every reader region -------------------------
    drv.freeze_trace(True)
    for r in range(n_rd):
        drv.program_wr_engine(gen=0, **_prog(n_wr + r))
        drv.clear_stats()
        drv.timer_clear()
        drv.start_wr(0x01)
        if not wait_engine(drv, "wr", timeout_s=timeout_s, ignore_error=True):
            notes.append(f"pre-fill of reader region {r} did not complete")

    # ---- timed concurrent window -----------------------------------------
    for w in range(n_wr):
        drv.program_wr_engine(gen=pmf.gen_slot(w, n_wr), **_prog(w))
    for r in range(n_rd):
        drv.program_rd_engine(gen=pmf.gen_slot(r, n_rd), **_prog(n_wr + r))
    drv.clear_stats()
    # Bracket the whole concurrent window -- see the rd_stats note below for
    # why this cannot be attributed per direction.
    _ps_cc0 = _try_page_stats(drv)
    # Stall attribution over the SAME window (TASK-006). measure() has always
    # captured this and measure_concurrent never did, so every concurrent
    # profile -- sched_sub, hotcold, concurrent, multigen, both pair
    # sweeps -- ran blind to its own limiter. That is how a sched_sub table
    # came back flat across ten arbiter sub-policies while the controller sat
    # at 99.4% STALL_NOREQ: the run was starved, not indifferent, and nothing
    # in the record said so.
    _st_cc0 = _try_stalls(drv)
    drv.timer_clear()
    drv.freeze_trace(False)
    drv.start_both(wr_mask=(1 << n_wr) - 1, rd_mask=(1 << n_rd) - 1)
    wr_ok = wait_engine(drv, "wr", timeout_s=timeout_s, ignore_error=True)
    rd_ok = wait_engine(drv, "rd", timeout_s=timeout_s, ignore_error=True)
    drv.freeze_trace(True)

    t = drv.timer()
    # ONE window covering both directions: first kick to last completion.
    first = min(t.w_first, t.r_first)
    last = max(t.w_last, t.r_last)
    window = max(last - first, 0)
    # Each direction on its OWN window as well. If these differ materially from
    # each other, one direction was starved while the other ran -- a result,
    # not a rounding artifact, and the reason bank_gap_sweep used to measure
    # this itself.
    wr_window = max(t.w_last - t.w_first, 0)
    rd_window = max(t.r_last - t.r_first, 0)
    wr_meter = _read_meter(drv, "wr")
    rd_meter = _read_meter(drv, "rd")
    # ONE window here, both directions in it, so the controller telemetry
    # cannot be split per direction -- the counters are global to the
    # controller and a concurrent run interleaves both. Recorded on rd_stats
    # with wr_stats left None rather than copied to both: two identical
    # numbers under different labels would read as an independent
    # confirmation, and it would be the same measurement twice.
    rd_stats = _delta_page_stats(_ps_cc0, _try_page_stats(drv))
    rd_hist, rd_total = drv.perf_hist_dump(dc.HIST_BUS_RD, dc.HIST_METRIC_0)
    rd_lat = drv.perf_hist_stats(dc.HIST_BUS_RD, dc.HIST_METRIC_0)
    wr_hist, _wr_total = drv.perf_hist_dump(dc.HIST_BUS_WR, dc.HIST_METRIC_0)
    wr_lat = drv.perf_hist_stats(dc.HIST_BUS_WR, dc.HIST_METRIC_0)
    drv.freeze_trace(False)

    mism, rd_clean = read_verdict(drv, notes)
    expect_rd_txn = sc.txn_count * n_rd
    ok = wr_ok and rd_ok and rd_clean
    rd_hist_gap = expect_rd_txn - rd_total
    if not wr_ok:
        notes.append("write engines did not complete")
    if not rd_ok:
        notes.append("read engines did not complete")
    if rd_total != expect_rd_txn:
        notes.append(f"1:1 VIOLATION: hist total {rd_total} != {expect_rd_txn}")
    notes.append(f"concurrent {n_wr}w+{n_rd}r of {hw['num_wr_gen']}w+"
                 f"{hw['num_rd_gen']}r built, region 0x{region:X}")
    # PER-GENERATOR PROVENANCE. The record carries the PARENT scenario, so its
    # name and burst_len describe the caller's template and not necessarily
    # what ran: a hotcold mix overrides family AND burst_len per generator, so
    # the row prints "blen=8" while half the engines issued blen=2. A reader of
    # the CSV six months from now has no way to tell, which is the exact shape
    # of "a passing run must prove its config". Record what actually ran, and
    # the placement that decided where -- not the template.
    if scenarios:
        mix = ",".join(
            f"{(_sc_for(i)).family[:3]}{(_sc_for(i)).burst_len}"
            for i in range(n_wr + n_rd))
        notes.append(f"placement={placement} gens=[{mix}] "
                     f"(family+blen per generator; the scenario column is the "
                     f"template, not the mix)")
        if placement == "same_bank":
            notes.append(f"same_bank_rows={same_bank_rows} "
                         f"bank_spread={_spread} "
                         f"banks={sorted({_place[i][0] for i in _place})} "
                         f"rows={sorted({_place[i][1] for i in _place})}")

    return CharRecord(
        scenario=sc, config=cfg.name, ok=ok, mismatched=mism,
        wr_cycles=window, wr_meter=wr_meter,
        rd_cycles=window, rd_meter=rd_meter,
        rd_hist=tuple(rd_hist), rd_lat=rd_lat, rd_hist_total=rd_total, rd_hist_gap=rd_hist_gap,
        wr_lat=wr_lat, wr_hist=tuple(wr_hist),
        bytes_moved=per_gen_bytes * max(n_rd, 1),
        wr_bytes=per_gen_bytes * max(n_wr, 1), clk_mhz=clk_mhz,
        wr_window_cyc=wr_window, rd_window_cyc=rd_window,
        rd_stats=rd_stats,
        n_rd_gen=n_rd, n_wr_gen=n_wr,
        rd_stalls=_delta_stalls(_st_cc0, _try_stalls(drv)),
        notes=tuple(notes))


# =============================================================================
# Scenario suites (level-scaled, mirrors the repo TEST_LEVEL convention)
# =============================================================================
def build_suite(level: str = "medium", txn_scale: int = 1,
                families: Optional[Tuple[str, ...]] = None) -> List[Scenario]:
    """Build the scenario grid for a level, with an optional cycle multiplier.

    `families` restricts the access-pattern families (default: all four). A run
    profile uses this to define exactly which generator setups a run covers.

    basic  -- one burst_len (8), the 4 families: quick smoke (~8 phases).
    medium -- 4 families x burst_len {4, 8, 16} + an OOO (id LFSR) and a gapped
              variant of the col_major thrash case.
    full   -- medium plus the OOO variant applied to every family; the robust
              characterization pass.

    Run length (cycles) scales with txn_count. Base counts are deliberately
    SMALL (sim runs over a slow UART), so `txn_scale` multiplies every
    scenario's txn_count to make a real board soak. `txn_scale=1000` on the
    FPGA turns the quick sim-sized pass into a ~1000x-longer run for stable
    perf counters -- see run_suite / `pumice_master.py --char --char-scale`.
    The result is clamped to the 16-bit engine limit (TXN_MAX) with a stderr
    note if it would overflow.
    """
    level = level.lower()
    if level not in ("basic", "medium", "full"):
        raise ValueError(f"level must be basic|medium|full, got {level!r}")
    if txn_scale < 1:
        raise ValueError(f"txn_scale must be >= 1, got {txn_scale}")

    base = {"basic": 8, "medium": 64, "full": 64}[level]
    txn = base * txn_scale
    if txn > TXN_MAX:
        print(f"[char] txn_count {txn} exceeds 16-bit engine limit {TXN_MAX}; "
              f"clamping (raise burst_len or run --char repeatedly for more "
              f"cycles)", file=sys.stderr)
        txn = TXN_MAX
    blens = {"basic": (8,), "medium": (4, 8, 16), "full": (4, 8, 16)}[level]
    fams = tuple(families) if families else FAMILIES

    suite: List[Scenario] = []
    for fam in fams:
        if hbf.is_half_family(fam):
            # Half-burst patterns (TASK-060): one scenario per family, a single
            # 4-byte beat per transaction (half the 8-byte DRAM burst at the
            # board geometry); txn is host transactions per thread, so the
            # walk covers txn / 2 DRAM bursts per thread.
            suite.append(Scenario(name=fam, family=fam, burst_len=1,
                                  axi_size=dc.AXI_SIZE_4, txn_count=txn,
                                  id_mode=dc.ID_MODE_COUNTER))
            continue
        for bl in blens:
            suite.append(Scenario(name=f"{fam}_bl{bl}", family=fam,
                                   burst_len=bl, txn_count=txn))

    # Generator-side stress variants. Multi-id (id_mode=LFSR) creates the
    # out-of-order-capable traffic; whether it is actually reordered is the
    # controller config's job (order_mode), so the matrix cross of these
    # against the `open_page`/`inorder` configs is what exercises OOO. The
    # gap variant probes idle-recovery. (Only added when
    # their family is in scope.)
    if level in ("medium", "full") and FAM_COL_MAJOR in fams:
        suite.append(Scenario(name="col_major_bl8_multiid", family=FAM_COL_MAJOR,
                              burst_len=8, txn_count=txn,
                              id_mode=dc.ID_MODE_LFSR))
        suite.append(Scenario(name="col_major_bl8_gap", family=FAM_COL_MAJOR,
                              burst_len=8, txn_count=txn, gap=8))
    if level == "full":
        for fam in fams:
            suite.append(Scenario(name=f"{fam}_bl8_multiid", family=fam,
                                  burst_len=8, txn_count=txn,
                                  id_mode=dc.ID_MODE_LFSR))

    return suite


def scenario_suite(level: str = "medium", txn_scale: int = 1,
                   families: Optional[Tuple[str, ...]] = None,
                   sc_over: Optional[Dict[str, object]] = None,
                   sc_sweep: Optional[Dict[str, Tuple[object, ...]]] = None,
                   id_axis: bool = False) -> List[Scenario]:
    """The scenario list a profile runs under each config (run_matrix's,
    exposed so a driver can enumerate the cells without a device).

    Profile-level Scenario override (`sc_over`): the suite builds with library
    defaults (max_outstanding=0, i.e. whatever the engine comes up with), which
    is right for a bandwidth matrix and WRONG for anything measuring the
    arbiter: with near-zero CAM occupancy there are 0 or 1 eligible
    candidates, every sub-policy picks the same command, and the sweep reads
    flat no matter what the knobs do. A profile that needs the controller
    SATURATED says so here.

    Profile-level Scenario SWEEP (`sc_sweep`): one field, several values, every
    scenario repeated per value with the value in its name (`half_pair_thr3`).
    The thread sweep (TASK-060, Micro Architect 2026-10-27) is the use: the
    same walk on 1..8 threads at once, to find where the combiners' merge
    window closes.

    The id axis (`id_axis`, Micro Architect 2026-12-11): "If a single agent
    sends half bursts, they will almost always be from the same id." Every
    half-burst scenario keeps its rotating-id cell (COUNTER, name unchanged)
    and gains a fixed-id twin, `<name>_fid`: thread k issues every transaction
    of both passes on id k (FIXED), so each thread's halves form one same-id
    chain. The twins come AFTER every rotating cell, so the rotating cells keep
    their place in the run order (and, on a host that carries controller state
    from cell to cell, their history)."""
    suite = build_suite(level, txn_scale=txn_scale, families=families)
    if sc_over:
        suite = [replace(sc, **sc_over) for sc in suite]
    if sc_sweep:
        for field, values in sc_sweep.items():
            tag = _SWEEP_TAG.get(field, field)
            suite = [replace(sc, **{field: v}, name=f"{sc.name}_{tag}{v}")
                     for sc in suite for v in values]
    if id_axis:
        suite = suite + [replace(sc, id_mode=dc.ID_MODE_FIXED, name=f"{sc.name}{FIXED_ID_SUFFIX}")
                         for sc in suite if hbf.is_half_family(sc.family)]
    return suite


def _ordered_cells(cfgs, suite, cell_filter: Optional[str] = None):
    """(config, scenario) in run order: every config's suite, then every
    fixed-id twin (`_fid`) last, so adding the id axis leaves the rotating
    cells' order -- and on a host that carries controller state from cell to
    cell, what ran before each of them -- exactly as it was. `cell_filter` is
    a regex on "<config>/<scenario>" (CHAR_CELLS)."""
    def keep(c, sc):
        return cell_filter is None or re.search(cell_filter, f"{c.name}/{sc.name}")
    rot = [(c, sc) for c in cfgs for sc in suite
           if not sc.name.endswith(FIXED_ID_SUFFIX) and keep(c, sc)]
    fid = [(c, sc) for c in cfgs for sc in suite
           if sc.name.endswith(FIXED_ID_SUFFIX) and keep(c, sc)]
    return rot + fid


def run_matrix(drv: DDR2CharDriver, *, configs=None, level: str = "medium",
               txn_scale: int = 1, families: Optional[Tuple[str, ...]] = None,
               base_addr: int = 0x0, timeout_s: float = 20.0,
               geom: Geometry = DEFAULT_GEOM, clk_mhz: "Optional[float]" = None,
               progress: Optional[Callable[[str, int, int], None]] = None,
               concurrent: Optional[Tuple[int, int]] = None,
               gen_mix: Optional[str] = None,
               sc_over: Optional[Dict[str, object]] = None,
               sc_sweep: Optional[Dict[str, Tuple[object, ...]]] = None,
               same_bank_rows: int = 8,
               n_hot: Optional[int] = None,
               bank_spread: int = 1,
               cold_blen: int = 2,
               do_leveling: bool = True, level_cache: Optional[str] = None,
               id_axis: bool = False,
               cell_filter: Optional[str] = None,
               hash_tune: bool = True,
               ) -> List[CharRecord]:
    """Run the scenario suite under EACH controller config -- the full
    (config x generator) matrix. Returns a flat list, each record tagged with
    its config name. `configs` may be a spec string ("matrix"/"all"/comma
    names) or a list; defaults to just the baseline (single config). `families`
    restricts the access patterns (default: all four).

    `txn_scale` multiplies every scenario's workload (cycles): 1 for a quick
    sim-sized pass, ~1000 for a long FPGA soak (see build_suite).

    `do_leveling` (default True) applies a7ddrphy read leveling before the
    first measurement: the PHY tap/bitslip state is volatile (lost on every
    reprogram / power cycle) and its power-on state is out-of-eye on this
    board, so measuring before leveling returns garbage. No-op when the
    driver was already leveled this connection (SimpleTest.init or a prior
    ensure_leveled) or has no PHY passthrough (loopback sim / non-A7)."""
    if do_leveling and getattr(drv, "phy_leveling", False):
        ensure_leveled(drv, level_cache=level_cache or DEFAULT_LEVEL_CACHE,
                       hard=True, verbose=False)

    # clk_mhz=None means READ IT FROM THE BITSTREAM (BUILD_CLK_HZ).
    # Never default to a constant: bandwidth is (bytes/cycles)*clk_mhz,
    # so a wrong frequency silently rescales every number in the run.
    clk_mhz = resolve_clk_mhz(drv, clk_mhz)

    cfgs = resolve_configs(configs if configs is not None else [CLOSE_PAGE])
    suite = scenario_suite(level, txn_scale=txn_scale, families=families,
                           sc_over=sc_over, sc_sweep=sc_sweep, id_axis=id_axis)
    # Refresh alignment (MC-025): TEST_REF_ALIGN=<offset> reloads the
    # controller's tREFI countdown that many cycles after every launch, so
    # passes compare at one refresh phase. Written only when set: an
    # unconditional write would itself move GO on every unaligned run.
    ref_align = os.environ.get("TEST_REF_ALIGN")
    if ref_align is not None and ref_align != "":
        drv.set_ref_align(int(ref_align, 0))
    # cell_filter: a regex on "<config>/<scenario>" (CHAR_CELLS); the cells it
    # rejects are not run at all.
    cells = _ordered_cells(cfgs, suite, cell_filter)
    recs: List[CharRecord] = []
    total = len(cells)
    i = 0
    shape = cell_tuning.shape_of(concurrent)
    controller = getattr(drv, "controller", None)
    for cfg0, sc in cells:
        if True:
            i += 1
            if progress:
                progress(f"{cfg0.name}/{sc.name}", i, total)
            # Power-up stays the generic setting; each cell runs the best
            # direction register for it (cell_tuning). The config keeps its
            # name, so a cell compares with its earlier runs; the record's
            # notes say which setting it ran.
            tune = cell_tuning.lookup(controller, shape, f"{cfg0.name}/{sc.name}")
            cfg = (replace(cfg0, read_priority=True, wr_burst=tune.wr_burst,
                           wr_starve=tune.wr_starve) if tune else cfg0)
            # hash_tune False: an A/B of the hash itself (the mc054_* profiles),
            # where the unhashed config must stay unhashed
            hashed = (hash_tune and not cfg0.hash_en
                      and cell_tuning.lookup_hash(controller, shape, f"{cfg0.name}/{sc.name}"))
            if hashed:
                cfg = replace(cfg, hash_en=True, hash_seed=cell_tuning.HASH_SEED)
            n_before = len(recs)
            if hbf.is_half_family(sc.family):
                recs.append(measure_half_burst(drv, sc, cfg=cfg, geom=geom,
                                               base_addr=base_addr, clk_mhz=clk_mhz,
                                               timeout_s=timeout_s))
            elif sc.family in WINDOW_FAMILIES:
                recs.append(measure_window(drv, sc, cfg=cfg, geom=geom,
                                           base_addr=base_addr, clk_mhz=clk_mhz,
                                           timeout_s=timeout_s))
            elif concurrent:
                n_wr, n_rd = concurrent
                scen = (hotcold_scenarios(sc, n_wr + n_rd, n_hot=n_hot,
                                          cold_blen=cold_blen)
                        if gen_mix == "hotcold" else None)
                recs.append(measure_concurrent(
                    drv, sc, cfg=cfg, geom=geom, base_addr=base_addr,
                    clk_mhz=clk_mhz, timeout_s=max(timeout_s, 40.0),
                    n_wr=n_wr, n_rd=n_rd,
                    placement="same_bank" if gen_mix == "hotcold" else "regions",
                    same_bank_rows=same_bank_rows,
                    bank_spread=bank_spread,
                    scenarios=scen))
            else:
                recs.append(measure(drv, sc, cfg=cfg, geom=geom,
                                   base_addr=base_addr, clk_mhz=clk_mhz,
                                   timeout_s=timeout_s))
            if tune and len(recs) > n_before:
                recs[-1] = replace(recs[-1], notes=recs[-1].notes + (f"cell tune: {tune.tag}",))
            if hashed and len(recs) > n_before:
                recs[-1] = replace(recs[-1], notes=recs[-1].notes +
                                   (f"cell tune: hash_en seed {cell_tuning.HASH_SEED}",))
    return recs


def run_suite(drv: DDR2CharDriver, *, level: str = "medium", txn_scale: int = 1,
              base_addr: int = 0x0, geom: Geometry = DEFAULT_GEOM,
              clk_mhz: "Optional[float]" = None,
              progress: Optional[Callable[[str, int, int], None]] = None,
              ) -> List[CharRecord]:
    """Single-config (baseline) sweep -- run_matrix with just the baseline."""
    return run_matrix(drv, configs=[CLOSE_PAGE], level=level, txn_scale=txn_scale,
                      base_addr=base_addr, geom=geom, clk_mhz=clk_mhz,
                      progress=progress)


# =============================================================================
# Run profiles -- the SINGLE source of truth for what a "run" is.
# =============================================================================
# A profile names one (controller-configs x generator-scenarios) matrix. Both
# the sim harness and the board CLI select a profile BY NAME and execute it via
# run_profile, so a given profile is the identical program on sim and FPGA --
# the ONLY difference is txn_scale (sim=1 for speed, ~1000 on the board for a
# long soak), exactly analogous to lowering the UART baud in sim. Add a profile
# here once; both targets pick it up.
# Scenario-name tag per swept field (run_matrix sc_sweep).
_SWEEP_TAG: Dict[str, str] = {"threads": "thr", "gap": "gap", "place_seed": "ps"}
# the fixed-id twin of a half-burst cell (the id axis, scenario_suite)
FIXED_ID_SUFFIX = "_fid"

RUN_PROFILES: Dict[str, dict] = {
    # pumice TASK-060: the four half-burst patterns (pair / oct, plain / gap
    # sweep) on one thread -- the deterministic ordering -- under the baseline
    # and the open-page config. `half_burst8` is the same four with all eight
    # threads (the port mux then interleaves the threads' halves).
    "half_burst": dict(configs=["defaults", "close_page", "open_page"], level="basic",
                       families=hbf.FAMILIES, id_axis=True),
    "half_burst8": dict(configs=["defaults", "close_page", "open_page"], level="basic",
                        families=hbf.FAMILIES, sc_over=dict(threads=8), id_axis=True),
    # The thread sweep (Micro Architect 2026-10-27): the pair walk (l0 h0 l1 h1 ...) and
    # the oct walk on 1..8 threads at once, each thread in its own region of
    # the line, to find where pumice's combiners stop merging as the threads'
    # halves interleave at the port -- and, run on granite and LiteDRAM through
    # the same profile, to show a controller without a combiner never merges
    # (there pair and oct cost the same). Pumice's pair-vs-oct gap IS the
    # aggregation; the merge counters say so directly where the build has them.
    "half_threads": dict(configs=["defaults", "close_page", "open_page"], level="basic",
                         families=(hbf.FAM_HALF_PAIR, hbf.FAM_HALF_OCT),
                         sc_sweep=dict(threads=tuple(range(1, 9))), id_axis=True),
    # The gap sweep (Micro Architect 2026-10-29): the pair walk (l0 h0 l1 h1 ...), 512
    # pairs (1024 half transactions) on one thread, with a FIXED idle gap of
    # 0 clocks between consecutive transactions, then the same walk again at
    # 1, 2, ... 7 clocks: one cell per gap (`half_pair_gap3`). Unlike
    # `half_pair_sweep`, whose gap loops 0..7 inside one run, each cell here
    # holds one cadence, so the merge ratio and the bandwidth can be read per
    # gap: where a combiner's merge window closes shows as the gap at which
    # the write merges stop. txn_count is pinned (sc_over wins over
    # --txn-scale) so the walk is 512 pairs on sim and board alike.
    "half_gap": dict(configs=["defaults", "close_page", "open_page"], level="basic",
                     families=(hbf.FAM_HALF_PAIR,),
                     sc_over=dict(txn_count=1024),
                     sc_sweep=dict(gap=tuple(range(0, 8))), id_axis=True),
    # Sim CI + quick board check: covers the config-apply path (scheme switch +
    # scheduler CSRs) and the best-case/worst-case access patterns. Small.
    "smoke": dict(configs=["close_page", "bank_interleave", "open_page", "inorder"],
                  level="basic", families=(FAM_INCREMENTAL, FAM_COL_MAJOR)),
    # The isolating config matrix over the full family/burst grid.
    "matrix": dict(configs=DEFAULT_MATRIX, level="medium", families=None),
    # Minimal repros: one config x col_major only -- tight wave-debug iteration.
    "open_min": dict(configs=["open_page"], level="basic",
                     families=(FAM_COL_MAJOR,)),
    "close_page_min": dict(configs=["close_page"], level="basic",
                         families=(FAM_COL_MAJOR,)),
    # pumice BUG-010 (was PUMICE-020) repro: the multiid (LFSR-id) scenario only — medium level is
    # what adds col_major_bl8_multiid to the suite. baseline config; the 1:1
    # hist-vs-txn_count check is the assertion under investigation.
    "multiid_min": dict(configs=["close_page"], level="medium",
                        families=(FAM_COL_MAJOR,)),
    # Axis-2 page-policy predictors (modes 4..7) on the reorder config, over
    # the pattern pair that separates them (streaming vs page-thrash). This
    # is the sim gate for the restored modes' CSR path.
    # PAGING GRADE (TASK-002 axis 2, the telemetry check). open vs close
    # page over ALL THREE families, which are the paging grade by construction:
    # row_major wraps inside one page (every burst a HIT), col_major walks rows
    # in one bank (every burst a MISS), incremental marches (hits until each
    # row crossing). Under open_page those must land at opposite ends of the
    # hit-rate column; under baseline (close page) everything pays an ACT.
    # That is a FALSIFIABLE prediction about the controller telemetry, which is
    # why this is the profile to run first after touching the counters -- if
    # the three families report the same hit rate, the plumbing is wrong.
    #
    # Valid in SIM even though paging BANDWIDTH is not: the counters count
    # commands the scheduler issued, which is page-policy logic, not DFI
    # timing. Sim proves the mechanism; the board supplies the MB/s.
    "paging_grade": dict(configs=["open_page", "close_page"], level="basic",
                         families=None),
    "paging": dict(configs=["open_page", "fixed_open_tr2"],
                   level="basic", families=(FAM_INCREMENTAL, FAM_COL_MAJOR)),
    # Axis-1 order modes on the base build: per-channel in_order vs
    # age_threshold vs plain reorder, streaming vs page-thrash.
    "order": dict(configs=["open_page", "inorder", "inorder_open", "age_thr"],
                  level="basic", families=(FAM_INCREMENTAL, FAM_COL_MAJOR)),
    # Refresh elasticity: strict vs credited vs the tREFI extremes.
    "refresh": dict(configs=["close_page", "refresh_credit", "fast_refresh", "slow_refresh"],
                    level="basic", families=(FAM_INCREMENTAL, FAM_COL_MAJOR)),
    # BOTH DIRECTIONS AT ONCE, one generator each. Every other profile runs a
    # write phase then a read phase, so read/write turnaround is never paid.
    # This is the first workload that makes the controller interleave
    # directions, which is where a global reorder scheduler should beat a
    # per-bank round-robin one.
    # PAIR SWEEP 1 -- paging x DIRECTION MIX. The single-axis campaign found
    # every predictor inert against plain open page, but it swept one family at
    # a time: incremental and row_major are steady locality, col_major is
    # steady thrash, and a predictor has nothing to predict in either. A
    # concurrent read/write stream is the closest this harness gets to
    # ALTERNATING locality -- the two directions interleave at the controller
    # and the row a reader wants is not the row the writer just opened. If the
    # predictors are ever worth their 5,578 LUT ([[TASK-005]]), it is here.
    "pairs_paging_mix": dict(configs=["open_page"],
                             level="basic", families=None, concurrent=(1, 1)),
    # PAIR SWEEP 2 -- refresh x paging. Axis 3 has only ever been measured on
    # CLOSE page, at ~34 MB/s, where refresh is a small fraction of a slow run.
    # These are the same levers on the page policy the board ships.
    "pairs_refresh_open": dict(configs=["open_page", "refresh_credit_open",
                                        "fast_refresh_open", "slow_refresh_open"],
                               level="basic", families=None),
    # Per-row locality VARIATION: N-1 generators streaming INSIDE a row
    # against 1 walking ACROSS rows, all on the SAME bank. Built for
    # TASK-011 to give RBL something it could discriminate; RBL was
    # retired 2026-09-26 after measuring inert/harmful on exactly this
    # workload, but the STIMULUS is the general thing TASK-010 enabled
    # and is the only profile here with non-uniform per-generator
    # locality, so it stays.
    # (was: the workload RBL was built for) N-1 generators streaming
    # INSIDE a row against 1 walking ACROSS rows, all on the SAME bank -- the
    # per-row locality VARIATION a per-row predictor needs and that no uniform
    # pattern can provide. All four in ONE direction: mixing read and write
    # adds tWTR/tRTW turnaround, a second variable and not the one under test.
    #
    # READ IT ON thrash% AND ACT/txn, NOT ON MB/s. The predicted benefit is one
    # precharge per cold access -- a conflict-ACT (PRE+ACT) becoming an
    # empty-ACT (ACT only). Absolute bandwidth belongs in the page-hostile
    # range here; the comparison that matters is between MODES on identical
    # stimulus, not against the 600 MB/s ceiling.
    #
    # The cheap question first: rbl_dyn does not show rbl_static's pathology
    # (97.8 vs 55.8 MB/s on the same concurrent stimulus) because its per-epoch
    # hill-climb walks a mispredicting threshold back. If mode 7 beats mode 6
    # here too, the useful answer is "mode 6 is subsumed by mode 7" -- which is
    # worth knowing before building anything to flatter mode 6.
    # TASK-002 axis 1, the never-swept half. An arbiter tie-break only shows
    # where generators actually COMPETE, so this runs concurrent 2w+2r --
    # against a single stream every sub-policy picks the same command and the
    # sweep reads flat by construction. Read it with the stall counters: the
    # question is not only which is fastest but whether each knob moves the
    # limiter it claims to.
    "sched_sub": dict(configs=["open_page", "prio_load_over_store",
                               "prio_age_boost", "row_most_pending",
                               "row_fewest_pending", "col_most_pending",
                               "col_fewest_pending", "qos_on",
                               "pref_column_first", "pref_row_first"],
                      level="basic", families=(FAM_INCREMENTAL, FAM_COL_MAJOR),
                      # SATURATE, or this measures nothing. The first board run
                      # of this profile came back flat across all ten configs
                      # at 0.8% util with 99.4% STALL_NOREQ -- starved, not
                      # indifferent. 4w+4r loads every built engine and
                      # max_outstanding=32 (the dial's ceiling) keeps the CAMs
                      # occupied so the arbiter actually has candidates to
                      # choose between. Check the `limiter` column: if it still
                      # says `starved`, the result is not about the knobs.
                      # SINGLE DIRECTION (0w+4r), and this is the whole
                      # point. At 4w+4r the board reads `turnaround` at 84%
                      # blocked: the traffic switches direction constantly and
                      # tWTR/tRTW dominates. An arbiter sub-policy chooses
                      # WHICH COMMAND, not which direction, so nothing it does
                      # can move a workload bound by a global DQ constraint --
                      # the sweep reads flat for a reason that is not about the
                      # knobs. Readers only removes that constraint and lets
                      # the pick actually matter. (max_outstanding is left
                      # alone: 0 already means "as built" = 32, the ceiling.)
                      concurrent=(0, 4)),
    "hotcold": dict(configs=["open_page"],
                        level="basic", families=(FAM_INCREMENTAL,),
                        # READERS, not writers. One direction either way, but
                        # measure_concurrent validates through the read engines
                        # (its pre-fill writes each reader's region first), so
                        # 4w+0r reports "read engines did not complete" and
                        # every row comes back ok=N. 0w+4r keeps the single
                        # direction the task asks for AND stays checkable.
                        concurrent=(0, 4), gen_mix="hotcold"),
    # ---- TASK-013: the two predictor contrivances --------------------------
    # PREDICTOR 1 (mode 5, adapt_access). A per-row predictor needs rows that
    # DIFFER: some worth holding open, some worth closing on sight. hotcold is
    # the only stimulus here that has that -- 3 engines streaming inside one
    # row each (many column ops per activation -> counter-- -> hold open) and
    # 1 walking across rows (exactly one column op per activation -> counter++
    # -> close on sight). open_page gets the hot rows right and eats a
    # precharge on every cold ACT; close_page gets the cold rows right and
    # eats an ACT on every hot burst. Mode 5 is the only one that can get BOTH
    # right, so the bar is beating BOTH, not beating one.
    #
    # THIS PROFILE COULD NOT HAVE WORKED BEFORE 2026-09-26. The cold engine
    # emitted a single address forever (confine_mask(): a wrap mask finer than
    # the stride collapses the walk onto the base), so there were four rows in
    # play, not eleven, and the "walker" never walked. Every "adapt_access is
    # inert" result on record was taken on that stimulus.
    #
    # same_bank_rows=8 keeps the cold walk at rows 3..10 while the hot engines
    # hold 0,1,2. The predictor table is XOR-folded to 6 bits, which is the
    # IDENTITY below row 64, so eleven distinct rows means eleven distinct
    # table entries and no aliasing. Push this past ~61 and cold rows start
    # folding onto the hot ones, which corrupts exactly the discrimination the
    # profile exists to measure.
    # Same stimulus at the BALANCED ratio: 2 streaming, 2 walking. 3:1 hands
    # open page most of the traffic before a predictor runs, so mode 5 has to
    # win a fight it starts behind. At 2:2 neither fixed policy is right about
    # most of the workload and the two should come out close -- which is the
    # condition under which "beats both" is a clean result rather than a few
    # percent over the better one. Run BOTH: if mode 5 wins at 2:2 and not at
    # 3:1, the honest finding is that it needs a cold-heavy mix, not that it
    # works.
    # The same 2:2 mix spread over TWO banks, and this is the one that gives
    # mode 5 a mechanism to win with. A single bank binds the ACT -> PRE -> ACT
    # chain at tRAS + tRP whether the precharge is explicit or automatic, so
    # mode 5 can only save the command-bus SLOT -- and a lone bank does not
    # contend for the command bus. Two bank groups keep the per-bank hot/cold
    # row conflict AND make precharges compete for issue slots, which is the
    # cost auto-precharge actually removes. 4 generators is the harness ceiling
    # (char_gen_unit NUM_GEN=4), so 2 groups x (1 hot + 1 cold) is the widest
    # spread this stimulus can have.
    # THE CONTROL FOR MODE 4's HOTCOLD WIN. adapt_time_tuned came back +33% over
    # open page on adapt_rowmix_2bank, and `adapt_tr` showed that on the plain
    # families a single well-chosen fixed TR (tr2) matches adapt everywhere --
    # so "+33%" is not yet evidence of ADAPTATION, only of a better timeout
    # than open page's none. Run the same ladder on the hotcold stimulus: if a
    # fixed TR matches adapt there too, mode 4's value is "pick a TR", not
    # "learn one", and the adaptation machinery is unearned.
    # CAN fixed_open TR=2 BE THE DEFAULT? The +9.1% to +33.3% result was taken
    # on contrived hot/cold stimulus plus three plain families -- not enough to
    # change a shipping default. A default must not REGRESS anything, so sweep
    # the full family grid at MEDIUM (both burst lengths, gaps, id modes)
    # against the current default. The question is not "does tr2 win" but "does
    # tr2 ever lose".
    "default_candidate": dict(configs=["open_page", "fixed_open_tr2",
                                       "fixed_open_tr1", "fixed_open_tr4"],
                              level="medium", families=None),
    "ap_port_probe": dict(configs=["open_page", "close_page", "static_close_mode2"],
                          level="basic", families=(FAM_INCREMENTAL,),
                          concurrent=(0, 4), gen_mix="hotcold",
                          same_bank_rows=8, n_hot=2, bank_spread=2),
    "ap_vs_bgpre": dict(configs=["open_page", "close_page", "fixed_open_tr1", "fixed_open_tr2"],
                        level="basic", families=(FAM_INCREMENTAL,),
                        concurrent=(0, 4), gen_mix="hotcold",
                        same_bank_rows=8, n_hot=2, bank_spread=2),
    # BUG-003: is TR=3 (smallest safe) as good as TR=2 (optimal but broken)?
    # THE DEFAULT DECISION, across every family. `bug003_tr_floor` pins
    # families=(FAM_INCREMENTAL,), so it answers "is the TR floor safe" on ONE
    # workload shape -- and the CLI's --families is ignored for a profile that
    # pins its own, which is a trap worth knowing.
    #
    # This profile is the one TASK-013's default change needs: the fixed-TR
    # ladder against open page on ALL FOUR families, because the families
    # disagree about the optimum. The historical +41.2% was col_major_interleaved
    # and the flat result was incremental/row_major, so a single-family run can
    # show either a huge win or none and both would be true-but-partial.
    #
    # tr8 is included to bracket the cliff from above: TR=1..2 measured
    # identical, TR=3 already gives back half the win, so the interesting region
    # is 1..4 with 8 as the "clearly too long" control.
    # NO gen_mix, NO concurrent, DELIBERATELY. `gen_mix="hotcold"` pins
    # placement=same_bank and a fixed gens=[row8,row8,col2,col2] mix, which
    # OVERRIDES the per-family generator selection -- so a profile that sets it
    # and then lists four families measures ONE workload four times and reports
    # four identical numbers. The first version of this profile did exactly that
    # (+33.3% on all four families, to the same decimal) and the giveaway was the
    # numbers matching to 0.1 MB/s across supposedly different access patterns.
    # Leaving both out lets each family drive its own generator shape, which is
    # the whole point of a family sweep.
    "paging_default_allfam": dict(
        configs=["open_page", "fixed_open_tr1", "fixed_open_tr2",
                 "fixed_open_tr3", "fixed_open_tr4", "fixed_open_tr8"],
        level="basic",
        families=(FAM_INCREMENTAL, FAM_ROW_MAJOR, FAM_COL_MAJOR,
                  FAM_COL_INTERLEAVE)),

    "bug003_tr_floor": dict(configs=["open_page", "fixed_open_tr1",
                                     "fixed_open_tr2", "fixed_open_tr3",
                                     "fixed_open_tr4"],
                            level="basic", families=(FAM_INCREMENTAL,),
                            concurrent=(0, 4), gen_mix="hotcold",
                            same_bank_rows=8, n_hot=2, bank_spread=2),
    # PREDICTOR 2 (mode 4, adapt_time). Measured against the FIXED-TR LADDER,
    # because "beats fixed_open(24)" is not the claim -- an adaptive TR claims
    # to find the right TR on a workload it was not tuned for. So the
    # reference is the best fixed point PER FAMILY, and the question is
    # whether one adapt_time config matches it across families whose optima
    # differ (row_major wants a long TR, col_major a short one).
    #
    # A per-bank contrivance is deliberately absent: r_mc is one GLOBAL
    # counter driving every r_tr[b] identically, so per-bank TR cannot
    # diverge and no across-banks stimulus can show it. See adapt_time_tuned.
    "concurrent": dict(configs=["defaults", "open_page"], level="basic", families=None,
                       concurrent=(1, 1)),
    # Multi-master: two readers against one writer, all on disjoint regions.
    # Loads the generator array and both crossbars. NOTE two WRITERS is not
    # safe on pumice yet -- pumice BUG-012 (was PUMICE-027), B returns out of AW order while the
    # write bridge routes by position -- so writers stay at one.
    "multigen": dict(configs=["defaults", "open_page"], level="basic", families=None,
                     concurrent=(1, 2)),
    # The write-starvation bound sweep (memory-controllers ISSUE-025): one
    # writer at its built outstanding (32, deeper than the 16-slot store, so
    # starved writes back up into the writer) against 1 / 2 / 4 readers, the
    # four families, every DIR_STARVE_STEPS bound. The row carries AW->B
    # latency and the writer's W backpressure as well as bandwidth.
    **{f"wrbound_r{n}": dict(configs=[f"dstarve{v}" for v in DIR_STARVE_STEPS],
                             level="basic", families=None, concurrent=(1, n))
       for n in (1, 2, 4, 8)},
    # Everything: every preset x the full grid.
    "full": dict(configs="all", level="full", families=None),
    # Every stream pattern the board injectors make (Micro Architect 2026-10-29, the
    # granite-vs-LiteDRAM sweep): the four families at the full level
    # (burst_len 4/8/16, the OOO-id and gapped variants) under the three
    # presets a controller without pumice's scheduler CSRs still
    # distinguishes -- open page, close page and the bank-interleaved map.
    # `full` is the pumice CSR matrix; this is the pattern matrix. The window
    # families (mixed / row_thrash / random) are perf-proxy only (see the
    # module docstring): the board host has no program builder for them, so
    # they are compared in sim through test_{granite,litedram}_char_perf.
    "every": dict(configs=["defaults", "open_page", "close_page", "bank_interleave"], level="full",
                  families=None),
    # The window families on the board (2026-10-29): mixed (bank-paired
    # writers and readers one row group apart, one GO), row_thrash (one
    # bank, two rows, a burst to each in turn) and random (an LFSR walk in a
    # two-row region per injector), four injectors as the proxies run them,
    # bl8, under open and close page. Same stimulus as the proxies'
    # TEST_FAMILIES=mixed,row_thrash,random (perf_mixed_family builds both).
    "windows": dict(configs=["defaults", "open_page", "close_page"], level="basic",
                    families=(FAM_MIXED, FAM_ROW_THRASH, FAM_RANDOM), sc_over=dict(threads=4)),
    # memory-controllers MC-054 step 3 (ADDR_MAP.hash_en). Each base corner and
    # its hashed twin run in one programming; the `_rev` profiles put the twin
    # first, so an order effect shows as a difference between the two runs.
    #   mc054_placed: the window families at the hand placement (ps0) and at
    #     seeded bases ps1..ps3 (the model's PLACED draw);
    #   mc054_evict:  the refill + victim pairs, back to back and gapped (24);
    #   mc054_every:  the stride families under defaults and defaults_h0.
    **{f"mc054_{k}{sfx}": dict(configs=[c for b in MC054_BASE_CONFIGS
                                        for c in ((f"{b}_h0", b) if sfx else (b, f"{b}_h0"))
                                        if k != "every" or b == "defaults"],
                               hash_tune=False, **v)
       for sfx in ("", "_rev")
       for k, v in (("placed", dict(level="basic", families=(FAM_MIXED, FAM_ROW_THRASH, FAM_RANDOM),
                                    sc_over=dict(threads=4), sc_sweep=dict(place_seed=(0, 1, 2, 3)))),
                    ("evict", dict(level="basic", families=EVICT_FAMILIES,
                                   sc_sweep=dict(gap=(0, 24)))),
                    # the ruling's added cells: the pair in basalt's shape
                    ("cache", dict(level="basic", families=CACHE_FAMILIES,
                                   sc_sweep=dict(gap=(0, 24)))),
                    # ... coupled by the pair gate (needs a PAIR_GATE bitstream)
                    ("cache_cp", dict(level="basic", families=COUPLED_FAMILIES,
                                      sc_sweep=dict(gap=(0, 24)))),
                    ("every", dict(level="full", families=None)))},
}


def _profile_args(profile: str) -> dict:
    """A RUN_PROFILES entry resolved the way run_profile runs it, with the
    environment's narrowing applied: CHAR_CONFIGS / CHAR_FAMILIES narrow the
    lists, CHAR_THREADS narrows a threads sweep (comma-separated),
    CHAR_SC_OVER adds scenario field overrides, CHAR_CELLS is a regex on
    "<config>/<scenario>" that drops every cell it does not match."""
    if profile not in RUN_PROFILES:
        raise ValueError(f"unknown run profile {profile!r}; "
                         f"available: {sorted(RUN_PROFILES)}")
    p = RUN_PROFILES[profile]
    configs = p["configs"]
    families = p["families"]
    sc_sweep = p.get("sc_sweep")
    if os.environ.get("CHAR_CONFIGS"):
        # any CONFIGS name, not only the profile's own: a repro may want the
        # profile's families under another config
        configs = [c.strip() for c in os.environ["CHAR_CONFIGS"].split(",") if c.strip()]
    if os.environ.get("CHAR_FAMILIES"):
        # a profile with families=None runs every family (FAMILIES); narrow
        # that list too (pumice TASK-063: one concurrent / multigen cell)
        families = tuple(f for f in (families if families is not None else FAMILIES)
                         if f in os.environ["CHAR_FAMILIES"].split(","))
    if os.environ.get("CHAR_THREADS") and sc_sweep and "threads" in sc_sweep:
        want = tuple(int(t) for t in os.environ["CHAR_THREADS"].split(","))
        sc_sweep = dict(sc_sweep, threads=tuple(t for t in sc_sweep["threads"] if t in want))
    # CHAR_SC_OVER="field=int,field=int": scenario field overrides (e.g.
    # max_outstanding=4) on top of the profile's own sc_over.
    sc_over = dict(p.get("sc_over") or {})
    for kv in filter(None, os.environ.get("CHAR_SC_OVER", "").split(",")):
        k, v = kv.split("=", 1)
        sc_over[k.strip()] = int(v, 0)
    return dict(configs=configs, level=p["level"], families=families,
                sc_over=sc_over or None, sc_sweep=sc_sweep,
                id_axis=bool(p.get("id_axis", False)),
                cell_filter=(os.environ.get("CHAR_CELLS") or None),
                concurrent=p.get("concurrent"), gen_mix=p.get("gen_mix"),
                same_bank_rows=p.get("same_bank_rows", 8), n_hot=p.get("n_hot"),
                bank_spread=p.get("bank_spread", 1), cold_blen=p.get("cold_blen", 2),
                hash_tune=bool(p.get("hash_tune", True)))


def profile_cells(profile: str, txn_scale: int = 1) -> List[str]:
    """The "<config>/<scenario>" cells run_profile would run, in order, with
    the same environment narrowing -- no device needed."""
    a = _profile_args(profile)
    cfgs = resolve_configs(a["configs"] if a["configs"] is not None else [CLOSE_PAGE])
    suite = scenario_suite(a["level"], txn_scale=txn_scale, families=a["families"],
                           sc_over=a["sc_over"], sc_sweep=a["sc_sweep"], id_axis=a["id_axis"])
    return [f"{c.name}/{sc.name}" for c, sc in _ordered_cells(cfgs, suite, a["cell_filter"])]


def run_profile(drv: DDR2CharDriver, profile: str = "smoke", *,
                txn_scale: int = 1, base_addr: int = 0x0, timeout_s: float = 20.0,
                geom: Geometry = DEFAULT_GEOM, clk_mhz: "Optional[float]" = None,
                progress: Optional[Callable[[str, int, int], None]] = None,
                do_leveling: bool = True,
                ) -> List[CharRecord]:
    """Run a named RUN_PROFILES matrix. This is the entry both the sim test and
    the board CLI call, so `run_profile(drv, "smoke")` is the SAME program in
    both -- pass txn_scale=1 in sim, ~1000 on the FPGA. Narrowing: see
    _profile_args (CHAR_CONFIGS / CHAR_FAMILIES / CHAR_THREADS / CHAR_SC_OVER /
    CHAR_CELLS)."""
    return run_matrix(drv, txn_scale=txn_scale, base_addr=base_addr,
                      timeout_s=timeout_s, geom=geom, clk_mhz=clk_mhz,
                      progress=progress, do_leveling=do_leveling,
                      **_profile_args(profile))


# =============================================================================
# Reporting + issue detection
# =============================================================================
def _by_family_bl(recs: List[CharRecord]
                  ) -> Dict[Tuple[str, int], CharRecord]:
    """Index the plain (single-id, no-gap) scenarios of ONE config by
    (family, burst_len)."""
    out: Dict[Tuple[str, int], CharRecord] = {}
    for r in recs:
        sc = r.scenario
        if sc.id_mode == dc.ID_MODE_FIXED and sc.gap == 0:
            out[(sc.family, sc.burst_len)] = r
    return out


def _summarize_one_config(recs: List[CharRecord]) -> List[str]:
    """Per-config headline signals + issue flags (recs are all one config)."""
    lines: List[str] = []
    idx = _by_family_bl(recs)
    for bl in sorted({bl for (_f, bl) in idx}):
        inc = idx.get((FAM_INCREMENTAL, bl))
        rmj = idx.get((FAM_ROW_MAJOR, bl))
        cmj = idx.get((FAM_COL_MAJOR, bl))
        cil = idx.get((FAM_COL_INTERLEAVE, bl))
        if not (inc and cmj):
            continue
        # BOTH DIRECTIONS. Every per-cell record carries wr and rd, but this
        # summary reported only reads, so the addressing-mode conclusions --
        # page penalty, bank recovery, and which config mitigates a pattern --
        # were being drawn from half the data. Writes are not a copy of reads:
        # they have their own recovery path (tWR before the precharge, where a
        # read has the shorter tRTP), and the board shows them consistently on
        # the worse side except where bank parallelism equalises them --
        # open_page col/inc is 28.4% for writes against 29.6% for reads.
        for tag, bw in (("rd", lambda r: r.rd_bw_mb_s), ("wr", lambda r: r.wr_bw_mb_s)):
            base = bw(inc) or 1e-9
            lines.append(f"  bl={bl:<3} {tag} BW  inc={bw(inc):8.1f}"
                         f"  row={bw(rmj) if rmj else 0:8.1f}"
                         f"  col={bw(cmj):8.1f}"
                         f"  col_ilv={bw(cil) if cil else 0:8.1f} MB/s"
                         f"  | page-penalty(col/inc)={bw(cmj) / base:5.1%}"
                         + (f"  bank-recovery(ilv/col)="
                            f"{bw(cil) / (bw(cmj) or 1e-9):.2f}x" if cil else ""))
        # A direction-ASYMMETRY is itself a result: same addresses, same
        # controller, so a gap means one direction's recovery path is binding.
        for nm, r in (("inc", inc), ("col", cmj)):
            hi, lo = max(r.rd_bw_mb_s, r.wr_bw_mb_s), min(r.rd_bw_mb_s, r.wr_bw_mb_s)
            if hi and (hi - lo) / hi > 0.10:
                slow = "wr" if r.wr_bw_mb_s < r.rd_bw_mb_s else "rd"
                lines.append(f"    [FLAG] bl{bl} {nm}: {slow} is "
                             f"{(hi - lo) / hi:.0%} below the other direction "
                             f"(rd={r.rd_bw_mb_s:.1f} wr={r.wr_bw_mb_s:.1f}) -- "
                             f"same addresses, so this is a recovery-path "
                             f"asymmetry, not the access pattern")
        inc_bw = inc.rd_bw_mb_s or 1e-9
        if cil and cil.rd_bw_mb_s <= cmj.rd_bw_mb_s * 1.10:
            lines.append(f"    [FLAG] bl{bl}: bank interleave gives no gain over "
                         "same-bank thrash -- activates not pipelined across banks")
        if cmj.rd_meter.total and cmj.rd_meter.starv > cmj.rd_meter.bp:
            lines.append(f"    [FLAG] bl{bl}: col_major STARVATION dominates "
                         f"({cmj.rd_meter.util:.1%} util) -- command-bound "
                         "(ACT/PRE), not data-bound")
    return lines


def _summarize_cross_config(recs: List[CharRecord]) -> List[str]:
    """Compare configs against baseline for the key access patterns -- the
    'which controller config mitigates the page thrash / does OOO help' view."""
    configs = sorted({r.config for r in recs})
    if len(configs) < 2:
        return []
    # Index (config, family, bl) for the plain scenarios.
    idx: Dict[Tuple[str, str, int], CharRecord] = {}
    for r in recs:
        sc = r.scenario
        if sc.id_mode == dc.ID_MODE_FIXED and sc.gap == 0:
            idx[(r.config, sc.family, sc.burst_len)] = r
    bls = sorted({sc.burst_len for r in recs for sc in [r.scenario]})
    bl = 8 if 8 in bls else (bls[len(bls) // 2] if bls else 0)

    lines = [f"cross-config BW @ bl={bl}, BOTH directions (MB/s; ratio vs baseline):"]
    base = "close_page" if "close_page" in configs else configs[0]
    for fam in FAMILIES:
        b = idx.get((base, fam, bl))
        if not b:
            continue
        # BOTH directions -- "which config mitigates this pattern" was decided
        # on reads alone, and the answer is not guaranteed to agree: the two
        # directions have different recovery paths off the same addresses.
        # Report each, and say so explicitly when they disagree.
        best = {}
        for tag, get in (("rd", lambda r: r.rd_bw_mb_s), ("wr", lambda r: r.wr_bw_mb_s)):
            b_bw = get(b) or 1e-9
            cells, best_cfg, best_bw = [], base, b_bw
            for cfg in configs:
                r = idx.get((cfg, fam, bl))
                if not r:
                    continue
                cells.append(f"{cfg}={get(r):.0f}({get(r) / b_bw:.2f}x)")
                if get(r) > best_bw:
                    best_cfg, best_bw = cfg, get(r)
            lines.append(f"  {fam:<22} {tag}  " + "  ".join(cells))
            best[tag] = (best_cfg, best_bw, b_bw)
        for tag in ("rd", "wr"):
            bc, bb, bbase = best[tag]
            if bc != base and bb > bbase * 1.10:
                lines.append(f"      -> best {tag}: {bc} ({bb / bbase:.2f}x "
                             f"baseline) mitigates this pattern")
        if best["rd"][0] != best["wr"][0]:
            lines.append(f"      [FLAG] reads and writes prefer DIFFERENT "
                         f"configs here (rd->{best['rd'][0]}, "
                         f"wr->{best['wr'][0]}); a single recommendation drawn "
                         f"from one direction would be wrong for the other")
    return lines


def summarize(recs: List[CharRecord]) -> List[str]:
    """Headline perf signals + issue flags. Handles one or many configs."""
    lines: List[str] = []
    configs = sorted({r.config for r in recs})
    for cfg in configs:
        sub = [r for r in recs if r.config == cfg]
        note = ""
        if cfg == "close_page":
            note = ("   <- experiment REFERENCE CORNER (close-page), NOT the "
                    "shipping default; hardware defaults to OPEN page")
        elif cfg == "open_page":
            note = "   <- the SHIPPING default (PAGE_POLICY_OPEN = 2'h0)"
        lines.append(f"[config: {cfg}]{note}")
        lines.extend(_summarize_one_config(sub))
    lines.extend(_summarize_cross_config(recs))
    if recs and not any(r.util_reliable for r in recs):
        lines.append("[NOTE] utilization is observation-latency-dominated at "
                     "this run size (meter window >> timer run) -- treat rd/wr "
                     "util as unreliable; bandwidth (timer-based) is fine. Raise "
                     "--char-scale (~1000 on the board) for meaningful util.")
    # THE OVERHEAD BREAKDOWN (TASK-006). This is the line
    # docs/DDR2_BANDWIDTH_MEASUREMENT.md section 5 leaves out, because until the
    # stall counters landed there was nothing to build it from and a plausible
    # invented split is worse than an absent one.
    _st = [r for r in recs if r.rd_stalls is not None]
    if _st:
        agg = {}
        for r in _st:
            for k, v in r.rd_stalls.split().items():
                agg[k] = agg.get(k, 0.0) + v * r.rd_stalls.total
        tot = sum(r.rd_stalls.total for r in _st)
        if tot:
            parts = " ".join(f"{k}={agg[k]/tot:.1%}"
                             for k in sorted(agg, key=lambda k: -agg[k]))
            db = sum(r.rd_stalls.total - r.rd_stalls.noreq for r in _st) / tot
            lines.append(f"[stalls] {tot} stalled cycles over {len(_st)} points, "
                         f"{db:.1%} DRAM-bound -- {parts}")
            lines.append("[stalls] buckets are exclusive and sum to the stalled "
                         "count, so an unclassified cause inflates a neighbour "
                         "rather than vanishing.")

    # REF is the one counter that free-runs on a timer rather than on DRAM
    # commands, so its raw delta measures the HOST's round trips between the
    # two reads, not the workload. The table prints the window ESTIMATE
    # (window_cycles / tREFI); say so, and say when the raw delta confirms the
    # contamination, so nobody quotes the raw number later.
    _wc = [r for r in recs
           if r.rd_stats is not None and r.rd_stats.refs_are_wall_clock(r.rd_cycles)]
    if _wc:
        worst = max(_wc, key=lambda r: r.rd_stats.refs)
        est = worst.rd_stats.refs_in_window(worst.rd_cycles) or 1.0
        lines.append(
            f"[NOTE] REF~win is refreshes ATTRIBUTABLE to the measured window "
            f"(window_cycles/tREFI), not the raw counter delta. The raw delta "
            f"free-runs on tREFI and so times the HOST: {len(_wc)}/{len(recs)} "
            f"points are host-dominated (worst {worst.config}/"
            f"{worst.scenario.name}: raw {worst.rd_stats.refs} vs {est:.0f} in "
            f"window, {worst.rd_stats.refs/est:.0f}x). Grade refresh MODES on "
            f"bandwidth and ACT/PRE, never on the raw refresh count.")

    # Anti-vacuity on the telemetry itself: a sweep whose whole point is the
    # ACT/PRE/hit-rate comparison must say so loudly when it collected none,
    # rather than printing a table of '-' that skims as "all the same".
    if recs and not any(r.rd_stats is not None for r in recs):
        lines.append("[FLAG] NO controller telemetry on any point -- hit%/ACT/"
                     "PRE/REF are all unreadable. The paging/scheduling "
                     "comparison this table exists for CANNOT be made from "
                     "this run; bandwidth numbers are still valid.")
    for r in recs:                                   # integrity/completion
        if not r.ok:
            lines.append(f"[FLAG] {r.config}/{r.scenario.name}: NOT OK -- "
                         + "; ".join(r.notes))
    return lines


def _limiter_str(st: "Optional[StallStats]") -> str:
    """The biggest stall cause the controller actually hit, ranked over the
    SIX TRUSTWORTHY counters only.

    **STALL_NOREQ is deliberately excluded, and this is not a style choice.**
    It advances every cycle the arbiter has nothing to do -- which includes all
    the host UART round-trip time between the two bracketing reads. That is the
    exact contamination REF_STATS_REF had before [[TASK-012]], one layer up: a
    186us workload bracketed by millisecond round trips reads as ~99% idle no
    matter what the workload did. The other six sit after the `!w_any_pending`
    branch in the arbiter and can ONLY tick with work pending, so they are
    clean and comparable.

    A first cut of this function ranked noreq with the rest and printed
    "starved / 98.8%" for every cell of a board sweep. That number was timing
    the host, and presenting it as a property of the run would have retired a
    whole characterization axis on an artifact.
    """
    if st is None:
        return "-"
    rest = {k: v for k, v in st.split().items() if k != "noreq"}
    tot = sum(rest.values())
    if tot <= 0:
        return "no-block"
    return max(rest, key=rest.get)


def _blocked_str(st: "Optional[StallStats]", cycles: int) -> str:
    """ABSOLUTE cycles where the controller had work and could not issue.

    A count, not a percentage, and deliberately so. The numerator is sound --
    the six non-noreq counters only tick with work pending, so no host idle
    time can enter them. There is no equally sound DENOMINATOR available: the
    pumice stall counters are cleared only by aresetn (harness clear_stats
    touches the bus meters, not these), so a host-bracketed delta spans the
    window PLUS whatever UART time followed it, and the harness meter's
    rd_cycles counts one direction rather than the window.

    A first cut divided by rd_cycles and printed 109.6% -- visibly impossible,
    which is the only reason it was caught. Comparing counts ACROSS ROWS of one
    sweep is valid (same window shape); reading one row as a duty cycle is not.
    """
    if st is None:
        return "-"
    blocked = st.total - st.noreq
    if blocked <= 0:
        return "0"
    for unit, div in (("M", 1_000_000), ("k", 1_000)):
        if blocked >= div:
            return f"{blocked/div:.1f}{unit}"
    return str(blocked)


def format_table(recs: List[CharRecord]) -> str:
    """Render the per-(config, scenario) metrics table."""
    buf = io.StringIO()
    # hit%/ACT/PRE/REF come from the CONTROLLER counters (PageStats), not the
    # bus meters, and are the columns that say WHY a config won. '-' means the
    # telemetry was not readable or counted nothing -- never silently 0.
    # rd_lat is the exact mean when the build keeps it, else the log2 estimate.
    hdr = (f"{'config':<16} {'scenario':<24} {'ok':>3} {'blen':>4} {'gap':>3} "
           f"{'id':>4} {'wr_MB/s':>9} {'rd_MB/s':>9} {'peak':>7} {'rd%pk':>6} "
           f"{'wr_util':>7} {'rd_util':>7} {'rd_lat':>7} {'hit%':>6} {'ACT/txn':>8} "
           f"{'ACT':>7} {'PRE':>7} {'REF~win':>8} {'thrash':>7} "
           f"{'limiter':>10} {'blk_cyc':>8}")
    print(hdr, file=buf)
    print("-" * len(hdr), file=buf)
    id_name = {dc.ID_MODE_FIXED: "fix", dc.ID_MODE_COUNTER: "cnt",
               dc.ID_MODE_LFSR: "lfsr"}
    for r in recs:
        sc = r.scenario
        st = r.rd_stats
        pct = lambda v: f"{v:>6.1%}" if v is not None else f"{'-':>6}"
        num = lambda v, w: f"{v:>{w}}" if st is not None else f"{'-':>{w}}"
        print(f"{r.config:<16} {sc.name:<24} {'Y' if r.ok else 'N':>3} "
              f"{sc.burst_len:>4} {sc.gap:>3} {id_name.get(sc.id_mode, '?'):>4} "
              f"{r.wr_bw_mb_s:>9.1f} {r.rd_bw_mb_s:>9.1f} "
              f"{r.peak_mb_s:>7.0f} {r.rd_frac_peak:>6.1%} "
              f"{r.wr_meter.util:>7.1%} {r.rd_meter.util:>7.1%} "
              f"{(r.rd_lat.mean if r.rd_lat else r.rd_avg_latency_cyc):>7.1f} "
              f"{pct(st.row_hit_rate if st else None)} "
              f"{(f'{r.rd_acts_per_txn:>8.2f}' if r.rd_acts_per_txn is not None else f'{chr(45):>8}')} "
              f"{num(st.acts if st else 0, 7)} {num(st.pres if st else 0, 7)} "
              f"{(f'{st.refs_in_window(r.rd_cycles):>8.1f}' if st is not None and st.refs_in_window(r.rd_cycles) is not None else f'{chr(45):>8}')} "
              f"{pct(st.miss_frac if st else None)} "
              f"{_limiter_str(r.rd_stalls):>10} "
              f"{_blocked_str(r.rd_stalls, r.rd_cycles):>8}",
              file=buf)
    return buf.getvalue()


def print_report(recs: List[CharRecord], file=sys.stdout) -> None:
    print(format_table(recs), file=file)
    n_cfg = len({r.config for r in recs})
    print(f"=== characterization summary (clk="
          f"{recs[0].clk_mhz if recs else 0:.0f} MHz, {n_cfg} config(s)) ===",
          file=file)
    for line in summarize(recs):
        print(line, file=file)
    n_ok = sum(1 for r in recs if r.ok)
    print(f"\n{n_ok}/{len(recs)} points passed integrity", file=file)


def write_csv(recs: List[CharRecord], path: str) -> None:
    """Write one row per scenario (flat, tool-friendly)."""
    cols = ["config", "scenario", "family", "burst_len", "txn_count", "gap",
            "id_mode", "ok", "mismatched", "bytes_moved", "clk_mhz",
            "wr_cycles", "wr_util", "wr_bw_mb_s",
            "rd_cycles", "rd_util", "rd_bw_mb_s", "rd_avg_latency_cyc",
            "rd_hist_total", "rd_hist_gap", "threads", "notes",
            "rd_lat_mean", "rd_lat_min", "rd_lat_max"]
    with open(path, "w", newline="") as fh:
        w = _csv.writer(fh)
        w.writerow(cols)
        for r in recs:
            sc = r.scenario
            w.writerow([r.config, sc.name, sc.family, sc.burst_len, sc.txn_count,
                        sc.gap, sc.id_mode, int(r.ok),
                        r.mismatched, r.bytes_moved, r.clk_mhz,
                        r.wr_cycles, f"{r.wr_meter.util:.4f}", f"{r.wr_bw_mb_s:.2f}",
                        r.rd_cycles, f"{r.rd_meter.util:.4f}", f"{r.rd_bw_mb_s:.2f}",
                        f"{r.rd_avg_latency_cyc:.2f}", r.rd_hist_total,
                        r.rd_hist_gap, r.n_rd_gen, "; ".join(r.notes),
                        *((f"{r.rd_lat.mean:.2f}", r.rd_lat.min, r.rd_lat.max)
                          if r.rd_lat is not None else ("", "", ""))])
