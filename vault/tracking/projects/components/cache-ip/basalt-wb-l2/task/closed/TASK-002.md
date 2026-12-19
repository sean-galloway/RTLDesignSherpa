# TASK-002: move basalt's larger-cache FPGA testing to the Genesys2 with the gabbro DDR3 controller

**Priority:** P2
**Status:** closed (2026-12-18, the Micro Architect)
**Owner:** TBD

Filed 2026-12-04 at the Micro Architect's request.

Rig (b) (Nexys A7, granite DDR2) is where basalt's write-back behaviour
against a real controller is measured today, but the Artix-7 and its DDR2
bound the cache sizes and traffic that rig can hold. The larger-cache
configurations move to the Genesys2, with basalt in front of the gabbro DDR3
controller (mem-ctrl-ip product-ip/gabbro-ddr3-lpddr3) in place of granite.

Scope, to settle when started:

- the rig: basalt between the traffic engines and gabbro on the Genesys2,
  built on the repo's FPGA flow and UART harness, with a bypass build for
  the A/B like rig (b);
- which basalt configurations move (CACHE_KB, WAYS, MSHR_COUNT above the
  PRD default) and which stay on rig (b);
- the A/B rows: the rig (b) sequences, with regions sized against the
  larger caches so the fit and over-capacity cases both appear.

DDR2 work stays on rig (b); gabbro is the DDR3 product controller (Micro Architect
decision 2026-12-03), and this task does not change gabbro.

**Scope widened (Micro Architect, 2026-12-04).** Not only the larger caches: cache-ip's
board work as a whole moves to the Genesys2 with gabbro. gabbro is not fully
tuned, but its first cut performs well, and the Kintex-7 gives more timing
margin and far more space than the Nexys A7. The riscv-ip work is to follow
the same move later (its own area). Order: after the basalt formal timeouts
are root-caused and fixed (Micro Architect: they come before anything else), then the
observer work after ISSUE-005, then this task.

## Started (2026-12-05): build decisions

Settled with the Micro Architect on 2026-12-05:

- **Insertion point.** `EXT_AXI` (default 0) is added to gabbro's board rig
  (`gabbro_char_macro`, `gabbro_char_harness`, `gabbro_char_top`), as rig (b)
  added it to granite's. An `EXT_AXI = 0` build is unchanged. The gabbro
  controller is not touched.
- **Register window.** gabbro gets its own generated 1x4 config bridge:
  scoria's three windows at the same bases (controller 0x0, `harness_csr`
  0x10000, chargen 0xA0000) plus `obs_apb` at 0x90000, the rig (b) address,
  so the basalt client's host regmap carries over. scoria's bridge is not
  changed.
- **Width.** basalt builds only at `BUS_WIDTH` 64 (MAS 6.1 elaboration
  check). The rig builds the engines and basalt at 64 bits, and
  `gabbro_top_geared`'s own width converters gear 64 to the 256-bit DFI
  word. The rig (b) sequences (64 B lines in 8-beat bursts) carry over
  unchanged. Both sides of the A/B go through the same converters.

## First board run (2026-12-06)

The Genesys2 was free and the Micro Architect resumed cache-ip work on it.
The run used the 07:36 bitstream already built from the RID-checker tree
(sha256 a5052041..., committed as
`build-gabbro/results/board_2026-12-06/basalt_gabbro_2026-12-06.bit`). It
was not rebuilt: commits since then touched the shared mem-ctrl common-ip
blocks, and a peer had uncommitted edits in flight in `gabbro_core.sv` and
common-ip. A rebuild would have taken in work that was not yet done. The A/B
compares basalt and the bypass on the same gabbro, so the rows stand.

- `make smoke`: exit code 0. The k7ddrphy levelled at cdly 15, with 256
  transactions and 0 mismatched beats. `basalt_regs` (16 registers) and
  `write_read` (CRC equal) passed.
- `run_basalt_ab.py` with the default regions, depths and ID modes, reusing
  the smoke's leveling: exit code 0, 30/30 rows pass, 150 read passes,
  0 mismatched or stray beats, 0 UNEXPECTED, `VICT_ERR` 0.
  - The tally bins equal the counters except `RD_MISS` / `MSHR_FULL` in
    `256k_d16_counter` and `1m_d16_counter`, the only rows with drop
    reports (2 each), as on rig (b).
- rd2 cycles, bypass over basalt:
  - region fits (16k-128k): 1.65x at depth 1 (11.0 vs 24.7 cycles
    latency); 1.10-1.12x at depth 4; 1.00-1.01x at depth 16; fixed ID
    1.89x at depth 4 and 16;
  - over capacity (256k, 1m): 0.72-0.74x; 0.94x at depth 16 with counter
    IDs; 0.68x with a fixed ID.
  - Writes through basalt are 0.73-0.78x when the region fits at depth 4
    and 16, and 0.43-0.55x over capacity.
- Against rig (b): the counter-ID rows and every write ratio agree within a
  few percent. The fixed-ID rows flip (rig (b) 0.55-0.64x, here 1.89x). The
  cause is gabbro's bypass, which serves one ID's reads at 103-190 cycles
  each where granite pipelines them. That is a gabbro characteristic seen as
  the baseline, not a basalt change; it is not filed against mem-ctrl here.
- Found: the book's `make run-basalt_ab RUN_ARGS=...` line was wrong. The
  shared `run-*` rule forwards no `RUN_ARGS`. The book and README now run
  the script directly.

Results: `build-gabbro/results/basalt_ab_board_2026-12-06_20261206_185252.json`
and `build-gabbro/results/board_2026-12-06/` (csv/, smoke.log, ab.log,
leveling, bitstream). The book (0.1, regenerated) has them in Chapter 4.

Still open in this task: the larger-cache builds (CACHE_KB / WAYS /
MSHR_COUNT above the PRD default) and A/B regions sized against them.

## Perf pass (2026-12-06, evening)

The Micro Architect asked for more bitstreams to tighten the design by
finding and fixing minor perf issues. Every build came from a clean worktree
of 8dc8f841e with only the cache-ip changes. The mem-ctrl area had
uncommitted edits in flight in `mc_bank_head_records.sv` that broke lint;
the clean worktrees kept them out.

- **Geometry is now a build knob.** `granite_ext_client` takes
  `BASALT_CACHE_KB` / `_WAYS` / `_MSHR_COUNT` / `_VICTIM_DEPTH`, defaulting
  to the PRD geometry, so rig (b) is unchanged. `gabbro_ext_client` takes
  them as defines, set by `create_project.tcl` and lint from the make
  variables. The client's new `GEOM` register (0x40) reports them, and
  `run_basalt_ab.py` records them in the result file. This is also the
  plumbing the larger-cache builds below need.
- **basalt copy-start trim** (`basalt_ctrl`): a write's `go` is set at its
  verdict when no dirty victim and no fence hold the copy. Every copying
  write is one cycle shorter (latency probe updated; MAS 2.6, 3.1 and 5
  updated). basalt func 33/33, exit 0. Formal, the whole suite on the
  regenerated flat netlist: init, all ten prove tasks, cover (24/24),
  prove_cold and prove_cold_exokay PASS. cover_cold reached all 24 covers
  (deepest `cp_long_pass_hold`, step 52) before the 1 h box stopped it on
  the way to depth 64. Analysis of the remaining write bound: basalt ISSUE-006 (open).
- **Board, four bitstreams, 30/30 rows each, 0 failed rows**
  (`build-gabbro/results/perf_2026-12-06/`):
  - baseline (victim 2) = the first run's cycles;
  - victim 4: over-capacity writes -13..-19%, victim-full stalls nearly
    gone, +97 LUTs;
  - trim + victim 4: fit writes 2,832 to 2,704 (-4.5%);
  - trim + victim 4 + MSHR 16: only the two over-capacity d16 counter read
    rows (-6%, to the bypass) for +4,350 LUTs, so not adopted;
  - victim 8 fails basalt's elaboration check (1 to 4).
- **Adopted for this rig:** the trim and victim 4. `gabbro_ext_client`'s
  default is now 4, so the sim gate builds what the board runs. Timing over
  three placements: AltSpreadLogic_high +0.910, Explore +0.565,
  ExtraNetDelay_high +0.946 ns (0.2 ns budget, 0 failing). Both rigs' sim
  gates passed with exit 0 and no reruns (rig (b)'s and the Genesys2 gate on
  the plumbing).
- An infrastructure trap, not a design result: a fresh worktree lacks
  scoria's generated `k7ddrphy_csr_map.txt`, which the host's leveling
  reads. `init` then fails at once and every read after it is wrong. Copy
  the generated directories into the worktree before a board run.

Open from this pass: basalt ISSUE-006 (third write slot or slot-at-WLAST to
reach 8 cycles a line), and whether the PRD default victim depth should move
to 4 (the Micro Architect's call).

## Larger caches (2026-12-18, Micro Architect: 512 KB / 16 ways and 256 KB / 8 ways)

Results: `build-gabbro/results/geom_2026-12-18/README.txt`. No RTL change;
the bitstreams were built at 6cdb4d8d3. Each build sets BASALT_CACHE_KB and
BASALT_WAYS; the rest is t5v8 (MSHR 8, victim 8, 3 write slots, SPEC_EN 1).

- **Sim first**, FULL from clean, 0 reruns:
  - basalt component suite: 444 passed (32 new cells at 256/8 and 512/16 in
    `test_basalt_top` and `test_basalt_parity`);
  - Genesys2 rig cosim: 9 passed, including the new
    `test_basalt_gabbro_geom` cells, built with the bitstreams' defines.
- **Timing and cost**, with the clock uncertainty included:

  | Build | WNS / WHS (ns) | basalt LUT / FF | BRAM tiles (of 445) |
  |---|---|---|---|
  | 128 KB / 8 (baseline) | +0.705 / +0.040 | 9,996 / 6,348 | 76 |
  | 256 KB / 8 | +0.821 / +0.047 | 10,342 / 6,621 | 140 |
  | 512 KB / 16 | +0.652 / +0.038 | 11,562 / 6,813 | 272 |

  The 512 KB worst path is the lookup line to the LRU rank LUTRAM (10
  levels, 88% route).
- **Board**, one session: base, 256, 512, base again. Each run covered 42
  rows: regions 16k to 2m (512k and 2m newly accepted by `run_basalt_ab.py`),
  depths 1/4/16, both ID modes. All passed, with 0 failed rows and 0
  mismatched beats. base and base2 are cycle-identical on every pass basalt
  serves alone. Passes that reach DRAM move by up to 0.27% (the refresh
  phase).
- **What the larger caches do:**
  - A fitting region gives the same basalt / bypass ratio at every
    geometry: 0.61 at depth 1, about 0.90 at depth 4, 1.00 at depth 16,
    0.53 with a fixed ID. Each larger cache moves the next region into that
    regime: 256k at 256 KB, 512k at 512 KB.
  - Over capacity, rd2 is unchanged across geometries (1.22 / 1.23 / 1.05).
  - Over capacity, the whole sequence gets a few percent worse with a
    larger cache (1m d4: 1.16 / 1.18 / 1.21), all of it in rd1. The write
    pass leaves a cache-full of dirty lines, and rd1 writes them back
    between its fills (TASK-007's interleaved write-back cost, about 3.7
    cycles each).

Every scope item of this task is now done: the rig, the larger-cache
builds, and A/B regions sized against them. The open question from the
12-06 perf pass, whether the PRD default victim depth should move to 4, is
settled by the 12-06 ruling that sizing knobs are ranges in the PRD (the
value lives in the build; the rig builds victim 8).

## Closed (2026-12-18)

Closed by the Micro Architect. The rig (basalt at gabbro's EXT_AXI
insertion point on the Genesys2, with a bypass build for the A/B), the
larger-cache builds (256 KB / 8 ways and 512 KB / 16 ways, both closing
100 MHz) and A/B regions sized to them are done and board-passed
(be3c2fd2d). Results are in
`projects/fpga-systems/Genesys2/cache-ip/basalt/build-gabbro/results/geom_2026-12-18/`.
