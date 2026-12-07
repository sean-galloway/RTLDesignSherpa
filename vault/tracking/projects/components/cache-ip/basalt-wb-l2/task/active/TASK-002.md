# TASK-002: move basalt's larger-cache FPGA testing to the Genesys2 with the gabbro DDR3 controller

**Priority:** P2
**Status:** active (2026-12-05)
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
