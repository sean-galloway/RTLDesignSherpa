# granite product configuration

The chosen configuration for the granite SKU (DDR2/LPDDR2, v2) — the single
source of truth for "what makes this SKU this SKU". Structural choices live
in `rtl/includes/granite_pkg.sv`; this file records the reasoning and the
values still open. Per common_has ch5.2 a product is a configuration of the
common stack, not a new RTL tree — the plane selection itself is
`rtl/filelists/top/granite.f`.

Status (2026-12-20): built and board-run on the Nexys A7 at 75 MHz (tag
`sku75celltune`: 285 characterization cells, 0 mismatched, WNS +0.536 ns).
The storage-plane is the per-bank FIFO store (`mc_store_bank_fifo`, which wraps
`mc_bank_fifo_store`), the refresh option set is reduced, and
`rtl/top/granite_core.sv` composes the planes. From 2026-12-15 to
2026-12-18 the storage was the record store (the record CAMs, today's `mc_store_cam`;
memory-controllers MC-045); the Micro Architect reverted that on
2026-12-18. Since 2026-12-27 (memory-controllers MC-062) granite builds the single axi4-plane every controller builds, with the read return ring; the board pass on that build is tag `sku75axi1` (285 cells, 0 mismatched, WNS +0.818 ns). The end-of-updates formal pass has not been run. Rows marked TBD
are still open.

## Plane selection

| Common plane | granite configuration |
|---|---|
| `mc_axi4_plane` | The single axi4-plane (the same module in every controller): record intakes (`mc_rec_wr_intake`, `mc_rec_rd_intake`, one record per page chunk of an AW / AR), the write padder (`mc_rec_wr_pad`), and the AR-order return ring (`RD_RETURN_RING = 1`, `mc_rd_return_ring`, with `RD_RET_BYPASS` and `RD_RET_FALLTHRU` 1). No aggregation CAM (`AGG_DEPTH = 0`), no narrow pack on the FPGA SKU (`NARROW_EN = 0`). The plane builds no snarf, no combining and no shared address mapper: `HAS_SNARF`, `STORE_MERGE_EN` and `SHARED_ADDR_MAP` must be 0 (elaboration error otherwise). The core runs at its natural width (`DRAM_BEAT_WIDTH x DFI_RATE`); `granite_top_geared` converts to a free host width. |
| `mc_store_bank_fifo` | **The per-bank FIFO storage-plane** (`STORE_BACKEND = 1`, the only backend built): two record expanders (one queue entry per DRAM burst) in front of `mc_bank_fifo_store`. One queue per bank per direction (`STORE_QUEUES = 0`; N > 0 builds the budget form, `NUM_QUEUES` tag-bound queues). `NUM_ENTRIES = GRANITE_SEAM_N = 16` slots per direction (8 until 2026-11-16, memory-controllers MC-015 / MC-017), bank queues pool-deep (`BANK_FIFO_DEPTH = 0`), `BANK_CAP_MIXED = 6`, the pool age built (`HAS_AGE = 1`, memory-controllers MC-058), `HEAD2_EN = 1`, `HEAD_BYPASS = 1`, `AR_DIRECT = 1`, `POP_REG = 0`, no combining (`MERGE_EN` tied 0). Each bank exposes its head and head2 records, with a stored same-row-behind bit; only those two issue (the Micro Architect's "option A", 2026-12-18: never a record store or CAM for granite). |
| `mc_xddr2_entry_store` + `mc_bank_head_records` | **Archived** (2026-12-27). It was the `STORE_BACKEND = 0` A/B build, the in-order N-deep entry store with the N x N age matrix; `STORE_BACKEND = 0` is now an elaboration error, and 2 / 3 (the archived `mc_dir_fifo_store` / `mc_tagq_fifo_store`) build backend 1. |
| `mc_init_plane` | JEDEC init sequencing, mode-register shadow + CL/CWL/BL decode, DFI PHY init handshake, `init_state_o` telemetry. Common to both xDDR2 rocks; identical instantiation in pumice. |
| `mc_scheduler_plane` | BANK_PICK core (`SCHED_CORE = MC_SCHED_BANK_PICK`; the FIFO store refuses any other) with direction ownership (`DIR_OWNS_ROWS = 1`, `DIR_HOLD_IDLE = 8`), the read-priority direction register (`HAS_RD_PRIO = 1`), the close-page sibling hold (`BANK_AP_SIBLING_HOLD = GRANITE_AP_SIBLING_HOLD = 1`, since 2026-12-19), close-on-drain, the fast read release with the span re-arm, and the row lane (`DUAL_ISSUE = 1`); no record lock, streak cap or adaptive read / write switch since the revert. External-init mode (`HAS_INIT_SEQUENCER=0`, `HAS_MODE_REGISTER=0`): init commands arrive from `mc_init_plane` through the external-init port. Common v2 children: `mc_xddr2_refresh_ctrl` (reduced option set), `mc_page_policy`. Command history checker omitted in this SKU. |
| `mc_training_plane` | Shell composing the common LPDDR2 clients: `mc_lpddr2_zq_ctrl`, `mc_lpddr2_dq_cal`. DDR2 has no ZQ/DQ-cal maintenance requirement. |
| `mc_store_cam` | **Absent** — the CAM storage-plane is pumice's, scoria's and andesite's; granite's storage-plane is `mc_store_bank_fifo` above. From 2026-12-15 to 2026-12-18 granite ran on the record store (memory-controllers MC-045); the Micro Architect reverted that on 2026-12-18 and the record store stays on pumice. The former `mc_storage_plane` is archived; no controller builds it. |
| `mc_ras_plane` | **Absent** — true bypass: no transform pair instantiated, no scrub; only the reserved CSR decode. Omission, not a parameter. |
| `mc_dfi_2p1_plane` | Full — command / write / read pipelines + aclk↔dfi_clk CDC, encoding via `mc_xddr2_cmd_formatter`. |

Never-omitted check (ch5.2): store present (the per-bank FIFO store,
`NUM_ENTRIES` = 16 slots per direction), write-data staging present (the
store's write-beat block RAM, one slot per entry, never zero), aclk↔dfi_clk
CDC present (in the DFI plane), maintenance request/grant present (training
plane). A product that cannot refresh correctly is not a smaller product, it
is a broken one.

The v2 generation needs no bank groups, no FGR, no DBI, no CA parity — none
appear in this SKU.

## Refresh option set

Granite configures `mc_xddr2_refresh_ctrl` with the reduced option set:

| Option | granite value | note |
|---|---|---|
| `HAS_POSTPONE`     | 0 | Busy-side postpone credit disabled; strict tREFI. |
| `HAS_PULLIN`       | 0 | Idle pull-ahead credit disabled. |
| `HAS_REFPB`        | 0 | REFab only; per-bank refresh disabled. |
| `HAS_DRAIN_BURST`  | 0 | Drain-burst / streak counter disabled. |

Pumice (research reference) keeps all options at their default 1.

## Parameters / knobs

**Pool depth** (`NUM_ENTRIES`, default `GRANITE_SEAM_N` = 16; board builds
override with `GRANITE_NUM_ENTRIES`): the per-bank FIFO store's slots per
direction, with `BANK_FIFO_DEPTH` 0 following it. Measured at 75 MHz on the Nexys A7, 2026-12-01: depth 8 saves 931 LUT / 673 FF
(controller 7,206 -> 6,275, 13 %; the queue store is all of it) and gains
0.2 ns of slack, for about 3-4 % on the broad `every` sweep, 4 % on writes
from four or more threads, 9-13 % on the window mixes and up to 40 % on
close-page bank-interleaved column walks; single streams and half-burst
traffic are unchanged. Every cell:
`fpga-systems/NexysA7/mem-ctrl-ip-ddr2/ddr2-characterization/char_results/granite_depth8_vs16_2026-12-01.md`.

Committed in `granite_pkg.sv`: the depths `GRANITE_SEAM_N` (16),
`GRANITE_ENTRY_STORE_DEPTH` (8), `GRANITE_WR_DATA_BUF_WORDS` (16) and
`GRANITE_DIR_BATCH_MAX` (255); the store, release and AXI knobs
(`GRANITE_STORE_HEAD_BYPASS`, `GRANITE_STORE_AR_DIRECT`,
`GRANITE_STORE_POP_REG`, `GRANITE_FAST_RD_RELEASE`,
`GRANITE_FAST_REARM_SPAN`, `GRANITE_RD_RET_BYPASS`,
`GRANITE_RD_RET_FALLTHRU`, `GRANITE_DFI_CMD_FALLTHRU`,
`GRANITE_RD_AR_STAGE_REG`, `GRANITE_RD_MERGE_MARK_REG`; the last two and `GRANITE_ENTRY_STORE_DEPTH` were knobs of the archived per-burst plane and entry store, and `granite_core` no longer reads them); the scheduler
knobs (`GRANITE_SCHED_DIR_OWNS_ROWS`, `GRANITE_SCHED_DIR_HOLD_IDLE`,
`GRANITE_SCHED_RD_PRIO`, `GRANITE_AP_SIBLING_HOLD`); and the clock plan
`GRANITE_ACLK_MHZ` (75) / `GRANITE_DFI_MHZ` (300), recorded values that the
RTL does not read. `GRANITE_WR_DATA_BUF_WORDS` reaches the FIFO store's
port-compatibility parameter only; the store does not use it.

**Direction register.** `SCHED_POLICY.dir_mode` resets to 0 (symmetric) and
`SCHED_DIR_RP` to 512 / 128, read only in read-priority mode: the Micro
Architect's 2026-11-24 rule that a reset is the most generic setting. The
characterization host programs each cell's best setting from
`projects/fpga-systems/NexysA7/mem-ctrl-ip-ddr2/build-perf/host/cell_tuning.py`
(granite only, 14 table entries, 2026-12-20); `TEST_CELL_TUNE=0` runs every
cell at the power-on value.
**Every timer CSR is an mc_clk cycle count derived from the
frequency plan — a frequency change invalidates the whole set** (common HAS
frequency warning). Granite A7 plan: 75 MHz sys / 300 MT/s DDR2-300, with
`GRANITE_SYS_66` selectable at build time for the 66.67 MHz / DDR2-266 fallback.

Still open: ODT behavior (v2 boards wire it statically).

## CSR baseline

`regs/granite_csr.rdl` — derived address-for-address from `pumice_csr.rdl`
(Micro Architect ruling: one CSR base for the family; absent features stay RESERVED
at their addresses, never deleted). Telemetry/stats instrumentation and the
refresh advanced options (postpone/pull-in/REFpb) are reserved; knobs that
are granite parameters (`wr_batch_max`, `gear_ratio`) are read-only at the
`granite_pkg` values. The scheduler CSRs are `SCHED_POLICY`, `SCHED_WR_WM`
and `SCHED_DIR_RP`; `SCHED_DIR_ADAPT`, `SCHED_DIR_STARVE` and
`SCHED_FAIR_CFG` (added with MC-045) were removed in the 2026-12-18 revert
and stay on pumice. Generated artifacts (regblock + docs + regmap, 76
registers / 199 fields counting reserved fields, 2026-12-20) live in
`regs/generated/`.

## Board

Nexys A7 (DDR2), board
target: `projects/fpga-systems/NexysA7/mem-ctrl-ip-ddr2/targets/granite/`.
75 MHz system clock, DDR2 at 300 MT/s. Routed controller at 75 MHz: 7,982
LUT / 5,715 FF (the FIFO store before the sibling hold was 7,947 / 5,715);
at 100 MHz 8,275 LUT / 5,716 FF, WNS +0.023 ns (clean on the board, but
marginal: not closure). Board results and the comparison with pumice and
LiteDRAM:
`projects/fpga-systems/NexysA7/mem-ctrl-ip-ddr2/ddr2-characterization/char_results/compare_three_way_2026-12-22.md`.
