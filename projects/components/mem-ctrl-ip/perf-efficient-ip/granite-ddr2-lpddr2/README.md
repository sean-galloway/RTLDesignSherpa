<!-- RTL Design Sherpa Documentation Header -->
<table>
<tr>
<td width="80">
  <a href="https://github.com/sean-galloway/RTLDesignSherpa">
    <img src="https://raw.githubusercontent.com/sean-galloway/RTLDesignSherpa/main/docs/logos/Logo_200px.png" alt="RTL Design Sherpa" width="70">
  </a>
</td>
<td>
  <strong>RTL Design Sherpa</strong> · <em>Learning Hardware Design Through Practice</em><br>
  <sub>
    <a href="https://github.com/sean-galloway/RTLDesignSherpa">GitHub</a> ·
    <a href="https://github.com/sean-galloway/RTLDesignSherpa/blob/main/docs/DOCUMENTATION_INDEX.md">Documentation Index</a> ·
    <a href="https://github.com/sean-galloway/RTLDesignSherpa/blob/main/LICENSE">MIT License</a>
  </sub>
</td>
</tr>
</table>

---

<!-- End Header -->

# granite — DDR2 / LPDDR2 product (v2)

The v2 product SKU. It was planned as the family's **bypass-validation
testbed** (the cheapest full proof that the common core runs with its
optional planes at minimum and absent); of that plan it keeps the absent
storage and RAS planes, and it builds the per-bank FIFO store at 16 entries
per direction rather than a one-entry seam
([common_has ch5.2](../../common-ip/docs/common_has/ch05_lineup/02_products_and_research.md)).

| | |
|---|---|
| Generation | v2 (DDR2 / LPDDR2, one engine + swappable encoder) |
| DFI plane | `mc_dfi_2p1_plane` |
| Source rock | [`pumice-ddr2-lpddr2`](../../research-ip/pumice-ddr2-lpddr2/) — board-validated (Nexys A7 DDR2) |
| Board target | Nexys A7 (DDR2), 75 MHz system clock: `projects/fpga-systems/NexysA7/mem-ctrl-ip-ddr2/targets/granite/` |
| Status | Built and board-run (2026-12-20: tag `sku75celltune`, 285 cells, 0 mismatched, WNS +0.536 ns; 7,982 LUT / 5,715 FF routed). Formal end-of-updates pass not yet run |

## Configuration intent (ch5.2 defaults for v2)

- **Back on the per-bank FIFO store** (2026-12-18). From 2026-12-15 to
  2026-12-18 granite ran on the record store (memory-controllers MC-045);
  the Micro Architect reverted that ("option A": the bank queues hold the
  records, each bank exposes head and head2 with a stored same-row-behind
  bit, and only those two issue; never a record store or CAM for granite),
  and the record store stays on pumice. The shared fixes made in those days
  are kept, and BUG-010 (AXI starts not aligned to a DRAM burst) is fixed in
  this path: the burst chopper realigns after the first sub-command and the
  intakes carry a skip beat count. `GRANITE_DIR_BATCH_MAX` is 255 again, and
  the `SCHED_DIR_ADAPT`, `SCHED_DIR_STARVE` and `SCHED_FAIR_CFG` CSRs are
  gone from granite (pumice keeps them).
- **Close-page sibling hold** (2026-12-19, e6eec497f,
  `GRANITE_AP_SIBLING_HOLD = 1`): a close-page auto-precharge is withheld
  while the bank queue's head2 is on the same row, or the other direction's
  head hits it, as pumice's `BP_AP_SIBLING_HOLD`. It costs 35 LUT and no
  FF, and took the board's close_page geomean against pumice from 0.340 to
  1.000 and bank_interleave from 0.774 to 0.958.
- **Direction register at its generic reset** (2026-12-20, d553caf7a):
  `SCHED_POLICY.dir_mode` and `SCHED_DIR_RP` reset to the symmetric mode
  (the Micro Architect's 2026-11-24 rule: reset is the most generic
  setting). The characterization host programs each cell's best setting
  from `build-perf/host/cell_tuning.py` (granite only, 14 entries);
  `TEST_CELL_TUNE=0` runs every cell at the power-on value.
- **No storage plane: the per-bank FIFO store** — 16 slots per direction
  (`GRANITE_SEAM_N`, 8 until 2026-11-16) on the
  per-bank FIFO store (`mc_bank_fifo_store`, `STORE_BACKEND=1`, the default
  since 2026-10-23): bank queues pool-deep, head records read off the
  queue fronts, no age matrix; a read entering an empty bank queue is that
  bank's head record a cycle sooner (`HEAD_BYPASS`), and an AR that finds
  the AR hold empty is placed in its bank queue in the push cycle
  (`AR_DIRECT`); granite sets both since 2026-10-31. The store's
  registered pop (`POP_REG`, a commit / issue pops its bank FIFO a cycle
  late behind a logical queue view) is built and tested but off: across
  four placements it moved the failing paths without a net timing gain.
  The scheduler's pick owns the banks for the direction holding the bus
  (`mc_cmd_arb_bank` `DIR_OWNS_ROWS` 1, `DIR_HOLD_IDLE` 8, since 2026-11-01).
  `STORE_BACKEND=0` keeps the entry store +
  `mc_bank_head_records` for A/B. Storage "off" shrinks toward one, never
  to zero. `HAS_LPDDR2=0` compiles the LPDDR2 training plane out of a
  DDR2-only build; `FIXED_TIMINGS=1` replaces the TIMINGS CSRs with the
  `T_*` constants (one-part product). Measured in the mem-ctrl recovery
  Phase 3 report, section 5.10.
- **RAS plane absent** — true bypass: no transform pair instantiated, no
  scrub; only the reserved CSR decode.
- **Ocelus observability optional** — `HAS_MON` (default 0) builds
  `mc_ocelus_plane`: lite monitors on the AXI port, `mc_monlite` on the
  controller's internal errors and debug state, one AXI-Lite master
  (`m_axil_mon_*`, `mon_irq_o`) writing packets to an error window and a
  trace window. Programmed through the `MON_*` CSRs at `0x200`, the same
  block as pumice's; every source resets off. Common MAS chapter 11.
- **Write-data staging** — the FIFO store keeps each slot's write beats in
  one block RAM, one slot per entry (16 per direction); it shrinks with
  the pool, never to zero.
- **Never omitted** — entry store, write-data staging, aclk↔dfi_clk CDC,
  maintenance request/grant path.

The v2 generation needs no bank groups, no FGR, no DBI, no CA parity —
none appear in this SKU.

## Contents

- [`config/product_config.md`](config/product_config.md) — the chosen
  configuration (plane selection, reasoning, open values).
- [`rtl/includes/granite_pkg.sv`](rtl/includes/granite_pkg.sv) — the SKU
  parameter package (pool depth 16, store, scheduler and AXI knobs,
  recorded clock plan).
- [`rtl/top/granite_core.sv`](rtl/top/granite_core.sv) — the composition
  core: `mc_axi4_plane`, the store (`mc_bank_fifo_store`, or
  `mc_xddr2_entry_store` + `mc_bank_head_records` at `STORE_BACKEND = 0`),
  `mc_init_plane`, `mc_scheduler_plane`, `mc_training_plane`,
  `mc_dfi_2p1_plane`, and optionally `mc_perf_counters` and
  `mc_ocelus_plane`; every block is common-ip RTL.
  [`rtl/top/granite_top_geared.sv`](rtl/top/granite_top_geared.sv) adds
  the CSR block and the AXI width gearing.
- [`rtl/filelists/top/granite.f`](rtl/filelists/top/granite.f) — the
  plane selection as a filelist.
- [`regs/granite_csr.rdl`](regs/granite_csr.rdl) — the CSR block
  (generated into `regs/generated/`).
- `dv/` — the product tests (`dv/tests/top/`).

The product book is short by doctrine: the
[common architecture book](../../common-ip/docs/common_has/common_has_index.md)
+ this configuration + the product's board.
