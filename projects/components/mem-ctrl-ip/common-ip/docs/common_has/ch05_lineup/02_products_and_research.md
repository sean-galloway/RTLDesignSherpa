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

# Products and Research: granite / gabbro / diorite

The family runs two lines off one common core (Ch 1). This chapter names the
product line and states what a product is allowed to leave out: the
"realistic version" of each memory controller, as distinct from the
research controllers that prove the generations out.

## The product names

| Product | Generation | Memory | DFI plane | State |
|---|---|---|---|---|
| **granite** | v2 | DDR2 / LPDDR2 | `mc_dfi_2p1_plane` | built; board: Nexys A7 |
| **gabbro** | v3 | DDR3 | `mc_dfi_3p1_plane` | built; board: Genesys2 |
| **diorite** | v4 | DDR4 / LPDDR4 | `mc_dfi_4p0_plane` | configuration document only, no RTL |

: The product line

gabbro is DDR3 only: it has no memtype port and builds no LPDDR3 path
(scoria, the DDR3 research controller, carries LPDDR3). The naming is
igneous, ordered, and owned here: future generations extend the list
(basalt is reserved informally for the v5/DDR5 generation per the memtype
encoding's 2'b11 code). A product is a configuration of the common stack
(planes selected, knobs set, generation blocks chosen); its own RTL is the
composition core, its package of defaults, its CSR block and its top.

## What a product may leave out, and what it may not

What a product may **never** leave out: the entry store, the write-data
staging, the DFI-boundary FIFOs (`mc_dfi_cdc`, synchronous when the two
clocks are one net), and the maintenance request/grant path (doctrine 2: a
product that cannot refresh correctly is not a smaller product, it is a
broken one).

What the two built products leave out today, from their cores:

| | granite | gabbro |
|---|---|---|
| Host plane and store | `mc_axi4_plane` + the per-bank FIFO store (`mc_bank_fifo_store`, `STORE_BACKEND = 1`), 16 entries per direction (`GRANITE_SEAM_N`); the queues hold the entries, each bank exposes its head and head2 records and only those issue | `mc_axi4_plane` + the per-bank FIFO store (`mc_bank_fifo_store`, `STORE_BACKEND = 1`), 16 entries per direction |
| RAS plane | absent: a true bypass, no transform pair, no scrub | absent |
| Snarf, read / write combining | not built (`HAS_SNARF = 0`, `STORE_MERGE_EN = 0` on the FPGA SKU) | not built (`HAS_SNARF = 0`) |
| Pick core | BANK_PICK only (the FIFO store refuses any other core), direction ownership (`DIR_OWNS_ROWS`, `DIR_HOLD_IDLE` 8), read-priority register, close-page sibling hold (`AP_SIBLING_HOLD`, since 2026-12-19), row lane; no record lock, streak cap or adaptive read / write switch | BANK_PICK only, read-priority register, row lane |
| Refresh | `mc_xddr2_refresh_ctrl` with the reduced option set: no postpone, no pull-in, no per-bank refresh, no drain burst | `mc_xddr3_refresh_ctrl`, outside the scheduler plane |
| Telemetry | no page-policy or stall statistics, no command-history checker; `mc_perf_counters` and the Ocelus plane as build options | `mc_perf_counters` and the Ocelus plane as build options |

: What the built products leave out

The early plan made granite the **bypass-validation testbed**: storage at a
lite configuration (one entry, in order) and the RAS plane absent, as the
cheapest full proof that the common core runs with its optional planes at
minimum. The product did not stay there: granite runs the per-bank FIFO
store at 16 entries per direction, and no family build uses a one-entry
store. From 2026-12-15 to 2026-12-18 granite ran on the record store
(MC-045); the Micro Architect reverted that on 2026-12-18 ("option A": the
bank queues hold records, head and head2 are exposed, only those issue). What remains of
the testbed role is the RAS bypass: no controller instantiates
`mc_ras_plane`, and granite and gabbro are the builds that prove the stack
without it.

## The research line's role

pumice, scoria, andesite keep their jobs: generations land there first,
measured numbers come from there, and a feature's second customer comes from
there. The product line consumes the proven stack; it does not pioneer on
it. When a product needs a feature the research line has not proven (a
product-specific ODT profile, an industrial temperature derate), the feature
lands in the research line first, by doctrine 11's logic even when the
product is the only paying customer, because the research harnesses are
where a number can be produced to explain it.

The record store followed that path: proven on pumice (MC-043, closed
2026-12-15) and carried to granite on the same board (MC-045, closed
2026-12-16). It did not stay on the product: the Micro Architect reverted
granite to the per-bank FIFO store on 2026-12-18, and on 2026-12-20 ruled
that gabbro stays on the FIFO store too (MC-046 not taken). The record
store belongs to the research line: pumice builds it today, and doctrine 11's
exception covers all future research controllers (ruled 2026-12-21). Both
products run the per-bank FIFO store.

## Relationship to the rocks' books

The rock HAS/MAS books record each research controller as it stands, with
deltas against the architecture of this book marked INHERITED / MODIFIED /
NEW. A product's own documentation is short: this book, the chosen
configuration (`perf-efficient-ip/<product>/config/product_config.md`), and the
product's own board integration. Nothing more: a product whose book is long
is a product whose configuration is not yet decided.
