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

# Open Questions

This chapter collects what the book could not settle: decisions not yet
made, things not verified, and places where a document and the RTL
disagree. Each entry names where the question lives. Nothing here is a
proposal.

## Decisions not yet made

| Question | State | Where |
|---|---|---|
| Is the aggregation CAM part of the class at its default? | Deferred 2026-12-15. With BL8 and depth 4 it missed 75 MHz; depth 8 did not place | memory-controllers MC-044 |
| Should the streak cap's reset value be set from a board measurement? | Built; reset values ruled (pumice on, 32; scoria on, 16) | memory-controllers MC-037 (open) |
| Why are four scoria board cells slower on the record store? | Open for four cells. 33 cells fell on the build of 2026-12-27; with three `SCHED_KNOBS` resets set to pumice's values (2026-12-28) 29 recovered and the mean total over 189 cells went 2,934.7 to 3,571.9 MB/s. The four multi-generator `col_major_bl8` cells under `defaults` and `open_page` stay below the old build (1,662.9 to 1,423.7 MB/s on `concurrent/open_page/col_major_bl8`, read latency 169.8 to 513.0 cycles) | Chapter 9; scoria MAS, chapter "Area, Timing and Board Results" (`docs/scoria_mas/ch10_area_timing/01_area_timing.md`) |
| DDR4 bank groups on BANK_PICK | Needs a ruling. andesite spaces every command pair at the same-group value (legal, slower than DDR4 allows; cost not measured), and the record intakes drop the bank-group address bits, so addresses that differ only there alias | memory-controllers ISSUE-030 (open); Chapter 10 |
| scoria's `bank_rd_prio` reset value | To rule. pumice builds read priority at 1; scoria resets it to 0. On the board it raises four multi-generator column-major cells and lowers three mixed cells. The other three knob resets were set to pumice's values on 2026-12-28 | memory-controllers MC-060, ISSUE-031; Chapter 9 |
| scoria's `REC_FAIR_AGE` | To rule. At 2048 the streak cap acts only on a record that has waited 2048 cycles; scoria's top does not expose the parameter, and its adaptive direction switch runs on constants with no register | memory-controllers MC-060; Chapter 9 |
| Narrow transfers on scoria | Lost on 2026-12-27: the narrow pack needs the return ring, and the record store uses the FIFO. No item restores them | memory-controllers MC-060; Chapters 7 and 9 |
| Should the board suite gain read-write-mix and eviction cells? | The model puts pumice ahead of the product there; the board suite under-samples them | memory-controllers MC-053 |
| Bank hashing on DDR3 and DDR4 | Open | memory-controllers MC-030 |
| Rank through the record store | Every request maps to rank 0 today | memory-controllers MC-050 (open) |

: Table 13.1: Decisions not yet made

## Known costs of the class ideas, not yet removed

- **The same-id gate on a single-id host.** On the bank-interleaved
  column-major chain the row-change hop is one cycle longer than on the
  per-entry arbiter it replaced (3.35 % slow hops against 1.39 %);
  recorded as an open item in `common-ip/docs/mc_record_store.md`
  section 6.
- **Read latency.** The comparison document reports pumice's estimated
  read latency above the product's on streaming cells and calls its
  explanation unmeasured (`compare_three_way_2026-12-22.md:649-658`).
- **Area.** The record store is 19,085 of pumice's 26,836 LUT
  (Chapter 8). The class is allowed the area; no item asks for less.
- **The interleaved map.** With `bank_lsb` at its minimum a record is one
  burst and the store is back to holding bursts (Chapter 4).

## Not verified in this book

- **pumice in the documented tree on a board.** The last pumice board pass
  is of commit 1dd9527ec (2026-12-21). Three shared files pumice builds
  changed after it, up to commit ae51a748f; whether pumice's logic is
  unchanged by those edits was not established. The fixes of 2026-12-27
  then changed pumice's core and top, both record CAMs, the scheduler
  plane and the training plane, and the single axi4-plane of the same
  date replaced pumice's `mc_axi4_rec_plane` with `mc_axi4_plane` and
  `mc_store_cam`. No build, board run or formal run has been made with
  either.
- **Regressions on the documented tree.** The pumice top suite, the
  common-ip fub and macro suites, the scoria top and macro suites and
  the andesite top and macro suites have passing runs of 2026-12-27. The
  scoria fub suite has 3 failing soak cells, of two blocks scoria no
  longer builds, not root-caused; the andesite fub suite was not run
  (Table 12.2).
- **scoria and andesite in the model.** Neither move was run in
  Ramulator2 (memory-controllers MC-060).
- **scoria as it stands.** Board-proven on the documented tree, with the
  33 slower cells above. An open bug (scoria BUG-004, 2026-12-22)
  records failing soak cells. No 80 MHz build and no formal run of this
  tree.
- **andesite.** Simulated only: 6 top cells exercise the record
  configuration, the macro scheduler test still runs `REC_STORE` 0, and
  no test covers the bank-group pin or the two DDR4 spacings
  (ISSUE-030). No board exists for DDR4.
- **The restart quiesce on gabbro.** scoria's fix for BUG-022 is not in
  gabbro, which has the same counters; whether gabbro fails was not
  established.
- **LPDDR2, LPDDR3, LPDDR4 on any board.** None has run. LPDDR2 is
  simulated only, and LPDDR work starts once there is a board for it
  (ruling of 2026-12-27; Chapters 8 to 10).
- **LPDDR3 at the top level in simulation.** No test was found.
- **ODT on the DDR2 board.** The DDR2 command formatter drives ODT 0; how
  the board terminates was not established from the tree.

## Open verification items

| Item | What |
|---|---|
| memory-controllers ISSUE-016 | A record-pick formal task does not reach depth 20 in its time box |
| memory-controllers ISSUE-015 | A restart property of the pick core fails at its base case, for the restart-quiesce option: pumice does not build it; scoria builds it (`scoria_core.sv:154`) with its runtime enable reset off |
| memory-controllers BUG-022 | Restart quiesce could drop RESET# while a quiesce PRE was still in the command release line. Found by scoria's `restart_quiesce` cell on the BANK_PICK core; fixed in scoria (`scoria_core.sv:947-973`). gabbro is suspected and not confirmed |
| memory-controllers MC-060, steps 2 and 3 | One common-ip test and four `formal/mc_common/` directories still compile the archived per-burst CAM store; two scoria fub tests still test the chopper and the splitter |
| memory-controllers ISSUE-021 | `mc_bank_head_records` exceeds a formal front-end unroll limit |
| memory-controllers ISSUE-028 | The pick core's speculation chain can starve the fresh pick |
| memory-controllers ISSUE-019 | Board results swing between runs of one bitstream |
| memory-controllers BUG-008 | The DDR3 training plane ties the ZQ demand to 0 |
| scoria BUG-004 | Random soak cells fail on every seed |
| scoria TASK-006 | Two scoria formal proofs are weak |

: Table 13.2: Open verification items that touch the class (`vault/tracking/projects/components/mem-ctrl-ip/`)

## Where documents and the RTL disagree

The book follows the RTL in every case below.

| Document or comment | Says | The RTL of the documented tree |
|---|---|---|
| `mc_rec_wr_cam.sv` header (and the header of the archived `mc_axi4_rec_plane.sv`) | granite is on the record store | granite returned to its FIFO store on 2026-12-18; the customers are pumice, scoria and andesite (`common-ip/rtl/macro/mc_store_cam.sv:8`) |
| `mc_rec_rd_cam.sv` and `mc_rec_wr_cam.sv` headers (lines 15-16) | The archived per-burst CAMs are what "only scoria still builds" | No controller builds them since 2026-12-27; scoria and andesite build the record CAMs (`scoria_core.sv:791`, `andesite_core.sv:592`) |
| `mc_row_lane.sv` header (line 9) | The per-entry core is pumice's and `mc_cmd_arb_bank` is granite's | pumice, scoria and andesite build `mc_cmd_arb_bank`; the per-entry core is retired for pumice (`pumice_core.sv:95-99`) and cannot be built by scoria (`scoria_core.sv:486-487`) |
| memory-controllers ISSUE-015 | gabbro is the only build with the restart-quiesce option | scoria builds it by default too (`scoria_core.sv:154`) |
| `pumice_core.sv` comment at the `DUAL_ISSUE` parameter | The row lane's register enable resets off | It resets on (`pumice_csr.rdl:722-725`; `pumice_top.sv` says since 2026-12-17) |
| Family doctrine 3 | The register port is APB | The member tops present the PeakRDL register interface (`s_cpuif_*`) |
| scoria HAS 0.13 and scoria `README.md` | The default pick core is the per-entry FR-FCFS core | `SCHED_CORE` must be BANK_PICK; any other value stops elaboration (`scoria_core.sv:139`, `:486-487`) |
| scoria `PRD.md` | "26 FUBs", "no bitstream; 100 MHz timing open" | scoria has no FUBs of its own; three bitstreams are tracked and 100 MHz closed on 2026-12-06 and again, on the record store, on 2026-12-27 |
| scoria board `README.md` | "no silicon run yet", an 80 MHz build | Board results at 80 and 100 MHz are in `results/` |
| Family `README.md` status table | scoria "not board-validated"; andesite "Planned; structure only" | scoria ran on the Genesys 2; andesite has a core and tests. The class table of the same file says "andesite (DDR4, out of scope)" (`README.md:70`) |
| andesite `README.md` | "No HAS, no RTL" | A core, two macros and 17 FUB files exist |
| andesite HAS 0.7 | Plans `andesite_top`, `andesite_top_geared`, `andesite_axi4_plane`, `andesite_dfi_plane`; "248 DV tests green" | None of the four exists; the core uses the common planes; the suites that ran on 2026-12-27 are top (6 passed) and macro (18 passed) |
| `common-ip/docs/03_dfi_boundary_lineage.md`, `04_jedec_generation_deltas.md` | Named as the family sources for the generation differences | Both are stubs with no tables; Chapters 8 to 10 were built from the RTL |
| `scoria_top_geared.sv:95` comment at `RD_RET_DEPTH` | The return is the ring | On the record store it is the FIFO |
| The pumice board top's comment at `RD_RET_DEPTH` | The return is the ring | On the record store it is the FIFO |

: Table 13.3: Disagreements found between documents and the RTL
