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
| Should the streak cap's reset value be set from a board measurement? | Built; resets on at 32 on pumice and, since 2026-12-28, on scoria (scoria's was 16); andesite drives the same 32 from its settings file | memory-controllers MC-037 (open) |
| Why is the read latency of four scoria multi-generator cells high? | Open, for latency only. In bandwidth the question is settled: on the aligned build of 2026-12-28 no cell is below the old stack of 2026-12-06 (105 of 189 cells up by 2 percent or more, 0 down; mean total 2,557.0 to 3,569.9 MB/s). The four `col_major_bl8` cells of `multigen` and `concurrent` under `defaults` and `open_page` are at 1,741.2 and 1,680.4 MB/s against 1,614.8 to 1,731.4 and 1,554.6 to 1,662.9 on the old stack, and read at 475.3 and 589.0 cycles mean latency against 126.7 to 180.3. Not root-caused | Chapter 9, "After the settings were aligned"; `projects/fpga-systems/Genesys2/mem-ctrl-ip/scoria/results/csv/char_scoria_board_aligned_old_vs_new_2026-12-28.csv` |
| DDR4 bank groups on BANK_PICK | Ruled 2026-12-31: as pumice, no bank-group view. andesite spaces every command pair at the same-group value (legal, slower than DDR4 allows; cost not measured). The aliasing of the bank-group address bits was fixed on 2026-12-29 by folding the group into a flat 16-bank index (BUG-026) | memory-controllers ISSUE-030 (closed); Chapter 10 |
| The three mixed cells that read priority lowers on scoria | The reset value is settled: read priority (`SCHED_POLICY.dir_mode` since memory-controllers MC-063, `SCHED_KNOBS.bank_rd_prio` before) resets to 1 since 2026-12-28, as on pumice, by the class rule of one settings file per member. What stays open is its cost on three `windows` mixed cells against the build of that morning, which reset it to 0: `open_page/mixed_bl8` 4,305.4 to 3,624.5 MB/s, `close_page/mixed_bl8` 4,182.6 to 3,623.4, `defaults/mixed_bl8` 3,756.6 to 3,553.0. All three are above the old stack | memory-controllers MC-060, ISSUE-031; Chapter 9 |
| scoria's `REC_FAIR_AGE` | To rule. At 2048 the streak cap acts only on a record that has waited 2048 cycles; scoria's top does not expose the parameter, and its adaptive direction switch ran on the settings file's constants with no register until MC-063 gave it `SCHED_DIR_ADAPT` and `SCHED_DIR_STARVE` | memory-controllers MC-060; Chapter 9 |
| Narrow transfers on scoria | Lost on 2026-12-27: the narrow pack needs the return ring, and the record store uses the FIFO. No item restores them | memory-controllers MC-060; Chapters 7 and 9 |
| Should the board suite gain read-write-mix and eviction cells? | The model puts pumice ahead of the product there; the board suite under-samples them | memory-controllers MC-053 |
| Bank hashing on DDR3 and DDR4 | Open | memory-controllers MC-030 |
| The DDR4 DFI plane to the level of the 3.1 plane | Open. No row lane and one command per DFI cycle; discards the PHY's init-complete; no lost-beat event or read-busy output; `rd_phase` / `wr_phase` unused. Step 1 (the move of the DDR4 blocks into `common-ip`) is done | memory-controllers MC-066 |
| andesite's ODT is a static window | BUG-031 closed 2026-12-30: `dfi_odt_o` is `PHY_TIMING.odt_static` gated by init done. The window is in the shared plane (ruled and moved 2026-12-30); open: it is not per-command and its CDC form is unchanged | memory-controllers BUG-031 |
| andesite's tINIT3 wait | Closed 2026-12-30: 2 x `INIT_TIMING0.t_init_wait` in 17-bit counters (500 us at the reset). Open: `INIT_TIMING1.t_rfc_wait` has no effect on andesite | memory-controllers BUG-032 |
| Clock crossings in the DDR4 tops | Open. Signals cross from the controller clock to the DFI clock without a synchronizer or a constraint (CKE on one flop); the training plane feeds a case-mux into a synchronizer; no CDC tool was run | memory-controllers ISSUE-035, ISSUE-036 |
| andesite's fub suite | 15 standing failures (142 passed), so the suite cannot vouch for andesite's own blocks | memory-controllers ISSUE-037 |
| `andesite_top_geared` | Linted, never simulated | the 2026-12-29 DDR4 review (the tracker file named ISSUE-041 is a scoria item) |
| CA-training timeout status | `cmd_req_o` is dropped on a timeout (BUG-033, closed); the status is last-result, cleared when a sweep starts (ruled 2026-12-30); the read-leveling status stays sticky | memory-controllers BUG-033 |
| LPDDR4 | Does not initialise on andesite or diorite; waits for a board | ruling of 2026-12-27 |
| Settings are tuned per technology | Ruling of the Micro Architect, 2026-12-29: "my view on the settings is a moving target ... Now we know some settings will need to be updated for different technologies." A setting starts at the class reference's value (pumice for this class) and drifts, with its reason stated in the file; andesite's row lane is such a drift. Not measured on DDR4 | memory-controllers MC-065 |
| Review before further andesite and diorite work | Ruling of the Micro Architect, 2026-12-30: "once the review is over we will work on andesite/diorite". The RTL was written 2026-12-29; its review is pending | the DDR4 review items above |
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
  longer builds, not root-caused; the andesite fub suite has 15 standing
  failures on 2026-12-29 (ISSUE-037; Table 12.2).
- **scoria and andesite in the model.** Neither move was run in
  Ramulator2 (memory-controllers MC-060).
- **scoria as it stands.** Board-proven with the scheduler settings
  aligned (2026-12-28, 189 cells, 0 mismatched), with the read latency of
  four cells and the three mixed cells above. An open bug (scoria BUG-004, 2026-12-22)
  records failing soak cells. No 80 MHz build and no formal run of this
  tree.
- **andesite.** Simulated only (func level, 2026-12-29: macro 8, top 13 passed; fub 15 failed, ISSUE-037). The top cells and, since
  memory-controllers MC-063, the shared store and scheduler bench at
  macro level exercise the record configuration; the bench checks the
  bank-group pin and the same-group spacing. The former macro scheduler
  test went to the archive with the per-entry contract (`REC_STORE`
  removed), and its wrapper-level cases (init order, the init error,
  refresh closing banks, ZQCS in traffic, elastic and
  temperature-compensated refresh) are not yet ported. No test covers
  the two short DDR4 spacings (ISSUE-030). No board exists for DDR4.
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
| memory-controllers ISSUE-015 | A restart property of the pick core fails at its base case, for the restart-quiesce option: pumice does not build it; scoria builds it (`scoria_core.sv:156`) with its runtime enable reset off |
| memory-controllers BUG-022 | Restart quiesce could drop RESET# while a quiesce PRE was still in the command release line. Found by scoria's `restart_quiesce` cell on the BANK_PICK core; fixed in scoria (`scoria_core.sv:955-981`). gabbro is suspected and not confirmed |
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
| `mc_rec_rd_cam.sv` and `mc_rec_wr_cam.sv` headers (lines 15-16) | The archived per-burst CAMs are what "only scoria still builds" | No controller builds them since 2026-12-27; scoria and andesite build the record CAMs (`scoria_core.sv:799`, `andesite_core.sv:594`) |
| `mc_row_lane.sv` header (line 9) | The per-entry core is pumice's and `mc_cmd_arb_bank` is granite's | pumice, scoria and andesite build `mc_cmd_arb_bank`; the per-entry core is retired for pumice (`pumice_core.sv:97-101`) and cannot be built by scoria (`scoria_core.sv:500-501`) |
| memory-controllers ISSUE-015 | gabbro is the only build with the restart-quiesce option | scoria builds it by default too (`scoria_core.sv:156`; `scoria_sched_cfg.svh:34`) |
| Family doctrine 3 | The register port is APB | The member tops present the PeakRDL register interface (`s_cpuif_*`) |
| scoria HAS 0.13 and scoria `README.md` | The default pick core is the per-entry FR-FCFS core | `SCHED_CORE` must be BANK_PICK; any other value stops elaboration (`scoria_core.sv:141`, `:500-501`) |
| scoria `PRD.md` | "26 FUBs", "no bitstream; 100 MHz timing open" | scoria has no FUBs of its own; three bitstreams are tracked and 100 MHz closed on 2026-12-06 and again, on the record store, on 2026-12-27 |
| scoria board `README.md` | "no silicon run yet", an 80 MHz build | Board results at 80 and 100 MHz are in `results/` |
| Family `README.md` status table | scoria "not board-validated"; andesite "Planned; structure only" | scoria ran on the Genesys 2; andesite has a core, two tops, a register block and tests (simulation only). The class table of the same file says "andesite (DDR4, out of scope)" (`README.md:70`) |
| andesite `README.md` | "No HAS, no RTL" | A core, two tops, a register block, a scheduler-plane macro and eight FUB files exist (since 2026-12-29), and the DDR4 technology blocks are in `common-ip` as `mc_xddr4_*` |
| andesite HAS 0.7 | Plans `andesite_top`, `andesite_top_geared`, `andesite_axi4_plane`, `andesite_dfi_plane`; "248 DV tests green" | `andesite_top` and `andesite_top_geared` exist since 2026-12-29; `andesite_axi4_plane` and `andesite_dfi_plane` do not (the core uses the common planes); the suites of 2026-12-29 are macro 8 passed, top 13 passed, fub 15 failed and 142 passed |
| `common-ip/docs/03_dfi_boundary_lineage.md`, `04_jedec_generation_deltas.md` | Named as the family sources for the generation differences | Both are stubs with no tables; Chapters 8 to 10 were built from the RTL |
| `scoria_top_geared.sv:97` comment at `RD_RET_DEPTH` | The return is the ring | On the record store it is the FIFO |
| The pumice board top's comment at `RD_RET_DEPTH` | The return is the ring | On the record store it is the FIFO |

: Table 13.3: Disagreements found between documents and the RTL
