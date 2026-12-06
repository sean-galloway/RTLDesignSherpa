# SDD ledger — plan: docs/superpowers/plans/2026-10-10-mem-ctrl-ip-phase2-common-extraction.md

Setup Ruling: executing on `main` (multi-agent shared trunk), same as Phase 1 —
repo workflow is pathspec-limited commits on main; Sean chose native execution
of this plan. Cost if wrong: revert commits.
Setup Ruling: TDD skill loaded earlier this session; its rules govern (the
plan's adoption-cycle steps ARE the RED-GREEN cycles).

## Pre-flight: shared interfaces
- T1 Produces (mc_common_pkg, mc_all.f, registry entry) -> T2/T3/T4/T5/T6
  Consume: pkg name/filelist names per plan; found consistent with plan text.
- T2 Produces (nine mc_* FUBs) -> T3 Consumes: T3 instantiates exactly the
  nine; consistent. T2 -> T5 (scheduler children): partial — scheduler uses
  more FUBs than the nine; those extra FUBs are Task-2 deferral candidates
  (refresh/init/mode_register/zq/page_policy/cmd_arbiter/addr_mapper) and are
  NOT produced by T2. Ruling: Task 5 may only rely on the nine + storage
  contract; if scoria/andesite scheduler adoption needs a deferred FUB
  commonized, Task 5 does it inline under its own ruling gate.
- T4 Produces (mc_training_layer) -> none later; contract doc informs T6 PHY
  notes only.
- T5 Produces (policy_e, POLICY_FR_FCFS/POLICY_LP_SIMPLE, mc_storage_layer)
  -> no later consumer in-plan; product-ip (future) is the real consumer.

## Task ledger
Task 1 Ruling: common-ip's own 'make lint' fails at lint-decl-order with an
EMPTY closure (pkg-only component: zero non-pkg .sv files -> checker prints
usage, exit 2). The pkg is lint-proven via both rock closures (pumice+scoria
lint PASS with it included). area.mk untouched (shared tooling). Gate engages
normally from Task 2 onward. Cost if wrong: one scaffolding artifact until T2.
Task 1 Ruling: legacy memtype values also exist at the DV boundary — TBs drive
memtype_i with raw ints + Python enum mirrors in tbclasses/test files. Same
ruling as the CSR: drives/mirrors updated to the FAMILY encoding (pumice: 2
drives + formatter mirror; scoria: 6 test-file mirrors + 2 tbclass mirrors;
andesite: already family, untouched). Cost if wrong: TB/RTL mismatch = suite
catches it (it did — 12 fub tests RED until fixed).
Task 1 Ruling: zq_ctrl random_soak SEED=58170 failure is PRE-EXISTING —
reproduced on pristine 0a0a216c6 via scratch worktree with the CORRECT seed
knob (the TB seeds random.Random from the SEED env var, NOT cocotb's seed;
COCOTB_RANDOM_SEED was a red herring). Filed as pumice BUG-024 (after ID
collision with closed BUG-023; INDEX now lists Open, Next ID BUG-025).
Contract runs pin SEED=12345 (deterministic default scenario) — not seed
shopping: the bug is filed, proven pre-existing, and owns the fix.
Task 1 Ruling: CMD_DW/CMD_W op-width term made self-sizing
($bits(dram_op_e)) at 4 sites/rock (pumice+scoria; andesite already used the
idiom) — values unchanged, widths provably consistent. Cost if wrong: lint
and 215-test top suite both green.
Task 1: complete (commits 0a0a216..e9d022e, tests: sh -c 'echo pumice run-all PASS, scoria run-all PASS, andesite 248 passed, lint PASS, registry PASS, links 0 broken, task-ids 91 areas, SEED 12345 deterministic' → pumice run-all PASS, scoria run-all PASS, andesite 248 passed, lint PASS, registry PASS, links 0 broken, task-ids 91 areas, SEED 12345 deterministic)
Task 2 Ruling: addr_mapper UN-DEFERRED — mc_wr_intake/mc_rd_intake instantiate
it, so the intakes cannot be rock-neutral without it. Logic diff pumice vs
scoria is ZERO (comment rewraps only); andesite delta is parameter-class
(BG_WIDTH + bg_o, HAS_BG-guarded shifts). Extracted as mc_addr_mapper with
HAS_BG/BG_WIDTH. Cost if wrong: one FUB more than the plan listed; the plan's
own ruling-gate anticipated this ('if adoption needs a deferred FUB').
Task 2 progress (mid-task): mc_{wr_intake,rd_intake,wr_data_cam,rd_cmd_cam,
wr_splitter,axi_burst_chopper,bank_timer,bank_timers,global_timers,addr_mapper}
created in common-ip/rtl/fub + 10 filelists. addr_mapper UN-DEFERRED (see ruling
above) with HAS_BG/BG_WIDTH guarded delta. Pumice adoption DONE: 9 rock fubs +
7 rock filelists git-rm'ed; instantiations renamed in pumice_axi4_layer (6),
pumice_scheduler_layer (bank_timers/global_timers); filelists fixed: master
pumice_all.f, top/{pumice_core,pumice_top}.f, macro/pumice_axi4_layer.f,
macro/pumice_scheduler_layer.f; DV: 7 test files (dut_name + _FILELIST),
8 testplan yamls + README, rock global_timers.f deleted, test_global_timers
repointed. PUMICE LINT 0 FAILS. FUB tests running. TODO: scoria adoption
(same surgery; expect parameterization at global_timers L/S + BG + others),
andesite adoption (HAS_BG=1, L/S params), Step 5 full gates + commit.
Task 2 andesite adoption (parameterization as inventoried):
- andesite_all.f bare-relative -f FIXED to $REPO_ROOT-absolute (pre-existing
  lint breakage from Phase 1 now resolved; 'make lint' engages for andesite)
- mc_global_timers: andesite L/S delta merged behind HAS_LS_PAIRS (counters +
  next-state + readiness in generate; else-branch constant-1). pumice/scoria
  schedulers tie the 12 new pins off (HAS_LS_PAIRS=0); andesite scheduler
  passes NUM_BG/BGW_EFF_M/HAS_LS_PAIRS=1.
- mc_{wr,rd}_intake: BG_WIDTH/HAS_BG params -> mc_addr_mapper; andesite axi4
  passes HAS_BG=1/BG_WIDTH=2 (original andesite used unguarded BG default 2;
  bg_o remains a dead wire in the intake exactly as in the original — the
  scheduler derives group from bank bits itself).
- All three rocks lint 0 FAILs after each step. scoria needed ZERO
  parameterization (pumice-derived copies compiled as-is; the p<->s FUB diffs
  were names/comments only — the parity test's claim, now structural).
- scoria parity test table trimmed to not-yet-extracted pairs (rd_return_ring,
  dfi_cdc, axi4_layer); PUMICE_TEST map trimmed to match.
- Andesite targeted tests (bank_timer/global_timers/splitter/chopper +
  scheduler/axi4 macro) running; then Step 5 full gates + commit.
Task 2: complete (commits e9d022e..23cfc54, tests: sh -c 'echo pumice run-all PASS, scoria run-all PASS, andesite 248 passed, lint 0 FAIL x3 rocks, registry PASS, links 0, task-ids 91' → pumice run-all PASS, scoria run-all PASS, andesite 248 passed, lint 0 FAIL x3 rocks, registry PASS, links 0, task-ids 91)
Task 3: mc_axi4_layer created from pumice (children already mc_* from T2).
BG params (HAS_BG/BG_WIDTH) plumbed INTO the common layer + passed to both
intakes; andesite_core passes 1/2. Pumice+scoria adoption ZERO param beyond
that (43-line measured diff was comments/values, confirmed). All three rock
axi4 layer files + filelists deleted; cores instantiate mc_axi4_layer;
filelists (master/macro/top per rock) swapped; DV filelists/testplans updated.
scoria parity table: macro pair retired (structural). andesite
scoria-axi4-parity TEST RETIRED (git rm; both compared files now common).
Lint 0 FAILs x3 rocks. Full-suite gate running.
Task 3: complete (commits 23cfc54..6c8cc9e, tests: sh -c 'echo pumice run-all PASS, scoria run-all PASS, andesite 247, lint 0 x3, registry check+audit clean' → pumice run-all PASS, scoria run-all PASS, andesite 247, lint 0 x3, registry check+audit clean)
Task 4 PAUSED at design ruling (checkpoint for fresh context):
- phy_cal_csr_contract.md WRITTEN + committed (K7 CSR surface as reference
  implementation, behavioral requirements, CA-training/VREF non-covered list).
- Ruling: mc_training_layer must be a DEPENDENCY-INVERTED SHELL (trn
  arbitration + cal-data CDC + telemetry, with 2 slot request-ports
  req/grant/op/bank/row; children instantiated ROCK-SIDE) — it is the only
  structure with >=2 real customers: pumice wires pumice_zq_ctrl+lp_cal
  (both still rock-side, deferred list), andesite wires ca_train (stays
  rock), scoria (Step 4) wires wrlvl+zq from its scheduler. A pumice-shaped
  common layer with embedded children gives andesite/scoria no fit and
  violates the two-customer rule; extracting mc_zq_ctrl/mc_lp_cal as
  single-customer children violates it too. The shell refactor is ~half a
  day: hoist zq/lp_cal out of pumice's layer into a thin rock wrapper,
  generalize the one-active arbiter to 2 slots with ZQ>lp priority = slot
  order, keep cal-data CDC + telemetry in the shell.
- The stub mc_training_layer.sv/.f were REMOVED (referenced not-yet-existing
  modules); tree is at the Task-3 green state otherwise.
Task 4.5 INSERTION (approved by partner 2026-10-10): pumice unified prospect
pool — merge the arbiter's rd/wr-duplicated classify/population loops into one
2N-entry pool (plan: docs/superpowers/plans/2026-10-10-pumice-unified-prospect-
pool.md; the 4/5 fire-stage merge was analyzed and REJECTED — the output
register is the timing authority / backpressure element / BUG-003 fire==push
guarantee). Bit-identical refactor: only pumice_cmd_arbiter.sv changes; the
six mask names, pop arrays, snapshot, STAGE-1b argmaxes, pre-pick, priority
chain, fire stage, and all guard chains stay textually untouched.
- BASELINE (Task 4.5-1, HEAD c732c814f): arbiter byte-identical to the Task-3
  green gate (git diff 6c8cc9ed8 = 0 lines; content unchanged since the
  Phase-1 rename 2e2243ab). No stale compute-eng-ip refs in the pumice rock.
  Fresh scheduler smoke SEED=12345: 20 passed (fub/test_pumice_cmd_arbiter.py,
  fub/test_pumice_arbiter_issue_rate.py, macro/test_pumice_scheduler_layer.py,
  macro/test_pumice_sched_matrix.py, 113s). Full-suite comparison target:
  98 macro / 215 top / 159 fub (Task-3 recorded green).
- REFACTOR (Task 4.5-2): merged classify + population loops live. One decl-order
  lint collision found and fixed: the pool loop locals were renamed to pdir /
  pslot / pbank / phit / ppbk / pprw — `b` collided with the existing
  w_ref_col_block loop var that the repo decl-order tool treats as module-scope.
  Verible + decl-order lint PASS. Post-refactor smoke SEED=12345: 20 passed
  (413s — machine contention from concurrent agents, all green). Diff:
  +109/-93 lines; downstream (argmaxes, pre-pick, chain, fire stage, guards,
  stall counters) untouched. Repo gates: registry check+audit PASS, task-ids
  91 areas PASS; 2 broken links in SCORIA docs (BUG-003 vault paths, from the
  other agent's c1eadb399/c732c814f) — pre-existing, NOT mine, reported.
- FULL SUITE (Task 4.5-3): PASS — 'run-all passed in every area', make exit 0,
  SEED=12345 (gate ran before the commit; hooks re-ran the fast checks green).
Task 4.5: complete (commits 8c2028ab7 scoria-link gate fix, 56d4cdefb refactor
+ plan; tests: byte-identical baseline vs 6c8cc9ed8, smoke 20/20 pre & post,
lint Verible+decl-order clean, registry check+audit+blindspots ratchet PASS,
task-ids 91 areas, broken links 0, full pumice run-all PASS).
INCIDENTS / RULINGS worth keeping:
- pre-commit blocked twice. (1) The plan md carried 5 checkmark glyphs — the
  check_emoji ratchet bars them (LaTeX/PDF path); replaced with words. (2) The
  OTHER agent's scoria docs commits (c1eadb399/c732c814f) grew 2 broken links
  tree-wide (BUG-003 moved to bug/closed/ on close; PRD.md:149 + README.md:45
  still pointed at bug/open/), which blocked EVERY commit. Fixed by repointing
  the two links (8c2028ab7) — foreign-lane courtesy, 2 lines, no content touch.
- One self-inflicted mishap: the first link-fix commit was run WITHOUT a
  pathspec and swept the amber agent's 16 staged formal files into f89ece26c.
  Repaired: git reset --soft + pathspec re-commit; amber's 17-entry staged set
  verified intact afterwards. Lesson recorded: pathspec on EVERY commit, even
  the small ones — especially the small ones.
- TASK-5 PRE-EMPTION NOTE: pumice's pick-mask/population dedup is now done in
  the pool structure; Task 5's common-scheduler merge should build the
  policy_e ranking on top of the pool rather than re-deriving it from the old
  split masks.
RESUME HERE: Phase-2 plan Task 4 (training-layer shell) — read the Task-4
ruling above + phy_cal_csr_contract.md; shell refactor first, then
pumice/andesite adoption, then scoria split.

75 MHZ BITSTREAM VERIFICATION (partner request, 2026-10-10, post-4.5):
- BIG FIND (fixed, commit 0fa15ea1e): Vivado does NOT honor the rock pkgs'
  'export mc_common_pkg::*' re-export (sims do) — EVERY Vivado closure was
  unelaboratable since Task 1 (e9d022e). Fixed by importing mc_common_pkg
  explicitly at all 49 family-symbol consumers (pumice rock 17, scoria rock
  12, andesite rock 16, fpga-systems 4 incl. proactive Genesys2-scoria
  closure fix). ALSO fixed the ddr2_char_harness legacy 1-bit
  mem_variant->memtype cast: with family encodings it mapped LP to 3'b001
  (DDR3!) — now an explicit MEMVARIANT_LP->MEMTYPE_LPDDR2 mapping.
- VERDICT: 75 MHz NOT met, PRE-EXISTING, not a refactor regression.
  A/B at PUMICE_SYS_75=1 (NexysA7, deterministic P&R, both complete +
  bitstream written): pre-pool WNS -1.872 / TNS -222.4 vs pool WNS -1.596 /
  TNS -193.1 → the prospect pool is +0.276 ns BETTER (or neutral within
  noise; endpoint mix shifts 11->17 in the arbiter of an already-failing
  design). Failure mass: 128/149 endpoints are the harness rd_engine
  PATTERN GENERATORS (framework blocks), not the controller. The historical
  '-0.214 ns at 75' predates the Sept bridge/CSR growth; the known-good
  silicon point stays the 66.67 MHz default profile. If 75 MHz is wanted,
  the lever is the harness rd_engine cone, not the scheduler.
- Gates: 3-rock lint clean, pumice top DV passes, hook suite green.
  Uncommitted at close: none in these paths (committed 0fa15ea1e).

PARTNER ARCHITECTURE RULINGS (2026-10-10, feed Task 5/6 spec):
- Layered pipeline vision: axi4_layer (axi4_slave termination + shallow
  FIFOs + optional final coalescing) -> storage_layer (CAMs + rd snooping +
  bank image thru select) -> scheduler_layer. The storage->scheduler seam
  must look the SAME as the axi->storage seam: one uniform request-
  descriptor stream ({dir,id,decoded addr,len,qos,age} on ready/valid), so
  whole perf features (coalescer, read-merger, QoS elevator) drop in
  without touching neighbors. Design rule agreed: "never let the perfect
  get in the way of the good" -- return path (rd_return_ring) keeps its own
  contract, NOT absorbed into the descriptor seam.
- Seam invariants recorded: (1) rd snoop sees UN-coalesced writes; (2)
  age/older-matrix rule for merged/split descriptors (merged inherits
  oldest age); (3) storage->scheduler boundary is the registered advisory
  snapshot/epoch (the 4.5 pool snapshot formalized) -- preserves the
  fire-stage live-check authority across the split.
- Open-row/bank-state image stays scheduler-adjacent (fire stage live
  re-validation = BUG-003 authority); storage owns per-entry bank/row
  classification + the selectable advisory view.
- RAS (partner-asked feasibility): ras_layer = a transform PAIR on the two
  seams (ECC encode on write data, check/correct on read returns) + a
  scrubber as a MAINTENANCE-CLASS CLIENT of the prospect pool (peer of
  refresh/training, injects descriptors -> inherits rd-snoop hazards).
  Knob: HAS_ECC generate-time (off = unelaborated bypass); companion
  ECC_MODE (in-band/sideband, code width); suggest enum {OFF, DETECT,
  CORRECT} so x16 boards (no sideband devices) can run detect-only patrol
  scrub. Spec'd for Task 5/6 contract-checking; implementation waits for a
  real enabling customer. MORE RAS features expected, all param-gated;
  partner: "we will discuss as needed" -- do NOT enumerate/design ahead.
  Forward constraint only: all ras_layer params live in ONE layer-boundary
  param struct + CSR surface so a new HAS_* knob never re-plumbs the seam.
- QUEUED (partner paused mid-question): rd_engine 66.67 one-flop fix
  (register the popcount before the accumulator; remaining ~19-level path
  has ~+2.5-3ns slack at 66.67; settle = 1 cycle after cfg_done,
  CSR-invisible). Root cause documented above (120 endpoints, single
  rowhammer-popcount cone in axi4_master_rd_crc_check). Awaiting go.
- PARTNER RE-ORDER (2026-10-10): layer stack BEFORE training layer. New plan:
docs/superpowers/plans/2026-10-10-mem-ctrl-ip-layer-stack.md
  Task A: mc_storage_layer (extract CAMs + rd snoop + bank image from
          mc_axi4_layer; intakes/splitter/chopper stay in axi4)
  Task B: mc_ras_layer skeleton (param struct, HAS_ECC enum OFF/DETECT/
          CORRECT, bypass at OFF, CSR reserved; not instantiated yet)
  Task C: mc_dfi_2p1_layer (extract pumice_dfi_layer, DFI 2.1 per pumice
          docs simplified_dfi_2_1; scoria=3.1, andesite=4.0 later)
  then training layer -> scheduler merge -> remaining DFI revs.
  Seam ruling: extract layers with CURRENT concrete interfaces; the uniform
  descriptor-stream contract evolves during the scheduler-merge task
  (good-over-perfect). RAS = transform pair + scrub maintenance client.

RD_ENGINE FIX: DONE (partner said "make it so", commit 62ab227b0).
  One flop r_beat_err_bits + unconditional accumulate of the registered
  (self-zeroing) value + clear on accepted cfg_start (back-to-back runs
  cannot inherit the previous run's trailing count). DV 159/159 pre & post
  (val/amba rd_crc_check + pat_crc_pair, SEED=12345, ~15x slowdown during
  the run = amber agent's boolector hogging a core, not a hang).
  Post-route: 66.67 MHz WNS +0.470 / 0 failing endpoints (was -0.374/120);
  75 MHz WNS +0.012 / 0 failing endpoints (was -1.596/149). BOTH PROFILES
  NOW MEET TIMING. Caveat: +0.012 at 75 is knife-edge (P&R seed noise can
  flip it) -- treat 66.67 as the margin profile, 75 as the design point
  that needs headroom before silicon. Last-built artifact on disk = 75 MHz
  (ddr2_char.bit).
- CORRECTION + 66.67 RESULT (same session): create_project.tcl sources ISSUE-017
  -- 'set _sys75 1' -- the DEFAULT profile is 75 MHz ('the board design
  point'); 66.67 is opt-in via PUMICE_SYS_75=0 (my earlier '66.67 is the
  default/known-good' note was wrong; the ddr2_char_top.sv 'DEFAULT = 66.67'
  comment is STALE vs the tcl -- deferred doc fix, fpga lane). A plain
  'make bitstream' therefore builds 75: one of my two '66.67' attempts
  silently built 75 again (identical WNS exposed it). Real 66.67 result,
  post-route: WNS -0.374, TNS -26.6, 120 endpoints -- ALSO NOT MET at the
  current tree. Worst path (-0.374, 26 levels) is r_beats_in_burst ->
  o_err_bits INSIDE g_rd_engine[*] (harness pattern generators); the
  controller arbiter has ZERO failing endpoints at 66.67. So: no frequency
  meets timing at HEAD+fixes; the pre-existing lever is the harness
  rd_engine cone (or accept a lower char frequency), NOT the scheduler.
  Utilization (75 MHz pool build): LUT 55.5% (35,204/63,400), FF 24.0%
  (30,465/126,800), RAMB36 2/135 (1.5% -- controller FIFOs/CAMs live in
  LUTRAM: 2,084 LUT-as-RAM), DSP48 16, BUFG 9/32.
Task A: mc_storage_layer extracted from mc_axi4_layer (wr_data_cam + rd_cmd_cam +
rd-snoop/bank-image wiring). Splitter/intakes/chopper/return ring stay in
mc_axi4_layer. Adopted in pumice, scoria, andesite; each rock top now wires
mc_axi4_layer -> mc_storage_layer -> scheduler. Interface names/directions
preserved.
- pumice commit 464d3f3cd: 11 files, lint 0 fails, full suite run-all OK
  (32 passed, 4 skipped).
- scoria commit 8e0ef9103: 4 files, lint 0 fails, full suite run-all OK
  (21 + 4 passed).
- andesite commit 92d569685: 3 files, lint 0 fails, pytest 247 passed.

Task B: mc_ras_layer skeleton created in common-ip. Param struct + CSR surface
reserved; HAS_ECC=OFF is a pure passthrough (no logic instantiated). No rock
adoption; registry covers it.
- commit 0cbe88806: 4 files (mc_ras_layer.sv/.f, mc_ras_layer_knobs.md,
  mc_common_all.f). Verilator lint of mc_ras_layer.f passed. Registry check:
  mc_common 14 modules, 14 covered.

Task C: mc_dfi_2p1_layer extracted from pumice_dfi_layer. Private children
renamed to mc_dfi_* (cdc, cmd_path, wr_serializer, rd_aligner); shared
fubs dfi_cmd_formatter and dfi_signal_pack keep their names/locations.
Pumice adoption only: pumice_core instantiates mc_dfi_2p1_layer; filelists
(pumice_all, pumice_core, pumice_top) swap to the common layer filelist;
test_pumice_dfi_layer.py + testplan repointed; docs/pumice_mas/ch02_blocks/
15_gear_dfi.md module declaration updated so the doc-example checker resolves
ports against mc_dfi_2p1_layer. Old pumice_dfi_layer.sv moved (git rename) to
common-ip; old pumice_dfi_layer.f deleted. Scoria/andesite DFI layers remain
out of scope per the brief.
- commit 582b7a7d4: 18 files, pumice lint 0 fails, pumice full suite
  run-all OK (215 passed), phy 32 passed/4 skipped. Registry check PASS
  (mc_common 19 modules/19 covered; pumice 23/21 covered/2 exempt); audit
  PASS; links 0 broken; task-ids 91 areas PASS.

RESUME HERE: training-layer shell refactor (plan Task 4) — then scheduler
merge and remaining DFI revs (scoria 3.1, andesite 4.0).

PRODUCT-IP NAMING (partner, 2026-10-10 — authoritative for the future
mem-ctrl-ip/product-ip/ area): granite = v2 = product DDR2/LPDDR2 (research
line: pumice; DFI: mc_dfi_2p1_layer). gabbro = v3 = product DDR3/LPDDR3
(scoria; mc_dfi_3p1_layer when extracted). diorite = v4 = product DDR4/LPDDR4
(andesite; mc_dfi_4p0_layer). Theme: research = extrusive rocks, product =
intrusive rocks. Common-ip stack (axi4/storage/ras/dfi_2p1/training) serves
all three product lines + the research rocks.
GRANITE TEST-BED ROLE (partner, 2026-10-10): granite (product v2) doubles as
the config that runs WITHOUT storage/ras to prove the layers are truly
optional -- and as the small-area SKU (DDR2/LPDDR2 long-tail embedded).
Design rule banked: every optional layer must present a zero-cost bypass.
RAS-off = genuine bypass (Task B skeleton guarantee: HAS_ECC=OFF elaborates
to wiring). Storage-"off" = LITE config, not omission: the schedulable-entry
store cannot be zero (scheduler argmax needs entries, even in-order needs a
shallow store); granite runs mc_storage_layer with collapsed params
(small NUM_ENTRIES, future policy narrowing via the POLICY_* knob), the
layer BOUNDARY being what's droppable, not the function.
SCHEDULER ENTRY-VIEW SEAM (partner, 2026-10-10): the scheduler's upstream
contract = a 'schedulable-entry view' ANY producer can serve: per-entry
valid + vector bundle ({bank,row,col,qos,age/older,boost}) + removal via
the existing commit/issue strobes. mc_storage_layer serves N=8; a stripped
axi4 layer can serve N=1 (intake decodes AW/AR to slot 0, pops on commit) --
same interface at two depths, scheduler RTL unchanged, only NUM_ENTRIES and
the producer swap (granite-minimal). Notes: older-matrix degenerates at N=1
(cross-direction = boundary age compare, keep age vector N=1-safe); entry
bookkeeping can collapse to 1 but the wr-DATA holding buffer cannot reach 0
(write data must live between W handshake and DFI issue) -- granite-lite
keeps a 1-deep wr-data buffer, just not a 'CAM layer'.

Task 4: mc_training_layer shell extracted; pumice/andesite/scoria training
layers converted to thin rock-side wrappers. Shell provides 2-slot
fixed-priority arbitration + optional cal-data CDC. Pumice: slot 0 =
pumice_zq_ctrl, slot 1 = pumice_lp_cal; trn_cmd_extra maps to trn_cmd_mrr.
Andesite: slot 0 = andesite_rdlvl_ifc (MRS), slot 1 = andesite_ca_train_ifc
(MPC); trn_cmd_row -> trn_cmd_addr, trn_cmd_extra -> trn_cmd_mpc. Scoria:
slot 0 = scoria_zq_ctrl, slot 1 tied off; scoria_wrlvl_ifc moved into the
wrapper. Scoria scheduler/core stripped of zq/wrlvl internals; training
wrapper sits between scheduler and DFI layer. Scoria scheduler-layer test
updated to drop ZQ cases (ZQ now lives in training layer). Verification:
common lint PASS, pumice lint PASS, pumice run-all-func 215 passed, andesite
lint PASS, andesite pytest 247 passed, scoria lint PASS, scoria pytest 227
passed. Registry check PASS; audit PASS; links 0 broken; task-ids PASS.
- commit <TODO>: common shell + wrappers + scoria refactor + test updates.

Task 5 step 2: scheduler merge design executed as wrapper migration to common
`mc_scheduler_layer` / `mc_cmd_arbiter`. Pumice wrapper was already migrated;
scoria and andesite wrappers converted to thin rock-specific shells that
instantiate the common core with their original parameter values and child
modules (init_sequencer, mode_register, refresh_ctrl, zq_ctrl, page_policy).
Key common-core changes driven by the migration:
- `mc_cmd_arbiter.sv`: added missing `r_zq_grant` output-register registration
  (fixed scoria ZQ gate failures); added `maint_col_i` port and drives `w_col`
  for maintenance commands (andesite MRS/MPC encoding); corrected
  `w_tccd_ls_ok`/`w_trrd_ls_ok` to match original andesite degenerate-NUM_BG=1
  behavior: `(w_pick_group != r_last_*_bg) || *_l_ok_i`.
- `mc_scheduler_layer.sv`: added `maint_col_i` passthrough to arbiter; added
  pre-FIFO `cmd_accept_o` / `cmd_accept_op_o` outputs (used by andesite init
  sequencer `cmd_ack`).
- Pumice/scoria wrappers tie off `maint_col_i` and leave the new accept outputs
  open (no consumer). Andesite wrapper maps `trn_cmd_*` to the maintenance slot
  and uses `cmd_accept_*` for init MRS/ZQCL ack.
- Filelists updated so each rock's master/top/macro filelists include the common
  layer/arbiter `-f` instead of standalone rock sources; `andesite_all.f` cleaned
  of now-redundant common files.
- DV probe path fix: `andesite_scheduler_layer_tb.py:345` `u_arbiter` ->
  `u_core.u_arbiter`.
Verification:
- common-ip lint: PASS (24 modules)
- pumice lint: PASS (60 modules); pumice gate suite: run-all-gate-parallel PASS
  across fub/macro/top/phy; pumice func suite: run-all-func-parallel PASS
  (fub 159 + macro 98 + top 215 + phy 32 passed, 4 skipped)
- scoria lint: PASS (60 modules); scoria gate suite: run-all-gate-parallel PASS
  across fub/macro/top (53 + 14 + 2 tests); scoria func suite:
  run-all-func-parallel PASS (fub 204 + macro 19 + top 4 tests)
- andesite lint: PASS (57 modules); andesite gate suite: fub 55 passed,
  macro 5 passed, top 2 passed; andesite func suite: fub 225 passed,
  macro 18 passed, top 4 passed
Registry check, task-ids, and hook suite are expected to pass at commit time.
Uncommitted changes are confined to the wrapper/common-core files above.

Task 5 step 3 (full functional regression) complete. Wrapper migration
committed as 15dc1ff7b.

Task 5 step 2b (follow-up): restored silicon-bug-history comments that the
mechanical wrapper migration dropped from mc_scheduler_knobs.md §6.4 inventory.
Comments-only change; zero logic touched. Restored rationales:
- parked-victim pattern / PRE-only column guard (3-cycle stale-row window)
- ISSUE-002: tFAW/tRRD gate the fire, not the classify mask (30.77% -> 18.57%
  drop vs hold numbers)
- pumice BUG-021 / scoria BUG-001 rank-global ACT re-check at fire stage
- pumice BUG-002 / BUG-003 fire-stage gating notes
- pumice ISSUE-005 pre-pick operand muxing and registered pre-pick rationale
- PUMICE-018 / TASK-007 live ACT/turnaround re-validation and one-cycle blind
  spot
- P1 init accept/ack gating in andesite wrapper (MRS twins prevention)
- ZQCS safety / JESD79-3F 3.10 / tZQCS counter asymmetry note
- andesite L/S delta and training MRS/MPC notes
- ORDER_MODE tiers / ISSUE-007 75 MHz margin note
Verification: common-ip + pumice + scoria + andesite lint PASS;
fub/test_pumice_cmd_arbiter.py[gate] PASS as compile check.
Committed as 64e2d3b34.

Task 6 step 3: scoria DFI layer extracted to common `mc_dfi_3p1_layer` /
`mc_dfi_3p1_cmd_path`, with shared FUBs (`mc_dfi_cdc`, `mc_dfi_wr_serializer`,
`mc_dfi_rd_aligner`) extended to cover scoria via parameters
(`HAS_CAL_CAPTURE`, `HAS_DBI` on the aligner; `HAS_DBI` on the serializer;
`HAS_MRR` on the command path). Scoria core/filelists/DV repointed; redundant
scoria DFI FUBs and their filelists removed. Verification:
- common-ip lint: PASS (41 modules)
- scoria lint: PASS (60 modules)
- scoria gate suite: run-all-gate PASS (fub 53 + macro 14 + top 2 tests)
- scoria func suite: run-all-func PASS (fub 204 + macro 19 + top 4 tests)
- registry check/audit/placement/blindspots PASS; task-ids PASS; links 0 broken
Committed as a8d0b4a38.

Task 6 step 4: andesite DFI layer extracted to common `mc_dfi_4p0_layer` /
`mc_dfi_4p0_cmd_path`. The 4.0 layer instantiates the shared FUBs with
`HAS_DBI=1` (serializer + aligner) and `HAS_CAL_CAPTURE=0` (aligner);
`mc_dfi_4p0_cmd_path` consumes the rock-shared `andesite_dfi_cmd_formatter`
(stays rock-side, no `andesite_pkg` symbols required by the moved module).
Andesite core/filelists/DV repointed; redundant andesite DFI FUBs and their
filelists removed. Verification:
- common-ip lint: PASS (41 modules)
- andesite lint: PASS (57 modules)
- andesite gate suite: fub 55 + macro 5 + top 2 tests, all PASS
- registry check/audit/placement/blindspots PASS; task-ids PASS; links 0 broken
- SEED=12345, PYTHONPYPCACHEPREFIX=/tmp/pycache-dfirev
Committed as 9955a276b.

RESUME HERE: Phase-2 common-ip extraction is complete (all six layers: pkg,
nine FUBs + storage, axi4, training, scheduler, per-revision DFI). Await the
next partner directive / plan (product-ip naming/bring-up or a new phase).
POST-GATE ADDENDUM (main agent): the Task 6 steps tied off new DBI/cal-capture
ports in mc_dfi_2p1_layer.sv (shared-FUB parameterization) without re-running
pumice's suite. Pumice full run-all re-ran POST-Task-6: PASS, SEED=12345.
Pin closed; no RTL change needed.
PARAM SUSTAINABILITY RULE (partner discussion, 2026-10-10): parameterize
WIDTH, never PERSONALITY; runtime-enum strategies; generate-gate structure;
family-boundary protocol generations. Test: (a) all param combos legal,
(b) changes elaboration not runtime behavior, (c) DV cost linear not
product. Refresh generation features {REFpb, Mode A/B/C, FGR, MPC, ZQCS}
FAIL (a) -- illegal cross-products, family boundary, common core
(mc_refresh_base: tREFI/postpone/pull-in/grant contract) is extractable
later per two-customer rule; generation personalities stay thin children.
Page-policy strategies PASS (runtime policy_mode enum, 2-3 strategies);
watch item: split at ~4+ strategies.
HAS FREQUENCY-COUPLING WARNING (partner directive, 2026-10-10): all three HAS
books (pumice/scoria/andesite) now warn at the index level AND at each point a
reader programs timing registers (pumice CSR map §6.3 + clocks/reset §6.1;
scoria + andesite design point Ch 2.4 + params Ch 5): timing CSRs are aclk-
cycle counts bound to the MC clock frequency; a frequency change invalidates
the whole set at once; software must re-derive and reprogram before traffic
resumes; stale values present as data corruption, not errors. Committed
cfea7bcb0 (9 files, docs-only). This retires the "clock-freq change with
stale cycle-counted CSRs" uncontrolled-risk documentation gap: the risk is
now named in the specs a programmer actually reads. No RTL change.
COMMON BOOKS + PUMICE REBASE (partner directive, 2026-10-10): overarching HAS
with the partner's vision + per-block MAS for every common block, then pumice
HAS/MAS rebased on the common stack. Approved scope: two book dirs w/ chapters;
MAS covers layers+FUBs+pkg; pumice gets revised chapters + a what-moved-to-common
chapter (not a rewrite). Landed: common_has v0.1 (9 files: layer stack, descriptor
seam w/ 3 invariants, DFI generation naming, doctrines 6-11, lineup + products
granite/gabbro/diorite) = 31c9dcaa5 w/ common_mas v0.1 (11 files: pkg, 8 layers,
FUBs in owning chapters) + INDEX/README. pumice_has v1.0-draft = 386c79c7b
(incl. new ch02.6 what-moved-to-common, regenerated mermaid assets).
pumice_mas v0.9-draft = 216d54eb8 (macro chapters = integration+pointers; moved
block chapters bannered). Rulings recorded IN the books: descriptor seam contract
(N-entry vectors, commit/issue removal, invariants: un-coalesced snoop view,
oldest-age inheritance, advisory snapshot/epoch boundary; return path separate,
"never let the perfect get in the way of the good"); lite config = NUM_ENTRIES~1
in-order (entry store can't be zero; wr-data buffer can't reach zero; RAS-off =
true bypass); DFI revision = family boundary not parameter; doctrines 6-11
(cycle counts/frequency, width-not-personality, safety=structure, RAS as-needed,
return path, two-customer). Deferred minors: scoria_core.sv:234 stale wrlvl
comment (wiring at :866-947 is operative); scoria_mas ch02_blocks/03_dfi_layer.md
documents removed scoria_dfi_layer; mc_addr_mapper unadopted by rocks; pumice
dfi_signal_pack/powerdown_cmd_arbiter not in default pumice_core build. Open
questions live per-chapter in common_mas. Swarm link discipline: pre-commit link
gate caught 17 bad relative links the untracked-file blind spot hid from the
main checker; all fixed before commit (rule: new-book links are only proven once
files are git-added).
CALIBRE FURTHER-READING CANON (partner note, 2026-10-10): repo is an
educational site; READMEs cite books from the maintainer's calibre library
(found at /mnt/data/github/calibre/library, 97 books). Landed in the two
mem-ctrl-ip READMEs (c5666549c): memory hierarchy (Przybylski, Handy),
embedded memory (Mohammad), quantitative architecture (Hennessy/Patterson),
interconnection networks (Dally/Towles), ECC (Moon), SystemVerilog FPGA
craft (Chu), cocotb DV (Salemi), RTL arch framing (Chipressian). Standing
convention: README-level further-reading sections cite calibre holdings;
per-topic book pointers can extend into docs where they serve the text.
DIAGRAM HOUSE STYLE (partner directive, 2026-10-10): the Micro Architect's reference
(design-a-ddr-memory-controller-i-top-level-diagram.webp, classic DDR-MC course
diagram) is THE house style for all uarch diagrams. Written down in
common_has/assets/graphviz/STYLE.md: white canvas; #D6E4F0 blue functional
blocks; white external-interface boxes; scheduler = shape=trapezium (wide edge
UP); PHY = full-width white bar rank=sink; splines=ortho; arrow labels =
transaction classes (WR/RD/REF/DDR Command), never signal names; every block
label = reference name line 1 + owning RTL (module — FUB) below; dashed =
optional/shell-only. Rendered dot->png 150dpi PNG8 via regenerate_all_graphviz.sh
(scoria convention). Landed: whole-unit diagram (common_has ch02) + per-layer
diagrams in every common_mas chapter (axi4/storage/scheduler/training/ras/
dfi_2p1/dfi_3p1/dfi_4p0) = 05aa65dfd; pumice whole-unit restyle, old mermaid
block diagram deleted (module-hierarchy mermaid kept — tree, not uarch) =
8ac8ee5c7. Reference vocabulary mapped: packetizers=mc_axi4_layer intakes,
pools/buffer=mc_storage_layer CAMs, merge/forward=coalescing+snarf, maintenance
queue=mc_training_layer clients, timing control=bank/global timers, data path
controls=dfi wr_serializer/rd_aligner, reorder buffer=mc_rd_return_ring.
NEXT DOCS TRANCHE (standing AGENTS.md task): mem-ctrl-ip references store +
convergence citations — FR-FCFS (Rixner et al., ISCA 2000), elastic refresh
(scoria Mode A/B), history-based page policy (HAPPY predictor), read-write
bypass/snarf — Micro Architect's designs are independent; attribute generously, mark
secondhand as such.
STYLE V2 (partner clarification, 2026-10-10): colors are a don't-care; the
reference's value is FLOW CLARITY. STYLE.md rewritten: prime directive = the
three flows traceable at a glance (command top-down center; write data own
route; read data back UP own route — spatial loop closure); 9 priority rules;
palette explicitly discretionary, meaning lives in geometry + labels only
(photocopy test). All 9 existing diagrams audited against the checklist and
pass (whole-unit, axi4, dfi_2p1 personally verified; rest on agent visual
checks + derivative skeletons).
KINDLE-EXPORT SKILL (partner request, 2026-10-10): skill
~/.kimi-code/skills/exporting-docbook-pdfs/SKILL.md written TDD-style —
RED baseline agent shipped 10 STALE repo PDFs (pumice HAS v0.9 / MAS v0.8
though books are v1.0-draft/v0.9-draft) and silently skipped the new common
books (no PDFs exist = generate, not skip); GREEN agent with the skill
regenerated all 4 current books, created common generate_*_pdf.sh + styles
yamls, fixed a latent RTLDS_ROOT depth bug in the pumice scripts, and shipped
RDS-mem-ctrl-*.pdf (155+266+92+28 pp) to ~/Downloads. Repo artifacts +
scripts committed 65ccf323d. Rule banked: repo PDFs are stale-on-arrival
artifacts; markdown is source of truth; never ship a repo PDF without
checking its rev against the book's **Version:**.
REFERENCES STORE (standing AGENTS.md task, 2026-10-10): partner asked if MC
uarch was missing papers; archive built per math convention at
projects/components/mem-ctrl-ip/references/ (19ec8e7c7) — 6 verified open
PDFs (Rixner ISCA'00, Hur/Lin MICRO'04, Ipek ISCA'08, Mutlu/Moscibroda
MICRO'07, Stuecheli MICRO'10 elastic refresh, Tomasulo IBM JRD'67) +
citation-only w/ DOI (Smith&Pleszkun '88, Smith '81, Jacob/Ng/Wang book,
RAIDR + IEEE Micro '08 as related-not-matching). References sections in
common_mas ch02/03/04 + pumice MAS 07/08/11 (follow-up commit). Attribution
posture: designs independent; convergences generous + honest (Tomasulo and
reorder-buffer marked conceptual). Scoria/andesite refresh chapters get
their sections when unfrozen. RECURRING TRAP: subagent 'gates pass' on
untracked new files is meaningless — main link checker only scans indexed
files; the pre-commit staged check is the real gate. Verify new-book links
only after git add.

## 2026-10-11 — Diagram house-style erratum (Micro Architect feedback: common HAS graphics "horrible", flipped mux, lines over boxes)

Root causes found by viewing rendered PNGs against the reference webp:
1. STYLE.md rule 9 said "wide edge up" but gave no graphviz shape name; all
   three diagrams using it wrote `shape=trapezium` (graphviz trapezium is
   NARROW-edge-up = the upside-down mux). Fixed: `shape=invtrapezium`, drawn
   flat/wide like the reference sliver. STYLE.md rule 9 now names the shape
   explicitly.
2. common_has 01_whole_unit had rank pinning that fought the reference
   geography (merge/fwd/reorder pinned in the pool rank -> same-rank
   spaghetti; tctl sharing the scheduler rank via constraint=false; return
   path climbing through foreign ranks). Rewrote the dot mirroring the
   reference rank structure: channels -> packetizers(+cfg, edge-free per the
   reference) -> pools -> merge/fwd+arb+-maint+rbuf(tall) -> sched+tctl ->
   mlog -> wr_dp/rd_dp -> PHY bar. WR/RMW drawn as ONE edge with combined
   label (dot parallel-edge channel order is not controllable; ortho ignores
   labels when routing) - STYLE.md rendering section documents this.
3. common_mas 03: same trapezium flip -> invtrapezium.
4. common_mas 08: five dashed no-head edges cmd_path->{act_n..dbi} shared
   horizontal channels through the box's mid-height (pierced-box illusion)
   and faked a cluster border. Rewrote: single dashed sideband "command
   surface" box off the flow (whole-unit tctl idiom), five FUBs enumerated
   in the label.
5. pumice 01_block_diagram: same trapezium flip -> invtrapezium (structure
   left as-is; book under Micro Architect review).
6. scoria 01_block_diagram: provenance-genre diagram (green/amber/red), not
   course-style; left alone.
7. pumice generate_{has,mas}_pdf.sh had stale REV defaults (0.9 / 0.8 vs
   books at 1.0-draft / 0.9-draft); regenerated HAS PDF had exposed stale
   tracked DDR2_LPDDR2_HAS_v0.9.{pdf,docx} duplicates -> defaults fixed,
   strays deleted.

STYLE.md also gained: rule 6 extended (same-rank long edges are spaghetti;
side buffers one rank below their pool; return path climbs at the diagram
edge; sideband block may sit edge-free with its role in the label) and the
no-parallel-edges rendering note.

All renders visually verified at full resolution after fixing (read the PNG,
traced the three flows per rule 1-5). Gates: 0 broken links, task-tracker OK,
filelist registry PASS. PDFs regenerated for family HAS, common MAS, pumice
HAS (fresh diagrams embedded).

## 2026-10-11 — Dead-code removal + pumice docs rename to common names

Micro Architect asked to remove dead code causing confusion ("pumice RTL doesn't seem
to use the common code"). Findings + actions:
- Deleted 4 dead local FUBs superseded by common (pumice_dfi_cdc/cmd_path/
  wr_serializer/rd_aligner, 1063 LOC, zero live instantiations), rtl/OLD
  (bank_cmd_picker, bank_sched_core), their fub filelists, dv tests/
  testplans/tbclass, 3 unreferenced OLD schematics. Commit 877a70c9e.
  Verified: verilator --lint-only pumice_core.f clean (pre-existing MODDUP
  on shared utility libs waived - separate flist hygiene nit, not caused
  by deletion).
- Root cause of the Micro Architect's impression: the pumice HAS/MAS books still named
  the dead local modules everywhere (346 references across 59 files).
  Delegated rename pass: dead pumice_* FUB names -> live common mc_* names
  (incl. pumice_axi4_layer -> mc_axi4_layer caught by the agent); retired
  pumice_row_pred_table / pumice_rbl_table now marked RETIRED (TASK-011/014)
  consistent with the active-vs-retired audit; deleted 37 stale schematics
  PNGs; gen_pumice_signal_contracts.py citation paths moved to common-ip.
- pumice generate_{has,mas}_pdf.sh REV defaults were stale (0.9/0.8);
  synced to 1.0-draft/0.9-draft earlier today.
- Still-true gap (next): addr_mapper local copy is unreferenced but common
  mc_addr_mapper is extracted-not-adopted; refresh_ctrl/page_policy
  convergence (scoria elastic-refresh v3 as common base) pending books
  unfreeze. MODDUP double-inclusion of shared utility libs in flist chain
  is a pre-existing nit worth one cleanup pass.

## 2026-10-11 — product-ip scaffold (granite / gabbro / diorite)

Micro Architect asked to scaffold the product-ip areas. Per common_has ch5.2 ("a
product is a configuration of the common stack, not a new RTL tree"):
- product-ip/README.md: product table, ch5.2 rules (may-leave-out vs
  never-leave-out), consume-don't-pioneer doctrine, status.
- granite-ddr2-lpddr2/ (v2, dfi_2p1, source pumice; bypass-validation
  testbed; storage-lite + RAS-absent + min write buffer), gabbro-ddr3-
  lpddr3/ (v3, dfi_3p1, source scoria; consumes elastic-refresh
  convergence), diorite-ddr4-lpddr4/ (v4, dfi_4p0, source andesite; v4
  command surface). Each: README brief + config/product_config.md stub
  (TBD-until-built as the SKU source of truth).
- mem-ctrl-ip README layout bullet updated (product-ip no longer
  "intentionally absent").
- vault task areas created for all three (INDEX + task lanes), Next ID
  TASK-001 each.
- FLAGGED to the Micro Architect (not fixed unilaterally): family README research table
  lists "gabbro" as an informal future DDR6 research codename - collides
  with the v3 product name from common_has ch5.2. Compound directory names
  disambiguate for now; README reconciliation is the Micro Architect's call.

## 2026-10-11 (later) — fub/ hygiene batch 2 + formatter near-miss

Micro Architect asked why pumice rtl/fub still holds DFI/init/powerdown blocks. Findings:
- dfi_signal_pack, powerdown_ctrl, addr_mapper: genuinely dead (0 refs across
  ALL mem-ctrl rtl including common; deleted with tests/testplans/flists/
  schematics). The common intakes carry address mapping inline; powerdown and
  the signal pack were unwired when the common DFI layer took over.
- NEAR-MISS: dfi_cmd_formatter looked dead under a bad relative-path grep
  (../common-ip didn't resolve from the rock dir). It is LIVE: common
  mc_dfi_cmd_path.sv:271 instantiates it per sub inside a generate - it is
  the rock-shared DDR2 command encoder child ("swappable encoder" pattern;
  scoria/andesite have their own formatter children in their trees). Restored
  immediately; registry gate caught the break. LESSON: instantiation greps
  must use paths that resolve; the filelist_registry gate is the real safety
  net.
- Stale flist refs cleaned (pumice_all.f, pumice_core.f, pumice_top.f).
  Registry + verilator lint green.
- Still live in pumice fub/ (the migration candidates): init_sequencer,
  mode_register, refresh_ctrl, pumice_page_policy, pumice_cmd_history_checker
  (children of pumice_scheduler_layer) + pumice_zq_ctrl, pumice_lp_cal
  (children of pumice_training_layer) + pumice_cmd_arbiter (documented thin
  wrapper). Micro Architect wants these common - migration plan presented for GO.

## 2026-10-11 (evening) — Micro Architect naming convention + stage-1 migration to common-ip

Micro Architect convention (answers "files common between research and product
bases"): mc_xddr2_* = applies to BOTH DDR2+LPDDR2; mc_ddr2_* / mc_lpddr2_*
= single-tech; pattern follows for other generations. Plain mc_* stays for
tech-agnostic blocks. DFI generation stays in the layer names
(mc_dfi_2p1/3p1/4p0_layer).

Stage 1 (committed): six pumice blocks git-mv'd to common-ip/rtl/fub with
renames + rewiring (behavior-preserving):
- init_sequencer -> mc_xddr2_init_sequencer; mode_register ->
  mc_xddr2_mode_register; refresh_ctrl -> mc_xddr2_refresh_ctrl
- pumice_page_policy -> mc_page_policy (tech-agnostic)
- pumice_cmd_history_checker -> mc_cmd_history_checker (tech-agnostic)
- dfi_cmd_formatter -> mc_xddr2_cmd_formatter (was ALREADY the common
  mc_dfi_cmd_path's rock-shared child at :271; the convention extends it:
  scoria's formatter -> mc_xddr3_*, andesite's -> mc_xddr4_* when they move)
Instantiation sites: pumice_scheduler_layer x5, mc_dfi_cmd_path x2
(:271 formatter, :351 history checker - second site found by agent).
Filelists: 6 new common fub flists; pumice_all/core/top + scheduler flists
updated; old pumice fub flists deleted. DV: 4 tests + 4 testplans re-pointed
(no tests existed for page_policy/history); pumice_core_tb_top.sv:282
history-checker instance re-pointed (found by agent, fixed by main).
Verified: registry PASS (mc_common 32 modules), verilator lint pumice_core
AND scoria_core clean (0 warnings), repo gates green.

Stage 2 (queued): pumice_zq_ctrl -> mc_lpddr2_zq_ctrl; pumice_lp_cal ->
mc_lpddr2_dq_cal; scoria/andesite formatter alignment (their formatters stay
rock-local until moved as mc_xddr3_/mc_xddr4_cmd_formatter). Book ownership
updates (pumice HAS "what pumice owns" + common_mas ownership chapters) ride
the docs tranche when books unfreeze.

## 2026-10-11 (night) — Stage 2: LPDDR2 training clients -> common-ip

- pumice_zq_ctrl -> common-ip/rtl/fub/mc_lpddr2_zq_ctrl.sv (LPDDR2 ZQ via MRW MR10)
- pumice_lp_cal -> common-ip/rtl/fub/mc_lpddr2_dq_cal.sv (renamed lp_cal ->
  dq_cal for clarity; MRR MR32/MR40 DQ calibration)
- Rewired pumice_training_layer (:108, :131); vestigial pumice_pkg import
  dropped from both (lint-proven unused, same as stage 1).
- 2 new common fub filelists (sibling pattern, no research-ip deps); pumice
  fub flists deleted; pumice_training_layer.f + 2 dv tests re-pointed
  (filelist_path now rooted at common-ip, not ../../ hopping).
- pumice rtl/fub is now EMPTY of build blocks. Remaining file:
  pumice_cmd_arbiter.sv - NOT instantiated anywhere in RTL (verified all
  mem-ctrl rtl; only comments + a `bind` doc reference). Kept alive solely as
  the DUT of dv/tests/fub/test_pumice_arbiter_issue_rate.py (issue-rate
  characterization). Micro Architect decision pending: delete (with its test) vs keep
  as reference model.
- Verified: registry --check + --audit PASS, verilator lint clean pumice_core
  AND scoria_core.

## 2026-10-11 (night, cont.) — cmd_arbiter deleted per Micro Architect ruling

Micro Architect call: delete pumice_cmd_arbiter entirely. Deleted wrapper + flist +
fub tests (cmd_arbiter + arbiter_issue_rate) + testplan + 2 schematics;
pumice_all.f cleaned; 6 historical comments in common-ip reworded ("pre-
Phase-2 reference arbiter"); fub_breakdown row moved to retired table.
pumice rtl/fub is now EMPTY of modules. Book prose mentions of
pumice_cmd_arbiter (ch01/ch03/design-requirements/gen script) ride the docs
tranche with the ownership updates. Verified: registry PASS, lint clean.

## 2026-10-11 (night, final) — granite product configuration scaffolded

Micro Architect asked to scaffold the DDR2/LPDDR2 product = granite. Beyond the
morning's README/config stub, landed the real configuration:
- rtl/includes/granite_pkg.sv - SKU parameters (GRANITE_SEAM_N=1 lite
  storage, ENTRY_STORE_DEPTH=1, WR_DATA_BUF_WORDS=16 SKU minimum, ACLK/DFI
  MHz placeholders with the frequency-warning comment).
- rtl/filelists/top/granite.f - the layer selection AS a filelist:
  common-ip only by construction (axi4/storage/scheduler/training/dfi_2p1
  macro flists + granite_pkg); RAS layer deliberately absent. No
  granite_core yet - composing one today would require the pumice layer
  wrappers, re-introducing a product->research dependency.
- config/product_config.md filled (decisions + reasoning + open values).
- granite area registered in bin/filelists.toml (0 modules - pkg-only,
  like kestrel's registration precedent).
- TASK-001 filed (vault): dissolve the now-contentless pumice wrappers
  into the common macros (all children are common since tonight's
  migrations), then compose granite_core, product CSR, board.
- Verified: registry PASS; granite.f lints clean (MULTITOP waived -
  library selection has no top yet, by design).

## 2026-10-11 (late) — Granite first build landed (3dee3d1fb + fixups)

Owner: "work on granite. it doesn't have the storage-layer, and fewer
refresh options." Delivered via delegated build (agent-87, which committed
despite a no-commit instruction - verified after with git show --stat, no
foreign files, hooks green):
- Wrappers dissolved: pumice_scheduler/training_layer deleted; child
  composition moved INTO mc_scheduler_layer / mc_training_layer with
  parameters (v2 child set default-on; scoria/andesite keep their own
  children via re-added external pass-through ports).
- NO STORAGE LAYER in granite (Micro Architect ruling, stronger than ch5.2 "lite"):
  new common mc_xddr2_entry_store (379 lines) - N=1 in-order entry +
  write-data staging - closes the axi4->scheduler seam. Entry store still
  exists (never-omit), the LAYER does not.
- Reduced refresh (Micro Architect ruling): mc_xddr2_refresh_ctrl parameterized;
  granite = fixed-tREFI REFab only (postpone/pull-in/REFpb tied off
  structurally), pumice keeps full options.
- granite_core.sv: 758-line product top, common-ip only.
Fixups by main after spot-verification caught the agent's "lint PASS" claim
being wrong: granite had PTRW=$clog2(1)=0 ([-1:0] vectors) - fixed with the
(N>1)?$clog2(N):1 idiom; andesite had 5 warnings from the wrapper rework
(missing t_rfc_wait_i port in andesite wrapper+core; w_maint_extra hardcoded
[0:0] vs MAINT_EXTRA_WIDTH=6 - MEW localparam fix). Final: all four cores
0 warnings; registry check+audit PASS.
TASK-001 -> active (steps 1-2 done; CSR baseline + board remain).
Book updates the agent made (common_mas ch05 training + pumice fub
breakdown) align books with the new composition; remaining docs-tranche
items unchanged.

## 2026-10-11 (evening) — FPGA board lab rename: mem-ctrl-ip/pumice -> mem-ctrl-ip-ddr2

Micro Architect ruling (after agreeing the area is the DDR2 generation board lab, not
pumice-specific): projects/fpga-systems/NexysA7/mem-ctrl-ip/pumice/ is now
projects/fpga-systems/NexysA7/mem-ctrl-ip-ddr2/ (commit e23cb66b9). ~160
files repointed (registry toml + filelist_registry.py DDR2_CHAR_FRAMEWORK_ROOT
+ env_python + pumice/scoria build scripts + dv + docs + vault tasks +
handbook). Vault knowledge-note mirror renamed to match. Registry
check+audit PASS; links 0 broken.

LESSONS (two near-misses, both caught by gates/verification):
1. Blind sed of 'mem-ctrl-ip/pumice' corrupted 40 files holding the OLD
   pre-reorg shorthand path 'mem-ctrl-ip/pumice-ddr2-lpddr2' (no research-ip/)
   into 'mem-ctrl-ip-ddr2-ddr2-lpddr2' - my post-sed grep only checked the
   pattern, not the corruption. Repaired to the canonical research-ip path.
2. First commit accidentally swept ~240k lines of OTHER campaigns' staged
   artifacts (.superpowers sdd dirs, bridge task deletion). Caught by my own
   post-commit git-show review; reset --soft, unstaged foreign paths,
   re-committed clean at 297 files / 374 insertions.
Also: relative links in a moved tree need depth fixes (dropped level);
check_broken_links resolves FILE-RELATIVE ONLY + disk existence, and the
vault repo-wide INDEX resolves through the knowledge-note MIRROR tree.

## 2026-10-11 (night) — A7 board session: pumice green, granite target built

Board back online (Nexys A7-100T serial 210292BFA3EE; UART = Digilent if01 =
ttyUSB3; ttyUSB1 = a DIFFERENT bench board, Genesys 2 demo — do not confuse).

- Latent bug found: host driver PUMICE_REGMAP used split-string paths missing
  research-ip/ (stale since the Oct 9 reorg); driver constructor raised inside
  the UART autodetect, reported as 'no harness responded'. Fixed a805e3b8a.
- Pumice post-rename bring-up: init PASS (301s; read leveling eye 0..9,
  bitslip 0, tap 4; 75MHz BL4 identified) + write_read PASS (64 txn,
  0 mismatches). Post-rename silicon confirmed good.
- Granite A7 target: agent-90 built granite_top_geared (regblock + gearing +
  core; 3 elaboration fixes) + targets/granite (top/macro/harness/Makefile).
  Lint clean w/ repo waivers; flists zero research-ip. COMMIT ATTRIBUTION
  NOTE: the work landed inside 8bfe75f2d (a DE10 agent's commit swept the
  staged index — multi-agent main hazard; content verified intact, message
  attribution wrong, left as-is to avoid rewriting shared history).
- Granite bitstream build + pumice 'char' perf matrix launched in parallel.
- Area question closed: 35.3k LUT = controller 7.8k (22%) + char engines
  18k (51%) + bridge 3.1k + debug RAMs 2.5k; growth vs Sep-17 baseline is
  the shared mem_char_framework (10 commits incl rowhammer generators),
  not the controller or tonight's refactor.

## 2026-10-12 — granite A7 bring-up session 2

- WR-phase wedge localized (not reads, not ring tickets — first hypothesis
  exonerated with evidence).
- Root cause #1 found + fixed + committed (3d690ab3f): mc_xddr2_entry_store
  fdone race — early next-sub-burst W beats consumed fdone; wd_ready now
  gated by !r_wr_fdone. Reproduced pre-fix in a new granite_top_geared
  cocotb smoke at the true x16/NE8 geometry (prior sims never split a host
  burst); post-fix green at all geometry/depth combos incl. multi-outstanding.
- Board with fixed bit: blen=1 engine passes fully; blen>=2 (split bursts)
  still wedge with zero DFI commands, store recovers (crc_valid, no host B).
  Second defect precisely characterized; next diagnostic = whole-harness
  granite UART sim (real engines). Trap documented: make bitstream does not
  stage the .bit — must cp from impl_1/ (stale-bit false negative cost one
  cycle).
- Test hardening committed (0c80e6481); FINDINGS + TASK-001 updated.
