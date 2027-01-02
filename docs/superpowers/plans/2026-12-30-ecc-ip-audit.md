# ECC-IP RTL/DV/Formal Audit Plan

> **For agentic workers:** Execute the audit tasks in order. Steps use checkbox (`- [ ]`) syntax. Keep production RTL, DV, formal sources, and documentation unchanged; repository edits are limited to confirmed tracker findings and the curated audit evidence archive.

**Goal:** Apply the repository's hard-design and test-review audit methods to `projects/components/ecc-ip` and produce reproducible RTL, verification, filelist, regression, coverage, and formal findings.

**Architecture:** Audit `bch` and the shared `reed-solomon` GF/RS layer together because BCH imports the RS field primitives and riBM solver. Combine mechanical checks with manual arithmetic/streaming review, golden-model validation, clean regressions, FULL coverage, and an explicit formal-coverage inventory. File confirmed results in the owning ecc-ip tracker lanes and preserve complete logs in a persistent report archive.

**Tech Stack:** SystemVerilog, Verilator, cocotb/pytest through `make/tests.mk`, Python reference models using `reedsolo`/`galois`, repository filelist and tracker tools.

**Specifications and methods:**
- `GLOBAL_REQUIREMENTS.md`
- `projects/components/ecc-ip/{bch,reed-solomon}/{PRD.md,CLAUDE.md}`
- `vault/handbook/design/INDEX.md` and its reset, valid/ready, memory, static-loop, sizing, filelist, and no-assertions notes
- `vault/handbook/dv/{test-review,running-regressions,coverage,formal,bfm-usage,seeds-and-determinism}.md`
- Existing open `bch BUG-001` for dependency/collection deduplication

## Global Constraints

- Run on `main`; do not create a branch or modify generated/source files.
- Source `env_python` from the repository root before every test sequence.
- Check for active processes before cleaning either DV tree; never race another agent's build.
- Run `make clean-all` before each regression level and verify the clean succeeded.
- Treat tool output as a lead. Confirm every finding against current source and include expected/observed behavior, an exact reproduction, or a named missing scenario.
- Use the RDS-DV framework as golden evidence; do not edit or file findings against it.
- File reproducible defects as `bug`, unresolved anomalies as `issue`, and missing verification/refactors as `task` in the owning component.
- Archive full logs under `reports/ecc-ip-audit/2026-12-31/`; compress large logs without truncating them and verify the archive.

## Review Focus

- Systematic encoding and partial final beats: `keep`/packer behavior across `N % SYMBOLS_PER_BEAT` and `K % SYMBOLS_PER_BEAT` boundaries.
- Decoder safety: blocks with more than `t` errors, mixed error/erasure budgets, and failed post-correction syndrome checks must report uncorrectable without emitting altered data.
- GF and solver arithmetic: primitive polynomial, first root, shortening, negative exponent wrapping, riBM/Euclid equivalence, and BCH odd-syndrome mapping.
- Streaming behavior: valid/payload stability under stalls, block framing, over-long or under-length blocks, reset mid-block, and AXI read/write response handling.
- False-green verification: missing dependency collection, level wiring, zero-count checks, golden-model drift, unexecuted parameter branches, and absent formal properties.

---

### Task 1: Establish the ecc-ip inventory and mechanical baseline

**Files read:** both components' RTL, filelists, DV wrappers, TB classes, Makefiles, trackers, and any formal collateral.

- [ ] **Step 1: Inventory the denominator.** Count modules, packages, filelists, test wrappers, TB classes, parameter profiles, existing findings, and formal units. The initial source scan found 33 SystemVerilog files and 24 test files; reconcile modules and generated wrappers exactly.
- [ ] **Step 2: Check active users and resources.** Inspect processes and free disk before any clean. Existing BCH `.sim_busy` markers are evidence to investigate, not permission to delete a live build.
- [ ] **Step 3: Run mechanical checks.**

```bash
source env_python
python3 bin/filelist_registry.py --check
python3 bin/filelist_registry.py --audit
python3 bin/filelist_registry.py --blindspots
python3 bin/audit_signal_naming_conflicts.py projects/components/ecc-ip/
python3 bin/review/check_test_levels.py projects/components/ecc-ip/bch/dv/tests/fub
python3 bin/review/check_test_levels.py projects/components/ecc-ip/reed-solomon/dv/tests/fub
```

Resolve every reported item manually and record the actual compliant/total counts.
- [ ] **Step 4: Elaborate representative non-default profiles.** Cover RS riBM/Euclid, erasures on/off, packer needed/not needed, non-8-bit symbols, BCH CCSDS/shortened/narrow-sense profiles, and streaming wrappers. Resolve invocation mistakes before treating output as a source finding.

### Task 2: Apply the hard-design audit to all ecc-ip RTL

**Files read:** all 33 ecc-ip SystemVerilog files and imported shared RTL needed to check their contracts.

- [ ] **Step 1: Scan mandatory RTL structure.** Check reset macros and polarity, embedded assertions, unpacked-array syntax, memory hints, reset-free memories, static loop bounds, fixed-width slices/casts, and `r_`/`w_` signal claims.
- [ ] **Step 2: Re-derive arithmetic contracts.** Compare encoder taps, syndromes, solver arrays, Chien position mapping, Forney exponents, erasure logic, and BCH's binary correction path with the PRD and golden models. Check both solver implementations against the same field conventions.
- [ ] **Step 3: Trace streaming and block state.** Derive input/output acceptance, descriptor and FIFO capacity, partial-beat handling, block release, status timing, correction application, over-length framing, and valid/payload stability under stalls.
- [ ] **Step 4: Adjudicate candidates.** Write the exact parameter profile and trigger sequence. Use an existing directed test or counterexample where available; otherwise file an unresolved `issue`, not a style-only bug.

### Task 3: Apply the test-review audit to both DV suites

**Files read:** every `dv/tests/fub/test_*.py`, all project TB/model classes, resolved shared framework dependencies, and actual test filelists.

- [ ] **Step 1: Build complete off-repo review bundles.** Resolve test -> project TB -> shared TB/framework -> RTL filelist chains for BCH and RS separately. Manually correct tool alias/filelist-discovery limitations and record them.
- [ ] **Step 2: Review all seven checklist items.** Check TB separation, TBBase and reset methods, exact test naming, REG_LEVEL grids, exported/varying/consumed TEST_LEVEL, filelist-based RTL, seeds, BFMs, meaningful assertions, positive checker counts, and honest level depth.
- [ ] **Step 3: Validate golden-model credibility.** Run the documented self-checks:

```bash
source env_python
python3 projects/components/ecc-ip/bch/dv/tbclasses/bch_model.py
python3 projects/components/ecc-ip/reed-solomon/dv/tbclasses/rs_model.py
```

Confirm dependencies are declared and installed. Update existing `bch BUG-001` if the collection failure remains; do not open a duplicate.
- [ ] **Step 4: Build a functional coverage map.** Map R1-R4 and the Review Focus cases to directed tests, randomized scenarios, profiles, and checks. Include `e=0`, `e=t`, `e=t+1`, severe `e>t`, erasure boundaries, partial beats, malformed frames, backpressure, reset, both solvers, and encoder-to-decoder loops.
- [ ] **Step 5: Resolve silent-pass candidates.** Require positive counts or a width-safe off-repo mutation that compiles, simulates, and fails for the named reason. Restore/delete scratch material and verify the source tree afterward.

### Task 4: Run clean gate/func/FULL regressions and measure FULL coverage

- [ ] **Step 1: Run both suites from a verified clean state.**

```bash
source env_python
make -C projects/components/ecc-ip/bch/dv/tests clean-all
make -C projects/components/ecc-ip/bch/dv/tests run-all-gate-parallel
make -C projects/components/ecc-ip/bch/dv/tests clean-all
make -C projects/components/ecc-ip/bch/dv/tests run-all-func-parallel
make -C projects/components/ecc-ip/bch/dv/tests clean-all
COVERAGE=1 make -C projects/components/ecc-ip/bch/dv/tests run-all-full-parallel
make -C projects/components/ecc-ip/bch/dv/tests coverage-report
```

Repeat the same sequence for `reed-solomon`.
- [ ] **Step 2: Reconcile counts.** Record collected/passed/failed/skipped/deselected/xfailed counts and wall time. Every test file must collect at every level, and FULL must do deeper work than gate/func.
- [ ] **Step 3: Replay failures deterministically.** Capture `SEED`, `RDS_SEED_BASE`, profile, solver, exact assertion, and Makefile replay command. Separate dependency/collection failures, infrastructure aborts, TB defects, and RTL mismatches.
- [ ] **Step 4: Read coverage qualitatively and quantitatively.** Require nonzero merged reports; record protocol/functional and line figures, distinguish uninstrumented functional coverage from a passing result, and triage uncovered control/arithmetic paths against the functional map.
- [ ] **Step 5: Preserve evidence and remove disposable builds.** Keep complete logs/reports and remove only artifacts created by this audit.

### Task 5: Audit formal coverage and mutation credibility

- [ ] **Step 1: Establish the formal denominator.** Search ecc-ip and the central `formal/` tree for `.sby`, harnesses, flats, covers, and mutation results. The initial inventory found no ecc-ip formal units; confirm this rather than reporting zero as success.
- [ ] **Step 2: Compare against PRD R6.** Name the missing boundary-accessible properties, including encoder systematic equivalence, decoder post-correction syndromes, no altered output on uncorrectable blocks, valid/payload stability, solver invariants, and BCH odd-syndrome/evenness behavior.
- [ ] **Step 3: Review existing mutation evidence.** Confirm any claimed test mutations named in the component notes still have reproducible evidence. Add only decisive off-repo mutations where a retained silent-pass claim needs one.
- [ ] **Step 4: File findings by kind.** Missing formal properties/harnesses are tasks with exact designs and bounds; unexplained tool results are issues; concrete false-proof behavior is a bug. Do not claim formal verification was run when no units exist.

### Task 6: File findings and verify the deliverable

- [ ] **Step 1: Deduplicate and classify.** Search open/closed items in the owning lane, update existing open records where appropriate, and link shared GF/riBM findings across BCH and RS.
- [ ] **Step 2: Create one tracker item per independently actionable finding.** Include source location, expected behavior, observed evidence, affected profiles, reproduction/missing scenario, and archived log path.
- [ ] **Step 3: Validate indexes and counts.**

```bash
bin/check_task_ids.py --area projects/components/ecc-ip
git diff --check -- vault/tracking/projects/components/ecc-ip
```

- [ ] **Step 4: Archive and verify evidence.** Store complete logs, coverage reports, result summaries, and checksums under `reports/ecc-ip-audit/2026-12-31/`. Explicitly unignore that directory as was done for the cache-ip archive; verify every compressed log against its source and confirm all archive files are visible to Git.
- [ ] **Step 5: Verify the final tree and summarize.** Confirm no new production-source changes. Report per-component gate/func/FULL counts, coverage figures/gaps, formal absence or results, finding IDs/priorities, and every incomplete audit step.

## Completion Criteria

- Every ecc-ip RTL module and DV test/TB chain is accounted for.
- Both suites have clean gate/func/FULL results or reproducible findings with reconciled counts.
- FULL coverage exists and is interpreted against the functional map.
- Formal coverage is explicitly inventoried; no absent proof is described as a pass.
- Every finding is confirmed, deduplicated, indexed, and passes the tracker checker.
- Complete evidence is archived and Git-visible; production sources remain unchanged.

## Assumptions

- The user is carrying forward the cache-ip scope: RTL, DV, regressions, filelists, coverage, and formal; documentation correctness/humanization is excluded.
- Confirmed findings are filed only. RTL, test, tooling, formal, and documentation fixes require separate approval.
- Execution is native in this session, matching the cache-ip audit; no external review rounds are dispatched.
- Existing Makefiles and review tools are the standard execution paths. Blocked or incomplete work is reported explicitly.
