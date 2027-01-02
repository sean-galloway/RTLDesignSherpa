# Fabric-Gen-IP Correctness Audit Implementation Plan

> **For agentic workers:** REQUIRED SUB-SKILL: Use `superpowers:executing-plans` to implement this plan task-by-task. Steps use checkbox (`- [ ]`) syntax for tracking.

**Goal:** Produce a reproducible correctness audit of `projects/components/fabric-gen-ip/`, with executed evidence, adjudicated findings, and an evidence bundle at `reports/fabric-gen-ip-audit/2027-01-01/`.

**Architecture:** Audit the generator and emitted fixtures separately, then independently verify DV, formal, regeneration, documentation, and dispatch. Snapshot the shared working tree, run component-owned clean regressions and focused probes, and keep all experimental outputs in the audit bundle. Do not change product RTL, generators, DV source, specifications, or generated source during the audit.

**Tech Stack:** Python, SystemVerilog/SVH, cocotb/cocotb-test, pytest, Make, Verilator, Verible, SymbiYosys, sv2v, Z3/Bitwuzla/Aiger, Jinja2, Graphviz, Pandoc/LibreOffice, Git and SHA-256 manifests.

**Spec:**
- `GLOBAL_REQUIREMENTS.md`, `CLAUDE.md`, `projects/components/CLAUDE.md`
- `projects/components/fabric-gen-ip/bridge/{PRD.md,CLAUDE.md,bin/GENERATOR_ARCHITECTURE.md,docs/bridge_has/,docs/bridge_mas/,docs/bridge_gas/}`
- `projects/components/fabric-gen-ip/delta/{PRD.md,CLAUDE.md,README.md,QUICK_START.md,docs/delta_has/,docs/delta_mas/,docs/delta_gas/}`
- `projects/components/fabric-gen-ip/lattice-apbx-xbar/{PRD.md,CLAUDE.md,README.md,docs/lattice_has/,docs/lattice_mas/,docs/lattice_gas/}`
- `vault/tracking/projects/components/fabric-gen-ip/bridge/INDEX.md` and `delta/INDEX.md`
- Eight formal units under `formal/bridge/` and `formal/apbx_xbar/`

## Global Constraints

- Before every regression level: `source env_python`, then `make clean-all && make run-all-{gate,func,full}-parallel`; never bare `pytest`.
- Require both a zero exit code and explicit collected/passed/failed/skipped/xfailed counts; empty or stale runs are failures.
- Preserve every pre-existing edit and active session. Use isolated audit build roots where supported and check disk/memory before long runs.
- Never hand-edit generated source. Regenerate into `reports/fabric-gen-ip-audit/2027-01-01/scratch/` or a scratch copy of the component, then compare against the checked-in output.
- For bridge generator changes, the required production rule is `cd projects/components/fabric-gen-ip/bridge/bin && make regen`; audit regeneration must not delete source collateral.
- Every module must have a `.f` filelist registered in `bin/filelists.toml`; registry coverage and lint-master coverage are separate checks.
- Work on `main`; do not create branches or commits unless separately requested.
- No emojis in documentation. Findings require file/line anchors and a concrete failure scenario or explicit coverage limitation.
- Only report files, audit scripts/evidence, and owning tracker items may be added or modified.

## Review Focus

- **Address decode and protocol routing:** addresses at base, last valid byte, unmapped, overlapping or wrapped windows; every AXI3/AXI4/AXI5/APB/APB5/WB4 path and subtractive response must reach the intended slave. Tasks 2, 4, and 6 cover regressions and focused witnesses.
- **Transaction identity and ordering:** same-ID ordering, per-ID response routing, outstanding limits, remap reuse, read interleaving and W-owner stability must not misroute or deadlock. Tasks 2, 4, and 6 cover the appropriate suites and probes.
- **Packet/grant/reset/CDC behavior:** grant persistence, valid/ready stability, backpressure, packet atomicity, clock ratios and reset draining must hold under contention. Tasks 2, 4, and 6 cover dynamic scenarios and rejected/accepted leads.
- **Generator and fixture consistency:** configuration validation, filelist ownership, generated-source freshness, and test/TB generation must be reproducible from clean inputs. Task 3 performs full scratch regeneration and mechanical checks.
- **Verification and dispatch quality:** actual grid dimensions, level semantics, skipped checks, formal coverage, documentation freshness, and global dispatch inclusion must be explicit. Tasks 2, 4, 5, and 7 measure and report them.

## File Structure

- Create: `reports/fabric-gen-ip-audit/2027-01-01/audit-plan.md` — approved scope and interpretation rules.
- Create: `reports/fabric-gen-ip-audit/2027-01-01/final-audit-report.md` — self-contained verdict and findings.
- Create: `reports/fabric-gen-ip-audit/2027-01-01/progress.md` — commands, results, adjudications, rulings and rejected leads.
- Create: `reports/fabric-gen-ip-audit/2027-01-01/{baseline,manifests,notes,logs,coverage,scripts,scratch}/` — snapshots, inventories, reviews, raw results, reproduction utilities, and regenerated collateral.
- Create only for new confirmed findings: items under `vault/tracking/projects/components/fabric-gen-ip/<component>/{bug,issue}/open/`, with corresponding lane and area indexes.
- Modify no product RTL, generator, DV source, documentation source, generated source, or existing generated book/figure.

### Task 1: Baseline and Complete Inventory

- [ ] Record HEAD, full and scoped `git status`, scoped diffs, tool versions, available disk/memory, RDS-DV fingerprint, and SHA-256 hashes for all scoped files.
- [ ] Inventory bridge, delta, and lattice RTL generators, all 712 RTL source files, generated fixtures, filelists, DV roots, testplans, formal units, documentation/books/diagrams, trackers and global dispatch files.
- [ ] Separate generator-owned files, generated fixtures, hand-written support RTL, and `deprecated/` collateral; never treat deprecated modules as production regressions.
- [ ] Check for active simulations in scoped directories before cleaning and preserve all unrelated changes and artifacts.
- [ ] Write `baseline/` and `manifests/` and reconcile the inventory against the tree.

### Task 2: Review Specifications, Generator, RTL, DV, and Trackers

- [ ] Review bridge address decoding, subtractive response, per-width routing, protocol conversion, ID remapping/outstanding tracking, response ordering, grants, CDC, watchdog, sideband and AMBA5 behavior against the PRD/HAS/MAS.
- [ ] Review delta flat AXIS routing, TDEST decode, packet atomicity, backpressure, optional TSTRB/TWAKEUP/check signals, mesh cell integration and the required CXS-before-AXIS regeneration ordering.
- [ ] Review lattice APB4/APB5 command/response composition, arbitration persistence, address decode, version gating, PWAKEUP, parity boundary and decode-miss behavior.
- [ ] Audit DV structure and checking: TBBase/required methods, BFM use, direct protocol driving, scoreboards, timeout/seed determinism, level grids, skipped or discarded verdicts, and whether tests observe the claimed behavior.
- [ ] Reproduce the premises of open bridge TASK-000 template (no real open work), delta DELTA-011 (level-3 routing) and DELTA-013 (multi-path failover), and existing closed bridge defects relevant to the audit.
- [ ] Record leads in `notes/` as confirmed, rejected with evidence, or unresolved; classify RTL, generator, DV, documentation, generated collateral, formal, dispatch, or tooling issues.

### Task 3: Regeneration, Lint, and Mechanical Checks

- [ ] Run and preserve:
  ```bash
  python3 bin/filelist_registry.py --check
  python3 bin/filelist_registry.py --audit
  python3 bin/filelist_registry.py --blindspots
  ```
  Resolve each scoped `.f` and compare module ownership and lint-master membership, including generate-gated variants.
- [ ] Run `bin/audit_signal_naming_conflicts.py` over the three RTL roots and adjudicate real binding conflicts from false positives.
- [ ] For each component, run clean `make -C <component>/rtl clean-all && make -C <component>/rtl lint-all`; add targeted Verilator elaboration for every generated configuration not reached by the master lint closure.
- [ ] Regenerate all bridge fixtures and test/TB collateral into scratch using `bridge/bin` generation commands, including every `bridge_batch.csv` entry and `--generate-tests`; compare generated files by hash and inspect for stale or missing output.
- [ ] Regenerate delta flat variants, mesh outputs in the required CXS-then-AXIS order, and lattice variants into scratch. Compare hashes and check configuration validation failures for illegal parameters.
- [ ] Render every DOT/PNG pair into scratch, compare bytes, and inspect each rendered image at full resolution for traceable flows, labels, and current organization.
- [ ] Regenerate the current HAS/MAS/GAS DOCX/PDF books for all three components with explicit current revisions; normalize dates/title-page whitespace before comparing bodies. Treat `Archived/` books as historical.
- [ ] Run Markdown-link, documentation port/example, testplan-reference, generated-source `--check`, and applicable testplan coverage checks. Do not invent percentages or fabricate formal coverage.
- [ ] Audit root `Makefile`, `projects/components/Makefile`, `test_environments.toml`, `formal/Makefile`, and unified coverage dispatch for fabric-gen inclusion and stale paths.

### Task 4: Execute Clean Local Regressions and Coverage

- [ ] For bridge, delta, and lattice, run each level independently with logs preserved outside cleaned test directories:
  ```bash
  source env_python
  make -C projects/components/fabric-gen-ip/<component>/dv/tests clean-all
  make -C projects/components/fabric-gen-ip/<component>/dv/tests run-all-gate-parallel
  make -C projects/components/fabric-gen-ip/<component>/dv/tests clean-all
  make -C projects/components/fabric-gen-ip/<component>/dv/tests run-all-func-parallel
  make -C projects/components/fabric-gen-ip/<component>/dv/tests clean-all
  make -C projects/components/fabric-gen-ip/<component>/dv/tests run-all-full-parallel
  ```
  Use bounded workers appropriate for the shared host and record them. Capture exit code, wall time, exact grid dimensions, seed bases, pass/fail/skip/xfail/rerun counts, and raw logs.
- [ ] Confirm bridge's generated test levels, monitor-stress scenarios, channel-specific variants, AMBA5 sideband cases, protocol converters and performance checks actually execute; preserve per-test logs between cleans.
- [ ] Confirm delta's AMBA5 example and mesh tests run, including multicast, flow-control, QoS, CDC, counters and route-table cases. Distinguish the base flat generator's missing suite from the mesh's implemented suite.
- [ ] Confirm every lattice variant and its directed timing, mixed-version, parity and decode-miss scenarios execute.
- [ ] Run fresh FUNC coverage with `COVERAGE=1`, then `coverage-report` and applicable testplan verifiers. Preserve raw `.dat` files and merged reports in `coverage/` before subsequent cleans.
- [ ] Reproduce failures with their exact seed and clean isolated build root. Separate design assertion failures from compile/elaboration, collection, infrastructure, disk, timeout, and stale-artifact failures.

### Task 5: Formal Verification and Integration Checks

- [ ] Verify every committed formal flat is current: `formal/bridge/bridge_id_remap/bridge_id_remap_flat.v`, `formal/bridge/bridge_wr_rate_buf/bridge_wr_rate_buf_flat.v`, and other generated flats; regenerate and compare without modifying source.
- [ ] Run every configured task in all eight units: `bridge_1x2_rd` (prove/prove_bmc/cover), `bridge_id_remap` (prove/bmc/cover), `bridge_wr_rate_buf` (prove/cover), and all five APB crossbar units (prove/prove_bmc/cover as declared). Record engine, depth, runtime, witness and result; treat timeout as unproven, never as pass/fail.
- [ ] Use isolated working directories for concurrent proof runs and retry solver-sensitive cases independently. Check cover points for vacuity and inspect counterexamples.
- [ ] Inspect direct consumer filelists and integration seams for fabric bridges. Do not rerun external consumer suites wholesale or claim physical-board correctness.
- [ ] For credible high-severity static leads not covered by existing suites, add a minimal probe under `scripts/`, use RDS-DV BFMs for protocol traffic, and preserve the exact witness. Keep mutations in scratch with clean builds per iteration and restore all source/caches afterward.
- [ ] Do not run physical-board programming or new Vivado implementation. Historical timing/utilization results remain historical documentation evidence only.

### Task 6: Adjudicate, Track, and Deliver the Audit

- [ ] Reproduce and classify every failure as production RTL, generator, DV/model, specification, generated collateral, formal/tool infrastructure, integration/dispatch, or unresolved. State expected versus observed behavior and avoid promoting coverage gaps into functional defects.
- [ ] File each new confirmed defect or unresolved anomaly in the owning `vault/tracking` area using `bin/check_task_ids.py --next <lane path>`; include reproduction, seed, expected/observed behavior, evidence paths and cross-links. Validate the tracker afterward with `bin/check_task_ids.py --area projects/components/fabric-gen-ip`.
- [ ] Write `final-audit-report.md` with cutoff/scope, inventory, regression and board matrices, coverage/formal limits, confirmed findings ordered by severity, rejected leads, positive checks, limitations, and prioritized follow-up.
- [ ] Re-hash all scoped source files and compare against baseline. If HEAD or shared sources moved, produce a scoped diff and rerun affected checks before assigning results to the final cutoff.
- [ ] Remove audit-created temporary products that are not evidence, retain required raw logs/reproduction inputs, generate `SHA256SUMS`, and verify the report's referenced evidence exists.
- [ ] Request one independent final review of the plan, report, evidence and rulings. Address critical/important findings and record any deferred minors.
- [ ] Finish with `git status` and a bundle consistency check. Report red, missing, blocked and nonconvergent checks explicitly; do not give an unqualified correctness sign-off while material evidence is incomplete.

## Verification

The audit is complete when all three components have complete inventories and explicit GATE/FUNC/FULL dispositions; every formal task has a result; all regeneration and mechanical checks have logs; every finding is reproduced or labeled as a limitation; the final source fingerprint proves product sources match the cutoff; and the independent review and bundle verification pass.

## Assumptions

- “Audit” means a full correctness and evidence audit, with no product fixes in the same pass.
- The current working tree is the target, including pre-existing edits; all are fingerprinted and preserved.
- No physical FPGA board testing or new Vivado implementation is included.
- External consumers are inspected only at integration seams; external RAPIDS, DMA, cache, delta, math, converter, and VexRiscv internals are not wholesale re-audited.
- `deprecated/` files are historical collateral, not current production modules.
