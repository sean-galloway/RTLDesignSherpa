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

# kestrel-rv32i Testplans

YAML testplans mapping every kestrel FUB and the core top to the cocotb/pytest
tests that exercise them. Format mirrors the pumice/retro_legacy_blocks
testplan convention so the same coverage rollup applies
(`bin/cov_utils/functional_coverage_tracker.py`).

## Inventory

| Testplan | Module | Test file(s) | Scenarios | Verified | Not impl. |
|----------|--------|--------------|----------:|---------:|----------:|
| `kestrel_regfile_testplan.yaml` | kestrel_regfile.sv | test_kestrel_regfile.py | 5 | 5 | 0 |
| `rv32i_alu_testplan.yaml` (in `common-rv32i/dv/testplans/`) | common-rv32i rv32i_alu.sv | common-rv32i test_rv32i_decode.py | 5 | 5 | 0 |
| `rv32i_imm_gen_testplan.yaml` (in `common-rv32i/dv/testplans/`) | common-rv32i rv32i_imm_gen.sv | common-rv32i test_rv32i_decode.py | 6 | 6 | 0 |
| `rv32i_decode_testplan.yaml` (in `common-rv32i/dv/testplans/`) | common-rv32i rv32i_decode.sv | common-rv32i test_rv32i_decode.py | 13 | 13 | 0 |
| `kestrel_mem_loader_testplan.yaml` | kestrel_mem_loader.sv | test_kestrel_mem_loader.py | 9 | 9 | 0 |
| `kestrel_core_testplan.yaml` | kestrel_core.sv | test_kestrel_{core,branch,ls,rv32ui,mem_loader,fuzz,arch}.py | 20 | 20 | 0 |
| **Total** | | | **58** | **58** | **0** |

CORE-18 (coverage closure) is a make-target flow rather than a JUnit test,
so the tracker cannot match it by node name; see "Functional coverage" below.

## What each plan covers

- **RF (kestrel_regfile)**: plain storage (no reset), write/readback on both ports,
  read-during-write old-value, entry 0 as ordinary storage, independent port addressing
  (attributed to the core-level golden trace, RF-05).
- **ALU (rv32i_alu)**: exhaustive 10-op x 16-value x 16-value golden-model
  sweep including shamt=`b[4:0]`, signed/unsigned compare flags. The flags
  are unconnected inside kestrel_core by design (branch comparator is
  separate) — verified at unit level only.
- **IG (rv32i_imm_gen)**: I/S/B/U/J immediate assembly and sign extension
  with directed ±vectors; B/J LSB-zero rule; plus a SEED-driven randomized
  sweep (625 vectors, opcode+funct3 anchored per format class) against the
  Python `imm_golden`.
- **DEC (rv32i_decode)**: the 48-encoding golden truth table (37 canonical
  RV32I + mret + fence/fence.i + ecall/ebreak + all 6 CSR-stub forms),
  illegal / reserved encodings landing on halt cause 0xF, ecall/ebreak
  causes 1/2. Halt cause 3 (IALIGN) is decode-invisible by design and lives
  in the CORE plan (CORE-13).
- **ML (kestrel_mem_loader)**: AXIL window over both 64 KB regions, per-byte
  wstrb merge, CTRL.run readback/release sequencing, load-mode isolation
  (core_rst_n hold, parked PC, no retirement), core↔dmem cross-mux both
  directions, run-mode observability through the AXIL port, AXIL
  backpressure (bready/rready held low — bvalid/rvalid hold, busy taps,
  no lost beat), run-mode loader-write rejection (post-CTRL.run poison
  write leaves the arrays untouched, B still OKAY), and the golden-trace
  board path (battery images streamed over AXIL with spike lockstep).
- **CORE (kestrel_core)**: ISA classes via golden trace, branches/jumps
  (incl. IALIGN halt cause 3), loads/stores incl. the misaligned-access
  halts (causes 4/5), the system layer (FENCE NOPs, ECALL/EBREAK halt+hold, illegal
  halt, trap-beat shape), RVFI invariants, the 42-image rv32ui battery,
  spike lockstep, the CORE-17 constrained-random fuzz (seeded streams
  vs the interpreter full-field diff plus spike lockstep at every level),
  and the CORE-20 riscv-arch-test signatures.

## JUnit naming convention (observed)

Kestrel's pytest wrappers launch one Verilator build per (cocotb testcase,
test level) cell; each cell writes a cocotb JUnit XML whose testcase
`name` is the **cocotb test function name**, with the pytest module as
`classname`:

```
<testcase name="cocotb_test_kestrel_core_focus" classname="test_kestrel_core" .../>
```

So `test_function` strings in these plans quote the `cocotb_test_*` node
names exactly (e.g. `cocotb_test_kestrel_branch_all`,
`cocotb_test_kestrel_rv32ui_battery`). They match the tracker by exact
name — there are no pytest-parametrized `[case-level]` node names in the
cocotb XML.

Results XML layout: the wrappers set `COCOTB_RESULTS_FILE` to
`dv/tests/logs/results_<testcase>_<level>.xml`. Both `dv/tests/logs/` and
`dv/tests/local_sim_build/` are gitignored — nothing is checked in; every
run regenerates them. The per-cell cocotb XMLs also land one level down at
`dv/tests/local_sim_build/<testcase>_<level>/<rand>_results.xml` with
identical testcase names, so to feed the tracker from a previous local run,
flatten its XMLs first:

```bash
cd projects/components/riscv-ip/kestrel-rv32i/dv/tests
find local_sim_build -name '*_results.xml' -exec cp {} logs/ \;
```

## Rollup

```bash
# From the repo root, after a regression (or after flattening a previous
# local run's XMLs into dv/tests/logs/ as above):
python3 bin/cov_utils/functional_coverage_tracker.py \
    --testplans-dir projects/components/riscv-ip/kestrel-rv32i/dv/testplans \
    --report \
    --results-dir projects/components/riscv-ip/kestrel-rv32i/dv/tests/logs
```

The tracker exists for per-scenario status verification: it matches each
YAML's `test_function` strings against the JUnit XML testcase names and
reports whether the referenced cocotb tests actually ran and passed. Its
functional-coverage percentage shows 0% for these plans — by design, as in
the pumice house: these YAMLs carry no `coverage_points` blocks, so the
tool has no cover data to score. The scenario-level rollup for kestrel is
each YAML's `implied_coverage` block: `scenario_tracked` counts
`status: verified` scenarios and `implied_percentage = tracked /
total_scenarios`. Per-scenario `covers_lines` are generated from the
Verilator `.dat` files by `update_covers_lines.py` (2026-10-20): each
scenario gets the lines of its plan's `rtl_file` that its test's cells
(all levels) covered, so scenarios sharing a test share a list.  Refresh
them after any RTL change, then check with the repo verifier:

```bash
make clean-all && COVERAGE=1 make run-all-full-parallel && make coverage-report
python3 ../testplans/update_covers_lines.py kestrel_core_testplan.yaml   # ... each plan
python3 ../../../../../../bin/cov_utils/verify_testplan_coverage.py \
    ../testplans/kestrel_core_testplan.yaml coverage_data/merged/latest_merged_coverage.dat
```

Last run 2026-10-21: all six plans, 55/55 line-anchored scenarios fully
verified (CORE-18 is the coverage flow itself and carries no lines).  The
hand-written anchors this replaced had drifted: ML-02 matched 0 of its 10
lines, and the core plan's pointed at code that had moved.

## Running the tests

```bash
cd projects/components/riscv-ip/kestrel-rv32i/dv/tests
make list                     # discovered test roots
make run-all-func-parallel    # FUNC regression (gate+func cells)
make run-all-full-parallel    # FULL regression (gate+func+full cells)
```

REG_LEVEL semantics: GATE runs gate cells only, FUNC adds func, FULL adds
full. The rv32ui battery reads TEST_LEVEL inside the sim (gate = 3-image
smoke, func = 42 images + spike lockstep, full = 42 images without
lockstep).


## Functional coverage (CORE-18)

Collection is wired through the central `cov_utils` conftest hook
(`dv/tests/conftest.py`) — the same pattern every other component uses.
To regenerate:

```bash
make clean-all
COVERAGE=1 make run-all-full
make coverage-report
```

Measured 2026-10-21 across all 72 cells (including the CORE-17 fuzz at
full level, 200 streams), from `make clean-all`:

| Metric | Result | House target | Status |
|---|---|---|---|
| Line (Verilator) | 97.8% | 80% | PASS |
| Line — rv32i_alu | 100.0% | — | — |
| Line — kestrel_bram_tb_top | 97.6% | — | — |
| Line — kestrel_core | 100.0% | — | — |
| Line — rv32i_decode | 90.0% | — | — |
| Line — rv32i_imm_gen | 100.0% | — | — |
| Line — kestrel_loader_tb_top | 98.0% | — | — |
| Line — kestrel_mem_bram | 98.6% | — | — |
| Line — kestrel_mem_loader | 98.6% | — | — |
| Line — kestrel_regfile | 100.0% | — | — |
| Line — kestrel_tb_top | 100.0% | — | — |

The lines still at zero are by design: the AXI `prot`/`resp` buses that
never toggle (`resp` is always OKAY, `prot` is ignored) and decode's
unreachable default arms.  The core and ALU are at 100% since the ALU
result became an OR of its rows (no unreachable default arm).

Toggle collection is enabled (`--coverage-toggle`); the house
`merge_testlevel_coverage.py` report tracks line only — toggle numbers
are ad-hoc from `coverage_data/merged/latest_merged_coverage.dat` via
`verilator_coverage`. Known toggle laggards are data-path width toggles
exercised thinly by directed tests; the fuzz's random patterns are the
planned ratchet. Coverage artifacts (`coverage_data/`, `coverage_reports/`,
`local_sim_build/`, `logs/`) are gitignored by design; the numbers above
are the committed record, regenerable with the commands in this section.
