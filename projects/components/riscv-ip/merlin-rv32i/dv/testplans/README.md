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

# merlin-rv32i testplans

Functional testplans for the rung's modules. A `verified` scenario names the test function that checks it; a `not_implemented` scenario is a gap. `covers_lines` are hand-picked per scenario (physical line numbers of `rtl_file`) and move when the RTL is edited.

## Inventory

| Testplan | Module | Test file(s) | Scenarios | Verified | Not impl. |
|---|---|---|---|---|---|
| merlin_core_testplan.yaml | merlin_core | test_merlin_core.py, test_merlin_core_regression.py, test_merlin_hazards.py, test_merlin_rv32ui.py, test_merlin_fuzz.py, test_merlin_arch.py, test_merlin_drill_fixture.py, test_merlin_halts.py | 35 | 33 | 2 |
| merlin_hazard_testplan.yaml | merlin_hazard | test_merlin_hazard.py | 9 | 9 | 0 |
| merlin_if_id_testplan.yaml | merlin_if_id | test_merlin_pipe_regs.py | 7 | 6 | 1 |
| merlin_id_ex_testplan.yaml | merlin_id_ex | test_merlin_pipe_regs.py | 7 | 6 | 1 |
| merlin_ex_mem_testplan.yaml | merlin_ex_mem | test_merlin_pipe_regs.py | 7 | 6 | 1 |
| merlin_mem_wb_testplan.yaml | merlin_mem_wb | test_merlin_pipe_regs.py | 7 | 6 | 1 |
| Total | | | 72 | 66 | 6 |

## What each plan covers

- `merlin_core_testplan.yaml`: 5-stage pipelined RV32I core: fetch, forwarding, interlocks, branch resolve, MEM/WB, halt and RVFI.
- `merlin_hazard_testplan.yaml`: Forwarding selects, load-use stall and EX flush (unit level).
- `merlin_if_id_testplan.yaml`: IF/ID pipeline register (unit level).
- `merlin_id_ex_testplan.yaml`: ID/EX pipeline register (unit level).
- `merlin_ex_mem_testplan.yaml`: EX/MEM pipeline register (unit level).
- `merlin_mem_wb_testplan.yaml`: MEM/WB pipeline register (unit level).

## JUnit naming

`test_function` is the exact cocotb test name, which is the JUnit XML testcase name. Every parameter cell of a wrapper reports the same name, so a scenario does not say which cell ran; the description does where it matters.

## Rollup

```bash
source env_python
python3 bin/cov_utils/functional_coverage_tracker.py \
    --testplans-dir projects/components/riscv-ip/merlin-rv32i/dv/testplans \
    --results-dir projects/components/riscv-ip/merlin-rv32i/dv/tests --report
python3 bin/cov_utils/verify_testplan_coverage.py <testplan.yaml> <coverage.dat>
```

## Running the tests

```bash
source env_python
cd projects/components/riscv-ip/merlin-rv32i/dv/tests
make clean-all && make run-all-gate-parallel
```
