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

# gatling-rv32i testplans

Functional testplans for the rung's modules. A `verified` scenario names the test function that checks it; a `not_implemented` scenario is a gap. `covers_lines` are hand-picked per scenario (physical line numbers of `rtl_file`) and move when the RTL is edited.

## Inventory

| Testplan | Module | Test file(s) | Scenarios | Verified | Not impl. |
|---|---|---|---|---|---|
| gatling_core_testplan.yaml | gatling_core | test_gatling_core.py, test_gatling_rv32ui.py, test_gatling_arch.py, test_gatling_fuzz.py | 11 | 8 | 3 |
| gatling_mem_bram_testplan.yaml | gatling_mem_bram | test_gatling_mem_bram.py | 9 | 6 | 3 |
| gatling_regfile_testplan.yaml | gatling_regfile | test_gatling_regfile.py | 5 | 4 | 1 |
| gatling_xcell_testplan.yaml | gatling_xcell | test_gatling_xcell.py | 11 | 8 | 3 |
| gatling_tetrad_testplan.yaml | gatling_tetrad | test_gatling_tetrad.py, test_gatling_xcell.py | 4 | 2 | 2 |
| Total | | | 40 | 28 | 12 |

## What each plan covers

- `gatling_core_testplan.yaml`: Barrel RV32I core, one instruction per context per rotation window.
- `gatling_mem_bram_testplan.yaml`: Banked instruction/data BRAM with AXI4-Lite load port and per-context status.
- `gatling_regfile_testplan.yaml`: Per-context register file in block RAM (unit level).
- `gatling_xcell_testplan.yaml`: Xcell custom-0 unit: POP/PUSH, FLUSH, KICK/WAIT, CFG (tested in the tetrad).
- `gatling_tetrad_testplan.yaml`: gatling_core with Xcell, four cells with memories and ALU.

## JUnit naming

`test_function` is the exact cocotb test name, which is the JUnit XML testcase name. Every parameter cell of a wrapper reports the same name, so a scenario does not say which cell ran; the description does where it matters.

## Rollup

```bash
source env_python
python3 bin/cov_utils/functional_coverage_tracker.py \
    --testplans-dir projects/components/riscv-ip/gatling-rv32i/dv/testplans \
    --results-dir projects/components/riscv-ip/gatling-rv32i/dv/tests --report
python3 bin/cov_utils/verify_testplan_coverage.py <testplan.yaml> <coverage.dat>
```

## Running the tests

```bash
source env_python
cd projects/components/riscv-ip/gatling-rv32i/dv/tests
make clean-all && make run-all-gate-parallel
```
