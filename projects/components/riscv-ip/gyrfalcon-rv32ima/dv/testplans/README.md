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

# gyrfalcon-rv32ima testplans

Functional testplans for the rung's modules. A `verified` scenario names the test function that checks it; a `not_implemented` scenario is a gap. `covers_lines` are hand-picked per scenario (physical line numbers of `rtl_file`) and move when the RTL is edited.

## Inventory

| Testplan | Module | Test file(s) | Scenarios | Verified | Not impl. |
|---|---|---|---|---|---|
| gyrfalcon_core_testplan.yaml | gyrfalcon_core | test_gyrfalcon_battery.py, test_gyrfalcon_arch.py, test_gyrfalcon_directed.py, test_gyrfalcon_mext.py, test_gyrfalcon_stream.py, test_gyrfalcon_predictor.py, test_gyrfalcon_vs_peregrine.py, test_gyrfalcon_drill_fixture.py, test_gyrfalcon_sys.py | 29 | 24 | 5 |
| gyrfalcon_top_testplan.yaml | gyrfalcon_top | test_gyrfalcon_sys.py, test_gyrfalcon_stream.py | 10 | 9 | 1 |
| gyrfalcon_rename_testplan.yaml | gyrfalcon_rename | test_gyrfalcon_directed.py, test_gyrfalcon_stream.py | 6 | 5 | 1 |
| gyrfalcon_rob_testplan.yaml | gyrfalcon_rob | test_gyrfalcon_directed.py, test_gyrfalcon_stream.py, test_gyrfalcon_battery.py | 6 | 5 | 1 |
| gyrfalcon_lsu_testplan.yaml | gyrfalcon_lsu | test_gyrfalcon_directed.py, test_gyrfalcon_sys.py, test_gyrfalcon_battery.py | 10 | 8 | 2 |
| Total | | | 61 | 51 | 10 |

## What each plan covers

- `gyrfalcon_core_testplan.yaml`: Two-wide out-of-order RV32IMA core with rename, ROB, reservation stations, LSU and recovery (RECOVERY_MODE).
- `gyrfalcon_top_testplan.yaml`: Cached system build around gyrfalcon_core.
- `gyrfalcon_rename_testplan.yaml`: Register rename: speculative and committed maps, free list, checkpoints (tested through the core).
- `gyrfalcon_rob_testplan.yaml`: Reorder buffer (tested through the core).
- `gyrfalcon_lsu_testplan.yaml`: Load/store unit with store buffer (tested through the core).

## JUnit naming

`test_function` is the exact cocotb test name, which is the JUnit XML testcase name. Every parameter cell of a wrapper reports the same name, so a scenario does not say which cell ran; the description does where it matters.

## Rollup

```bash
source env_python
python3 bin/cov_utils/functional_coverage_tracker.py \
    --testplans-dir projects/components/riscv-ip/gyrfalcon-rv32ima/dv/testplans \
    --results-dir projects/components/riscv-ip/gyrfalcon-rv32ima/dv/tests --report
python3 bin/cov_utils/verify_testplan_coverage.py <testplan.yaml> <coverage.dat>
```

## Running the tests

```bash
source env_python
cd projects/components/riscv-ip/gyrfalcon-rv32ima/dv/tests
make clean-all && make run-all-gate-parallel
```
