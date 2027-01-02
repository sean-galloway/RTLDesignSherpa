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

# peregrine-rv32im testplans

Functional testplans for the rung's modules. A `verified` scenario names the test function that checks it; a `not_implemented` scenario is a gap. `covers_lines` are hand-picked per scenario (physical line numbers of `rtl_file`) and move when the RTL is edited.

## Inventory

| Testplan | Module | Test file(s) | Scenarios | Verified | Not impl. |
|---|---|---|---|---|---|
| peregrine_core_testplan.yaml | peregrine_core | test_peregrine_battery.py, test_peregrine_arch.py, test_peregrine_predictor.py, test_peregrine_mext.py, test_peregrine_irq.py, test_peregrine_amber_latency.py, test_peregrine_sys.py, test_peregrine_buserr.py | 25 | 17 | 8 |
| peregrine_top_testplan.yaml | peregrine_top | test_peregrine_sys.py, test_peregrine_buserr.py | 12 | 10 | 2 |
| rv32_bpred_testplan.yaml | rv32_bpred | test_rv32_bpred.py | 6 | 5 | 1 |
| rv32_icache_testplan.yaml | rv32_icache | test_rv32_icache.py | 8 | 7 | 1 |
| rv32_mdu_testplan.yaml | rv32_mdu | test_rv32_mdu.py | 7 | 6 | 1 |
| rv32_clint_testplan.yaml | rv32_clint | test_rv32_clint.py | 4 | 3 | 1 |
| rv32_axi4_arb_testplan.yaml | rv32_axi4_arb | test_rv32_axi4_arb.py | 6 | 5 | 1 |
| Total | | | 68 | 53 | 15 |

## What each plan covers

- `peregrine_core_testplan.yaml`: Pipelined RV32IM_Zicsr_Zifencei core with predictor, M unit, traps and interrupts.
- `peregrine_top_testplan.yaml`: Cached system: core, I$, D$, CLINT, uncached port and AXI4 arbiter.
- `rv32_bpred_testplan.yaml`: BTB and BHT branch predictor (shared block, tested from peregrine dv).
- `rv32_icache_testplan.yaml`: Instruction cache (shared block, tested from peregrine dv).
- `rv32_mdu_testplan.yaml`: Iterative / DSP multiply and divide unit (shared block).
- `rv32_clint_testplan.yaml`: CLINT: msip, mtime, mtimecmp.
- `rv32_axi4_arb_testplan.yaml`: AXI4 arbiter for the cached builds.

## JUnit naming

`test_function` is the exact cocotb test name, which is the JUnit XML testcase name. Every parameter cell of a wrapper reports the same name, so a scenario does not say which cell ran; the description does where it matters.

## Rollup

```bash
source env_python
python3 bin/cov_utils/functional_coverage_tracker.py \
    --testplans-dir projects/components/riscv-ip/peregrine-rv32im/dv/testplans \
    --results-dir projects/components/riscv-ip/peregrine-rv32im/dv/tests --report
python3 bin/cov_utils/verify_testplan_coverage.py <testplan.yaml> <coverage.dat>
```

## Running the tests

```bash
source env_python
cd projects/components/riscv-ip/peregrine-rv32im/dv/tests
make clean-all && make run-all-gate-parallel
```
