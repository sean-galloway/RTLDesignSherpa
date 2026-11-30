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

# Where Each Block Is Verified

## Map

The shared blocks are verified in three places: the unit tests in this area, the `rv32_*` unit tests that stayed in peregrine's `dv/tests/` (where their TB classes and the models they share with peregrine's core-level tests live), and the consumers' own suites and proofs, which exercise every block in context. Paths are relative to `projects/components/riscv-ip/` unless they start at `formal/`.

| Block | Unit test | Formal | In context |
|-------|-----------|--------|------------|
| `rv32i_pkg` | Through decode's | - | Every core |
| `rv32i_decode` | `common-rv32i/dv/tests/test_rv32i_decode.py`: `cocotb_test_rv32i_decode` (defaults), `cocotb_test_rv32i_decode_ext` (`M_EXT=1`, `ZICSR=1`) | riscv-formal of kestrel, merlin, gatling, peregrine | rv32ui batteries; riscv-arch-test on kestrel, merlin, gatling, peregrine; gyrfalcon battery and directed tests in spike lockstep |
| `rv32i_imm_gen` | `test_rv32i_decode.py`: `cocotb_test_rv32i_imm_gen` | Same | Same |
| `rv32i_alu` | `test_rv32i_decode.py`: `cocotb_test_rv32i_alu` | Same | Same |
| `rv32_csr_pkg` | - | - | peregrine, gyrfalcon |
| `rv32_csr` | None (tested in its cores) | `formal/peregrine/core_props` (commit precision: a CSR write is followed by the retire of a non-trapping CSR instruction naming it; trap entry by a trap beat from the same PC; interrupt lines free) | peregrine `test_peregrine_battery` (rv32mi), `test_peregrine_irq`, `test_peregrine_mext` (interrupt latency over a running M instruction), `test_peregrine_buserr`; gyrfalcon `test_gyrfalcon_battery` (rv32mi), `test_gyrfalcon_directed` |
| `rv32_mdu` | `peregrine-rv32im/dv/tests/test_rv32_mdu.py` (`MUL_DSP` 0 and 1) | `formal/peregrine/mdu_ref` (each of the eight operations against the reference function; cover); riscv-formal with `RISCV_FORMAL_ALTOPS` | peregrine `test_peregrine_mext`, rv32um battery, riscv-arch-test `rv32i_m/M` |
| `rv32_bpred` | `peregrine-rv32im/dv/tests/test_rv32_bpred.py` (`(BP_EN, FETCH_W)` = (1,1), (0,1), (1,2)) | - (riscv-formal checks the core's architectural results with the predictor in) | peregrine `test_peregrine_predictor` (BP_EN A/B), `test_peregrine_bpred_fixture` |
| `rv32_icache` | `peregrine-rv32im/dv/tests/test_rv32_icache.py` (`FETCH_W` 1 and 2) | `formal/peregrine/top_props` (`ap_i_fetch_word`) | peregrine `test_peregrine_sys`, `test_peregrine_buserr`, riscv-arch-test cached cells |
| `rv32_clint` | `peregrine-rv32im/dv/tests/test_rv32_clint.py` (`MTIME_DIV` 1 and 3) | `formal/peregrine/top_props` (CLINT live, its responses in the D-side queue) | peregrine `test_peregrine_sys` (`clint_basic`) |
| `rv32_uc_axi` | None | `formal/peregrine/top_props` (D-side shadow queue) | peregrine `test_peregrine_sys`, `test_peregrine_buserr` |
| `rv32_axi4_arb` | `peregrine-rv32im/dv/tests/test_rv32_axi4_arb.py` (three masters; harness `peregrine-rv32im/dv/tb/peregrine_axi4_arb_th.sv`) | `formal/peregrine/top_props` (as the fabric port) | peregrine `test_peregrine_sys` and every cached-build test |

: Verification map

The `FETCH_W = 2` cells of `test_rv32_bpred` and `test_rv32_icache` are the only place the fetch-pair builds are exercised: no core instantiates them yet (the overview chapter).

## Running

Every suite runs through its area Makefile, clean first, never a bare pytest (`vault/handbook/dv/running-regressions.md`):

    source env_python
    cd projects/components/riscv-ip/common-rv32i/dv/tests
    make clean-all && make run-all-func-parallel
    cd ../../../peregrine-rv32im/dv/tests
    make clean-all && make run-all-func-parallel

The peregrine Makefile runs the `test_rv32_*` unit tests together with the core-level tests. The formal targets are `make -C formal/peregrine/mdu_ref prove` (and `cover`), and the `riscv-formal`, `core_props` and `top_props` directories beside it; each core's riscv-formal suite lives under `formal/<core>/riscv-formal`.

## The riscv-arch-test Harness

`common-rv32i/dv/arch_test/rv32_arch_test.py` is the shared riscv-arch-test (RISC-V International's architectural suite, pinned 3.10.0) signature compare for every RV32 core. It builds each `rv32i_m/<EXT>` test twice (the DUT environment and the suite's spike reference environment), requires spike and Sail to agree on the golden signature (two independent models, or the test is an error, not a pass), hands the DUT image to a core's runner, and compares the signature region word for word. A core that halts on `ecall` links with `dut_model/model_test.h`; a core that traps (peregrine) runs the reference build to its `tohost` store. The core-specific test files are `kestrel-rv32i/dv/tests/test_kestrel_arch.py`, `merlin-rv32i/dv/tests/test_merlin_arch.py`, `gatling-rv32i/dv/tests/test_gatling_arch.py` and `peregrine-rv32im/dv/tests/test_peregrine_arch.py` (cells `M` and `Zifencei`, cacheless and cached, `MUL_DSP` 0 and 1). Method: `vault/handbook/dv/riscv-arch-test.md`.

## Contracts Workbook

`docs/gen_common_rv32i_contracts_kmaps.py` emits `docs/common_rv32i_signal_contracts.xlsx`: a contract sheet per block interface and decision tables for the key decisions (decode's SYSTEM-privileged cause selection and M-extension row; the CSR file's interrupt-pending, cause priority and update priority; the M unit's control next state and operation decode; the predictor's `pred_taken`, counter update and BTB write / kill; the I\$ stall / fault / invalidate / miss decision and fill exit; the arbiter's AW / W gating and W-ownership register; the CLINT's write-versus-tick priority; the uncached port's next state). Every expression is quoted verbatim from the RTL with its file and line, and the generator fails if a quote no longer matches. Method: `vault/handbook/design/signal-contracts-and-kmaps.md`.

    source env_python
    python3 projects/components/riscv-ip/common-rv32i/docs/gen_common_rv32i_contracts_kmaps.py

## Open Findings

Found while writing this book and the workbook against the RTL (2026-11-29). Neither is a measured failure; both are recorded here so a consumer does not assume the opposite.

| Block | Finding | Where | Consequence |
|-------|---------|-------|-------------|
| `rv32_axi4_arb` | `m_axi_wvalid` cannot rise until the AW handshake has completed (`r_w_busy`). AXI4 §A3.3.1 forbids a master from waiting for `AWREADY` before asserting `WVALID` and lets a slave wait for `WVALID` before `AWREADY`. | `rv32_axi4_arb.sv`, the `m_axi_awvalid`, `r_w_busy` and `m_axi_wvalid` assignments | A fabric slave that waits for W before accepting AW deadlocks. Not exercised: the unit test's slave BFM, the formal harness ("W after AW") and peregrine's fabric memory all accept AW first. A slave BFM that holds `AWREADY` until `WVALID` would settle it. |
| `rv32_clint` | A write to either half of `mtime` suppresses the whole increment that cycle, not only the half written; the source comment says "for the half it writes". | `rv32_clint.sv`, the `mtime` update | `mtime` loses one tick per write that coincides with a tick (every write at `MTIME_DIV = 1`). Harmless to the RV32 update sequence; the comment overstates the behavior. |

: Open findings against the shared RTL

---

**Last Updated:** 2026-11-29
