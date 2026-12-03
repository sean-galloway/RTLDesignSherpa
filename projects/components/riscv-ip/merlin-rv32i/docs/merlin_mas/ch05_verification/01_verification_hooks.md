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


# Verification

## Suite

The merlin suite lives in `dv/tests/` (Pattern B), runs on Verilator through cocotb, and is driven from the area Makefile (`make clean-all && make run-all-{gate,func,full}-parallel`). Every pytest wrapper is parametrized over the gate / func / full levels. Two testbench tops carry the unit tests; the core tests run on `merlin_tb_top`, which puts `merlin_core` on one unified memory array (combinational instruction read, registered data read, a backdoor write port for loading programs, `mem_wait` exposed).

| File | Cocotb tests | DUT | What it checks |
|------|--------------|-----|----------------|
| `test_merlin_pipe_regs.py` | 1 | `merlin_pipe_regs_tb_top` | All four pipeline registers: capture, stall, flush, flush over stall |
| `test_merlin_hazard.py` | 1 | `merlin_hazard_tb_top` | The forwarding and load-use matrix of `merlin_hazard`, including x0, `rd_wen = 0`, port B, and the used / unused field cases of ISSUE-001 |
| `test_merlin_core.py` | 3 | `merlin_tb_top` | Golden-trace lockstep: x0 discard and back-to-back dependent ALU ops; one vector per OP / OP-IMM op plus LUI / AUIPC; `mem_wait` pulsed mid-load (no double request, no double retire) |
| `test_merlin_core_regression.py` | 4 | `merlin_tb_top` | A load behind an ALU op; load-use at distances 0 / 1 / 2 (retire cycles pinned); `mem_wait` parking a load in WB with a follower in MEM; the CSR stub forwarding 0 |
| `test_merlin_hazards.py` | 9 | `merlin_tb_top` | The directed hazard suite: forwarding matrix (both producer stages x both operands), load-use matrix, branch after ALU, store-data forwarding, flush during a load-use stall, JALR forwarding, back-to-back taken branches, load to branch (distance 1 / 2, rs1 / rs2, JALR, retire gap 3), unread fields that alias the load's rd |
| `test_merlin_rv32ui.py` | 1 | `merlin_tb_top` | All 42 `rv32ui-p-*` images: pass / fail by the riscv-tests convention, plus spike lockstep |
| `test_merlin_arch.py` | 1 | `merlin_tb_top` | riscv-arch-test 3.10.0 `rv32i_m/I` signatures against spike and Sail (which must agree): 3 tests at gate, all 39 at func and full |
| `test_merlin_fuzz.py` | 1 | `merlin_tb_top` | Constrained-random RV32I streams against the golden interpreter (every RVFI field) and spike: 5 committed seeds at gate, 25 at func, 200 at full |
| `test_merlin_drill_fixture.py` | 1 | `merlin_tb_top` | Runs every core_drills pack program and holds RVFI beats and per-cycle probes against the browser app's committed fixture |

: merlin DV suite (22 cocotb tests)

The golden-trace checks (`MerlinTB.check_trace`) compare every RVFI beat with `RV32IInterpreter`, kestrel's ISA model; the halt check compares `halt_cause` and the halting PC; further checks pin the first PC, `rvfi_order` without gaps, x0 never written, and single retirement of every PC in the directed programs. The directed programs and what each exercises are listed in `dv/tests/programs/README.md`.

## Formal

`formal/merlin/riscv-formal/` runs the riscv-formal checks on a flattened `merlin_core` (sv2v from the core's own filelist) with `RISCV_FORMAL_ALIGNED_MEM`: one `insn_*` check per RV32I instruction (37) plus `reg`, `pc_fwd`, `pc_bwd`, `liveness` and `unique`, 42 in all, with bitwuzla. The wrapper drives `mem_wait` from a free input limited to runs of two cycles, so every check sees held cycles. The insn checks start after the reset synchronizer releases and check at depth 10; liveness and unique run to depth 30.

## What Is Not Covered

| Gap | Consequence | Suggested check |
|-----|-------------|-----------------|
| `halt_cause` after the first halt cycle | Checked: `MerlinTB.run_to_halt` holds `halt_cause` constant and `rvfi_trap` low over `post_halt_cycles` (merlin-rv32i BUG-001) | -- |
| `dmem_wstrb` while `dmem_req` is low | A memory that wrote on strobes alone would corrupt memory under `mem_wait`; the TB memory gates on `dmem_req` | A protocol check that the memory model, not the core, is responsible for, or gate the strobes |
| A registered-read instruction memory | `merlin_tb_top` reads `imem_addr` combinationally; `imem_addr_next` is unconnected in every bench | One bench on a registered instruction memory addressed by `imem_addr_next` |

: Coverage gaps

## Observability

| Hook | Where | Use |
|------|-------|-----|
| RVFI | `merlin_core` ports | The retire trace every test and the formal checks consume |
| GTKWave save file | `dv/tests/GTKW/merlin_tb_top/merlin_tb_top.gtkw` | Groups: halt, fetch, pipeline-regs, hazard, ex-branch, data-memory, regfile-write, retire-rvfi. Run a test with `WAVES=1` |
| Figure harness | `docs/figures/merlin_fig_tb.sv`, `docs/gen_merlin_figures.py` | Per-cycle trace of the stage occupancy, stalls, flushes and ports; draws the behavior chapters' grids and waveforms |
| Signal contracts | `docs/merlin_signal_contracts.xlsx`, `docs/gen_merlin_contracts_kmaps.py` | Interface contracts and the decision tables, with a citation gate against the RTL |
| core_drills | `bin/apps/core_drills/` | The browser stage viewer and hazard quiz, whose merlin model is held to this RTL by the drill-fixture test |

: Verification hooks

## Signal-Contracts Workbook

`docs/gen_merlin_contracts_kmaps.py` writes `docs/merlin_signal_contracts.xlsx` from a Python mirror of the RTL expressions, each quoted with its `file:line`; the run fails if any quote no longer matches the RTL, or if an invariant excludes nothing or everything. Two runs give identical bytes.

| Sheet | Kind | Content |
|-------|------|---------|
| Clock Reset, Instruction Port, Data Port, Halt, RVFI | Contract | One table per top-level interface: signal, width, direction, driver, legal behavior, invariant, notes |
| Pipe Regs | Contract | The stall / flush / payload contract of the four pipeline registers |
| D fwd select | Decision | `fwd_a` over six terms, one invariant |
| D load-use | Decision | `stall_lu` over seven terms (with `if_id_q.valid`, which the RTL omits), two invariants; cover identical to the RTL |
| D load-to-branch | Decision | `stall_ldbr` over six terms; cover identical |
| D flush | Decision | The three effective flushes; covers smaller than the RTL by a redundant `~mem_wait` |
| D pc mux | Decision | `pc_d` priority |
| D halt | Decision | `halt_now`, `halt`, the cause source, `halt_cause_q`, `rvfi_valid`; with `halt_q = 1` every row holds the cause |
| D wb select | Decision | `wb_rd_wdata` |
| D rd write | Decision | `wb_rd_wen_eff`; cover identical |
| D store strobes | Decision | Every legal `dmem_wstrb` pattern |
| D ls misalign | Decision | `ls_misalign`; cover smaller than the RTL by literals an invariant makes redundant |

: Workbook sheets

---

**Last Updated:** 2026-11-29
