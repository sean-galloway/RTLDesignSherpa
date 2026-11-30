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

# Verification Hooks and Coverage

The plan is the HAS, Chapter 7; this chapter is how the DV reaches into the machine.

## Built (stage 1)

| Item | Path |
|------|------|
| DV top | `dv/tb/gyrfalcon_tb_top.sv`: peregrine_tb_top's memory (combinational fetch, registered data read, byte strobes, backdoor loader) |
| TB class | `dv/tbclasses/gyrfalcon/gyrfalcon_tb.py`: `GyrfalconTB`, peregrine's `PeregrineTB` loaded by path, with the out-of-order memory check and `rob_idx` in each beat |
| Batteries | `dv/tests/test_gyrfalcon_battery.py`: peregrine's `battery.py` loaded by path; rv32ui and rv32mi |
| Directed | `dv/tests/test_gyrfalcon_directed.py` with `programs/rename_basic.s`, `programs/mem_basic.s` |
| Waves | `dv/tests/GTKW/gyrfalcon_tb_top/gyrfalcon_tb_top.gtkw`: fetch / dispatch, rename and the map table, the ROB, both CDBs, the stations, the LSU, commit |

: Stage-1 DV

### Internal signals the directed suite counts

| Event | Signal(s) |
|-------|-----------|
| ROB full with the free list empty | `u_rob.free_cnt == 0 && u_rename.free_cnt == 0` |
| Store-to-load forward | `u_lsu.w_ld_fwd` |
| Partial-overlap replay | `u_lsu.w_ld_replay` |
| Load held by an unknown store address | `u_lsu.w_addr_wait != 0` |
| Store buffer full | `u_lsu.sq_full` |
| Mispredict | `rvfi_valid[0] && rvfi_bp_mispredict[0]` |
| Out-of-order completion | a completion port names an entry other than the head while the head is not done |

: Coverage events

`w_addr_wait` exists for this count (it is not used by the logic). Each directed program must reach its events at every `mem_wait` rate, or the run fails.

### Mutation (stage 1)

| Mutant | Caught by |
|--------|-----------|
| Forward from the oldest overlapping store | `mem_basic` test 2; rv32ui `ld_st` |
| No speculative-map restore on flush | rv32mi `lw-misaligned` |
| Loads ignore the older-store-address rule | `mem_basic` test 4 (after it was strengthened to a two-load pointer chase) |

: Stage-1 mutants

### Mutation (stage 2)

| Mutant | Caught by |
|--------|-----------|
| No ALU0 hold (an M result overwrites ALU0's completion) | `m_basic.s`; rv32um |
| Divider eligibility ignores the op about to start (two starts) | `m_basic.s`, mext |
| mulh drops rs2's sign | rv32um |
| The divider consumes while the product has CDB0 | `m_basic.s` test 3, after the collision sweep was rebuilt on a dependent-multiply chain (the first sweep never produced the collision) |

: Stage-2 mutants

### Mutation (stage 3)

Each mutant ran the func regression from a clean build: 34 cells (17 tests at gate and func). Every one failed the two-wide random-stream cell at both levels. The scalar stream cell builds no second slot, so it sees only the fetch-buffer mutant.

| Mutant | Cells failed | Also caught by |
|--------|--------------|----------------|
| No intra-pair source bypass | 32 | every two-wide cell |
| Slot 1 pops `r_head + 1` whatever slot 0 allocates | 28 | every suite but the mext latency test |
| No intra-pair old-mapping bypass (wrong register freed) | 30 | every two-wide cell but arch-test Zifencei |
| Slot 1 commits a mispredicted branch (no flush) | 16 | rv32ui, rv32mi, rv32um, `mem_basic`, mext |
| One store commit a cycle (slot 1's store never drains) | 7 | rv32ui, rv32mi, `mem_basic`, mext at func |
| The station's second insert port takes port 0's entry | 32 | every two-wide cell |
| The fetch buffer keeps the wrong slot after a single dispatch | 34 | every cell, both widths |
| Slot 1 dispatches behind a JAL | 11 | rv32ui, rv32mi, arch-test, mext |
| Slot 0 wins the committed map on the same rd | 8 | rv32ui, rv32mi, rv32um, mext |
| Two memory operations in one dispatch pair (one LS insert lost) | 14 | rv32ui, rv32mi, arch-test, `mem_basic`, `rename_basic`, mext |

: Stage-3 mutants

### Random streams (stage 3, G18)

`dv/tbclasses/gyrfalcon/stream_gen.py` and `dv/tests/test_gyrfalcon_stream.py` (Section 4.8). Seeded constrained-random RV32IM streams that always terminate (forward control flow, bounded loops), locked against spike at retire on the two-wide build and the scalar A/B, with the RVFI operand shadow. Seeds are logged per stream; at func and full every other seed runs under `mem_wait`. The two-wide cell counts the stage-3 cases off internal signals and must reach each:

| Event | Signal(s) |
|-------|-----------|
| Dual dispatch | `w_fire == 2'b11` |
| Intra-pair bypass | a dual dispatch with `u_rename.w_byp1[1]` or `u_rename.w_byp2[1]` |
| Same-rd pair | a dual dispatch with `u_rename.w_bypd[1]` |
| Both ALU ops to one station | a dual dispatch with `w_to_alu0 == 2'b11` or `w_to_alu1 == 2'b11` |
| Buffer slot kept | `w_fire == 2'b01` with `r_fb_v == 2'b11` |
| Memory pair split | the same, with both slots memory operations |
| Dual commit | `c1_commit` |
| Dual store commit | `u_lsu.sq_commit == 2` |

: Stage-3 coverage events

The spike comparison is the (pc, insn, rd, value, memory) stream peregrine's lockstep checks. A full-field golden diff from an interpreter is not built: spike plus the operand shadow covered every mutant below.

## Planned
- **Targeted formal** (after stage 6): properties in an external `formal/gyrfalcon/` harness (no assertions in the RTL), each mutation-checked: in-order commit, precision, recovery correctness in both modes, free-list conservation (every physical register in exactly one of the free list, the committed map, or an in-flight old mapping), bounded liveness of the head, SC failure and reservation granularity.
