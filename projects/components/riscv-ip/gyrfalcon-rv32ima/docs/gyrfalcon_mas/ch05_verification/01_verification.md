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

### Predictor and recovery (stage 4)

| Item | Path |
|------|------|
| Recovery axis | the batteries, arch-test, directed and mext suites run every cell on both builds, `ckpt` (`RECOVERY_MODE = 1`) and `flush` (0); each build has its own work directory |
| Predictor check | `dv/tbclasses/gyrfalcon/bpred_check.py`: every retired prediction must equal the commit-trained `rv32_bpred` model after some prefix of the committed updates, within 40 beats; every mispredict flag must match its own prediction and outcome |
| Predictor suite | `dv/tests/test_gyrfalcon_predictor.py`: peregrine's predictor streams and a generated program on four builds (`ckpt`, the default; `ckpt_reg`, the registered variant; `flush`, `bp0`); identical architectural digests across builds, no more mispredicts than `bp0`, the loop streams faster than `bp0`, `ckpt` no slower than `flush` in total |
| Stream cells | `w2` (the default), `w2_reg` (the registered-restore variant), `w2_flush`, `w1` (scalar) and `w2_s3` (the stage-3 machine), each locked against spike, with per-seed architectural digests |

: Stage-4 DV

The stream cells with the predictor must reach each predictor event; the `CKPT_RESTORE` cells must also reach each recovery event:

| Event | Signal(s) |
|-------|-----------|
| Predicted-taken word ends the take | `w_fb_take != 0 && w_last_t` |
| JAL followed to its target | a dispatching slot with `d_jal_ok` and no `d_redir` |
| Decode redirect | `w_dec_redirect` |
| Mispredict | `rvfi_valid && rvfi_bp_mispredict` |
| Restore | `w_rs_v` |
| Checkpoints full | `r_fb_v[0] && d_ckpt[0] && ck_full` |
| Two mispredicts resolve together | `g_alu[0].o_resolve && g_alu[1].o_resolve` (two-wide cells) |
| A younger mispredict dropped | a restore while `w_res_rob` is younger than `w_rs_rob` (the registered variant only) |
| Nested restore | a restore older than the previous one, while that one is still in the ROB |
| Restore kills a store-buffer entry | `u_lsu.r_sq_tail != u_lsu.kill_sq_tail` at a restore |

: Stage-4 coverage events

### Mutation (stage 4)

Each mutant ran the func regression from a clean build on the shipped default (the same-cycle restore), with no reruns: 72 cells (36 tests at gate and func). Every mutant failed the predictor suite. The `ckpt` cells are the default; `ckpt_reg` and `w2_reg` are the registered-restore variant.

| Mutant | Cells failed | Caught by |
|--------|--------------|-----------|
| M11 The restore leaves the free-list head where it is | 18 | ckpt rv32ui / rv32mi / rv32um, mext, predictor, the `w2`, `w2_reg` and `w1` stream cells |
| M12 The checkpoint misses slot 0's allocation in the same cycle | 19 | as M11 |
| M13 The stations ignore the kill | 23 | ckpt rv32ui / rv32um, `m_basic`, `mem_basic`, mext, predictor, streams |
| M14 The store-buffer tail is not cut back | 15 | ckpt rv32ui, `mem_basic`, mext, predictor, streams |
| M15 The ROB tail is cut one entry past the branch | 30 | every ckpt battery and directed program, mext and its latency test, predictor, streams |
| M16 A younger op enters execute in the restore cycle | 18 | ckpt batteries, mext, predictor, streams |
| M17 A restore does not cancel the M unit | 9 | `m_basic` (test 4's cancel event), mext, predictor, the `w2` and `w2_reg` stream cells (operand shadow) |
| M18 Training drops the predicted-taken bit (a stale entry is not cleared) | 2 | the predictor suite only (stale-entry check) |
| M19 The registered restore keeps a younger mispredict | 4 | the registered variant only: predictor (`ckpt_reg`), `w2_reg` |
| M20 The restore select picks the younger of two | 9 | ckpt rv32ui, predictor, streams |
| M21 The checkpoint ring is not cut back | 4 | predictor (performance: no faster than no predictor); the gate stream cells, by a coverage miss |
| M22 A pair's second word follows slot 0's target | 27 | rv32ui / rv32mi in both builds, mext and its latency test in both, predictor, every predictor stream cell |
| M23 No decode redirect on a stale taken guess | 2 | the predictor suite only (its aliasing streams) |
| M24 Slot 1 commits behind a mispredicted slot 0 | 18 | the flush builds (batteries, `mem_basic`, mext), predictor, `w2_flush`, `w2_s3`, `w2_reg` |

: Stage-4 mutants

Four are caught narrowly:
- **M23** gives a wrong architectural result, but only when a non-control word hits a BTB entry. The random streams almost never produce that; the predictor suite's stale-entry stream does.
- **M18** leaves the stale entry in place, and the stale-entry check sees it predicted again.
- **M21** is architecturally correct. Killed checkpoints stay allocated until the next flush, so dispatch stalls on a full ring. Only the suite's performance assertion catches it; the gate stream cells fail on a coverage miss (no two mispredicts resolved together on those seeds), not a catch.
- **M19** can act only in the registered variant, so only its two cells see it.

M24 removes the slot-1 wait in every build, and fails no same-cycle cell. In the default, a mispredicted branch reaches the head at least a cycle after its restore, so nothing behind it in slot 1 is on the wrong path. The RTL now keeps the wait only under `FLUSH_RESTART` and the registered variant; M24, rerun on that RTL, fails the same 18 cells.

An earlier run on the registered default had three flush cells fail spuriously: the ckpt and flush builds of a level shared a work directory. The work directories are now per build (the handbook's test-runner note records the failure).

## Planned
- **Targeted formal** (after stage 6): properties in an external `formal/gyrfalcon/` harness (no assertions in the RTL), each mutation-checked: in-order commit, precision, recovery correctness in both modes, free-list conservation (every physical register in exactly one of the free list, the committed map, or an in-flight old mapping), bounded liveness of the head, SC failure and reservation granularity.
