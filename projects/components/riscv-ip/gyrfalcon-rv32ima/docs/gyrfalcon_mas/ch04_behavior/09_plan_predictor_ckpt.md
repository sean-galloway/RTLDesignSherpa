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

# The Predictor and CKPT_RESTORE (Stage 4)

**Built (stage 4).** PRD §4.2, §4.6, G8, G12, G13. `rtl/top/gyrfalcon_core.sv` (fetch, decode, dispatch, the checkpoint ring, execute, commit and the restore), `rv32_bpred` (common-rv32i, `FETCH_W = 2`), `gyrfalcon_rename` (checkpoints), `gyrfalcon_rob` (prediction fields, tail restore), `gyrfalcon_rs` and `gyrfalcon_lsu` (kill). `BP_EN = 1` and `RECOVERY_MODE = CKPT_RESTORE` are the defaults; `RECOVERY_MODE = FLUSH_RESTART` and `BP_EN = 0` build the A/B machines.

## Decisions at review

The Micro Architect's direction (2026-11-29): "follow the choices leading to the best performance." Performance is IPC times clock, so the restore point was chosen by measurement:

- the restore is built from a **registered mispredict**, one cycle after the branch resolves (`RESTORE_REG = 1`), off the ALU's resolve path;
- the **same-cycle restore** is built as a variant (`RESTORE_REG = 0`) and synthesized at G22, to ship only if the cycle it saves per mispredict outweighs the clock it costs.

The same-cycle restore won on both counts and is the default (`RESTORE_REG = 0`); the registered restore stays as the variant. The numbers are under Results.

## Predictor and fetch

- `rv32_bpred` with `FETCH_W = 2`, BTB 32 entries, BHT 256 two-bit counters (peregrine's sizes, P5). Both words of the fetch pair are looked up by `r_pc`.
- **The first predicted-taken word ends what fetch takes.** From offset 0, a taken guess on word 0 takes one word; otherwise two, and a taken guess on word 1 sends fetch to its target. The next PC is the taken word's target, or the next sequential word.
- Each fetch-buffer slot carries the guess: `r_fb_pt` (taken) and `r_fb_npc` (the next PC fetch followed). A kept slot keeps its guess.
- **Training at commit** (G12). The predictor's one update port is driven by the first committing instruction that trains: a branch, JAL or JALR, or anything fetch predicted taken (a stale entry, which the update clears). "Taken" is the committed next PC leaving the fall-through. A wrong-path branch never trains it. When both commit slots would train, slot 1 waits a cycle.

## Decode and dispatch

- **The next PC fetch followed** (`d_pnpc`): a JAL's target, else the guess for a branch or JALR, else the fall-through. It goes to the ROB entry's next PC (overwritten by the ALU's resolution) and the ALU payload.
- **Decode redirect** (`d_redir`). Two cases are repaired at dispatch, without a mispredict:
  - a JAL that fetch did not follow to its target (no guess, or a stale target): fetch restarts at the target, as stage 3 did for every JAL;
  - a non-control instruction that fetch followed on a stale taken guess: fetch restarts at the fall-through.

  A JAL the predictor followed redirects nothing, and the slot behind it (its target) dispatches with it. Slot 1 never dispatches behind a slot 0 that redirects.
- **Checkpoints** (G13, `NUM_CKPT = 4`). A conditional branch or JALR takes one at dispatch; a JAL does not. One per dispatch pair: slot 1 holds when both slots need one. Slot 0 stalls when all four are live.

## Checkpoints

A ring in program order (`r_ck_head`, `r_ck_tail`):

- **Taken** at dispatch, at the tail. `gyrfalcon_rename` copies the speculative map and the free-list head as they stand after the branch's own rename: after slot 0, or after both slots when the branch is in slot 1 (a JALR allocates its rd). The ring copies the store-buffer tail after the branch (a slot-0 store is older than a slot-1 branch).
- **Freed** when the branch commits (the ROB entry's `ckpt` bit), at the head.
- **Cut back** by a restore to the restoring branch's own checkpoint. That checkpoint stays until the branch commits, since it can no longer mispredict and the ring frees in order.
- **Emptied** by a flush.

The ROB tail needs no checkpoint: it returns to the branch's own index + 1.

## Resolution and restore

- Each ALU resolves a branch or JALR against `d_pnpc` (`o_mispredict`); a JAL never mispredicts there. `o_resolve` is a mispredict completing this cycle, with an aligned target (a misaligned one traps at the head instead).
- **Two in one cycle:** the older (by ROB age from the head) wins.
- **The same-cycle restore** (`RESTORE_REG = 0`, the default): the winner restores in its resolution cycle.
- **The registered variant** (`RESTORE_REG = 1`): the winner is captured in `r_mp_*` unless it is younger than the restore happening this cycle (it is then on that restore's wrong path and is dropped). The restore happens the next cycle. An older mispredict resolving in a restore cycle is captured and restores after it (nested).
- **The restore**, in one cycle:
  - the speculative map and the free-list head take the checkpoint, so every register a younger instruction popped returns to the free list;
  - the ROB tail becomes the branch's index + 1; the store-buffer tail takes its checkpoint;
  - station entries, the ALU execute registers, the multiplier, the divider (cancelled), and the LSU's A and B stages drop instructions younger than the branch; older ones carry on;
  - the replay-wait bits clear (a load that waited on a dropped store would otherwise wait for a drain that never comes);
  - the checkpoint ring is cut back;
  - the fetch buffer empties, fetch restarts at the resolved next PC, and dispatch holds for the cycle.
- **Busy bits need no restore.** A register the restored map names is either written or has an older producer still in flight. A freed register is set busy again when it is next allocated.
- **At commit,** a mispredicted branch commits normally: nothing flushes, the recovery is done. Behind a slot-0 mispredict, slot 1 waits a cycle only in the registered variant, where in the restore cycle it can be a wrong-path instruction about to be removed (and under `FLUSH_RESTART`, where the head flushes). In the default the restore came at least a cycle earlier, so slot 1 is on the right path and commits. A mispredict in slot 1 commits there. The trap, `mret` and `fence.i` paths keep `FLUSH_RESTART` at the head in both modes.

## FLUSH_RESTART with the predictor

The same front end, decode redirect and training. A mispredict flushes at commit as in stage 1; no checkpoints are built.

## Verification

- Every stage 1-3 suite (the riscv-tests battery, riscv-arch-test, the directed programs, the M stress) runs in both recovery modes.
- The M directed program's test 4 now serializes first and makes its branch wait on a load and an ALU chain, so the wrong-path divide is running when the branch resolves. The required event is the divider's `cancel` while busy: a flush under `FLUSH_RESTART`, the restore under `CKPT_RESTORE`.
- **Predictor streams** (`test_gyrfalcon_predictor.py`): peregrine's stress streams and a generated hazard program on four builds (`CKPT_RESTORE`, the registered variant, `FLUSH_RESTART`, no predictor):
  - **Prediction model** (`bpred_check.check_commit_trained`): every retired prediction must equal the model's after some prefix of the committed updates within the in-flight window, and every mispredict flag must match its prediction and outcome.
  - **Stale entries:** in the rewritten-code streams, the stale guess is fetched once, repaired at decode, and gone or corrected on the next pass.
  - **Retire-trace equivalence** (G8): every build retires the same architectural trace on every program.
  - **Performance:** the predictor wins on every loop and aliasing stream in both modes; `CKPT_RESTORE` takes no more cycles in total than `FLUSH_RESTART`.
- **Random streams:** five cells, namely the default, the registered variant, `FLUSH_RESTART`, the scalar build, and the stage-3 machine. Two new generator shapes:
  - a loop with a JAL and a parity branch in its body;
  - a burst of four to six branches waiting on one divide.

  The stage-4 cells must reach:
  - a predicted-taken fetch, a followed JAL, a decode redirect and a mispredict;
  - under `CKPT_RESTORE`: a restore, a checkpoint-full stall, two mispredicts resolving in one cycle, a younger mispredict dropped behind a restore (registered variant only), a nested older restore, and a restore that cuts the store buffer.
- Fourteen planted bugs in the new logic (Chapter 5).

## Results

- **Gate:** FULL from a clean build, 108/108 with no reruns (36 tests at gate, func and full): every stage 1-3 suite in both recovery modes, the predictor suite on four builds, and five random-stream cells.
- **Retire-trace equivalence:** every build retired the same architectural trace on every predictor program, and the five stream cells retired identical traces on the 40 seeds `SEED = 2026` runs.
- **Mutation:** all fourteen planted bugs caught (Chapter 5).
- **Cycles** (HAS Chapter 5): on the random streams, the default takes 14.8% of the stage-3 machine's cycles off, almost all of it from restoring at resolution; the predictor alone saves 2.0% on random branches. On peregrine's predictor streams it halves the cycles of the loops.
- **The restore point.** Same `SEED`, same programs, two-wide, measured OOC at G22 (xc7a100t-1, 0.2 ns uncertainty):

| Restore | Stream cycles | Predictor-stream cycles | Routed period (ns) | M instructions / s |
|----------------------------------|---------:|---------:|--------------:|------------:|
| Registered (`RESTORE_REG = 1`) | 280,167 | 117,724 | 25.42 | 19.8 |
| Same cycle (`RESTORE_REG = 0`) | 268,843 | 113,040 | 25.05, 26.07 | 21.0, 20.1 |

: The restore-point A/B

The same-cycle restore saves a cycle per mispredict, and its clock is the registered one's within placement noise (two routed runs of the default, 1 ns apart): the worst path in both builds is commit decode into wakeup and select, and the restore is on neither. It ships as the default; the registered restore stays as a build option with its own cells (`ckpt_reg`, `w2_reg`).
- **Clock:** 38 to 40 MHz, against a 75 MHz floor that G22 reports and does not chase (HAS Chapter 5).
- **Slot-1 wait relaxed:** the default no longer holds slot 1 behind a mispredicted slot 0 (the mutant that removes the wait everywhere fails only the flush and registered cells). Measured: 29 fewer stream cycles and one fewer predictor-stream cycle, because the right-path work behind a restored branch is rarely done when the branch reaches the head. Kept because it is correct and removes logic, not for speed. The second routed period above is this build.
