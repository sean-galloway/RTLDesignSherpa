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

# Plan: the Predictor and CKPT_RESTORE (Stage 4)

**Planned (reviewed 2026-11-29).** PRD §4.2, §4.6, G8, G12, G13. Decisions at review are recorded below.

## Predictor

- `rv32_bpred` with `FETCH_W = 2` (built and unit-tested in common-rv32i TASK-004), `BP_EN = 1`, peregrine's sizes (BTB 32, BHT 256). Both slots of the fetch pair are looked up; the first predicted-taken slot ends the pair and fetch continues at its target.
- The guess rides with the instruction (station payload and ROB entry); the ALU compares the resolved next PC with the guess, not with PC + 4.
- **Training at commit** (G12): the predictor's single update port is driven by the committing branch or jump, so a wrong-path branch never trains it. With dual commit, one control-flow instruction updates per cycle: a second branch in the same commit cycle waits a cycle (proposal).

## CKPT_RESTORE

- **Checkpoints** (G13: 4, `NUM_CKPT`): at the dispatch of a conditional branch or a JALR (not a JAL: its target is known at dispatch), copy the speculative map (32 x 6 bits), the free-list head, the ROB tail and the store-buffer tail into a free checkpoint, tagged with the branch's ROB index. Dispatch stalls the next such branch when all four are live. A checkpoint is freed when its branch commits or is discarded.
- **Restore** at resolution (the ALU's mispredict, in the cycle it executes):
  - the speculative map and the free-list head take the checkpoint (every allocation younger than the branch returns to the free list);
  - the ROB tail becomes the entry after the branch; the store-buffer tail its checkpoint;
  - station entries, execute registers, LSU stages and the M unit holding an instruction **younger** than the branch (by ROB age relative to the head) are invalidated; older ones continue;
  - checkpoints of younger branches are freed;
  - fetch redirects to the resolved target.
- **Nested mispredicts.** A redirect from a branch younger than one that already redirected this cycle or earlier (and not yet committed) is discarded, because the older restore already discarded it (PRD §4.2). Two mispredicts in one cycle (two ALUs): the older wins.
- **Busy bits** need no restore: every register the restored map names is either written or still has its (older, surviving) producer in flight.
- Traps still recover the `FLUSH_RESTART` way at the head, in both modes.

## Gate

peregrine's predictor stress streams; recovery suites in both `RECOVERY_MODE`s (a mispredict under every checkpoint count, during a busy M op, nested mispredicts with the younger resolving first); **retire-trace equivalence** between the two modes on every battery and stream, cycle counts aside; the recovery-cycle delta measured for the book.

## Decision at review

Owner, 2026-11-29: "follow the choices leading to the best performance." Performance is IPC times clock, so the choice is made by measurement: the restore is built from a **registered mispredict** (one cycle after resolution), which keeps the restore off the ALU's resolve path, and the same-cycle restore is built as a variant and synthesized. The variant ships only if its cycle saved per mispredict outweighs the clock it costs at G22.
