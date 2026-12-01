# SPDX-License-Identifier: MIT
# SPDX-FileCopyrightText: 2026 sean galloway
#
# RTL Design Sherpa - Industry-Standard RTL Design and Verification
# https://github.com/sean-galloway/RTLDesignSherpa
#
# Module: bpred_check
# Purpose: gyrfalcon's retire-trace check of the predictor (TASK-001 stage
#          4, PRD G12): every retired prediction equals the rv32_bpred
#          model's after some prefix of the committed updates, and every
#          mispredict flag matches its own prediction and outcome.
#
# Documentation: projects/components/riscv-ip/gyrfalcon-rv32ima/PRD.md
# Subsystem: riscv-ip/gyrfalcon-rv32ima
#
# Author: sean galloway
# Created: 2026-11-30

"""Commit-trained predictor check.

gyrfalcon writes the predictor at commit (G12), one instruction a cycle, in
program order, so the model replays the retire trace.  Unlike peregrine's
check (``bpred_model.check_trace``, which knows EX timing), a lookup here
happens at fetch, an unknown number of commits before the instruction
retires: the state it saw is the model after the updates of some prefix of
the trace.  That prefix ends at or before the instruction itself and
starts no earlier than ``window`` beats back (what can be in flight ahead of
a fetched instruction: the ROB, the fetch buffer, and a margin).  A
prediction is accepted if one of those states gives it, so a wrong-path
branch that trained, an update written twice or lost, or a stale lookup
older than the window, all fail.

What trains (the RTL's rule): a committed, non-trapping beat that is a
branch, JAL or JALR, or that fetch predicted taken (a stale entry, which the
update clears).  "Taken" is the committed next PC leaving the fall-through.

The mispredict flag (RVFI ``bp_mispredict``) is the ALU's verdict on a
branch or JALR: its next PC differs from the one fetch followed (the guess
target when predicted taken, else the fall-through).  A JAL or a non-control
instruction that fetch followed wrongly is repaired at decode and never
flags; a trapping beat never flags.
"""

from collections import deque
from dataclasses import dataclass, field

from tbclasses.peregrine.bpred_model import BpredModel

OPC_BRANCH = 0x63
OPC_JAL = 0x6F
OPC_JALR = 0x67
MASK32 = 0xFFFF_FFFF


@dataclass
class Verdict:
    beats: int = 0
    control: int = 0
    taken: int = 0
    mispredicts: int = 0
    pred_taken: int = 0
    ambiguous: int = 0
    errors: list = field(default_factory=list)


def check_commit_trained(trace: list, bp_en: bool, window: int = 40,
                         btb_entries: int = 32, bht_entries: int = 256,
                         max_errors: int = 10) -> Verdict:
    """Hold every retired beat's prediction and mispredict flag to the model."""
    v = Verdict()
    model = BpredModel(btb_entries, bht_entries, unknown_counters=True)
    # (prefix length, state): the model after the first `prefix` beats.
    states = deque([(0, model.copy())])
    for k, beat in enumerate(trace):
        v.beats += 1
        pc, insn = beat["pc"], beat["insn"]
        opc = insn & 0x7F
        cond = opc == OPC_BRANCH
        uncond = opc in (OPC_JAL, OPC_JALR)
        trap = bool(beat["trap"])
        got = (bool(beat["bp_pred_taken"]), beat["bp_pred_target"] if beat["bp_pred_taken"] else 0)

        # States older than the window go, except the newest of them (the
        # state that held at prefix k - window).
        while len(states) > 1 and states[1][0] <= k - window:
            states.popleft()
        if bp_en:
            preds = set().union(*(s.predict(pc) for _, s in states))
            preds = {(t, tgt if t else 0) for t, tgt in preds}
        else:
            preds = {(False, 0)}
        v.ambiguous += len(preds) > 1
        if got not in preds and len(v.errors) < max_errors:
            v.errors.append(f"beat {k} pc=0x{pc:08x} insn=0x{insn:08x}: predicted {got}, "
                            f"the model allows {sorted(preds)}")

        nxt = beat["pc_wdata"]
        taken = uncond or (nxt != (pc + 4) & MASK32)
        followed = got[1] if got[0] else (pc + 4) & MASK32
        want_mp = (not trap) and (cond or opc == OPC_JALR) and nxt != followed
        if bool(beat["bp_mispredict"]) != want_mp and len(v.errors) < max_errors:
            v.errors.append(f"beat {k} pc=0x{pc:08x}: mispredict flag {beat['bp_mispredict']}, "
                            f"followed 0x{followed:08x}, next 0x{nxt:08x}, trap {int(trap)}")
        v.control += int((cond or uncond) and not trap)
        v.taken += int(taken and (cond or uncond) and not trap)
        v.mispredicts += int(bool(beat["bp_mispredict"]))
        v.pred_taken += int(got[0])

        if not trap and (cond or uncond or got[0]):
            model.update(pc, cond, uncond, taken, nxt, got[0])
            states.append((k + 1, model.copy()))
    return v
