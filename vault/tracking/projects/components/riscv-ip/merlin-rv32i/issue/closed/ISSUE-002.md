# ISSUE-002: the kestrel book's merlin teaser lists load-use = 1 bubble and taken = 2 but leaves out the load-to-branch interlock

**Priority:** P4
**Status:** closed 2026-11-28 (fixed)
**Owner:** Claude (owner, 2026-11-28: "Finish merlin")

## What

Since merlin TASK-004 (7c7adbde1, 2026-11-21), a branch or JALR whose source
is a load waits. A load directly ahead costs 2 bubbles: load-use, then
`stall_ldbr`. A load one instruction between costs 1. The DV pins both
(`test_merlin_hazards.py`, retire gap 3 in both cases), and so does the
core_drills merlin fixture.

Where it is written down:

- The merlin MAS ch04 load-use chapter (`04_load_use_interlock.md`) describes
  it, with both costs.
- The merlin HAS ch05 performance chapter names it in a placeholder sentence
  ("one more bubble").
- The kestrel book's teaser (`kestrel-rv32i/docs/simplified_rv32i/
  ch07_costs_and_the_next_rung/02_merlin_teaser.md`) predates it. It gives
  the load-use interlock as one stall and taken branches as two, and says
  nothing about a load feeding a branch.

The teaser is the bridge readers use into merlin and into the core_drills
stage viewer. The drill follows the RTL, so a reader with the teaser in hand
sees a bubble the book never mentioned.

Related: the raw-field load-use stall (merlin ISSUE-001) is in no document.

## Open question

Does the teaser get a sentence now, or does this wait for the planned merlin
book? The kestrel book is unreleased and stays at its current revision either
way, with no bump.

## Resolves into

A one-paragraph edit to the teaser and a rebuild at its current revision, or a
recorded no-action until the merlin book exists.

## Resolution

The teaser gets the sentence now. `02_merlin_teaser.md` gains a
load-to-branch bullet (two bubbles for a load directly ahead, one for a load
with one instruction between, and why: the branch operands never take load
data, keeping load-align out of the redirect path), and the load-use bullet
now says the stall needs a real read of the register (the ISSUE-001 rule:
the fields of LUI, AUIPC and JAL and an I-type's rs2 field are immediate
bits). The numbers are the ones `test_merlin_hazards.py` and the MAS ch04
load-use chapter pin.

`SIMPLIFIED_RV32I_v0.1.docx/.pdf` rebuilt with `generate_pdf.sh` at v0.1, no
bump; the PDF text carries both bullets.
