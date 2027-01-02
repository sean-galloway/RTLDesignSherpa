# ISSUE-003: Compute-engine specifications contain contradictory interface and status claims

**Priority:** P2
**Status:** open -- 2026-12-31
**Owner:** TBD

## Anomaly

- ALU-INFER PRD §4 says the seam has no error signal, while the same PRD and MAS define `err_opcode`. Its lane-independence invariant exempts only MAC, although REDUCE has an intentional cross-lane fold. Verification text still places tests in cell and refers to a SERV monitor plane.
- Cell PRD links the ALU MAS at the old cell-local location rather than the sibling `alu-infer` component.
- HIVE control testplan says RTL is unwritten and marks all scenarios blocked, while CN-01..03 pass and CN-04 is non-gating known-issue behavior. CN-07 reports a randomized clock period without applying it.
- Component status text can be read as though cell already instantiates the ALU, but cell TASK-002 correctly records that integration as future work.

## Expected investigation

Reconcile the normative interface, lane invariants, test locations, monitor architecture, implemented/planned status, and testplan statuses with the current tree. Do not count deferred functionality as verified. Found by the compute-eng-ip audit; CN-04 and the missing FULL levels remain covered by existing hive TASK-000 and cell BUG-001.
