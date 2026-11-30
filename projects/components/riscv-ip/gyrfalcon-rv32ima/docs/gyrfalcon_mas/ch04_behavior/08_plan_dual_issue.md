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

# Plan: Dual Issue and Dual Commit (Stage 3)

**Planned (reviewed 2026-11-29).** PRD §4.1-4.3, G10, G12, G19. Decisions at review are recorded below.

## Front end

- **Fetch pair** (G12): F1 fetches the 8-byte-aligned pair containing the PC; a PC at offset 4 delivers one instruction. A two-slot fetch buffer (F2) decouples fetch from dispatch, so a pair that dispatches only its first slot does not refetch.
- **Decode** of both slots; a JAL in slot 0 drops slot 1 and redirects at dispatch as today.
- **Pipeline split.** The PRD's F1 / F2 / D / R / DS split (§4.1) is introduced here only as far as timing needs: the proposal adds the fetch buffer (F2) and keeps decode-rename-dispatch as one stage, measuring before adding a rename register (G22 reports, does not chase).

## Rename (two a cycle)

- Two free-list pops (entries at `r_head` and `r_head + 1`); two map reads per source slot.
- **Intra-pair bypass**: slot 1's sources compare with slot 0's rd; on a match slot 1 takes slot 0's new physical register and marks it not ready; slot 1's `pd_old` likewise takes slot 0's new mapping when both write the same rd. Both map writes land; slot 1 wins on the same rd.
- The free-list-empty stall checks two free registers when both slots allocate.

## Dispatch

- Two ROB allocations a cycle.
- Station inserts: the ALU stations take one insert each a cycle (a pair of ALU ops goes one to each, or both to one station when the other is full: the proposal adds a second insert port to `gyrfalcon_rs`); the LS station takes one insert a cycle, so a pair of two memory operations dispatches slot 0 alone that cycle.
- A serializing instruction dispatches only from slot 0, alone, into an empty ROB.

## Commit (two a cycle)

- Slot 1 commits in the same cycle only if slot 0 commits normally (no flush) and slot 1 is a normal commit: no trap, no serializing instruction, no fence, no mispredict. Those wait until they are the head. This keeps `rv32_csr`'s single-event assumptions and the recovery logic single-slot.
- Two committed-map writes (slot 1 wins on the same rd), two free-list pushes, up to two store commits.
- RVFI `NRET = 2`, slot 0 older; G19's issue order and dispatch-to-commit latency added per slot.

## Gate

Everything again at `DISPATCH_W = 2`, plus the **house random-stream generator** (G18): constrained-random RV32IM streams that always terminate, seeds logged, locked against spike at retire (two retirements a cycle compared in order). The rename suite adds a dependence inside a dispatch pair.

## Decisions at review

Owner, 2026-11-29: "follow the choices leading to the best performance."

- **Second insert port on the ALU stations: yes.** A pair of ALU ops dispatches together even when one station is full, rather than splitting.
- **Two store commits a cycle: yes.** Slot 1 may commit a store in the same cycle as a slot-0 store; the buffer's commit pointer advances by two.
- Traps, serializing instructions, fences and mispredicts stay slot-0 only (above): they are rare, and keeping them single-slot keeps recovery and `rv32_csr` single-event at no measurable cost.
