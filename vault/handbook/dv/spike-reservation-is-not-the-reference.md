---
title: spike's LR/SC reservation is not the spec's or your core's; lockstep cannot check SC outcomes
summary: spike (1.1.0, the house pin) clears a reservation only on an SC and, every 5000 steps, at its hart interleave, even with one hart; it keeps it across traps and mret. A core that clears it on a trap or mret (allowed, and gyrfalcon-A's PRD rule) fails SCs that spike passes, and an SC can fail in spike on the interleave alone. So hold SC outcomes to a TB reference model of your own rule, write random streams so an SC's outcome is invisible to spike, and keep reservation-across-trap tests out of lockstep. Also: an interrupt source aimed at LR/SC must be capped, or every SC fails and the loop never ends.
---

# spike's reservation is not the reference

**What spike does** (riscv-isa-sim `mmu.h` / `sim.cc` at the pin):

- `lr.w` sets `load_reservation_address`; `sc.w` checks it, then always
  calls `yield_load_reservation()`. A misaligned SC traps *before* the
  yield, so it keeps the reservation.
- Nothing else clears it on one hart except `sim_t::step`, which yields
  the reservation every `INTERLEAVE` (5000) steps whether there is one
  hart or eight. Traps, `mret` and plain stores to the word do not clear it.
- An SC or LR to an address spike does not map is an access fault even
  without a reservation (spike disallows LR/SC to I/O space). An AMO's
  failed read is reported as a *store* access fault (`amo_func` converts
  it).

**Why it matters.** The spec lets an implementation fail an SC for its own
reasons, and gyrfalcon-A's PRD clears the reservation on every trap and
`mret` (§4.9). So spike and the core legitimately disagree about SC
results:

- `lr; ecall; sc` succeeds in spike and fails in the core. A program that
  checks it fails in spike; a program that branches on it diverges from
  spike's instruction stream.
- An LR/SC pair that straddles spike's 5000-step boundary fails in spike
  and succeeds in the core. That is deterministic for one program, but you
  cannot predict it from the core's side.

House lockstep compares pc, instruction and traps, not register values, so
an SC result shows up only when control flow or memory depends on it.

**What to do instead** (gyrfalcon stage 6):

- **Hold every SC to a TB reference model of the core's rule**
  (`check_atomics` in gyrfalcon's TB): track the reservation off the RVFI
  trace (LR sets it; SC, trap beats and `mret` clear it). Then an SC's wmask
  must be `1111` exactly when the reservation held, and rd must be 0 or 1 to
  match. The same walk checks every AMO's arithmetic from the RVFI memory
  fields: rd = the word read, the word written = op(old, rs2). This checks
  values on every run, spike or not.
- **Random streams make SC outcomes invisible to spike.** Pair each LR
  with an `sc.w x0` that writes back the value the LR read, with only ALU
  work between: success and failure leave the same memory and registers. A
  bare SC never holds a reservation (every SC clears it, every LR is
  paired), so it fails on both sides. The TB model still checks the core's
  outcome.
- **Reservation-across-trap tests run without spike** (`a_resv.s`), with
  the reason written next to the exclusion. Keep directed lockstep programs
  under 5000 steps.
- **Cap an interrupt source aimed at LR/SC.** Raising an interrupt after
  every LR fails every SC, so the retry loop never finishes. There is no
  forward-progress guarantee under an interrupt storm. The first `a_irq` run
  hung on exactly that; 40 aimed raises a run is plenty.

Related: [[precise-trap-checks]] (the lockstep itself, and counting
requests against retired accesses), [[riscv-arch-test]].
