# LR and SC

Zalrsc builds an atomic read-modify-write out of two instructions.
`lr.w` reads a word and places a reservation on it. `sc.w` writes the
word only if the reservation still holds, and writes 0 to `rd` on
success or a nonzero code on failure. Software loops until the SC
succeeds. The RISC-V Volume I A extension fixes what must make an SC
fail and leaves the rest to the implementation: the reservation's size,
and what else may clear it. gyrfalcon-A's choices are in PRD §4.9 and
G20.

## The reservation register

One valid bit and one word address (`r_resv_v`, `r_resv`, in the head A
unit of `gyrfalcon_core`):

| Event | Effect |
|-------|--------|
| `lr.w` whose read succeeds | set, on the aligned word read |
| any `sc.w`, as it starts at the head | cleared, succeed or fail |
| any trap, interrupts included | cleared |
| `mret` | cleared |
| a plain store or an AMO to the word | nothing |

: The reservation's life (MAS Chapter 4)

An SC succeeds exactly when the reservation is valid and holds the SC's
aligned word. Because every A op executes only at the ROB head, an SC
that starts is the SC that commits: no wrong-path SC ever clears or
consumes a reservation.

## Failure has to be correct too

A failed SC does nothing visible except `rd = 1`. In the RTL it goes
straight to done with no access: no request reaches the data port, so
no write can leak. A misaligned SC traps (cause 6) before the
reservation is consulted, and the trap clears it anyway.

Failure is the easy case to get wrong silently, because a program that
retries looks correct whether the SC failed for a good reason or not. The
mutation run planted the ways it can go wrong: an SC to any word
succeeding while a reservation is held, a failing SC keeping the
reservation, a trap or `mret` keeping it, an AMO setting it. All were
caught. Two survived the first run and exposed holes in the tests, not
the RTL. A trap that kept the reservation passed because every handler
returns through `mret`, which also clears it; a test now runs an SC
inside the handler. An AMO that set the reservation passed because no
SC targeted the old LR's word after an AMO; a test now does (LR X, SC X,
AMO Y, SC X must fail).

## Granularity: one aligned word

The reservation covers one aligned word (G20), the smallest set the
architecture allows for `lr.w`. A coherent machine often reserves a
whole cache line instead, since a snoop arrives per line. On one
hart nothing else writes memory, so the size only decides which of the
hart's own SCs succeed, and the word is the simplest rule to state and
check.

Nothing clears the reservation on a plain store to the word. On one hart
the only writer is the program itself, and an SC after its own store to
the reserved word succeeds. `a_basic.s` checks the reservation through
a plain store and through an AMO.

## Why spike could not be the golden model

The DV locks every run to spike, instruction by instruction. For SC that
fails. spike clears a reservation only on an SC and, every 5000 steps,
at its hart interleave, even with one hart; it keeps the reservation
across traps and `mret`. So `lr; ecall; sc` succeeds in spike and fails
in gyrfalcon, and both are legal.

The TB's own model replaced it (`check_atomics`). It walks the RVFI
trace, tracking the reservation by gyrfalcon's rule: LR sets it; SC, a
trap beat and `mret` clear it. Every SC's write mask must be all ones
exactly when the reservation held, and `rd` must match. The same walk
checks every AMO's arithmetic from the RVFI memory fields, on every run.

Two test rules follow. The random streams pair each LR with an
`sc.w x0` that writes back the value the LR read, so success and failure
leave the same state and spike's opinion is invisible. And the
reservation-across-trap tests (`a_resv.s`) run without spike, with the
reason written beside the exclusion.

The targeted formal holds the same rule (Chapter 9): a committing SC
succeeds exactly when the reservation model holds its word, by bounded
model checking from reset.

## The coherent-rig hook

With a second agent, the reservation has one more job: a snoop that
touches the reserved line must clear it, or two harts both win the same
lock. PRD §4.9 names that hook (the onyx N2 activation) and does not
build it. amber's snoop port is tied idle in `gyrfalcon_top`, and
nothing outside the hart clears the reservation.
