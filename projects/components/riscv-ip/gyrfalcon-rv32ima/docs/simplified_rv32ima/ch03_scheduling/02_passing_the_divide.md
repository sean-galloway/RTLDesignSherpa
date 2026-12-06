# Passing the Divide

## Where peregrine stopped

peregrine's M unit is an iterative radix-2 unit: 32 steps, one on a
divide early-out. peregrine held the M instruction in EX for the whole
run, 33 stall cycles, and nothing behind it could pass (peregrine's book,
Chapter 4). The falcon-suite spec had asked for a busy scoreboard
instead, with independent work flowing past the unit, and peregrine
turned it down for one reason: a result written back after younger
instructions retired belongs to no retire beat, so RVFI cannot report
it (peregrine PRD P3).

gyrfalcon has the structure peregrine lacked. A result may land in its
physical register whenever it is ready; the ROB reports it at commit, in
program order (Chapter 4). So the scoreboard peregrine deferred is
built here, as PRD §4.4 calls it: a non-pipelined unit with a busy bit,
and independent work issuing past it (G11). It was stage 2 of TASK-001.

## How a divide runs in the background

The divider is the same unit, moved to `common-rv32i` as `rv32_mdu` so
both cores instantiate one source (PRD G16).

1. **Steering.** Every M op goes to ALU1's station.
2. **Eligibility.** ALU1's station decides per entry whether the unit
   can take it. A divide is eligible only while `rv32_mdu` is free and no
   divide is in ALU1's execute register about to start it. A multiply is
   always eligible. An ALU op is eligible unless a load claims CDB1.
3. **Start.** The selected divide enters ALU1's execute register like an
   ALU op, starts `rv32_mdu`, and the unit latches its tag, ROB index and
   operands. ALU1's own result and CDB write are suppressed for it, and
   in the next cycle ALU1 takes its next op.
4. **Done.** The result waits in the unit until CDB0 is free of a
   multiply product, then takes CDB0 ahead of ALU0, whose execute
   register holds one cycle (MAS Chapter 4).

Nothing upstream stops. A second divide waits in the station; its
dependents wait there or in ALU0's station on the divide's tag, like
any other dependent. Everything else issues.

## Two choices the review made

The plan put M results on CDB1 behind the LSU, and multiplies in the
same iterative unit as divides. At the plan review the Micro Architect's rule was
"follow the choices leading to the best performance" (MAS Chapter 4),
and both changed:

| Question | Planned | Built | Reason |
|-----|--------|-------------------|---------------------------|
| Which bus | CDB1, behind the LSU | CDB0, ahead of ALU0 | A load's writeback never waits for an M result, and an M result waits only for another M result |
| Multiplies | In `rv32_mdu` | A two-cycle pipelined multiplier, one a cycle (`MUL_DSP = 1`) | Only divides occupy the iterative unit |

: The M unit, planned and built (PRD G11 as amended 2026-11-29)

## How the gate proved it

The stage-2 gate counts the event directly. `test_gyrfalcon_mext.py`
must see `div_overlap`, an instruction younger than the divide
completing while the divider is busy, along with a flush while it is
busy and back-to-back multiplies. The directed `m_basic.s` test 1 issues
a divide and then multiplies, loads and ALU ops that do not depend on
it, and checks every result.

The test 3 sweep taught where passing ends. It wanted a multiply's
product to reach CDB0 in the cycle the divide finished. The first
version swept a chain of dependent `addi` behind the divide, and never
produced the collision: the ROB filled first. A planted bug in that
arbitration survived until the sweep was rebuilt on a chain of
dependent multiplies (TASK-001 stage 2).

That is the limit. Younger work can execute and complete past a busy
divide, but it cannot commit past it. The divide holds the ROB head
until it is done, and the 32-entry ROB bounds how much work can pile up
behind it.

## Interrupts

An M op at the head and not done is interrupted like any head
instruction: the flush cancels the divider and the op runs again after
the handler. peregrine's progress rule after `mret` carries over
(Section 4.2). Under a timer re-raised every 3 to 120 cycles behind
back-to-back divides, the worst interrupt latency measured was 38
cycles (MAS Chapter 4).

## What it buys

No measurement isolates it. The stage-2 gate proves that independent
work passes a busy divide, and counts that it happened; it does not
time a program with and against the hold, and there is no gyrfalcon
build that holds. The random streams of Section 3.3 are divide-heavy,
but their cycle counts measure the whole machine.

The nearest measurement is the comparison with peregrine (Chapter 10),
which also measures the whole machine. `divloop`, a divide per element
with independent work around it, takes 0.68 of peregrine's cycles, close
to the other kernels (0.52 to 0.73), so the divide is not where most of
the gain comes from. `m_basic`, the directed program whose first test
is the passing case, takes 570 cycles against peregrine's 1,252 with its
fast multiplier: 0.46, the largest gap of any program, though the program
also multiplies (TASK-005, `docs/csv/vs_peregrine.csv`).
