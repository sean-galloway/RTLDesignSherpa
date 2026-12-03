# What Was Checked

An out-of-order core's bugs live in interleavings nobody names: a
restore in the cycle a load writes back, two stores committing while one
drains. So the PRD made seeded random streams the primary gate from
stage 3, with directed suites for the cases a person does think of.

The PRD rules out full riscv-formal as disproportionate for an
out-of-order core. S&L Section 8.4 supports the stance: with over 100
instructions in flight "the combinatorial explosion of possible states is
overwhelming." gyrfalcon has targeted proofs instead (Section 9.2).

## The checks, and what each is blind to

| Check | What it runs | What it sees | What it cannot see |
|-------|--------------|--------------|--------------------|
| spike lockstep | Every battery, directed program and stream, at retire | pc, instruction, rd value, memory and every trap's cause, `mepc` and `mtval` | Timing; prediction; SC outcomes |
| RVFI operand shadow | Every retired instruction's `rs1` / `rs2` values | An operand read from the wrong physical register, even when the result happens to come out right | Anything RVFI does not report |
| Store check | Every retired store | Written to memory exactly once, or still committed in the store buffer at the stop | Wrong-path loads (they may read) |
| `check_atomics` | The RVFI memory fields of every A run | The reservation, every SC outcome, every AMO's write | Multicore (there is none) |
| Coverage gates | Machine states counted off internal signals | A run that never reached its case fails | Whether reaching it was enough |
| Trace equivalence | The same programs on different builds | Identical retired traces across recovery modes, widths and caches | A bug both builds share |

: The verification set (TASK-001 stages 1 to 6)

RVFI reports two retirements a cycle (`NRET = 2`); the TB samples both
slots oldest first. spike cannot judge an SC: its reservation survives a
trap, which gyrfalcon's does not. Hence `check_atomics`.

## Batteries and directed suites

The batteries are peregrine's, run by peregrine's runner, unchanged:
rv32ui 42/42, rv32mi 12 (peregrine's four exclusions), rv32um on both
multiply builds, and rv32ua 10 (`amocas_w` / `amocas_d` need Zacas).
riscv-arch-test `rv32i_m/I` 39/39, `M` 8/8, `Zifencei`, `rv32i_m/A`
9/9 and `privilege` 15/15 (ecall, ebreak and the misaligned load, store,
branch and jump traps) pass against the reference signature. The
privilege tests take traps and read `misa`, so their references, spike
and Sail, are configured as a machine-mode-only RV32I with Zicsr, as
gyrfalcon is.

Directed suites cover rename, memory, the M unit, recovery, interrupts
and bus errors, and the A extension. Each must reach its machine states
at 0, 10 and 25% memory stalls.

## Random streams

The house generator (G18, `stream_gen.py`) writes constrained-random
programs that always terminate, seeds logged, run under spike lockstep
and the operand shadow. The two-wide cell must reach all eight dual-issue
cases (an intra-pair bypass, two stores committing in one cycle, and so
on); the predictor cells add ten recovery cases.

## Equivalence

Recovery mode and caches must not change what retires. At `SEED = 2026`
every stream cell retired the same 141,175 instructions with identical
digests, cached cells included. Stages 5 and 6 also reproduced the
cacheless cycle counts exactly (268,843 on the default cell), a timing
check no lockstep gives.

## Growth of the suite

| Stage | FULL regression |
|-----------------------------------|-------------------------|
| 1, scalar core | 12/12 |
| 2, M unit | 45/45 |
| 3, dual issue | 51/51 |
| 4, predictor and restore | 108/108 |
| 5, caches and CLINT | 264/264 |
| 6, gyrfalcon-A | 369/369 |

: FULL regression at each stage gate, 0 reruns (TASK-001)

## Planted bugs

Each stage closed with a mutation pass: plant a bug, rebuild from clean,
and require a failure.

| Stage | Mutants | Survived first run | What the survivor taught |
|-------|--------:|--------------------|--------------------------|
| 1 | 3 | 1 | One load feeding a store address never opened the race; a two-load pointer chase did |
| 2 | 4 | 1 | The first collision sweep filled the ROB before the collision; rebuilt on dependent multiplies |
| 3 | 10 | 0 | |
| 4 | 14 | 0 | M21 is caught only by a performance assertion |
| 5 | 16 | 2 | M28 found a real bug (Section 4.2); M38 is near-equivalent |
| 6 | 25 | 2 | M42: every handler returned by `mret`, which also clears the reservation; M53 (an AMO sets the reservation): no test aimed an SC at the old LR's word after an AMO |

: Mutation passes (TASK-001, MAS Chapter 5)

M28 found a real bug in the unmutated core (Section 4.2). Stage 6's
baseline run found another: an A op killed on a wrong path
left a 1-bit generation toggled, so a load could be held by a younger A
op and deadlock. A restore now undoes the toggle.

As in peregrine, every non-equivalent survivor was a bug whose effect
was real but whose place nothing looked at. The fix was a test aimed at
that place.
