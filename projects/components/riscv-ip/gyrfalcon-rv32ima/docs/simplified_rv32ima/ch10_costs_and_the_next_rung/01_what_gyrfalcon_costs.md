# What gyrfalcon Costs

## The question

The PRD expected this chapter to report that gyrfalcon is slower per
clock than a well-tuned in-order core on many kernels (PRD §2). That was
a prediction, and nothing had measured it. TASK-005 measured it: the
same program images on peregrine and gyrfalcon, cacheless and cached,
every run checked against spike and every build retiring the same
trace. The prediction turned out wrong per clock and right per second.

## The experiment

Twenty-two programs (`test_gyrfalcon_vs_peregrine.py`; every number below
is in `docs/csv/vs_peregrine.csv`):

- **Eight C kernels**, compiled at `-O2` for RV32IM and self-checking:
  vector add, integer matrix multiply, a divide loop with independent
  work around the divides, a linked-list chase, a byte copy, insertion
  sort, a bitwise CRC-32 and binary search. Each retires 14,000 to 39,000
  instructions.
- **peregrine's predictor streams** and its generated hazard program:
  short stress programs written to break a predictor, not to model work.
- **`m_basic`**, the directed program whose first test is independent
  work passing a busy divide.

Cycles run from the first cycle after reset to the retirement of the
store that ends the program, counted the same way on both cores.
peregrine ran at its defaults (the 33-cycle radix-2 multiplier) and again
with `MUL_DSP = 1`, because gyrfalcon's multiplier is the pipelined
two-cycle one and the default comparison would mostly measure that.
gyrfalcon ran at its defaults.

## Per clock

| Kernel | Instructions | peregrine (`MUL_DSP = 1`) | gyrfalcon | Ratio |
|----------|------------:|---------------------:|----------:|------:|
| vadd | 30,264 | 30,817 | 22,592 | 0.73 |
| matmul | 37,890 | 46,735 | 27,501 | 0.59 |
| divloop | 14,373 | 23,106 | 15,681 | 0.68 |
| listchase | 36,404 | 36,451 | 20,061 | 0.55 |
| bytecopy | 35,834 | 38,125 | 21,488 | 0.56 |
| isort | 27,101 | 35,354 | 18,311 | 0.52 |
| crc32 | 35,866 | 37,429 | 22,593 | 0.60 |
| bsearch | 39,408 | 46,527 | 32,165 | 0.69 |
| All eight | 257,140 | 294,544 | 180,392 | 0.61 |

: Cycles on the cacheless cores (ratio = gyrfalcon / peregrine)

gyrfalcon takes fewer cycles on every kernel, by 27 to 48%: IPC 1.43
over the eight against peregrine's 0.87. The cached builds give the same
picture (0.51 geometric mean against peregrine's default build). Both
cores mispredict the same branches, 2,108 times on the kernels, so the
gain is not prediction. It is overlap: the loop's bookkeeping runs
beside the load chain in `listchase`, independent work runs past the
divides in `divloop` (Chapter 3), and two instructions retire in many
cycles. Part of it is the front end: gyrfalcon fetches an aligned pair
each cycle where peregrine fetches one word. That is the design, not an
accident of the test, but it is not out-of-order execution either.

gyrfalcon loses per clock only on the stress streams that hit what it
does slowly:

| Program | What it does | peregrine | gyrfalcon | Ratio |
|---------------|-------------------------------------|------:|------:|-----:|
| trap_shadow | an `ecall` and `mret` every iteration | 2,268 | 2,811 | 1.24 |
| btb_alias | two branches thrash one BTB entry | 753 | 797 | 1.06 |
| jalr_targets | indirect jumps to changing targets | 1,086 | 1,121 | 1.03 |
| interlock | dependent loads, branches and multiplies | 1,792 | 1,876 | 1.05 |

: The programs gyrfalcon runs in more cycles (peregrine at `MUL_DSP = 1`)

A trap and `mret` drain the ROB and run alone (Chapter 4), where
peregrine takes a trap in MEM. A mispredict is found later in a deeper
machine, so the same mispredict count costs more cycles. On the stress
streams as a group gyrfalcon is level with peregrine's DSP build (1.01 of
its cycles in total).

## Per second

The clock is where the out-of-order machine pays. peregrine closes its
75 MHz floor (PRD P14) with either multiplier; gyrfalcon routes at 31.5
MHz as a core and 32.1 MHz as the cached top (Chapter 6, TASK-004).

| Build, eight kernels | Cycles | Clock | Time |
|----------------------------------------|--------:|---------:|--------:|
| peregrine core, `MUL_DSP = 1` | 294,544 | 75 MHz | 3.93 ms |
| gyrfalcon core | 180,392 | 31.5 MHz | 5.73 ms |
| peregrine cached top, default multiplier | 434,088 | 75 MHz | 5.79 ms |
| gyrfalcon cached top | 184,343 | 32.1 MHz | 5.74 ms |

: Time on the kernels (computed: measured cycles at each build's measured clock)

These times are arithmetic on two measurements, not a timed run, and
they take peregrine's 75 MHz for its core as well as its top. With the
fast multiplier peregrine finishes the kernels in two thirds of
gyrfalcon's time. Leave out the multiply kernel and the result does not
depend on the multiplier: 3.30 ms against 4.85 ms on the core. Only
against peregrine's radix-2 multiplier on a multiply-heavy mix do the
two tie, and that is the multiplier's doing, not the scheduler's.

## The bill

| | peregrine top | gyrfalcon top | Ratio |
|---------------------------|--------:|---------:|------:|
| LUTs | 5,061 | 58,211 | 11.5 |
| Clock (MHz) | 75 | 32.1 | 0.43 |
| Kernel cycles (cached), all eight | 434,088 | 184,343 | 0.42 |
| Kernel cycles (cached), without matmul | 258,944 | 156,540 | 0.60 |

: peregrine and gyrfalcon, cached tops (peregrine at its TASK-007 build, default multiplier; gyrfalcon with gyrfalcon-A)

Eleven times the logic buys 1.65 times the work per clock (2.4 with the
multiply kernel, most of which is peregrine's radix-2 multiplier), and
the clock gives back all of that and more: per second gyrfalcon ties
peregrine only where the multiplier decides, and without the multiply
kernel takes 1.41 (cached) to 1.47 (core) times as long. That is the textbook trade at teaching scale: the
structures that find the parallelism (wakeup and select, the rename
bypass, the issue stamp) sit on the critical path, and on an FPGA every
level of them is mostly routing (Chapter 6). The PRD set no performance
target and G22 reported the clock without chasing it, so the numbers
here are the design as built, not as far as it could be pushed. The one
structural fix already named, a register between the LS station and
stage A, would attack the clock; the next section lists it with the
rest of what was not built.
