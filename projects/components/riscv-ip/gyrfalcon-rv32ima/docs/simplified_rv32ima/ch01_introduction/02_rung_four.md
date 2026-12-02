# Rung Four

## The ladder

| Rung | Core | ISA | Shape | What it teaches |
|------|------|-----|-------|-----------------|
| 1 | kestrel | RV32I | Single cycle | The datapath and the control truth table |
| 2 | merlin | RV32I | Five-stage pipeline | Hazards, forwarding, the cost of a taken branch |
| 3 | peregrine | RV32IM | Pipeline extended | Speculation, precise traps, a structural hazard, caches |
| 4 | gyrfalcon | RV32IMA | Out of order | Rename, scheduling, a reorder buffer, recovery, atomics |
| 5 | garuda | RV32IMAF | gyrfalcon plus an FPU | A second register class through the same machine |

: The falcon ladder

## Why the six additions belong together

peregrine's book ended on one fact: an M instruction held EX for 33
cycles and nothing could pass it, because results had to be reported in
program order (peregrine PRD P3). Each of gyrfalcon's additions exists
because the one before it broke something:

- Letting work pass the divide means instructions finish out of order.
  Two of them can then write the same architectural register in the wrong
  order, so the register names have to be **renamed**.
- Once names are renamed, an instruction can wait anywhere for its
  operands, so it needs a place to wait and a way to be told: the
  **reservation stations** and the result buses.
- Finishing out of order means the machine state is wrong at every
  instant, so a **reorder buffer** holds results back and releases them
  in order.
- Results held back can be thrown away, so the machine can guess and
  **recover**. The rename state is the hard part to put back.
- Memory cannot be renamed, so stores wait in a **store buffer** until
  they are certain, and loads look there first.
- An atomic read-modify-write must not be split by anything, so
  **gyrfalcon-A** performs it at the one point where nothing older is
  left: the head of the ROB.

## What gyrfalcon inherits

gyrfalcon's baseline flavor (`A_EXT = 0`) is peregrine's ISA exactly:
RV32IM, Zicsr, Zifencei, machine mode, the same trap causes and CSRs. So
every peregrine test battery runs unchanged, and spike's RV32IM model is
the golden. It reuses peregrine's predictor, trap machinery, M-unit
divider, I\$, CLINT, uncached port and AXI arbiter, which moved to
riscv-ip/common-rv32i as the `rv32_*` blocks so that both cores build the
same source (PRD G16), and amber as the D\$, as peregrine does.

## What gyrfalcon hands on

garuda, rung 5, is gyrfalcon's out-of-order machine with a floating-point
unit. Its FP rename, FP reservation stations and the `fcsr` flag merge at
retire all plug into the structures this book describes, which is why
gyrfalcon's interfaces were written with a second register class in mind
(PRD §1). Chapter 10 lists what garuda takes and what gyrfalcon named
without building.
