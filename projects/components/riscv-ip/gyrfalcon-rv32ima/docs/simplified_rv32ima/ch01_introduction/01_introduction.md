# Introduction

## What this book is

These are condensed study notes on gyrfalcon, the out-of-order RV32IMA
core at rung 4 of the falcon suite. They do not replace the RISC-V
specifications, which are the authority on the ISA, or the gyrfalcon MAS
(`gyrfalcon_mas`), which documents every block, port and signal. What
this book adds is the reasoning: why each structure has the shape it
has, what it cost, and which alternative was measured and rejected.

Every number in the book comes from the gyrfalcon PRD, the MAS, the HAS
performance chapter, or the implementation records:
riscv-ip/gyrfalcon-rv32ima TASK-001 (the six build stages), TASK-003 (the
targeted formal), TASK-004 (the FPGA measurement) and TASK-005 (the
comparison with peregrine). Where a number is an estimate, the text says
so.

## What gyrfalcon adds over peregrine

peregrine is an in-order pipeline: five stages, a branch predictor,
precise traps committed at MEM, an M unit that holds EX, and split
caches. Its results reach the register file in program order because
nothing can overtake anything. gyrfalcon keeps peregrine's ISA exactly in
its baseline build and reuses its predictor, CSR file, M-unit divider,
I\$, CLINT and fabric (now the shared `rv32_*` blocks in common-rv32i),
and amber as the D\$. What it changes
is the order of execution:

| Addition | What it is | The lesson |
|----------|------------|------------|
| Renaming | A map table and a free list over 64 physical registers | WAR and WAW hazards are about names, not data, and disappear |
| Scheduling | Three reservation stations, wakeup and oldest-first select, two result buses | An instruction runs when its operands exist, not when it reaches the front |
| A reorder buffer | 32 entries, up to two retirements a cycle | Out-of-order execution, in-order state: the price of letting work pass |
| Recovery | Flush at commit, or restore a rename checkpoint at resolution; both built | Undoing a wrong guess is the hard part, and its cost is measurable |
| A store buffer | 8 entries, drained after commit, searched by loads | Memory is the one state that cannot be renamed |
| gyrfalcon-A | LR / SC and the AMOs, performed at the head of the ROB | Atomicity on one hart, and why the ordering bits are invisible there |

: The six additions

### Figure 1.1: The gyrfalcon machine

![The gyrfalcon machine](../assets/images/fig_1_1_machine.png)

The figure is the MAS's machine diagram (MAS Figure 1.1). An instruction
flows down the center in program order (fetch, the two-slot fetch
buffer, decode / rename / dispatch, an entry in the ROB), waits in a
station, executes out of order, broadcasts its result on a common data
bus (CDB) into the physical register file, and is marked complete in the
ROB. The left column is in order again: the head of the ROB commits, two
a cycle, and only then does anything become architectural.

## How to read it

Chapters 2 to 4 follow one instruction: it is renamed (Chapter 2),
scheduled (Chapter 3) and retired in order (Chapter 4). Chapter 5 is what
happens when the machine guessed wrong, built two ways and measured.
Chapter 6 is memory, where renaming does not reach, and Chapter 7 is the
A extension. Chapter 8 sets gyrfalcon beside the two machines Shen and
Lipasti use to teach the subject, the PowerPC 620 and Intel's P6.
Chapter 9 is how it was checked, and Chapter 10 is the bill, measured
against peregrine on the same programs.

The book assumes peregrine's book: the predictor, machine-mode traps,
the M unit and the caches are taught there and only their changes are
taught here.
