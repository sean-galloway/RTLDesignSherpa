# TASK-005: the gyrfalcon book, *Simplified RV32IMA: gyrfalcon - out-of-order execution* (PRD §7 item 5)

**Priority:** P2
**Status:** closed 2026-12-02 (filed, started and closed the same day)
**Owner:** Claude (owner, 2026-12-02: "Continue" after TASK-004; PRD §7 item 5)

## What

The rung-4 study book, peregrine's *Simplified RV32IM* as the pattern
(`peregrine-rv32im/docs/simplified_rv32im/`), at 0.1. PRD §7 item 5 fixes
its content:

- the atomics chapter for gyrfalcon-A;
- the `RECOVERY_MODE` measurement;
- S&L ch6 (PowerPC 620) as the case study and ch7 (P6) as the contrast
  (alignment memo R3);
- the H&P §3.7 divergence stated (memo §4 item 6): H&P recovers by ROB
  flush and restart; gyrfalcon checkpoints rename at each branch.

Also from the PRD: §2 asks the book to say, with numbers, that gyrfalcon is
slower per clock than a well-tuned in-order core on many kernels; store-set
prediction and load replay are named as the next step, not built (G14); G21
asks the book to explain why one hart cannot observe `aq`/`rl`. The memo's
§4 item 9 gives the Further Reading block (H&P ch3 + S&L ch4-5).

Taught from the as-built RTL and its measurements (HAS Chapter 5, MAS,
TASK-001/003/004); the MAS is the reference for signal-level detail.

## Plan

1. **Head-to-head measurement** (PRD §2 needs it; nothing measured it):
   peregrine and gyrfalcon on the same programs, cycles and instructions
   per program, cacheless and cached, CSV under `docs/csv/`. Programs:
   peregrine's 17 predictor streams (both suites already run them), a
   small kernel set compiled for RV32IM, and the M-unit "independent work
   passes a busy divide" case.
2. **Outline and chapters** under `gyrfalcon-rv32ima/docs/simplified_rv32ima/`:
   introduction; renaming; scheduling (wakeup / select, the passed divide,
   width); the ROB and precise state (H&P's four steps); speculation and
   recovery (both modes measured, the §3.7 divergence); memory (store
   buffer, no dependence prediction, per-port stalls); atomics; the 620
   case study and the P6 contrast; verification (lockstep, streams,
   mutation, formal); costs (IPC against peregrine, 31-32 MHz, area).
3. **Figures** in the house block-diagram style, rendered and read.
4. Generate script and styles from peregrine's book; build the PDF at 0.1;
   broken-link check clean.

## Progress

### Written -- 2026-12-02

- **Head-to-head** (`dv/tests/test_gyrfalcon_vs_peregrine.py`, new; eight C
  kernels under `dv/tests/programs/kernels/`, peregrine's predictor streams
  and generated program, `m_basic`; peregrine core default and
  `MUL_DSP = 1`, both cached tops, gyrfalcon default; spike lockstep and
  trace equality across all five builds; `docs/csv/vs_peregrine.csv`).
  gate and full pass from `make clean-all` (1 passed in 321 s at gate).
  Result: PRD §2's "slower per clock" does not hold. gyrfalcon takes 0.52
  to 0.73 of peregrine's cycles on every kernel (0.61 in total against
  `MUL_DSP = 1`, the same 2,108 mispredicts) and more only on the
  trap-heavy and BTB-thrash streams (up to 1.24). Per second it holds: at
  31.5 / 32.1 MHz against 75 MHz the kernels without `matmul` take 1.41
  to 1.47 times as long. Against peregrine's default radix-2 multiplier
  the totals tie, which is the multiplier, not the scheduler. One
  cross-build trace difference is allowed by name (`trap_shadow`'s
  `mscratch` swap of an `x31` the program never wrote: register contents
  across the TB's reset differ between the cores).
- **The book**, `docs/simplified_rv32ima/`, 0.1, 142 pages: ten chapters,
  25 sections. Drafted by section from the RTL, MAS, HAS, PRD and
  TASK-001/003/004 under one brief, reviewed independently (13 factual
  findings, all fixed), every table width-checked in the rendered PDF.
  The 620 is the case study and the P6 the contrast. The H&P §3.7
  departure is stated (ch5.3). The `RECOVERY_MODE` and A-op measurements
  are ch5.3 and ch7.2. Figure 1.1 is the MAS machine diagram, brought to
  as built.
- **Found while writing:**
  - **ISSUE-001** (filed): `fence` does not hold younger loads, and PRD
    §4.5 says it does.
  - **Suites listed in PRD §5 never run:** the riscv-arch-test I and
    privilege suites. The book states it.
  - **Drift fixed:**
    - the MAS machine diagram (stages 5-6 shown dashed);
    - MAS 4.1, a restore "next cycle";
    - MAS 4.8, the stage-3 slot-1 rules, a note added;
    - the alignment memo (the 620/P6 recovery claim, and `CKPT_RESTORE`
      credited as repo-original);
    - the handbook ROB proof times.
  - **PRD left as ruled:** the §4.6 grouping of S&L §5.1.4 with H&P's
    flush-at-head. S&L recovers at resolution by tag invalidation.
- **Handbook:** `dv/core-head-to-head.md` (new).

### Closed -- 2026-12-02

PRD §7 item 5 is written. What remains of §7 is item 6, core_drills mode 4.
