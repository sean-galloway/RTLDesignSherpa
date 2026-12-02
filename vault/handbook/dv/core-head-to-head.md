---
title: Comparing two cores head to head
summary: A per-clock comparison of two CPU cores needs the same program images, one cycle definition, a trace-equality check across the builds, and each differing unit default separated out - or it measures the defaults, not the microarchitecture.
---

# Comparing two cores head to head

**Same images, same cycle definition, the same retired trace, and every
differing unit default run both ways.** Otherwise the totals measure
whichever default happens to dominate the program mix.

## The case that taught it (2026-12-02, gyrfalcon TASK-005)

The gyrfalcon PRD predicted the out-of-order core would be "slower per
clock than a well-tuned in-order core on many kernels". Nothing had
measured it. `test_gyrfalcon_vs_peregrine.py` ran the same eight C kernels,
the predictor streams and `m_basic` on peregrine and gyrfalcon, cacheless
and cached. The prediction was wrong per clock (0.52 to 0.73 of
peregrine's cycles on every kernel) and right per second (31-32 MHz
against 75).

What the comparison needed:

- **One image per program, built once, run on every build.** Each run
  checked against spike, and all builds required to retire the same trace
  beat by beat. A cross-core trace difference is a finding to explain,
  not noise.
- **The same cycle definition on both TBs:** from the first cycle after
  reset release to the retirement of the program's terminating store,
  read from RVFI. Counting to "the TB saw tohost" adds each TB's own
  latency.
- **Run each differing default both ways.** peregrine's default
  multiplier is 33-cycle radix-2 and gyrfalcon's is pipelined. Against
  the default build, `matmul` came out at 0.16 and the kernel total at
  0.43. Against `MUL_DSP = 1` they were 0.59 and 0.61. The default
  comparison mostly measured a multiplier.
- **Per second is arithmetic on two measurements.** Say so, name each
  build's measured clock (OOC, with the uncertainty budget), and give the
  result with and without the kernel that one unit dominates.
- **Look at what the compiler emitted.** GCC 15 replaced the bitwise
  CRC-32 loop with a 1 KiB table (`-fno-optimize-crc` restores the loop
  the kernel is meant to measure).

## A trap in cross-core trace equality

Register contents across a reset are not architectural. peregrine's
register file keeps values across the TB's between-program reset;
gyrfalcon's comes out of reset at 0. A handler that swaps `x31` through
`mscratch` before the program writes `x31` therefore retires a different
`rd` value on each core. That is not a defect in either core. Allow it by
name (one field of one instruction of one program) and prove that the
allowance is what makes the check pass. Never loosen the comparison in
general to get past it.
