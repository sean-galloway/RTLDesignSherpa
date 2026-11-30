# TASK-001: build gyrfalcon, the out-of-order RV32IM / RV32IMA core, in the PRD §7 stages

**Priority:** P2
**Status:** open (filed 2026-11-29)
**Owner:** Claude (owner, 2026-11-29: "start gyrfalcon with the PRD")

## What

The [PRD](../../../../../../../../projects/components/riscv-ip/gyrfalcon-rv32ima/PRD.md)
v0.1, all 22 rows DECIDED 2026-11-29. Built in stages, each gated before
the next (PRD §7):

1. Scalar out-of-order core (`DISPATCH_W=1`, `CACHE_EN=0`, predict-not-
   taken, `FLUSH_RESTART`): ALU, LSU + store buffer, traps, CSRs. Gate:
   rv32ui + rv32mi lockstep, rename and memory directed suites.
2. The M unit passing in the background. Gate: rv32um, arch-test M.
3. Dual issue and dual commit. Gate: all of the above at `DISPATCH_W=2`,
   plus random streams (G18).
4. Predictor and `CKPT_RESTORE`. Gate: peregrine's predictor streams,
   recovery suites in both modes, retire-trace equivalence across modes.
5. I$, amber D$, AXI fabric, CLINT. Gate: everything at `CACHE_EN=1`,
   `fence.i`, the interrupt suite.
6. gyrfalcon-A (`A_EXT=1`). Gate: rv32ua, arch-test A, A directed suite;
   the baseline trace unchanged.

Then targeted formal (PRD §5), the FPGA measurement (G22), HAS/MAS, the
book and core_drills mode 4 as their own items.

## Blocked by

Nothing since 2026-11-29: riscv-ip/common-rv32i TASK-004 (the shared blocks
move, PRD G16) is closed. The blocks are `rv32_csr` (`A_EXT`), `rv32_mdu`,
`rv32_bpred` and `rv32_icache` (`FETCH_W=2` for the fetch pair, unit-tested),
`rv32_clint`, `rv32_uc_axi`, `rv32_axi4_arb`, and `rv32_csr_pkg`, all under
`projects/components/riscv-ip/common-rv32i/rtl/`.
