# TASK-014: math: bring math_bf16_fma docs in line with the final RTL (IEEE_UNDERFLOW, FTZ addend)

**Priority:** P2
**Status:** open
**Owner:** TBD

**Gate (Micro Architect, 2026-12-04): start only once the RTL is final and formal is
clean.** "Final" = no open change to `bin/rtl_generators/bf16/bf16_fma.py`
or `rtl/math/math_bf16_fma.sv`. "Clean" = every task in
`formal/common/math_bf16_fma/math_bf16_fma.sby` PASSes from a fresh checkout
(`prove`, `prove_bmc`, `cover`, `prove_ieee`, `prove_ieee_bmc`,
`cover_ieee`). On 2026-12-04 all six passed. Check again before starting,
because the docs must describe the RTL as it is when the work is done.

## What is stale

`docs/markdown/rtl-math/math_bf16_fma.md` describes the module from before
two changes:

1. **FTZ addend on the zero-product pass-through.** 744230395 fixed this.
   A subnormal C is returned as its signed zero, never raw. The page's code
   excerpt (around line 206) still shows `ow_result = i_c;`.
2. **The `IEEE_UNDERFLOW` parameter.** It selects what happens when a
   product underflows (both operands normal, |a*b| < 2^-126).
   - **0 (default):** the product counts as zero, so the result is the
     addend (FTZ'd) and no flag is set. alu-infer models this contract.
   - **1:** IEEE 754 with FTZ in and out. The tiny product is aligned by
     its true exponent and added to C. With a zero C, the result is the
     product-signed zero and `ow_underflow` is set.

   The page shows a non-parameterized `module math_bf16_fma(` header and no
   parameter table.

## Done when

- [ ] The interface section has a parameter table for `IEEE_UNDERFLOW`,
      with the contract for each value and a note that alu-infer uses 0.
- [ ] The special-case priority list and the code excerpts match the RTL:
      the FTZ pass-through, the `w_prod_is_zero` gating, and the
      `w_prod_exp_align` alignment.
- [ ] The instantiation examples show the parameter.
- [ ] The block diagram (`docs/markdown/assets/rtl-math/graphviz/math_bf16_fma.*`)
      is re-checked. Change it only if the datapath change shows at that
      level of detail.
- [ ] The formal section, if the page has one, lists the `*_ieee` tasks.
- [ ] `docs/markdown/rtl-math/overview.md` / `index.md` lines for the fma
      are checked for the same staleness.
- [ ] The book's PDF is rebuilt through the doc pipeline, if this page is in
      a generated book.

## References

- RTL / generator: `rtl/math/math_bf16_fma.sv`, `bin/rtl_generators/bf16/bf16_fma.py`
- Formal: `formal/common/math_bf16_fma/` (properties `p_uf0_*`, `p_uf1_*`)
- Sim: `val/math/test_math_bf16_fma.py` runs both modes. The model is
  `BF16FMATB._compute_expected_fma`, with the exact Fraction path for
  IEEE_UNDERFLOW=1.
