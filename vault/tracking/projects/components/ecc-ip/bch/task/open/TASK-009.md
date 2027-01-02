# TASK-009: Make the BCH decoder block buffers synthesis-rule compliant

**Priority:** P1
**Status:** open
**Owner:** TBD
**Found:** 2026-12-31, focused ecc-ip audit

## Evidence

`bch_decoder_core.sv:150-152` declares three true block-storage arrays:

```systemverilog
logic [B-1:0] r_buf      [BEATS_N];
logic [B-1:0] r_buf_keep [BEATS_N];
logic [B-1:0] r_flip     [BEATS_N];
```

They have no `ram_style`/`ramstyle` hint, and reset clears every element at `:448-452`. This violates `GLOBAL_REQUIREMENTS.md` 1.2 and the reset-free-memory contract. On the flash profile it forces thousands of buffer bits into registers rather than leaving RAM inference available.

## Definition of done

Choose and document the intended buffer implementation, remove unnecessary content resets while keeping control/valid state reset, add the required FPGA hints for arrays that remain memories, and preserve sequential read/write behavior. Elaborate small and flash profiles, inspect synthesis inference, and run clean BCH regressions including over-N framing and correction tests.
