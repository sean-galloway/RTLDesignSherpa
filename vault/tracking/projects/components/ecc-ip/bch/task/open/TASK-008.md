# TASK-008: Convert seven BCH raw reset blocks to global macros

**Priority:** P1
**Status:** open
**Owner:** TBD
**Found:** 2026-12-31, focused ecc-ip audit

## Evidence

Seven hand-written `always_ff @(posedge ... or negedge ...)` blocks violate `GLOBAL_REQUIREMENTS.md` 1.1:

- `rtl/fub/bch_beat_packer.sv:153`
- `rtl/top/bch_encoder_axis4.sv:208`
- `rtl/top/bch_decoder_axis4.sv:194,219`
- `rtl/top/bch_encoder_axi4.sv:269`
- `rtl/top/bch_decoder_axi4.sv:202,267`

All projects/components flops must use `ALWAYS_FF_RST` and `RST_ASSERTED`; macro-free wrappers are not exempt.

## Definition of done

Convert all seven blocks without changing asynchronous assertion or cycle behavior, include `reset_defs.svh` where required, verify no raw asynchronous reset remains in BCH RTL, and run lint plus clean BCH gate/func/FULL regressions.
