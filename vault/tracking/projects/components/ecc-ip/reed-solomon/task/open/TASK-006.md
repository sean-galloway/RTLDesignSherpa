# TASK-006: Convert fifteen RS raw reset blocks to global macros

**Priority:** P1
**Status:** open
**Owner:** TBD
**Found:** 2026-12-31, focused ecc-ip audit

## Evidence

Fifteen hand-written asynchronous reset blocks violate `GLOBAL_REQUIREMENTS.md` 1.1:

- `rtl/fub/rs_beat_packer.sv:229`
- `rtl/top/rs_axi4_read_engine.sv:154,180,206`
- `rtl/top/rs_axi4_write_engine.sv:153,187,206,233`
- `rtl/top/rs_encoder_axis4.sv:227`
- `rtl/top/rs_decoder_axis4.sv:236,261`
- `rtl/top/rs_encoder_axi4.sv:271`
- `rtl/top/rs_decoder_axi4.sv:217,237,305`

These wrappers and engines must use `ALWAYS_FF_RST` and `RST_ASSERTED` like the cores.

## Definition of done

Convert all fifteen blocks with cycle-identical behavior and required includes, verify no raw asynchronous reset remains in RS RTL, run lint and clean RS gate/func/FULL regressions, then rerun BCH because it imports the shared AXI engines.
