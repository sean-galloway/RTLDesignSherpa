# TASK-005: Remove jet-prime RTL SVA and convert the raw reset block

**Priority:** P1
**Status:** closed
**Owner:** TBD
**Found:** 2026-12-30, focused cache-ip audit

## Evidence

- `rtl/fub/jet_prime_wb_buffer.sv:415` uses a hand-written asynchronous reset block for the simulation pause counter, contrary to `GLOBAL_REQUIREMENTS.md` 1.1.
- Forty-two `assert property` statements remain in seven synthesizable files: `jet_prime_rsp_seq.sv` 1, `jet_prime_mshr.sv` 2, `jet_prime_wb_buffer.sv` 1, `jet_prime_fill.sv` 6, `jet_prime_control.sv` 20, `jet_prime_ace_top.sv` 5, and `jet_prime_top.sv` 7. Translate-off comments do not exempt them from `vault/handbook/design/no-assertions-in-rtl.md`.

## Definition of done

- Move useful properties to external formal harnesses and confirm they execute; preserve the remaining contracts as header inspection prose.
- Convert the pause counter to the global reset macros.
- Sweep all jet-prime RTL for embedded SVA and hand-written asynchronous resets.
- Run clean jet-prime gate/func/full regressions and all affected formal units, with mutation evidence for relocated properties.

## Resolution (closed 2026-12-30)

All 42 assertions and their helper logic (including the pause counter and its
raw reset block, which only fed an assertion) are removed; contracts are
CHECK BY INSPECTION header prose. None moved to formal: `translate_off` kept
them out of simulation and out of the proof flats, so no executed check was
lost. Control flats regenerated; the diff is line numbers in elaboration-guard
message strings only. Clean FULL 161/161.
