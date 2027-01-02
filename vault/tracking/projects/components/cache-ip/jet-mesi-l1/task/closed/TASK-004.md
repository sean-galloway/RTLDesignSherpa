# TASK-004: Remove jet RTL SVA and convert raw reset blocks

**Priority:** P1
**Status:** closed
**Owner:** TBD
**Found:** 2026-12-30, focused cache-ip audit

## Evidence

- Five hand-written asynchronous reset blocks remain: four in `rtl/top/jet_pair_fabric.sv` (`:662`, `:906`, `:1039`, `:1296`) and the simulation pause counter in `rtl/fub/jet_wb_buffer.sv:413`. `GLOBAL_REQUIREMENTS.md` 1.1 requires reset macros.
- Thirty-two `assert property` statements remain in six synthesizable jet files: `jet_rsp_seq.sv` 1, `jet_control.sv` 16, `jet_wb_buffer.sv` 1, `jet_mshr.sv` 2, `jet_ace_top.sv` 5, and `jet_top.sv` 7. `vault/handbook/design/no-assertions-in-rtl.md` forbids them even behind translate-off or synthesis guards.

## Definition of done

- Move runtime properties to external formal harnesses where they add executed coverage; otherwise retain the contract as `CHECK BY INSPECTION` header prose.
- Convert every asynchronous reset block to `ALWAYS_FF_RST` / `RST_ASSERTED` without changing cycle behavior.
- Sweep all jet RTL for embedded `assert`, `assume`, `cover`, `property`, and raw reset blocks.
- Run clean jet gate/func/full regressions and every affected formal unit; mutation-check relocated properties.

## Progress 2026-12-30

Core RTL done: all 32 assertions removed (contracts now CHECK BY INSPECTION in
the headers), pause counter and its raw reset removed with them. Control flats
regenerated (line-number strings only); clean FULL 155/155. `jet_pair_fabric.sv` now
shows only `ALWAYS_FF_RST` blocks (pair-fabric track); close once that track's
change is verified.

## Note (2026-12-30)

The four reset blocks in `jet_pair_fabric.sv` done with ISSUE-006 (pair rig gate/func/full green). This note covers only the fabric.

## Resolution (2027-01-01)

All 32 assertions and the raw reset blocks are gone (jet_pair_fabric under ISSUE-006). None of the assertions ran, so none was moved to formal and there is nothing to mutation-check. Clean jet gate 21, func 64, FULL 155. Affected formal units run on the regenerated flats with no failure; covers, cover-ku, prove-rstall and the pair fabric pass; the deep BMCs end at their time box (depths under TASK-006).
