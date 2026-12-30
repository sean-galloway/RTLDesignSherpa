# ISSUE-044: documentation errors found by the audit: pumice command-word widths and stale status pages

**Priority:** P2
**Status:** open 2026-12-29 (reported by the 2026-12-29 external audit, not fixed)
**Owner:** TBD
**Filed:** 2026-12-29 (external correctness audit at commit bf9c051ca; report and evidence: [audit/2026-12-29-kimi/final-audit-report.md](../../audit/2026-12-29-kimi/final-audit-report.md))
**Affects:** books and component pages

## What

(1) Nine pumice scheduler figures (10, 14, 15, 15b, 16, 17, 18, 19, 19b) state 53-bit board and 55-bit default command words; the RTL gives 52 and 54 including the one-bit rank (`pumice_core.sv:572-573, 669-673`); figures 10 and 19 also show a `bg` field that does not exist. (2) Stale pages: pumice README links v0.5 PDF names; scoria README / PRD say board work and 100 MHz closure are open; andesite README says no HAS, no RTL; gabbro README says scaffold, not built; granite and gabbro `config/product_config.md` describe a 16-entry store. (3) `simplified_lpddr4/ch02_initialization_mode_registers/02_mode_registers.md:3` says MA0-MA7 where the command table uses MA0-MA5. (4) Smaller: the `DFI_PHASE.gear_ratio` board description, an out-of-range BUG-021 citation, stale gabbro queue-depth text at `shared_mas/ch_perf_counters/01_perf_counters.md:559`, two unreferenced shared diagrams of archived intake / splitter blocks, gabbro top DOT comment RD_RET_DEPTH 64 against 32. (5) From the DDR4 work of 2026-12-29: the andesite MAS command table and its generated kmap still show the pre-BUG-024/025 encodings; `simplified_ddr4/ch03_commands/02_commands.md:21` puts tCCD_L in MR0 where it is MR6.

## Evidence

As reported by the audit; item 5 is this session's.
