# ISSUE-037: andesite's fub suite has 15 standing failures

**Priority:** P3
**Status:** open 2026-12-29 (found in the DDR4 review, not fixed)
**Owner:** TBD
**Filed:** 2026-12-29 (review of the uncommitted DDR4 work: shared `mc_xddr4_*` blocks, andesite and diorite tops, MC-066)
**Affects:** andesite (`research-ip/andesite-ddr4-lpddr4/dv/tests/fub`)

## Observed

`make clean-all && make run-all-func-parallel` in andesite's fub suite fails
15 cells (the count before and after the 2026-12-29 DDR4 fixes); the suite cannot say "andesite's blocks are
clean". By test (the grouping is the review's; not re-diagnosed here):

| Test | Cells | What fails |
|---|---|---|
| `test_andesite_bank_timer` | 9 | the TB drives port names the block no longer has (a port rename) |
| `test_andesite_burst_chopper` | 2 | the block was archived; the test still builds it |
| `test_andesite_wr_splitter` | 1 | the block was archived; the test still builds it |
| `test_andesite_cmd_arbiter` | 3 | not diagnosed |

The first twelve are test collateral left behind by RTL that moved (to the
shared `mc_*` blocks and the single axi4-plane); the three `cmd_arbiter`
cells are not explained.

## Open question

For each: port the test to the block andesite builds today, or retire it with
the block. The `cmd_arbiter` three need a diagnosis before either. The
block-level tests here also still build 8-bank geometries, which andesite_core
no longer does (BUG-026); a ported test should use 16 flat banks.

## Not done

Nothing changed: the review's rule was that the failing set must not grow.
