# ISSUE-037: andesite's fub suite has 15 standing failures

**Priority:** P3
**Status:** closed 2027-01-02 (ruled: port the live block's test, archive the rest)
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

## Resolution (2027-01-02)

- `test_andesite_bank_timer`, 9 cells: ported. Two causes: the ports became
  preloaded counts, and a window of N is now exactly N cycles, not N + 1
  (BUG-004). It drives the loads `mc_bank_timers` derives, with the registered
  event strobe off and on: 18 cells. A window opened one cycle early fails all
  8 exact-timing cells.
- Burst chopper 2, write splitter 1: archived with their blocks' retirement, in
  `dv/tests/fub/archive/`.
- Command arbiter 3: the block wraps the old FR-FCFS scheduler and andesite does
  not build it. The RTL, filelist, testbench and test moved to `archive/`. The
  three failures were NOT diagnosed; do that first if the block returns.

Suite after: 124 passed, 0 failed.

## Not done

The remaining block tests still build 8-bank geometries (BUG-026).
