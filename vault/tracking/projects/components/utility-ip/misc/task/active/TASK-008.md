# TASK-008: Revert full-monitor observer FPGA campaign

**Priority:** P2
**Status:** ACTIVE 2026-11-23 -- owner approved keeping shared correctness while reverting the campaign.
**Owner:** Kimi Code
**Filed:** 2026-11-23

## Why

The campaign did not implement the owner's primary goal of trading LUTs and
flops for RAM. Reset and allocator experiments were rejected, BRAM stayed zero,
LUTRAM stayed unchanged, and the AW/B correctness logic increased LUT/FF cost.
The owner directed removal of the full observers and optimization collateral
while retaining shared correctness fixes.

## What

- Restore the original lite-only AXI interface observers and filelists.
- Remove full observer wrappers/taps/tests, full synthesis collateral, and the
  optimization campaign documents.
- Preserve `cmd_refused` and the AW/B ordering correctness fix; port its three
  directed scenarios into `val/amba/test_axi_monitor_trans_mgr_wr_bank.py`.
- Add `vault/handbook/design/ocelus-fpga-optimization.md` and index it.

## Verification ledger

- Ported ordering scenario passes from clean; complete write-attribution suite
  **6/6 PASS** in 108.49 s.
- Restored lite observer suite **41/41 PASS** in 59.14 s.
- Filelist registry PASS; restored files match their pre-campaign sources.
- Clean FULL misc FUB **239/239 PASS** in 273.63 s.

## Done when

The full variants are absent, the lite observers and shared correctness tests
pass from clean builds, the Ocelus limitation note is indexed, and the scoped
revert is committed without unrelated shared-tree changes.
