# ISSUE-006: Pair-fabric AR, W, B, and AC behavior under backpressure

**Priority:** P1
**Status:** closed
**Owner:** TBD
**Found:** 2026-12-30, focused cache-ip hard-design audit

## Contract

AXI/ACE transfers complete only on `valid && ready`; presented VALID and payload remain stable until acceptance. State associated with a transaction must not advance for a one-sided handshake.

## Source-derived trigger sequences

The same four shapes as amber ISSUE-001 exist in `projects/components/cache-ip/jet-mesi-l1/rtl/top/jet_pair_fabric.sv`:

1. **AR loss:** cache `c_arready` in `F_PASS_AR` (`:796-803`) omits `mem_arready`, and the request is not captured. A cache AR can handshake with `mem_arready=0`; on the following cycle the withdrawn cache VALID removes `mem_arvalid` (`:818-819`) while the FSM waits in `F_PASS_AR`.
2. **Unrequested W beat:** `mem_wvalid = (wstate_q == W_W)` (`:1012`) ignores selected-cache `c_wvalid`; the write FSM advances on `mem_wready` alone. Delayed upstream W can produce a memory transfer with invalid payload.
3. **Refused B response dropped:** `w_burst_done` at `:960` uses memory BVALID without cache BREADY or memory BREADY. The FSM can leave `W_B` while the cache refuses B and memory has not transferred it.
4. **AC instability:** `peer_safe` and `issue_kill` combinationally control `s0_acvalid` / `s1_acvalid` and `ACSNOOP` (`:745-787`), allowing retraction or payload changes during an ACREADY stall.

## Current evidence and resolution

The existing pair-rig scoreboard observes handshakes but does not force these independent stall sequences; the fabric formal stability properties exist for jet-prime/onyx, not this legacy jet fabric. Reproduce each sequence with directed stalls or an external formal harness, file confirmed defects with traces, and add permanent protocol-stability coverage. Link the fixes and tests to amber ISSUE-001 so both copies are swept by contract, not by matching text.

## Resolution (2026-12-30)

All four shapes confirmed and fixed, as amber ISSUE-001. The new
`formal/jet/jet_pair_fabric` proof failed for each shape on the unfixed
fabric and passes on the fixed one (BMC depth 30, bounded; covers reached);
reverting each fix alone fails it again. Jet pair rig gate 4, func 6, full
26 passed.
