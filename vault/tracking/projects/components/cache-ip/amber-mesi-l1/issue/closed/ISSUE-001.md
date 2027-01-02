# ISSUE-001: Pair-fabric AR, W, B, and AC behavior under backpressure

**Priority:** P1
**Status:** closed
**Owner:** TBD
**Found:** 2026-12-30, focused cache-ip hard-design audit

## Contract

AXI/ACE handshakes complete only on `valid && ready`. A source holds VALID and payload until acceptance, and a fabric must not consume an input or advance its own state for a transfer that has not completed on both sides.

## Source-derived trigger sequences

All four shapes are in `projects/components/cache-ip/amber-mesi-l1/rtl/top/amber_pair_fabric.sv`:

1. **AR loss:** `c_arready` in `F_PASS_AR` (`:711-718`) does not include `mem_arready`, and no AR register captures the request. With `c0_arvalid=1`, `mem_arready=0`, and no absorption match, the cache sees an AR handshake while memory does not. The cache may withdraw VALID on the next cycle; `mem_arvalid` (`:733-734`) then falls while the FSM remains in `F_PASS_AR` (`:1107-1113`).
2. **Unrequested W beat:** `mem_wvalid` is high throughout `W_W` (`:890`) without selected-cache `c_wvalid`; the FSM advances on `mem_wready` alone (`:1172-1178`). A legal delayed cache W beat can therefore become a memory W handshake carrying invalid payload.
3. **Refused B response dropped:** `w_burst_done = (wstate_q == W_B) && mem_bvalid` does not include cache `c_bready` or `mem_bready`. With memory BVALID and cache BREADY low, the write FSM leaves `W_B` (`:1181-1184`) even though neither B handshake completed.
4. **AC instability:** `s0_acvalid` / `s1_acvalid` and `ACSNOOP` depend on combinational `peer_safe` / `issue_kill` (`:660-702`). A peer-state change while ACREADY is low can withdraw ACVALID or change its payload.

## Current evidence and resolution

The current pair-rig monitors count completed handshakes but no directed scenario forces these four stalls, and amber has no pair-fabric formal stability harness. Reproduce each sequence in a directed test or external formal harness with independent ARREADY/WVALID/BREADY/ACREADY control. Convert each confirmed case into a bug with its trace, then add permanent regression and valid/payload-stability coverage. Jet ISSUE-006 records the copied shapes in jet.

## Resolution (2026-12-30)

All four shapes confirmed, then fixed. `formal/amber/amber_pair_fabric`
(new) failed on the unfixed fabric for AR (`ap_ar_xfer*`, `ap_ar_stable`),
W (`ap_w_xfer*`, `ap_w_stable`), B (`ap_b_stable*`, `ap_b_owed`, and the
`ap_aw_stable` knock-on) and AC (`ap_ac_stable*`). These are port-contract
violations; the shipped pair rig never stalled AC and its cache holds the
other channels, so no rig run had exposed them.

Fix: pass-through `c_arready` includes `mem_arready`; `mem_wvalid` follows
the owning cache's WVALID; the write burst ends on the memory B handshake;
a presented AC is latched and held until ACREADY.

Evidence: prove (BMC depth 30, bounded, not an unbounded proof) and cover
PASS; reverting each of the four fixes alone fails the proof. The proof
assumes the responder contract in the fabric header (CR with DataTransfer
only after the whole CD line). Amber gate 39, func 84, full 129 passed.
