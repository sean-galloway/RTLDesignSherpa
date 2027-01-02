# jet v3: pipeline the lookup stage (ISSUE-001 final leg)

2026-11-03. Owner-approved ("can the jet lookup stages be pipelined. These are
continually running; pipeline shouldn't be bad."). Supersedes nothing; extends
ISSUE-001 (`vault/tracking/projects/components/cache-ip/jet-mesi-l1/issue/active/ISSUE-001.md`).

## Why

After v2 (committed `5f829b20c`), every remaining 100 MHz failing path starts
at the CPU-request skid's RAMD32 async read and passes through the classify:
24 levels to `u_control` register endpoints, 21 to `u_repl` LRU rank CE,
~12 to the rsp ring deposit. WNS −1.795 ns, 14k endpoints. The classify
*decides acceptance*, so its result gates `lkup_ready` — the only way to cut
the cone is to buffer the request and classify it a cycle later. Under the
rig's continuous streams (and any real CPU) the pipeline stage costs no
throughput, only one cycle of hit latency.

## Consequences (accepted)

- Hit latency at the cache boundary: 3 (v1) → 4 (v2, committed) → **5 (v3)**.
  amber is 4. The J7 all-hit row converges to amber's; jet's win becomes
  purely the overlap story (the actual J6 claim). Run cycles on the thrash
  configs are unaffected in structure.
- Stall *attribution* moves one request later: a request is accepted into the
  pipe before its stall condition is evaluated, so `lkup_stall_o` reports the
  classify-stage occupant's reason while the *interface* request waits. The
  DV TB scenarios that count per-request stalls need re-anchoring.
- Formal: `jet_control` accept-timing assumptions and the BMC depths
  (safety 64 / liveness 176) need +2 cycles of headroom and rebaseline.
  (Note: the v2 serve-pend safety prove was already grinding at the solver
  wall past step 57 — rebaseline both.)

## Design

Two-phase lookup in `jet_control`:

- **Cycle T (capture)**: `lkup_ready_o = ~r_lk_valid | w_cls_advance`
  (structural — no classify in the accept). At the accept edge capture:
  - the request `{addr, we, be, wdata}` and the allocated `rsp_seq` tag
    (tag allocation stays at capture: `tag_req/tag_gnt` is a shallow
    occupancy compare — verify at build);
  - the **tag-read result**: the tag port-A address drives from the live
    `lkup_addr_i` during T (async LUTRAM read resolves within T), and
    `tag_a_tag_state_i` is captured at the T→T+1 edge;
  - the **MSHR CAM match snapshot** (`mshr_lkup_reg_match_i`, idx, cls);
  - the victim proposal (`repl_victim_way_i`).
- **Cycle T+1 (classify)**: the existing `w_acceptable`/`w_stall` tree runs
  UNCHANGED but on the captured registers; effects fire at the T+1→T+2 edge
  (MSHR alloc/merge, launch, claims, repl update) and the serve pend pushes
  (v2 pend unchanged; fires T+2 at the earliest).

## Hazards opened by splitting capture from classify (each needs the rule)

Today's classify is atomic with the tag read; the pipeline opens a 1-cycle
window in which the tag/MSHR state can move. Rules:

1. **Tag-dirty replay**: if ANY tag write (commit install, pend E→M, snoop
   effect) targets the captured set between capture and classify, the captured
   tag data is stale. Track `r_lk_tag_dirty` (set on `tag_a_wr_en_o` with
   matching set while `r_lk_valid`); when dirty at the classify cycle,
   re-drive the tag read from `r_lk_set` and classify one cycle later with
   fresh data (hold the request register; bounded — tag writes per set are
   bounded by outstanding fills + snoop rate; the liveness harness judges).
2. **Snoop interlock**: `sn_safe_o` must additionally require `~r_lk_valid`
   (a captured-not-classified request holds stale tag data and must classify
   against post-snoop state). Conversely the classify does not advance while
   a snoop owns the core (`w_sn_block_cpu` gates `w_cls_advance`; the request
   re-reads tags via rule 1 if a snoop tag write landed in its window).
3. **MSHR match validity**: re-verify the captured CAM match at classify time
   (`r_claim_vld[idx]` still live and the entry's line still equals
   `r_lk_line`) — an entry can retire in the window. One compare, shallow.
4. **Victim claims**: unchanged — claims are registers live at classify time;
   a way claimed between capture and classify is caught by the existing
   `w_victim_claimed`/`w_hit_claimed` evaluated at classify (the claim set at
   T is a subset of the claim set at T+1 except at retires; a retire in the
   window only RELEASES a claim, which re-enables a hit — safe direction).
   Double-check the `w_hit_claimed` side: a hit detected at T on a way whose
   claim retires at T+1 must not be served from stale tag data — covered by
   rule 1 (a retire follows an install, which wrote the tag).
5. **v2 pend hazards**: unchanged (the pend is downstream of the classify;
   the pend-line stall and victim-slot stall rules now evaluate at classify).

## Implementation map

- `rtl/fub/jet_control.sv`: the capture register + tag/CAM/victim capture,
  `w_cls_advance` plumbing, `lkup_ready_o`/`lkup_stall_o` semantics,
  tag-dirty replay, snoop interlock terms. The classify tree itself is
  untouched except its inputs come from `r_lk_*` instead of `lkup_*`.
- `rtl/plane/jet_coh_core.sv`: tag port-A address mux (live addr at capture,
  `r_lk_set` on replay), no other change expected.
- `rtl/plane/jet_cpu_plane.sv`: none expected (handshake shape unchanged;
  ready is structural now).
- DV: `dv/tbclasses/jet_control_tb.py` — stall attribution moves (scenario
  re-anchoring), hit/merge/alloc class observables (`lkup_hit_o` etc.) fire
  at classify = accept+1 (the TB's `_accept` class decode moves to a
  classify-cycle check, like `_await_serve` did for the pend). Pair-rig TB
  should be unaffected (it drives through jet_top).
- Formal: `formal/jet/jet_control/formal_jet_control*.sv` accept-timing
  assumptions + `.sby` depths (+2); regenerate `jet_control_flat.v`
  (`make -B jet_control_flat.v` — the Makefile's mtime rule missed a source
  change once; always force).

## Gates (in order)

1. `pytest test_jet_control.py test_jet_core.py -k 'not gate'` (fast loop).
2. Full jet component DV func+gate (must include pair_rig + parity).
3. Formal safety + liveness re-proved at rebaselined depths.
4. Genesys2 harness DV (AXIL+UART, func+gate) — solo, no concurrent Vivado
   (CPU contention killed a gate test once; rerun solo if the safety
   monitor trips).
5. Vivado at 100 MHz (`CLKOUT0_DIVIDE=13.5` in `jet_pair_genesys2_top.sv`)
   — target WNS ≥ 0; then the same for amber at 1200/12 (its own analysis:
   +0.179 at 90 MHz, so expect ~−1.1 ns to close separately).
6. Board: program, smoke, sweep; update `j7_measurement_report.md` with the
   v3 numbers (hit latency 5; re-run the amber side too for symmetry).
7. Close ISSUE-001; reword/note the mislabeled
   `results/perf_sweep_mshr8_100mhz_20261103T171953Z.json` (60 MHz data).

## Fallback

If the classify cone still fails at 100 MHz after the split, the next lever
is sync-read (BRAM) tag/data arrays in `common-ip` — a bigger contract
change (read latency everywhere), not part of this plan.
