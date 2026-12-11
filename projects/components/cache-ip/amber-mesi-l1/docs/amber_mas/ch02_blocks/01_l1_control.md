<!-- RTL Design Sherpa Documentation Header -->
<table>
<tr>
<td width="80">
  <a href="https://github.com/sean-galloway/RTLDesignSherpa">
    <img src="https://raw.githubusercontent.com/sean-galloway/RTLDesignSherpa/main/docs/logos/Logo_200px.png" alt="RTL Design Sherpa" width="70">
  </a>
</td>
<td>
  <strong>RTL Design Sherpa</strong> · <em>Learning Hardware Design Through Practice</em><br>
  <sub>
    <a href="https://github.com/sean-galloway/RTLDesignSherpa">GitHub</a> ·
    <a href="https://github.com/sean-galloway/RTLDesignSherpa/blob/main/docs/DOCUMENTATION_INDEX.md">Documentation Index</a> ·
    <a href="https://github.com/sean-galloway/RTLDesignSherpa/blob/main/LICENSE">MIT License</a>
  </sub>
</td>
</tr>
</table>

---

<!-- End Header -->

# l1_control: Blocking Pipeline FSM

**Module:** `l1_control.sv`
**Location:** `projects/components/cache-ip/common-ip/rtl/fub/`
**Status:** Landed (Task 3: CPU path; Task 4: snoop-during-fill service +
pending-fill bypass leaf); scored against the Task 2 gem5-derived oracle at
gate/func/full, geometries s16w2 + s128w4

---

## Overview

`l1_control` is the cache's only state machine. It owns the blocking pipeline, the tag-array port-A schedule, the pending-fill bypass register, victim-way selection, and the handshakes to `l1_fill`, `l1_drain`, `l1_victim`, and `l1_snoop_resp`. Because the cache is blocking, there is exactly one CPU transaction in flight at any time; snoops are serviced concurrently on tag-array port B.

---

## State Encoding

`l1_pkg` defines a 3-bit cache-line state field for `M`, `E`, `S`, `I`. One extra code is reserved for a future MOESI `O` state; the control FSM v1.0 implements only MESI.

```systemverilog
typedef enum logic [2:0] {
    STATE_I = 3'b000,  // Invalid
    STATE_S = 3'b001,  // Shared
    STATE_E = 3'b010,  // Exclusive
    STATE_M = 3'b011,  // Modified
    STATE_O = 3'b100,  // Reserved for future MOESI Owned state
    // 3'b101, 3'b110, 3'b111 reserved
} cache_state_t;
```

The 3-bit width is intentional: it gives one reserved code for `O` and three spare codes for future transient/stable elaborations without widening the tag store.

### FSM states inside l1_control

The FSM itself is one-hot encoded. Stable states are the ones that can persist between CPU requests; transient states exist only while a miss or snoop is in progress, mirroring the gem5 Ruby `MESI_Two_Level-L1cache.sm` philosophy that every in-flight condition is an explicit enumerated state.

| State | Type | Meaning |
|-------|------|---------|
| `CTRL_IDLE` | stable | Waiting for a CPU request; the accept cycle classifies it (tag compare on the arriving address). |
| `CTRL_LOOKUP` | transient | Tag/state lookup on port A for the latched request (a non-hit accept, the replay, a snoop return); hit/miss decision. |
| `CTRL_HIT_RD` | transient | Read hit: the response is valid this cycle (port-A word read at the accept edge). May accept the next request. |
| `CTRL_HIT_WR` | transient | Write hit: the response (the request's data) is valid this cycle; the merge and E-to-M promotion land at its end. |
| `CTRL_MISS_VICTIM` | transient | Miss: ask `l1_repl` for victim way; read victim state. |
| `CTRL_MISS_DRAIN` | transient | Victim is dirty: stage it in `l1_victim`, launch `l1_drain`. |
| `CTRL_MISS_FILL` | transient | Launch `l1_fill`, wait for RLAST. |
| `CTRL_FILL_WRITE` | transient | Write fill data into `l1_data_array` port A; install tag + state. |
| `CTRL_REPLAY` | transient | Re-present original request from front-end latch; it now hits. |
| `CTRL_SNOOP` | transient | Service a snoop on port B (can preempt / interleave with miss states). |
| `CTRL_ERROR` | stable | Sticky fatal error; cleared only by reset. |
| `CTRL_CLEAN_SCAN` | transient | Clean-all walk: read the cursor set's tags; yield to a snoop; pick the first M way, or move to the next set. |
| `CTRL_CLEAN_GATHER` | transient | Clean-all walk: gather the M line into `victim_line_mem` (the `CTRL_MISS_VICTIM` gather). |
| `CTRL_CLEAN_COMMIT` | transient | Clean-all walk: the WriteClean's B is in; the line goes M to E unless a snoop moved it. |
| `CTRL_CLEAN_RSP` | transient | Clean-all walk done: the response is valid this cycle. |

The FSM is not a minimal two-state controller; the explicit transient states are the formal proof surface. Each state asserts exactly the control signals that are legal for that state, and illegal states default to `CTRL_ERROR`.

---

## Pipeline Staging

The HAS deferred pipeline staging to the MAS. This section fixes it.

The hit path is one cycle (amber TASK-005, 2026-11-24, for peregrine's
single MEM stage): the response is valid in the cycle after the accept.

### Stage 0: Accept and classify (`CTRL_IDLE`, or `CTRL_HIT_RD`)

`l1_cpu_frontend` passes the GAXI request through combinationally;
`req_valid` is the handshake, and `l1_control` latches
`{addr, we, be, wdata}` at its edge. In that same cycle `l1_control` drives
`ctrl_tag_a_set` with the **arriving** request's set; the tag array (LUTRAM,
asynchronous read) returns per-way `{tag, state}`, the compare runs on the
arriving tag, and the hit way and state are registered with the request.
With the registered data array (`DATA_SYNC_READ = 1`, the core default) the
arriving `{set, beat}` is also presented on data port A, which reads every
way at that edge.

Both port-A address muxes, and the compare's tag mux, select on
`ctrl_req_ready` (a state that can accept), not on the accept itself
(peregrine TASK-006, 75 MHz). The CPU's request valid comes back from
ready through the CPU's own logic, so selecting on the handshake put that
whole loop in front of the tag LUTRAM address. In an accepting state with
no request the ports read an arriving-address set that nothing consumes:
the accept latch and the fast-path decode are qualified by the accept,
and the registered data read lands in `CTRL_IDLE` or `CTRL_SNOOP`, which
never use port A.

`ctrl_req_ready` is a register function only (the state and a run
counter): high in `CTRL_IDLE`, and in `CTRL_HIT_RD` for back-to-back
accepts, at most `HIT_RUN_MAX` (default 8) in a row. A snoop is granted
only in a snoop-safe state (`CTRL_IDLE` among them, never `CTRL_HIT_RD`),
so the forced `CTRL_IDLE` cycle after a run bounds a snoop's wait. The hit
compare drives only the next state and the registered classification;
nothing else depends on it combinationally.

### Stage 1: Hit service, or `CTRL_LOOKUP`

- **Read hit:** `CTRL_HIT_RD`. The response is valid in this cycle: the
  port-A word read at the accept edge, way-selected by the registered hit
  way. A new request can be accepted in this cycle and is classified as in
  `CTRL_IDLE`, so read hits stream one per cycle.
- **Write hit on E or M:** `CTRL_HIT_WR`. The response (the request's own
  data) is valid in this cycle; the byte merge and the E-to-M promotion land
  at its end. Ready is low here: a read accepted in this cycle would read
  the array at the write's edge and get the pre-write word, so a write hit
  occupies the port for two cycles.
- **Anything else** (a miss, an S-write upgrade): `CTRL_LOOKUP`, which
  re-classifies from the latched request exactly as before and goes on to
  `CTRL_MISS_VICTIM` or (upgrade) `CTRL_MISS_FILL`. Its data-array address
  is the latched `{set, beat}` whatever the outcome; it does not switch to
  beat 0 on a miss (peregrine TASK-006: that put the hit compare and the
  next-state decode in front of the block RAM address, amber's critical
  path at 75 MHz). `CTRL_LOOKUP` is also where
  the replay and a snoop detour (a snoop granted in the accept cycle)
  classify.

With the combinational data array (`DATA_SYNC_READ = 0`, unit benches) the
hit state reads its own latched address in its own cycle instead.

### Stage 3: Miss handling

1. `CTRL_MISS_VICTIM`: read the victim tag/state from the tag array and, if dirty, gather the victim line from `l1_data_array` port A one beat per cycle into `victim_line_mem` (a beat-addressed store inside `l1_control`; `l1_victim` keeps only the address and the valid). Under `DATA_SYNC_READ` the gather has a lead cycle: the first `CTRL_MISS_VICTIM` cycle (victim way chosen, `ctrl_repl_req`) presents beat 0's address, cycle k presents beat k and writes beat k-1, and `ctrl_victim_load` lands in cycle `FILL_BEATS` + 1, so a dirty miss is one cycle longer than on the combinational build. A clean victim leaves for `CTRL_MISS_FILL` from the first cycle as before.
2. `CTRL_MISS_DRAIN`: if the victim is M, launch `l1_drain` with the address from `l1_victim`; the engine reads the data beat by beat (`ctrl_victim_beat_idx` → `ctrl_victim_beat_data`). Wait for the drain-done handshake.
3. `CTRL_MISS_FILL`: launch `l1_fill` with the missing line address. The pending-fill bypass register is loaded now.
4. `CTRL_FILL_WRITE`: on `fill_done`, write the fill data into `l1_data_array` port A and install the tag + new state in `l1_tag_array` port A.
5. `CTRL_REPLAY`: re-present the original latched request; the next cycle is `CTRL_LOOKUP` again, the line is present, and the hit state answers.

### Clean-all walk (amber TASK-004, peregrine's `fence.i`)

A request with the maintenance bit set (`req_maint`, the GAXI request's
MSB when the CPU plane is built with `MAINT_EN = 1`; see ch03/01) writes
back every Modified line and leaves it valid and clean (M to E). It never
takes the accept-cycle fast path; `CTRL_LOOKUP` sends it to the walk. The
walk's cursor is the latched request address's set field, cleared to set 0.

1. `CTRL_CLEAN_SCAN`: port A reads the cursor set. A pending snoop is
   granted first: this is the walk's snoop-safe point, reached once per set
   and once after every cleaned line. Otherwise the first M way is latched
   as the victim (way, tag) and the walk gathers it; a set with no M way
   advances the cursor; the last set with no M way ends the walk.
2. `CTRL_CLEAN_GATHER`: the same gather as `CTRL_MISS_VICTIM`
   (`FILL_BEATS` port-A reads into `victim_line_mem`, beat k+1 presented
   while beat k is written under `DATA_SYNC_READ`), then `ctrl_victim_load`.
   No replacement request: the way is the scan's, not a victim choice.
3. `CTRL_MISS_DRAIN`: the ordinary drain, unchanged except that
   `ctrl_drain_clean` is high, so the coherence sideband reports
   `WRITE_CLEAN` and the ACE plane stamps AWSNOOP WriteClean (a dirty
   eviction stays WriteBack). Snoops are granted here as on the miss path.
4. `CTRL_CLEAN_COMMIT`: the B response is in. If the victim way still holds
   the line at M, it is rewritten at E; if a snoop during the drain already
   moved it (S or I), the commit leaves it. The still-M check is the tag
   compare sampled in the last `CTRL_MISS_DRAIN` cycle and registered
   (`cl_commit_m_q`), so the write enable comes from a flop: the commit's
   only predecessor is `CTRL_MISS_DRAIN`, which writes no tag, and a snoop
   detour's tag write lands before the walk returns there, so the sample is
   exact (peregrine TASK-006). Back to `CTRL_CLEAN_SCAN` on
   the same set, which picks its next M way if any.
5. `CTRL_CLEAN_RSP`: the response (the request's `wdata` echoed; the CPU
   drives 0) is valid in this cycle, after the last line's B.

**Decision: a separate sequencer that reuses the miss path's gather and
drain, not the snoop `CLEAN_SHARED` path.** The snoop path answers on port
B and writes no memory; a clean-all needs a memory write per M line and its
B before the response, which is exactly the victim gather + `l1_drain` +
`drain_done` sequence. Only the scan (which line) and the commit (what the
line becomes) are new.

**The line stays installed during its write-back.** For an eviction the
victim buffer owns the line until the B (the snoop bypass answers at M from
`victim_line_mem`). A clean-all line is still installed at M, so that bypass
is off for a clean drain (`victim_match` is gated by `req_maint_q`): a snoop
resolves on the port-B tag hit, reads the unchanged data array, and writes
its downgrade to the installed line, which the commit then respects.

**Termination.** No CPU request is accepted during the walk and a snoop
never installs M, so the set of Modified lines only shrinks; every commit
leaves its way non-M, and the cursor only moves up. The safety proof checks
those clauses on the exact tag model (`ap_clean_no_new_m`,
`ap_clean_commit`, `ap_clean_gather_m`), and that the response comes with
no M line left (`ap_clean_rsp_no_m`) and no drain outstanding
(`ap_clean_rsp_after_b`); the liveness proof bounds every residence of the
walk's states.

### Bus errors (amber TASK-008, `BUS_ERR_EN = 1`)

peregrine takes load and store access faults on an AXI `SLVERR` / `DECERR`
(riscv-ip/peregrine-rv32im TASK-005), so its D\$ must say when a fill
failed. `l1_coh_core` watches the engine seam: an R beat handshake with
`rresp[1]` set pulses `ctrl_fill_err`, a B handshake with `bresp[1]` set
pulses `ctrl_drain_err`. The engines (`l1_fill`, `l1_drain`, shared with
jet) are untouched. `l1_control` latches both like the done pulses
(`fill_err_q`, `drain_err_q`, from any state, so a snoop detour cannot miss
one) and clears them where `fill_done_q` / `drain_done_q` clear.

| Event | `l1_control` | Result |
|-------|--------------|--------|
| A fill (true miss) with any error beat | `CTRL_FILL_WRITE` writes the victim way `{req_tag, I}`, touches no replacement state, and goes to `CTRL_CLEAN_RSP` instead of `CTRL_REPLAY` | The request is answered at once with `ctrl_rsp_err`; nothing is installed, and the line the victim way held (its data overwritten by the bad beats) is gone. The next access to the line misses and fills again |
| A CleanUnique upgrade answered with an error | `CTRL_FILL_WRITE` rewrites the hit way with its installed state (S, or the snoop effect armed during the upgrade) | The store is answered with the error; the line stays S with its data |
| A dirty eviction's write-back answered with an error | Nothing: the victim already left the arrays | The line is dropped; the miss behind it completes normally. `l1_coh_core` latches the failure (below) |
| A clean-all WriteClean answered with an error | `CTRL_CLEAN_COMMIT` writes the line `{tag, I}` instead of E | The line is dropped (leaving it M would loop the walk); the clean-all completes and answers OKAY. `l1_coh_core` latches the failure |

: Bus-error handling in the control FSM

**Why `CTRL_CLEAN_RSP`.** All 16 one-hot codes are in use, and
`CTRL_CLEAN_RSP` is already "answer from the latched context, then IDLE":
the failed fill's response leaves from it, with `ctrl_rsp_err =
(state == CLEAN_RSP) & rsp_err_q` (`rsp_err_q` is set at the failing
`CTRL_FILL_WRITE`, cleared in `CTRL_CLEAN_RSP`). The response data is the
request's `wdata`, which means nothing on an error. The CPU plane carries
the bit above the data: with `BUS_ERR_EN = 1` the response is
`{err, rdata}`, one bit wider, through `l1_cpu_frontend`'s `RSP_ERR_EN`
(its staging FIFO widens by the bit; default 0 for every other consumer,
jet included).

**The write-back error status** lives in `l1_coh_core`: `wb_err_valid`,
`wb_err_addr` (the failing drain's own AW address, which `l1_drain` holds
from `drain_start` through the B, so it is exactly the line that was lost)
and `wb_err_ovf`. The first failure sets valid and the address; a failure
while valid only sets `wb_err_ovf`; `wb_err_clear` clears both, and a
failure in the clear's own cycle is latched fresh, so a clear never loses
one. peregrine takes `wb_err_valid` as its platform interrupt 16 and reads
and clears the status through its `mbuserr` CSR.

**OKAY responses are unchanged.** Every term is AND-ed with the response
code, and at `BUS_ERR_EN = 0` (the default) all of it elaborates away: the
response is `BUS_WIDTH` wide, `wb_err_*` are 0 and `wb_err_clear` is
unused. A snoop answered from the pending-fill bypass during a fill that
later fails was given that fill's (bad) data; `BUS_ERR_EN = 1` is meant for
a cache with no coherent peer (peregrine ties the snoop port idle).

**Cost.** One cycle per set scanned plus, per M line, the gather
(`FILL_BEATS` + 1 cycles), the drain (AW, W beats, B: fabric dependent) and
the commit. At the default 128 sets with no dirty line a clean-all is
about 130 cycles.

### Snoop interleaving

`l1_control` resolves CPU-vs-snoop contention with snoop priority. A pending snoop can cause the CPU pipeline to stall for one cycle at safe boundaries (after a tag-array access completes, never mid-burst). The snoop path uses `tag_b_*` and `data_b_*` ports exclusively; it never needs port A except when a snoop triggers an invalidation or downgrade, which is applied on the next available port-A cycle.

Landed behavior (Task 4): the grant is restricted to safe waiting states —
`CTRL_IDLE`, `CTRL_MISS_FILL` (once the bypass is armed, or while an
upgrade waits on its acknowledge, and only until the fill completes: see
the commit window below), `CTRL_MISS_DRAIN`, and the clean-all
walk's `CTRL_CLEAN_SCAN` (TASK-004) — so the pipeline
stalls exactly one cycle at the boundary plus the CD transfer time. The
response reference state resolves as: pending-fill bypass match (answered
at the post-fill `pf_state`, CD beats sourced from the fill way and gated
per-beat by `pf_data_valid`, stalled until the beat arrives) > the stale
victim entry during a fill (no transfer — the writeback already completed,
gem5 `M_I × WB_Ack → I`) > the port-B tag hit (installed state; a dirty
victim still draining is served at M from the staged copy, `SINK_WB_ACK`).
An invalidating/downgrading snoop on the pending line is remembered
(`pend_vld`/`pend_state`, invalidation-sticks) and applied at fill commit;
on an installed line it is written on port A inside the service. CR
presentation after CDLAST is `l1_snoop_resp`'s contract, not control's.

**The commit window (amber TASK-009; Chinnakonda §8.1 items 1, 4 and 6,
§8.2, §10.11).** Once the fill's response is complete, the line is this
cache's, and the request commits before a snoop may take it. Completion
is `ctrl_fill_done` (l1_fill's `F_DONE`, one cycle after RLAST) or its
latch `fill_done_q`.

From then on, `sn_fill_ok` drops for the rest of `CTRL_MISS_FILL`, and
`CTRL_FILL_WRITE`, `CTRL_REPLAY`, `CTRL_LOOKUP` and `CTRL_HIT_WR` /
`CTRL_HIT_RD` grant none. The snoop is granted at the `CTRL_IDLE` that
follows, against the installed line. A store is answered at M with its own
bytes in the CD beats, instead of being killed and fetched again. The rule
covers stores and `CleanUnique` upgrades (§8.1 items 1 and 4) and loads
(item 6) alike, as jet's commit-window gate does.

The hold has a fixed length and waits on no outside event (§8.2). The
granting `CTRL_IDLE` is at most 6 cycles after the done cycle. When the
replay is a read hit, at most `HIT_RUN_MAX` back-to-back accepts can come
first, and the run cap already bounds those. The hold does not look at the
snoop's address, so a snoop to another line waits with it (jet's gate does
the same). A blocking cache completes one fill at a time, so jet's
pending-snoop throttle has no counterpart here.

**Why the completion, and not earlier.** Two reasons:

- ACE forbids a same-line snoop from the first response beat until RACK,
  which goes out one cycle after RLAST (IHI0022E §C6). A same-line snoop
  therefore first reaches the cache in the `F_DONE` cycle: `l1_snoop_resp`
  pins its AC skid at depth 2, which delays it by one registered cycle. The
  window opens exactly where the protocol lets such a snoop in. A
  pass-through AC skid, or an extra register on the R path, would open a
  one-cycle gap.
- An earlier hold, from the first landed beat, would buy nothing under that
  rule. On a fabric that holds its shared R channel behind a pending CR
  (onyx, the jet-prime pair fabric) it would also make the owed beats wait
  on this cache's grant. It was tried and withdrawn (TASK-009, second
  review).

**A snoop granted before the completion** was ordered before the fill, and
is answered as follows:

- **An upgrade:** from the installed S entry. Its invalidation is recorded,
  the upgrade installs I, and the request replays and fetches again
  (`UpgradeKilledByInvalidatingSnoop`).
- **A true fill with a beat landed:** by the pending-fill bypass at the
  post-fill state, with the same recorded invalidation and refetch. At
  PF_GUARD 0 this applies with or without a beat. An ACE interconnect never
  sends a same-line snoop there, and amber's pair fabric never snoops a cache
  whose fill is in flight, so the case is a PF_GUARD 0 / non-ACE one.
- **PF_GUARD 1, a true fill with no beat landed:** not present (amber
  BUG-009). Nothing is recorded, and the fill installs normally.

**Proof** (`formal/amber/amber_control`). In the liveness harness, run on
both flats (PF_GUARD 0 and 1, depth 126):

- `ap_cw_no_grant`: no grant in the window.
- `ap_cw_bounded`: at most 5 non-snoop cycles from the done pulse to the
  response. For a request whose line a snoop took before the completion,
  the window ends at its re-miss. Neither claim leans on the harness's
  replay-hit assumption.
- `ap_sn_wait_bounded`: a snoop held at the port waits at most 24 CPU-side
  cycles. The worst case is the window, a hit run, a miss accepted from
  `CTRL_HIT_RD` and its victim gather.

Covers reach the 5 and the 24. Mutants killed: the gate removed and the gate
on the latch only (`ap_cw_no_grant`), and a stuck replay (`ap_cw_bounded`).

The safety harness (exact tag model, PF_GUARD 0, depth 48) adds
`ap_cw_owned_store_hits` and `ap_cw_owned_no_refill`. A write whose fill
commits with no snoop effect recorded is answered by a write hit and never
fetches again. That is the "owned, therefore commits" half. The
no-grant half, which is what the mutants break, is the liveness harness's.

**Test:** `CommitWindowHoldsSnoop` in `test_l1_control`, plus its `_pfg`
cells at PF_GUARD 1. It runs a store miss, an upgrade and a load miss, with
a `ReadUnique` snoop raised in the `fill_done` cycle or the cycle after, to
the same line or to an absent one. Checks:

- one fill;
- the post-fill install state;
- the response before the grant;
- no grant in the window;
- at most 6 cycles from the done cycle;
- the same-line snoop answered with the committed bytes.

DV mutants killed: the gate removed, and the gate on the latch only.

**Grant-cycle timing (amber TASK-007, 75 MHz).** CRRESP is combinational
in the grant cycle, so its cone is the whole snoop resolution: the snoop
address, the port-B tag LUTRAM, the per-way compare, the stale-victim and
upgrade-line checks, the reference-state mux. Two choices keep it inside
13.333 ns on xc7a100t-1. `l1_snoop_resp` presents the AC address for all of
`SR_IDLE` (`ADDR_AT_IDLE = 1`, set by the amber tops), so the address does
not wait on the accept, which waits on this module's `ctrl_snoop_safe`.
And the stale-victim and upgrade-line checks compare the snoop's own tag
(`sn_tag_grant`) with the victim / request tag, not the hit way's tag: a
way hits only when its tag equals the snoop's, so the two are equal
whenever the check can be true, and the compare runs alongside the tag
lookup instead of after the hit-way mux.

---

## Key Control Signals

Landed port names (the table is checked against `l1_control.sv`). Read
data (tag/state, hit read data) is combinational on the landed arrays, so
the port-A schedule is address + write strobe, no read enable.

| Signal | Direction | Meaning |
|--------|-----------|---------|
| `ctrl_tag_a_set` | to `l1_tag_array` | Port A lookup set index. |
| `ctrl_tag_a_tag_state` | from `l1_tag_array` | Per-way `{tag, state}` lookup result. |
| `ctrl_tag_a_wr_en` | to `l1_tag_array` | Port A write enable (init walk / install / promotion). |
| `ctrl_tag_a_wr_tag_state` | to `l1_tag_array` | Port A write data {tag, state}. |
| `ctrl_tag_a_wr_way_onehot` | to `l1_tag_array` | Way select for write (all-ones on the init walk). |
| `ctrl_data_a_addr` | to `l1_data_array` | Port A address {set, beat}. |
| `ctrl_data_a_way` | to `l1_data_array` | Port A read way (hit way or victim way). |
| `ctrl_data_a_rdata` | from `l1_data_array` | Hit read data (combinational). |
| `ctrl_data_a_wr_en` | to `l1_data_array` | CPU write-merge enable (hit / replayed D-4 merge). |
| `ctrl_data_a_wr_wdata` | to `l1_data_array` | Merge write data. |
| `ctrl_data_a_wr_be` | to `l1_data_array` | Per-byte merge enables. |
| `ctrl_repl_req` | to `l1_repl` | Request replacement decision (one-cycle pulse per miss). |
| `ctrl_repl_way` | from `l1_repl` | Selected victim way. |
| `ctrl_repl_hit` / `ctrl_repl_update` | to `l1_repl` | Policy update: hit service / fill install (upgrade fires hit). |
| `ctrl_victim_load` | to `l1_victim` | Strobe: stage the dirty victim line from the data array. |
| `ctrl_fill_start` | to `l1_fill` | Launch a fill for this line address. |
| `ctrl_fill_addr` | to `l1_fill` | Line-aligned fill address. |
| `ctrl_req_class` | to `l1_fill` / `amber_ace_issue` | Request class of the in-flight miss (READ_SHARED / READ_UNIQUE / CLEAN_UNIQUE). |
| `ctrl_fill_done` | from `l1_fill` | Fill completed (RLAST accepted). |
| `ctrl_fill_beat_valid` / `ctrl_fill_beat_idx` | from `l1_fill` | Received-beat strobe + index; feeds the bypass `pf_data_valid` (MAS ch02/06). |
| `ctrl_drain_start` | to `l1_drain` | Launch a drain from `l1_victim`. |
| `ctrl_drain_done` | from `l1_drain` | Drain completed (B handshake). |
| `ctrl_drain_clean` | to `l1_coh_core` | The drain in flight is a clean-all write-back (WriteClean, line kept), not an eviction (WriteBack). |
| `req_maint` | from `l1_cpu_frontend` | Clean-all request (with the accept); 0 where the plane has no `MAINT_EN`. |
| `ctrl_tag_b_req` | to `l1_tag_array` (via core mux) | Port-B ownership: high in the snoop grant cycle and throughout `CTRL_SNOOP`. |
| `ctrl_tag_b_set` | to `l1_tag_array` | Port-B lookup set (snoop set). |
| `ctrl_tag_b_tag_state` | from `l1_tag_array` | Per-way `{tag, state}` snoop lookup result (combinational). |
| `ctrl_data_b_addr` / `ctrl_data_b_way` | to `l1_data_array` | Port-B CD read `{set, beat}` at the hit way (or the fill way for a bypass hit). |
| `ctrl_data_b_rdata` | from `l1_data_array` | CD beat data (combinational). |
| `ctrl_snoop_req` | from `l1_snoop_resp` | Snoop address + type valid; held until `ctrl_snoop_ready`. |
| `ctrl_snoop_ready` | to `l1_snoop_resp` | Control accepts the snoop this cycle (safe-boundary grant; none while the commit window holds the line). |
| `ctrl_crresp` | to `l1_snoop_resp` | 5-bit CRRESP result, combinational at the grant cycle (latched by the adapter). |
| `ctrl_cddata` / `ctrl_cdlast` / `ctrl_cdvalid` | to `l1_snoop_resp` | CD beat data/last/valid (each beat gated servable; CR is presented by the adapter after CDLAST). |
| `ctrl_cdready` | from `l1_snoop_resp` | CD beat accepted. |
| `ctrl_req_ready` | to `l1_cpu_frontend` | Ready for the next CPU request: `CTRL_IDLE`, or `CTRL_HIT_RD` within the `HIT_RUN_MAX` run (registers only). |
| `ctrl_rsp_valid` | to `l1_cpu_frontend` | Response valid: high exactly in `CTRL_HIT_RD` / `CTRL_HIT_WR` / `CTRL_CLEAN_RSP`, one cycle per request. |
| `ctrl_rsp_err` | to `l1_cpu_plane` | The response answers a failed fill (`BUS_ERR_EN`; TASK-008): `CTRL_CLEAN_RSP` with `rsp_err_q`. |
| `ctrl_fill_err`, `ctrl_drain_err` | from `l1_coh_core` | One pulse per failed R beat / B (TASK-008); read only at `BUS_ERR_EN = 1`. |
| `ctrl_rsp_data` | to `l1_cpu_frontend` | Response read data / write echo. |
| `ctrl_init_busy` / `ctrl_init_set` | status | Init-walk in progress / current set. |
| `ctrl_state` | status | FSM state (pkg `ctrl_state_t` encoding, observability). |

---

## Miss-Path Decision K-map

The combinational decision that launches drain/fill/replay is captured in the kmap workbook:

- **Outputs:** `start_drain`, `start_fill`, `replay_now`.
- **Axes:** `{hit, victim_dirty, pending_bypass_match}`.
- **Sheet:** `K-maps amber control` in [`amber_signal_contracts.xlsx`](../../amber_signal_contracts.xlsx), generated by [`gen_amber_contracts_kmaps.py`](../../gen_amber_contracts_kmaps.py).

The sheet is marked **PROPOSED** because it is a micro-architecture decision owned by this chapter. The RTL (`l1_control`) has landed, but the workbook does not yet carry its `rtl_sop`, so the derived cover has not been diffed against it (Chapter 5).

---

**Last Updated:** 2026-11-27 (amber TASK-008: bus errors)
