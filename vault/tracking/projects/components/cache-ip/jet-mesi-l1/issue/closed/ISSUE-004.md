# ISSUE-004: pending-fill snoop answer: post-fill state without data, and an invalidate applied after the fill installs

> Source: the Chinnakonda conformance review of the cache-ip HAS/MAS (external review, 2026-12-10), each finding verified against the book (print section numbers) and the docs/RTL by the cache-ip session the same day.

**Priority:** P2
**Status:** CLOSED 2026-12-14 (on the Micro Architect's word)
**Owner:** cache-ip

## What was seen

jet answers a snoop that matches a pending fill with the post-fill state's IsShared/WasUnique and no data (`CRRESP_NO_DT`) before every beat has landed, and data only once all beats have (`jet_control.sv:1012-1018`, :2221; `jet_mas/ch02_blocks/01_jet_control.md:263`; `common-ip/docs/l1_shared_core.md:90`). It never stalls the snoop, which the book allows. The answer claims no data it lacks (no DataTransfer, no PassDirty), so it is not the deadlock amber BUG-009 has. It is not the book's literal "not present" either (Chinnakonda §7.8), and the formal target "pending-fill answer is never at the Invalid row" (`jet_mas/ch05_verification/01_formal_targets.md:52`) proves the shape, not §7.8 conformance.

Open: when the interconnect ordered the snooping transaction before this fill, the snoop's invalidate is applied after the fill installs (`l1_shared_core.md:90`). That can take away an ownership jet was just granted (a forward-progress risk, interacting with the commit-window gate), and nobody has traced whether a dirty store can be lost.

## Resolves into

A recorded no-action with the argument written into the MAS (and the formal target renamed to what it proves), or a bug if a lost store or an unbounded ownership loss is reachable.

Validated in a small batch by a fresh reviewer given the book sections and the changed files, not this item's conclusions; the verdict is recorded here.

## Trace (2026-12-11)

Two paths, both ordered-first snoops in IHI0022 §C6 terms (a same-line snoop that arrives before the response to the cache's own transaction is ordered first):

1. **Upgrade (CLEAN_UNIQUE) outstanding.** The snoop invalidates the S copy and marks the tracker killed; the CU commit merges the held write, installs I and acknowledges the store. Lost store, reachable on `jet_pair_fabric` (no ACE needed) and on any ACE interconnect. Reproduced: `SimultaneousUpgrades`, both stores lost at skews 0..3. Filed as **BUG-010** (jet) and **jet-prime BUG-007**.
2. **Fill (RU/RNSD) with its AR accepted and no beat landed.** jet answers at the post-fill row and records the pend effect; the commit merges the store, installs, then applies the invalidate (C_PEND writes I, no write-back). Lost store, but only where a same-line snoop can follow an accepted AR before the first beat: an ACE interconnect behind `jet_ace_top`. Unreachable on `jet_pair_fabric` (one coherence transaction system-wide; the peer's AR is held until granted) and on onyx (per-line lock until the winner's retire, AR left at the cache). The fix is amber BUG-009's rule (no beat landed: answer not present, record nothing); to be folded into BUG-010's fix.

Once a beat has landed, ACE forbids a same-line snoop until RACK, and both fabrics serialize, so the post-fill no-data answer itself is not a hazard; the formal target's rename stays with the MAS update.

## Fix and simulation (2026-12-12)

Fixed in `jet_control.sv` and `jet_prime_control.sv` (the same design in both):

- A killed CU commit no longer merges or acknowledges the store. It sets `r_upgr_replay` and keeps the tracker. The replay allocates a ReadUnique MSHR entry from the tracker fields into the upgrade's own way, which is Invalid and still held by the victim block: no victim, no capture, no replacement update, and the original sequence number. The store then commits through the normal fill path (IHI0022 C4.6.1, "reissue").
- Classification holds while a replay is pending, and the same-line stall now covers a hit or a miss to the upgrade's line.
- The pre-AR rule also covers a fill with no beat landed (amber BUG-009): the answer is the Invalid row and no effect is recorded (ISSUE-004 path 2).
- `jet_pair_fabric` maps CLEAN_UNIQUE to CleanInvalid (was MakeInvalid), as onyx and `jet_prime_pair_fabric` already do; a kill grant still issues MakeInvalid (the peer then holds only a pending miss).

Benches: the pair-rig and core models expect the replay; `SimultaneousUpgrades` added to both pair rigs; the control benches' zero-beat pins (`pfg`, jet-prime `prear2`) now expect the Invalid row.

FULL from clean: jet 149/149, jet-prime 161/161, onyx 75/75, Genesys2 jet rig 6/6, ref rig 30/30. basalt fails only its six depth-2 flush cells (basalt BUG-002, unrelated). Mutation: HEAD `jet_prime_control` fails the jet-prime pair rig (40 checks). The one other FULL failure (`jet_wb_buffer` SEED=25775) was a bench timing defect, jet BUG-011, fixed.

Next: board (timing closure, then every affected rig), then formal.

## Board (2026-12-12)

Built from a clean worktree at 567cc1e22 (one worktree per build; gitignored `vendor/` sources copied from the main tree, unchanged third-party). Timing met with the 0.2 ns setup uncertainty in both XDCs, hold positive:

| Build | Bitstream | WNS | WHS |
|---|---|---|---|
| jet | `jet_bin23_2026-12-12.bit` | +0.051 | +0.037 |
| ref SEL 2 jetp | `ref_jetp_bin4_2026-12-12.bit` | +1.025 | +0.059 |
| ref SEL 3 jetpp | `ref_jetpp_b006_2026-12-12.bit` | +0.590 | +0.057 |
| ref SEL 4 onyx | `ref_onyx_i4_2026-12-12.bit` | +0.562 | +0.049 |
| ref SEL 5 onyxd | `ref_onyxd_b15_2026-12-12.bit` | +0.706 | +0.052 |
| ref SEL 6 onyxl2 | `ref_onyxl2_i4_2026-12-12.bit` | +0.595 | +0.054 |

jet's worst path is the bin22 family (`r_fq_cls` -> data-array ADDRB), one LUT level deeper (20 vs 19) with a shorter data path (9.03 vs 9.16 ns): the slack moved on the clock side.

Genesys2, one session (`board_lock.sh`), each rig in its last run's recipe: 60 steps rc=0 (6 programs identity-verified, every init/smoke/io/sweep). 1,140 sweep cells, 0 errors, 0 UNEXPECTED, every request completed.

Against the last runs (TS 20261212T090416Z):

- jet bin23 vs bin22 (the clean A/B: no other jet RTL since): single 55/55 cycle- and CRC-identical. Dual 40/55 cycle-identical; the cycle changes concentrate in `r64b_we64` (one line, both cores storing: the upgrade race), +3.58% at depth 1 down to +0.33% at 16 -- the reissued ReadUnique; otherwise -3.48% (r4k_we255 d8) to +7.61% (r16k_we64 d8). CRC-only differences are cells entered with a memory image the timing-changed cells wrote.
- jetp bin4 vs bin3 (single core, no peer): 55/55 identical.
- jetpp b006 vs b005: single 55/55 cycle-identical (6 depth-1 CRCs differ: it starts from the dual sweep's memory); dual 32/55 cycle-identical, -1.66%..+9.72% (r64b_we64 d2 the top).
- onyx i4 vs onyx_l2b: dfirst and single 55/55 identical at every latency; dual and hot change (two cores contending).
- onyxd b15 vs b14 and onyxl2 i4 vs l2h: changed in dual/hot; both baselines predate other RTL (jet-prime BUG-006, onyx BUG-009; basalt TASK-002..007 for onyxl2, whose single-core cycles also move with CRCs identical), so only correctness is compared there.

## Formal (2026-12-12)

Run after sim and board, per the ordering rule. Harnesses `formal/jet/jet_control` and `formal/jet-prime/jet_prime_control`. The flats are the ones committed at 2a3a8cc38, before jet BUG-013 (byte-checked against the run copies).

New properties, the same in both harnesses:
- `ap_zero_beat_i`: a granted snoop on a matched entry with no beat landed answers the Invalid row. The old `ap_bypass_never_i` is renamed `ap_landed_fill_never_i`.
- `ap_replay_shape`: the replay allocates a ReadUnique into the upgrade's own line, way and seq, with no write-back capture.
- The killed-store rules: the killed store is acknowledged only with its line owned at M, and its bytes are merged. They are written as the violation covers `cp_ku_bad_owned` / `cp_ku_bad_merged` under `-DKU_COVER` (`make cover-ku`), checked on a shadow of the killed tracker.
- New covers: `cp_replay_alloc`, `cp_zero_beat_post_ar` and `cp_ku_ack`.

How cover-ku works: a base cover run finds a `cp_replay_alloc` witness; a second run pinned to that witness's prefix searches its extensions to step 79. The violation covers must stay unreached and `cp_ku_ack` must be reached. Two assumptions are scoped to `KU_COVER` only:
- `as_sn_c6_rack`: no same-line snoop between the first R beat and RACK (IHI0022 C6.2). Without it a snoop steals the line mid-fill and the store is, correctly, killed again.
- `as_ku_store_be`: a store carries a nonzero byte enable.

Under C6 the pending-fill bypass with beats landed is unreachable (`cp_src_mshr`, `cp_pf_guard`, `cp_pf_deliver`, `cp_pend_armed_s_*`). That is why the assumption stays out of the default build, where those covers are reached and the bypass stays proven.

| Run | jet | jet-prime |
|---|---|---|
| cover (27 covers) | PASS | PASS |
| prove, depth 64, 6 h box | TIMEOUT, clean through step 60 | TIMEOUT, clean through step 51 |
| cover-ku, pinned to `cp_replay_alloc` | `cp_ku_ack` at step 59; no `cp_ku_bad_*` through step 79 | `cp_ku_ack` at step 51; no `cp_ku_bad_*` through step 78, step 79 cut at the time box (9 h) |

Mutation, all killed on both harnesses:

| Mutant | jet | jet-prime |
|---|---|---|
| zero-beat term dropped | `ap_ref`, `ap_src_mshr`, `ap_zero_beat_i` fail at step 21 | same, step 21 |
| replay into the victim way | `ap_replay_shape` fails at step 43 | step 39 |
| acknowledge at the kill | `cp_ku_bad_owned` and `_merged` reached at step 42, in the base run | step 38 |
| store byte enables dropped | `cp_ku_bad_merged` reached at step 59 | step 51 |

Limits:
- This withdraws the earlier claim that the killed-store rule is proven on every trace. Cover mode strips assertions, so cover-ku checks the killed-store rules only along the pinned witness's prefix and its extensions to step 79, not for every trace from reset. The first correct acknowledgement (step 59 / 51) is at or past the depth each prove cleared.
- `ap_replay_shape` checks the replay itself on every trace to the prove's depth.
- The rest of the evidence is the mutation kills, `ap_replay_shape` and the sim and board runs.
- Recorded in both `.sby` headers. The BUG-013 flats get their own formal pass at BUG-013's formal stage.

Next: closure on the Micro Architect's word.

## Closure (2026-12-14)

Closed on the Micro Architect's word, together with BUG-010.
