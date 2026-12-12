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

# The Snoop Path Under Concurrency

**Status:** landed in `jet_control` (Task 7; see ch02/01's Task 7
implementation notes for the landing decisions — the grant-time PF_GUARD
deliverability gate, the commit-window hold-off, and the WB∩MSHR
double-match being unreachable by the drain-race stall). The ACE-shaped
responder `l1_snoop_resp` is inherited unchanged; what changes is what it
can match against: the tag array (port B), the MSHR file (pending fills),
and the writeback buffer (draining victims). The match order is fixed: WB
buffer, then MSHR file, then the arrays — the newest claim on the line
answers.

## The three answer sources

| Match | Answer | State effect |
|---|---|---|
| WB entry (captured victim, not passed on) | snarf: CR/CD from the buffer at M, amber's SINK_WB_ACK semantics | the entry ends (out of the CAM, retired undrained); a head whose drain had started drains and answers no further snoop (jet BUG-005, [ch02/03](03_jet_wb_buffer.md)) |
| MSHR entry (pending fill, at least one beat landed) | the post-fill state, per amber's pending-fill bypass generalized per entry; CD beats only for beats the fill has landed (PF_GUARD: `beats_rcvd`) | recorded in `pend_eff`, applied at commit (amber's `pending` semantics) |
| MSHR entry (pending fill, **pre-AR** (Task 9) or **no beat landed** (jet ISSUE-004)) | the **Invalid row** — no data, and **no effect** (the amber BUG-002 / BUG-009 analog) | none |
| Tag array | amber's Table 3.0 decode, unchanged | tag downgrade/invalidate on port B, as amber |

**The pre-AR rule (Task 9).** A snoop matching an entry whose fill AR has
not been accepted yet — the launch still held (`r_fill_pend` / the
presenting fast path), or the engine's AR outstanding (`fill_ar_done_i`
low for the oldest un-done completion-queue fill) — is answered at the
Invalid row with no effect recorded. On the pair rig the fabric holds
such a fill's AR until the snooping transaction completes, so the fill's
data necessarily post-dates the snoop and the entry's own grant
re-resolves it against the winner's committed line. Recording a
pend_eff there would silently drop a write fill's merge at the commit —
the no-effect answer is what keeps the fabric's same-line kill
answer-neutral instead of lossy. (amber's blocking pipeline replays a
killed pass; jet's contract is that the kill never invalidates an
in-flight fill. The one replay jet has is the killed upgrade's
ReadUnique, [ch02/01](01_jet_control.md).) Unit pin:
`snoop_pre_ar_entry` (the launch held by the stub → Invalid row, no
pend, the fill then installs M normally); pair-rig coverage: the
simultaneous-same-line-misses stress exercises it on every loser's fill.

**The zero-beat rule (jet ISSUE-004 path 2, 2026-12-12).** The same
answer applies once the AR is accepted but before any R beat has landed
(`mshr_sn_beats_rcvd_i` all zero): IHI0022 C6 orders a snoop that
arrives before a transaction's first response beat ahead of that
transaction, so the fill's data post-dates the snoop and the entry must
not take its effect. `w_mshr_pre_ar` carries the term; amber BUG-009 is
the same rule. Formal (ch05/01): `ap_zero_beat_i` (a granted snoop on a
matched entry with no beat answers Invalid) and `ap_landed_fill_never_i`
(a landed fill never does), with `cp_zero_beat_post_ar` showing the
post-AR case is reached.

**PassDirty and the pre-RRESP answer (inherited amber semantic, Task 8
integration note).**  A pending RNSD fill is answered at the
S row — never with DataTransfer/PassDirty before the fill's RRESP exists,
because the bypass answers from the *post-fill install state the entry
committed to at alloc* (`sn_install`: M for RU, S for RNSD) and PassDirty
is only known when the last beat returns.  If the RRESP later carries
PassDirty, the commit installs M (amber's #106 rule) — the snoop's
earlier answer stays correct: the pre-RRESP S-row answer is what a
fabric that had already shared the line would have produced, and the
install upgrade S→M is the fill's own business.  `jet_top` changes
nothing here — the semantic is jet_control's, exercised end-to-end
through the real `l1_fill` by the core TB (this bench's plain-AXI4
responders never raise RRESP[2], so the PassDirty→M install itself
remains pinned at the unit level, Tasks 6–7).

## Ordering and progress rules

1. **A snoop never stalls behind a fill or a drain** (Chinnakonda §7.8).
   AC acceptance is gated only by the bounded, locally-resolved terms of
   `sn_safe_o` (service occupancy, the init walk, a victim capture in
   flight, the commit window, a pended write hit), and snoops arbitrate
   ahead of new CPU accepts (J6). **It never waits for the lookup pipe to
   empty** (v3, 2026-11-07): the pipe's occupant may be a true miss held on
   the fill-launch register behind a fill whose AR the fabric will not
   accept until *this* snoop is answered — a hold that waits on the fabric
   is not bounded, and the `~r_lk_valid` term deadlocked the pair rig
   (SEED 27994). A captured-not-classified request is instead kept
   correct by the snapshot discipline in ch02/01 (the classify holds
   through the grant and the service; a service tag write to its set marks
   the snapshot dirty and replays the read). Handbook:
   `design/holds-that-wait-on-the-fabric.md`.  The arbitration starts at
   *pend*, not at grant (Task 11): a waiting snoop throttles new CPU
   accepts, so the outstanding fills drain and the safe window opens —
   the snoop wait is bounded by the pipe drain (fills × commit length +
   capture windows), never workload-unbounded.  (Pre-fix, sustained
   max-rate miss traffic kept the commit window closed forever — the
   formal L3 counterexample.)
2. **The anti-livelock hold-off** (ch02/01): the one bounded exception.
3. **CD before CR** — the family convention, inherited.
4. **A snoop matching both a WB entry and an MSHR entry** (the victim was
   captured for a fill of a different line in the same set) is answered
   from the WB buffer — that data exists NOW; the fill's answer would be a
   promise.
5. **Commit-vs-snoop same cycle:** a snoop matching an entry in its commit
   cycle is answered at the POST-commit state (the commit is already
   ordered before the snoop at the PoS — the entry's install is visible to
   the lookup the same cycle the tag write lands).

## What the pair rig needed from this (landed, Task 9)

The pair fabric (jet_pair_fabric — the amber structure hosting two jets)
holds one snoop in flight per direction; jet's concurrency doesn't change
the wire contract, only how many internal structures a snoop may have to
consult. The fabric's deadlock-freedom argument (amber's ctrl_snoop_safe
gating) simplifies in jet to: snoop service never allocates, never waits
on a fill, and never waits on a drain — so it always completes. The one
place jet's no-replay design needed new semantics was the fabric's
same-line kill: amber replays a killed pass, jet does not replay a
fill, so the pre-AR rule (above) makes the kill answer-neutral. The pair
rig's `SimultaneousSameLineMisses` and `PairShipsInTheNight` scenarios
pin both ends of that contract.

The fabric's snoop map changed with jet BUG-010 (2026-12-12): a
CLEAN_UNIQUE now probes the peer with **CleanInvalid** (4'h9), not
MakeInvalid. The peer of a killed upgrade's competitor may hold the
line dirty (it stored first), so it must pass the line (DT + PassDirty,
absorbed by the fabric) rather than drop it; IHI0022's own mapping,
and onyx's and jet_prime_pair_fabric's already. A kill grant still
issues MakeInvalid. `SimultaneousUpgrades` (skews 0..3) pins it.

The fabric's own safe-peer wait had to learn item 1 as well (jet BUG-004,
2026-11-11). Its data-snoop term waited for the peer's lookup to be idle
(`lkup_live`, the exported skid-occupancy bit) and its pending bypass
required an amber miss pseudo-state that jet reports only for one cycle;
under a pipelined request stream the peer's lookup is never idle while its
own fill waits on the fabric, so the fabric waited on a lookup that was
waiting on the fabric. The bypass now fires whenever the peer has a request
the fabric itself holds (every fill such a peer can launch is pre-AR, hence
answer-neutral under the pre-AR rule); the drain-on-this-line exclusion is
unchanged. Pair-rig scenario (i) `DeepPipelinedMisses` (eight back-to-back
true misses per CPU, shared then disjoint lines) pins it at every level.
