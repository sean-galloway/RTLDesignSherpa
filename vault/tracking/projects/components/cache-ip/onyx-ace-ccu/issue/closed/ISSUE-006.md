# ISSUE-006: N3 liveness: a snoop answer against a fabric that holds R behind the snoop is unproven

**Priority:** P3
**Status:** closed 2026-12-20 on the Micro Architect's word (resolved by proof; E-scale gap recorded)
**Owner:** cache-ip

Filed 2026-12-14 from ISSUE-005 (N3 ruling) and amber BUG-009.

## What is missing

N3's cache half is proven as safety: with no fill beat landed, the snoop answers not present and records nothing against the pending fill (amber `prove_pfg`, BMC depth 48; jet and jet-prime `ap_zero_beat_i`). What no proof covers is liveness: that the snoop answer, and the fill behind it, always complete when onyx (or a pair fabric) holds the fill's R beats behind a snoop. That needs a fabric model in the harness; none exists.

## Resolves into

A formal fabric model under the cache-side harness (or an onyx-side harness with a cache model) and a liveness property on the snoop answer and the fill; or a recorded no-action with the Micro Architect's reason.

## Work (2026-12-19): an assume-guarantee split, no composed model

A composed cache + onyx harness was not needed: the circular wait breaks
on one side. onyx's liveness proofs (`onyx_ccu_live`) assume F-snoop, "a
responder answers within E", and the caches' own fill fairness is the only
place R enters a cache-side bound. If every cache's snoop answer is bounded
with its own fill's R held **anywhere**, F-snoop holds whatever onyx does
with R, and no wait can close a cycle through a snoop.

**Cache half (G-C), each harness's new `prove_rstall` task (`-DF_RSTALL`:
every fill fairness assumption dropped; the fill-residence / per-entry age
/ whole-request bounds are no longer claims, the snoop bounds still are):**

| Cache | Snoop bounds kept | Result |
|---|---|---|
| amber (`amber_control_live`) | ap_sn_wait_bounded < 25, ap_snoop_bounded, ap_cw_* | PASS depth 80, both flats (31 s / 30 s); covers cp_rstall_snoop (step 35), cp_rstall_mid (step 36); mutant "no grant in MISS_FILL" FAILs ap_sn_wait_bounded at step 44 |
| jet (`jet_control_live`) | ap_snoop_progress < 112, ap_holdoff, ap_drain_progress | PASS depth 140 (79 min) |
| jet-prime (`jet_prime_control_live`) | ap_snoop_progress < 80, ap_holdoff, ap_drain_progress | PASS depth 112 (100 min) |

jet's and jet-prime's `ap_corner` is also dropped under F_RSTALL: it counts
fill beats as progress, so it fails (step 55 / 54) when R is held, which
says nothing about the snoop. The snoop bounds are the claim.

Why this is the right contract: IHI0022E C6.6.1 permits an interconnect to
wait for a snoop to complete before it progresses any AR-channel
transaction, so an ACE master must answer snoops without waiting on its
own reads. N3's "the answer never depends on another event" is that rule
for the caches; G-C proves it for all three.

**Fabric half, and what happens against a cache that breaks the rule
(`onyx_ccu_live`, new `-DF_CW` cache model, `-DF_MEM_ILV` interleaving
memory with per-ID fairness K_ILV, property MF: a mid-fill cache gets its
next beat within B_MF):**
- DEFER_AR=0 + interleaving memory: **deadlock**. Memory presents slot A's
  beat and must hold it (AXI). onyx holds it, because A's gather waits on
  cache X's CR. X is mid-fill on slot B, B's remaining beats are queued
  behind A's beat, and X withholds the CR (F-cw). The trace is static
  for 28 cycles (FAIL step 47 at B_MF=40; step 23 at B_MF=16). basalt
  below onyx (Genesys2 SEL 6) interleaves R across IDs by design.
- DEFER_AR=1 (the AR waits for the gather, so no hold): clean through step
  52 at B_MF=40, past the DEFER_AR=0 failure (stopped at the time box).
- In-order memory, DEFER_AR=0: clean through step 32 at B_MF=16 (stopped
  at the time box; the interleaved trace fires at 23).

So onyx at DEFER_AR=0 relies on C6.6.1 from its caches, which all three
house caches meet (G-C). The onyx MAS ch02/04 "Hold" bullet now says so.

## Residual gap (recorded, not closed by this work)

onyx's L-bounds are BMC-proven at E <= 4. The caches' snoop bounds are 24
(amber), 80 (jet-prime) and 112 (jet) cycles. The composition is therefore
proven qualitatively: every wait is finite, and no cycle runs through R.
It is not proven quantitatively, because onyx's numeric bounds at E =
112 are past any BMC depth in reach. Closing that gap would need onyx's
bounds re-derived symbolically in E, or induction.

## Recommendation

Close as resolved: N3's liveness half rests on G-C (proven for amber, jet
and jet-prime) plus onyx's existing liveness proofs, with the E-scale gap
above recorded. Any future cache behind onyx must answer snoops with its
own reads stalled; the `prove_rstall` task is the gate for that.

## Closed (2026-12-20)

Closed on the Micro Architect's word, on the recommendation above. No bug filed: the deadlock needs a cache that violates IHI0022E C6.6.1, and every house cache is proven not to. The E-scale gap stays recorded here, not tracked as an item.
