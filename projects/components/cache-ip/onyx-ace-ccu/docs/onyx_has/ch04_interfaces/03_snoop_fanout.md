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

# Snoop Fanout Port

## Decision status

**D7 (2026-10-05) and D3/D4 (2026-11-20) are decided; this chapter records the fanout port as built in `onyx_ccu` (TASK-001 step 2).** Targets are selected by broadcast: every attached cache except the requester receives an AC for every allocated transaction; completion is gathered per transaction from per-slot counters of the peers yet to answer (Chapter 3.4).

## Pin contract

For each attached cache, onyx drives AC and receives CR/CD:

| Channel | Direction from onyx | Payload | Meaning |
|---|---|---|---|
| AC | out | `ACADDR`, `ACSNOOP[3:0]`, `ACPROT[2:0]` | "What state does this line have in you, and what should you do about it?" |
| CR | in | `CRRESP[4:0]` | The cache's answer: data transfer, error, dirty responsibility, shared indication. |
| CD | in | `CDDATA`, `CDLAST` | The line's data when CRRESP indicated it would come. |

Handshake rules are AXI4's: VALID never waits for READY; READY may wait for VALID (the house rule in `vault/handbook/design/valid-ready-contracts.md`: ready may be combinational, never require ready before valid). onyx's `CDREADY` does depend on `CDVALID`: each requester port's snoop-data buffer has one write port, and when two peers want to write the same buffer in one cycle the round-robin pick between them reads their `CDVALID`s (Chapter 3.4). At two ports no two peers ever share a buffer and `CDREADY` is simply "a snoop is outstanding", as in the pair fabric.

## Core ordering rules

- **CR and CD only after AC.** The snoop response and any snoop data must only be asserted after the `ACVALID`/`ACREADY` handshake.
- **In-order responses, in-order data.** CR responses must be returned in the same order as the AC addresses; CD data likewise. ACE permits multiple outstanding snoops; only per-channel ordering is required by the spec.
- **No snoop to the requesting master.** onyx must not drive an AC to the cache that issued the coherent transaction. This is a D10 compliance-checker rule and proposed invariant #7.

## Resolved contract rulings

**RACK/WACK (N1 decided 2026-10-11).** RACK/WACK are omitted from the
onyx↔cache contract. The D7 port guarantees ordered data-return and snoop
paths to the coherency point, which is the condition Chinnakonda §7.20 and
§14.39 give for omitting them. The house master wrappers still auto-pulse
the pins; that behavior is deprecated for family use (removal: amber A5).

**CD/CR ordering (invariant 6 decided 2026-10-11).** CD-before-CR is the
binding family convention. The spec permits either order because it only
requires per-channel ordering; the book gave no guidance. See
[Chapter 4.1](01_cache_side_ace.md) and the
[AMBA ACE Interface Definition](../../../../References/AMBA_ACE_Interface_Definition.md).

## Proposed invariants as the binding-forward liveness contract

The PRD §"Design invariants (proposed)" lists seven bedrock liveness rules mined from Chinnakonda Ch. 7/8/10/14. Invariant 6 is **DECIDED** (2026-10-11) and invariant 5 is **DECIDED** (2026-12-11, PRD v0.9); the rest are **PROPOSED** and become binding once the Micro Architect rules.

1. **Snoop forward progress.** A snoop may wait only on (a) a same-address outstanding WB/Ev/WC/WE, or (b) a guaranteed-to-complete temporary block (e.g. a retired store completing after it has received ownership). It must never wait on an unrelated transaction or an unpredictable buffer-drain event.
2. **Snoops ignore WLU/WU entirely.** A snoop to the same address as a `WriteLineUnique`/`WriteUnique` is always allowed to make progress; the WLU/WU does not block it.
3. **Snoop responses never depend on WU/WLU completion.** Otherwise SI buffers full of interdependent WU/WLU traffic can deadlock.
4. **CD never blocks on WDATA.** The snoop-data return path must have independent forward progress; if it shares resources with ordinary writes, those resources must be credit-reserved for the WB/Ev/WC/WE family.
5. **Multi-copy-atomic stores (DECIDED).** A store is considered complete only after all ownership invalidations have been performed everywhere.
6. **CD before CR, CD-before-CDLAST, in-order CR/CD (DECIDED 2026-10-11
   (Sean)).** A snoop transaction's CD beats complete before its CR is
   asserted; CR responses are returned in AC order; CD data is returned in
   AC order; `CDLAST` marks the final beat. This is the family contract,
   stricter than the spec's per-channel ordering rule.
7. **No snoop to the requesting master.** Already a D10 compliance-checker rule; restated as a design invariant.

## What is fixed

- The AC/CD/CR pin contract is owned by onyx (D7).
- Per-channel ordering and the no-snoop-to-requester rule are binding.
- RACK/WACK are omitted from the onyx↔cache contract (N1 decided).
- CD-before-CR is the binding snoop-response ordering (invariant 6 decided).

## What is open

- A directory-lite target selection (D3 future parameter); N3 and N4 remain proposed invariants that the design honors (Chapter 3.4).
