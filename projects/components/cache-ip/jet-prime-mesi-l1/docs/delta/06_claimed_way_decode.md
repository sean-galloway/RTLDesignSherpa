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
# jet-prime delta 06: the hit decodes skip claimed ways (BUG-006)

**Status:** landed 2026-12-02. The sixth place jet-prime differs from jet.
jet's [MAS ch02/01](../../../jet-mesi-l1/docs/jet_mas/ch02_blocks/01_jet_control.md)
describes the pending-fill hazard as jet has it ("a tag hit on a claimed
way is suppressed"); jet carries the bug this chapter fixes, filed as
jet-mesi-l1 BUG-009.

## What jet's rule was, and why it was wrong

A miss claims its victim way at the alloc. The victim's tag stays in the
array until the fill's commit installs over it, so the control keeps a
claimed-way scoreboard and treats a tag hit on a claimed way as the doomed
victim's stale tag. jet decoded the hit first (the lowest matching way)
and then suppressed it if that way was claimed, on both ports: the
request's lookup and the snoop's port-B probe.

That decode assumes a line has at most one tag in its set. It can have
two. If line X is the victim of a miss to Y (Y's entry claims X's way),
and X is read again before Y fills, X misses and claims a second way.
When memory completes X's fill before Y's, X installs live in the second
way while its stale tag still sits in the first, claimed one. The lowest
match is then the stale copy:

- a snoop to X answers Invalid with no effect and leaves the live copy
  resident, beside a peer's unique copy (the coherence break);
- a request to X falls to the miss path instead of hitting the live copy.

The rig's sdpram answers in order, so Y's fill always landed first and
the window never opened. basalt below onyx completes fills out of order
(a basalt hit answers before an older basalt miss), and its first FULL
grid found it: cell `s016w2_l1m16v4r2_tiny_full`, seed 47307.

## What changed

`jet_prime_control.sv` builds a claimed-way mask for the request's set and
one for the snoop's set, and both decodes skip claimed ways. A claimed
way can no longer be the hit way, so the separate suppressions
(`w_hit_claimed`, `w_sn_tclaimed`) are gone; with no live copy elsewhere
the request still falls to the miss path and the snoop still answers
Invalid, as before. The pair-rig TB's model already decoded this way
(`_hit_way` skips claimed ways), so it needed no change. The control's
formal harness computes its independent answer source with the same skip.

## Verification that carries this step

- The failing cell's seed replays clean (442,304 checks, 0 mismatches).
- Area FULL from `make clean-all`: jet-prime 155/155, onyx 75/75, basalt
  199/199 (its 34 rig cells: 11,546,194 checks, 0 mismatches).
- Formal: see BUG-006 for the S1 answer-source run and the pre-fix RTL as
  its mutant.
