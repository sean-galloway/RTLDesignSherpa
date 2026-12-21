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

# Doctrines Added by the Common-IP Campaign

The original five doctrines live in
[02_family_doctrine.md](../../02_family_doctrine.md) and remain in force;
they are not restated here. The Phase-2 campaign (2026-10-09 → 2026-10-10)
settled six more, recorded as doctrine 6 onward in the same shape: one rule,
its reason, and where it was learned.

## 6. Timing CSRs are cycle counts — frequency coupling is explicit

Every timing CSR in the family holds a count of MC-clock cycles, never
nanoseconds. Its correct value is a function of the MC clock frequency; a
frequency change invalidates the whole timing set at once, and software must
re-derive and reprogram it before traffic resumes. Stale values violate real
DRAM timings and present as data corruption, not errors.

**Reason.** pumice's own books carried timing registers "in cycles" without
ever saying what binds them to; the LiteDRAM `BUILD_CLK_HZ` reading 100 MHz
on a 75 MHz engine clock (2026-10-03 char results) is the same failure
operating in a shipping flow. Learned 2026-10-10; every HAS now carries the
warning at the register map, and this doctrine makes it family-wide.

## 7. Parameterize width, never personality

Build parameters express widths, depths, and counts — never behavioral
strategy. Runtime-selectable behavior is a CSR/config bit (doctrine 1);
strategy selection that would require illegal parameter cross-products is a
family boundary, not a parameter. The test, three parts: (a) all parameter
combinations must be legal; (b) a parameter changes the amount of
elaborated hardware, not runtime behavior; (c) DV cost stays linear in the
parameter, not per-product.

**Reason.** The refresh-controller divergences across the three rocks
({REFpb, Mode A/B/C, FGR, MPC, ZQCS}) fail (a) — the cross-products are
illegal — so refresh stays one controller per generation family
(`mc_xddr2_refresh_ctrl` for DDR2 / LPDDR2, `mc_xddr3_refresh_ctrl` for DDR3 /
LPDDR3, andesite's own for DDR4 / LPDDR4) rather than one parameterized
controller. The shared `mc_refresh_base` the campaign proposed beneath them
has not been built. Page-policy
strategies pass (runtime `policy_mode` enum) but will split at ~4+
strategies. Learned from the scheduler-merge knob inventory
([mc_scheduler_knobs.md](../../mc_scheduler_knobs.md), 2026-10-10).

## 8. Safety is structure, policy is a CSR, and the two never mix

Safety-critical behavior is fixed RTL structure — no runtime bit may disable
it. Runtime-selectable policy (page policy, refresh mode, placement) is a
CSR. When a feature could be either, decide first which it is; if a runtime
bit could violate a DRAM or DFI safety limit, the bit is the defect.

**Reason.** The campaign's review of "which refresh features go behind
params" produced exactly three mechanisms — CSRs for policy, params/family
boundary for features, structure for safety — and the rule exists so the
question is asked once, at design time, not per pull request.

## 9. RAS features are discussed as needed — never enumerated ahead

The RAS plane (`mc_ras_plane`) is defined as a transform pair (ECC
insert/check) plus scrub-as-maintenance-client, with `HAS_ECC` ∈
{OFF, DETECT, CORRECT} and a reserved CSR surface. Today the RTL is that
skeleton only (`HAS_ECC = 0` elaborates to straight wiring) and no
controller instantiates it. Beyond that, RAS features are added only when a
customer needs them, at which point the Micro Architect decides. The
skeleton is deliberately *not* a menu.

**Reason.** "Possible more features in the ras plane are controlled by
params. we will discuss as needed." (the Micro Architect, 2026-10-10.) A plane whose
feature list is speculative is a plane nobody can validate; the transform
pair is the only RAS structure with two customers today.

## 10. The return path is its own contract — and perfect is the enemy of good

Read data returns under its own ordering contract, on its own block: the
return ring (`mc_rd_return_ring` in AR order, `mc_rd_return_ring_id` per AXI
ID) on the per-burst path, the return FIFO (`mc_rec_rd_return`, issue order,
no reorder) on the record store. It does not ride the descriptor seam, and
the seam's symmetry goal must not absorb it. Unify the seams in a future revision if a
real customer appears; until then a separate, honest contract beats an
elegant one that is wrong.

**Reason.** The descriptor seam (Ch 2.2) is command-direction; forcing the
read-data reorder through it would couple every drop-in feature to AXI
ordering. The record store kept the contract separate and made it simpler:
its read CAM issues same-ID reads in AR order, so the return needs no
reorder at all (Micro Architect, 2026-12-10: "fifo only please. this is the
proper uarch."). Micro Architect ruling, 2026-10-10: "never let the perfect get in the way
of the good."

## 11. A block with one customer stays rock-side

The two-customer rule, promoted from the common-ip README to doctrine: a
block moves to common-ip only when it has two live customers at extraction
time; speculative one-customer abstractions stay in the research controllers
no matter how clean the dedup looks.

**Reason.** Common-ip exists so features compose across controllers, not so
that code is written once. Every block in common-ip today met the rule at
extraction, and the blocks that joined since meet it too: the DDR2 / LPDDR2
init sequencer, mode register and refresh controller (customers pumice and
granite), the page policy (every controller on `mc_scheduler_plane`), the
DDR3 init sequencer, mode register, refresh controller and training blocks
(gabbro and scoria). The record store is the exception on record: it was
written into common-ip on 2026-12-12 for pumice (MC-043) under the Micro
Architect's ruling that every controller would move to it, had granite as
its second customer from 2026-12-15 (MC-045), and has had pumice alone
since the 2026-12-18 revert. The Micro Architect ruled on 2026-12-21 that the
exception stands, for pumice and all future research controllers: the record
store stays in common-ip, and a new research controller takes it from there.
The two built products, granite and gabbro, stay on the per-bank FIFO store.
What is still rock-side (andesite's
DDR4 / LPDDR4 init, mode register, refresh, ZQ, page policy, power-down and
training blocks) is there because it has one customer; its extraction waits
for the second (diorite).
