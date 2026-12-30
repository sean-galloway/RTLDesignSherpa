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

# Family Doctrines

The original five doctrines are in
[02_family_doctrine.md](../../../common-ip/docs/02_family_doctrine.md) and
remain in force; they are not restated here. This chapter holds doctrines
6 to 15. Each is one rule, its reason, and where it was settled. Doctrines
6 to 11 date from the first extraction of common-ip (2026-10-10);
doctrines 10 and 11 are restated to the rulings since; doctrines 12 to 15
are rulings of the Micro Architect from 2026-12-18 to 2026-12-27.

## 6. Timing registers are cycle counts

Every timing register in the family holds a count of controller-clock
cycles, never nanoseconds. Its correct value depends on the clock
frequency. A frequency change invalidates the whole timing set at once,
and software must re-derive and reprogram it before traffic resumes. Stale
values violate real DRAM timings and present as data corruption, not as
errors.

**Reason.** The early controller books carried timing registers "in
cycles" without saying what binds them to a clock. Settled 2026-10-10;
every controller book carries the warning at its register map.

## 7. Parameterize width, never personality

A build parameter expresses a width, a depth or a count. Behaviour that
can be chosen at run time is a register field (doctrine 1). A choice whose
combinations with the other parameters would mostly be illegal is a family
boundary, not a parameter. The test has three parts: every combination of
parameters is legal; a parameter changes how much hardware is elaborated,
not what it does at run time; the verification cost grows with the
parameter, not with the product of all parameters.

**Reason.** Refresh across the generations fails the first part, so
refresh is one controller per generation (`mc_xddr2_refresh_ctrl`,
`mc_xddr3_refresh_ctrl`, `mc_xddr4_refresh_ctrl`) and not one parameterized block.
The DFI revision fails it too (Chapter 6). The storage-plane is the same
kind of boundary: it is a block chosen by the flavor, and `NUM_QUEUES` on
the per-bank FIFO store is a count inside one block.

## 8. Safety is structure, policy is a register

Behaviour that keeps the DRAM or DFI legal is fixed RTL structure; no
run-time bit may disable it. Policy that may be chosen at run time (page
policy, refresh mode, read against write) is a register field. When a
feature could be either, decide first which it is; a run-time bit that can
violate a DRAM or DFI limit is itself the defect.

**Reason.** Settled 2026-10-10 so that the question is asked once, at
design time.

## 9. RAS features are added when needed

The RAS plane (`mc_ras_plane`) is a skeleton: with `HAS_ECC` 0 it is
wiring, and no controller instantiates it (Chapter 4). RAS features are
added when a customer needs one, and the Micro Architect decides then. The
skeleton is not a menu.

**Reason.** "Possible more features in the ras plane are controlled by
params. we will discuss as needed." (the Micro Architect, 2026-10-10.) A
plane whose feature list is speculative cannot be validated.

## 10. The read return is its own contract, set by the store

Read data returns through its own block in the axi4-plane under its own
ordering contract, chosen by `RD_RETURN_RING` to match the storage-plane
(Chapter 4): the ring restores AR order for the per-bank FIFO store; the
FIFO returns in issue order for the record CAM store. It does not ride
the record seam.

**granite and gabbro keep the read return ring.** Removing it was
proposed and modelled (memory-controllers MC-059) and dropped on
2026-12-27: "ok, keep the ring." It is not to be proposed again.

**Reason.** Forcing AXI read ordering through the seam would couple every
storage feature to AXI ordering. Each store gets the cheapest return that
is correct for it: the record CAM store orders same-ID reads at issue, so
a FIFO is enough; the queues do not, so the ring does the work. "Never
let the perfect get in the way of the good." (the Micro Architect,
2026-10-10.)

## 11. A block with one customer stays with its controller

A block moves to common-ip only when it has two live customers. A
one-customer abstraction stays in its controller's tree however clean the
sharing looks.

**Reason.** common-ip exists so that features compose across controllers,
not so that code is written once. The DDR2 and DDR3 init, mode-register,
refresh and training blocks each have two customers and are in common-ip.
the DDR4 blocks had one (andesite) and stayed in andesite's tree until
diorite had RTL; on 2026-12-29 diorite became their second customer and
they moved to common-ip as `mc_xddr4_*` (memory-controllers MC-066, step
1).

**The record store stays in common-ip for pumice and all future research
controllers** (ruled 2026-12-21). When it was ruled it had one customer;
since 2026-12-27 `mc_store_cam` has three (pumice, scoria, andesite), so
it now meets the rule without the exception.

## 12. One axi4-plane for every controller

There is one axi4-plane, `mc_axi4_plane`, and every controller builds it.
It works with every storage-plane and every scheduler plane, and it has no
per-store mode. It is called the axi4-plane, never a host plane.

**Reason.** "There MUST be a single axi4-plane that works with ALL
storage-planes and scheduler-planes." (the Micro Architect, 2026-12-27;
memory-controllers MC-062.) Two host planes meant two sets of AXI
behaviour to verify and two places for the same defect.

## 13. Two approved storage-planes; the rest are archived

Only `mc_store_cam` and `mc_store_bank_fifo` (with `NUM_QUEUES`) exist.
Every other store the family has built is in `common-ip/rtl/*/archive/`,
is built by no controller, and is not offered again as an option.

**granite never gets a record store or a CAM.** Its queues hold the
requests, each bank exposes its head and head2, and only those issue
(ruling of 2026-12-18, "option A").

**Reason.** Ruling of 2026-12-27 with doctrine 12 (memory-controllers
MC-062). Each store kept alive is a scheduler contract kept alive; two is
what the flavors need.

## 14. Partial-burst padding is always in the axi4-plane

A request that does not fill a whole DRAM burst is padded in the
axi4-plane, in both directions, for every store: zero-strobe beats on a
write, dropped beats on a read. A storage-plane never pads.

**Reason.** Ruling of 2026-12-27 (memory-controllers MC-062). Padding in
a store made the write data interface differ per store, which doctrine 12
forbids.

## 15. One IP at a time; LPDDR waits for a board

Work proceeds one controller at a time. LPDDR paths are taken up only
once an LPDDR board exists; until then the LPDDR RTL that is written is
kept building and simulated where tests exist, and nothing more.

**Reason.** Ruling of the Micro Architect, 2026-12-27. A path that cannot
be run on a board cannot be closed, and half-finished paths in several
controllers at once cost more than they return. The method each change
follows (model, simulation, board, formal last) is in the class books.
