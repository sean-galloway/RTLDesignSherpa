<!-- Managed by the `tasks` convention: see /vault/tracking/INDEX.md. -->

# projects/components/cache-ip/amber-mesi-l1 — bugs

**Next ID: BUG-010** — never recycle a number, even when its item closed.

A DEFECT with a reproduction: something behaves wrongly and we can say what correct looks like. If you cannot state the expected behaviour, it is an ISSUE, not a bug.

Each item is **its own file**, `<ID>.md`, inside the directory for its state.
Moving an item between states is `git mv`, so an item is in exactly one state
by construction rather than by discipline.

| State | Count | What |
|---|---|---|
| [open/](open/) | 0 | accepted, not started |
| [active/](active/) | 0 | in progress right now |
| [closed/](closed/) | 9 | done (kept for history) |
| [dropped/](dropped/) | 0 | ended without completing |
| [deferred/](deferred/) | 0 | parked pending a named condition |

## Open

(none)

## Active

(none)

## Closed

- **BUG-009** ([page](closed/BUG-009.md)) — a pending-fill snoop with no beats landed promised data (Chinnakonda §7.8); `PF_GUARD` gated on a landed beat and on in `amber_ace_top`; FULL clean (amber, common-ip, onyx); formal `prove_pfg` BMC depth 48, every clause mutation-checked. Closed 2026-12-14 on the Micro Architect's word.
- **BUG-001** — miss_fill FULL soak txn 6040 (oracle miss + dirty-victim
  drain vs DUT hit): TB model bug, the BUG-002 stale-corpse eviction
  clobbering a live duplicate line's state. Masked at HEAD by the #106 RNG
  shift; proven and fixed via worktree at 7a3fe3000. Closed 2026-10-27.
- **BUG-002** — control FULL snoop soak 2126 (CRRESP IsShared vs 0): TB
  eviction accounting retired a live line through a dead {tag, I} corpse
  slot holding its stale tag; the DUT answered truthfully. Fixed by
  guarding the retire on the victim slot's pre-write validity (also
  `_replay_models` and monlite). Closed 2026-10-27.
- **BUG-003** — tally bins all zero on some seeds ("MonBus observation path
  is silent"): the path was never silent -- two stacked test-side bugs
  (CAM_LOAD VALID at bit 16 vs the regblock's bit 31, and write64's hi-word
  clobber through the tally's WSTRB-blind cfgw wrapper) emptied the legal-set
  CAM on every run; the seed flake was the smoke sweep reading bins with no
  freeze while the tally's registered readback leaked mid-RMW counts of the
  UNEXPECTED bin. Fixed test-side 2026-10-27; the wrapper wart filed as
  misc BUG-003.
- **BUG-004** — pend_eff repeat-snoop resolution dropped a store: an armed
  DOWNGRADE_S then READ_ONCE on an in-flight write-miss fill resolved the
  repeat snoop against the original post-fill M, armed INVALIDATE_I, and
  the commit installed I over the merged store. Real RTL bug in common-ip
  l1_control, inherited by jet_control (found by the jet FULL grid,
  2026-10-29). Fixed in 31db0cc9a (effect chains against the armed state;
  CRRESP stays at the post-fill row); pinned by PendArmedDowngradeRO
  (directed, RED pre-fix), the oracle row IM+SNOOP_READ_ONCE+in_pending=S,
  and the formal ap_pend_chain property. Closed 2026-10-29.
- **BUG-005** ([page](closed/BUG-005.md)) — amber_pair_fabric's write-port arbiter: the last winner kept top priority (same code as jet BUG-006). P2. Filed 2026-11-26. Fixed 2026-11-26 with jet BUG-006 (arbiter_round_robin, req/grant/ACK mode, the kick in the request); amber full 121/121; closed.
- **BUG-006** ([page](closed/BUG-006.md)) — the Genesys2 harness tally_latch_bank_test cleared the tally while the MonBus path was still delivering (seed-dependent false failure, gate seeds 2 and 68390). P3. Filed and closed 2026-11-26: drain before the clear.
- **BUG-007** ([page](closed/BUG-007.md)) — the Genesys2 amber pair harness decoded 64 B of its 4 KB harness_csr window (same code as jet BUG-007; latent here). P3. Filed and closed 2026-11-26: decode addr[11:2].
- **BUG-008** ([page](closed/BUG-008.md)) — tally_latch_bank_test asserted non-decreasing latched timestamps, but each cache stamps its own packets before monbus_arbiter merges them (seed base 3568510502 failed). P3. Filed and closed 2026-11-26: slot i checked against the i-th accepted watched packet.
