<!-- Managed by the `tasks` convention: see /vault/tracking/INDEX.md. -->

# vault/tracking/projects/components/cache-ip/common-ip — bugs

**Next ID: BUG-004** — never recycle a number, even when its item closed.

A DEFECT with a reproduction: something behaves wrongly and we can say what correct looks like. If you cannot state the expected behaviour, it is an ISSUE, not a bug.

Each item is **its own file**, `<ID>.md`, inside the directory for its state.
Moving an item between states is `git mv`, so an item is in exactly one state
by construction rather than by discipline.

| State | Count | What |
|---|---|---|
| [open/](open/) | 0 | accepted, not started |
| [active/](active/) | 1 | in progress right now |
| [closed/](closed/) | 2 | done (kept for history) |
| [dropped/](dropped/) | 0 | ended without completing |
| [deferred/](deferred/) | 0 | parked pending a named condition |

## Open

(none)

## Active

- **BUG-003** ([page](active/BUG-003.md)) -- ACSNOOP MakeInvalid was 4'hC (reserved; IHI0022 gives 4'b1101), and ReadClean / ReadNotSharedDirty / DVM were not decoded. Ruled and fixed 2026-12-20: 0xD, ReadClean and RNSD as ReadShared, DVM as a no-op. FUNC green; six Genesys2 rigs 1560/1560 cells identical; formal found a DVM drain livelock in jet / jet-prime, fixed 34a5ad680, five rigs 1450/1450 identical again, but the fix cost setup margin; retimed in cbf5b4b55 (equivalent), margin recovered, five rigs 1450/1450 identical; last safety proofs running. Mirrors RDS-DV #90.

## Closed

- **BUG-002** ([page](closed/BUG-002.md)) — the monlite drop count (l1, jet, jet-prime, onyx) wrapped instead of saturating when one cycle lost three or more events near the top; fixed 2026-12-04 (9-bit sum, saturate on the carry), proven per monlite by k-induction from any state, every area FUNC and FULL green. Closed 2026-12-04
- **BUG-001** ([page](closed/BUG-001.md)) — the Genesys2 cache-ip rigs' dual sweeps never overlap the two injectors: the host starts them with two UART writes >= 16 ms (1.6M cycles) apart, longer than any cell runs. Found 2026-11-26 (onyx bin 7 hot set); every board dual result is two single-injector runs back to back; fixed 2026-11-27 with a harness GO (one write starts both); CLOSED 2026-11-27 after every rig's board re-run (the first concurrent runs found jet BUG-008)
