<!-- Managed by the `tasks` convention: see /vault/tracking/INDEX.md. -->

# projects/components/utility-ip/converters — bugs

**Next ID: BUG-019** — never recycle a number, even when its item closed.

A DEFECT with a reproduction: something behaves wrongly and we can say what correct looks like. If you cannot state the expected behaviour, it is an ISSUE, not a bug.

Each item is **its own file**, `<ID>.md`, inside the directory for its state.
Moving an item between states is `git mv`, so an item is in exactly one state
by construction rather than by discipline.

| State | Count | What |
|---|---|---|
| [open/](open/) | 3 | accepted, not started |
| [active/](active/) | 0 | in progress right now |
| [closed/](closed/) | 15 | done (kept for history) |
| [dropped/](dropped/) | 0 | ended without completing |
| [deferred/](deferred/) | 0 | parked pending a named condition |

## Open

- **BUG-018** — axi4_to_axil4_wr parked-aw check fails at SEED=84698: the burst B never comes after the pending W clears (gate cells, same on RDS-DV 1.3.1)
- **BUG-010** — peakrdl_to_cmdrsp presents every access to the regblock twice (singlepulse fields fire for 2 cycles)
- **BUG-016** — axi4_dwidth_to_axil4_wr_chain narrow_within_wide gets 1 narrow beat per wide beat at 128 to 64 (params6/7/8, every level; 64 to 32 and 128 to 32 pass)


## Closed

- **BUG-017** — uart_axil_bridge / axi4_to_apb4_convert Synth 8-7137 registers: latent sim/synth mismatch; area-strategy board build answered "0X" and autodetect failed (MC-044) -- RESOLVED 2026-12-15: constant reset or a clock-only block, no 8-7137; pumice / granite / gabbro boards 0 mismatches, same-tree A/B
- **BUG-015** — axi4_to_apb4_convert misaddressed every beat after the first of a sub-word burst (start seeded word-aligned) — RESOLVED 2026-10-24: the true start address is seeded; shim test drives sub-word INCR / WRAP; build-mixb narrow / chaos on the board 6/6 (were 0/6)

- **BUG-014** — axil_to_axi4_wide_align_wr deadlocked a slave that waits for WVALID before AWREADY (A3.3.1) — RESOLVED 2026-10-24: AW and W presented together, either handshake first; build-mixb w_first in sim and on the board

- **BUG-013** — axi4_to_axi3_wr deadlocked a slave that waits for WVALID before AWREADY — RESOLVED 2026-10-20: the direct AW's descriptor is queued when offered; build-xmix w_first on the board

- **BUG-012** — a split write lost its B when the slave answered its first part before its final AW issued — RESOLVED 2026-10-20: the B-CAM entry is pushed at the FIRST master AW with the part count; board narrow 300/300 (was ~1 hang in 50 runs)

- **BUG-011** — axi4_to_axi3 chopped an unaligned INCR into chunks that stay
  unaligned (later chunks' first beats looked partial at the AXI3 slave);
  found by the Genesys 2 bridge stress model, sim and board; chunk address
  aligned, RED-verified regressions; closed 2026-10-19

- **BUG-009** — beat-level R interleave across IDs now supported: per-ID
  reassembly layer in the read converter (demux by RID, shared beat pool,
  one-outstanding-burst-per-ID reservation, burst-at-a-time feeding of the
  untouched axi_data primitives); interleave + burst-OOO regressions
  RED-verified against the pre-fix RTL; closed 2026-10-04

- **BUG-008** — dwidth converter split-fold assumes in-order B across IDs
- **BUG-001** — axi_data_dnsize burst-tracking LAST: early LAST on TRACK_BURSTS
- **BUG-002** — the dnsize and upsize test files are decorative: 22/22 configs fail when asserted
- **BUG-003** — dnsize DUAL buffer: dropped beats and misplaced LAST
- **BUG-004** — downsize converters truncate AWLEN/ARLEN on long bursts
- **BUG-005** — dwidth rd RRESP fold used bitwise OR; SLVERR|EXOKAY inflated to DECERR
- **BUG-006** — axi4_to_axil4_wr: parked burst AW deadlocked a pending single-beat W
- **BUG-007** — converters RTL used manual async reset, against the components mandate
