# ISSUE-005: jet's core observer saturates on the Genesys2 jet rig: every dual cell drops events (GROUP_QUEUE=0)

**Priority:** P3 (observability only; no functional effect).
**Status:** CLOSED 2026-12-15 (on the Micro Architect's word)
**Owner:** cache-ip

Found 2026-12-14 in the jet BUG-014 board A/B (jet rig bin26 against bin25, TS 20261214T171136Z against 20261213T073123Z).

## What was seen

jet's `l1_monlite` runs with GROUP_QUEUE=0, the single-event queue. jet-prime moved to GROUP_QUEUE=1 in its delta 07; the ref rig's jet-prime SELs build that.

On the jet rig, the core observer's drop report (tally bin 10) is nonzero in both runs:
- 55 of 55 dual cells
- 52 of 55 single cells

In those cells the total core packet count (bins 0-3 and 5-9) is the same in both runs: within 3.5% on dual and 0.2% on single. For example, r64k_we255 at outstanding 1 has 74,217 packets before and 74,220 after. BUG-014 adds MISS packets but only changes which events get through, not how many:

| Cell | MISS | FILL_START | DRAIN_START |
|---|---|---|---|
| r64k_we255 o1, bin25 | 608 | 7,449 | 0 |
| r64k_we255 o1, bin26 | 3,387 | 681 | 5,317 |

The drop counter saturates, so 3 reports can stand for many lost events.

The jet-prime rigs, with GROUP_QUEUE=1, show no drop cells. There, MISS rose from about 1% to about 99% of FILL_START, and FILL_START rose about 20%.

So any MonBus event count taken from the jet rig undercounts. Which events are missing depends on what else fires in the same cycle.

## Options

1. Port jet-prime delta 07 to jet: GROUP_QUEUE=1 on both jet observers, with the group-queue depth parameter. It costs LUT/RAM on the jet rig; jet-prime sized it at 32 entries of distributed RAM.
2. Leave jet at GROUP_QUEUE=0 and record that the jet rig's MonBus counts are lower bounds.

Recommendation: option 1. jet-prime already proved it, and BUG-014's MISS packets increase the load on the single-event queue.

## Ruling (2026-12-14)

The Micro Architect: port jet-prime's grouped observer queue (`GROUP_QUEUE=1`, delta 07) to jet. Order: sim, then the jet rig board pass with timing, then formal if any property is touched.

## Work (2026-12-15)

### Scope addition: the jet rig's drain

The queue was only half the problem. The jet rig drained both caches' MonBus streams through `monbus_arbiter`, `monbus_axil4_group_1wr` (three AXI-lite beats per packet) and `monbus_tally_axil`. That path carries about 0.216 packets a cycle in total. Each cache offers about 0.55 a cycle under load. The back-pressure reached the observers, so their queues overflowed whatever their depth.

The ref rig fixed the same path in 77d725ad1 with `monbus_tally_lanes_axil`. This change ports that fix to the jet rig harness (`jet_pair_harness.sv`):
- two lanes, one per cache;
- ONE_PER_CYCLE=1;
- each lane behind a 2-deep `gaxi_skid_buffer`;
- `monbus_axil4_group_1wr` dropped from `jet_pair_genesys2_top.f`.

The latch bank is now split across the lanes, so latch captures are no longer in arrival order across the two caches.

### RTL

jet-prime delta 07 (65d23d3cb) is replayed onto jet:
- `jet_monlite` gains GROUP_QUEUE and GROUP_DEPTH. `jet_coh_core` sets GROUP_QUEUE=1 and MON_GROUP_DEPTH=32 on both observers.
- The new `jet_mon_merge` replaces `monbus_arbiter` in `jet_top` and `jet_ace_top`. It has per-client 2-deep skids, round-robin arbitration, one packet a cycle and no idle grant.
- `monbus_arbiter` stays in `jet_top.f`, because the pair-rig benches use it to merge the two caches.

### Sim

- jet component suite, FULL from clean: 155 passed, 0 reruns. That is the previous 149 plus the new `jet_monlite` gq/gq32 cells.
- The jet rig has a new `observer_exact_test`. It runs `jet_pair_harness` end to end and asserts:
  - every observer's lost count is 0;
  - drop bins (4, 10, 17) and UNEXPECTED are 0;
  - the core tally bins equal the core observers' fired count;
  - the J7 bins equal the J7 fired count.

  The gate level runs 1,500 transactions per side on r128k_we64. On that cell: lost 0, core 13,251 = fired 6,667 + 6,584, J7 10,137 = fired 5,088 + 5,049, lane stall 0.

### Mutants (each in a worktree, the same test)

| Mutant | Cells | Result |
|---|---|---|
| A: GROUP_QUEUE=0, new drain | r128k_we64, 1,500 per side | pass (too light to show it) |
| A: GROUP_QUEUE=0, new drain | r128k / disjoint64k / hot16, 10,000 per side | FAIL: lost 6 / 52 / 956 |
| B: GROUP_QUEUE=1, lanes ONE_PER_CYCLE=0 | r128k_we64, 1,500 per side | pass, lost 0; lanes stall about 7,800 cycles per client (0 with ONE_PER_CYCLE=1) |

Mutant A shows the grouped queue is needed even with the new drain: hot16 loses about 1% of core events with the old queue. Mutant B shows the observers' queue absorbs a slower lane at this load. ONE_PER_CYCLE=1 stays, because it removes the stall rather than relying on the queue to absorb it.

### Rig levels (from clean, main tree)

- gate 2/2, func 4/4, full 6/6 passed, 0 reruns.
- `observer_exact_test` at full: r128k_we64, disjoint64k_we64 and hot16_we179, 10,000 transactions per side. Every cell has every observer lost 0, lane stall 0, drop bins 0 and UNEXPECTED 0. These are the cells where mutant A lost 6 / 52 / 956.

Next: the jet rig bitstream with timing and the Genesys2 board pass against bin26 (TS 20261214T171136Z). The ref rig builds `jet_top` only in its out-of-context area targets, so it has no board rebuild. Formal follows the board pass.

### Board pass (2026-12-15, jet rig bin27, TS 20261215T155523Z)

Built from a clean worktree at 68b3a5714.

**Timing met:** WNS +0.084 ns, WHS +0.051 ns. The worst setup path is not in the changed logic. It is jet's known control-to-data-array address path (`u_control/r_fq_done_ptr` to `u_data/g_way[2].mem` ADDRB): 23 levels, 82% route. Its slack has ranged from +0.053 (bin24) to +0.386 (bin26) across builds.

**Utilization against bin26:** LUT 22,621 -> 21,959 (-662, the dropped `monbus_axil4_group_1wr`); LUTRAM 2,426 -> 2,578 (+152, the group queues); FF 24,066 -> 23,894; BRAM 160, unchanged.

**Against bin26 (TS 20261214T171136Z):** one board_lock session, all steps rc=0.

| | dual bin26 | dual bin27 | single bin26 | single bin27 |
|---|---|---|---|---|
| cells identical (cycles, CRCs) | | 55/55 | | 55/55 |
| cells with a drop report | 55 | 0 | 52 | 0 |
| core drop reports (bin 10) | 1,512 | 0 | 1,348 | 0 |
| J7 drop reports (bin 17) | 19,342 | 0 | 719 | 0 |
| core packets | 2,137,360 | 5,189,922 | 981,586 | 1,910,884 |
| J7 packets | 2,044,009 | 3,246,043 | 502,515 | 1,101,112 |
| MISS / FILL_START | 299,306 / 453,456 | 721,048 / 743,771 | 64,285 / 124,822 | 227,627 / 228,707 |

The drop counters saturate, so the old reports badly understated the loss: 2.4x more core packets now reach the tally on dual cells. MISS is now 97% to 99.5% of FILL_START, as on the jet-prime rigs.

Next: formal. The `jet_monlite` gq tasks and the new `formal/jet/jet_mon_merge` harness are ported from jet-prime.

### Formal (2026-12-15)

- `formal/jet/jet_monlite`, flat regenerated from the new RTL, with the `prove_gq` and `cover_gq` tasks ported from jet-prime. prove (k-induction, depth 4), cover, prove_gq and cover_gq all PASS.
- `formal/jet/jet_mon_merge` (new; a copy of jet-prime's harness): cover PASS, every cover point reached by step 5. BMC PASS through depth 18 in 29 minutes; jet-prime's run reached step 17 in 50 minutes.
- Mutation: `r_last` never updated is caught by `ap_tagged` at step 4, as on jet-prime.

Sim, board and formal are all done.

## Closure (2026-12-15)

Closed on the Micro Architect's word. jet now carries jet-prime's delta 07: both observers use the grouped queue and the top merges through `jet_mon_merge`. The jet rig drains through the tally lanes.

Commits: 0cb331891 (RTL, DV, docs), eca7521e2 (board pass, bin27), 9cd86642c (formal).

Result: every jet rig cell is cycle- and CRC-identical to bin26, with no drop reports. The jet rig's MonBus counts are now exact, not lower bounds.
