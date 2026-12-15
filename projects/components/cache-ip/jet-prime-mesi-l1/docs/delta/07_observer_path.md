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
# jet-prime delta 07: the observers lose no event

**Status:** landed 2026-12-05 (Micro Architect-approved RTL change). The seventh place
jet-prime differed from jet; jet took the same change on 2026-12-15 (jet
ISSUE-005: `jet_mon_merge`, both observers at `GROUP_QUEUE=1`), so it is
no longer a difference. jet's
[MAS ch04](../../../jet-mesi-l1/docs/jet_mas/ch04_monbus_observation/01_event_map.md)
and [HAS ch04/02](../../../jet-mesi-l1/docs/jet_has/ch04_interfaces/02_observation_monbus.md)
still describe the observation path as jet has it: the same event classes,
payloads and codes, which jet-prime keeps. This chapter is the output path
behind them, which jet-prime changed.

## What was lost, and where

Each `jet_prime_top` has two observers: the shared `l1_monlite` (core
events) and `jet_prime_monlite` (J7: MSHR, write-back and stall events).
They fed a three-client `monbus_arbiter` with the fabric plane's
transport observers (whose classes are tied off, so that client is
silent). After commit 77d725ad1 rig (a)'s drain takes every packet a
cycle, so every loss happened inside the cache.

Measured on rig (a) (`observer_exact_test`, FULL r128k_we64, depth 16,
10,000 transactions a side, cache 0; the TB-side `OBS_DIAG=1`
breakdown):

| | `l1_monlite` | `jet_prime_monlite` |
|---|---|---|
| events offered (rate) | 34,959 (0.279 / cycle) | 38,231 (0.306 / cycle) |
| cycles with 2 / 3+ classes firing | 9,238 / 96 | 8,176 / 158 |
| lost | 904 | 4,742 |
| ... queue full | 648 | 1,716 |
| ... second slot's deferral register busy (queue not full) | 160 | 2,868 |
| ... third class in the cycle (queue not full) | 96 | 158 |
| worst class | TRANSITION 345, FILL_START 297 | MSHR_OCCUPANCY 3,953 |
| longest busy run / most events in 64 cycles | 15 / 39 | 14 / 44 |

: Table 7.1: observer losses before, FULL r128k_we64, cache 0

Two mechanisms, each about half:

1. **The intake.** The two-intake engine writes two events a cycle at most,
   the second through a one-entry deferral register that must be free.
   Two co-firing cycles in a row lose the second one's runner-up however
   empty the queue is. 256 of l1_monlite's 904 and 3,026 of
   jet_prime_monlite's 4,742 were lost this way. An MSHR alloc or retire
   changes the occupancy the next cycle, so MSHR_OCCUPANCY fires beside
   the following event and loses the slot.
2. **The arbiter.** `monbus_arbiter` runs `arbiter_round_robin` in
   grant-acknowledge mode: after a grant whose client has no other
   requester beside it, the grant drops for a cycle before the next one.
   A client alone gets one packet every two cycles. The arbiter sat idle
   with a request waiting in 13,718 of 125,093 cycles; the observers
   waited 16,555 (core) and 18,871 (J7) cycles; it delivered 0.559
   packets a cycle against 0.585 offered, and the four-deep queues filled
   (the rest of the loss).

This was not l2f's bottleneck. The port carries one packet a cycle and the
cache offers 0.585 to 0.61 on the heaviest cells: sharing one port is
feasible, it only deepens the queue each observer needs. A model over the
captured per-cycle class trace of all three FULL cells, with a queue entry
per busy cycle and one packet a cycle out:

| Cell | own port each: peak entries core / J7 | one shared port, no idle grant: peak entries core / J7 |
|---|---|---|
| r128k_we64 | 3 / 7 (cache 1: 3 / 9) | 10 / 13 (cache 1: 10 / 15) |
| disjoint64k_we64 | 4 / 7 (3 / 8) | 8 / 13 (9 / 18) |
| hot16_we179 | 4 / 6 (3 / 5) | 7 / 10 (7 / 9) |

: Table 7.2: queue depth each structure needs (model, busy-cycle entries)

Separate MonBus ports per observer would halve the depth, and rig (a)'s
per-client tally lanes could take them. They would also add four tally
lanes (at l2g's measured cost, about 710 LUTs each) and change
`jet_prime_top`'s ports and its five instantiators, one of them an onyx
bench owned elsewhere. A 32-entry queue in distributed RAM costs what a 16-entry one
does, so the shared port with deeper queues won.

## What changed

- **`l1_mon_group_queue`** (new, common-ip). One queue entry per busy
  cycle: the fire mask, each class's payload at its own field width, and
  the cycle's timestamp, in `gaxi_fifo_sync` distributed RAM. A single
  write takes every co-firing class, so nothing is lost while the queue has
  room. The head entry is serialized one packet a cycle, lowest class index
  first (the priority order the two-intake engine used), into a
  registered output. A cycle that fires into a full queue loses all its
  events and the parent counts them. The drop report rides the queue as
  an entry of its own. Each class's packet type and event code are
  parameters of the queue (`EV_PTYPE` / `EV_CODE`), not ports: an entry
  becomes its packet cycles after it fired, and nothing the parent drives
  at drain time can change which class it reports as.
- **`l1_monlite` and `jet_prime_monlite`**: `GROUP_QUEUE` (default 0, the
  two-intake engine) and `GROUP_DEPTH` (default 32). The drop counter and
  report rule stay in the observer, under the names the shared formal
  (`monlite_drop_props.svh`) checks. Each observer keeps one class
  table (`CLASS_PTYPE` / `CLASS_CODE`) that both engines read: the
  candidate table takes its type and code from it, and the group queue
  gets it as its parameters. Both default builds are sequentially
  equivalent to the modules before the parameters existed (yosys
  `equiv_simple` + `equiv_induct`, every `$equiv` cell proven; the same
  flow on `GROUP_QUEUE=1` reports 199 unproven, so it is not vacuous).
  amber and jet build the default.
- **`jet_prime_coh_core`** builds both observers with `GROUP_QUEUE=1`,
  depth `MON_GROUP_DEPTH` (32).
- **`jet_prime_mon_merge`** (new) replaces `monbus_arbiter` in
  `jet_prime_top` and `jet_prime_ace_top`. Each client lands in its own
  two-deep `gaxi_skid_buffer`, and its ready is that skid's registered
  `wr_ready`: no client's ready depends on another client's valid, and no
  combinational path leaves the merge toward an observer. The pick is
  round-robin over the skid heads from the client after the last one
  granted (a rotation, checked at a non-symmetric request set in formal),
  one packet a cycle with no idle grant, into an output register; the
  consumer's ready reaches only that register's load and the skids' read
  side. (The first cut picked straight from the observers' output
  registers, which put a combinational path from every client's valid
  through the pick into each observer's ready and on into its read
  pointer and output register; the review flagged it.)

The MonBus port, its width, every packet's fields and the host's bin map
are unchanged; no rig file changed. The observers still never drive the
measured path.

## Result

Rig (a), `observer_exact_test` at FULL (10,000 transactions a side, depth
16), both caches:

| Cell | lost before (core / J7, cache 0; cache 1) | lost after | peak queue entries after (core / J7, cache 0; cache 1), of 32 |
|---|---|---|---|
| r128k_we64 | 904 / 4,742; 988 / 4,731 | 0 | 9 / 12; 8 / 14 |
| disjoint64k_we64 | 1,126 / 3,478; 1,133 / 3,433 | 0 | 7 / 12; 8 / 17 |
| hot16_we179 | 819 / 2,181; 777 / 2,198 | 0 | 5 / 9; 6 / 8 |

: Table 7.3: observer losses before and after (peaks as the queue's count reports them; the final merge with per-client intake skids)

Every event offered was handed to the drain, and the test now asserts zero
loss in all four observers, no cache drop report in the tally, and the
cache bins equal to the events the observers were offered (core bins 0-3
and 5-9, J7 bins 19-24, both caches summed). The worst cell leaves 15 of
32 entries free. With the intake skids an observer waits on the merge only
while its own skid is full (cache 0, r128k_we64: 8,765 core and 14,797 J7
waiting cycles, against 16,555 and 18,871 behind the house arbiter); the
merge's output never idles while a skid head is waiting (formal
`ap_no_idle`).

## Cost

Out-of-context `jet_prime_top` on the Genesys 2 part
(`ref/fpga/tcl/ooc_cache.tcl`, 10 ns, 0.2 ns clock uncertainty, default
directives, one placement; before = the tree at 80dd35b5d):

| | before | after | delta |
|---|---|---|---|
| LUTs (of which LUT as memory) | 6,225 (1,192) | 6,090 (1,354) | -135 (+162) |
| registers | 5,240 | 5,046 | -194 |
| observer path: both monlites + arbiter / merge + queue RAM, LUTs | 1,475 | 1,331 | -144 |
| observer path, registers | 1,371 | 1,176 | -195 |
| WNS | +0.566 ns | +0.926 ns | |

: Table 7.4: OOC cost

The two 32-entry group queues are distributed RAM (Vivado reports their
344 LUTs at the top level). The merge is 471 LUTs and 790 registers: three
two-deep intake skids and the output register, against the house
arbiter's 547 LUTs and 1,004 registers (three input skids and an output
skid). No observer path is among the 20 worst (the 20th is +0.992 ns); the
worst path is in the control and CPU planes. One placement; the rig build,
its three placements and the board run are the Micro Architect's.

## Verification

| Layer | What | Result |
|---|---|---|
| Rig (a) | `observer_exact_test`: zero loss in all four cache observers, no cache drop report, cache bins equal the events offered; gate, func and FULL (every shape); the rig's gate suite | see Table 7.3; gate suite 10/10 |
| Observer units | `test_l1_monlite` and `test_jet_prime_monlite` add `gq` (GROUP_QUEUE=1, depth 4: the tap scenarios with forced-full drops counted and reported) and `gq32` (depth 32: co-firing bursts with the bus free lose nothing, every fired event arrives) cells, scored against a cycle-exact model of the queue (`common-ip/dv/tbclasses/mon_group_queue_model.py`, which also predicts `monbus_valid` every cycle); the two-intake cells are kept | all levels PASS; jet gq32 FULL: 8,722 events in 240 bursts, up to 6 classes in a cycle, peak 21 of 32 entries, 0 lost |
| jet-prime | unit, core, pair rig and parity suites | gate 23/23, FULL 161/161 |
| amber, jet, common-ip | gate suites: `l1_monlite`'s default build is theirs | 39/39, 19/19, 177/177 |
| Equivalence | `l1_monlite`, `jet_prime_monlite` default builds against HEAD (yosys `equiv_induct`) | all `$equiv` cells proven (2,978 and 3,438); `GROUP_QUEUE=1` against the same reports unproven cells, so the check is not vacuous |
| Formal, new | `formal/common-ip/l1_mon_group_queue`: a freely chosen event leaves in order with its class's type, code, payload and timestamp; nothing invented; drained means all emitted; loss only into a full queue; output held while stalled. `formal/jet-prime/jet_prime_mon_merge`: one take a cycle, packets conserved and in per-client order, a waiting head passed over at most twice, no idle grant, a lone client never refused | covers PASS; group queue BMC PASS depth 18; merge BMC clean through step 17 (time-boxed; k-induction tried, not closed -- see the .sby); 10 mutations, each caught |
| Formal, existing | `monlite_drop_props.svh` (lost-event count saturates) on `l1_monlite` and `jet_prime_monlite`, default and `GROUP_QUEUE=1` | prove (k-induction) and cover PASS, all eight tasks |
