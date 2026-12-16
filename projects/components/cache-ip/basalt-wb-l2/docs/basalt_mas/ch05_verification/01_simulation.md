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

# Simulation

Pattern-B cocotb under `dv/`, at gate / func / full, through the area Makefile (`make clean-all && make run-all-*-parallel`).

| Test | Drives | Checks |
|---|---|---|
| `test_basalt_top` | RDS-DV AXI4 masters above (four readers on three IDs, two writers), AXI4 slave BFMs with a MemoryModel below (out of order, R interleaved, randomized ready and latency), a randomized MonBus ready | every read byte against the shadow plus the writes in flight with it; a final exact read-back of every touched line; every read and write given exactly one verdict (counter conservation); every MonBus class against its counter, net of the drop reports |
| `test_basalt_parity` | a committed cache_sim trace (common-ip `dv/traces/`) replayed as one serial stream of whole-line write-back reads at `MSHR_COUNT = 1` | `cnt_rd_hit` and `cnt_rd_miss` equal the cache_sim JS golden's hits and misses exactly, for LRU, FIFO and RANDOM (the recorded LFSR extension), with no replacement fallback; every read's data against the shadow |
| `test_basalt_counters` | a directed sequence at the 16-set geometry, `USE_MONITOR` 1 and 0 | each step's exact counter deltas and MonBus packets: miss and fill, hit, write hit, merge, allocations with a clean and a dirty victim, a non-cacheable pass-through, Device read and write over held dirty lines, an errored fill (SLVERR once, the line re-fetched after), the perf mask, the address window |
| `test_basalt_latency` | one transaction at a time, every BFM delay 0, at the default geometry: write allocate, write hit, partial hit, read hit, a Device write, a read miss, on four lines each; then 16 allocating line writes from four writers at once (ISSUE-005) | each kind's handshake-to-handshake cycles exactly equal to Table 3.2, identical across the four lines; the stream's first AW to last B exactly 175 cycles at `WR_SLOTS` 2 and 140 at 3 and 4 (one cell per slot count; Chapter 3.1); the data against the shadow and a final read-back |
| `test_basalt_reblock` | ISSUE-001's race, built on purpose at the 16-set geometry with memory delay 16: per trial, two or three readers issue back-to-back read misses into one set while both its ways wait on fills, and one allocating line write to the same set starts at a swept delay (32 trials) | per write, the lookup's verdicts at `basalt_ctrl`: no read `ALLOC` in the write's set while the write waits (the sim form of `ab_claim_set`), and at most three `WAIT` rounds (Chapter 2.2, the bound); the data against the shadow and a final read-back. The RTL before the claim fails it: 10 of 32 writes lose their set while waiting, each 27 cycles later to `BRESP` |
| `test_basalt_flush` | the rigs' flush (BUG-001): a region of whole lines written (dirty, every write allocating), read twice (hits), then read with AxCACHE 0000 from up to eight readers at once, each burst on a new AXI ID (or one ID), memory out of order | every beat against the shadow, matched to its read by RID; one `evict_dev`, one `pass_rd` and one victim write per line; a final read-back; the return order: on several IDs the flush comes back out of AR order (248 of 256 bursts at 256 lines, depth 8), on one ID in order |
| `test_basalt_onyx_rig` | onyx's pair rig (two jet_prime caches, onyx_ccu, the shared sdpram, onyx's ACE-Lite IO port) built with `L2_SEL = 1`, so `basalt_top` sits on onyx's memory port; OnyxPairRigTB's directed scenarios and dual-CPU plus IO soak | every scoreboard of onyx's rig unchanged (the two-cache lockstep model, ACE compliance, onyx's observer and counters); only the TB's backdoor view of memory reads through basalt's tags, data array and victim entry (`BasaltOnyxRigTB`), since basalt is now memory's point of coherence |

: Table 5.1: Tests

The `test_basalt_top` FULL grid crosses `CACHE_KB` / `WAYS` {2 KB / 2 (the 16-set formal geometry), 32 KB / 4, 128 KB / 8} x `REPL_POLICY` {LRU, FIFO, RANDOM} x `MSHR_COUNT` {1, 2, 8, 16} x `VICTIM_DEPTH` {1, 2, 4}, 6000 accesses a cell; FUNC adds two cells with a starved MonBus (15% ready: drops reported exactly; 2%: drops past the 8-bit count's ceiling). FUNC also runs five cells at `WR_SLOTS` 3 and 4 (a thrashing 2 KB cache, 32 KB, and the default geometry), each with one more writer than there are slots so every slot fills (`TEST_WRITERS`), and FULL adds 48 more (the three geometries x `MSHR_COUNT` {2, 8} x `VICTIM_DEPTH` {1, 4} x {LRU, RANDOM} x `WR_SLOTS` {3, 4}). Turning the older-first lookup rule off fails three of the five FUNC cells with data mismatches. The memory BFM cannot answer a write with an error, so the drain-error path (`VICT_ERR`) is checked in formal (Chapter 5.2: the `cp_vict_err` cover and `ap_vict_err`), not simulated. `test_basalt_onyx_rig` runs onyx's two rig geometries against basalt at 2 KiB / 2 ways (MSHR 2, and MSHR 1 blocking), 32 KiB / 4 ways and the 128 KiB / 8-way default, plus onyx's L1 knob sweep against the 2 KiB basalt: 34 cells at FULL. basalt completes fills out of order where the sdpram does not, and the grid found a coherence bug in jet-prime that in-order memory had hidden (jet-prime BUG-006: a stale claimed tag of a line in a lower way hid its live copy from a snoop); it is fixed in jet_prime_control.
