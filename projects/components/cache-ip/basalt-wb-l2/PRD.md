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

# basalt — Product Requirements (DRAFT)

**Version:** 0.4 (draft, 2026-12-01)
**Status:** D1-D12 DECIDED (Sean, 2026-12-01, "follow the recommended"),
each on the candidate the row had recommended. The candidates are drawn from
what the family's earlier members chose and measured (Section 2.2); each row
says which precedent it follows or why it departs from one. The invariants
T1-T6 stay PROPOSED until the RTL and its proofs exist.
Amended 2026-12-06 (the Micro Architect): sizing knobs (`CACHE_KB`, `WAYS`,
`BANKS`, `MSHR_COUNT`, `VICTIM_DEPTH`, `WR_SLOTS`) are ranges here, never one
fixed value, while the microarchitecture is still being settled; a build's
value lives in the RTL default or the build and is reported by the rig.

v0.1 (2026-10-11): pencil, unit breakdown and OPEN rows.
v0.2 (Sean, 2026-10-30): client context -- basalt's terminating rig is the
gyrfalcon-A / garuda multicore system (jet x N -> onyx -> basalt ->
mem-ctrl); see
[gyrfalcon_coherent_rig](../../riscv-ip/docs/assets/graphviz/gyrfalcon_coherent_rig.png).
Below the coherency point basalt sees plain AXI4 only, so it stays
ISA-neutral by construction.
v0.3 (2026-12-01): rewritten from the pencil now that onyx v1 exists (onyx
TASK-001 closed 2026-11-30; ISSUE-003 closed 2026-12-01; onyx PRD criteria 1
to 6 met). The rows are restated against what onyx actually presents on its
memory side (Section 2.3), the reference rig's memory (Section 2.4), and the
family's precedents. New rows: D11 (rig and memory back end) and D12 (shared
blocks). Two pencil positions change, both recorded in their rows: the
cache-ip README's "inclusive" L2 (D3: an L2 with no way to invalidate the
L1s cannot be inclusive), and the tiering note's "nonblocking follow-on
earns its own codename" (D6: the MSHR technique is already proven twice in
the family, so basalt v1 carries it).

v0.4 (Sean, 2026-12-01, "follow the recommended"): D1-D12 decided on the
recommended candidates; the directory and tracker area renamed
`basalt-moesi-l2` -> `basalt-wb-l2` (D2). Same day, at the Micro Architect's request,
the PRD, HAS and MAS audited against Chinnakonda's book guideline by
guideline (Section 9).

## 1. Purpose

A shared, write-back, set-associative last-level cache that sits on onyx's
memory side: onyx's AXI4 master points at basalt's slave port, and basalt's
AXI4 master points at the house memory path. The research question is the
family's usual one, one layer down:

*What does a shared last-level cache buy a small coherent system -- in hit
rate, in DRAM traffic, in cycles per transaction at each depth, and in
area -- measured on the same sweeps that measured amber, jet, jet-prime and
onyx?*

Target client: the gyrfalcon-A / garuda coherent rig (v0.2). Until that rig
exists, the measured system is the cache-ip reference rig at onyx SEL 4
(two jet-primes behind onyx), whose no-L2 sweeps are already on disk.

## 2. Background

### 2.1 What a memory-side L2 is

basalt sits **below the coherency point**. Coherence is resolved in onyx
before a transaction reaches basalt: by then a read is a plain AXI4 read of
a line and a write is a plain AXI4 write. Nothing snoops basalt and basalt
snoops nothing, so it has no AC/CR/CD port, holds no coherence state against
the masters above it, and changes nothing in onyx's D2 subset, its CRRESP
adjudication or the D7 snoop contract. To onyx, basalt is memory. Its one
correctness obligation is therefore **transparency**: every read returns
the bytes memory would have returned without it (invariant T1).

### 2.2 What the family's progression taught

| Member | What it established | What basalt takes from it |
|---|---|---|
| amber | Blocking MESI L1; geometry, write-back + write-allocate, `sdpram_core` arrays, `*_monlite` observation, cache_sim parity, formal at a tiny geometry | The array idiom (D12), the replacement set and cache_sim parity (D8, D10), the tiny formal geometry (D4), observation that never stalls the measured path (D9) |
| jet | MSHRs as a CAM keyed by line (J1), hit-under-miss (J2), dirty victim captured at miss start and drained independently (J5), strict-stall congestion (J6), the experiment frozen before the RTL (J7) | The miss file and the victim buffer (D6, D7), the stall rules, and freezing the measured claim before RTL (criterion 5) |
| jet-prime | One AXI ID per outstanding fill with R demuxed by ID (JP3); several fills in flight were what beat the reference cache; formal bounds derived from constants, not round numbers | The back-side ID policy (D10), and that a single outstanding miss cannot compete with a system that already issues several |
| onyx | Per-line serialization in a transaction table; the hybrid slot pick (`SLOT_PICK_T`) for a bounded wait with lowest-first's combining; liveness as BMC with derived bounds; `USE_MONITOR` with exact counters; the board is cycle-deterministic, so "within noise" means "equal" | The pick rule wherever basalt chooses among waiting requests (D6), the liveness method (D10), the observation shape (D9), and how results are compared (criterion 5) |

: Table 2.1: Precedents and what basalt inherits

Two process lessons apply as well. Formal runs are time-boxed when they
launch and stopped when their depth stalls; when several changes land
together the full formal suite runs once, at the end (Micro Architect, 2026-11-30 and
2026-12-01). Board comparisons use the same sweep scale and the same
injector launch (GO) as the baseline they compare against.

### 2.3 What onyx presents on basalt's port

From onyx's memory-side chapter (onyx HAS 4.2, MAS 2.4 and 2.6), at the
reference rig's parameters (`AMBER_ADDR_WIDTH` 32, `AMBER_BUS_WIDTH` 64,
`AMBER_LINE_BYTES` 64, 8-bit IDs, `SLOTS` 18):

- **Reads.** At most one per allocated transaction: a full line, 8 beats of
  64 bits, INCR, with `ARID` = the slot index, so up to `SLOTS` reads are
  outstanding with distinct IDs. Under `DEFER_AR = 0` some of them are
  reads whose line a peer then supplies; onyx drains and drops them (the
  onyx counters measured 49 to 94 % of reads wasted on the shared sets).
  The IO port's reads (ReadOnce, ReadNoSnoop) carry the IO's own length,
  size and burst, so a read need not be a whole line.
- **Writes.** One burst at a time, system-wide, from selection to `BRESP`:
  cache write-backs (full lines, the cache's `AWID`), absorptions of
  PassDirty data (full lines, `AWID` `0xA0 | port`), and IO writes (any
  length, with strobes). onyx's write port is idle-blocked until each
  `BRESP` returns. The caches' write-backs and, since onyx BUG-009
  (closed 2026-12-03, basalt TASK-001 step 6), the absorptions carry
  `AWCACHE = 4'b1111`. Absorptions were `4'b0000` (Device) before it, which
  a cache below onyx must not allocate.
- **Ordering onyx already enforces.** No read to a line is presented while a
  write to that line is in flight (onyx BUG-002 hold), and two write-backs
  to a line leave in presentation order.

### 2.4 The memory behind the reference rig

The Genesys2 reference rig's memory is `sdpram_slave_axi4_axi4`: 512 KB of
block RAM a few cycles away. An L2 in front of memory that fast adds its own
lookup latency to every access and has nothing to save, so on that rig as
built basalt can only cost cycles. The measured claim needs memory with
DRAM-like latency behind it; D11 decides how the rig provides it.

## 3. Decisions that pick the design

| # | Decision | Candidates | What it drives |
|---|---|---|---|
| D1 | Topology position | **DECIDED 2026-12-01 (Sean): memory-side, below the coherency point** -- the position the onyx HAS future-hooks chapter and the gyrfalcon rig figure already record. Rejected for v1: a cluster L2 beside the snoop path (Chinnakonda's topology, where the L2 holds MOESI state and filters snoops). That reopens onyx's committed contract, needs a snoop path into basalt, and turns onyx D3's broadcast into a directory question before onyx's broadcast baseline has been measured against anything. | ports, state scope, whether a sharer vector means anything |
| D2 | Line state, and the directory name | **DECIDED 2026-12-01 (Sean): Valid and Dirty per line; transient state lives in the miss file and victim buffer entries, not in the tag** (jet's pattern: an MSHR owns a line in flight). No MOESI state exists at a memory-side L2, so the `moesi` infix in `basalt-wb-l2` describes the rejected D1 candidate. **With it, the directory is renamed `basalt-wb-l2`** (the pencil's own fallback), done 2026-12-01 together with the tracker area, while no RTL, filelist or tracker item depended on the path. | `basalt_tag_array`, the component directory |
| D3 | Inclusion | **DECIDED 2026-12-01 (Sean): non-inclusive, non-exclusive (NINE).** The alternatives are not available to basalt. Inclusive needs back-invalidation of the L1s when basalt evicts, and basalt has no snoop port and onyx no request to snoop on basalt's behalf. Exclusive needs clean L1 victims written into the L2 (WriteEvict), and the house caches issue Evict, which carries no data, while WriteEvict is outside onyx's D2 subset (onyx N5). Chinnakonda describes inclusion only for an L2 that tracks the L1s and filters their snoops (§10.4, with the tracking structures in §10.5), and notes an exclusive L2 must send snoops to the CPUs (§10.4); it does not discuss an L2 that can do neither, so this conclusion is ours, not the book's. This corrects the cache-ip README, which calls basalt inclusive. | tag contents, eviction side effects |
| D4 | Geometry | **DECIDED 2026-12-01 (Sean); ranges only, 2026-12-06 (Micro Architect): `CACHE_KB` 32 to 512 KiB and `WAYS` 4 to 16, elaboration parameters (the line fixed at the family's 64 B), plus amber's tiny 16-set / 2-way configuration for formal.** The PRD fixes no value inside the range: the RTL carries a default, each build sets its own, and the rig reports it (the client's `GEOM` register). The claim's rows were chosen against 128 KiB / 8 ways (256 sets): 128 KiB is four times one jet-prime and twice the pair, so the `r64k_*` rows thrash both L1s and fit in basalt and `r128k_we64` fits exactly: those are the rows where the claim is made or lost. The data array is 32 block RAMs of 36 Kb, which fits beside the pair on the Genesys2 rig and on the Nexys A7 (D11). | array dimensions, the DV matrix, which sweep rows show the effect |
| D5 | Banking | **DECIDED 2026-12-01 (Sean); range only, 2026-12-06: `BANKS` an elaboration parameter (1, 2, 4) interleaved on the low set-index bits; the value is the build's.** Chinnakonda §10.1 sizes banks to at least the number of masters because several masters send accesses at once; basalt has one master port, onyx's, and that port delivers at most one line request per 8-beat burst on R. One pipelined bank accepting one lookup per cycle covers it. The parameter is kept so the claim can be checked rather than assumed. | array duplication, the index hash, throughput |
| D6 | Miss handling | **DECIDED 2026-12-01 (Sean): a miss file of `MSHR_COUNT` entries (1 to 16; the value is the build's, not the PRD's: 2026-12-06), a CAM keyed by line address exactly as jet J1, sized by Chinnakonda §10.10 (entries x 64 B / loaded memory latency = bus bytes per cycle: at 8 B per cycle, 8 entries cover a loaded latency of 64 cycles; the D11 latency sweep checks a build's choice); hits proceed under misses (J2); a request to a line with an MSHR waits for that entry to retire; MSHR full stalls new misses only (J6), while the park list of waiting requests has room.** `MSHR_COUNT = 1` is the blocking bring-up and formal configuration. Departure from the pencil: the tiering note reserved non-blocking operation for a follow-on IP. That fit amber, whose blocking design existed to isolate a new coherence protocol. basalt has no protocol, the MSHR file is proven in jet and jet-prime, and a blocking L2 would serialize the 18 reads onyx already keeps in flight and lose to no L2 on every miss-heavy row. Where basalt must choose among waiting requests (several MSHRs ready to fill, replays after a retire), the choice uses onyx's hybrid slot pick for a bounded wait. | `basalt_mshr`, the formal surface, the measured claim |
| D7 | Write policy, allocation and attributes | **DECIDED 2026-12-01 (Sean): write-back. Allocation follows the outer attributes (Chinnakonda §14.2): only write-back traffic with an allocate bit (`AxCACHE[1]` and `[0]` set, `[3:2]` not 0) allocates, and only for a whole line -- a full-line read or a full-line, all-strobes write, which needs no fetch. Other modifiable traffic (Normal Non-cacheable, write-through, write-back no-allocate, partial lines) is served from, or merged into, a line basalt holds and passes through on a miss. A Device access (`AxCACHE[1]` clear) never completes in the array: a held line is evicted (a dirty one drains) and the access then goes to memory, a Device burst unsplit (Chinnakonda §9.10.7, §7.14; AXI4 forbids splitting it).** Refined the same day by the book audit (Section 9); as first recommended, the rule keyed allocation on `AxCACHE[1]` alone and served Device hits from the array. A dirty victim takes a victim-buffer slot when its miss starts (avoiding a fill or write that holds its data with no slot free, §10.10.3.1.1) and is read out of the array as the fill is sent: before it until TASK-007 (2026-12-10), now beside it, every beat read before the fill can overwrite it (the purpose of §9.10.2's read-out-first sequence, not the sequence; the drain overlaps the fill as in §10.10.3.2); victims drain oldest-first, several outstanding with their own `AWID`s (§10.10), each entry keeping its address and owning its line until memory's `BRESP` (§10.10.1); `VICTIM_DEPTH` 1 to 8, the value the build's (2026-12-06; the Genesys2 rig measured 4 against 2: TASK-002; widened from 1 to 4 by the Micro Architect on 2026-12-07, TASK-004); victim buffer full stalls only misses that need a dirty victim (jet J5). A drain answered with an error is counted and reported, not retried (§10.13.4). Drains carry `AWPROT = 3'b000`, so memory behind basalt must not filter on it (§14.38). The read-after-write check against an outstanding victim or pass-through is made in basalt, not in the bus interface (§10.12.1). Write completion: an allocating write or a write hit returns `BRESP` once its last beat is in the array; a pass-through or Device write returns memory's `BRESP`. Early completion is safe because basalt is the point of coherency for memory: no master reaches memory except through basalt (§7.16.1.3; Section 8). The early `BRESP` matters to onyx, whose write port is held from selection to `BRESP`. | `basalt_victim`, the write path, DRAM traffic, onyx's write-port occupancy |
| D8 | Replacement | **DECIDED 2026-12-01 (Sean): amber D7's set {LRU, tree-PLRU, FIFO, RANDOM}, default LRU, by reusing `l1_repl` (D12).** LRU, FIFO and RANDOM match cache_sim exactly, which keeps parity possible (D10). Chinnakonda §10.14's caution is recorded: an L2 does not see L1 hits, so true or tree LRU is partly blind, and the book names RRIP as the starting point. RRIP-style insertion is the recorded candidate for a later row, once cache_sim can model it, not a v1 policy. | `basalt_repl`, cross-check fidelity |
| D9 | Observation | **DECIDED 2026-12-01 (Sean): `*_monlite` taps (amber D8) and an exact-count block (onyx's `onyx_counters` precedent), both behind `USE_MONITOR`, tallied by `monbus_tally_axil`.** (As built: the counters are always built; only the MonBus observer is behind `USE_MONITOR`.) Event classes: read hit, read miss, write allocate, partial merge, pass-through, fill issued, victim drained, MSHR-full stall, victim-full stall. Counters: the same classes plus MSHR occupancy and the memory-side read and write counts, so DRAM-traffic reduction is counted, not inferred. The observer never stalls a measured path; drops are counted. | perf counters, board capture, the claim's evidence |
| D10 | Verification | **DECIDED 2026-12-01 (Sean): Pattern-B cocotb at gate / func / full with the RDS-DV AXI4 master and memory-slave BFMs; a transparency scoreboard (a shadow memory checked on every read beat) as the oracle; cache_sim trace parity on hit and miss counts for a single request stream under LRU / FIFO / RANDOM; SymbiYosys at the tiny geometry with one symbolic tracked address (transparency, no lost dirty data, same-ID order), and liveness as BMC with bounds derived from the parameters (onyx's `*_live` method); then onyx's pair-rig grid run with basalt inserted.** The gem5 `MESI_Two_Level` golden model the pencil named is not needed: below the coherency point there is no protocol to model, and the oracle is memory itself. Every formal run states its time budget at launch. | DV structure, formal areas, CI time |
| D11 | Rig and memory back end | **DECIDED 2026-12-01 (Sean): two rigs, in order. (a) The Genesys2 reference rig, a new `REF_CACHE_SEL` with onyx SEL 4's configuration plus basalt, and a programmable read-latency stage between basalt (or onyx, for the baseline) and the block RAM, so the no-L2 baseline and basalt run on the same rig at the same memory latency and the latency can be swept. (b) The Nexys A7 with granite (DDR2, 75 MHz) behind basalt, for the real-DRAM number.** The latency stage is rig collateral, not basalt RTL, and no AXI latency stage exists in the house library today. DDR2 only (pumice / granite): the pencil's scoria and andesite are out (Micro Architect rule 2026-11-27). Rig (a) comes first because every family baseline lives there. | rig RTL, interface widths, what the claim is measured against |
| D12 | Shared blocks | **DECIDED 2026-12-01 (Sean): reuse `l1_repl` and `l1_data_array` from common-ip unchanged, by parameter (both are generic in sets, ways and line); write basalt's own tag array (Valid / Dirty, no MESI field); house skid buffers and `gaxi_fifo_sync` on every queue, `axi4_master_rd` / `axi4_master_wr` on the back side (amber D3).** Reuse by parameter changes no common-ip file; if a step needs a change in common-ip, that is a common-ip task with its own scope confirmation (jet-prime's rule). | which RTL is new, review surface |

## 4. Design invariants (proposed)

T1-T7 stay PROPOSED until the RTL and its proofs exist.

1. **T1 Transparency.** Every read beat basalt returns equals the bytes
   memory would return had every write that received its `BRESP` before
   the read's `AR` been applied to memory in its `BRESP` order.
2. **T2 No lost dirty data.** A dirty line leaves basalt only as a
   memory write of its full bytes, completed with `OKAY` or counted and
   reported as a drain error; an eviction never drops one.
3. **T3 Same-ID order.** Responses on one ID return in request order (AXI);
   responses on different IDs may return in any order, so a hit may pass a
   miss.
4. **T4 Write completion.** `BRESP` is returned only when a later read of
   any byte of the write would return the written value.
5. **T5 One owner per line.** At most one of {an MSHR, a victim-buffer
   entry, a pass-through} holds a line at a time; any other request to the
   line waits.
6. **T6 Forward progress.** No wait forms a cycle: the victim slot is
   reserved when the miss starts (jet J5) and the fill is sent after its
   victim is read out; a drain depends only on memory's write channel; every
   upstream R source lands in a line buffer, so memory's R channel and every
   write's `BRESP` are independent of upstream R (Chinnakonda §7.7.1,
   §10.8.2).
7. **T7 Device at the end point.** A Device access completes at memory,
   never in the array; a line basalt holds is evicted first.

## 5. Success criteria

1. **Standalone transparency.** The transparency scoreboard passes the full
   gate / func / full grid -- geometry x policy x `MSHR_COUNT` x write mix,
   including partial, non-line and non-modifiable accesses -- with 0
   mismatches, from clean.
2. **Golden-model parity.** For a single request stream at
   `MSHR_COUNT = 1`, basalt's hit and miss counts equal cache_sim's on the
   trace suite for LRU, FIFO and RANDOM. With more MSHRs, a miss whose
   policy choice is a way reserved by another in-flight miss in the same
   set takes the first free way instead (`l1_repl` has no way mask); those
   fallbacks are counted, and the parity gap they cause is reported, not
   hidden.
3. **Proofs.** At the tiny geometry: T1, T2, T3, T5 and T7 for a symbolic
   tracked address; a write's `BRESP` bounded with `s_axi_rready`
   unconstrained (T6); deadlock freedom and bounded waits (MSHR retire, victim
   drain, the pick's overtake bound) with derived bounds. Each run's depth,
   time and exit code recorded in its `.sby` header.
4. **System transparency.** onyx's pair-rig grid passes unchanged with
   basalt on onyx's memory port. On the reference rig, every sweep has 0
   errors and 0 UNEXPECTED, and on the single-core sweep and the
   `disjoint64k_we64` rows, where the read data does not depend on timing,
   every response CRC equals the no-L2 run's.
5. **The measured claim.** Frozen now, as jet J7 froze its: on rig (a) at
   the same memory latency and the same sweeps (the dual and single sweeps
   at depths 1 to 16 and the onyx hot set), cycles per transaction against
   onyx SEL 4 without basalt, cell by cell; basalt's hit rate; memory reads
   and writes with and without basalt (D9 counters); the hit latency added
   at depth 1; and the memory latency at which basalt breaks even, from the
   latency sweep. On rig (b), the same table against granite with no L2.
6. **Cost.** Out of context and in each rig, LUT / FF / LUTRAM / block RAM
   and WNS, with and without the observers, at 100 MHz on the Genesys2 and
   75 MHz on the Nexys A7, with the house 0.2 ns clock-uncertainty budget.

## 6. Non-goals

A snoop port or any coherence state against the masters (D1); inclusion and
back-invalidation (D3); a directory or snoop filter (it belongs beside
onyx's snoop path if anywhere, onyx D3); prefetching; ECC on the arrays;
QoS; more than one slave port or address striping across several basalts;
cache-maintenance operations (onyx's D2 subset carries none); an L3. Each is
a future IP or a future decision, not a basalt v1 requirement.

## 7. Units

House conventions apply: `basalt_` prefix, fub / top split, shared
primitives only, filelists registered in `bin/filelists.toml`, resets on the
`ALWAYS_FF_RST` macros, no assertions in RTL (properties live under
`formal/`).

| Unit | Name | Job |
|---|---|---|
| Read side | `basalt_rtab` | The AR skid and the read table (one entry per accepted read: the park list and the T3 ID-order table), each read's own line buffers, the hit engine on data-array port A, and the R pick, so nothing inside basalt waits on `s_axi_rready` (T6). |
| Tag array | `basalt_tag_array` | Valid / Dirty / tag per way, one block RAM per way; lookup port and update port. |
| Data array | `l1_data_array` (reused) | Per-way line storage at the bus width. |
| Lookup and control | `basalt_ctrl` | The pick, the lookup and its verdict, the owner compare (T5), the miss file (`MSHR_COUNT` entries, CAM by line, one back-side `ARID` per entry), the write slots (`WR_SLOTS`, 2 to 4: that many upstream writes in AW order, the W line buffer and `BRESP` timing, T4; ISSUE-005, TASK-003), the read slot (pass-through and Device reads), memory AR and R routing, the array write port. |
| Victim buffer | `basalt_victim` | Dirty victims reserved at their verdict, copied out through port B, drained oldest-first, several outstanding, with the pass-through write on the same master write sequencer. |
| Replacement | `l1_repl` (reused) | LRU / tree-PLRU / FIFO / RANDOM by parameter. |
| Back end | `axi4_master_rd` / `axi4_master_wr` (house) | The registered master skids. |
| Observation | `basalt_monlite`, `basalt_counters` | The D9 taps (behind `USE_MONITOR`) and the exact counters (always built). |
| Top | `basalt_top` | The cache with its observer, standalone-testable with BFM masters. |

: Table 7.1: basalt units (as built at TASK-001 step 1, 2026-12-02; the first draft named `basalt_front`, `basalt_mshr` and `basalt_mem`, whose work is spread over `basalt_rtab`, `basalt_ctrl` and `basalt_victim`, MAS 2.9)

All of these are fubs of one IP. Nothing graduates to house IP: the generic
movers basalt needs already exist, and the two reused common-ip blocks are
used by parameter. The pencil's optional `basalt_dir` is dropped with D1 and
D3; a sharer-vector directory, if it is ever built, sits beside onyx's snoop
path, where onyx D3 left the question.

## 8. Where the block sits

basalt is the **point of coherency for memory**: no master, debug back
door or harness may read or write the memory behind basalt except through
basalt's slave port, because memory is stale while basalt holds a dirty
line and basalt has no flush (HAS 2.3).

On onyx's memory side: onyx's AXI4 master to `basalt_top`'s slave port, and
`basalt_top`'s AXI4 master to the house memory path (the reference rig's
memory through D11's latency stage, or granite on the Nexys A7). One clock
and reset with onyx (`aclk`, `aresetn`). No CPU port and no register block
beyond what observation needs (the D9 tallies live in `monbus_tally_axil`).
Standalone-testable with BFM masters and a BFM memory before it is placed
behind onyx.

## 9. Conformance to Chinnakonda

At the Micro Architect's request (2026-12-01) every guideline in Chinnakonda that
bears on a last-level cache was checked against this PRD, the HAS and the
MAS. The full table -- followed, deliberately not adopted, or not
applicable to a memory-side L2, each with its section and where basalt
answers it -- is [HAS Chapter 6.4](docs/basalt_has/ch06_integration/04_book_conformance.md).
The audit changed the design in nine places, all folded into D7, T2, T6, T7
and the HAS / MAS chapters the same day:

1. The fill is sent only after its dirty victim is read out (§9.10.2,
   §10.10.4); it had been sent at once and held on R.
2. Every upstream R source lands in a line buffer, so memory's R channel
   and every write's `BRESP` never wait on upstream R (§7.7.1, §10.8.2).
3. An errored fill is answered once and never re-fetched; drain errors are
   counted and reported (§8.1, §10.13.4).
4. A write hit owns its line until its last beat, and the write port yields
   to a waiting write after one fill burst (§8.3).
5. Allocation follows the outer attributes (§14.2); Device accesses evict
   and complete at memory (§9.10.7). The audit also found onyx's absorptions
   marked Device (onyx BUG-009).
6. basalt is stated as the point of coherency (§7.16.1.3).
7. Fills and drains carry `AxPROT = 3'b000` (§14.38).
8. Several victim drains outstanding (§10.10).
9. `AxLOCK` is dropped and `EXOKAY` never returned (§7.12, §14.36).

It also corrected four of this PRD's book citations (D3, D5, D7, the
reference list).

## 10. References

1. Murali Chinnakonda, *Designing a Multiprocessor Cache Subsystem* --
   ch. 10 for the L2: banking (§10.1, §10.3), inclusion and L1 tracking
   (§10.4-10.5), point of serialization in the bank (§10.9), outstanding
   sizing, write IDs and victimization (§10.10), the read-after-write check
   in the L2 (§10.12.1), replacement (§10.14); ch. 7, 8, 9 and 14 for
   ordering, forward progress, device handling and attributes. Section
   numbers are the book's own headings; the converted files carry a
   different prefix (the onyx PRD and the v0.2 pencil cite file prefixes:
   their §10.1 file holds the book's §10.1 and §10.2, their §10.8 is the
   book's §10.10, their §10.12 the book's §10.14). Local Calibre conversion,
   not mirrored in-tree.
2. Hennessy and Patterson, 6th ed., ch. 2, and Kroft, ISCA 1981 -- the MSHR
   file.
3. Family precedents: [amber PRD](../amber-mesi-l1/PRD.md) (D1, D3, D5,
   D7, D8, D9, D11), [jet PRD](../jet-mesi-l1/PRD.md) (J1, J2, J5, J6, J7),
   [jet-prime PRD](../jet-prime-mesi-l1/PRD.md) (JP3), and
   [onyx PRD](../onyx-ace-ccu/PRD.md) (D1, D3, D9, criteria 3 and 6) with
   the onyx HAS memory-side chapter and the onyx MAS write-port chapter.
4. The [cache simulator](../../../../bin/apps/cache_sim/) -- the parity
   model for D8 and D10.
5. The cache-ip [README](../README.md) References section, the family
   shelf.
