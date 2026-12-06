# ISSUE-005: basalt takes 2.6-3.6x the bypass's time for a pass of allocating writes at depth 4 and 16 on rig (b)

**Priority:** P2
**Status:** closed (2026-12-05)
**Owner:** TBD

Filed 2026-12-03 from basalt ISSUE-002's close-out. Seen on every rig (b) A/B
run since step 7 (`NexysA7/cache-ip/basalt/build-granite/results/basalt_ab_*.json`,
the `wr` pass); not recorded until now. The first write pass of each row
writes a cold region, so every write allocates.

## What was measured

Rig (b) A/B, `results/basalt_ab_20261203_211845.json` (build after ISSUE-002 and
ISSUE-004), cycles of the write pass, basalt / bypass:

| Region | Depth 1 | Depth 4 | Depth 16 |
|---|---|---|---|
| 16 KB - 128 KB (fit) | 0.98 | 2.61-2.64 | 2.61-2.64 |
| 256 KB | 1.15 | 3.18 | 3.18-3.19 |
| 1 MB | 1.27 | 3.59 | 3.59 |

: Rig (b) write pass, basalt / bypass (counter and fixed ID alike)

At zero delay (`test_basalt_latency`) an allocating whole-line write takes 21
cycles from AW to B, 13 of them after `WLAST`.

## What is known

- basalt takes one upstream write at a time (`s_axi_awready` only with the
  write slot idle, MAS 2.6), and granite's engines keep several writes in
  flight. At depth 1 the two sides are level; from depth 4 the bypass
  pipelines and basalt does not.
- An allocating write is still looked up after `WLAST`. ISSUE-002's early
  lookup only covers hits, because alloc against pass depends on the
  strobes. It is then copied into the way after its verdict.
- Over capacity, the victims' drains add memory writes to the same pass.

## What would settle it

Either a measurement showing which of the two dominates on rig (b) (the one
write at a time, or the post-`WLAST` lookup and copy), followed by the change
for it, or a decision that this is v1's recorded cost. The options, in
growing size:

- An early lookup for an allocating write whose AW is a whole line
  write-back. It reserves the way at the AW and starts the victim. If the
  strobes turn out partial, it falls back to a fill-and-merge.
- A second write slot (two W line buffers), so a write can be taken while
  the previous one is copied.

## Result (2026-12-04)

**What dominated.** Per line in the rig (b) write pass (the 2026-12-03 A/B
run): basalt 22.0 cycles at depth 4 and at depth 16 alike, the bypass 8.3,
which is the 8 W beats of a line. 22 is one allocating write's AW-to-B time,
21 cycles at zero delay (`test_basalt_latency`). So basalt was running one
write at a time. The lookup after `WLAST` was only part of each write's
time. The Micro Architect chose the second write slot (2026-12-04).

**The change** (`basalt_ctrl`, MAS 2.6): two write slots.
- Three one-bit pointers alternate between the slots: AW, W (until
  `WLAST`), and B (the oldest write). Writes are taken, fed and answered
  in AW order.
- The W line buffer holds two lines (16 beats). Only the slot whose beats
  are at its head (`r_wd`) copies them or sends them to memory.
- The younger write is looked up only once the older one has its verdict.
  From then the older owns its line, so a younger write to the same line
  waits on the older's busy bit and cannot overtake it.
- Each slot has its own busy bit (`NB` = M + V + 3; `basalt_rtab`'s
  default 13). A read waiting on one write is offered again when that write
  is done, not when both slots are idle.
- A pass-through or end-point write goes to memory only while the other
  slot has none waiting for memory's BRESP (one write per ID on the master
  port).

The first version deadlocked with both slots in W_ISSUE: the memory port
was also held back for a younger slot in W_ISSUE, which holds nothing.
Fixed before any result below.

**Simulation.** `test_basalt_latency` adds a stream: 16 allocating
whole-line writes from four writers at once. From the first AW to the last
B: **351 cycles with one slot** (the committed RTL, run on the same test),
**183 with two**. Of that, 128 is the 16 x 8 W beats. Every single-transaction
latency in MAS Table 3.2 is unchanged.

**Rig (b), Nexys A7** (`basalt_granite_2026-12-04.bit`, AltSpreadLogic_high,
md5 dbea0a7c; `results/budget_2026-12-04/`):
- Three placements: +0.548 / +0.503 / +0.073 ns, 0 failing endpoints, 45,862
  LUTs. The thinnest is Explore's, in the read table's R pick (`r_brdy` to
  `r_rp_ptr`), which this change did not touch.
- The smoke passed (walk, init, write_read, memtest 128 MB).
- The A/B (`results/basalt_ab_20261204_070956.json`) passed 30/30.

| Region | Write pass before (basalt / bypass) | After | Cycles per line after (bypass 8.3) |
|---|---|---|---|
| 16 KB - 128 KB (fit), depth 4 and 16 | 2.61-2.64 | 1.31-1.32 | 11.0 |
| 256 KB, depth 4 and 16 | 3.18 | 1.81 | 15.0 |
| 1 MB, depth 4 and 16 | 3.59 | 2.17 | 18.0 |
| any region, depth 1 | 0.98-1.27 | unchanged | |

: Rig (b) write pass, counter and fixed ID alike

Every read ratio is within 0.02 of the previous run's. In the fit rows
basalt is now 2.7 cycles a line over the bypass; where those cycles go has
not been measured. Over capacity, the victims' drains add memory writes to
the same pass (the same as before).

**Rig (a), Genesys2 SEL 6** (`ref_onyxl2_l2e_2026-12-04.bit`, sha256
64f881acca921716; WNS +0.376 ns at 100 MHz, worst path in the jet-prime
L1). All 21 steps rc 0.

- Criterion 4 holds: every row has 0 errors, and all single-core and
  dfirst CRCs equal SEL 4's. The dual disjoint row differs as on every
  build, because its writes land in timing order.
- Against l2d, every SEL 6 cell is within 0.7%
  (`results/l2_compare_l2e_vs_l2d.md`). onyx's write port carries one write
  at a time (onyx MAS 2.6), so on rig (a) basalt never holds two.

**Cost**, out of context at the PRD default (0.2 ns uncertainty):

| Part, clock | Observer | LUTs | LUTRAM | FFs | WNS |
|---|---|---|---|---|---|
| Artix-7 -1, 75 MHz | with | 8,770 (8,051) | 688 (626) | 6,055 (5,989) | +0.284 ns (+0.373) |
| Artix-7 -1, 75 MHz | without | 7,853 (7,177) | 596 (546) | 5,252 (5,188) | +0.651 ns (+0.314) |
| Kintex-7 -2, 100 MHz | with | 8,740 (8,010) | 688 (626) | 6,055 (5,989) | +1.586 ns (+1.182) |
| Kintex-7 -2, 100 MHz | without | 7,842 (7,152) | 596 (546) | 5,252 (5,188) | +0.972 ns (+0.954) |

: basalt_top after ISSUE-005 (in brackets, after ISSUE-004)

About +700 LUTs, mostly `basalt_ctrl` (+625: the second slot's state and
its muxes) and the read table's wider busy vector (+155).

## Formal on the two-slot RTL (2026-12-05)

`formal/basalt/basalt_top` on flat md5 3f40dca2 (the two-slot RTL). The
chronic 3 h BMC timeouts were the proof kind, not the host or the engine
(handbook [[formal]], "A chronic BMC timeout"), so every property group
moved to an unbounded proof:

- k-induction (smtbmc bitwuzla, depth 4) with asserted `ap_inv_*` helper
  invariants: p_proto, p_t2, p_t3, p_t5, p_dev, p_fence, p_memr, p_park,
  p_verr (warm), `prove_cold` (every property but `ap_no_exokay`, 53
  asserts, on the unmodified reset) and `prove_cold_exokay`.
- abc pdr: `ap_no_exokay` warm (p_proto_exokay).
- Cold `ap_no_exokay` needed one new helper, `ap_inv_resp` (no response-table
  buffer or upstream R skid beat holds EXOKAY; the MRAM_X define maps the
  table's buffer to flops). It is mutation-checked: memory's SLVERR turned
  into EXOKAY on R fails it at step 14 (and `ap_no_exokay` at 16), the same
  on B at step 13. No property was weakened.
- `ap_fill_ar_after_vic` is stated to the MAS contract (the fill's AR waits
  for its own victim's copy). The first form was reachable-false and
  stricter than the contract, not an RTL fault.
- `cover_cold` now runs to depth 64 and reaches all 24 covers from reset
  (deepest `cp_vict_err`, step 61); at depth 40 it had reached 18.
- T1 (data integrity at a tracked byte) is out of formal by the Micro Architect's
  decision (2026-12-05): it is validated by focused FPGA tests if needed.
  Its last bounded result (12-03) was clean through step 24 (full
  environment) and 27 (narrowed); six k-induction attempts with data
  invariants on A's byte did not converge.

The bounded `<group>_bmc` tasks stay in the .sby as a trace tool
(`make prove-bmc`), outside `make all`; their groups are proven unbounded.
Results per task are in the `basalt_top.sby` header and MAS 5.2.

## Closed (2026-12-05)

The second write slot halved the fit-region write pass (2.61-2.64 ->
1.31-1.32 of the bypass, 22.0 -> 11.0 cycles a line), both rigs passed, and
the formal suite on that RTL is proven unbounded with T1 left to the FPGA.
The remaining 2.7 cycles a line over the bypass in the fit rows is not
measured and is recorded here as v1's cost; a new item if it matters.
