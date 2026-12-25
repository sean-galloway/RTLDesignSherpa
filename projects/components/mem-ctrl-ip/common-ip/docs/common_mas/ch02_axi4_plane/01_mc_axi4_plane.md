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

# `mc_axi4_plane` — AXI4 host interface and read-return ring

**Module:** `macro/mc_axi4_plane.sv`
**Child FUBs:** `fub/mc_axi4_narrow_pack.sv`, `fub/mc_wr_splitter.sv`, `fub/mc_axi_burst_chopper.sv`, `fub/mc_wr_intake.sv`, `fub/mc_rd_intake.sv`, `fub/mc_rd_return_ring.sv` (and, with `RD_PER_ID`, its child `fub/mc_rd_return_ring_id.sv`)

`mc_axi4_plane` is the host-facing AXI4 slave boundary of the common memory-controller stack. It transforms host AXI4 read and write bursts into DFI-burst-sized descriptors that cross into `mc_storage_plane`, sources read-your-write snarf data from the write-data CAM, and presents the final AXI4 read-data and write-response channels to the host (`macro/mc_axi4_plane.sv:8-12`). It is the N=1 provider of the descriptor seam in lite builds (see [`common_has` chapter 2](../../common_has/common_has_index.md)).

**Who builds it.** granite and gabbro (with `mc_bank_fifo_store`), scoria and andesite (with `mc_storage_plane`) instantiate this plane (`perf-efficient-ip/granite-ddr2-lpddr2/rtl/top/granite_core.sv:465`, `perf-efficient-ip/gabbro-ddr3-lpddr3/rtl/top/gabbro_core.sv:563`, `research-ip/scoria-ddr3-lpddr3/rtl/top/scoria_core.sv:630`, `research-ip/andesite-ddr4-lpddr4/rtl/top/andesite_core.sv:429`). pumice (memory-controllers MC-043, 2026-12-12) no longer does: it builds the record store, `mc_axi4_rec_plane`, which replaces this plane and the storage plane together (chapter 12); statements below about pumice settings of this plane's knobs are the history of that build before the move. granite left this plane for the record store from MC-045 (2026-12-15) until the Micro Architect reverted that on 2026-12-18; it builds it again, with the same knob values as gabbro.

### Figure 2.1: `mc_axi4_plane` block diagram

![mc_axi4_plane block diagram](../assets/graphviz/01_mc_axi4_plane.png)

## Child-instance map
| Instance | Module | Parameter bindings in this plane | Role |
|----------|--------|----------------------------------|------|
| `g_narrow.u_narrow` | `mc_axi4_narrow_pack` | `AXI_ID_WIDTH=IW`, `AXI_ADDR_WIDTH=AW`, `AXI_DATA_WIDTH=DW`, `AXI_USER_WIDTH=UW`, `REC_DEPTH=NARROW_DEPTH`, `AWQ_DEPTH=NARROW_AWQ_DEPTH` | Rewrite narrow INCR bursts to full width ahead of both splitters (`NARROW_EN=1`; straight wires when 0) (`macro/mc_axi4_plane.sv:259-325`) |
| `u_wr_split` | `mc_wr_splitter` | `AXI_ID_WIDTH=IW`, `AXI_ADDR_WIDTH=AW`, `AXI_DATA_WIDTH=DW`, `AXI_USER_WIDTH=UW`, `AXI_BEATS_PER_BURST=AXI_BEATS_PER_BURST` | Split host AW/W into DFI-burst sub-bursts and reframe WLAST (`macro/mc_axi4_plane.sv:328-377`) |
| `u_rd_split` | `mc_axi_burst_chopper` | `AXI_ID_WIDTH=IW`, `AXI_ADDR_WIDTH=AW`, `AXI_USER_WIDTH=UW`, `STRB_BYTES=SW`, `AXI_BEATS_PER_BURST=AXI_BEATS_PER_BURST` | Split host AR into DFI-burst sub-commands (`macro/mc_axi4_plane.sv:380-417`) |
| `u_wr_intake` | `mc_wr_intake` | full address-map set plus `AXI_BEATS_PER_BURST`, `WDATA_FIFO_DEPTH`, `SKID_DEPTH_W`, `HAS_ADDR_MAP=!SHARED_ADDR_MAP` | Write descriptor push + write-data pop + commit-driven B (`macro/mc_axi4_plane.sv:436-513`) |
| `u_rd_intake` | `mc_rd_intake` | address-map set plus `AXI_BEATS_PER_BURST`, `ORDER_FIFO_DEPTH=RD_RET_DEPTH+8`, `RD_FIFO_DEPTH`, `SKID_DEPTH_R`, `HAS_SNARF`, `AR_STAGE_REG=RD_AR_STAGE_REG`, `HAS_ADDR_MAP=!SHARED_ADDR_MAP`, `RD_PER_ID` | Read descriptor push + snarf probe + R return; with `RD_PER_ID` R is framed from the ring's drained metadata (`macro/mc_axi4_plane.sv:516-603`) |
| `g_shared_map.u_addr_mapper` | `mc_addr_mapper` | address-map set | One address decoder shared by both intakes with an alternating grant (`SHARED_ADDR_MAP=1` only; otherwise each intake keeps its own) (`macro/mc_axi4_plane.sv:610-645`) |
| `u_rd_ring` | `mc_rd_return_ring` | `DEPTH=RD_RET_DEPTH`, `AXI_DATA_WIDTH=DW`, `AXI_BEATS_PER_BURST=AXI_BEATS_PER_BURST`, `MERGE_MARK_REG=RD_MERGE_MARK_REG`, `RET_BYPASS=RD_RET_BYPASS`, `RET_FALLTHRU=RD_RET_FALLTHRU`, `PER_ID=RD_PER_ID`, `AXI_ID_WIDTH=IW` | In-flight read return buffer; `PER_ID=1` builds `g_per_id.u_id` (`mc_rd_return_ring_id`) and ties the AR-order logic off (`macro/mc_axi4_plane.sv:650-685`) |

## Narrow transfers
Everything below the host edge is full-width only: the chopper steps every sub-command by `AXI_BEATS_PER_BURST` full beats and the intakes treat one AXI beat as one data word, whatever `AxSIZE` says. `mc_axi4_narrow_pack` sits between the host edge and the two splitters and is what makes a narrow `INCR` burst legal here (granite TASK-007):

- **AW / AR.** A narrow `INCR` command (`AxSIZE` below the bus width) leaves at full size, its address aligned down to the word, and `AxLEN` = words spanned - 1, counted from the first beat's size-aligned offset within its word plus `(AxLEN+1) << AxSIZE` bytes. Full-width commands, and narrow `FIXED` / `WRAP`, leave unchanged. The controller does not support `FIXED` or `WRAP` at any width; the chopper treats every burst as `INCR`.
- **W.** Narrow beats are merged into their word by strobe. The word leaves on the beat that ends it or on `WLAST`.
- **R.** Each returned word is presented once per narrow beat that falls in it. The beat's bytes are already in the lanes its address selects, and `RLAST` is generated on the burst's last narrow beat. This relies on R bursts returning in AR order, which the AR-order ring (`RD_PER_ID = 0`) guarantees and the per-AXI-ID ring does not (sub-reads of different IDs may interleave). The two together are an elaboration error (`g_bad_narrow_per_id`, the Micro Architect's ruling of 2026-12-08, `macro/mc_axi4_plane.sv:251-257`).
- **B.** Passes through: one AW in, one AW out.

Side queues (`gaxi_fifo_sync`, `NARROW_DEPTH` records) carry each command's decision to its W and R beats. W must never wait on the controller's AW handshake. A master's W routinely runs several bursts ahead of it (the engine-runner pattern), and before this block those beats flowed into the controller's W skid. So the block accepts AW upstream whenever a record slot and an `NARROW_AWQ_DEPTH` AW-queue slot are free. An AW passes straight through when the queue is empty and the controller is ready, and otherwise waits in the queue, so the controller sees the same AW stream at the same times. W takes its record at upstream acceptance, or from the AW being presented. Full-width traffic costs no cycle. The first version gated W on the controller's AW handshake instead, and pumice's board-geometry `perf_write_ceiling` caught it: 17 W stall cycles against a budget of 16, where HEAD had 2. Without this block, any burst narrower than the controller's own bus wrote and read the wrong words: at 8-byte beats on the 128-bit DFI 1:4 build, 1020 of 1024 checked words came back wrong. The 64-bit host on the 1:2 build never showed it, because that controller is 32 bits wide and a 4-byte beat is full width there. An upsizing `axi4_dwidth_converter_*` does not help: it issues a burst no wider than the narrow bus unchanged (`CM_PASS`), so the narrow burst reaches the controller as is.

## Burst chop, split, and final coalescing
`mc_axi_burst_chopper` is an FSM-free AR/AW burst chopper with one active bit, a remaining-beats counter, and a running address. Each sub-command spans at most `AXI_BEATS_PER_BURST` AXI beats; addresses step by `AXI_BURST_BYTES` so each sub-command lands on a DRAM-burst boundary (`fub/mc_axi_burst_chopper.sv:8-14`, `fub/mc_axi_burst_chopper.sv:44-64`). A ragged final chunk takes `min(remaining, AXI_BEATS_PER_BURST)` beats (`fub/mc_axi_burst_chopper.sv:27-29`).

`mc_wr_splitter` wraps the same chopper for AW with `PAD_TO_CHUNK=1` and reframes the W stream so every sub-command sees exactly one WLAST at its `AXI_BEATS_PER_BURST` boundary (`fub/mc_wr_splitter.sv:8-12`). The WLAST re-frame is driven by a W-beat down-counter, not by the AW FSM, so it stays exact for any `AXI_BEATS_PER_BURST` including 1 (`fub/mc_wr_splitter.sv:15-22`). Short write bursts are completed with zero-strobe filler beats; `strb=0` becomes `DM=1` in the DFI write serializer (`fub/mc_wr_splitter.sv:134-139`).

Both splitters emit an aggregation sideband: `m_ax_agg` is high when the host command splits into more than one sub-command, and `m_ax_last` is high on the final sub-command (`fub/mc_axi_burst_chopper.sv:31-37`). The intakes push these bits through their FIFOs so the return path can collapse per-sub B/RLAST into a single host response without a separate aggregator (`macro/mc_axi4_plane.sv:232-236`). For reads, the intake forwards only the beats the host requested and drops excess DRAM-burst beats; `RLAST` is generated on the last requested beat, and for a split burst it is asserted only when `w_head_last` is also set (`fub/mc_rd_intake.sv:538-593`).

## Read return ring: ordering contract
`mc_rd_return_ring` separates the in-flight read count from the read-command CAM depth. The CAM entry lives from insert to issue only; after issue, a ticket follows the read through DRAM (`fub/mc_rd_return_ring.sv:8-14`). The ordering rules are:

1. **Allocation order equals AR order.** A ticket is allocated at the ring tail when `alloc_valid_i` is asserted with the CAM insert (`fub/mc_rd_return_ring.sv:92`, `:177`).
2. **DFI returns are accepted in issue order**, mapped by an internal ticket FIFO (`fub/mc_rd_return_ring.sv:104`, `:182-195`).
3. **Drain order equals ring/AR order.** The ring drains from its head once the head slot's data is complete; because allocation order is AR order, per-ID AXI reads return in request order structurally (`fub/mc_rd_return_ring.sv:212-252`).
4. **A slot is freed only when its last beat is consumed** by the drain (`fub/mc_rd_return_ring.sv:285-286`, `:382`).
5. **`RET_BYPASS` keeps the order.** A return beat is written into the output skid directly only when it is the beat the fetch pointer would read next (its ticket is the fetch slot, its beat the fetch beat, the slot not a shadow), no BRAM beat enters the skid that cycle, and the skid has room. It advances the fetch pointer exactly as a fetch does, and the BRAM write still happens, so a beat that misses the bypass is fetched as before. Drain-valid lands one cycle after the return instead of three.
6. **`RET_FALLTHRU` keeps it too.** With `RET_BYPASS`, a bypass beat that finds the output skid empty is also offered on the drain port in its own cycle; if the drain takes it, it never enters the skid, otherwise it is written as a plain bypass beat. Its room term is the skid credits alone, so the drain handshake never feeds the condition that drives it. Drain-valid lands in the return cycle.

These rules are the module default (`PER_ID = 0`, the plane's `RD_PER_ID = 0`), which granite, gabbro, scoria and andesite build. With `PER_ID = 1` the ring instantiates `mc_rd_return_ring_id` and releases per AXI ID instead (next section). That was the pumice default from TASK-063 round 7 until pumice moved to the record store, whose read return is a plain FIFO in issue order (chapter 12, section 12.6); no product builds `PER_ID = 1` today.

## The per-AXI-ID return ring (`mc_rd_return_ring_id`, `RD_PER_ID`)

AXI orders reads only within one ID. The AR-order ring holds a read whose data is back behind any older read of any ID: on BANK_PICK on the head-record CAM store, 7,210 of 8,192 windows-random reads waited on another ID's older read, with a median return-to-drain of 21 cycles against 7 (`fub/mc_rd_return_ring_id.sv:8-15`). `mc_rd_return_ring_id` keeps allocation and the issue-order fill and changes only the release: a read leaves as soon as its data is complete and every older read of its own ID has left.

### Figure 2.2: The per-AXI-ID return ring (`mc_rd_return_ring_id`)

![The per-AXI-ID return ring](../assets/graphviz/11_mc_rd_return_ring_id.png)

**Source:** [11_mc_rd_return_ring_id.dot](../assets/graphviz/11_mc_rd_return_ring_id.dot)

**Selection.** `mc_rd_return_ring` `PER_ID = 1` instantiates the core as `g_per_id.u_id` and holds its own AR-order logic's inputs at 0, so it trims away; its hierarchy (`u_rd_ring.r_head` and the rest) stays and reads 0 (`fub/mc_rd_return_ring.sv:431-474`). The plane passes `RD_PER_ID` to the ring and to `mc_rd_intake`. `PER_ID` does not build `RET_BYPASS` / `RET_FALLTHRU` (`$error`), and `mc_rd_intake` `RD_PER_ID` needs `HAS_SNARF = 0` (`$error`): a snarf hit takes no ring ticket.

**Metadata.** Each read carries the intake's order-FIFO word `{agg, last, src, AxLEN, id}` (`ORD_W = META_W = 3 + 8 + AXI_ID_WIDTH`) into the ring at allocation (`alloc_meta_i`, from the intake's `ar_push_meta_o`) and back out with every drained beat (`drain_meta_o`). The intake frames R from it (ID, `RLAST` on the burst's last sub-read, the beats the host asked for) instead of from the AR-order FIFO, which is never written or read under `RD_PER_ID` and is trimmed (`fub/mc_rd_intake.sv:505-535`).

**Per-slot state** (`fub/mc_rd_return_ring_id.sv:112-124`):

| State | Meaning |
|---|---|
| `r_pend` | allocated, not yet chosen for fetch |
| `r_ready` | the slot's last DFI beat has been written (a shadow reads its source's flag) |
| `r_pred`, `r_pred_vld` | the youngest older same-ID slot still pending when this one was allocated; cleared by a broadcast when that slot is chosen |
| `r_pnew` | allocated last cycle: its predecessor is being found this cycle, so it is not yet eligible |
| `r_yng` | the youngest pending read of its ID (at most one per ID): makes the predecessor search an ID compare and an OR encode |
| `r_done` | the last beat has been consumed by the drain; the head advances over done slots |
| `r_meta` | the read's metadata word |

: mc_rd_return_ring_id per-slot state

**The release rule.** A slot is eligible when it is pending, not new, its data is complete, and it has no pending predecessor:

`w_elig[i] = r_pend[i] && w_rdy[i] && !r_pnew[i] && !(r_pred_vld[i] && !(r_tk_vld && r_pred[i] == r_tk))`

The choice (`w_take`) is the oldest eligible slot in ring order from the head: the lowest eligible slot at or after the head if there is one, otherwise the lowest overall, by two lowest-set-bit extractions and a mux, with no rotation (`fub/mc_rd_return_ring_id.sv:126-175`, `:272`). A new choice loads when no slot is being fetched or the current one finishes its last beat. The chosen slot's successors are released by a registered broadcast (`r_tk_vld`, `r_tk`) the next cycle; meanwhile a predecessor equal to last cycle's choice already counts as released. Since a slot is never chosen while its predecessor is pending, same-ID order is exact, and so is the order of one burst's sub-reads (same ID, consecutive tickets). A simulation assertion checks it.

**Data complete a cycle sooner, head free in the same cycle (round 7).** A slot counts as complete from the cycle its last beat is being written (`w_ret_fire && dfi_ret_last_i` on the issue-queue head's ticket, registered terms only), so it can be chosen at the edge the data lands and fetched the cycle after; the BRAM read sees the beat written at the edge before. The head advances over a done slot, and in the same cycle when the head's own last beat is consumed. Without both, the per-ID ring held each slot two cycles longer than the AR-order ring, fewer reads were in flight, and `test_pumice_core_perf_read_inflight` measured 0.84 beats/cycle against its 0.85 floor. With them the then-default pumice bitstream closed 75 MHz at +0.111 ns (`fub/mc_rd_return_ring_id.sv:47-53`, `:281-288`).

**Fetch and drain.** The chosen slot's beats are read from the BRAM (`r_mem`, `DEPTH x AXI_BEATS_PER_BURST` words) one a cycle through a two-entry prefetch skid with credits, as in the AR-order ring. A slot is done when its last beat is consumed; slots free out of order and the occupancy (head to tail) still gates allocation. Read combining's shadow tickets and the pinned source slot are carried over, and `MERGE_MARK_REG` is supported.

**The R contract with `RD_PER_ID = 1`** (pumice TASK-063 round 6, the Micro Architect's ruling that ID interleaving on R is legal AXI4; the pumice default from round 7 until MC-043):

- Sub-reads (one DRAM burst each) of reads with **different AXI IDs may interleave on R**.
- The beats of one sub-read stay contiguous.
- All reads of one ID, and the sub-reads of one burst, keep AR order; `RLAST` rides the burst's last sub-read.
- The no-interleave property of the AR-order ring holds only with `RD_PER_ID = 0`. A reader of a `RD_PER_ID = 1` build had to match R beats to their AR by `RID`; so must a reader of the record store, whose return interleaves IDs in issue order (the char harness's hash mode does; rtl/amba BUG-043).

#### Waveform 2.1: Read return, per-AXI-ID release against AR order (same stimulus, simulated)

![Read return: per-AXI-ID release vs AR order](../assets/wavedrom/02_rd_ring_per_id_vs_ar_order.png)

**Source:** [02_rd_ring_per_id_vs_ar_order.json](../assets/wavedrom/02_rd_ring_per_id_vs_ar_order.json). Captured from a Verilator run of `mc_rd_return_ring` with `PER_ID = 1` and then `PER_ID = 0` under one stimulus (`DEPTH` 8, two beats per sub-read, `drain_ready` held high).

Five reads are allocated in AR order at cycles 1-5: burst A (ID A, tickets 0 and 1), burst B (ID B, tickets 2 and 3) and C (ID C, ticket 4). The scheduler issues them 3, 2, 0, 4, 1 and the DFI returns them in that order. On the per-ID ring ticket 3 is complete at cycle 12 but waits, because its predecessor ticket 2 (same ID) is still pending; ticket 2 completes at 15, and B2 leaves on R at 18-19 followed by B3 with `RLAST` at 20-21: three cycles from the last DFI beat to the first R beat (the choice at the edge the data lands, the fetch, the fetch register, the skid). Burst B, younger in AR order, leaves before burst A. A0 follows at 22-23, then C4 with `RLAST` at 24-25, then A1 with `RLAST` at 27-28: burst A's two sub-reads are split on R by ID C's sub-read, the interleave across IDs, with each sub-read's beats contiguous and same-ID order kept. The AR-order ring releases nothing before ticket 0 and drains A, B, C in AR order; its last beat leaves at cycle 34 against 28.

**Measured.** Proxy at the board's ring depth (64): return-to-R median / p95 on windows random was 23 / 34 cycles on BANK_PICK and 9 / 10 on the per-entry arbiter with the AR-order ring; the per-ID ring took them to 6 / 8 (BANK_PICK, round 6) and 5 / 6 (the per-entry arbiter, the final round-7 form), with read bandwidth 1.000 against the AR-order baseline on every cell and 0 mismatched. On the board (Nexys A7, 75 MHz) the pumice bitstream of that time with the per-ID ring ran all 189 characterization cells at 1.000 against the AR-order replay, 189 / 189 integrity clean. It costs no bandwidth; what it removes is the head-of-line wait behind other IDs' older reads. The single-ID cell is unchanged: its waits are same-ID reads issued out of order inside one thread, which only an issue-order rule could remove, at a measured 0.25x to 0.53x bandwidth.

The ring is sized by `RD_RET_DEPTH` (default 32). This decoupling fixed a bandwidth ceiling: with the CAM holding reads for the full DRAM round trip, eight entries over a ~27-cycle round trip bounded board reads to about 180 MB/s; the ring fix took board reads to ~572 MB/s (`research-ip/pumice-ddr2-lpddr2/docs/pumice_mas/ch02_blocks/22_rd_return_ring.md:34-44`, inherited from the pumice measured history).

## Parameters
| Parameter | Default | Description |
|-----------|---------|-------------|
| `AXI_ID_WIDTH` | 8 | Host AXI ID width |
| `AXI_ADDR_WIDTH` | 32 | Host AXI address width |
| `AXI_DATA_WIDTH` | 64 | Host AXI data width (and DFI word width in this plane) |
| `AXI_USER_WIDTH` | 1 | Host AXI user width |
| `DRAM_BEAT_WIDTH` | 64 | Retained only to size `DRAM_BURST_BYTES`; pumice instantiates this with the AXI data width, not the DRAM beat width (`macro/mc_axi4_plane.sv:29-34`) |
| `NUM_RANKS` | 1 | Rank count passed to the address mappers |
| `NUM_BANKS` | 8 | Bank count passed to the address mapper |
| `ROW_WIDTH` | 14 | Row address width passed to the address mapper |
| `COL_WIDTH` | 10 | Column address width passed to the address mapper |
| `BYTE_OFFSET_WIDTH` | 3 | Byte-offset width passed to the address mapper |
| `BG_WIDTH` | 1 | Bank-group width; `HAS_BG=0` keeps generations 2/3 bit-identical (`macro/mc_axi4_plane.sv:41-44`) |
| `HAS_BG` | 0 | Bank-group enable; andesite passes 1/2 (`macro/mc_axi4_plane.sv:41-44`) |
| `AXI_BEATS_PER_BURST` | 4 | AXI beats per DFI burst; this is what pumice passes as `BURST_WORDS`, not the JEDEC burst length (`macro/mc_axi4_plane.sv:45-51`) |
| `NUM_ENTRIES` | 8 | Storage/scheduler entry count passed from core |
| `N_SRAM_SLOTS` | `NUM_ENTRIES` | SRAM slot count |
| `N_SCHED_LU` | 4 | Scheduler lookup port count |
| `AGE_WIDTH` | 16 | Age field width |
| `RD_RET_DEPTH` | 32 | In-flight read count (ring depth) |
| `RD_PER_ID` | 0 | Ring `PER_ID` and intake `RD_PER_ID`: release per AXI ID through `mc_rd_return_ring_id`; R of different IDs may interleave at sub-read granularity. Needs `HAS_SNARF = 0`, and `RD_RET_BYPASS = RD_RET_FALLTHRU = 0`. Needs `NARROW_EN = 0` too (`$error`). gabbro, scoria and andesite build 0; pumice built `!HAS_SNARF` before the record store |
| `HAS_SNARF` | 1 | Intake `HAS_SNARF`: 0 drops the snarf probe, stage, and source arbiter from `mc_rd_intake` (granite and gabbro: `HAS_SNARF = 0`) |
| `RD_AR_STAGE_REG` | `HAS_SNARF` | Intake `AR_STAGE_REG`: the AR decode lands in a register before the store and ring see it, one cycle of AR latency (granite and gabbro set 1, `GRANITE_RD_AR_STAGE_REG`, `GABBRO_RD_AR_STAGE_REG`) |
| `RD_MERGE_MARK_REG` | 0 | Ring `MERGE_MARK_REG`: a shadow's marking lands the cycle after its allocation; inert without read merging (granite and gabbro set 1, `GRANITE_RD_MERGE_MARK_REG`, `GABBRO_RD_MERGE_MARK_REG`) |
| `RD_RET_BYPASS` | 0 | Ring `RET_BYPASS`: the next beat in ring order goes from the DFI return straight into the output skid (granite and gabbro set 1, `GRANITE_RD_RET_BYPASS`, `GABBRO_RD_RET_BYPASS`) |
| `RD_RET_FALLTHRU` | 0 | Ring `RET_FALLTHRU`: a bypass beat that finds the skid empty is offered on the drain port in the return cycle (granite and gabbro set 1, `GRANITE_RD_RET_FALLTHRU`, `GABBRO_RD_RET_FALLTHRU`) |
| `RD_FIFO_DEPTH` | 16 | Read intake rd-data FIFO depth; 0 = no FIFO, the ring feeds the R skid directly |
| `WDATA_FIFO_DEPTH` | 16 | Write intake wr-data FIFO depth; 0 = no FIFO, the W skid feeds the store directly |
| `SKID_DEPTH_R`, `SKID_DEPTH_W` | 4 | R and W skid depths in the intakes |
| `SHARED_ADDR_MAP` | 0 | 1 = one address mapper for both intakes, reads first on contention, then alternating |
| `NARROW_EN` | 1 | `mc_axi4_narrow_pack` behind the host edge (narrow INCR support); 0 = straight wires, full-width hosts only. granite and gabbro set 0 (their FPGA SKUs; granite's `GRANITE_RESEARCH_CFG = 1` build sets 1); needs `RD_PER_ID = 0` |
| `NARROW_AWQ_DEPTH` | 8 | Its AW queue: AWs accepted upstream while the controller back-pressures AW, so their W runs ahead as it would without the block |
| `NARROW_DEPTH` | `RD_RET_DEPTH + 8` | Its side-queue depth: the ring's in-flight reads plus the AR skid / stage ahead of it, so the queue never throttles |
| `IW`, `AW`, `DW`, `UW`, `SW`, `BKW`, `PTRW`, `RKW`, `DRAM_BURST_BYTES` | derived | Shorthand widths; `DRAM_BURST_BYTES = AXI_BEATS_PER_BURST * (DRAM_BEAT_WIDTH / 8)` |

## Ports
### Clock, reset, address map, and status
| Port | Direction | Width | Description |
|------|-----------|-------|-------------|
| `aclk` | input | 1 | Plane clock |
| `aresetn` | input | 1 | Active-low reset |
| `bank_lsb_i` | input | 5 | Address-map bank LSB selector |
| `hash_en_i` | input | 1 | Bank hash enable |
| `hash_seed_i` | input | 8 | Bank hash seed |
| `busy_o` | output | 1 | OR of write-intake, read-intake, and return-ring busy flags (`macro/mc_axi4_plane.sv:687`) |
| `dbg_aw_ragged_o`, `dbg_ret_orphan_o` | output | 1 each | Debug taps for `mc_ocelus_plane` (chapter 11): a ragged AW leaving the write intake (its SLVERR B is queued then); the return ring's contract break (`mc_rd_return_ring.err_orphan_o`: a DFI beat with no issued ticket, or an issue to an empty ring). Unconnected = pruned |

### Host AXI4 slave
| Channel | Port | Direction | Width | Description |
|---------|------|-----------|-------|-------------|
| AW | `s_axi_awid` | input | `IW` | Write address ID |
| AW | `s_axi_awaddr` | input | `AW` | Write address |
| AW | `s_axi_awlen` | input | 8 | Burst length |
| AW | `s_axi_awsize` | input | 3 | Burst size |
| AW | `s_axi_awburst` | input | 2 | Burst type |
| AW | `s_axi_awlock` | input | 1 | Lock signal |
| AW | `s_axi_awcache` | input | 4 | Cache signal |
| AW | `s_axi_awprot` | input | 3 | Protection signal |
| AW | `s_axi_awqos` | input | 4 | QoS signal |
| AW | `s_axi_awregion` | input | 4 | Region signal |
| AW | `s_axi_awuser` | input | `UW` | User sideband |
| AW | `s_axi_awvalid` | input | 1 | Write address valid |
| AW | `s_axi_awready` | output | 1 | Write address ready |
| W | `s_axi_wdata` | input | `DW` | Write data |
| W | `s_axi_wstrb` | input | `SW` | Write strobe |
| W | `s_axi_wlast` | input | 1 | Write data last |
| W | `s_axi_wuser` | input | `UW` | Write data user |
| W | `s_axi_wvalid` | input | 1 | Write data valid |
| W | `s_axi_wready` | output | 1 | Write data ready |
| B | `s_axi_bid` | output | `IW` | Write response ID |
| B | `s_axi_bresp` | output | 2 | Write response |
| B | `s_axi_buser` | output | `UW` | Write response user |
| B | `s_axi_bvalid` | output | 1 | Write response valid |
| B | `s_axi_bready` | input | 1 | Write response ready |
| AR | `s_axi_arid` | input | `IW` | Read address ID |
| AR | `s_axi_araddr` | input | `AW` | Read address |
| AR | `s_axi_arlen` | input | 8 | Burst length |
| AR | `s_axi_arsize` | input | 3 | Burst size |
| AR | `s_axi_arburst` | input | 2 | Burst type |
| AR | `s_axi_arlock` | input | 1 | Lock signal |
| AR | `s_axi_arcache` | input | 4 | Cache signal |
| AR | `s_axi_arprot` | input | 3 | Protection signal |
| AR | `s_axi_arqos` | input | 4 | QoS signal |
| AR | `s_axi_arregion` | input | 4 | Region signal |
| AR | `s_axi_aruser` | input | `UW` | User sideband |
| AR | `s_axi_arvalid` | input | 1 | Read address valid |
| AR | `s_axi_arready` | output | 1 | Read address ready |
| R | `s_axi_rid` | output | `IW` | Read data ID |
| R | `s_axi_rdata` | output | `DW` | Read data |
| R | `s_axi_rresp` | output | 2 | Read response |
| R | `s_axi_rlast` | output | 1 | Read data last |
| R | `s_axi_ruser` | output | `UW` | Read data user |
| R | `s_axi_rvalid` | output | 1 | Read data valid |
| R | `s_axi_rready` | input | 1 | Read data ready |

### Downstream interfaces
| Group | Port | Direction | Width | Description |
|-------|------|-----------|-------|-------------|
| WR push | `aw_push_valid_o` | output | 1 | Write command valid |
| WR push | `aw_push_ready_i` | input | 1 | Write command ready |
| WR push | `aw_push_bank_o` | output | `BKW` | Decoded bank |
| WR push | `aw_push_row_o` | output | `ROW_WIDTH` | Decoded row |
| WR push | `aw_push_col_o` | output | `COL_WIDTH` | Decoded column |
| WR push | `aw_push_id_o` | output | `IW` | Write AXI ID |
| WR push | `aw_push_qos_o` | output | 4 | Write QoS |
| WR push | `aw_push_agg_o` | output | 1 | Part of a split host burst |
| WR push | `aw_push_last_o` | output | 1 | Final sub-command of host burst |
| WR data | `wd_valid_o` | output | 1 | Write data valid |
| WR data | `wd_ready_i` | input | 1 | Write data ready |
| WR data | `wd_data_o` | output | `DW` | Write data |
| WR data | `wd_strb_o` | output | `SW` | Write strobe |
| WR data | `wd_last_o` | output | 1 | Write data last |
| WR done | `wr_done_valid_i` | input | 1 | Write commit completion |
| WR done | `wr_done_ready_o` | output | 1 | Write-intake B FIFO has room (memory-controllers BUG-001) |
| WR done | `wr_done_id_i` | input | `IW` | Completion ID |
| Snarf probe | `snarf_probe_valid_o` | output | 1 | Probe valid |
| Snarf probe | `snarf_probe_bank_o` | output | `BKW` | Probe bank |
| Snarf probe | `snarf_probe_row_o` | output | `ROW_WIDTH` | Probe row |
| Snarf probe | `snarf_probe_col_o` | output | `COL_WIDTH` | Probe column |
| Snarf probe | `snarf_probe_id_o` | output | `IW` | Read AXI ID |
| Snarf probe | `snarf_probe_len_o` | output | 8 | Read AXI length |
| Snarf hit | `snarf_hit_i` | input | 1 | Probe hit (combinational, one cycle delayed by the CAM register) |
| Snarf hit | `snarf_accept_o` | output | 1 | AR admitted as a snarf hit |
| Snarf data | `snarf_rd_valid_i` | input | 1 | Snarf data valid |
| Snarf data | `snarf_rd_ready_o` | output | 1 | Snarf data ready |
| Snarf data | `snarf_rd_data_i` | input | `DW` | Snarf data |
| Snarf data | `snarf_rd_last_i` | input | 1 | Snarf data last |
| RD push | `ar_push_valid_o` | output | 1 | Read command valid |
| RD push | `ar_push_ready_i` | input | 1 | Read command ready |
| RD push | `ar_push_bank_o` | output | `BKW` | Decoded bank |
| RD push | `ar_push_row_o` | output | `ROW_WIDTH` | Decoded row |
| RD push | `ar_push_col_o` | output | `COL_WIDTH` | Decoded column |
| RD push | `ar_push_id_o` | output | `IW` | Read AXI ID |
| RD push | `ar_push_qos_o` | output | 4 | Read QoS |
| Ring alloc | `rt_alloc_ready_o` | output | 1 | Ring has space to allocate a ticket |
| Ring alloc | `rt_alloc_ticket_o` | output | `$clog2(RD_RET_DEPTH)` | Allocated ticket (ring tail) |
| Ring alloc | `rt_alloc_merge_i` | input | 1 | Read combining: this insert shadows an older ticket (tie 0 without a combiner) |
| Ring alloc | `rt_alloc_src_i` | input | `$clog2(RD_RET_DEPTH)` | Source ticket of the shadow |
| Ring issue | `rd_iss_ready_o` | output | 1 | Ring ready for issue notify |
| Ring issue | `rd_iss_valid_i` | input | 1 | Issue notify valid |
| Ring issue | `rd_iss_ticket_i` | input | `$clog2(RD_RET_DEPTH)` | Ticket that issued |
| Ring gate | `rd_cam_ins_ready_i` | input | 1 | Combined gate for ring allocation with `ar_push_valid_o` (`macro/mc_axi4_plane.sv:662`) |
| DFI return | `rd_dfi_ret_valid_i` | input | 1 | DFI return data valid |
| DFI return | `rd_dfi_ret_ready_o` | output | 1 | DFI return data ready |
| DFI return | `rd_dfi_ret_data_i` | input | `DW` | DFI return data |
| DFI return | `rd_dfi_ret_resp_i` | input | 2 | DFI return response |
| DFI return | `rd_dfi_ret_last_i` | input | 1 | DFI return last beat |

## What this plane does not know
- **DRAM timing.** No tRAS, tRCD, CAS latency, refresh, or power-state logic resides here.
- **Scheduling.** The plane produces descriptor pushes and accepts scheduler handshakes through the storage plane; it does not pick oldest entries or arbitrate banks.
- **DFI protocol generation.** All DFI command, data, and timing formatting is delegated to the DFI planes.
- **Write-data CAM internals.** The CAM fill, commit, and snarf datapaths are in `mc_storage_plane`; this plane exposes only the raw push, snarf probe, and completion ports.

## Open questions
- Whether `NUM_ENTRIES`, `N_SRAM_SLOTS`, `N_SCHED_LU`, and `AGE_WIDTH` are still consumed by `mc_axi4_plane` itself or are pass-through remnants from an earlier integration; they appear only in the parameter list and do not drive any local logic in the reviewed RTL (`macro/mc_axi4_plane.sv:52-55`).
- Whether `bank_lsb_i` is allowed to place the bank boundary inside the AXI beat; the intakes mask the beat-offset bits before address mapping, but the resulting column alignment behavior for data-width converters wider than the device word is not verified here.

## References

- Smith, Pleszkun, "Implementation of Precise Interrupts in Pipelined Processors," IEEE Trans. Computers 1988 (orig. ISCA 1985). [DOI](https://doi.org/10.1109/12.4607) (conceptual convergence: reorder buffer)
