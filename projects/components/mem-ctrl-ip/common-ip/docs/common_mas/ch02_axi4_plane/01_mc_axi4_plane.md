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
**Child FUBs:** `fub/mc_axi4_narrow_pack.sv`, `fub/mc_wr_splitter.sv`, `fub/mc_axi_burst_chopper.sv`, `fub/mc_wr_intake.sv`, `fub/mc_rd_intake.sv`, `fub/mc_rd_return_ring.sv`

`mc_axi4_plane` is the host-facing AXI4 slave boundary of the common memory-controller stack. It transforms host AXI4 read and write bursts into DFI-burst-sized descriptors that cross into `mc_storage_plane`, sources read-your-write snarf data from the write-data CAM, and presents the final AXI4 read-data and write-response channels to the host (`macro/mc_axi4_plane.sv:8-12`). It is the N=1 provider of the descriptor seam in lite builds (see [`common_has` chapter 2](../../common_has/common_has_index.md)).

![mc_axi4_plane block diagram](../assets/graphviz/01_mc_axi4_plane.png)

## Child-instance map
| Instance | Module | Parameter bindings in this plane | Role |
|----------|--------|----------------------------------|------|
| `g_narrow.u_narrow` | `mc_axi4_narrow_pack` | `AXI_ID_WIDTH=IW`, `AXI_ADDR_WIDTH=AW`, `AXI_DATA_WIDTH=DW`, `AXI_USER_WIDTH=UW`, `REC_DEPTH=NARROW_DEPTH`, `AWQ_DEPTH=NARROW_AWQ_DEPTH` | Rewrite narrow INCR bursts to full width ahead of both splitters (`NARROW_EN=1`; straight wires when 0) (`macro/mc_axi4_plane.sv:245-311`) |
| `u_wr_split` | `mc_wr_splitter` | `AXI_ID_WIDTH=IW`, `AXI_ADDR_WIDTH=AW`, `AXI_DATA_WIDTH=DW`, `AXI_USER_WIDTH=UW`, `AXI_BEATS_PER_BURST=AXI_BEATS_PER_BURST` | Split host AW/W into DFI-burst sub-bursts and reframe WLAST (`macro/mc_axi4_plane.sv:313-363`) |
| `u_rd_split` | `mc_axi_burst_chopper` | `AXI_ID_WIDTH=IW`, `AXI_ADDR_WIDTH=AW`, `AXI_USER_WIDTH=UW`, `STRB_BYTES=SW`, `AXI_BEATS_PER_BURST=AXI_BEATS_PER_BURST` | Split host AR into DFI-burst sub-commands (`macro/mc_axi4_plane.sv:365-403`) |
| `u_wr_intake` | `mc_wr_intake` | full address-map set plus `AXI_BEATS_PER_BURST`, `WDATA_FIFO_DEPTH`, `SKID_DEPTH_W`, `HAS_ADDR_MAP=!SHARED_ADDR_MAP` | Write descriptor push + write-data pop + commit-driven B (`macro/mc_axi4_plane.sv:417-499`) |
| `u_rd_intake` | `mc_rd_intake` | address-map set plus `AXI_BEATS_PER_BURST`, `ORDER_FIFO_DEPTH=RD_RET_DEPTH+8`, `RD_FIFO_DEPTH`, `SKID_DEPTH_R`, `HAS_SNARF`, `AR_STAGE_REG=RD_AR_STAGE_REG`, `HAS_ADDR_MAP=!SHARED_ADDR_MAP` | Read descriptor push + snarf probe + R return (`macro/mc_axi4_plane.sv:501-586`) |
| `g_shared_map.u_addr_mapper` | `mc_addr_mapper` | address-map set | One address decoder shared by both intakes with an alternating grant (`SHARED_ADDR_MAP=1` only; otherwise each intake keeps its own) (`macro/mc_axi4_plane.sv:588-628`) |
| `u_rd_ring` | `mc_rd_return_ring` | `DEPTH=RD_RET_DEPTH`, `AXI_DATA_WIDTH=DW`, `AXI_BEATS_PER_BURST=AXI_BEATS_PER_BURST`, `MERGE_MARK_REG=RD_MERGE_MARK_REG`, `RET_BYPASS=RD_RET_BYPASS`, `RET_FALLTHRU=RD_RET_FALLTHRU` | In-flight read return buffer (`macro/mc_axi4_plane.sv:630-664`) |

## Narrow transfers
Everything below the host edge is full-width only: the chopper steps every sub-command by `AXI_BEATS_PER_BURST` full beats and the intakes treat one AXI beat as one data word, whatever `AxSIZE` says. `mc_axi4_narrow_pack` sits between the host edge and the two splitters and is what makes a narrow `INCR` burst legal here (granite TASK-007):

- **AW / AR.** A narrow `INCR` command (`AxSIZE` below the bus width) leaves at full size, its address aligned down to the word, and `AxLEN` = words spanned - 1, counted from the first beat's size-aligned offset within its word plus `(AxLEN+1) << AxSIZE` bytes. Full-width commands, and narrow `FIXED` / `WRAP`, leave unchanged. The controller does not support `FIXED` or `WRAP` at any width; the chopper treats every burst as `INCR`.
- **W.** Narrow beats are merged into their word by strobe. The word leaves on the beat that ends it or on `WLAST`.
- **R.** Each returned word is presented once per narrow beat that falls in it. The beat's bytes are already in the lanes its address selects, and `RLAST` is generated on the burst's last narrow beat. This relies on R bursts returning in AR order, which the ring guarantees.
- **B.** Passes through: one AW in, one AW out.

Side queues (`gaxi_fifo_sync`, `NARROW_DEPTH` records) carry each command's decision to its W and R beats. W must never wait on the controller's AW handshake. A master's W routinely runs several bursts ahead of it (the engine-runner pattern), and before this block those beats flowed into the controller's W skid. So the block accepts AW upstream whenever a record slot and an `NARROW_AWQ_DEPTH` AW-queue slot are free. An AW passes straight through when the queue is empty and the controller is ready, and otherwise waits in the queue, so the controller sees the same AW stream at the same times. W takes its record at upstream acceptance, or from the AW being presented. Full-width traffic costs no cycle. The first version gated W on the controller's AW handshake instead, and pumice's board-geometry `perf_write_ceiling` caught it: 17 W stall cycles against a budget of 16, where HEAD had 2. Without this block, any burst narrower than the controller's own bus wrote and read the wrong words: at 8-byte beats on the 128-bit DFI 1:4 build, 1020 of 1024 checked words came back wrong. The 64-bit host on the 1:2 build never showed it, because that controller is 32 bits wide and a 4-byte beat is full width there. An upsizing `axi4_dwidth_converter_*` does not help: it issues a burst no wider than the narrow bus unchanged (`CM_PASS`), so the narrow burst reaches the controller as is.

## Burst chop, split, and final coalescing
`mc_axi_burst_chopper` is an FSM-free AR/AW burst chopper with one active bit, a remaining-beats counter, and a running address. Each sub-command spans at most `AXI_BEATS_PER_BURST` AXI beats; addresses step by `AXI_BURST_BYTES` so each sub-command lands on a DRAM-burst boundary (`fub/mc_axi_burst_chopper.sv:8-14`, `fub/mc_axi_burst_chopper.sv:44-64`). A ragged final chunk takes `min(remaining, AXI_BEATS_PER_BURST)` beats (`fub/mc_axi_burst_chopper.sv:27-29`).

`mc_wr_splitter` wraps the same chopper for AW with `PAD_TO_CHUNK=1` and reframes the W stream so every sub-command sees exactly one WLAST at its `AXI_BEATS_PER_BURST` boundary (`fub/mc_wr_splitter.sv:8-12`). The WLAST re-frame is driven by a W-beat down-counter, not by the AW FSM, so it stays exact for any `AXI_BEATS_PER_BURST` including 1 (`fub/mc_wr_splitter.sv:15-22`). Short write bursts are completed with zero-strobe filler beats; `strb=0` becomes `DM=1` in the DFI write serializer (`fub/mc_wr_splitter.sv:134-139`).

Both splitters emit an aggregation sideband: `m_ax_agg` is high when the host command splits into more than one sub-command, and `m_ax_last` is high on the final sub-command (`fub/mc_axi_burst_chopper.sv:31-37`). The intakes push these bits through their FIFOs so the return path can collapse per-sub B/RLAST into a single host response without a separate aggregator (`macro/mc_axi4_plane.sv:226-230`). For reads, the intake forwards only the beats the host requested and drops excess DRAM-burst beats; `RLAST` is generated on the last requested beat, and for a split burst it is asserted only when `w_head_last` is also set (`fub/mc_rd_intake.sv:468-472`, `fub/mc_rd_intake.sv:553-562`).

## Read return ring: ordering contract
`mc_rd_return_ring` separates the in-flight read count from the read-command CAM depth. The CAM entry lives from insert to issue only; after issue, a ticket follows the read through DRAM (`fub/mc_rd_return_ring.sv:8-12`). The ordering rules are:

1. **Allocation order equals AR order.** A ticket is allocated at the ring tail when `alloc_valid_i` is asserted with the CAM insert (`fub/mc_rd_return_ring.sv:81-86`, `fub/mc_rd_return_ring.sv:152-154`).
2. **DFI returns are accepted in issue order**, mapped by an internal ticket FIFO (`fub/mc_rd_return_ring.sv:92-97`, `fub/mc_rd_return_ring.sv:156-184`).
3. **Drain order equals ring/AR order.** The ring drains from its head once the head slot's data is complete; because allocation order is AR order, per-ID AXI reads return in request order structurally (`fub/mc_rd_return_ring.sv:108-115`, `fub/mc_rd_return_ring.sv:189-197`).
4. **A slot is freed only when its last beat is consumed** by the drain (`fub/mc_rd_return_ring.sv:261-263`).
5. **`RET_BYPASS` keeps the order.** A return beat is written into the output skid directly only when it is the beat the fetch pointer would read next (its ticket is the fetch slot, its beat the fetch beat, the slot not a shadow), no BRAM beat enters the skid that cycle, and the skid has room. It advances the fetch pointer exactly as a fetch does, and the BRAM write still happens, so a beat that misses the bypass is fetched as before. Drain-valid lands one cycle after the return instead of three.
6. **`RET_FALLTHRU` keeps it too.** With `RET_BYPASS`, a bypass beat that finds the output skid empty is also offered on the drain port in its own cycle; if the drain takes it, it never enters the skid, otherwise it is written as a plain bypass beat. Its room term is the skid credits alone, so the drain handshake never feeds the condition that drives it. Drain-valid lands in the return cycle.

These rules are the module default (`PER_ID = 0`, the plane's `RD_PER_ID = 0`), which granite, gabbro and scoria build. With `PER_ID = 1` (`mc_rd_return_ring_id`; pumice's default since TASK-063 round 7) allocation and the issue-order fill are unchanged, but a read is released as soon as its data is complete and every OLDER read of its AXI ID has been released:

- **Per-ID order is exact**, and so is the order of one burst's sub-reads (same ID, consecutive tickets).
- **Sub-reads of reads with different IDs may interleave on R** (AXI4 allows read data of different IDs to interleave); one sub-read's beats stay contiguous, and `RLAST` rides each burst's last sub-read. The no-interleave property above holds only with `PER_ID = 0`.
- `mc_rd_intake` (`RD_PER_ID`) frames R from the per-read metadata the ring drains with each beat; the AR-order FIFO is not used. Needs `HAS_SNARF = 0`; `RET_BYPASS` / `RET_FALLTHRU` are not built in this mode.
- Slots free out of order; the head advances over consumed slots.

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
| `HAS_SNARF` | 1 | Intake `HAS_SNARF`: 0 drops the snarf probe, stage, and source arbiter from `mc_rd_intake` (granite) |
| `RD_AR_STAGE_REG` | `HAS_SNARF` | Intake `AR_STAGE_REG`: the AR decode lands in a register before the store and ring see it, one cycle of AR latency (granite sets 1, `GRANITE_RD_AR_STAGE_REG`) |
| `RD_MERGE_MARK_REG` | 0 | Ring `MERGE_MARK_REG`: a shadow's marking lands the cycle after its allocation; inert without read merging (granite sets 1, `GRANITE_RD_MERGE_MARK_REG`) |
| `RD_RET_BYPASS` | 0 | Ring `RET_BYPASS`: the next beat in ring order goes from the DFI return straight into the output skid (granite sets 1) |
| `RD_RET_FALLTHRU` | 0 | Ring `RET_FALLTHRU`: a bypass beat that finds the skid empty is offered on the drain port in the return cycle (granite sets 1) |
| `RD_FIFO_DEPTH` | 16 | Read intake rd-data FIFO depth; 0 = no FIFO, the ring feeds the R skid directly |
| `WDATA_FIFO_DEPTH` | 16 | Write intake wr-data FIFO depth; 0 = no FIFO, the W skid feeds the store directly |
| `SKID_DEPTH_R`, `SKID_DEPTH_W` | 4 | R and W skid depths in the intakes |
| `SHARED_ADDR_MAP` | 0 | 1 = one address mapper for both intakes, reads first on contention, then alternating |
| `NARROW_EN` | 1 | `mc_axi4_narrow_pack` behind the host edge (narrow INCR support); 0 = straight wires, full-width hosts only |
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
| `busy_o` | output | 1 | OR of write-intake, read-intake, and return-ring busy flags (`macro/mc_axi4_plane.sv:666`) |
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
| Ring gate | `rd_cam_ins_ready_i` | input | 1 | Combined gate for ring allocation with `ar_push_valid_o` (`macro/mc_axi4_plane.sv:643`) |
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
