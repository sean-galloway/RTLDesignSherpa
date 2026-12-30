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

# `mc_axi4_plane`: The One axi4-plane

`mc_axi4_plane` is the AXI4 front end of every memory controller in this family: granite, gabbro, pumice, scoria, diorite and andesite instantiate the same module in front of whichever storage-plane they use (`common-ip/rtl/macro/mc_axi4_plane.sv:7-12`). It takes whole host AXI4 bursts and hands the storage-plane three things: records (one per page chunk of an AW or AR), write beats already padded to whole DRAM bursts, and a place for the read data to come back to. It answers the host with one B per AW and with R beats framed to exactly the beats the host asked for. It has no per-store mode: `mc_store_bank_fifo` and `mc_store_cam` see the same record interface (`mc_axi4_plane.sv:10-12`, `:130-165`). The one parameter that follows the store is the form of the read return, `RD_RETURN_RING` (`:26-36`).

Terms used in this chapter:

- **DRAM burst**: one read or write command's worth of data, `AXI_BEATS_PER_BURST` AXI beats (`mc_axi4_plane.sv:42`).
- **Page chunk**: the span of addresses over which bank and row do not change; its size follows the `bank_lsb` CSR (`common-ip/rtl/fub/mc_rec_page_split.sv:90-91`).
- **Record**: one page chunk of one AW or AR: where it starts, how many DRAM bursts it covers, and which beats of its first and last burst the host asked for (`common-ip/rtl/includes/mc_rec_pkg.sv:42-69`, `:90-133`).
- **Window**: for one DRAM burst, the first and last AXI beat that belong to the host's request (`skip` and `keep`). Beats outside the window are padding on a write and are dropped on a read.
- **Ticket**: the slot of the read return ring that one DRAM burst's read data will be written to.

### Figure AX.1: `mc_axi4_plane` as built: host channels, the optional host-edge blocks, write and read intakes, the write padder, the read return in its two forms, and the record interface

![mc_axi4_plane as built: host channels, the optional host-edge blocks, write and read intakes, the write padder, the read return in its two forms, and the record interface](../assets/graphviz/axi4_plane_overview.png)

**Source:** [axi4_plane_overview.dot](../assets/graphviz/axi4_plane_overview.dot)

Read Figure AX.1 from the top. The five host channels enter at the top. The dashed box is the optional host-edge logic: the narrow pack (`NARROW_EN = 1`) and the aggregation CAM (`AGG_DEPTH > 0`). The two cannot be built together, because the narrow pack needs the ring form of the read return and the aggregation CAM needs the FIFO form (`mc_axi4_plane.sv:197-205`); with neither built the box is wires (`:267-285`, `:388-414`). Below it the write intake turns AW into write records and passes W beats to the write padder, the read intake turns AR into read records, and the read return collects DFI read data and gives it to the read intake's R path. Everything that crosses the heavy bar at the bottom is the record interface to the storage-plane, plus the DFI read return.

## Parameters

### Table AX.1: Parameters of `mc_axi4_plane` (`mc_axi4_plane.sv:61-93`)

| Parameter | Default | Meaning | Legal range |
|---|---|---|---|
| `AXI_ID_WIDTH` | 8 | Host AXI id width | Up to 16: the record's id field is 16 bits (`mc_rec_pkg.sv:31`) |
| `AXI_ADDR_WIDTH` | 32 | Host AXI address width | |
| `AXI_DATA_WIDTH` | 64 | Host AXI data width; one AXI beat is one full-width word | |
| `AXI_USER_WIDTH` | 1 | Width of the AXI user signals; inputs are unused, outputs are 0 | |
| `NUM_RANKS` | 1 | Ranks, for the address map | |
| `NUM_BANKS` | 8 | Banks, for the address map | Up to 16: the record's bank field is 4 bits (`mc_rec_pkg.sv:28`) |
| `ROW_WIDTH` | 14 | Row address bits | Up to 18 (`mc_rec_pkg.sv:29`) |
| `COL_WIDTH` | 10 | Column address bits | Up to 14 (`mc_rec_pkg.sv:30`) |
| `BYTE_OFFSET_WIDTH` | 3 | Address bits below one device word, stripped by the address mapper | |
| `BG_WIDTH`, `HAS_BG` | 1, 0 | Bank-group field of the address map | |
| `AXI_BEATS_PER_BURST` | 4 | AXI beats in one DRAM burst | Power of 2 (`mc_axi4_plane.sv:42`), up to 16 (`mc_rec_pkg.sv:36-37`) |
| `NUM_ENTRIES` | 16 | The storage-plane's records per direction. Sizes the write padder's window queue and the aggregation backlog compare (`mc_axi4_plane.sv:43-44`, `:499`) | |
| `REC_MAX_BURSTS` | 255 | The most DRAM bursts one record may cover; a longer page chunk is cut into several records | 1 to 256 |
| `RD_RET_DEPTH` | 32 | DRAM bursts of read data in flight: ring tickets or FIFO entries | |
| `RD_RETURN_RING` | 1 | 1: the AR-order ring (`g_ring`). 0: the issue-order FIFO (`g_fifo`) | |
| `RD_RET_BYPASS` | 0 | Ring only: a returning beat that is the next beat due may go straight to the ring's output skid | |
| `RD_RET_FALLTHRU` | 0 | Ring only: with the bypass, that beat may be offered to R in its own cycle | |
| `AGG_DEPTH` | 0 | Aggregation CAM entries per direction; 0 builds none | 0 when `RD_RETURN_RING = 1` |
| `NARROW_EN` | 0 | Build `mc_axi4_narrow_pack` behind the host edge | 0 when `RD_RETURN_RING = 0` |
| `NARROW_DEPTH` | `RD_RET_DEPTH + 8` | Narrow pack record FIFO depth | |
| `NARROW_AWQ_DEPTH` | 8 | Narrow pack AW queue depth | |
| `SKID_DEPTH_R`, `SKID_DEPTH_W` | 4, 4 | Depth of the R and W skid buffers in the intakes | |

Three combinations stop elaboration with `$error` (`mc_axi4_plane.sv:197-205`):

### Table AX.2: Elaboration errors

| Generate block | Condition | Why |
|---|---|---|
| `g_bad_narrow` | `NARROW_EN = 1` and `RD_RETURN_RING = 0` | The narrow pack replays R in AR order; the return FIFO interleaves ids in issue order |
| `g_bad_cap` | `REC_MAX_BURSTS` below 1 or above 256 | The record's `left` field counts 1 to 256 bursts |
| `g_bad_agg` | `AGG_DEPTH > 0` and `RD_RETURN_RING = 1` | The ring's window queue carries no member mask |

## The record interface

Every signal in Table AX.3 crosses to the storage-plane. The interface is the same for both storage-planes; a store ties off what it does not use.

### Table AX.3: The record interface (`mc_axi4_plane.sv:130-165`)

| Signal | Dir | Width | Meaning | Handshake |
|---|---|---|---|---|
| `aw_rec_valid_o` / `aw_rec_ready_i` | out / in | 1 | A write record is offered | One transfer per write record, in AW order; held off while the write padder's window queue is full (`:496-497`) |
| `aw_rec_o` | out | `mc_rec_wr_t` | The write record (Table AX.4) | With `aw_rec_valid_o` |
| `wd_valid_o` / `wd_ready_i` | out / in | 1 | A write beat is offered | One transfer per AXI beat of every DRAM burst, padding beats included, in record order |
| `wd_data_o`, `wd_strb_o` | out | `DW`, `DW/8` | Beat data and strobes; both 0 on a padding beat (`mc_rec_wr_pad.sv:100-104`) | With `wd_valid_o` |
| `wd_last_o` | out | 1 | Last beat of a DRAM burst | With `wd_valid_o` |
| `wr_done_valid_i` / `wr_done_ready_o` | in / out | 1 | The store has finished one AW | One transfer per AW; becomes the AW's B |
| `wr_done_id_i` | in | `IW` | That AW's id | With `wr_done_valid_i` |
| `ar_rec_valid_o` / `ar_rec_ready_i` | out / in | 1 | A read record is offered | One transfer per read record, in AR order |
| `ar_rec_o` | out | `mc_rec_rd_t` | The read record (Table AX.4) | With `ar_rec_valid_o` |
| `ar_rec_mlast_o` | out | `AXI_BEATS_PER_BURST` | Member-boundary mask from the read aggregator; 0 when `AGG_DEPTH = 0` | With `ar_rec_valid_o` |
| `rd_alloc_valid_i` / `rd_alloc_ready_o` | in / out | 1 | The store takes one read return entry for one DRAM burst | Ring: when the burst is admitted, in AR order. FIFO: when the burst's read command issues (`:149-150`) |
| `rd_alloc_id_i` | in | `IW` | The burst's AXI id | With `rd_alloc_valid_i` |
| `rd_alloc_skip_i` | in | `BCW` | Leading beats of this burst to drop | With `rd_alloc_valid_i` |
| `rd_alloc_keep_i` | in | `BCW` | Index of the last beat of this burst to keep | With `rd_alloc_valid_i` |
| `rd_alloc_last_i` | in | 1 | This burst holds the AR's last beat: RLAST goes on beat `keep` | With `rd_alloc_valid_i` |
| `rd_alloc_mlast_i` | in | `AXI_BEATS_PER_BURST` | Member mask for the burst (FIFO form with the aggregation CAM); unused by the ring (`:669`) | With `rd_alloc_valid_i` |
| `rd_alloc_ticket_o` | out | `RTW` | Ring: the ticket the burst was given. FIFO: 0 (`:706`) | Valid in the `rd_alloc` transfer |
| `rd_iss_valid_i` / `rd_iss_ready_o` | in / out | 1 | Ring only: the burst's read command has issued | One transfer per burst, in issue order. FIFO: `rd_iss_ready_o` is 1 and the inputs are unused (`:707-708`) |
| `rd_iss_ticket_i` | in | `RTW` | Ring only: that burst's ticket | With `rd_iss_valid_i` |
| `agg_wr_live_i`, `agg_rd_live_i` | in | `CNTW` | Live records per direction in the store; read only by the aggregation CAM | Level |

`BCW` is `$clog2(AXI_BEATS_PER_BURST)` (1 when that is 1), `RTW` is `$clog2(RD_RET_DEPTH)`, `CNTW` is `$clog2(NUM_ENTRIES + 1)` (`mc_axi4_plane.sv:91-93`).

### Table AX.4: What one record holds (`mc_rec_pkg.sv:28-37`, `:59-69`, `:122-133`)

| Field | Bits | In | Meaning |
|---|---|---|---|
| `bank` | 4 | both | The chunk's bank |
| `row` | 18 | both | The chunk's row |
| `col` | 14 | both | Column of the record's first DRAM burst, aligned to the burst |
| `id` | 16 | both | The AW's or AR's AXI id |
| `qos` | 4 | both | The AW's or AR's AxQOS |
| `left` | 9 | both | DRAM bursts the record covers, 1 to 256 |
| `skip` | 4 | both | AXI beats of the first burst that lie before the request |
| `keep` | 4 | both | Index of the last AXI beat of the last burst that lies inside the request |
| `first` | 1 | write | The AW's first record |
| `last` | 1 | write | The AW's last record |
| `rlast` | 1 | read | The record holds the AR's last beat |

A record of one burst covers beats `skip` to `keep` of that burst. A record of several bursts covers beats `skip` onward of its first burst, every beat of the middle bursts, and beats 0 to `keep` of its last. The records of one AW or AR are pushed back to back in address order, and every record of an earlier AW or AR before any of a later one (`mc_rec_pkg.sv:42-44`, `:90-93`).

## The remaining ports

### Table AX.5: Ports outside the record interface

| Port group | Signals | Notes |
|---|---|---|
| Clock and reset | `aclk`, `aresetn` | One clock; active-low asynchronous reset (`:95-96`) |
| Address map CSR | `bank_lsb_i[4:0]`, `hash_en_i`, `hash_seed_i[7:0]` | To the address mapper in each intake (`:98-100`) |
| Host AXI4 | `s_axi_aw*`, `s_axi_w*`, `s_axi_b*`, `s_axi_ar*`, `s_axi_r*` | A full AXI4 slave port (`:105-128`) |
| DFI read return | `rd_dfi_ret_valid_i` / `rd_dfi_ret_ready_o`, `rd_dfi_ret_data_i`, `rd_dfi_ret_resp_i`, `rd_dfi_ret_last_i` | Read beats from the DFI plane, in the order the read commands issued (`:170-174`) |
| Observability | `ev_ring_full_o` | No read return entry is free: `!rd_alloc_ready_o` (`:179`, `:711`) |
| | `dbg_aw_slverr_o`, `dbg_ar_slverr_o` | An AW or AR was answered SLVERR (a FIXED or WRAP burst) (`:180-181`) |
| | `dbg_ret_orphan_o` | A DFI return beat arrived with no burst owed (`:182`) |
| | `busy_o` | Any of the intakes, the padder, the read return or the aggregation CAM holds work (`:183`, `:712`) |
| Aggregation CAM | `agg_enable_i`, `agg_age_i[5:0]`, `agg_bypass_thresh_i[4:0]`, `agg_idle_i[3:0]` in; `agg_wr_merge_o`, `agg_rd_merge_o` out | CSR fields in, and one pulse per access that joins an entry. Read only when `AGG_DEPTH > 0` (`:189-194`) |

## Child hierarchy

### Table AX.6: Instances inside `mc_axi4_plane`

| Instance | Module | Built when | Source |
|---|---|---|---|
| `g_narrow.u_narrow` | `mc_axi4_narrow_pack` | `NARROW_EN = 1` | `mc_axi4_plane.sv:221-266` |
| `g_agg.u_agg_wr` | `mc_agg_wr` | `AGG_DEPTH > 0` | `:333-363` |
| `g_agg.u_agg_rd` | `mc_agg_rd` | `AGG_DEPTH > 0` | `:364-386` |
| `u_wr_intake` | `mc_rec_wr_intake` | always | `:425-492` |
| `u_wr_intake.u_slave_wr` | `axi4_slave_wr` (AW, W and B skid buffers) | always | `common-ip/rtl/fub/mc_rec_wr_intake.sv:193-253` |
| `u_wr_intake.u_winfo_fifo` | `gaxi_fifo_sync` | always | `mc_rec_wr_intake.sv:258-272` |
| `u_wr_intake.u_split` | `mc_rec_page_split` | always | `mc_rec_wr_intake.sv:300-318` |
| `u_wr_intake.g_map.u_addr_mapper` | `mc_addr_mapper` | always (`HAS_ADDR_MAP = 1`) | `mc_rec_wr_intake.sv:328-351` |
| `u_wr_pad` | `mc_rec_wr_pad` | always | `mc_axi4_plane.sv:500-522` |
| `u_wr_pad.u_win_q` | `gaxi_fifo_sync` | always | `common-ip/rtl/fub/mc_rec_wr_pad.sv:78-89` |
| `u_rd_intake` | `mc_rec_rd_intake` (with its own `u_slave_rd`, `u_split`, `g_map.u_addr_mapper`) | always | `mc_axi4_plane.sv:534-602` |
| `g_ring.u_rd_ring` | `mc_rd_return_ring` | `RD_RETURN_RING = 1` | `:616-652` |
| `g_ring.u_win_q` | `gaxi_fifo_sync` | `RD_RETURN_RING = 1` | `:654-664` |
| `g_fifo.u_rd_ret` | `mc_rec_rd_return` | `RD_RETURN_RING = 0` | `:673-703` |

## The host edge and the narrow pack

With `NARROW_EN = 0` the host channels are wired straight to the internal `na_*` nets (`mc_axi4_plane.sv:267-285`): the host edge is no logic and no cycle. The plane accepts INCR bursts whose beats are full width. A FIXED or WRAP burst is answered SLVERR by the intake (see the write and read intake sections).

With `NARROW_EN = 1` the plane builds `mc_axi4_narrow_pack` between the host and the `na_*` nets, with `REC_DEPTH = NARROW_DEPTH` and `AWQ_DEPTH = NARROW_AWQ_DEPTH` (`mc_axi4_plane.sv:221-266`). It lets the host send INCR bursts whose `AxSIZE` is narrower than the data bus.

### Figure AX.2: `mc_axi4_narrow_pack`: narrow bursts packed to full-width beats on the way in and replayed on the way out

![mc_axi4_narrow_pack: narrow bursts packed to full-width beats on the way in and replayed on the way out](../assets/graphviz/axi4_plane_narrow_pack.png)

**Source:** [axi4_plane_narrow_pack.dot](../assets/graphviz/axi4_plane_narrow_pack.dot)

Figure AX.2 has one column per channel.

- **AW.** A narrow INCR AW is rewritten, combinationally, to a full-width burst over the same words (`common-ip/rtl/fub/mc_axi4_narrow_pack.sv:182-203`). The rewritten AW goes through the AW queue `u_awq` (`:207-210`); a record `{conv, off, size}` for the W packer is pushed to `u_wrec` in the same handshake (`:277-280`). The host's AW is accepted only when both have room (`:195`).
- **W.** The W packer gathers the narrow beats of one word into one full-width beat with merged strobes, using the head record of `u_wrec` (`:236-268`).
- **B.** B passes straight through (`:324-328`).
- **AR.** The AR is rewritten the same way, combinationally, and is held while the R record FIFO `u_rrec` is full (`:336-351`, `:372-380`).
- **R.** The R replay shows each full-width word once per narrow beat of the original burst, using the head record of `u_rrec` (`:392-416`). The records are in AR order, so R must come back in AR order. That is why the narrow pack needs the ring (`mc_axi4_plane.sv:197-199`).

A burst that is already full width passes through unchanged; its record says so (`conv = 0`).

## The write intake, `u_wr_intake`

`mc_rec_wr_intake` takes whole AWs and their W beats and produces write records, a stream of unpadded W beats, and the B channel (`mc_axi4_plane.sv:425-492`). The plane builds it with `MAX_BURSTS = REC_MAX_BURSTS` and with its own address mapper (`HAS_ADDR_MAP = 1`); the external-map inputs are tied to 0.

### Figure AX.3: `mc_rec_wr_intake`: AW to write records, W beats passed through, one B per AW

![mc_rec_wr_intake: AW to write records, W beats passed through, one B per AW](../assets/graphviz/axi4_plane_rec_wr_intake.png)

**Source:** [axi4_plane_rec_wr_intake.dot](../assets/graphviz/axi4_plane_rec_wr_intake.dot)

Figure AX.3 has three columns: AW on the left, W in the middle, B on the right.

**AW to records.** The AW waits in the AW skid buffer of `u_slave_wr` (`mc_rec_wr_intake.sv:193-253`). Its first record is computed from the skid head, and the AW is popped from the skid when that first record is pushed (`:418`). If the AW needs more records, a remainder latch (`r_rm_valid`, `r_rm_addr`, `r_rm_rem`, `r_rm_id`, `r_rm_qos`) holds the next address, the beats left, and the AW's id and QoS, and the following records are computed from the latch; the next AW is not looked at until the latch is empty (`:277-292`, `:385-401`). Each record comes from the page split and the address mapper (next section). `first` is set on the record computed from the skid head and `last` on the record that uses up the AW (`:367-383`). One cycle produces at most one record, and an AW inside one page chunk and under the burst cap is one record. An AW's first record also waits for a free W-info entry (`:367`).

**W.** A W-info FIFO `u_winfo_fifo` holds `{err, len}` per AW, pushed when the AW's first record is pushed (`:258-272`, `:415-416`). The W gate uses its head to pass exactly `len + 1` beats per AW, counted by `r_wcnt`; the host's WLAST is not used (`:455-468`). The beats leave unpadded; the write padder adds the padding.

**Unsupported bursts.** An AW with AWBURST FIXED or WRAP is not turned into records. Its W beats are accepted and dropped, and it is answered `BRESP = SLVERR` once its W is drained and every earlier AW has had its B (`r_out == 0`), so B order within an id is kept (`:406-419`). `dbg_aw_slverr_o` pulses with that B.

**B.** Covered in "The B path" below.

The module header of `mc_rec_wr_intake.sv` (`:8-12`, `:23-27`, `:42-43`) still says the store pads and that no narrow pack sits in front; that text predates this plane. See Open questions.

### The page split and the address mapper

### Figure AX.4: Page split and address map inside each intake

![Page split and address map inside each intake](../assets/graphviz/axi4_plane_rec_page_split.png)

**Source:** [axi4_plane_rec_page_split.dot](../assets/graphviz/axi4_plane_rec_page_split.dot)

Both intakes hold one `mc_rec_page_split` and one `mc_addr_mapper`; both are combinational. Figure AX.4 shows the pair.

The page split takes the current address and the beats left, and decides how much of the request the next record takes (`common-ip/rtl/fub/mc_rec_page_split.sv`):

- A page chunk is `2^min(bank_lsb, COL_WIDTH)` device words: the address span below the bank field, where bank and row are constant (`:90-91`).
- The record takes the smallest of: the beats left, the beats to the end of the chunk, and the beats to the end of DRAM burst number `MAX_BURSTS` (`:140-149`).
- `left_o` is the number of DRAM bursts the taken span touches; `skip_o` is the beat offset of the start inside its burst; `keep_o` is the beat offset of the end inside its burst; `burst_addr_o` is the start address aligned down to its burst (`:151-166`).

The address mapper turns `burst_addr_o` into bank, row and column. It strips the byte offset, then reads the word address as `[col_lo(bank_lsb) | bank | (bank group) | col_hi | row | rank]`, with `bank_lsb` clamped to 0 through `COL_WIDTH`; with `hash_en` set the bank is XORed with a fold of the row and the seed (`common-ip/rtl/fub/mc_addr_mapper.sv` header). The rank is decoded but is not a field of the record.

## The write padder, `u_wr_pad`

A DRAM write command writes a whole burst. When the host's request starts or ends inside a burst, the missing beats must still be supplied, with strobes 0 so the DRAM's data mask leaves those words unchanged. `mc_rec_wr_pad` does this in the axi4-plane for every storage-plane (`mc_rec_wr_pad.sv`, 121 lines; instance `mc_axi4_plane.sv:500-522`).

### Figure AX.5: `mc_rec_wr_pad`: host W beats in, whole DRAM bursts out

![mc_rec_wr_pad: host W beats in, whole DRAM bursts out](../assets/graphviz/axi4_plane_wr_pad.png)

**Source:** [axi4_plane_wr_pad.dot](../assets/graphviz/axi4_plane_wr_pad.dot)

Figure AX.5: on the left, each write record's `{left, skip, keep}` is pushed into the window queue `u_win_q` in the same cycle the record is handed to the store (`rec_push_i = aw_rec_valid_o && aw_rec_ready_i`, `mc_axi4_plane.sv:507`; queue `mc_rec_wr_pad.sv:78-89`). The queue depth is `2 * NUM_ENTRIES` rounded up to a power of 2 (`mc_axi4_plane.sv:499`). While the queue is full the record handshake itself is held off, so a record never reaches the store without its window (`:496-497`).

Two counters walk the head window: `r_beat`, the beat inside the current burst, and `r_burst`, the burst inside the record (`mc_rec_wr_pad.sv:109-117`). A beat is a padding beat when it is in the record's first burst and before `skip`, or in its last burst and after `keep` (`:95-98`). On a padding beat the padder sends data 0 and strobe 0 and does not take a host beat; otherwise it passes the host beat (`:100-104`). `wd_last_o` marks the last beat of every burst. The window is popped at the record's last beat (`:107`).

Worked example, `AXI_BEATS_PER_BURST = 4`. An AW of 6 beats starts at the second beat of a DRAM burst and stays in one page chunk. It is one record with `left = 2`, `skip = 1`, `keep = 2`. The host sends beats h0 to h5.

### Table AX.7: Padding one record: 6 host beats become 2 whole bursts

| Burst (`r_burst`) | Beat (`r_beat`) | Sent to the store | Strobe | `wd_last_o` |
|---|---|---|---|---|
| 0 (first) | 0 | padding, data 0 | 0 | 0 |
| 0 | 1 | h0 | host | 0 |
| 0 | 2 | h1 | host | 0 |
| 0 | 3 | h2 | host | 1 |
| 1 (last) | 0 | h3 | host | 0 |
| 1 | 1 | h4 | host | 0 |
| 1 | 2 | h5 | host | 0 |
| 1 | 3 | padding, data 0 | 0 | 1 |

When an AW crosses a page chunk it becomes several records. `skip` is non-zero only on the first of them and `keep` is below the top beat only on the last (`mc_rec_pkg.sv:95-101`), so the padding still appears only at the two ends of the AW.

## The read intake, `u_rd_intake`

`mc_rec_rd_intake` takes whole ARs and produces read records, and it owns the host's R channel (`mc_axi4_plane.sv:534-602`). The plane sets `RET_FRAMED = !RD_RETURN_RING` and `HAS_MLAST = (AGG_DEPTH > 0)`. Its R output goes to the `na_r*` nets directly: R does not pass through the aggregation CAM.

### Figure AX.6: `mc_rec_rd_intake`: AR to read records, and the R framer

![mc_rec_rd_intake: AR to read records, and the R framer](../assets/graphviz/axi4_plane_rec_rd_intake.png)

**Source:** [axi4_plane_rec_rd_intake.dot](../assets/graphviz/axi4_plane_rec_rd_intake.dot)

The left column of Figure AX.6 is the same structure as the write intake: AR skid buffer (the AR is popped when its first record is pushed), the chunk select with its remainder latch, the page split and the address mapper (`common-ip/rtl/fub/mc_rec_rd_intake.sv:277-401`). A read record carries `rlast` in place of `first` and `last`.

The right column is the R path. The read return presents beats on `ret_*`, and the R framer forwards them to the R skid buffer (`:442-464`):

- **`RET_FRAMED = 0` (ring).** Each beat arrives with its burst's window `{id, lo, hi, rlast}`. The framer counts the beat index `r_rbeat` and forwards only beats `lo` to `hi`; RLAST is set on beat `hi` of a burst whose `rlast` is set. This is where a read drops the beats the host did not ask for.
- **`RET_FRAMED = 1` (FIFO).** `mc_rec_rd_return` has already applied the window and set RLAST, so every beat is forwarded as it comes.

An AR with ARBURST FIXED or WRAP produces no record. Once every earlier AR has had its RLAST (`r_out == 0`) the framer sends `ARLEN + 1` beats with `RRESP = SLVERR` (`:409-437`); `dbg_ar_slverr_o` reports it.

## The aggregation CAM

Built only when `AGG_DEPTH > 0`, and only with `RD_RETURN_RING = 0` (`mc_axi4_plane.sv:203-205`, `:310-387`). With `AGG_DEPTH = 0` the `na_*` nets are wired to the intakes, the member mask is 0 and the two merge pulses are 0 (`:388-414`).

### Figure AX.7: The aggregation CAM in the plane: where the two aggregators sit and what the plane adds

![The aggregation CAM in the plane: where the two aggregators sit and what the plane adds](../assets/graphviz/axi4_plane_agg.png)

**Source:** [axi4_plane_agg.dot](../assets/graphviz/axi4_plane_agg.dot)

`mc_agg_wr` and `mc_agg_rd` sit between the host edge and the intakes. Each holds `AGG_DEPTH` entries and gathers accesses of one id that fall in the same DRAM burst into one AW or AR for the intake; the write aggregator sends one B per original AW, and the read aggregator hands the intake a mask of where each original AR ends inside the burst (`ar_rec_mlast_o`) (`common-ip/rtl/fub/mc_agg_wr.sv:28-36`; `mc_axi4_plane.sv:333-386`). The plane adds one thing: it registers the store's live-record counts and compares them with `agg_bypass_thresh_i` to give each aggregator a `backlog_i` flag (`:313-331`). The aggregators' internals are described in the pumice book.

## The read return with `RD_RETURN_RING = 1`

The ring form is for a storage-plane that may issue the read bursts of one AXI id in an order other than AR order. `mc_store_bank_fifo` is such a store. AXI requires the R beats of one id in AR order, so something must put them back in order; the ring does (`mc_axi4_plane.sv:27-32`, `:604-669`).

### Figure AX.8: Read return in ring form: `mc_rd_return_ring` and the window queue

![Read return in ring form: mc_rd_return_ring and the window queue](../assets/graphviz/axi4_plane_rd_return_ring.png)

**Source:** [axi4_plane_rd_return_ring.dot](../assets/graphviz/axi4_plane_rd_return_ring.dot)

Follow one DRAM burst through Figure AX.8:

1. **Allocate, at admission, in AR order.** When the store admits a read burst it does one `rd_alloc` transfer. The ring gives the burst its tail slot as a ticket (`rd_alloc_ticket_o`), and the burst's window `{id, skip, keep, last}` is pushed into the window queue `g_ring.u_win_q` in the same cycle. `rd_alloc_ready_o` needs room in both, and each one's valid is gated by the other's room, so the two always advance together (`mc_axi4_plane.sv:614`, `:629`, `:657`). Because the store allocates in AR order, ticket order is AR order.
2. **Issue.** When the burst's read command issues, the store sends the ticket on `rd_iss_*`. It joins the issue queue `u_issue_q` (`common-ip/rtl/fub/mc_rd_return_ring.sv:191-201`).
3. **Fill.** DFI read beats arrive in issue order. They are written to the slot named by the head of the issue queue in the block RAM `r_mem` (`mc_rd_return_ring.sv:207-214`, `:225-226`, `:408-411`).
4. **Drain, in AR order.** A fetch pointer walks the slots in ring order and reads each slot once it is complete, through a 2-deep skid (`:228-270`). With `RD_RET_BYPASS` a returning beat that is exactly the next beat due skips the RAM; with `RD_RET_FALLTHRU` it can be offered in its own cycle (`:272-279`). The slot is freed at its last beat (`:289-290`).
5. **Window.** Each drained beat is paired with the head of the window queue, which is that burst's window because both run in ticket order. The window is popped at the burst's last drained beat (`mc_axi4_plane.sv:660`, `:665-668`). The read intake's framer then drops the beats outside `skip` to `keep` and sets RLAST.

The plane builds the ring with `PER_ID = 0`, `RET_FIFO = 0`, `MERGE_MARK_REG = 0` and its merge input tied to 0 (`mc_axi4_plane.sv:616-625`, `:632`), so it is the plain AR-order ring (`mc_rd_return_ring.sv:466-480`). The ring's whole burst is stored, `AXI_BEATS_PER_BURST` beats per ticket, including beats the framer will drop.

### Why the ring is needed on a per-bank FIFO store

AXI requires reads of one id to return in AR order. A per-bank FIFO store keeps that order inside a bank, because each bank's read queue is a FIFO, but nothing orders one bank's queue against another's. Take two reads of one id, A to bank 0 and then B to bank 1. If bank 1's row is open and bank 0 needs a PRE and an ACT, the scheduler issues B's column first and uses the bus while A's row opens. B's data then arrives before A's, and the ring holds it until A has drained. Without the ring, B's column would have to wait for A's, and those bus slots would go unused.

The Ramulator2 model of granite at 75 MHz measured that on 2026-12-26 (task MC-059): the ring against an issue-order return FIFO with a gate that holds same-id reads to AR order across banks. Every generator in the suite uses one AXI id. On the bank-interleave address map consecutive reads of the id land in different banks, and that is where the ring matters.

### Table AX.8: Model, granite at 75 MHz, 2026-12-26: read bandwidth with and without the return ring

| Read bandwidth, MB/s (model) | With the ring | Without the ring |
|---|---|---|
| Default map, mean of 28 cells | 462.8 | 466.3 |
| Bank-interleave map, mean of 28 cells | 462.9 | 439.5 |
| Bank interleave, `col_major_bl16` | 574.8 | 377.8 |
| Bank interleave, `col_ilv_s2_bl8` | 574.8 | 459.9 |
| Bank interleave, `rw30_bl8` | 324.7 | 297.2 |

The table is carried from the granite book, and its numbers match the `mc_store_bank_fifo` chapter's section "Considered and not taken: removing the read return ring (MC-059)", which has the forms of the gate and the full results. The model run is from the day before this plane was built and has not been repeated on it. The argument does not depend on the plane: `mc_store_bank_fifo` still keeps one queue entry per DRAM burst and still has no ordering between banks (rulings 1 to 3 in Table AX.10). The Micro Architect's ruling of 2026-12-27 is that granite and gabbro keep the ring.

## The read return with `RD_RETURN_RING = 0`

The FIFO form is for a storage-plane whose read issue order is already AR order within each id. `mc_store_cam` is such a store (`mc_axi4_plane.sv:33-36`). Nothing needs reordering, so the return is a FIFO (`:670-709`).

### Figure AX.9: Read return in FIFO form: `mc_rec_rd_return`

![Read return in FIFO form: mc_rec_rd_return](../assets/graphviz/axi4_plane_rd_return_fifo.png)

**Source:** [axi4_plane_rd_return_fifo.dot](../assets/graphviz/axi4_plane_rd_return_fifo.dot)

In Figure AX.9:

- **Entry at issue.** The store does the `rd_alloc` transfer when the burst's read command issues. The entry `{last, keep, skip, id}` goes into the burst entry FIFO `u_meta`; `rd_alloc_ready_o` is that FIFO's room, so a read command cannot issue without a place for its data (`common-ip/rtl/fub/mc_rec_rd_return.sv:131-146`). `rd_alloc_ticket_o` is 0 and `rd_iss_*` is unused (`mc_axi4_plane.sv:706-708`).
- **Beats.** DFI read beats are pushed into the beat FIFO `u_data`, a block RAM of `RD_RET_DEPTH * AXI_BEATS_PER_BURST` beats with a registered read (`mc_rec_rd_return.sv:152-167`). A 4-beat skid `u_skid` and a credit count (`r_cred`, `r_pend`) absorb that one cycle of read latency (`:177-202`).
- **Window.** The beat window is applied here: beats outside `skip` to `keep` are dropped and RLAST is set on beat `keep` of a burst with `last` (`:204-237`). The read intake forwards what it is given (`RET_FRAMED = 1`).
- **Order.** Beats leave in issue order. R beats of different ids can interleave in that order; beats of one id are in AR order because the store issues them so.
- **Orphan check.** A DFI beat with no burst owed sets `dbg_ret_orphan_o` (`:239-260`).

## The B path

### Figure AX.10: The B path: one write-done per AW becomes one B

![The B path: one write-done per AW becomes one B](../assets/graphviz/axi4_plane_b_path.png)

**Source:** [axi4_plane_b_path.dot](../assets/graphviz/axi4_plane_b_path.dot)

The storage-plane reports each finished AW once, on `wr_done_valid_i` / `wr_done_ready_o` with the AW's id. The write intake turns that into the B: `BID = wr_done_id_i`, `BRESP = OKAY` (the plane ties the response input to `2'b00`) (`mc_rec_wr_intake.sv:422-427`; `mc_axi4_plane.sv:425-492`). The B goes through the B skid buffer of `u_slave_wr`. The only other source of a B is the SLVERR for a FIXED or WRAP AW, which is sent only when no AW with a record is still waiting for its B (`r_out == 0`); while it is being sent `wr_done_ready_o` is low (`mc_rec_wr_intake.sv:406-427`). `r_out` counts AWs whose first record has been pushed and whose B has not left (`:429-441`).

Above the intake, the write aggregator (when built) turns one B into one B per original AW; the narrow pack passes B as wires (`mc_axi4_narrow_pack.sv:324-328`).

## What each controller sets

### Table AX.9: Instance parameters of `u_axi_plane` in granite, gabbro, pumice, diorite and andesite

| Parameter | granite | gabbro | pumice | diorite | andesite |
|---|---|---|---|---|---|
| Instance | `granite_core.sv:491-605` | `gabbro_core.sv:585-699` | `pumice_core.sv:773-858` | `diorite_core.sv:553-668` | `andesite_core.sv:565-681` |
| Storage-plane behind it | `mc_store_bank_fifo` (`granite_core.sv:618`) | `mc_store_bank_fifo` (`gabbro_core.sv:710`) | `mc_store_cam` (`pumice_core.sv:860`) | `mc_store_bank_fifo` (`diorite_core.sv:678`) | `mc_store_cam` (`andesite_core.sv:689`) |
| `AXI_ID_WIDTH` | `IW` = `AXI_ID_WIDTH`, default 8 | `IW` | `IW` | `IW`, default 8 (`:83`, `:174`) | `IW`, default 8 (`:71`, `:111`) |
| `AXI_ADDR_WIDTH` | `AW` = `AXI_ADDR_WIDTH`, default 32 | `AW` | `AW` | `AW`, default 32 | `AW`, default 32 |
| `AXI_DATA_WIDTH` | `DW` = `DRAM_BEAT_WIDTH * DFI_RATE`; 128 at the core defaults (`granite_core.sv:39-40`, `:154-155`) | `DW`; 256 at the package defaults (`gabbro_pkg.sv:35`, `:39`; `gabbro_core.sv:181-182`) | `DW`; 128 at the core defaults (`pumice_core.sv:54-55`, `:259-260`) | `DW` = 64 x 4 = 256 (`diorite_pkg.sv:45-50`; `diorite_core.sv:172`) | `DW` = `DFI_DATA_WIDTH` = 64 x 2 = 128 at the core defaults (`andesite_core.sv:80-81`, `:109`) |
| `AXI_USER_WIDTH` | `UW` = 1 (`:158`) | `UW` = 1 (`:185`) | `UW` = 1 (`:346`) | `UW` = 1 (`:176`) | `UW` = 1 (`:113`) |
| `NUM_RANKS` / `NUM_BANKS` | core parameters, defaults 1 / 8 | core parameters, defaults 1 / 8 (`gabbro_pkg.sv:31-32`) | core parameters | 1 / 16, the flat {BG, BA} (`diorite_pkg.sv:39-40`; `g_bad_geo`, `diorite_core.sv:400`) | 1 / 16, the flat {BG, BA} (`andesite_core.sv:73`, `:75`; `g_bad_geo`, `:400`) |
| `ROW_WIDTH` / `COL_WIDTH` | core parameters, defaults 14 / 10 | core parameters, defaults 15 / 10 (`gabbro_pkg.sv:33-34`) | core parameters | 15 / 10 (`diorite_pkg.sv:42-43`) | 14 / 10 (`andesite_core.sv:77-78`) |
| `BYTE_OFFSET_WIDTH` | `$clog2(DRAM_DEVICE_WIDTH / 8)`; 3 at the defaults (`:39`, `:143`) | same formula; 2 at the defaults (`gabbro_pkg.sv:40`; `gabbro_core.sv:161`) | same formula; 3 at the defaults (`:58`, `:312`) | 2: 32-bit device (`diorite_core.sv:162`) | 3: `DRAM_DEVICE_WIDTH` = 64 (`andesite_core.sv:82`, `:98`) |
| `AXI_BEATS_PER_BURST` | `BURST_WORDS`; 4 at the defaults (`:40`, `:144-148`) | `BURST_WORDS`; 1 at the defaults (`gabbro_pkg.sv:35`, `:39-41`; `gabbro_core.sv:162-166`) | `BURST_WORDS`; 4 at the defaults (`:59`, `:313-330`) | `BURST_WORDS` = 1 (`diorite_core.sv:166`) | `BURST_WORDS` = 4 (`andesite_core.sv:102`) |
| `BG_WIDTH`, `HAS_BG` | not passed: 1, 0 | not passed: 1, 0 | not passed: 1, 0 | not passed BG_WIDTH; `HAS_BG` 0, the group is folded into the bank index (`diorite_core.sv:563`) | `HAS_BG` 0, folded the same way (`andesite_core.sv:575`) |
| `NUM_ENTRIES` | `NUM_ENTRIES`, default `CFG_NUM_ENTRIES` = 8 (`granite_core.sv:43`; `granite_sched_cfg.svh:16`); 16 until 2026-12-29 (memory-controllers MC-065). The padder's window queue is then 16 deep | `NUM_ENTRIES`, default `CFG_NUM_ENTRIES` = 16 (`gabbro_core.sv:74`; `gabbro_sched_cfg.svh:16`); the second ruling of 2026-12-29 kept gabbro's pool at 16 (memory-controllers MC-065). The padder's window queue is 32 deep | `CAM_N` = `NUM_ENTRIES`, default 16 (`pumice_core.sv:62`, `:527`) | `CFG_NUM_ENTRIES` = 16 (`diorite_core.sv:96`; `diorite_sched_cfg.svh:18`, a `DRIFT` line against granite); the window queue is 32 deep, as gabbro | `CFG_NUM_ENTRIES` = 16 (`andesite_core.sv:84`; `andesite_sched_cfg.svh:16`) |
| `REC_MAX_BURSTS` | not passed: 255 | not passed: 255 | `REC_MAX_BURSTS`, default 255 (`:65`) | not passed: 255 | `REC_MAX_BURSTS` = 255 (`andesite_core.sv:87`, `:578`) |
| `RD_RET_DEPTH` | `RD_RET_DEPTH`, default 32 (`:42`) | `RD_RET_DEPTH`, default 32 (`gabbro_core.sv:75`) | `RD_RET_DEPTH`, default 32 (`:81`) | `RD_RET_DEPTH` = 32 (`diorite_core.sv:97`) | `RD_RET_DEPTH` = 32 (`andesite_core.sv:90`) |
| `RD_RETURN_RING` | 1 | 1 | 0 | 1 (`diorite_core.sv:567`) | 0 (`andesite_core.sv:580`) |
| `RD_RET_BYPASS` | `GRANITE_RD_RET_BYPASS` = 1 (`granite_pkg.sv:79`) | `GABBRO_RD_RET_BYPASS` = 1 (`gabbro_pkg.sv:84`) | not passed: 0 (no ring) | `DIORITE_RD_RET_BYPASS` = 1 (`diorite_pkg.sv:80`) | not passed: 0 (no ring) |
| `RD_RET_FALLTHRU` | `GRANITE_RD_RET_FALLTHRU` = 1 (`granite_pkg.sv:87`) | `GABBRO_RD_RET_FALLTHRU` = 1 (`gabbro_pkg.sv:85`) | not passed: 0 (no ring) | `DIORITE_RD_RET_FALLTHRU` = 1 (`diorite_pkg.sv:81`) | not passed: 0 (no ring) |
| `AGG_DEPTH` | 0 | 0 | `AGG_DEPTH`, default 0 (`:74`) | 0 | 0 |
| `NARROW_EN` | `NARROW_EN`, default 0 (`:106`) | `NARROW_EN`, default 0 (`gabbro_core.sv:124`) | 0 | `NARROW_EN`, default 0 (`diorite_core.sv:116`) | 0 (`andesite_core.sv:582`) |
| `NARROW_DEPTH`, `NARROW_AWQ_DEPTH` | not passed: `RD_RET_DEPTH + 8`, 8 | not passed: `RD_RET_DEPTH + 8`, 8 | not passed (no narrow pack) | not passed: `RD_RET_DEPTH + 8`, 8 | not passed (no narrow pack) |
| `SKID_DEPTH_R`, `SKID_DEPTH_W` | `AXI_SKID_DEPTH`, default 2 (`:86`) | `AXI_SKID_DEPTH`, default 2 (`gabbro_core.sv:104`) | not passed: 4, 4 | `AXI_SKID_DEPTH`, default 2 (`diorite_core.sv:115`) | not passed: 4, 4 |

Bare `:n` references in a column are to that controller's core file. The values a board build overrides are in each controller's own chapter.

## What the single plane does not build

The plane has no snarf (answering a read from a write still in the store), no read or write combining, and no shared address mapper; each intake has its own mapper (`mc_axi4_plane.sv:51`). granite_core and gabbro_core stop elaboration if `STORE_MERGE_EN`, `HAS_SNARF` or `SHARED_ADDR_MAP` is set (`granite_core.sv:487-489`; `gabbro_core.sv:581-583`), and pumice_core does the same for its merge and snarf parameters (`pumice_core.sv:536-541`).

The two planes this one replaced are archived, kept for the record and not built by granite, gabbro, pumice, diorite or andesite: the per-burst `mc_axi4_plane` and `mc_axi4_rec_plane` are in `common-ip/rtl/macro/archive/`, with their filelists in `common-ip/rtl/filelists/archive/`. No controller builds either since scoria and andesite moved to this plane on 2026-12-27 (MC-060; `mc_axi4_plane.sv:52-53`). Table AX.9 lists granite, gabbro, pumice, diorite and andesite; the scoria book gives its instance values in its own chapter "`mc_axi4_plane` as <controller> builds it".

## Rulings behind this plane

Decided by the Micro Architect on 2026-12-27.

### Table AX.10: Rulings of 2026-12-27 and where each one shows in the RTL

| # | Question | Decision | What it means in the RTL |
|---|---|---|---|
| | One axi4-plane | One `mc_axi4_plane` for every controller; storage-planes are `mc_store_bank_fifo` and `mc_store_cam`; the read return ring is a parameter of the axi4-plane | This module; `RD_RETURN_RING` |
| 1 | What the per-bank cap of `mc_store_bank_fifo` counts | DRAM bursts | The store expands each record into bursts at its own intake and counts bursts; the plane hands it records |
| 2 | What bounds reads in flight on granite and gabbro | The store's pool (16 entries per direction at the ruling; since 2026-12-29, memory-controllers MC-065, 8 on granite and 16 on gabbro) | The ring's depth is not the bound; `rd_alloc` is tied to the store's own admission (`common-ip/rtl/macro/mc_store_bank_fifo.sv:233`) |
| 3 | The age rule | Per burst | Unchanged in the store; nothing in the plane |
| 4 | Where a partial burst is padded | In the axi4-plane, for every storage-plane | `u_wr_pad` on writes; the window queue and R framer, or `mc_rec_rd_return`, on reads |
| 5 | Write-data storage in `mc_store_bank_fifo` | One RAM word per (slot, beat) | Unchanged in the store; the plane sends whole bursts with `wd_last_o` |

Rulings 1, 2, 3 and 5 keep `mc_store_bank_fifo` behaving as granite and gabbro built it before the single plane.

## Verification

The plane is exercised through the common-ip and controller suites. From a clean build: common-ip fub 280 passed; common-ip macro 81 passed, 1 skipped, 6 xfailed; granite top 47 passed, 5 skipped, 1 xfailed; gabbro top 39 passed; pumice top 310 passed, 4 skipped.

## Open questions

1. The module headers of `mc_rec_wr_intake.sv` (`:8-12`, `:23-27`, `:42-43`) and `mc_rec_rd_intake.sv` (`:10-11`, `:48-50`, `:64-65`) still say that the store pads, that no narrow pack sits in front, and that `NARROW_EN` must be 0. The plane now pads in `u_wr_pad` and may build the narrow pack. The comments are stale; the logic matches this chapter.
2. The comment at `mc_axi4_plane.sv:494-495` says the padder's window queue is "sized so the store's own limits bind first". The depth is `2 * NUM_ENTRIES` rounded up; whether a store can ever accept more records than that before their W beats arrive was not checked against either store.
3. The plane does not pass `WINFO_DEPTH`, `SKID_DEPTH_AW`, `SKID_DEPTH_B`, `SKID_DEPTH_AR` or `OUTST_W` to the intakes, so they take the intake defaults (4, 2, 2, 2, 8). `OUTST_W = 8` bounds `r_out` at 255 AWs owed a B; no parameter of the plane ties that to the store's capacity.
4. `wr_done_*` is commented "one per AW, AW order" at the port (`mc_axi4_plane.sv:142`). The plane itself does not need AW order to form the B; whether each store returns completions in AW order is a property of the store and is described in the store chapters.
5. The model behind Table AX.8 has not been re-run on the single plane.
