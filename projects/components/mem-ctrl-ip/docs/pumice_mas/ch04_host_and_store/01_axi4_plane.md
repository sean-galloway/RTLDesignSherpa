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


# `mc_axi4_plane` as pumice builds it

pumice builds the family's one axi4-plane, `mc_axi4_plane`, as `u_axi_plane` in `pumice_core` (`research-ip/pumice-ddr2-lpddr2/rtl/top/pumice_core.sv:773-858`). The module itself, its record interface and every block inside it are described once, for all controllers, in the shared chapter [`mc_axi4_plane`: The One axi4-plane](../../shared_mas/ch_axi4_plane/01_axi4_plane.md). This chapter covers only what is particular to pumice: where the instance sits, the parameter values it is given, the CSR inputs it reads, and where its observability outputs go.

### Figure 6.1: mc_axi4_plane in pumice_core: the axi4-plane, the storage-plane behind it, and the DFI read return

![mc_axi4_plane in pumice_core: the axi4-plane, the storage-plane behind it, and the DFI read return](../assets/graphviz/47_pumice_axi4_plane_context.png)

**Source:** [47_pumice_axi4_plane_context.dot](../assets/graphviz/47_pumice_axi4_plane_context.dot)

Figure 6.1 reads top to bottom. The host's AXI4 port is the plane's slave port. The plane's record interface goes to the storage-plane, `mc_store_cam` (`u_store`, `pumice_core.sv:860-881`). The store presents head records to the scheduler plane, the scheduler plane drives the DFI plane (`mc_dfi_2p1_plane`, `pumice_core.sv:1409-1440`), and the DFI plane's read data comes back to the plane on `rd_dfi_ret_*` (`pumice_core.sv:814-818`, `:1449`). pumice builds the FIFO form of the read return: the store takes a return entry for each read burst when the burst's read command issues (`rd_alloc_*`); `rd_alloc_ticket_o` is left open and `rd_iss_valid_i` is tied to 0 (`pumice_core.sv:829-854`).

## Parameters pumice passes

| Parameter | Value | Why |
|---|---|---|
| `AXI_ID_WIDTH`, `AXI_ADDR_WIDTH` | `IW`, `AW`: the core's `AXI_ID_WIDTH` and `AXI_ADDR_WIDTH` | The host port |
| `AXI_DATA_WIDTH` | `DW` = `DRAM_BEAT_WIDTH * DFI_RATE`; 128 at the defaults (`pumice_core.sv:54-55`, `:259-260`) | One AXI beat is one DFI word |
| `AXI_USER_WIDTH` | `UW` = 1 (`:264`) | |
| `NUM_RANKS`, `NUM_BANKS`, `ROW_WIDTH`, `COL_WIDTH` | the core's parameters | The DRAM geometry for the address map |
| `BYTE_OFFSET_WIDTH` | `$clog2(DRAM_DEVICE_WIDTH / 8)`; 3 at the defaults (`:60`, `:230`) | Address bits below one device word |
| `AXI_BEATS_PER_BURST` | `BURST_WORDS`; 4 at the defaults (`:61`, `:231-248`) | AXI beats in one DRAM burst |
| `NUM_ENTRIES` | `CAM_N` = `NUM_ENTRIES`, default 16 (`:62`, `:527`) | The CAM's records per direction; sizes the write padder's window queue and the aggregation backlog compare |
| `REC_MAX_BURSTS` | the core's `REC_MAX_BURSTS`, default 255 (`:67`) | The longest record, in DRAM bursts |
| `RD_RET_DEPTH` | `RD_RET_DEPTH`, default 32 (`:83`) | Return FIFO entries, one per DRAM burst |
| `RD_RETURN_RING` | 0 | `mc_store_cam` issues the reads of one id in AR order, so the read return is the issue-order FIFO `mc_rec_rd_return` |
| `AGG_DEPTH` | the core's `AGG_DEPTH`, default 0 (`:76`) | Aggregation CAM entries per direction; 0 builds none |
| `NARROW_EN` | 0 | The narrow pack needs the ring form; pumice_core also refuses `NARROW_EN = 1` (`:542-544`) |
| `RD_RET_BYPASS`, `RD_RET_FALLTHRU` | not passed: 0, 0 | Ring switches; no ring is built |
| `SKID_DEPTH_R`, `SKID_DEPTH_W` | not passed: 4, 4 | Module defaults |
| `BG_WIDTH`, `HAS_BG`, `NARROW_DEPTH`, `NARROW_AWQ_DEPTH` | not passed | Module defaults |

: Table 6.1: `u_axi_plane` parameters in pumice_core (`pumice_core.sv:774-789`)

With `RD_RETURN_RING = 0`, R beats of different ids can interleave in issue order; beats of one id stay in AR order. pumice_core checks its own parameters before the instance and stops elaboration on read or write merge, snarf, `NARROW_EN`, or a return configuration other than the issue-order FIFO (`pumice_core.sv:529-548`).

A partial DRAM burst is padded in the axi4-plane, not in the store: `u_wr_pad` adds the zero-strobe beats and `mc_rec_rd_return` drops the read beats outside each burst's window (shared chapter, sections "The write padder" and "The read return with `RD_RETURN_RING = 0`").

On the Nexys A7 board build, `ddr2_char_top` raises `RD_RET_DEPTH` to 64 and leaves `AGG_DEPTH` at 0 unless `PUMICE_AGG_DEPTH` is defined (`projects/fpga-systems/NexysA7/mem-ctrl-ip-ddr2/build-perf/rtl/ddr2_char_top.sv:319-327`).

## CSR inputs

| Plane input | CSR field | Reset | Effect |
|---|---|---|---|
| `bank_lsb_i[4:0]` | `ADDR_MAP.bank_lsb` | 10 | Position of the bank field in the word address; also the page chunk size the intakes split at |
| `hash_en_i` | `ADDR_MAP.hash_en` | 0 | 1: XOR the bank with a fold of the row and the seed |
| `hash_seed_i[7:0]` | `ADDR_MAP.hash_seed` | 0 | Seed for that XOR |
| `agg_enable_i` | `AGG.enable` | 1 | 1: gather sub-burst accesses. Read only when `AGG_DEPTH > 0` |
| `agg_age_i[5:0]` | `AGG.age` | 16 | Cycles an entry may wait for more members |
| `agg_bypass_thresh_i[4:0]` | `AGG.bypass_thresh` | 0 | An entry waits only while more than this many records of its direction are live in the store |
| `agg_idle_i[3:0]` | `AGG.idle` | 2 | An entry leaves after this many cycles with no request on its channel |


: Table 6.2: CSR inputs of `u_axi_plane` in pumice

`ADDR_MAP` is at offset 0x04C (`research-ip/pumice-ddr2-lpddr2/rtl/macro/pumice_csr.rdl:459`, `:466`, `:473`, `:477`). The top level wires the three fields to pumice_core (`research-ip/pumice-ddr2-lpddr2/rtl/top/pumice_top.sv:538-540`), and pumice_core passes them to the plane (`pumice_core.sv:811-813`). `AGG` is at offset 0x07C (`pumice_csr.rdl:1260-1270`); the top level wires its fields at `pumice_top.sv:520-523` and pumice_core passes them at `pumice_core.sv:823-826`. The reset values are from `pumice_csr.rdl:1265-1268`. The store's live-record counts `w_wr_live` and `w_rd_live` drive `agg_wr_live_i` and `agg_rd_live_i` (`pumice_core.sv:855-856`).

## Observability outputs

| Plane output | Wired to | Meaning |
|---|---|---|
| `ev_ring_full_o` | `w_ev_ring_full`, to `u_ocelus_plane.ev_ring_full_i` (`pumice_core.sv:819`, `:1613`) | No read return entry is free |
| `dbg_aw_slverr_o` | `w_ev_aw_ragged`, to `u_ocelus_plane.ev_aw_ragged_i` (`pumice_core.sv:820`, `:1599`) | An AW was answered SLVERR (FIXED or WRAP). The net and the ocelus port keep the older name "ragged" |
| `dbg_ar_slverr_o` | not connected (`pumice_core.sv:821`) | An AR was answered SLVERR |
| `dbg_ret_orphan_o` | `w_ev_ret_orphan`, to `u_ocelus_plane.ev_ret_orphan_i` (`pumice_core.sv:822`, `:1601`) | A DFI read beat arrived with no burst owed |
| `busy_o` | not connected | |
| `agg_wr_merge_o`, `agg_rd_merge_o` | `w_agg_wr_merge`, `w_agg_rd_merge` (`pumice_core.sv:827-828`) | One pulse per access that joins an aggregation entry. With `AGG_DEPTH > 0` they are counted into `stat_merge_o` and `stat_rd_merge_o`; otherwise those are 0 (`:736-753`) |


: Table 6.3: Observability outputs of `u_axi_plane` in pumice

With the FIFO form, `ev_ring_full_o` means the return FIFO has no free entry.

## Verification

From a clean build: pumice top 310 passed, 4 skipped. The plane's own blocks are covered by the common-ip suites: fub 280 passed; macro 81 passed, 1 skipped, 6 xfailed.

## Open questions

1. The `NARROW_EN` error text in `pumice_core.sv` (`:542-544`) refers to the record store; the limit is the axi4-plane's (the narrow pack needs the read return ring).
2. `dbg_ar_slverr_o` is not connected (`pumice_core.sv:821`), so a FIXED or WRAP AR raises no event; a FIXED or WRAP AW does.
