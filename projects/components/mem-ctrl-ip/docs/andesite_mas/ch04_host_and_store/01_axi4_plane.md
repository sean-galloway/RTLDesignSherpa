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


# `mc_axi4_plane` as andesite builds it

andesite builds the family's one axi4-plane, `mc_axi4_plane`, as
`u_axi_plane` in `andesite_core`
(`research-ip/andesite-ddr4-lpddr4/rtl/top/andesite_core.sv:565-681`). The
module itself, its record interface and every block inside it are described
once, for all controllers, in the shared chapter that follows this one,
"`mc_axi4_plane`: The One axi4-plane". This chapter says only what andesite
passes to it and what andesite leaves unconnected.

### Figure 5.1: mc_axi4_plane in andesite_core: one axi4-plane, the CAM store, and the DFI read return into the return FIFO

![mc_axi4_plane in andesite_core: one axi4-plane, the CAM store, and the DFI read return into the return FIFO](../assets/graphviz/47_andesite_axi4_plane_context.png)

**Source:** [47_andesite_axi4_plane_context.dot](../assets/graphviz/47_andesite_axi4_plane_context.dot)

Figure 5.1 reads top to bottom. The host's AXI4 port is the plane's slave
port. The plane's record interface goes to the storage-plane,
`mc_store_cam` (`u_store`, `andesite_core.sv:689-793`). The store presents
head records to the scheduler plane; the scheduler plane drives the DFI
plane; the DFI plane returns the read beats, in issue order, to the plane's
return FIFO (`rd_dfi_ret_*`, `:664-668`).

## Parameters andesite passes

| Parameter | Value | Why |
|---|---|---|
| `AXI_ID_WIDTH`, `AXI_ADDR_WIDTH` | `IW`, `AW`: the core's `AXI_ID_WIDTH` and `AXI_ADDR_WIDTH` (`:566-567`) | The host port |
| `AXI_DATA_WIDTH` | `DW` = `DRAM_BEAT_WIDTH * DFI_RATE`; 128 at the defaults (`:568`) | One AXI beat is one DFI word |
| `AXI_USER_WIDTH` | `UW` = 1 (`:569`) | |
| `NUM_RANKS`, `NUM_BANKS`, `ROW_WIDTH`, `COL_WIDTH` | the core's parameters; `NUM_BANKS` is 16, the flat `{BG, BA}` (`:570-573`) | The DRAM geometry for the address map |
| `BYTE_OFFSET_WIDTH` | `$clog2(DRAM_DEVICE_WIDTH / 8)`; 3 at the defaults (`:574`) | Address bits below one device word |
| `HAS_BG` | 0 (`:575`) | The address mapper maps 4 bank bits, the flat `{BG, BA}`, and carves no separate bank-group field. See "The bank-group field" below |
| `AXI_BEATS_PER_BURST` | `BURST_WORDS`; 4 at the defaults (`:576`) | AXI beats in one DRAM burst |
| `NUM_ENTRIES` | the core's `NUM_ENTRIES`, default 16 from `andesite_sched_cfg.svh` (`:577`) | The store's records per direction; sizes the write padder's window queue |
| `REC_MAX_BURSTS` | the core's `REC_MAX_BURSTS`, default 255 (`:578`) | The longest record, in DRAM bursts |
| `RD_RET_DEPTH` | the core's `RD_RET_DEPTH`, default 32 (`:579`) | Return FIFO entries, one per DRAM burst |
| `RD_RETURN_RING` | 0 (`:580`) | `mc_store_cam` issues the reads of one id in AR order, so the read return is the issue-order FIFO |
| `AGG_DEPTH` | 0 (`:581`) | No aggregation CAM |
| `NARROW_EN` | 0 (`:582`) | No narrow pack: the host port takes full-width beats |

: Table 5.1: `u_axi_plane` parameters in andesite_core (`andesite_core.sv:566-582`)

Parameters the instance does not name take the module defaults given in
the shared chapter, section "Parameters".

With `RD_RETURN_RING` 0, R beats of different ids can interleave in issue
order; beats of one id stay in AR order. A partial DRAM burst is padded in
the axi4-plane, not in the store (shared chapter, sections "The write
padder, `u_wr_pad`" and "The read return with `RD_RETURN_RING = 0`").

## Ports andesite ties off or leaves open

| Port | Connection | Why |
|---|---|---|
| `rd_alloc_ticket_o`, `rd_iss_ready_o` | open (`:657`, `:659`) | Ring form only |
| `rd_iss_valid_i`, `rd_iss_ticket_i` | 0 (`:658`, `:660`) | Ring form only |
| `agg_enable_i`, `agg_age_i`, `agg_bypass_thresh_i`, `agg_idle_i` | 0 (`:675-678`) | No aggregation CAM |
| `agg_wr_merge_o`, `agg_rd_merge_o` | open (`:679-680`) | No aggregation CAM |
| `ev_ring_full_o`, `dbg_aw_slverr_o`, `dbg_ar_slverr_o`, `dbg_ret_orphan_o`, `busy_o` | open (`:669-673`) | the core has no output port for them and the register block has no register for them |

: Table 5.2: Tied-off and open ports of `u_axi_plane`

## The address map inputs

`bank_lsb_i`, `hash_en_i` and `hash_seed_i` are ports of the core
(`andesite_core.sv:215-217`) passed to the plane. Their meaning is in the
shared chapter, section "The page split and the address mapper".

## The bank-group field

andesite passes `HAS_BG` 0 and sets no `BG_WIDTH` (`andesite_core.sv:575`).
The address mapper (`common-ip/rtl/fub/mc_addr_mapper.sv`) therefore maps
`log2(NUM_BANKS)` = 4 bank bits, which are the flat `{BG[1:0], BA[1:0]}`,
and carves no separate bank-group field. Until BUG-026 (closed 2026-12-29)
andesite passed `HAS_BG` 1 and `BG_WIDTH` 2: the mapper then placed a
bank-group field above the bank field, both record intakes left its `bg_o`
open (`mc_rec_wr_intake.sv:347`, `mc_rec_rd_intake.sv:345`), and two host
addresses that differ only in those two bits reached the same rank, bank,
row and column.

Now every one of the four bank bits reaches the record. The scheduler plane's
bank-group stand-in takes the group from the upper two bits of the bank
(the scheduler plane chapter, section "The bank-group stand-in"), `dfi_bank_o`
carries all 4 bank bits, and a PHY takes BA from `dfi_bank_o[1:0]`. What stays
open is the timing consequence (ISSUE-030, last chapter): every pair of
column commands and ACTs is spaced at the same-group value.

## Open questions

- The spacing consequence of the flat bank index (ISSUE-030); see the last
  chapter.
- The shared chapter's table "What each controller sets" is where other
  controllers' values are; andesite's column is Table 5.1 of this chapter.
