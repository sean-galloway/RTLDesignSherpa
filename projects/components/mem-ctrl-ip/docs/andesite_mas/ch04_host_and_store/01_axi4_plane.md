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
(`research-ip/andesite-ddr4-lpddr4/rtl/top/andesite_core.sv:468-586`). The
module itself, its record interface and every block inside it are described
once, for all controllers, in the shared chapter that follows this one,
"`mc_axi4_plane`: The One axi4-plane". This chapter says only what andesite
passes to it and what andesite leaves unconnected.

### Figure 5.1: mc_axi4_plane in andesite_core: one axi4-plane, the CAM store, and the DFI read return into the return FIFO

![mc_axi4_plane in andesite_core: one axi4-plane, the CAM store, and the DFI read return into the return FIFO](../assets/graphviz/47_andesite_axi4_plane_context.png)

**Source:** [47_andesite_axi4_plane_context.dot](../assets/graphviz/47_andesite_axi4_plane_context.dot)

Figure 5.1 reads top to bottom. The host's AXI4 port is the plane's slave
port. The plane's record interface goes to the storage-plane,
`mc_store_cam` (`u_store`, `andesite_core.sv:594-698`). The store presents
head records to the scheduler plane; the scheduler plane drives the DFI
plane; the DFI plane returns the read beats, in issue order, to the plane's
return FIFO (`rd_dfi_ret_*`, `:569-573`).

## Parameters andesite passes

| Parameter | Value | Why |
|---|---|---|
| `AXI_ID_WIDTH`, `AXI_ADDR_WIDTH` | `IW`, `AW`: the core's `AXI_ID_WIDTH` and `AXI_ADDR_WIDTH` (`:469-470`) | The host port |
| `AXI_DATA_WIDTH` | `DW` = `DRAM_BEAT_WIDTH * DFI_RATE`; 128 at the defaults (`:471`) | One AXI beat is one DFI word |
| `AXI_USER_WIDTH` | `UW` = 1 (`:472`) | |
| `NUM_RANKS`, `NUM_BANKS`, `ROW_WIDTH`, `COL_WIDTH` | the core's parameters (`:473-476`) | The DRAM geometry for the address map |
| `BYTE_OFFSET_WIDTH` | `$clog2(DRAM_DEVICE_WIDTH / 8)`; 3 at the defaults (`:477`) | Address bits below one device word |
| `BG_WIDTH` | 2 (`:479`) | The width of the bank-group field in the address map |
| `HAS_BG` | 1 (`:480`) | The address mapper carves a bank-group field out of the address. See "The bank-group field" below |
| `AXI_BEATS_PER_BURST` | `BURST_WORDS`; 4 at the defaults (`:481`) | AXI beats in one DRAM burst |
| `NUM_ENTRIES` | the core's `NUM_ENTRIES`, default 16 from `andesite_sched_cfg.svh` (8 until 2026-12-28) (`:482`) | The store's records per direction; sizes the write padder's window queue |
| `REC_MAX_BURSTS` | the core's `REC_MAX_BURSTS`, default 255 (`:483`) | The longest record, in DRAM bursts |
| `RD_RET_DEPTH` | the core's `RD_RET_DEPTH`, default 32 (`:484`) | Return FIFO entries, one per DRAM burst |
| `RD_RETURN_RING` | 0 (`:485`) | `mc_store_cam` issues the reads of one id in AR order, so the read return is the issue-order FIFO |
| `AGG_DEPTH` | 0 (`:486`) | No aggregation CAM |
| `NARROW_EN` | 0 (`:487`) | No narrow pack: the host port takes full-width beats |

: Table 5.1: `u_axi_plane` parameters in andesite_core (`andesite_core.sv:469-487`)

Parameters the instance does not name take the module defaults given in
the shared chapter, section "Parameters".

With `RD_RETURN_RING` 0, R beats of different ids can interleave in issue
order; beats of one id stay in AR order. A partial DRAM burst is padded in
the axi4-plane, not in the store (shared chapter, sections "The write
padder, `u_wr_pad`" and "The read return with `RD_RETURN_RING = 0`").

## Ports andesite ties off or leaves open

| Port | Connection | Why |
|---|---|---|
| `rd_alloc_ticket_o`, `rd_iss_ready_o` | open (`:562`, `:564`) | Ring form only |
| `rd_iss_valid_i`, `rd_iss_ticket_i` | 0 (`:563`, `:565`) | Ring form only |
| `agg_enable_i`, `agg_age_i`, `agg_bypass_thresh_i`, `agg_idle_i` | 0 (`:580-583`) | No aggregation CAM |
| `agg_wr_merge_o`, `agg_rd_merge_o` | open (`:584-585`) | No aggregation CAM |
| `ev_ring_full_o`, `dbg_aw_slverr_o`, `dbg_ar_slverr_o`, `dbg_ret_orphan_o`, `busy_o` | open (`:574-578`) | andesite has no counter block and no CSR block to carry them |

: Table 5.2: Tied-off and open ports of `u_axi_plane`

## The address map inputs

`bank_lsb_i`, `hash_en_i` and `hash_seed_i` are ports of the core
(`andesite_core.sv:147-149`) passed to the plane. Their meaning is in the
shared chapter, section "The page split and the address mapper".

## The bank-group field

With `HAS_BG` 1 the address mapper (`common-ip/rtl/fub/mc_addr_mapper.sv`)
places a bank-group field of `BG_WIDTH` bits directly above the bank field
of the address (`:22-27`, `:135`) and outputs it as `bg_o` (`:171`).
Neither intake connects that output: `mc_rec_wr_intake.sv:347` and
`mc_rec_rd_intake.sv:345` leave `.bg_o ()` open. A record carries rank,
bank, row and column, and no bank group.

So with andesite's values the two address bits of the bank-group field do
not reach the DRAM address. Two host addresses that differ only in those
two bits map to the same rank, bank, row and column. The bank group that
andesite drives on `dfi_bg_o` is taken from the upper bits of the 3-bit
bank instead (the scheduler plane chapter, section "The bank-group
stand-in"), and `dfi_bank_o` carries all 3 bank bits. This is listed in the
last chapter.

## Open questions

- The bank-group field of the address map is dropped; see above and the
  last chapter.
- The shared chapter's table "What each controller sets" lists the DDR2
  and DDR3 controllers. andesite's column is Table 5.1 of this chapter.
