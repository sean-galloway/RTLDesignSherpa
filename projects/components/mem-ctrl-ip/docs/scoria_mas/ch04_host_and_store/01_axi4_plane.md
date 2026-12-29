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


# `mc_axi4_plane` as scoria builds it

scoria builds the family's one axi4-plane, `mc_axi4_plane`, as
`u_axi_plane` in `scoria_core`
(`research-ip/scoria-ddr3-lpddr3/rtl/top/scoria_core.sv:712-797`). The
module itself, its record interface and every block inside it are described
once, for all controllers, in the shared chapter that follows this one,
"`mc_axi4_plane`: The One axi4-plane". This chapter says only what scoria
passes to it and what scoria leaves unconnected.

### Figure 6.1: mc_axi4_plane in scoria_core: one axi4-plane, the CAM store, and the DFI read return into the return FIFO

![mc_axi4_plane in scoria_core: one axi4-plane, the CAM store, and the DFI read return into the return FIFO](../assets/graphviz/47_scoria_axi4_plane_context.png)

**Source:** [47_scoria_axi4_plane_context.dot](../assets/graphviz/47_scoria_axi4_plane_context.dot)

Figure 6.1 reads top to bottom. The host's AXI4 port is the plane's slave
port. The plane's record interface goes to the storage-plane,
`mc_store_cam` (`u_store`, `:799-901`). The store presents head records to
the scheduler plane; the scheduler plane drives the DFI plane; the DFI plane
returns the read beats, in issue order, to the plane's return FIFO
(`rd_dfi_ret_*`, `:752-756`).

## Parameters scoria passes

The parameter list is at `:713-727`.

| Parameter | Value | Why |
|---|---|---|
| `AXI_DATA_WIDTH` | `DW` = `DRAM_BEAT_WIDTH * DFI_RATE` | one AXI beat is one DFI word |
| DRAM geometry | the core's `NUM_RANKS`, `NUM_BANKS`, `ROW_WIDTH`, `COL_WIDTH` | the address map |
| `NUM_ENTRIES` | the core's `NUM_ENTRIES` (`CAM_N`), default 16 from `CFG_NUM_ENTRIES` in `scoria_sched_cfg.svh` (8 until 2026-12-28; the board point passes 16) (`:756`) | the store's records per direction |
| `REC_MAX_BURSTS` | the core's `REC_MAX_BURSTS`, 255 (`:724`) | the longest record, in DRAM bursts |
| `RD_RET_DEPTH` | the core's `RD_RET_DEPTH`, 32 (`:725`) | return FIFO entries, one per DRAM burst |
| `RD_RETURN_RING` | 0 (`:726`) | scoria builds the issue-order return FIFO. See the shared section "The read return with `RD_RETURN_RING = 0`" |
| `NARROW_EN` | 0 (`:727`) | no narrow-transfer support; 1 stops elaboration (`:512-514`) |
| `AGG_DEPTH` | not named: the module default, 0 (`common-ip/rtl/macro/mc_axi4_plane.sv:79`) | no aggregation CAM |
| `BG_WIDTH`, `HAS_BG` | not named: the module defaults, 1 and 0 (`mc_axi4_plane.sv:70-71`) | DDR3 has no bank groups |

: Table 6.1: mc_axi4_plane parameters in scoria_core

## Connections particular to scoria

| Port | Connection | Line |
|---|---|---|
| `bank_lsb_i`, hash enable, hash seed | the `ADDR_MAP` CSR fields | `:749-751` |
| `rd_dfi_ret_*` | the DFI plane's read return | `:752-756` |
| `ev_ring_full_o` | `w_ev_ring_full`, to the stall counters and the Ocelus plane. With the return FIFO this means "no free return FIFO entry" (`mc_axi4_plane.sv:711`) | `:751` |
| `dbg_aw_slverr_o` | `w_ev_aw_ragged`: an AW was answered SLVERR | `:758` |
| `dbg_ar_slverr_o` | open | `:759` |
| `dbg_ret_orphan_o` | to the Ocelus plane | `:760` |
| aggregation inputs | 0; aggregation outputs open | `:762-767` |
| record interface | to `u_store`, see "The Core" | `:768-789` |
| `rd_alloc_ticket_o`, `rd_iss_*` | open and 0: ring only | `:790-793` |
| `agg_wr_live_i`, `agg_rd_live_i` | the store's live counts | `:794-795` |
| `busy_o` | open | `:796` |

: Table 6.2: mc_axi4_plane connections in scoria_core

## What the host sees

- **Burst types.** The plane answers an AW it cannot serve with SLVERR; the
  shared chapter states which burst types those are.
- **Full-width beats only.** `NARROW_EN` is 0.
- **R order.** Read beats return in issue order. The store keeps the bursts
  of one AXI id in AR order, so R is in AR order within an id and may
  interleave across ids.
- **B.** One B per AW, released by the store's `wr_done` (shared section
  "The B path").

## Open questions

- The shared chapter's table "What each controller sets" does not list
  scoria, and one sentence there still describes scoria's move onto this
  plane as future work. The values are in Table 6.1.
