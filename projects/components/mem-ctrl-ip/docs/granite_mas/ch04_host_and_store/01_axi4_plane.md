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

# `mc_axi4_plane` as granite builds it

granite builds the family's one axi4-plane, `mc_axi4_plane`, as `u_axi_plane` in `granite_core` (`perf-efficient-ip/granite-ddr2-lpddr2/rtl/top/granite_core.sv:491-605`). The module itself, its record interface and every block inside it are described once, for all controllers, in the shared chapter [`mc_axi4_plane`: The One axi4-plane](../../shared_mas/ch_axi4_plane/01_axi4_plane.md). This chapter covers only what is particular to granite: where the instance sits, the parameter values it is given, the CSR inputs it reads, and where its observability outputs go.

### Figure 6.1: mc_axi4_plane in granite_core: the axi4-plane, the storage-plane behind it, and the DFI read return

![mc_axi4_plane in granite_core: the axi4-plane, the storage-plane behind it, and the DFI read return](../assets/graphviz/46_granite_axi4_plane_context.png)

**Source:** [46_granite_axi4_plane_context.dot](../assets/graphviz/46_granite_axi4_plane_context.dot)

Figure 6.1 reads top to bottom. The host's AXI4 port is the plane's slave port. The plane's record interface goes to the storage-plane, `mc_store_bank_fifo` (`g_fifo_store.u_fifo_store`, `granite_core.sv:618-696`). The store presents head records to the scheduler plane, the scheduler plane drives the DFI plane (`mc_dfi_2p1_plane`, `granite_core.sv:1106-1131`), and the DFI plane's read data comes back to the plane on `rd_dfi_ret_*` (`granite_core.sv:589-593`, `:1140-1142`). granite builds the ring form of the read return: the store takes a ring ticket for each read burst when it admits the burst (`rd_alloc_*`) and reports the ticket again when the burst's read command issues (`rd_iss_*`) (`granite_core.sv:561-586`).

## Parameters granite passes

| Parameter | Value | Why |
|---|---|---|
| `AXI_ID_WIDTH`, `AXI_ADDR_WIDTH` | `IW`, `AW`: the core's `AXI_ID_WIDTH` (default 8) and `AXI_ADDR_WIDTH` (default 32) | The host port |
| `AXI_DATA_WIDTH` | `DW` = `DRAM_BEAT_WIDTH * DFI_RATE`; 128 at the defaults | One AXI beat is one DFI word |
| `AXI_USER_WIDTH` | `UW` = 1 | |
| `NUM_RANKS`, `NUM_BANKS`, `ROW_WIDTH`, `COL_WIDTH` | the core's parameters; defaults 1, 8, 14, 10 (`granite_core.sv:35-38`) | The DRAM geometry for the address map |
| `BYTE_OFFSET_WIDTH` | `$clog2(DRAM_DEVICE_WIDTH / 8)`; 3 at the defaults | Address bits below one device word |
| `AXI_BEATS_PER_BURST` | `BURST_WORDS`; 4 at the defaults (`granite_core.sv:39-42`, `:145-149`) | AXI beats in one DRAM burst |
| `NUM_ENTRIES` | `NUM_ENTRIES`, default `CFG_NUM_ENTRIES` = 8 (`granite_core.sv:43`; `granite_sched_cfg.svh:16`, the scheduler settings file); 16 until 2026-12-29 (memory-controllers MC-065) | The store's pool size per direction; sizes the write padder's window queue |
| `RD_RET_DEPTH` | `RD_RET_DEPTH`, default 32 (`granite_core.sv:44`) | Ring tickets |
| `RD_RETURN_RING` | 1 | `mc_store_bank_fifo` can issue reads of one id out of AR order across banks, so the read return is the AR-order ring |
| `RD_RET_BYPASS` | `GRANITE_RD_RET_BYPASS` = 1 | A returning beat that is next in AR order skips the ring's RAM |
| `RD_RET_FALLTHRU` | `GRANITE_RD_RET_FALLTHRU` = 1 | That beat may be offered to R in its own cycle |
| `AGG_DEPTH` | 0 | No aggregation CAM: it needs the FIFO form of the read return |
| `NARROW_EN` | the core's `NARROW_EN`, default 0 (`granite_core.sv:107`) | Builds `mc_axi4_narrow_pack` when the host sends narrow bursts |
| `SKID_DEPTH_R`, `SKID_DEPTH_W` | `AXI_SKID_DEPTH`, default 2 (`granite_core.sv:88`) | R and W skid depth in the intakes |
| `REC_MAX_BURSTS`, `BG_WIDTH`, `HAS_BG`, `NARROW_DEPTH`, `NARROW_AWQ_DEPTH` | not passed: 255, 1, 0, `RD_RET_DEPTH + 8`, 8 | Module defaults |

: Table 6.1: `u_axi_plane` parameters in granite_core (`granite_core.sv:492-510`)

The two ring switches are package constants (`perf-efficient-ip/granite-ddr2-lpddr2/rtl/includes/granite_pkg.sv:79`, `:87`). granite keeps the read return ring; the reason is in the shared chapter, section "Why the ring is needed on a per-bank FIFO store".

The plane builds no read or write combining, no snarf and no shared address mapper, so granite_core stops elaboration if `STORE_MERGE_EN`, `HAS_SNARF` or `SHARED_ADDR_MAP` is set (`granite_core.sv:487-489`), and its two merge statistics outputs are tied to 0 (`:696-697`).

On the Nexys A7 board build, `granite_char_top` raises `RD_RET_DEPTH` to 64 and leaves `NARROW_EN` at 0 (`projects/fpga-systems/NexysA7/mem-ctrl-ip-ddr2/targets/granite/rtl/granite_char_top.sv:594-596`, `:615-618`).

## CSR inputs

| Plane input | CSR field | Reset | Effect |
|---|---|---|---|
| `bank_lsb_i[4:0]` | `ADDR_MAP.bank_lsb` | 10 | Position of the bank field in the word address; also the page chunk size the intakes split at |
| `hash_en_i` | `ADDR_MAP.hash_en` | 0 | 1: XOR the bank with a fold of the row and the seed |
| `hash_seed_i[7:0]` | `ADDR_MAP.hash_seed` | 0 | Seed for that XOR |


: Table 6.2: CSR inputs of `u_axi_plane` in granite

`ADDR_MAP` is at offset 0x04C (`perf-efficient-ip/granite-ddr2-lpddr2/regs/granite_csr.rdl:439`, `:446`, `:453`, `:457`). The top level wires the three fields to granite_core (`perf-efficient-ip/granite-ddr2-lpddr2/rtl/top/granite_top_geared.sv:590-592`), and granite_core passes them to the plane (`granite_core.sv:514-516`). The register text asks software to keep `log2(DRAM_BL) <= bank_lsb <= COL_WIDTH`; the RTL clamps only the upper bound (`granite_csr.rdl:415`). The aggregation inputs `agg_enable_i`, `agg_age_i`, `agg_bypass_thresh_i`, `agg_idle_i` and the two live-record inputs are tied to 0, because `AGG_DEPTH` is 0 (`granite_core.sv:587-588`, `:598-601`).

## Observability outputs

| Plane output | Wired to | Meaning |
|---|---|---|
| `ev_ring_full_o` | `w_ev_ring_full`, to `u_ocelus_plane.ev_ring_full_i` (`granite_core.sv:594`, `:1314`) | No read return entry is free |
| `dbg_aw_slverr_o` | `w_ev_aw_ragged`, to `u_ocelus_plane.ev_aw_ragged_i` (`granite_core.sv:595`, `:1300`) | An AW was answered SLVERR (FIXED or WRAP). The net and the ocelus port keep the older name "ragged" |
| `dbg_ar_slverr_o` | not connected (`granite_core.sv:596`) | An AR was answered SLVERR |
| `dbg_ret_orphan_o` | `w_ev_ret_orphan`, to `u_ocelus_plane.ev_ret_orphan_i` (`granite_core.sv:597`, `:1302`) | A DFI read beat arrived with no burst owed |
| `busy_o` | not connected | |
| `agg_wr_merge_o`, `agg_rd_merge_o` | not connected (`granite_core.sv:602-603`) | Always 0 at `AGG_DEPTH = 0` |


: Table 6.3: Observability outputs of `u_axi_plane` in granite

The store, not the plane, reports that it is full: `mc_store_bank_fifo` drives `w_ev_aw_stall` and `w_ev_ar_stall` to the ocelus inputs `ev_store_wr_full_i` and `ev_store_rd_full_i` (`granite_core.sv:663-664`, `:1312-1313`).

## Verification

From a clean build: granite top 47 passed, 5 skipped, 1 xfailed. The plane's own blocks are covered by the common-ip suites: fub 280 passed; macro 81 passed, 1 skipped, 6 xfailed.

## Open questions

1. `granite_char_top.sv:594-596` has a `GRANITE_RESEARCH_CFG` branch that sets `STORE_MERGE_EN = 1` together with `NARROW_EN = 1`. With the single plane, `STORE_MERGE_EN = 1` is an elaboration error (`granite_core.sv:487-489`), so that configuration no longer elaborates.
2. `dbg_ar_slverr_o` is not connected, so a FIXED or WRAP AR raises no event; a FIXED or WRAP AW does.
