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

# `mc_axi4_plane` as gabbro builds it

This chapter names every block inside gabbro's host AXI4 plane, down to the leaf modules, with the value gabbro gives each parameter and whether gabbro builds the block at all. Everything is read from commit 2d1b29b3e with the uncommitted gabbro pool-age port applied (the documented tree, [Document information](../ch00_front_matter/00_document_info.md)). Paths are relative to `projects/components/mem-ctrl-ip/` unless they start with `rtl/` or `projects/`, in which case they are relative to the repository root. `gabbro_core.sv` is `perf-efficient-ip/gabbro-ddr3-lpddr3/rtl/top/gabbro_core.sv`, `gabbro_top_geared.sv` is beside it, and `gabbro_pkg.sv` is `perf-efficient-ip/gabbro-ddr3-lpddr3/rtl/includes/gabbro_pkg.sv`. Instance paths are relative to `gabbro_core` (instance `u_core` in `gabbro_top_geared`, `gabbro_top_geared.sv:656`).

The plane is the same RTL granite builds, with the same knob values; gabbro's geometry differs (a 256-bit DFI word, 15 row bits). The common MAS owns the plane's internals: [ch02, `mc_axi4_plane`](../../../common-ip/docs/common_mas/ch02_axi4_plane/01_mc_axi4_plane.md) (sections "Child-instance map", "Burst chop, split, and final coalescing", "Read return ring: ordering contract") and [ch03, section "`mc_addr_mapper`"](../../../common-ip/docs/common_mas/ch03_storage_plane/01_mc_storage_plane.md). This chapter says what gabbro builds of it.

## Purpose in gabbro

`u_axi_plane` is gabbro's AXI4 slave. It takes the host AXI4 port at the core width, cuts every host burst into sub-commands of exactly one DRAM burst each, decodes each sub-command's address into {bank, row, column}, and pushes the write and read descriptors to the store (`gabbro_core.sv:578-710`). It passes the write data to the store beat by beat and turns the store's write-done notifications into one B per host burst (`common-ip/rtl/macro/mc_axi4_plane.sv:482-487`, `common-ip/rtl/fub/mc_wr_intake.sv:449-479`).

On the read side it holds every read in flight: each admitted read takes a ticket in the read return ring, the DFI read data lands in the ticket's slot, and R leaves in AR order (`common-ip/rtl/fub/mc_rd_return_ring.sv:8-26`). The ring, not the store, bounds the reads in flight; a store read slot is free again the cycle its column issues (`common-ip/rtl/fub/mc_bank_fifo_store.sv:1064`).

gabbro_core's defaults build the lean form of the plane: no snarf path, no intake data FIFOs, 2-deep R and W skids, one address mapper per intake, and no narrow-transfer pack (`gabbro_core.sv:94-98`, `:118`). The Genesys2 rig turns the narrow pack on (section "The host edge").

## Geometry that sets the plane's widths

The plane's widths come from gabbro_core's derived parameters. The plane is DFI-word granular: one AXI beat at the core width is one DFI word, so gabbro passes the AXI data width as the plane's `DRAM_BEAT_WIDTH` (`gabbro_core.sv:581`, `:583`; `mc_axi4_plane.sv:29-35`).

| Quantity | gabbro_core expression | Value (gabbro_core default = the Genesys2 board) |
|---|---|---|
| `DRAM_BEAT_WIDTH` / `DRAM_DEVICE_WIDTH` | parameters (`gabbro_core.sv:67-68`; `gabbro_pkg.sv:39-40`) | 64 / 32 |
| `DFI_RATE` | parameter (`gabbro_core.sv:66`; `gabbro_pkg.sv:35`) | 4 |
| `DRAM_BL` | parameter (`gabbro_core.sv:69`; `gabbro_pkg.sv:41`) | 8 |
| `DW` (AXI data width at the core) | `DRAM_BEAT_WIDTH * DFI_RATE` (`gabbro_core.sv:175-176`) | 256 |
| `BL_SHIFT` | `$clog2(DRAM_BEAT_WIDTH / DRAM_DEVICE_WIDTH)` (`gabbro_core.sv:156-157`) | 1 |
| `BL_PUMICE` (burst length in DFI-phase beats) | `DRAM_BL >> BL_SHIFT` (`gabbro_core.sv:158`) | 4 |
| `BURST_WORDS` (AXI beats per DRAM burst) | `BL_PUMICE / DFI_RATE` (`gabbro_core.sv:160`) | 1 |
| `BYTE_OFFSET_WIDTH` | `$clog2(DRAM_DEVICE_WIDTH / 8)` (`gabbro_core.sv:155`) | 2 |
| `NUM_BANKS` / `ROW_WIDTH` / `COL_WIDTH` | parameters (`gabbro_core.sv:63-65`; `gabbro_pkg.sv:32-34`) | 8 / 15 / 10 |
| `NUM_ENTRIES` | `GABBRO_SEAM_N` (`gabbro_core.sv:70`; `gabbro_pkg.sv:59`) | 16 |
| `RD_RET_DEPTH` | parameter (`gabbro_core.sv:71`) | 32 |

: Table 6.1: The geometry gabbro hands the AXI4 plane

gabbro_core's defaults are the board geometry (`gabbro_pkg.sv:26-41`), and the Genesys2 rig passes the same package values down and overrides none of the sizes above (`projects/fpga-systems/Genesys2/mem-ctrl-ip/gabbro/rtl/gabbro_char_macro.sv:668-687`); chapter 16 owns the rig knobs. One DFI word is one BL8 burst (`gabbro_pkg.sv:36-38`), so `BURST_WORDS` is 1: one AXI beat at the core width is one DRAM burst, the write splitter builds no lead-pad queue and the read intake carries no skip count.

## Instance parameters

`u_axi_plane` is instantiated at `gabbro_core.sv:578-607`. Every parameter gabbro passes:

| Parameter | gabbro value | gabbro_core line | Meaning in the plane |
|---|---|---|---|
| `AXI_ID_WIDTH` | `IW` = `AXI_ID_WIDTH` = 8 | `:579` | AXI ID width (`mc_axi4_plane.sv:25`) |
| `AXI_ADDR_WIDTH` | `AW` = 32 | `:580` | AXI address width |
| `AXI_DATA_WIDTH` | `DW` = 256 | `:581` | Core-side AXI data width |
| `AXI_USER_WIDTH` | `UW`; 1 in gabbro_core (`:180`), 8 from `gabbro_top_geared` (`gabbro_top_geared.sv:49`, `:659`) | `:582` | User width. The intakes drive BUSER and RUSER to 0 (`mc_wr_intake.sv:477`, `mc_rd_intake.sv:655`) |
| `DRAM_BEAT_WIDTH` | `DW` | `:583` | Only sizes the localparam `DRAM_BURST_BYTES`, which nothing reads (`mc_axi4_plane.sv:93`) |
| `NUM_RANKS` | 1 | `:584` | Rank count; the rank field is decoded and dropped (`mc_axi4_plane.sv:490`, `:572`) |
| `NUM_BANKS` | 8 | `:585` | Bank count; bank field width `BKW` = 3 |
| `ROW_WIDTH` | 15 | `:586` | Row field width |
| `COL_WIDTH` | 10 | `:587` | Column field width |
| `BYTE_OFFSET_WIDTH` | 2 | `:588` | Address bits below a device word, stripped by the mapper (`common-ip/rtl/fub/mc_addr_mapper.sv:96-97`) |
| `AXI_BEATS_PER_BURST` | `BURST_WORDS` = 1 | `:589` | AXI beats in one DRAM burst: the chop size |
| `NUM_ENTRIES` | 16 | `:590` | Not read by the plane: only the unused localparam `PTRW` derives from it (`mc_axi4_plane.sv:90`) |
| `N_SRAM_SLOTS` | 16 | `:591` | Not read by the plane |
| `RD_RET_DEPTH` | 32 | `:592` | Reads in flight: the return ring's depth and the ticket width |
| `N_SCHED_LU` | `N_LU` = `NUM_BANKS` = 8 (`:184`) | `:593` | Not read by the plane |
| `AGE_WIDTH` | 16 | `:594` | Not read by the plane |
| `HAS_SNARF` | 0 | `:595`, `:95` | No snarf probe or source arbiter in the read intake |
| `NARROW_EN` | 0 in gabbro_core and `gabbro_top_geared`; 1 on the Genesys2 rig (`gabbro_char_macro.sv:91`, `:684`) | `:596`, `:118` | Narrow-transfer pack at the host edge |
| `RD_AR_STAGE_REG` | `GABBRO_RD_AR_STAGE_REG` = 1 | `:598` | Registered AR decode stage in the read intake (`gabbro_pkg.sv:90`) |
| `RD_MERGE_MARK_REG` | `GABBRO_RD_MERGE_MARK_REG` = 1 | `:599` | Ring shadow marking from a register; inert without read combining (`gabbro_pkg.sv:91-92`) |
| `RD_RET_BYPASS` | `GABBRO_RD_RET_BYPASS` = 1 | `:600` | Ring head bypass (`gabbro_pkg.sv:84`) |
| `RD_RET_FALLTHRU` | `GABBRO_RD_RET_FALLTHRU` = 1 | `:601` | Ring fall-through to the drain port (`gabbro_pkg.sv:85`) |
| `RD_FIFO_DEPTH` | `INTAKE_FIFO_DEPTH` = 0 | `:602`, `:96` | No read-data FIFO in the read intake |
| `WDATA_FIFO_DEPTH` | `INTAKE_FIFO_DEPTH` = 0 | `:603` | No write-data FIFO in the write intake |
| `SKID_DEPTH_R` | `AXI_SKID_DEPTH` = 2 | `:604`, `:97` | R skid depth in `axi4_slave_rd` |
| `SKID_DEPTH_W` | `AXI_SKID_DEPTH` = 2 | `:605` | W skid depth in `axi4_slave_wr` |
| `SHARED_ADDR_MAP` | 0 | `:606`, `:98` | One mapper per intake, no shared decoder |

: Table 6.2: `u_axi_plane` parameters as gabbro sets them

Parameters gabbro does not pass take the module default: `HAS_BG = 0` and `BG_WIDTH = 1` (no bank groups, `mc_axi4_plane.sv:43-44`), `RD_PER_ID = 0` (the AR-order ring, `:62`), `RD_RET_FIFO = 0` (the ring, not a plain return FIFO, `:65`), `NARROW_DEPTH = RD_RET_DEPTH + 8` = 40 and `NARROW_AWQ_DEPTH = 8` (`:80-81`). With `RD_PER_ID = 0` the plane's elaboration check `g_bad_narrow_per_id` cannot fire at either `NARROW_EN` value (`mc_axi4_plane.sv:258-260`).

## Child hierarchy

Every instance under `u_axi_plane`, recursively, with whether the default gabbro build (`gabbro_core` defaults, `STORE_BACKEND = 1`) builds it.

| Instance path (under `u_axi_plane`) | Module | File | Condition | Built by gabbro |
|---|---|---|---|---|
| `g_narrow.u_narrow` | `mc_axi4_narrow_pack` | `common-ip/rtl/fub/mc_axi4_narrow_pack.sv` | `NARROW_EN` | No at the core default; yes on the Genesys2 rig |
| `g_narrow.u_narrow.u_awq`, `.u_wrec`, `.u_rrec` | `gaxi_fifo_sync` | `rtl/amba/gaxi/gaxi_fifo_sync.sv` | `NARROW_EN` | As above |
| `u_wr_split` | `mc_wr_splitter` | `common-ip/rtl/fub/mc_wr_splitter.sv` | always | Yes |
| `u_wr_split.u_aw_chop` | `mc_axi_burst_chopper` | `common-ip/rtl/fub/mc_axi_burst_chopper.sv` | always | Yes |
| `u_wr_split.g_lead.u_skip_q` | `gaxi_fifo_sync` | `rtl/amba/gaxi/gaxi_fifo_sync.sv` | `AXI_BEATS_PER_BURST > 1` | No (`BURST_WORDS = 1`: the `g_plain` branch) |
| `u_rd_split` | `mc_axi_burst_chopper` | `common-ip/rtl/fub/mc_axi_burst_chopper.sv` | always | Yes |
| `u_wr_intake` | `mc_wr_intake` | `common-ip/rtl/fub/mc_wr_intake.sv` | always | Yes |
| `u_wr_intake.u_slave_wr` | `axi4_slave_wr` | `rtl/amba/axi4/axi4_slave_wr.sv` | always | Yes |
| `u_wr_intake.u_slave_wr.i_aw_channel`, `.i_w_channel`, `.i_b_channel` | `gaxi_skid_buffer` | `rtl/amba/gaxi/gaxi_skid_buffer.sv` | always | Yes |
| `u_wr_intake.u_aw_side_fifo` | `gaxi_fifo_sync` | `rtl/amba/gaxi/gaxi_fifo_sync.sv` | always | Yes |
| `u_wr_intake.u_aw_meta_fifo` | `gaxi_fifo_sync` | as above | always | Yes |
| `u_wr_intake.g_map.u_addr_mapper` | `mc_addr_mapper` | `common-ip/rtl/fub/mc_addr_mapper.sv` | `HAS_ADDR_MAP` (= `!SHARED_ADDR_MAP`) | Yes |
| `u_wr_intake.g_wd_fifo.u_wr_data_fifo` | `gaxi_fifo_sync` | `rtl/amba/gaxi/gaxi_fifo_sync.sv` | `WDATA_FIFO_DEPTH > 0` | No (`g_no_wd_fifo`: wires) |
| `u_wr_intake.u_b_fifo` | `gaxi_fifo_sync` | as above | always | Yes |
| `u_rd_intake` | `mc_rd_intake` | `common-ip/rtl/fub/mc_rd_intake.sv` | always | Yes |
| `u_rd_intake.u_slave_rd` | `axi4_slave_rd` | `rtl/amba/axi4/axi4_slave_rd.sv` | always | Yes |
| `u_rd_intake.u_slave_rd.i_ar_channel`, `.i_r_channel` | `gaxi_skid_buffer` | `rtl/amba/gaxi/gaxi_skid_buffer.sv` | always | Yes |
| `u_rd_intake.g_map.u_addr_mapper` | `mc_addr_mapper` | `common-ip/rtl/fub/mc_addr_mapper.sv` | `HAS_ADDR_MAP` | Yes |
| `u_rd_intake.g_snarf` (AR stage register, no module) | logic | `common-ip/rtl/fub/mc_rd_intake.sv:393-446` | `HAS_SNARF \|\| AR_STAGE_REG` | Yes, as a plain stage (`AR_STAGE_REG = 1`) |
| `u_rd_intake.u_ar_side_fifo` | `gaxi_fifo_sync` | `rtl/amba/gaxi/gaxi_fifo_sync.sv` | always | Yes |
| `u_rd_intake.u_order_fifo` | `gaxi_fifo_sync` | as above | always (written only when `!RD_PER_ID`) | Yes |
| `u_rd_intake.g_rd_fifo.u_rd_data_fifo` | `gaxi_fifo_sync` | as above | `RD_FIFO_DEPTH > 0` | No (`g_no_rd_fifo`: wires) |
| `g_shared_map.u_addr_mapper` | `mc_addr_mapper` | `common-ip/rtl/fub/mc_addr_mapper.sv` | `SHARED_ADDR_MAP` | No (`g_own_maps`: tie-offs) |
| `u_rd_ring` | `mc_rd_return_ring` | `common-ip/rtl/fub/mc_rd_return_ring.sv` | always | Yes |
| `u_rd_ring.u_issue_q` | `gaxi_fifo_sync` | `rtl/amba/gaxi/gaxi_fifo_sync.sv` | always | Yes |
| `u_rd_ring.g_per_id.u_id` | `mc_rd_return_ring_id` | `common-ip/rtl/fub/mc_rd_return_ring_id.sv` | `PER_ID` | No |
| `u_rd_ring.g_ret_fifo.u_fifo` | `mc_rd_return_fifo` | `common-ip/rtl/fub/mc_rd_return_fifo.sv` | `RET_FIFO` (and not `PER_ID`) | No (gabbro never sets `RD_RET_FIFO`) |

: Table 6.3: Every instance inside gabbro's `mc_axi4_plane`

The generate conditions are at `mc_axi4_plane.sv:262-328` (narrow), `mc_wr_splitter.sv:137`, `:197` (plain or lead), `mc_wr_intake.sv:355`, `:416` (mapper, data FIFO), `mc_rd_intake.sv:293`, `:393`, `:635` (mapper, stage, data FIFO), `mc_axi4_plane.sv:613`, `:643` (shared mapper) and `mc_rd_return_ring.sv:436`, `:462`, `:487` (ring forms).

Two library primitives are the leaves of most of the table:

- **`gaxi_fifo_sync`** (`rtl/amba/gaxi/gaxi_fifo_sync.sv`) is a synchronous valid/ready FIFO. Each instance holds two `counter_bin` pointers (`write_pointer_inst`, `read_pointer_inst`) and one `fifo_control` (`fifo_control_inst`) for full, empty and count (`gaxi_fifo_sync.sv:86`, `:97-106`, `:111-130`); `counter_bin` and `fifo_control` are leaves in `rtl/common/`. gabbro leaves `REGISTERED = 0` (mux read) and `MEM_STYLE = FIFO_AUTO` at their defaults everywhere in this plane (`gaxi_fifo_sync.sv:27`, `:30`).
- **`gaxi_skid_buffer`** (`rtl/amba/gaxi/gaxi_skid_buffer.sv`) is a leaf: a `DEPTH`-entry shift register of slots with a valid/ready handshake, `DEPTH` 2 to 8 or 0 for a pass-through, and reset-free data slots at the default `DATA_RST = 0` (`gaxi_skid_buffer.sv:44-63`, `:67-76`).

## The host edge: `g_narrow.u_narrow` or wires

At the gabbro_core and `gabbro_top_geared` defaults (`NARROW_EN = 0`, `gabbro_core.sv:118`; `gabbro_top_geared.sv:87`) the narrow pack is not built. The `g_no_narrow` branch connects every host AW, W, B, AR and R signal straight to the `na_*` nets that feed the splitters and intakes, so the host edge costs no logic and no cycle (`mc_axi4_plane.sv:309-327`).

The Genesys2 rig sets `NARROW_EN = 1` by default (`gabbro_char_macro.sv:91`, `:684`): its characterization families include 16-byte half-bursts on the 32-byte port (`gabbro_char_macro.sv:28-29`). That builds `mc_axi4_narrow_pack` with `REC_DEPTH = NARROW_DEPTH = RD_RET_DEPTH + 8` = 40 and `AWQ_DEPTH = 8` (`mc_axi4_plane.sv:263-271`). It rewrites a narrow INCR burst into the full-width burst over the same words, packs W by strobe and replays R per narrow beat; full-width traffic passes combinationally (`mc_axi4_narrow_pack.sv:16-32`). Its three side queues are `gaxi_fifo_sync` instances `u_awq`, `u_wrec`, `u_rrec` (`mc_axi4_narrow_pack.sv:207-210`, `:277-280`, `:372-375`). The common MAS ch02 section "Narrow transfers" has the rules.

## `u_wr_split`: the write splitter

`mc_wr_splitter` cuts each host AW into sub-commands of one DRAM burst and re-frames W so every sub-command gets exactly one WLAST, counted on the W stream itself (`mc_wr_splitter.sv:8-22`). A host burst that does not fill its last DRAM burst is completed with zero-strobe filler beats, which the DFI write path turns into data-mask beats, so every legal AxLEN is accepted (`mc_wr_splitter.sv:143-152`). In gabbro one AXI beat is one DRAM burst, so a host burst of AxLEN + 1 beats becomes AxLEN + 1 sub-commands of one beat each and no filler is ever needed.

- **`u_aw_chop`** (`mc_axi_burst_chopper`, `mc_wr_splitter.sv:97-135`): the AW chopper with `PAD_TO_CHUNK = 1`, so every write sub-command declares a full `AXI_BEATS_PER_BURST` beats (`mc_wr_splitter.sv:103`; `mc_axi_burst_chopper.sv:50-59`, `:162-163`). Parameters: `AXI_ID_WIDTH = IW`, `AXI_ADDR_WIDTH = AW`, `AXI_USER_WIDTH = UW`, `STRB_BYTES = SW` = 32, `AXI_BEATS_PER_BURST = BURST_WORDS` = 1.
- **`g_plain`** (`AXI_BEATS_PER_BURST == 1`, gabbro's geometry): W passes through; a 9-bit down-counter `r_wcnt` re-frames WLAST and `r_pad` counts tail filler beats (`mc_wr_splitter.sv:137-196`). No sub-instance.
- **`g_lead`** (`AXI_BEATS_PER_BURST > 1`): not built in gabbro. It would add the lead-pad queue `u_skip_q` for a host burst that starts mid DRAM burst (`mc_wr_splitter.sv:197-226`).

The splitter emits the aggregation sideband `m_aw_agg` (the host burst split into more than one sub-command) and `m_aw_last` (this is the final sub-command), which rides to the store with the descriptor (`mc_wr_splitter.sv:87-89`; `mc_axi_burst_chopper.sv:178-182`).

## `u_rd_split` and the chopper

`u_rd_split` is `mc_axi_burst_chopper` on the AR channel with `PAD_TO_CHUNK = 0`: a short read declares only the beats it needs (`mc_axi4_plane.sv:383-420`; `mc_axi_burst_chopper.sv:57-59`). Parameters as for `u_aw_chop`.

The chopper is FSM-free: one active bit, a 9-bit remaining-beats count and a running address (`mc_axi_burst_chopper.sv:111-123`). The first sub-command is presented combinationally from the host inputs, and the host command is accepted the cycle that first sub-command is taken; later sub-commands come from the latched copy while host ready is held low (`mc_axi_burst_chopper.sv:146-185`). It asserts at elaboration that `AXI_BEATS_PER_BURST` is a power of two (`mc_axi_burst_chopper.sv:106-109`). It is a leaf.

## `u_wr_intake`: the write intake

`mc_wr_intake` turns the split AW and W streams into the store's `aw_push_*` descriptor and `wd_*` beat streams, and owns the B channel (`mc_axi4_plane.sv:439-516`). In gabbro it decodes each AW's address, flags a ragged sub-command (`awlen + 1 != AXI_BEATS_PER_BURST`) and answers it with SLVERR itself, and turns each store `wr_done` into a B (`mc_wr_intake.sv:288-289`, `:449-462`). The splitter's framing means a ragged sub-command does not reach it in normal traffic; the check stays as a guard and a `$error` in simulation (`mc_wr_intake.sv:485-491`).

| Parameter | gabbro value | Source |
|---|---|---|
| `AXI_ID_WIDTH` / `AXI_ADDR_WIDTH` / `AXI_DATA_WIDTH` / `AXI_USER_WIDTH` | `IW` 8 / `AW` 32 / `DW` 256 / `UW` | `mc_axi4_plane.sv:440-443` |
| `NUM_RANKS` / `NUM_BANKS` / `ROW_WIDTH` / `COL_WIDTH` / `BYTE_OFFSET_WIDTH` | 1 / 8 / 15 / 10 / 2 | `mc_axi4_plane.sv:444-448` |
| `BG_WIDTH` / `HAS_BG` | 1 / 0 | `mc_axi4_plane.sv:449-450` |
| `AXI_BEATS_PER_BURST` | 1 | `mc_axi4_plane.sv:451` |
| `WDATA_FIFO_DEPTH` | 0 | `mc_axi4_plane.sv:452` |
| `SKID_DEPTH_W` | 2 | `mc_axi4_plane.sv:453` |
| `HAS_ADDR_MAP` | 1 (`!SHARED_ADDR_MAP`) | `mc_axi4_plane.sv:454` |
| `AW_FIFO_DEPTH` / `B_FIFO_DEPTH` | 4 / 4 (defaults) | `mc_wr_intake.sv:51`, `:53` |
| `SKID_DEPTH_AW` / `SKID_DEPTH_B` | 2 / 2 (defaults) | `mc_wr_intake.sv:54`, `:56` |
| `RAGGED_ASSERT` | 1 (default) | `mc_wr_intake.sv:45` |

: Table 6.4: `u_wr_intake` parameters in gabbro

Its children:

- **`u_slave_wr`** (`axi4_slave_wr`, `mc_wr_intake.sv:190-250`): the AXI write slave shell, three skids `i_aw_channel` (depth 2), `i_w_channel` (depth `SKID_DEPTH_W` = 2) and `i_b_channel` (depth 2) (`axi4_slave_wr.sv:130-133`, `:158-161`, `:182-185`). The W skid is the only write-data buffer in the plane, because gabbro builds no intake data FIFO (`mc_wr_intake.sv:428-433`). Each W slot is 256 data bits plus 32 strobes.
- **`u_aw_side_fifo`** (`gaxi_fifo_sync`, `DATA_WIDTH = 2`, `DEPTH = SKID_DEPTH_AW + AW_FIFO_DEPTH` = 6): carries `{agg, last}` from AW acceptance at the skid's input to the skid's output, so the sideband stays with its AW (`mc_wr_intake.sv:252-281`).
- **`u_aw_meta_fifo`** (`gaxi_fifo_sync`, `DATA_WIDTH = AWM_W = 3 + 4 + IW + AW` = 47, `DEPTH = 4`): `{err, agg, last, qos, id, addr}` per sub-command (`mc_wr_intake.sv:286`, `:296-311`). Its head is the descriptor being pushed.
- **`g_map.u_addr_mapper`** (`mc_addr_mapper`, `mc_wr_intake.sv:355-378`): decodes the meta FIFO head's address, first aligned down to the DRAM burst (`mc_wr_intake.sv:340-351`). Described below.
- **`g_wd_fifo.u_wr_data_fifo`**: not built (`WDATA_FIFO_DEPTH = 0`): `wd_*` comes straight from the W skid (`mc_wr_intake.sv:416-437`).
- **`u_b_fifo`** (`gaxi_fifo_sync`, `DATA_WIDTH = 2 + IW` = 10, `DEPTH = 4`): `{resp, id}` per host burst. A ragged-burst SLVERR takes priority over a `wr_done` in the same cycle, and `wr_done_ready_o` is low while the FIFO is full, so a done is never dropped (`mc_wr_intake.sv:444-479`). The plane ties `wr_done_resp_i` to OKAY (`mc_axi4_plane.sv:507`).

The push to the store is `aw_push_valid_o = meta head valid` and pops the meta FIFO on `aw_push_ready_i` (`mc_wr_intake.sv:390-400`). One B per host burst holds because the store queues a B only for the last sub-command of a host burst (`common-ip/rtl/fub/mc_bank_fifo_store.sv:1603-1609`).

## `u_rd_intake`: the read intake

`mc_rd_intake` turns the split AR stream into the store's `ar_push_*` descriptor stream and frames R from the return ring's drain (`mc_axi4_plane.sv:519-606`). With `HAS_SNARF = 0` it never forwards from write data: R comes only from the DFI return (`mc_rd_intake.sv:52-56`, `:568-580`). Each admitted read writes one order-FIFO word, and R is cut from the ring's beats by it; RLAST is set only on the last requested beat of the last sub-command (`mc_rd_intake.sv:595-626`). With `AXI_BEATS_PER_BURST = 1` the skip count is constant 0 (`g_no_skip`, `mc_rd_intake.sv:285-289`).

| Parameter | gabbro value | Source |
|---|---|---|
| Widths and geometry | as `u_wr_intake` (Table 6.4) | `mc_axi4_plane.sv:520-531` |
| `ORDER_FIFO_DEPTH` | `RD_RET_DEPTH + 8` = 40 | `mc_axi4_plane.sv:534` |
| `RD_FIFO_DEPTH` | 0 | `mc_axi4_plane.sv:535` |
| `SKID_DEPTH_R` | 2 | `mc_axi4_plane.sv:536` |
| `HAS_SNARF` | 0 | `mc_axi4_plane.sv:537` |
| `AR_STAGE_REG` | 1 | `mc_axi4_plane.sv:538` |
| `HAS_ADDR_MAP` | 1 | `mc_axi4_plane.sv:539` |
| `RD_PER_ID` | 0 | `mc_axi4_plane.sv:540` |
| `AR_FIFO_DEPTH` / `SKID_DEPTH_AR` | 4 / 2 (defaults) | `mc_rd_intake.sv:47`, `:50` |

: Table 6.5: `u_rd_intake` parameters in gabbro

Its children:

- **`u_slave_rd`** (`axi4_slave_rd`, `mc_rd_intake.sv:199-250`): the AXI read slave shell, skids `i_ar_channel` (depth 2) and `i_r_channel` (depth `SKID_DEPTH_R` = 2) (`axi4_slave_rd.sv:112-115`, `:140-143`). The R skid is the only read buffer between the ring and the host, because gabbro builds no read-data FIFO (`mc_rd_intake.sv:647-652`).
- **`g_map.u_addr_mapper`** (`mc_addr_mapper`, `mc_rd_intake.sv:293-323`): decodes the AR skid head's address, aligned down to the DRAM burst.
- **`g_snarf`** (no sub-instance): with `HAS_SNARF = 0` and `AR_STAGE_REG = 1` this branch builds the AR stage `r_s_*` (bank, row, column, id, len, skip, qos) as a plain register with `w_hit = 0`. It costs one cycle of AR latency and cuts the address decode off the store's admission cone (`mc_rd_intake.sv:57-62`, `:393-446`). The branch still drives `snarf_probe_*` from the stage (`mc_rd_intake.sv:412-418`); the FIFO store ignores them (`mc_bank_fifo_store.sv:1621-1624`).
- **`u_ar_side_fifo`** (`gaxi_fifo_sync`, `DATA_WIDTH = 2`, `DEPTH = SKID_DEPTH_AR + AR_FIFO_DEPTH` = 6): `{agg, last}` across the AR skid (`mc_rd_intake.sv:472-496`).
- **`u_order_fifo`** (`gaxi_fifo_sync`, `DATA_WIDTH = ORD_W = 3 + 16 + IW` = 27, `DEPTH = ORDER_FIFO_DEPTH` = 40): `{agg, last, source, skip, len, id}` per admitted read, in AR order (`mc_rd_intake.sv:379`, `:506-510`, `:528-540`). With `RD_PER_ID = 0` gabbro uses it (`g_ord_fifo`, `mc_rd_intake.sv:550-555`).
- **`g_rd_fifo.u_rd_data_fifo`**: not built (`RD_FIFO_DEPTH = 0`).

An AR is admitted (stage to order FIFO and `ar_push`) when the order FIFO has room and the store is ready: `ar_push_valid_o = r_s_valid && !w_hit && w_ord_wr_ready`, admit on `ar_push_ready_i` (`mc_rd_intake.sv:399-400`, `:516`).

## `u_addr_mapper` (two instances)

Each intake has its own `mc_addr_mapper`; gabbro does not build the shared one (`SHARED_ADDR_MAP = 0`; the plane's `g_own_maps` ties the shared nets off, `mc_axi4_plane.sv:643-648`).

The mapper is one combinational stage. It strips `BYTE_OFFSET_WIDTH` = 2 bits (the 32-bit device word), then lays the word address out as `[col_lo(bank_lsb) | bank(3) | col_hi(10 - bank_lsb) | row(15)]` with no rank bits at `NUM_RANKS = 1` (`mc_addr_mapper.sv:22-27`, `:96-97`, `:118-122`). That is 28 word-address bits, AXI address bits [29:2]; the two top bits of the 32-bit AXI address are not decoded. `bank_lsb_i` is clamped to [0, `COL_WIDTH`] and selects one of `COL_WIDTH + 1` constant slices through a one-hot decode, with no barrel shifter (`mc_addr_mapper.sv:99-155`). With `hash_en_i` set, each bank bit is XORed with two row bits and a seed bit (`mc_addr_mapper.sv:160-166`). Parameters: `AXI_ADDR_WIDTH = 32`, `NUM_RANKS = 1`, `NUM_BANKS = 8`, `ROW_WIDTH = 15`, `COL_WIDTH = 10`, `BYTE_OFFSET_WIDTH = 2`, `HAS_BG = 0` (`mc_wr_intake.sv:356-364`). It is a leaf.

## `u_rd_ring`: the read return ring

`mc_rd_return_ring` is gabbro's in-flight read buffer, built in its AR-order form (`g_ar_order`, `mc_rd_return_ring.sv:487-501`). A read takes the ring's tail slot as its ticket in the same handshake as the store's AR push (`alloc_valid_i = ar_push_valid_o && rd_cam_ins_ready_i`, `mc_axi4_plane.sv:666`). When the scheduler issues the read's column the store passes the ticket in (`rd_iss_valid_i` / `rd_iss_ticket_i`) and it joins the issue-order queue; DFI returns fill the slot at that queue's head, and the ring drains from its head in AR order once the head's data is complete (`mc_rd_return_ring.sv:183-211`, `:216-222`).

| Parameter | gabbro value | Source |
|---|---|---|
| `DEPTH` | `RD_RET_DEPTH` = 32 | `mc_axi4_plane.sv:654` |
| `AXI_DATA_WIDTH` | `DW` = 256 | `:655` |
| `AXI_BEATS_PER_BURST` | 1 | `:656` |
| `MERGE_MARK_REG` | 1 | `:657` |
| `RET_BYPASS` | 1 | `:658` |
| `RET_FALLTHRU` | 1 | `:659` |
| `PER_ID` | 0 | `:660` |
| `RET_FIFO` | 0 | `:661` |
| `AXI_ID_WIDTH` | `IW` = 8 | `:662` |

: Table 6.6: `u_rd_ring` parameters in gabbro

Its contents:

- **Ring state** (flops): head and tail pointers, occupancy, and per slot a ready bit, a response, a shadow bit and a source pointer (`mc_rd_return_ring.sv:152-158`). With no read combining (`STORE_MERGE_EN = 0`) no slot is ever a shadow, so the tail is never pinned and `MERGE_MARK_REG` changes nothing (`mc_rd_return_ring.sv:164-181`; `gabbro_pkg.sv:91-92`).
- **`u_issue_q`** (`gaxi_fifo_sync`, `DATA_WIDTH = $clog2(DEPTH)` = 5, `DEPTH` = 32): tickets in issue order, waiting for their DFI return. `issue_ready_o` is its room, and the store passes it to the scheduler as `rd_issue_ready_o` (`mc_rd_return_ring.sv:183-201`; `mc_bank_fifo_store.sv:1003`).
- **Return BRAM** `r_mem` (`ram_style = "block"`, `DEPTH * AXI_BEATS_PER_BURST` words of `DW` bits): 32 words of 256 bits in gabbro (`mc_rd_return_ring.sv:225-226`, `:407-410`).
- **Prefetch skid**: a fetch pointer runs ahead of the head and reads each complete slot into a 2-deep skid with a credit count, so a slot prefetches while the previous one drains (`mc_rd_return_ring.sv:216-270`).
- **Bypass and fall-through** (`RET_BYPASS = 1`, `RET_FALLTHRU = 1`): a return beat that is exactly the next beat the fetch would read goes straight into the skid, and if the skid is empty it is offered on the drain port in its own cycle. gabbro builds both, as granite does, to shorten DFI-return-to-R (`mc_rd_return_ring.sv:56-69`, `:272-279`; `gabbro_pkg.sv:84-85`).
- **`err_orphan_o`**: a return beat with no issued ticket, or an issue into an empty ring; it drives the plane's `dbg_ret_orphan_o` (`mc_rd_return_ring.sv:133-136`; `mc_axi4_plane.sv:688`).

`g_per_id.u_id` (`mc_rd_return_ring_id`) and `g_ret_fifo.u_fifo` (`mc_rd_return_fifo`) are not built in any gabbro build: gabbro_core passes neither `RD_PER_ID` nor `RD_RET_FIFO`.

## The B path

There is no separate B block. The store releases one `wr_done` per host burst, in AW order, from its B release queue (`mc_bank_fifo_store.sv:408-419`, `:1609-1612`). `u_wr_intake.u_b_fifo` takes it when it has room and presents it on the B skid `u_slave_wr.i_b_channel` to the host (`mc_wr_intake.sv:459-479`). With `NARROW_EN = 0` B passes the host edge as wires (`mc_axi4_plane.sv:317-318`).

## Ports between the plane and the store

The plane talks to the store only. It has no port to the scheduler: the scheduler commits and issues against the store, and the store forwards the read ticket to the ring (`gabbro_core.sv:657-701`, `:779-784`).

| Group | Direction | Signals | Contract |
|---|---|---|---|
| Write descriptor | plane to store | `aw_push_valid/ready`, `aw_push_bank/row/col/id/qos/agg/last` | One per write sub-command (one DRAM burst), AW order. The FIFO store ignores `qos` and `agg` (`mc_bank_fifo_store.sv:1621-1624`) |
| Write data | plane to store | `wd_valid/ready`, `wd_data/strb/last` | One beat per AXI beat at `DW`, in AW order (AXI4 W is not interleaved) |
| Write done | store to plane | `wr_done_valid/ready`, `wr_done_id` | One per host burst, AW order; ready is the intake's B FIFO room |
| Snarf | both | `snarf_probe_*`, `snarf_hit`, `snarf_accept`, `snarf_rd_*` | Dead in gabbro: the store ties `snarf_hit_o` and `snarf_rd_*` to 0 (`mc_bank_fifo_store.sv:1596-1599`) |
| Read descriptor | plane to store | `ar_push_valid/ready`, `ar_push_bank/row/col/id/qos` | One per read sub-command, AR order |
| Ring allocation | plane to store | `rt_alloc_ready`, `rt_alloc_ticket` | The ring's room and tail ticket; the store folds `rt_alloc_ready` into `ar_push_ready` and keeps the ticket with the read (`mc_bank_fifo_store.sv:960-961`) |
| Store insert ready | store to plane | `rd_cam_ins_ready` | Qualifies the ring allocation (`mc_axi4_plane.sv:666`) |
| Read issue | store to plane | `rd_iss_valid`, `rd_iss_ticket`, `rd_iss_ready` | Ticket of the read whose column issued; ready is the ring's issue-queue room |
| Read combine | store to plane | `rt_alloc_merge`, `rt_alloc_src` | Shadow allocation; constant 0 in gabbro (`MERGE_EN = 0`, `mc_bank_fifo_store.sv:976-989`) |

: Table 6.7: Signal groups between `u_axi_plane` and the store

## Other ports of the plane

| Group | Peer | Signals | Notes |
|---|---|---|---|
| Host AXI4 | `gabbro_core` ports (from `gabbro_top_geared`) | `s_axi_aw*`, `s_axi_w*`, `s_axi_b*`, `s_axi_ar*`, `s_axi_r*` | Core width `DW` = 256; the top's width gearing is chapter 4 (`gabbro_core.sv:613-656`) |
| DFI read return | `u_dfi_plane` (`mc_dfi_3p1_plane`) | `rd_dfi_ret_valid/ready/data/resp/last` | Read beats in issue order at `DW` (`gabbro_core.sv:702-706`, `:1460-1462`) |
| Busy | none | `busy_o` | Left open (`gabbro_core.sv:707`) |
| Debug taps | `u_ocelus_plane` | `dbg_aw_ragged_o`, `dbg_ret_orphan_o` | Ragged-AW and ring-orphan events; pruned when `HAS_MON = 0` (`gabbro_core.sv:708-709`, `:1689`, `:1691`) |

: Table 6.8: The plane's other connections in gabbro

gabbro_core also counts the last returned DFI word of each read on the plane's `rd_dfi_ret_*` handshake for its restart quiesce condition (`r_rd_infl`, `gabbro_core.sv:1007-1008`); chapter 5 owns that logic.

## CSR inputs the plane consumes

The plane reads three runtime configuration inputs, all from the `ADDR_MAP` register (offset 0x04C) of `gabbro_csr`, and hands them to both address mappers (`gabbro_top_geared.sv:728-730`; `mc_axi4_plane.sv:98-100`, `:458-460`, `:544-546`).

| Input | CSR field | Reset | Effect |
|---|---|---|---|
| `bank_lsb_i[4:0]` | `ADDR_MAP.bank_lsb` | 10 (row-major at `COL_WIDTH` 10) | Position of the bank field in the word address; clamped to [0, 10] (`mc_addr_mapper.sv:99-103`) |
| `hash_en_i` | `ADDR_MAP.hash_en` | 0 | Enables the bank XOR-hash (`mc_addr_mapper.sv:166`) |
| `hash_seed_i[7:0]` | `ADDR_MAP.hash_seed` | 0 | Seed bits XORed into the bank; only the low `BKW` = 3 bits are used (`mc_addr_mapper.sv:162-165`) |

: Table 6.9: CSR inputs of `u_axi_plane`

Reset values are from `perf-efficient-ip/gabbro-ddr3-lpddr3/regs/gabbro_csr.rdl:341`, `:343`, `:345`, `:348`. The register text asks software to keep `log2(DRAM_BL) <= bank_lsb <= COL_WIDTH` so one DRAM burst's column walk stays in one bank; the RTL only clamps the upper bound (`gabbro_csr.rdl:337-338`; `mc_addr_mapper.sv:29-34`). Chapter 15 owns the register.

## Measured

Nothing in this plane has an area or timing figure of its own in this book: the per-block area of the documented tree is not yet measured on gabbro (chapter 17).

## Open questions and stale comments

1. **`NARROW_EN` comment against the board.** `gabbro_core.sv:118` labels `NARROW_EN = 1'b0` "the FPGA SKU value (granite)", but the Genesys2 rig's default is 1 (`projects/fpga-systems/Genesys2/mem-ctrl-ip/gabbro/rtl/gabbro_char_macro.sv:91`, `gabbro_char_harness.sv:90`). The gabbro board build therefore builds `mc_axi4_narrow_pack`; the core comment describes granite's board, not gabbro's.
2. **`bank_lsb` lower bound is not enforced.** `gabbro_csr.rdl:337-338` says "(RTL clamps)" after the constraint `log2(DRAM_BL) <= bank_lsb <= COL_WIDTH`. The mapper clamps only the upper bound (`common-ip/rtl/fub/mc_addr_mapper.sv:99-103`); a `bank_lsb` below 3 at BL8 is accepted and would let one burst's column walk cross a bank. Software must keep the lower bound.
3. **Parameters passed and not read.** `NUM_ENTRIES`, `N_SRAM_SLOTS`, `N_SCHED_LU`, `AGE_WIDTH` and `DRAM_BEAT_WIDTH` are passed at `gabbro_core.sv:583`, `:590-594` and read by nothing in the plane beyond unused localparams (`mc_axi4_plane.sv:90`, `:93`). The plane's own note at `mc_axi4_plane.sv:29-35` says the `DRAM_BEAT_WIDTH` name misleads.
4. **AXI address bits above the decoded range.** With 15 row, 3 bank and 10 column bits over a 4-byte device word the mapper decodes AXI address bits [29:2]; bits [31:30] are ignored and bits [1:0] are stripped (`mc_addr_mapper.sv:96-97`, `:118-122`). Nothing in the plane flags an access above the 1 GB array; whether that should alias silently or return DECERR is not stated anywhere in gabbro's files.
5. **Not verified line by line.** The citations into the plane's FUBs (`mc_wr_intake`, `mc_rd_intake`, `mc_wr_splitter`, `mc_axi_burst_chopper`, `mc_addr_mapper`, `mc_rd_return_ring`, `mc_axi4_narrow_pack`, `axi4_slave_wr/rd`, the `gaxi_*` leaves) are the ones the granite book carries; those files are unchanged between the granite book's tree and this one, and a sample of about forty of the cited lines was re-read for this chapter.
