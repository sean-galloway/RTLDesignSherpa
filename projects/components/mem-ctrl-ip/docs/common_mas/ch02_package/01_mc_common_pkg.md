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

# The Family Package, `mc_common_pkg`

`mc_common_pkg` holds the types, encodings and constants that the planes of
common-ip pass to one another, and `mc_rec_pkg` holds the record types of
the interface between the axi4-plane and the storage-planes. Neither
package has logic beyond six one-line helper functions. Both are in
`common-ip/rtl/includes/`; `mc_common_pkg.sv` is 482 lines and
`mc_rec_pkg.sv` is 135 lines.

This chapter lists every definition of both packages, with the block that
writes each value and the blocks that read it. It also says which
definitions nothing built reads.

## Block diagram

The two types that carry the request path are the record (axi4-plane to
storage-plane) and the head record (storage-plane to scheduler plane).

### Figure 4.1: The record types and the head-record type

![The record types and the head-record type](../assets/graphviz/pkg_record_types.png)

**Source:** [pkg_record_types.dot](../assets/graphviz/pkg_record_types.dot)

Read the figure from the top. The record intakes of the axi4-plane write a
record. Either kind of storage-plane reads it; the labels say which fields
each store reads. Each store then writes head records, and the scheduler
plane reads them. The two wide boxes are the types, field by field. The
record box shows both record types: they differ only in the last fields.

## Who compiles the packages

Every controller core imports `mc_common_pkg` by name, beside its own
package: `granite_core.sv:28`, `gabbro_core.sv:56`, `pumice_core.sv:35`,
`scoria_core.sv:104`, `andesite_core.sv:67`, `diorite_core.sv:78`.

The three research controllers' packages also import and re-export it
(`pumice_pkg.sv:30-31`, `scoria_pkg.sv:31-32`, `andesite_pkg.sv:32-33`, in
`research-ip/<controller>/rtl/includes/`). The cores still import
`mc_common_pkg` directly because Vivado does not honour the re-export for a
module that imports only the controller's package (the comment at
`pumice_core.sv:35`). `andesite_pkg` holds nothing else. `pumice_pkg`
adds `addr_map_scheme_e` and `odt_rule_e` (`pumice_pkg.sv:42-59`), and
`scoria_pkg` adds the `SCORIA_G2_*` constants (`scoria_pkg.sv:40-50`).
`granite_pkg` and `gabbro_pkg` hold the perf-efficient controllers' build
constants and do not re-export the family package.

`mc_rec_pkg` imports `mc_common_pkg` and takes its bank, row and slot widths
from it (`mc_rec_pkg.sv:26-29`).

## The memory type, `memtype_e`

Three bits: bit 2 is the low-power axis and bits 1:0 are the generation
(`mc_common_pkg.sv:41-48`).

| Name | Value | Controller RTL that names it |
|---|---|---|
| `MEMTYPE_DDR2` | 3'b000 | granite, pumice |
| `MEMTYPE_DDR3` | 3'b001 | gabbro, scoria, pumice (`pumice_top`) |
| `MEMTYPE_DDR4` | 3'b010 | andesite, diorite |
| `MEMTYPE_LPDDR2` | 3'b100 | granite (`granite_top_geared`), pumice (`pumice_top`) |
| `MEMTYPE_LPDDR3` | 3'b101 | scoria, andesite (`andesite_scheduler_plane`) |
| `MEMTYPE_LPDDR4` | 3'b110 | andesite, diorite (carried; LPDDR4 does not initialise) |

: Table 4.1: memtype_e

3'b011 and 3'b111 are not defined (`mc_common_pkg.sv:36-39`). The value
reaches the planes as a port: the init plane, the DDR2 training plane and
its two clients, the scheduler plane and the three DFI planes with their
command paths take a `memtype_e` input. Each controller derives it once, at
a cast or a constant: `pumice_top.sv:372-374`, `scoria_top.sv:426`,
`granite_top_geared.sv:485`, and the constant `MEMTYPE_DDR3` at
`gabbro_core.sv:397`.

The last column is where the name appears in a controller's RTL. It does
not say that a build of that memory type exists or was run.

## The DRAM command, `dram_op_e`

Five bits (`mc_common_pkg.sv:59-78`). It is the command code between the
pick core, the command release line, the init and refresh blocks, the
training clients and the DFI command paths; each DFI command path turns it
into pins.

| Name | Value | Command |
|---|---|---|
| `OP_NOP` | 5'h00 | No operation |
| `OP_ACT` | 5'h01 | Activate |
| `OP_RD` | 5'h02 | Read |
| `OP_RDA` | 5'h03 | Read with auto-precharge |
| `OP_WR` | 5'h04 | Write |
| `OP_WRA` | 5'h05 | Write with auto-precharge |
| `OP_PRE` | 5'h06 | Precharge one bank |
| `OP_PREA` | 5'h07 | Precharge all banks |
| `OP_REF` | 5'h08 | All-bank refresh |
| `OP_REFPB` | 5'h09 | Per-bank refresh |
| `OP_MRS` | 5'h0A | Mode register set |
| `OP_ZQCS` | 5'h0B | ZQ calibration, short |
| `OP_ZQCL` | 5'h0C | ZQ calibration, long |
| `OP_SREFE` | 5'h0D | Self-refresh entry |
| `OP_SREFX` | 5'h0E | Self-refresh exit |
| `OP_DPDE` | 5'h0F | Deep power-down entry |
| `OP_MPC` | 5'h10 | LPDDR4 multi-purpose command |

: Table 4.2: dram_op_e

`OP_SREFX` and `OP_DPDE` are named in no RTL file outside the package.

### The helper functions

Six functions classify a `dram_op_e` (`mc_common_pkg.sv:458-480`). Each
return is one line on purpose: a multi-line return breaks the yosys front
end (`mc_common_pkg.sv:454-456`).

| Function | True for | Read by (common-ip) |
|---|---|---|
| `is_column_op` | RD, RDA, WR, WRA | `mc_page_policy`, `mc_cmd_history_checker` |
| `is_write_op` | WR, WRA | `mc_cmd_release` (`mc_cmd_release.sv:182`, `:189`) |
| `is_read_op` | RD, RDA | nothing |
| `is_refresh_op` | REF, REFPB | `mc_page_policy`, `mc_monlite` |
| `has_auto_pre` | RDA, WRA | nothing |
| `is_zq_op` | ZQCS, ZQCL | `mc_monlite` |

: Table 4.3: The helper functions

## The bank state, `bank_state_e`

Three bits (`mc_common_pkg.sv:84-92`): `BANK_IDLE` 0, `BANK_ACTIVATING` 1,
`BANK_ACTIVE` 2, `BANK_RD_BUSY` 3, `BANK_WR_BUSY` 4, `BANK_PRECHARGING` 5,
`BANK_REFRESHING` 6. `mc_bank_timer` drives it (`mc_bank_timer.sv:142`) and
`mc_bank_timers` collects one per rank and bank
(`mc_bank_timers.sv:101`). `BANK_RD_BUSY` and `BANK_REFRESHING` are named in
no RTL file outside the package: the bank timer never enters them.

## The page policy, `page_policy_e`

Two bits (`mc_common_pkg.sv:101-105`): `PAGE_POLICY_OPEN` 0,
`PAGE_POLICY_CLOSE` 1, `PAGE_POLICY_RSVD` 3. Value 2 is not defined; it was
retired on 2026-08-25 (`mc_common_pkg.sv:97-99`). It is the build-time page
policy that every core hands to the scheduler plane; the pick core compares
it with `PAGE_POLICY_CLOSE` when it decides a column's auto-precharge
(`mc_cmd_arb_bank.sv:1531`, `:2216`). The runtime page mode is a separate
3-bit port of `mc_page_policy` (`mc_page_policy.sv:107`).

## The decoded address, `decoded_addr_t`

A packed struct of 40 bits (`mc_common_pkg.sv:114-119`): `rank` [3:0],
`bank` [3:0], `row` [17:0], `col` [13:0]. No module declares a signal or a
port of this type. The record types below carry the same field widths, and
the comments of `mc_rec_pkg` and of the head record refer to it as the model
for padding.

## The record types, `mc_rec_rd_t` and `mc_rec_wr_t`

A record is the part of one AR or one AW that falls in one page chunk: one
bank, one row, 1 to 256 DRAM bursts (`mc_rec_pkg.sv:7-10`, `:32-35`). The
fields are padded to the family maximum; a block uses the low bits its own
parameters name and the rest are 0 (`mc_rec_pkg.sv:12-15`).

| Field | Bits | Width constant | Meaning |
|---|---|---|---|
| `bank` | 4 | `MC_REC_BANK_W` (`:28`) | The chunk's bank |
| `row` | 18 | `MC_REC_ROW_W` (`:29`) | The chunk's row |
| `col` | 14 | `MC_REC_COL_W` (`:30`) | The column of the record's first DRAM burst, burst-aligned |
| `id` | 16 | `MC_REC_ID_W` (`:31`) | The AXI id |
| `qos` | 4 | | AxQOS |
| `left` | 9 | `MC_REC_LEFT_W` (`:35`) | DRAM bursts in the record, 1 to 256; 0 is illegal |
| `skip` | 4 | `MC_REC_BEAT_W` (`:37`) | AXI beats of the first burst that lie before the request |
| `keep` | 4 | `MC_REC_BEAT_W` | Index of the last AXI beat of the last burst that lies inside the request |
| `rlast` | 1 | | Read record only: the record holds the AR's last beat |
| `first` | 1 | | Write record only: the AW's first record |
| `last` | 1 | | Write record only: the AW's last record |

: Table 4.4: The fields of mc_rec_rd_t (74 bits) and mc_rec_wr_t (75 bits)

`mc_rec_rd_t` is declared at `mc_rec_pkg.sv:59-69` and `mc_rec_wr_t` at
`mc_rec_pkg.sv:122-133`; the field meanings are the comments at `:42-58` and
`:90-121`. On a read, the beats before `skip` and after `keep` are dropped
on R. On a write, they are written with strobe 0.

**Who writes a record.** `mc_rec_rd_intake` writes every field of the read
record (`mc_rec_rd_intake.sv:374-382`) and `mc_rec_wr_intake` every field of
the write record (`mc_rec_wr_intake.sv:376-385`).

**Who reads a record.**

| Reader | Fields it reads |
|---|---|
| `mc_axi4_plane`, the write padder | `left`, `skip`, `keep` of the write record (`mc_axi4_plane.sv:500-520`) |
| `mc_rec_wr_cam` (in `mc_store_cam`) | All of the write record but `skip` and `keep`: `id` (`mc_rec_wr_cam.sv:264`), `left` (`:265`), `first` (`:332-333`), `qos` (`:651`), `last` (`:807`) |
| `mc_rec_rd_cam` (in `mc_store_cam`) | Every field of the read record (`mc_rec_rd_cam.sv:265`, `:554-558`) |
| `mc_store_bank_fifo`, the write expander | `bank`, `row`, `col`, `id`, `qos`, `left`, `last` (`mc_store_bank_fifo.sv:175-181`); `skip`, `keep` and `first` are declared unused (`:349`) |
| `mc_store_bank_fifo`, the read expander | Every field of the read record (`mc_store_bank_fifo.sv:214-222`) |

: Table 4.5: The readers of a record

## The head record, `mc_head_rec_t`

A storage-plane presents one head record per bank and per direction for the
bank's next schedulable entry (head) and one for the entry behind it
(head2). The scheduler plane reads only these and never a store's arrays
(`mc_common_pkg.sv:124-130`). The type is 17 bits
(`mc_common_pkg.sv:142-184`).

| Field | Bit | Meaning | Written by `mc_store_cam` | Written by `mc_store_bank_fifo` |
|---|---|---|---|---|
| `vld` | 16 | A schedulable entry exists | yes | yes |
| `slot` | 15:8 | The entry's slot, `MC_HEAD_SLOT_W` 8 bits: the handle of the commit or the issue | yes | yes |
| `behind_empty` | 7 | No younger schedulable entry of this bank behind this one | yes | yes |
| `behind_same_row` | 6 | A younger entry of this bank on the same row exists, schedulable or still waiting for data | yes | yes |
| `age_exceed` | 5 | The store's aging flag, against `sched_age_thresh` | yes | yes |
| `hit` | 4 | Row hit against the scheduler's registered open-row image, as of the cycle the record was formed | yes | yes for head; head2 carries a different value (see below) |
| `gated` | 3 | A read whose same-id gate is closed: a row candidate, not a column | yes | 0 |
| `more` | 2 | The record has bursts after its next one | yes | 0 |
| `more2` | 1 | And after the one behind that | yes | 0 |
| `gsoon` | 0 | A gated read whose gate opens soon; a decode hint | yes | 0 |

: Table 4.6: The fields of mc_head_rec_t

The record has no bank field: the index of the record is the bank. It has
no row or column: the pick core reads those by `slot` from the store's
per-slot payload (`mc_common_pkg.sv:144-147`).

**Who writes a head record.** In `mc_store_cam`, two `mc_bank_head_records`
instances, one per direction, form head, head2 and the lookup lanes
(`mc_store_cam.sv:508`, `:579`; outputs at `mc_bank_head_records.sv:312-316`).
In `mc_store_bank_fifo`, `mc_bank_fifo_store` forms head and head2 from its
queue heads (`mc_bank_fifo_store.sv:1642-1730`) and leaves the last four
fields 0.

**The second meaning of `hit` on a per-bank FIFO store.** For head2,
`mc_bank_fifo_store` does not write a row hit. It writes "the second entry
exists and is on the head's row" (`mc_bank_fifo_store.sv:1687`, `:1721`).
The field name is the same and the meaning is not; the chapter on
`mc_store_bank_fifo` describes how the pick core uses it.

**Who reads a head record.** `mc_scheduler_plane` takes the four records and
the two lookup lanes (`mc_scheduler_plane.sv:434-440`). `mc_sched_blk_mask`
clears `vld` of a record whose slot the streak cap blocks and passes the
rest through (`mc_sched_blk_mask.sv:50-64`). `mc_cmd_arb_bank` reads the
masked records (`mc_cmd_arb_bank.sv:405-411`). `mc_perf_counters` reads the
read head and head2 (`mc_perf_counters.sv:160-161`).

### Constants beside the head record

| Constant | Value | Meaning | Line |
|---|---|---|---|
| `MC_HEAD_ROW_W` | 18 | Row width in the package types | `:139` |
| `MC_HEAD_SLOT_W` | 8 | Slot width: at most 256 entries per direction | `:140` |
| `MC_HEAD_BANK_W` | 4 | Bank width: at most 16 banks | `:205` |
| `MC_SCHED_FRFCFS` | 0 | `SCHED_CORE` value for the per-entry pick core, `mc_cmd_arb_frfcfs` | `:136` |
| `MC_SCHED_BANK_PICK` | 1 | `SCHED_CORE` value for `mc_cmd_arb_bank` | `:137` |
| `MC_LU_ROW_HIT` | 0 | Lookup kind 0: the bank's oldest candidate on the bank's open row | `:225` |
| `MC_LU_N` | 1 | Lookup kinds defined: the number of lookup lanes | `:226` |
| `MC_HX_MORE` | 0 | Per-slot fact: bursts after the record's next one | `:249` |
| `MC_HX_MORE2` | 1 | Per-slot fact: and after the one behind that | `:250` |
| `MC_HX_COLOK` | 2 | Per-slot fact: a column candidate (the read CAM's same-id gate is open) | `:251` |
| `MC_HX_GSOON` | 3 | Per-slot fact: a gated read whose gate opens soon | `:252` |
| `MC_HX_OLDEST` | 4 | Per-slot fact: the oldest live read record of the CAM | `:256` |
| `MC_HX_W` | 5 | Width of the per-slot fact vector | `:257` |

: Table 4.7: Constants of mc_common_pkg (lines of mc_common_pkg.sv)

A lookup lane is one more `mc_head_rec_t` per bank, formed by
`mc_bank_head_records` from the CAM's per-entry flops, and built only where
the `CAM_LOOKUP` bit mask asks (`mc_common_pkg.sv:207-224`). The pick core
takes the `MC_LU_ROW_HIT` lane as a bank's candidate when the bank's head
is not a row hit (`mc_cmd_arb_bank.sv:636`, `:644`). Only `mc_store_cam`
drives the lanes.

The `MC_HX_*` facts are a per-slot vector, `rd_slot_x` and `wr_slot_x`, that
only `mc_store_cam` drives (`mc_store_cam.sv:163-164`, `:463`, `:469`). The
scheduler plane's streak cap reads `MC_HX_COLOK` per entry
(`mc_scheduler_plane.sv:1331`), and the pick core reads `MC_HX_OLDEST` by
slot (`mc_cmd_arb_bank.sv:993`). The pick core takes the other three facts
from the head record's `more`, `more2` and `gsoon` fields, not from the
vector (`mc_common_pkg.sv:231-234`).

`MC_SCHED_FRFCFS` selects a pick core that no controller builds (the
overview's table of how each core fixes the pick core).

## The store events, `mc_store_ev_t` and `mc_rec_ev_t`

A CAM reports what it will do to its entries at the next clock edge, so
that `mc_bank_head_records` can register head records of the state after
the edge (`mc_common_pkg.sv:186-204`).

| Field | Bits | Meaning |
|---|---|---|
| `ins`, `ins_slot`, `ins_bank`, `ins_row` | 1, 8, 4, 18 | A slot becomes schedulable |
| `pop`, `pop_slot` | 1, 8 | A schedulable slot leaves the schedulable set (a read issue, a write commit) |
| `rsync`, `rsync_bank` | 1, 4 | The bank's candidacy changed in a way the records do not model; the records show that bank invalid for one cycle and rebuild |
| `alloc`, `alloc_slot`, `alloc_bank`, `alloc_row` | 1, 8, 4, 18 | An entry is allocated |
| `free`, `free_bank` | 1, 4 | An entry is released |

: Table 4.8: The fields of mc_store_ev_t (81 bits, mc_common_pkg.sv:259-274)

`mc_rec_ev_t` is `mc_store_ev_t` as the field `base`, plus `step`,
`step_slot` and `step_bank`: a burst was issued from a record that stays
because it has more bursts (`mc_rec_pkg.sv:80-85`, 94 bits). A burst issue
is exactly one of `step` and `base.pop` (`mc_rec_pkg.sv:71-79`). The write
CAM raises `base.rsync` when a record runs out of filled write data in the
middle of the record; the read CAM never does (`mc_rec_pkg.sv:112-121`).

`mc_rec_rd_cam` and `mc_rec_wr_cam` drive an `mc_rec_ev_t`
(`mc_rec_rd_cam.sv:206`, `mc_rec_wr_cam.sv:216`), `mc_store_cam` carries
both (`mc_store_cam.sv:293`), and `mc_bank_head_records` reads the base
part on its `ev_i` port (`mc_bank_head_records.sv:211`).
`mc_store_bank_fifo` has no event struct: its store forms the records from
its own queue heads.

Outside the archive, `mc_store_ev_t` appears only as that `base` field and
that port. The two modules that drove it as a type of its own are archived
(the overview's list of archived modules).

## The scheduler knobs, `mc_sched_knobs_t`

The package has no struct named after a CSR. `SCHED_FAIR_CFG` and the other
scheduler registers are CSR names in each controller's register block; the
package's two configuration structs are `mc_sched_knobs_t`, here, and
`mc_mon_cfg_t`, below.

`mc_sched_knobs_t` is 52 bits (`mc_common_pkg.sv:285-310`). Each field has
the name of a build parameter of a pick core. `mc_scheduler_plane` takes it
on `knobs_i` (`mc_scheduler_plane.sv:254`) and reads it only when its
parameter `RUNTIME_POLICY_KNOBS` is 1 (`mc_scheduler_plane.sv:158`); it then
latches the struct at a quiescent point (`mc_scheduler_plane.sv:1099-1205`).
With the parameter 0 the pick core uses its build parameters
(`mc_cmd_arb_bank.sv:599-603`).

| Field | Bits | Read by |
|---|---|---|
| `close_on_drain` | 1 | `mc_cmd_arb_bank` (`:599`) |
| `prepick_ap_last`, `ap_next_row_early`, `ap_guard_same_row`, `pre_early`, `ap_on_conflict`, `ap_drain_open`, `anre_lane`, `ref_early`, `pre_hold_hit`, `rd_prio` | 1 each | only `mc_cmd_arb_frfcfs`, which no controller builds |
| `rd_prio_wr_starve` | 12 | only `mc_cmd_arb_frfcfs` |
| `rd_prio_wr_burst`, `rd_prio_idle` | 8 each | only `mc_cmd_arb_frfcfs` |
| `ap_drain_armed`, `ap_sibling_hold`, `row_fire_stale`, `dir_owns_rows` | 1 each | `mc_cmd_arb_bank` (`:600-603`) |
| `dir_hold_idle` | 8 | `mc_cmd_arb_bank` (`:1328-1329`) |
| `pp_open_drain_arm` | 1 | `mc_page_policy`, through `mc_scheduler_plane.sv:885-894` |

: Table 4.9: The fields of mc_sched_knobs_t

Since memory-controllers MC-063 pumice, scoria and andesite set
`RUNTIME_POLICY_KNOBS` to 1, each from its scheduler settings file
(`CFG_RUNTIME_POLICY_KNOBS`, line 63 of `pumice_sched_cfg.svh`,
`scoria_sched_cfg.svh` and `andesite_sched_cfg.svh`; bound at
`pumice_core.sv:1134`, `scoria_core.sv:1172` and
`andesite_scheduler_plane.sv:659`). Before MC-063 only scoria did.

- pumice and scoria drive the struct from their ports, which their
  register blocks drive (`pumice_core.sv:1048-1070`, `:1159`;
  `scoria_core.sv:907-929`, `:1197`). They drive all of the fields, the
  13 that only `mc_cmd_arb_frfcfs` reads included; in a BANK_PICK build
  those 13 reach no logic.
- andesite takes the knobs as run-time ports of the core and the wrapper,
  each defaulting to the setting of the same name
  (`andesite_core.sv:149`, `:795`; `andesite_scheduler_plane.sv:88-135`);
  `andesite_top` drives them from the register block (`andesite_top.sv:324`)
  since 2026-12-29, so its latch reloads register values.
- granite, gabbro and diorite (`CFG_RUNTIME_POLICY_KNOBS` 0, `diorite_sched_cfg.svh`; bound at `diorite_core.sv:1038`) set the parameter to 0 and leave the struct input
  at its default of 0.

The latch resets to the plane's parameters, not to 0, so a controller
runs its settings from reset until the first quiescent point after a
register write (scheduler plane chapter, "The policy knob latch"; the registers
are in the chapter "Registers").

## The Ocelus types

`mc_event_e` is the 8-bit code of a controller event on the monitor bus
(`mc_common_pkg.sv:320-336`). The code is also the event's bit in the
`core_ev_en` mask. Codes 0x00 to 0x07 are error packets and 0x08 to 0x0F
are debug packets (`mc_common_pkg.sv:315-318`). `mc_monlite` writes them
(`mc_monlite.sv:128`, `:167-172`).

| Name | Code | Event |
|---|---|---|
| `MC_EV_CAL_ERR` | 0x00 | LPDDR2 DQ calibration error |
| `MC_EV_ZQ_OVERDUE` | 0x01 | A ZQ interval expired without a grant |
| `MC_EV_REF_BACKLOG` | 0x02 | The refresh backlog reached its maximum |
| `MC_EV_AW_RAGGED` | 0x03 | A write burst that was not a whole DRAM burst, answered SLVERR |
| `MC_EV_RD_BEAT_LOST` | 0x04 | The read aligner had a beat its consumer did not take |
| `MC_EV_RET_ORPHAN` | 0x05 | Return ring: a beat with no issued ticket, or an issue to an empty ring |
| `MC_EV_DROPPED` | 0x06 | Events lost because the monitor bus was busy (a count) |
| `MC_EV_INIT_DONE` | 0x08 | DRAM init complete |
| `MC_EV_INIT_STATE` | 0x09 | Init sequencer state change |
| `MC_EV_DIR_FLIP` | 0x0A | The bus direction turned |
| `MC_EV_REFRESH` | 0x0B | A refresh accepted by the DFI side |
| `MC_EV_ZQ` | 0x0C | A ZQ command accepted |
| `MC_EV_PAGE_TO_PRE` | 0x0D | A page-policy timeout precharge accepted |
| `MC_EV_STORE_FULL` | 0x0E | The store started refusing pushes |
| `MC_EV_RING_FULL` | 0x0F | The read return ring went full |

: Table 4.10: mc_event_e

Code 0x07 is not defined. Which of these events each controller wires is in
the chapter on `mc_ocelus_plane`.

`mc_mon_cfg_t` (283 bits, `mc_common_pkg.sv:340-361`) is the Ocelus plane's
configuration as a core carries it from its CSR block: seven enables
(`rd_enable`, `wr_enable`, `core_enable`, `error_enable`, `compl_enable`,
`timeout_enable`, `threshold_enable`), `timeout_us` [15:0], `freq_sel`
[3:0], `active_threshold` [15:0], `latency_threshold` [31:0],
`axi_pkt_mask` [15:0], `core_ev_en` [15:0], `err_select` [15:0], the trace
window `base_addr` and `limit_addr` [31:0] with `flush_watermark` [15:0],
and the error window `err_base_addr` and `err_limit_addr` [31:0] with
`err_flush_watermark` [15:0].

`mc_mon_stat_t` (112 bits, `mc_common_pkg.sv:363-371`) is the plane's
status: seven 16-bit counts, `err_rec_count`, `rd_error_count`,
`wr_error_count`, `rd_compl_count`, `wr_compl_count`, `core_error_count`
and `dropped_count`.

Both structs appear only on core and top-level ports (for example
`granite_core.sv:248-256`). `mc_ocelus_plane` itself takes the fields as
separate ports.

## The performance counter types

| Type | Bits | Lines | Written by | Read by |
|---|---|---|---|---|
| `mc_pick_evt_t` | 53 | `:439-449` | `mc_scheduler_plane`, `pick_evt_o` (`mc_scheduler_plane.sv:515`, `:2026-2034`) | `mc_perf_counters` (`mc_perf_counters.sv:159`) |
| `mc_perf_stat_t` | 512 | `:379-395` | the core, from `mc_perf_counters`' snapped outputs | the controller's `PERF_*` CSRs |
| `mc_age_evt_t` | 36 | `:400-414` | `mc_bank_fifo_store`, `age_evt_o` (`mc_bank_fifo_store.sv:318`) | `mc_age_perf_counters` (`mc_age_perf_counters.sv:92`) |
| `mc_age_perf_stat_t` | 344 | `:418-432` | `mc_age_perf_counters`, `stat_o` (`mc_age_perf_counters.sv:95`) | the controller's `PERF_AGE_*` CSRs |

: Table 4.11: The performance counter types (lines of mc_common_pkg.sv)

`mc_pick_evt_t` is the command the scheduler fired, at its pick and not at
the output of the release line: `vld`, `op` (`dram_op_e`), `ap`, `bank`
[3:0], `row` [17:0] for the main lane, and `act2`, `pre2`, `bank2`, `row2`
for the row lane beside it (`mc_common_pkg.sv:434-449`).

`mc_perf_stat_t` holds `cycles` [47:0]; the command counts `cmd_rd`,
`cmd_rda`, `cmd_wr`, `cmd_wra`, `cmd_act`, `cmd_pre` [31:0]; the row
outcomes `row_hit`, `row_empty`, `row_conflict` [31:0]; `ar_stall` [31:0];
`rdq_occ_sum` [47:0] and `rdq_occ_max` [15:0]; `rd_lat_sum` [47:0] and
`rd_lat_cnt` [31:0].

`mc_age_evt_t` holds, per cycle, the pushes into a bank queue with the
depth the queue already had (`rq_push`, `rq_push_depth` [5:0], `wq_push`,
`wq_push_depth` [5:0]), the depth of the deepest queue per direction
(`rq_depth`, `wq_depth` [5:0]), and the age facts of a retirement (`ret`,
`ret_at0`, `ret_h2_at0`, `h2_any0`, `heads0` [5:0]).

`mc_age_perf_stat_t` holds eight 32-bit counts (`ret`, `ret_ooo`,
`ret_none0`, `ret_tie`, `cyc_any0`, `cyc_multi0`, `ret_h2_0`, `cyc_h2_0`),
three 8-bit maxima (`heads0_max`, `wq_depth_max`, `rq_depth_max`) and two
32-bit counts of pushes over a threshold (`wq_over`, `rq_over`).

The two age types exist only for the per-bank FIFO store, so only granite
and gabbro drive them. What each counter counts is in the chapter on
`mc_perf_counters`.

## Definitions that nothing built reads

No definition of either package serves only archived modules. The
following definitions are read by nothing that a controller builds today.

| Definition | State |
|---|---|
| `decoded_addr_t` | No signal or port of this type in any module |
| `is_read_op`, `has_auto_pre` | Called by no module |
| `OP_SREFX`, `OP_DPDE` | Named only in the package |
| `BANK_RD_BUSY`, `BANK_REFRESHING` | Named only in the package |
| `MC_SCHED_FRFCFS` | Selects `mc_cmd_arb_frfcfs`; every core fixes `SCHED_CORE` at BANK_PICK |
| The 13 `mc_sched_knobs_t` fields from `prepick_ap_last` to `rd_prio_idle` | Read only by `mc_cmd_arb_frfcfs` |
| `mc_store_ev_t` as a type of its own | Driven on its own only by the archived pooled CAMs; live as `mc_rec_ev_t.base` |

: Table 4.12: Definitions read by nothing built

## Related documents

- The design note of the record store:
  [mc_record_store.md](../../../common-ip/docs/mc_record_store.md).
- What moved into the package from the controllers' packages:
  [mc_common_pkg_knobs.md](../../../common-ip/docs/mc_common_pkg_knobs.md).
- The memory-type encoding:
  [01_mem_ctrl_pkg.md](../../../common-ip/docs/01_mem_ctrl_pkg.md).

These three notes predate the single axi4-plane and were not re-checked for
this book.

## Open questions and stale comments

1. **The head record's comment says it carries no hit flag; the type has
   one.** `mc_common_pkg.sv:131-134` lists "any hit/miss flag" among what
   is not in the record on purpose. The struct has `hit` at
   `mc_common_pkg.sv:166`, with a comment that explains why it is computed
   in the store.
2. **`hit` has two meanings on a per-bank FIFO store.** For head2,
   `mc_bank_fifo_store` writes "the second entry is on the head's row"
   into `hit` (`mc_bank_fifo_store.sv:1687`, `:1721`). The package comment
   describes one meaning only.
3. **The package header names the research controllers only**
   (`mc_common_pkg.sv:8-9`). granite and gabbro import it too.
4. **`mc_common_pkg.sv:136` calls `mc_cmd_arb_frfcfs` "the research core".**
   No research controller builds it.
5. **The `mc_store_ev_t` comment still describes write merges**
   (`mc_common_pkg.sv:194-202`: "a non-merge fill", "a write merge's first
   / last beat", "a merge-built write CAM"). No storage-plane builds a
   merge.
6. **`mc_rec_pkg.sv:17-21` gives as the reason for a separate package that
   "every existing block (mc_rd_cmd_cam, mc_wr_data_cam, granite, gabbro,
   scoria)" compiles `mc_common_pkg` without the record types.** The two
   CAMs are archived, and granite, gabbro and scoria now compile
   `mc_rec_pkg` through the axi4-plane. Whether the two packages should
   stay separate is a question for the Micro Architect.
7. **The definitions in Table 4.12.** Whether the unused enum members, the
   two unused helpers, `decoded_addr_t` and the 13 knob fields stay in the
   package depends on whether `mc_cmd_arb_frfcfs` stays in the tree.
8. **Table 4.1 does not say which memory types a controller can build.**
   Its last column is a search for the name. Which LP values a controller
   builds and has run is in each controller's book.
