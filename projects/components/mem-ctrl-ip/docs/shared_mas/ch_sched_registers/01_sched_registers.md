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


# The scheduler register block

The scheduler register block is the set of control registers that reach `mc_scheduler_plane` and the page policy inside it. It is defined once, in `common-ip/regs/mc_sched_csr.rdl`, as SystemRDL register types. Each controller's register map includes that file and places the registers it builds at the offsets given here. Six controllers have a map: pumice (`pumice_csr`), scoria (`scoria_csr`), andesite (`andesite_csr`), granite (`granite_csr`), gabbro (`gabbro_csr`) and diorite (`diorite_csr`). andesite's and diorite's maps were added on 2026-12-29 (`research-ip/andesite-ddr4-lpddr4/regs/andesite_csr.rdl:64` and `perf-efficient-ip/diorite-ddr4-lpddr4/regs/diorite_csr.rdl` include the shared file); neither DDR4 controller has a board, so no register of theirs has been written on hardware.

**This chapter is shared.** It describes the block once, and it is the same chapter in every controller's book (the Micro Architect, 2026-12-27: a block built the same way by several controllers has one set of Markdown files and one set of figures). Each book's own register chapter gives the rest of that controller's map, which of these fields are live in that build, and where each field is wired. The plane the registers drive is in [the scheduler plane chapter](../ch_scheduler_plane/01_scheduler_plane.md).

Every offset, bit range, access and reset in this chapter was read from the generated register maps in the working tree of 2026-12-28, and for andesite and diorite of 2026-12-29 (`<controller>/regs/generated/<controller>_csr_regmap.py` and `regs/generated/docs/<controller>_csr.md`), which are generated from the RDL by `bin/peakrdl_generate.py`. The block was introduced by memory-controllers MC-063.

## Block diagram

### Figure SR.1: One path from the settings file and the register block to the plane

![Scheduler settings path](../assets/graphviz/sched_settings_path.png)

**Source:** [sched_settings_path.dot](../assets/graphviz/sched_settings_path.dot)

Read it from the top. The settings file gives three things: the plane's build parameters, the reset values of the knob latch, and the reset value of every register field that has a setting (a test holds the last one). A host write changes a register. The knob fields and the read-priority fields go through the knob latch on the controllers that build it and are taken only at a quiet point; the other fields reach the pick core directly.

## The rules

The Micro Architect's rules for the block (2026-12-28):

1. **A register exists only where its feature is built.** A controller's map carries a register only when the controller builds what the register controls.
2. **Same name, same offset, same fields.** Where a register exists, its name, its offset and its field layout are the same in every map.
3. **An unbuilt register leaves a hole.** The offset stays empty in that map, and nothing else may be placed there. So an offset means the same register in every controller, and no map puts a different register at an offset another map uses.
4. **A reset is the controller's setting.** Every reset value is a parameter of the register type. A map sets it to the controller's `CFG_*` setting in `<controller>_sched_cfg.svh`, or to the controller's own value where no setting exists.

The last clause of rule 3 holds across the whole of the maps, not only for this block: on 2026-12-28 no offset in any of the four maps of that day carried two different register names, and the alignment test holds the same rule over all six maps since 2026-12-29 (`common-ip/dv/tests/macro/test_mc_sched_cfg_alignment.py:122-125`). Outside this block the field layouts of some shared registers still differ; the alignment test lists each such field with its reason. Four such differences that followed from neither the technology nor the class were converged on 2026-12-28: gabbro's `DFI_PHASE` phase fields (now 3 bits, as in the other three maps), gabbro's `REF_STATS_POSTPONE` and `REF_STATS_PULLIN` (now 32-bit fields, as scoria's), and `DFI_PHASE.gear_ratio` (read-only and driven by the build in all four maps). `PHY_TIMING.memtype` stays a read-only 0 on gabbro, which has no memory-type input, and read / write elsewhere. `common-ip/dv/tests/macro/test_mc_sched_cfg_alignment.py` checks rules 2, 3 and 4, and each controller's `test_<controller>_csr_map` checks its own map against the table below.

## The registers

| Register | Offset | pumice | scoria | andesite | granite | gabbro | diorite |
|---|---|---|---|---|---|---|---|
| `SCHED_POLICY` | 0x068 | yes | yes | yes | yes | yes | yes |
| `SCHED_WR_WM` | 0x06C | yes | yes | yes | yes | yes | yes |
| `PAGE_POLICY_CFG` | 0x070 | yes | yes | yes | yes | yes | yes |
| `PAGE_TIMEOUT_CFG` | 0x074 | yes | yes | yes | yes | yes | yes |
| `TIMINGS_RP_AP` | 0x078 | yes | yes | yes | yes | yes | yes |
| `SCHED_DIR_RP` | 0x194 | yes | yes | yes | yes | yes | yes |
| `SCHED_KNOBS` | 0x1A0 | yes | yes | yes | hole | hole | hole |
| `SCHED_FR_DIR` | 0x1A4 | yes | yes | yes | hole | hole | hole |
| (empty) | 0x1A8 | hole | hole | hole | hole | hole | hole |
| `SCHED_FAIR_CFG` | 0x1AC | yes | yes | yes | hole | hole | hole |
| `SCHED_DIR_ADAPT` | 0x1D0 | yes | yes | yes | hole | hole | hole |
| `SCHED_DIR_STARVE` | 0x1D4 | yes | yes | yes | hole | hole | hole |

: Table SR.1: The scheduler register block: offsets, and where each register is built

andesite places all eleven (`andesite_csr.rdl:462-536`) and `andesite_top` wires every field of them to `andesite_core` (`research-ip/andesite-ddr4-lpddr4/rtl/top/andesite_top.sv:419-468`). diorite places the six perf-efficient registers and `diorite_top_geared` wires them to `diorite_core` (`perf-efficient-ip/diorite-ddr4-lpddr4/rtl/top/diorite_top_geared.sv:722-750`, `:809-810`), with one exception: `SCHED_POLICY.dual_issue` is in diorite's map but `diorite_core` ties the plane's `dual_issue_en_i` to `CFG_DUAL_ISSUE`, 0 (`diorite_core.sv:1061`), so the bit is stored and read back and has no effect.

The five research-class registers are holes on granite, gabbro and diorite because the perf-efficient class does not build the knob latch (`CFG_RUNTIME_POLICY_KNOBS` 0), the adaptive direction switch (`CFG_DIR_ADAPT` 0) or the streak cap (`CFG_HAS_STREAK_CAP` 0). Offset 0x1A8 is empty in every map: scoria's `SCHED_BANK_DIR` sat there until MC-063 and is now `SCHED_DIR_RP` at 0x194.

Every field is read-write unless the tables say otherwise. Bits not listed are reserved and read 0.

### `SCHED_POLICY`, 0x068

| Bits | Field | Reset: pumice | scoria | andesite | granite | gabbro | diorite | Meaning |
|---|---|---|---|---|---|---|---|---|
| [1:0] | `order_mode` | 0 | 0 | 0 | 0 | 0 | 0 | Pick order of the per-entry core: 0 build default, 1 in order, 2 FR-FCFS, 3 age threshold. Not read by a BANK_PICK build |
| [3:2] | `prio_sub` | 0 | 0 | 0 | 0 | 0 | 0 | Priority sub-policy of the per-entry core. Not read by a BANK_PICK build |
| [5:4] | `row_sel` | 0 | 0 | 0 | 0 | 0 | 0 | Row-arbiter select of the per-entry core. Not read by a BANK_PICK build |
| [7:6] | `col_sel` | 0 | 0 | 0 | 0 | 0 | 0 | Column-arbiter select of the per-entry core. Not read by a BANK_PICK build |
| [9:8] | `access_pref` | 0 | 0 | 0 | 0 | 0 | 0 | Class preference of the per-entry core. Not read by a BANK_PICK build |
| [11] | `qos_en` | 0 | 0 | 0 | 0 | 0 | 0 | AxQOS in the pick, per-entry core only. Not read by a BANK_PICK build |
| [12] | `dual_issue` | 1 | 1 | 0 | 1 | 1 | 0 | Row lane enable: a demand ACT or PRE rides the DFI word beside a column, on `DFI_PHASE.row_phase`. Reset is `CFG_DUAL_ISSUE`. No effect on andesite and diorite: neither builds the lane (`mc_dfi_4p0_plane` has no row lane, memory-controllers MC-066) |
| [13] | `fast_rd_release` | 1 | 1 | 1 | 1 | 1 | 1 | Fast read release enable (`fast_rd_en_i`). Reset is `CFG_FAST_RD_RELEASE` |
| [14] | `fast_rearm_span` | 1 | 1 | 1 | 1 | 1 | 1 | Fast release re-arm rule: 1 the span rule, 0 the idle-run rule (`fast_rearm_span_i`). Reset is `CFG_FAST_REARM_SPAN` |
| [23:16] | `age_thresh` | 0 | 0 | 0 | 4 | 4 | 4 | Age threshold, read by a store that keeps an age (the pool age of `mc_store_bank_fifo`). Differs by class |
| [24] | `dir_mode` | 1 | 1 | 1 | 0 | 0 | 0 | Direction register mode: 0 symmetric (both directions capped at `SCHED_WR_WM.wr_batch_max`), 1 read priority (bounds in `SCHED_DIR_RP`). Reset is `CFG_RD_PRIO_EN`; differs by class |

: Table SR.2: `SCHED_POLICY` fields

Register reset: 0x01007000 on pumice and scoria, 0x01006000 on andesite, 0x00047000 on granite and gabbro, 0x00046000 on diorite.

**The row lane at reset.** `dual_issue` resets 1 in the four DDR2 and DDR3 maps, but the lane does not run out of reset. Each core enables the lane only when `DFI_PHASE.row_phase` differs from both `rd_phase` and `wr_phase` and one column command is packed per DFI word, and the three phase fields all reset 0. The lane starts when the host programs a row phase clear of the column phases. pumice and granite also require DDR2, and scoria DDR3, in `PHY_TIMING.memtype`. andesite and diorite reset the bit 0 and have no lane to start: on andesite the bit reaches the plane, whose `DUAL_ISSUE` parameter is 0, and on diorite it is not wired (above).

### `SCHED_WR_WM`, 0x06C

| Bits | Field | Access | Reset: pumice | scoria | andesite | granite | gabbro | diorite | Meaning |
|---|---|---|---|---|---|---|---|---|---|
| [7:0] | `wr_high_wm` | rw | 2 | 2 | 2 | 2 | 2 | 2 | Write-drain start watermark of the per-entry core. Not read by a BANK_PICK build |
| [15:8] | `wr_low_wm` | rw | 1 | 1 | 1 | 1 | 1 | 1 | Write-drain stop watermark of the per-entry core. Not read by a BANK_PICK build |
| [23:16] | `wr_batch_max` | rw on pumice, scoria and andesite; read-only on granite, gabbro and diorite | 16 | 16 | 16 | 255 | 255 | 255 | Direction batch cap of the symmetric direction register (`dir_mode` 0): columns in one direction before the bus is offered to the other. 0 is no cap. On the perf-efficient class the cap is a build constant and the field reads it |

: Table SR.3: `SCHED_WR_WM` fields

Register reset: 0x00100102 on pumice, scoria and andesite, 0x00FF0102 on granite, gabbro and diorite.

### `PAGE_POLICY_CFG`, 0x070

| Bits | Field | Reset: pumice | scoria | andesite | granite | gabbro | diorite | Meaning |
|---|---|---|---|---|---|---|---|---|
| [2:0] | `policy_mode` | 3 | 3 | 3 | 4 | 4 | 4 | Page policy mode: 0 build default, 1 static open, 2 static close, 3 fixed open, 4 hybrid (drain close plus idle timeout); 5 to 7 are retired and act as 0. Differs by class |

: Table SR.4: `PAGE_POLICY_CFG` fields

### `PAGE_TIMEOUT_CFG`, 0x074

| Bits | Field | Reset: pumice | scoria | andesite | granite | gabbro | diorite | Meaning |
|---|---|---|---|---|---|---|---|---|
| [7:0] | `tr_init` | 0 | 0 | 0 | 2 | 2 | 2 | Idle controller cycles a row is held open before the page policy asks for a PRE, in mode 3 and for the rows mode 4 does not auto-precharge. 0 is no idle timer. Differs by class |

: Table SR.5: `PAGE_TIMEOUT_CFG` fields

### `TIMINGS_RP_AP`, 0x078

| Bits | Field | Reset: pumice | scoria | andesite | granite | gabbro | diorite | Meaning |
|---|---|---|---|---|---|---|---|---|
| [7:0] | `tRP_AP_RD` | 15 | 3 | 3 | 15 | 3 | 3 | tRP the bank timer reloads after the self-close of a read with auto-precharge, controller cycles, enforced as exactly N |
| [15:8] | `tRP_AP_WR` | 15 | 3 | 3 | 15 | 3 | 3 | The same after a write with auto-precharge |

: Table SR.6: `TIMINGS_RP_AP` fields

The reset is the map's own tRP reset, 15 on the DDR2 maps and 3 on the DDR3 and DDR4 maps, so an unprogrammed register is the shared tRP. Register reset: 0x00000F0F on pumice and granite, 0x00000303 on scoria, gabbro, andesite and diorite.

### `SCHED_DIR_RP`, 0x194

| Bits | Field | Reset (all six) | Meaning |
|---|---|---|---|
| [11:0] | `wr_starve` | 512 | Write starvation bound, controller cycles: with read priority on, the direction register turns to writes when a write head has waited this long with no write column. 0 is never. Reset is `CFG_WR_STARVE` |
| [23:16] | `wr_burst` | 128 | Write hold cap, columns: a write hold gives the bus back to waiting reads after this many write columns. 0 is no cap. Reset is `CFG_WR_BURST` |

: Table SR.7: `SCHED_DIR_RP` fields

Read only when `SCHED_POLICY.dir_mode` is 1. Register reset: 0x00800200.

### `SCHED_KNOBS`, 0x1A0 (pumice, scoria and andesite)

| Bits | Field | Reset | Setting | Meaning |
|---|---|---|---|---|
| [0] | `close_on_drain` | 1 | `CFG_CLOSE_ON_DRAIN` | The last same-row column carries auto-precharge. Read by BANK_PICK |
| [1] | `fr_prepick_ap_last` | 0 | `CFG_PREPICK_AP_LAST` | Per-entry core only |
| [2] | `fr_ap_next_row_early` | 1 | `CFG_AP_NEXT_ROW_EARLY` | Per-entry core only |
| [3] | `fr_ap_guard_same_row` | 1 | `CFG_AP_GUARD_SAME_ROW` | Per-entry core only |
| [4] | `fr_pre_early` | 1 | `CFG_PRE_EARLY` | Per-entry core only |
| [5] | `fr_ap_on_conflict` | 1 | `CFG_AP_ON_CONFLICT` | Per-entry core only |
| [6] | `fr_ap_drain_open` | 0 | `CFG_FR_AP_DRAIN_OPEN` | Per-entry core only |
| [7] | `fr_anre_lane` | 1 | `CFG_FR_ANRE_LANE` | Per-entry core only |
| [8] | `fr_ref_early` | 1 | `CFG_FR_REF_EARLY` | Per-entry core only |
| [9] | `fr_pre_hold_hit` | 1 | `CFG_FR_PRE_HOLD_HIT` | Per-entry core only |
| [10] | `fr_rd_prio` | 1 | `CFG_FR_RD_PRIO` | Per-entry core only; thresholds in `SCHED_FR_DIR` |
| [11] | `pp_open_drain_arm` | 1 | `CFG_PP_OPEN_DRAIN_ARM` | The page policy's drain-close predictor also arms in page mode 0 |
| [16] | `bank_ap_drain_armed` | 1 | `CFG_BANK_AP_DRAIN_ARMED` | BANK_PICK `AP_DRAIN_ARMED` |
| [17] | `bank_ap_sibling_hold` | 1 | `CFG_BANK_AP_SIBLING_HOLD` | BANK_PICK `AP_SIBLING_HOLD` |
| [18] | `bank_row_fire_stale` | 1 | `CFG_BANK_ROW_FIRE_STALE` | BANK_PICK `ROW_FIRE_STALE` |
| [19] | `bank_dir_owns_rows` | 0 | `CFG_DIR_OWNS_ROWS` | BANK_PICK `DIR_OWNS_ROWS`: the bus direction may close the other direction's row |
| [31:24] | `bank_dir_hold_idle` | 0 | `CFG_DIR_HOLD_IDLE` | BANK_PICK `DIR_HOLD_IDLE`: hold the direction on a queued head this many idle cycles; 0 is off |

: Table SR.8: `SCHED_KNOBS` fields

The resets are the same on pumice, scoria and andesite. Register reset: 0x00070FBD. Bits [15:12] and [23:20] are reserved; bit 20 was scoria's `bank_rd_prio` until MC-063, and the read-priority enable is now `SCHED_POLICY.dir_mode` in every map.

### `SCHED_FR_DIR`, 0x1A4 (pumice, scoria and andesite)

| Bits | Field | Reset | Setting | Meaning |
|---|---|---|---|---|
| [11:0] | `wr_starve` | 512 | `CFG_FR_WR_STARVE` | Per-entry core's read priority: cycles a write may wait |
| [23:16] | `wr_burst` | 128 | `CFG_FR_WR_BURST` | Per-entry core's read priority: write columns per hold |
| [31:24] | `dir_idle` | 32 | `CFG_FR_DIR_IDLE` | Per-entry core's read priority: idle cycles before the other side takes the bus |

: Table SR.9: `SCHED_FR_DIR` fields

Not read by a BANK_PICK build, whose read priority is `SCHED_POLICY.dir_mode` with `SCHED_DIR_RP`. Register reset: 0x20800200.

### `SCHED_FAIR_CFG`, 0x1AC (pumice, scoria and andesite)

| Bits | Field | Reset | Setting | Meaning |
|---|---|---|---|---|
| [0] | `streak_en` | 1 | `CFG_HAS_STREAK_CAP` | Streak cap enable (`fair_en_i`) |
| [1] | `bc4_otf` | 0 | none | scoria only (DDR3); the bit is absent on pumice and andesite and reads 0. Reserved encoding: 1 switches the streak cap off; BC4 on the fly is not implemented |
| [15:8] | `streak_cap` | 32 | `CFG_FAIR_CAP` | Streak cap value (`fair_cap_i`): the same-row streak after which the waiting other-id requests are served as a batch; 0 is off. The counting rule is in the scheduler plane chapter, section "The streak cap" |

: Table SR.10: `SCHED_FAIR_CFG` fields

**DDR3 against DDR4.** `bc4_otf` is the only field of the scheduler block that a technology adds, and it is DDR3 only. The register-map checker holds it as `DDR3_ONLY` and applies it to the DDR3 tuple `DDR3 = ("scoria", "gabbro")` (`common-ip/dv/tbclasses/mc_sched_suite_checks.py:52`, `:280`, `:339`); andesite and diorite are deliberately not in that tuple and get none of their own, because the block has no DDR4-only field, so a DDR4 map is checked as a DDR2 one is (the comment at `:48-51`). The checker's `CLASS` table puts andesite in the research class and diorite in the perf-efficient class (`:46-47`). What differs between DDR4 and the other technologies in the scheduler settings is therefore not a register: it is the `DRIFT` lines of the settings files (`CFG_NUM_ENTRIES` on diorite, `CFG_DUAL_ISSUE` on both), listed in [the scheduler plane chapter](../ch_scheduler_plane/01_scheduler_plane.md).

Register reset: 0x00002001 on all three.

### `SCHED_DIR_ADAPT`, 0x1D0 (pumice, scoria and andesite)

| Bits | Field | Reset | Setting | Meaning |
|---|---|---|---|---|
| [0] | `en` | 1 | `CFG_DIR_ADAPT` | Adaptive direction switch enable (`dir_adapt_en_i`) |
| [1] | `close_excl` | 0 | none | 1: the holder closes the other side's row only while it has no column request in any bank (`dir_close_excl_i`) |
| [7:4] | `close` | 0 | none | Own-column drought, cycles, after which a blocked holder may close a row the other direction holds open (`dir_close_i`); 0 is at once |
| [13:8] | `wr_hi` | 0 | `CFG_DIR_WR_HI` | Write depth that forces the writes; 0 is no watermark |
| [21:16] | `wr_lo` | 4 | `CFG_DIR_WR_LO` | Write depth that releases a watermark drain |
| [31:24] | `idle` | 32 | `CFG_DIR_IDLE` | Own-column drought before a switch, cycles; raised to the turnaround |

: Table SR.11: `SCHED_DIR_ADAPT` fields

Register reset: 0x20040001 on all three.

### `SCHED_DIR_STARVE`, 0x1D4 (pumice, scoria and andesite)

| Bits | Field | Reset | Setting | Meaning |
|---|---|---|---|---|
| [11:0] | `starve` | 128 | `CFG_DIR_STARVE` | Cycles the waiting direction may hold live work with no column before it takes the bus; 0 is no bound |

: Table SR.12: `SCHED_DIR_STARVE` fields

Register reset: 0x00000080 on all three.

## When a write takes effect

| Fields | pumice, scoria, andesite | granite, gabbro, diorite |
|---|---|---|
| `SCHED_KNOBS`, `SCHED_FR_DIR` | At the next quiet point of the scheduler: the first cycle outside a refresh or ZQCS window after 512 consecutive controller cycles with no queued demand and no command other than a refresh or a ZQCS | Not built |
| `SCHED_POLICY.dir_mode`, `SCHED_DIR_RP` | At the next quiet point, through the same latch | Directly. Static configuration: change only while the controller is idle |
| `SCHED_DIR_ADAPT`, `SCHED_DIR_STARVE` | Directly (not through the latch). Change only while the controller is idle | Not built |
| `SCHED_FAIR_CFG` | Immediately | Not built |
| `SCHED_POLICY.fast_rd_release`, `.fast_rearm_span` | Directly, and safe under traffic: the path is timed | Directly, and safe under traffic: the path is timed |
| `SCHED_POLICY.dual_issue`; `SCHED_WR_WM`; `PAGE_POLICY_CFG`; `PAGE_TIMEOUT_CFG`; `TIMINGS_RP_AP` | Directly. Static configuration: change only while the controller is idle (`dual_issue` has no effect on andesite) | Directly. Static configuration: change only while the controller is idle (`dual_issue` is not wired on diorite) |

: Table SR.13: When a write to the scheduler register block takes effect

On pumice, scoria and andesite the knob latch holds its reset values, which are the same settings the registers reset to, until the first quiet point. So a host that programs `SCHED_KNOBS`, `SCHED_POLICY.dir_mode` or `SCHED_DIR_RP` must leave the controller idle for about 512 cycles before traffic, or the first traffic runs under the reset values.

What restarts the 512 count: a store entry valid or pending in either direction, and any command of the pick core except a periodic refresh (REF, REFPB) or a ZQCS: an ACT, a column, a precharge of any kind, an init or mode-register command, a maintenance command. What does not: a periodic refresh or a ZQCS. The count runs through those, and the write is held while one is offered and for its own window behind it, tRFC (`t_rfc`) after a refresh and tZQCS after a ZQCS. So on an idle controller a write is taken at the first cycle outside a refresh or ZQCS window after 512 demand-free cycles, at any refresh interval. Before memory-controllers BUG-023 a refresh also restarted the count, and with a refresh interval of 512 controller cycles or less (a 7.8 us interval at 50 MHz is 390, a 3.9 us interval at 75 MHz is 292) the write was never taken: the register read back the new value and the scheduler ran on the old one. The latch is described in [the scheduler plane chapter](../ch_scheduler_plane/01_scheduler_plane.md), section "The policy knob latch".

**Which register paths are timed (memory-controllers ISSUE-033).** The board constraint files treat a configuration register as a false path, so a field marked "change only while the controller is idle" above must not be written under traffic: the logic that reads it may see a half-changed value for a cycle. Two groups are timed paths instead, in all four board builds since 2026-12-28 (andesite and diorite have no board build and no constraint file, so neither statement has been applied to them):

- `SCHED_POLICY.fast_rd_release` and `.fast_rearm_span`. They feed the arm term of `mc_cmd_release` combinationally, and that term drives the token shift register, the token count and the fast flag in the same cycle; an untimed change could let them disagree and lose or double a release token. Timed, a write reaches all three in one cycle.
- On pumice and scoria, every input of the knob latch: `SCHED_KNOBS`, `SCHED_FR_DIR`, `SCHED_DIR_RP` and `SCHED_POLICY.dir_mode`. Once quiet, the latch copies its inputs in any idle cycle, so an untimed write could be frozen half-changed if demand arrived within the settling time of the write. The path is register to register.

## Resets that differ between maps

Inside a class every reset of the block is the same, with two technology exceptions: `TIMINGS_RP_AP`, and `SCHED_POLICY.dual_issue`, which is 0 on the two DDR4 maps. Between the classes five fields differ by design. Four are entries of the alignment test's `RESET_DRIFT` table; the fifth, `SCHED_POLICY.dir_mode`, has no entry there because it resets to a setting, `CFG_RD_PRIO_EN`, whose value differs between the classes.

| Field | pumice | scoria | andesite | granite | gabbro | diorite | Why |
|---|---|---|---|---|---|---|---|
| `SCHED_POLICY.age_thresh` | 0 | 0 | 0 | 4 | 4 | 4 | Class: the perf-efficient store has a pool age |
| `SCHED_POLICY.dir_mode` | 1 | 1 | 1 | 0 | 0 | 0 | Class: `CFG_RD_PRIO_EN` |
| `SCHED_POLICY.dual_issue` | 1 | 1 | 0 | 1 | 1 | 0 | Technology: `CFG_DUAL_ISSUE` is 0 on the DDR4 controllers, whose DFI 4.0 plane has no row lane (MC-066) |
| `SCHED_WR_WM.wr_batch_max` | 16 | 16 | 16 | 255, read-only | 255, read-only | 255, read-only | Class: the perf-efficient cap is a build constant |
| `PAGE_POLICY_CFG.policy_mode` | 3 | 3 | 3 | 4 | 4 | 4 | Class: fixed open against hybrid |
| `PAGE_TIMEOUT_CFG.tr_init` | 0 | 0 | 0 | 2 | 2 | 2 | Class: the hybrid policy's idle timeout; the research class closes on drain and runs no timer |
| `TIMINGS_RP_AP.tRP_AP_RD`, `.tRP_AP_WR` | 15 | 3 | 3 | 15 | 3 | 3 | Technology: the map's own tRP reset |

: Table SR.14: Scheduler block resets that differ between the six maps

## What MC-063 changed

Old and new values, from the generated maps before (commit `28a9e041e`) and after. This section is the record of 2026-12-28, when four maps existed; andesite's and diorite's maps were written to the converged block on 2026-12-29 and have no "before".

| Controller | Item | Before | After |
|---|---|---|---|
| granite, gabbro | `TIMINGS_RP_AP` offset | 0x050 | 0x078 |
| granite, gabbro | `SCHED_POLICY.fast_rd_release` [13], `.fast_rearm_span` [14] | no fields (tied to the settings) | fields, reset 1 and 1 |
| granite | `SCHED_POLICY` reset | 0x00041000 | 0x00047000 |
| gabbro | `SCHED_POLICY.dual_issue` reset | 0 | 1 |
| gabbro | `SCHED_POLICY` reset | 0x00040000 | 0x00047000 |
| scoria | `SCHED_BANK_DIR` at 0x1A8 | `wr_starve` [11:0], `wr_burst` [23:16] | renamed `SCHED_DIR_RP`, at 0x194, same fields and resets |
| scoria | read priority enable | `SCHED_KNOBS.bank_rd_prio` [20], reset 1 | `SCHED_POLICY.dir_mode` [24], reset 1 |
| scoria | `SCHED_KNOBS` reset | 0x00170FBD | 0x00070FBD |
| scoria | `SCHED_FAIR_CFG` layout | `bc4_otf` [0], `streak_en` [1], reset 0x00002002 | `streak_en` [0], `bc4_otf` [1], reset 0x00002001 |
| scoria | `SCHED_POLICY.dual_issue` reset | 0 | 1 |
| scoria | `SCHED_POLICY.fast_rearm_span` [14] | no field | field, reset 1 |
| scoria | `SCHED_POLICY` reset | 0x00002000 | 0x01007000 |
| scoria | `PAGE_TIMEOUT_CFG.tr_init` reset | 2 | 0 |
| scoria | `SCHED_DIR_ADAPT` 0x1D0, `SCHED_DIR_STARVE` 0x1D4 | not in the map (thresholds tied to the settings) | registers |
| pumice | `SCHED_POLICY.dir_mode` [24] | no field (read priority a build parameter) | field, reset 1 |
| pumice | `SCHED_POLICY` reset | 0x00007000 | 0x01007000 |
| pumice | `SCHED_DIR_RP` 0x194, `SCHED_KNOBS` 0x1A0, `SCHED_FR_DIR` 0x1A4 | not in the map (build parameters) | registers; pumice builds the knob latch |

: Table SR.15: The scheduler register block before and after MC-063

Registers outside this block moved in the same step so that no offset carries two names; each book's register chapter lists its own. scoria and gabbro: `WRLVL_STATUS0` 0x0E0 to 0x0F4, `WRLVL_STATUS1` 0x0E4 to 0x0F8, `ZQ_OBS_INTERVAL` 0x0E8 to 0x0FC (the DDR2 maps have `CAL_MRR40_DATA` at 0x0E0 to 0x0EC), `REF_STATS_POSTPONE` 0x184 to 0x1D8 and `REF_STATS_PULLIN` 0x188 to 0x1DC (the DDR2 maps have `LP_MR2_OP` and `LP_MR3_OP` there). scoria: `STALL_ZQ` 0x180 to 0x1E0 (`LP_MR1_OP` in the DDR2 maps).

Anything that addresses these registers by offset must be rebuilt against the regenerated maps. Access by name through the generated `*_csr_regmap.py` follows the move without a change.

## The DDR4 maps beside the others

The scheduler block above sits at the same offsets in all six maps. The rest of the two DDR4 maps is not part of this block, but three facts matter to a host that reads several controllers. All three were read from the generated maps (`regs/generated/<controller>_csr_regmap.py`) and the RDL of 2026-12-29.

| Item | andesite | diorite |
|---|---|---|
| `ID.module_id` (0xFF0, bits [31:24]) | 0xD5 (`ID` resets 0xD5020001, `n_phases` 2; `andesite_csr.rdl:838`) | 0xD6 (`ID` resets 0xD6040001, `n_phases` 4; `diorite_csr.rdl:1039`) |
| DDR4 and LPDDR4 registers, 0x240 to 0x2A0 | `MR4` 0x240, `MR5` 0x244, `MR6` 0x248, `TIMINGS_BG_LS` 0x24C, `REF_FGR_CFG` 0x250, `TIMINGS_RFC_FGR` 0x254, `INIT_TIMING3` 0x258, `ZQ_LP4_CFG` 0x25C, `RDLVL_*` 0x260 to 0x278, `CATRN_*` 0x280 to 0x298, `MR_DECODE` 0x2A0 (`andesite_csr.rdl:635-827`) | the same names and offsets for `MR4` to `ZQ_LP4_CFG` and `MR_DECODE` (`diorite_csr.rdl:932-1027`); 0x260 to 0x298 are holes: read leveling and CA training are built in `diorite_core` and held off (`diorite_csr.rdl:918-919`, MC-066) |
| Per-bank row-hit observation | `OBS_ROW_HIT[8]` at 0x080 to 0x09C for flat banks 0 to 7 and `OBS_ROW_HIT_HI[8]` at 0x100 to 0x11C for flat banks 8 to 15; the array cannot grow in place because 0x0A0 to 0x0BF is the LPDDR2 calibration block in granite's map and one offset holds one register across the maps (`andesite_csr.rdl:422-450`) | none: no `OBS_ROW_HIT` register |
| Performance counters, Ocelus | none (no `PERF_*`, no `MON_*`) | `PERF_*` at 0x300 to 0x384 and `MON_*` at 0x200 to 0x230, inert unless the core builds them (`DIORITE_PERF_CNT`, `HAS_MON`; both default 0) |

: Table SR.17: Register-map facts of the two DDR4 controllers

The module ids of the six maps are pumice 0xD2, granite 0xD2, gabbro 0xD3, scoria 0xD4, andesite 0xD5 and diorite 0xD6. pumice and granite read the same value, so `ID` does not tell their bitstreams apart; whether that is deliberate is open (memory-controllers ISSUE-034). The two DDR4 maps carry the same scheduler registers as Table SR.1 says (andesite all eleven, diorite the six perf-efficient ones), so a host program that addresses them by name reads the same offsets on every controller.

## Checks

| Test | What it holds |
|---|---|
| `common-ip/dv/tests/macro/test_mc_sched_cfg_alignment.py` | Every field of the block resets, in every generated map, to the controller's setting; a field with no setting resets as pumice's does unless the test's `RESET_DRIFT` table gives the reason (the rows of Table SR.14). A register name two maps share sits at one offset with one field layout; the fields that differ are listed with a reason (`SCHED_FAIR_CFG.bc4_otf`, `SCHED_WR_WM.wr_batch_max` in this block). No offset holds two different registers |
| `<controller>/dv/tests/macro/test_<controller>_csr_map.py` | The controller's generated map against the test's own copy of the block, which the test messages name by its source caption (the second table of the convergence chapter of the common-ip MAS) of the convergence chapter (it holds the registers of Table SR.1 and the field tables): each register it builds is at its offset with exactly its fields at their bits; a register it does not build is absent and its offset is empty; no other register sits at a scheduler-block offset; reserved fields reset 0; each field resets to the setting or the class value |

: Table SR.16: Tests that hold the scheduler register block

## Open questions

1. `SCHED_POLICY.age_thresh` has no setting in the settings files; its reset is a class value written in each map.
2. `SCHED_DIR_ADAPT.close` and `.close_excl` have no setting; both reset 0 on pumice, scoria and andesite.
3. The board pass of the builds with the moved registers had not been run when this chapter was written.
4. andesite and diorite: `SCHED_POLICY.dual_issue` is a register bit with no effect (no row lane on the DFI 4.0 plane, memory-controllers MC-066). On diorite it is also unconnected: `diorite_core` has no `dual_issue_en_i` port and ties the plane's input to the setting (`diorite_core.sv:1061`).
5. andesite's and diorite's maps have been read and written in simulation only (`test_andesite_csr_map`, `test_andesite_top_csr`, `test_diorite_csr_map`); there is no DDR4 board target.
