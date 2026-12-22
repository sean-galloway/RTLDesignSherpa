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

# Training-Plane Interface Contracts

> Wire-level contracts for the interfaces the LPDDR2 calibration/training
> plane added at rev 0.8. Block behavior lives in
> [ch02/23](../ch02_blocks/23_zq_ctrl.md),
> [ch02/24](../ch02_blocks/24_lp_cal.md), and
> [ch02/25](../ch02_macros/05_training_plane_macro.md); the registers are in
> [§4.2](02_csr_map.md). Every row below is transcribed from committed RTL —
> the file:line citations are the contract.

---

## Contract: scheduler command FIFO word (MRR flag)

**Source.** `common-ip/rtl/macro/mc_scheduler_plane.sv`: pack at
`w_cmd1_wr_data` / `w_cmd_wr_data`, unpack at `w_cmd_rd_data`.

The word the pick core pushes toward the DFI plane carries the maintenance
extra bit (the MRR flag) next to the opcode. MSB first:

| Field | Width | Meaning |
|---|---|---|
| `a2_act`, `a2_pre`, `a2_bank`, `a2_row` | `2 + BKW + ROW_WIDTH` | Dual-issue row lane; present only on a `DUAL_ISSUE` build |
| `ap` | 1 | Auto-precharge verdict carried with the pick |
| `col` | `COL_WIDTH` | Column address |
| `row` | `ROW_WIDTH` | Row address (MR index and OP packing for MRS / MRW / MRR) |
| `bg` | `BGW_EFF` | Bank group; 1 bit, always 0, on DDR2 / LPDDR2 (`NUM_BG` = 1) |
| `bank` | `BKW` | Bank |
| `rank` | `RKW` | Rank (single rank) |
| `extra` | `MAINT_EXTRA_WIDTH` (1) | 1 = MRR; 0 = every other command |
| `op` | `$bits(dram_op_e)` | Opcode; MRR rides as `OP_MRS` with `extra` = 1 |

: Table 4.5.1: Scheduler command word

`CMD_W1 = $bits(dram_op_e) + RKW + BKW + BGW_EFF + ROW_WIDTH + COL_WIDTH + 1 + MAINT_EXTRA_WIDTH`,
plus `2 + BKW + ROW_WIDTH` on a `DUAL_ISSUE` build. `dram_op_e` is not widened
for MRR. The only pack and unpack sites are the scheduler plane and the DFI
plane's `mc_dfi_cmd_path`, so no external consumer sees the packing. Demand
commands always carry `extra` = 0; a set flag means a maintenance MRR was
granted.

## Contract: formatter MRR CA word

**Source.** `common-ip/rtl/fub/mc_xddr2_cmd_formatter.sv` — `OP_MRS` branch; JESD209-2F §5.12.

For `OP_MRS`, the formatter already builds the MRW CA word; MRR is the same
word with one bit inverted:

| CA bit  | MRR value | Meaning                                        |
|---------|-----------|------------------------------------------------|
| `CA3r`  | H (`cmd_mrr_i`) | 0 = MRW, 1 = MRR — the only difference   |
| `CA4r..CA9r` | `MA[5:0]` | mode-register address, low half           |
| `CA0f`  | `MA[6]`   | mode-register address, high half                 |
| `CA1f`  | `MA[7]`   | mode-register address, high half                 |
| `CA2f..CA9f` | `OP[7:0]` | operation field; 0 for MRR (`mrr_row()`), `0x56`/`0xAB` for ZQCS/ZQCL |
| `CA0r..CA2r` | L      | fixed low for MRS-class                         |

So the MRR command word is `CA0r=L, CA1r=L, CA2r=L, CA3r=H` with the MR
select `{CA1f, CA0f, CA9r..CA4r}` = `MA[7:0]` — identical field packing to
MRW, `CA3r` inverted. The ZQCS/ZQCL opcodes themselves remain NOP at the
formatter (`default` branch): LPDDR2 ZQ is pure MRW, so no formatter change
was needed for ZQ.

## Contract: read-aligner calibration sideband

**Source.** `common-ip/rtl/fub/mc_dfi_rd_aligner.sv` — calibration capture block;
CDC owned by `mc_training_plane`.

| Signal          | Domain   | Direction (aligner) | Contract                                       |
|-----------------|----------|---------------------|------------------------------------------------|
| `cal_expect_i`  | dfi_clk  | in                  | single-cycle arm; set the capture flag         |
| `cal_data_o`    | dfi_clk  | out               | first `dfi_rddata_valid` beat after the arm, held until the next arm |
| `cal_valid_o`   | dfi_clk  | out               | single-cycle pulse when the beat is captured   |

Behavior: `cal_expect_i` sets `r_cal_armed`; the next cycle with any
`dfi_rddata_valid_i` beat latches `dfi_rddata_i` into `r_cal_data`, raises
`cal_valid_o` for one cycle, and clears the flag. The normal read FIFO push
path is untouched — the arbiter grant contract guarantees no read is
outstanding when calibration is active, so the sideband cannot collide with
a returning demand read. Crossing into mc_clk for `mc_lpddr2_dq_cal` is a
`cdc_synchronizer` on data (held stable by this register) plus a
`sync_pulse` on valid.

## Contract: `trn_cmd` maintenance arbitration

**Source.** `common-ip/rtl/fub/mc_cmd_arb_bank.sv` (the override pick and
`w_maint_safe`); `pumice_core` binds the training plane's `trn_cmd_*` channel to
the pick core's `maint_*` channel (`maint_extra_i` = the MRR flag,
`maint_busy_i` = the training plane's `cal_busy`, `zq_req_i` tied 0).

The training plane is one maintenance client of BANK_PICK's override path. In
priority order:

```text
init (until init_done) > refresh (request or drain) > maintenance (training) > demand
```

| # | Term | Contract |
|---|---|---|
| 1 | Request payload | `maint_req_i`, `maint_op_i`, `maint_bank_i`, `maint_row_i`, `maint_extra_i` (MRR), `maint_col_i` tied 0. The granted op passes verbatim to the command word; the pick core never re-encodes it |
| 2 | Grant safety (`w_maint_safe`) | Every bank ready for an ACT (`w_all_act_ready`: no row open, no bank timer running), no refresh recovery (`!w_rfc_busy`), no ZQ hold, and the JESD209-2F column-to-MRR spacing after the last RD or WR (`w_maint_col_ok`, memory-controllers BUG-019, 2026-12-21; 24 cycles after a RD, which also covers the RD-to-MRW spacing of a ZQ command). `maint_busy_i` is not a term (memory-controllers BUG-015, 2026-12-17: the DQ calibration is its own source of it, so with the term it was never granted). The override re-checks `maint_req_i` as it fires (`:1908`), so a request withdrawn by `cal_abort` does not fire |
| 3 | Priority | Taken only with `init_done` high and no refresh request or drain; it never pre-empts either |
| 4 | Grant return | `maint_grant_o` is the fire of the override with kind `OK_MAINT`, so grant and issue cannot diverge |
| 5 | Post-grant hold | While `maint_busy_i` (`cal_busy`) is high, no demand ACT or column fires and the row lane is held |
| 6 | One requester at a time | The training plane's port-ownership register presents only one client's request: a ZQ MRW only outside a DQ calibration, a DQ-cal MRR only outside the ZQ hold, ZQ first when both are free (`mc_training_plane.sv:204-248`, BUG-015) |

: Table 4.5.2: Maintenance arbitration contract

Since 2026-12-21 (memory-controllers ISSUE-023) a maintenance request blocks
demand to every bank and closes the open rows, as an all-bank refresh does.
`maint_hold_i` (the ZQ hold) blocks every command, refresh included; two cycles
behind each grant are blocked as well, covering the hold's registers. `cal_busy`
stays high after a timeout or an abort until the MRR's data can no longer return.

## Contract: CSR map additions

**Source.** `rtl/macro/pumice_csr.rdl` — full field-level detail in
[§4.2](02_csr_map.md).

Seven registers at 0x0A0–0x0F0, in the free range between `OBS_ROW_HIT`
(0x080–0x09F) and the retired 0x0C0 hole. They are live on a `HAS_LPDDR2`
build; the board SKU builds `HAS_LPDDR2` = 0.

| Offset | Register | Acc | Reset | Contents |
|--------|----------|-----|-------|----------|
| 0x0A0 | `CAL_CTRL` | rw | `0x00000000` | `zq_en[0]`, `zq_defer_en[1]` (Mode C), `cal_start[4]` (`singlepulse`: a write of 1 starts one sequence, writing 0 does nothing, reads 0), `cal_abort[5]` (`singlepulse`: a write of 1 aborts), `zq_overdue_max[28:16]` (0 = no cap) |
| 0x0A4 | `CAL_ZQ_INTERVAL` | rw | `0x00000000` | 32-bit ZQCS interval in MC cycles, 0 = off |
| 0x0A8 | `CAL_ZQ_TIMING` | rw | `0x00000000` | `t_zqcs[15:0]`, `t_zqcl[31:16]` post-grant hold windows |
| 0x0AC | `CAL_TRAIN_TIMING` | rw | `0x00000002` | `t_mrr[15:0]` = 2 (JEDEC tMRR), `t_readout[31:16]` MRR issue→data timeout |
| 0x0B0–0x0BC | `CAL_MRR32_DATA[4]` | ro | `0` (hw-written) | first captured DFI read-data beat for MRR MR32 (pattern A), four 32-bit slices |
| 0x0E0–0x0EC | `CAL_MRR40_DATA[4]` | ro | `0` (hw-written) | first captured DFI read-data beat for MRR MR40 (pattern B), four 32-bit slices |
| 0x0F0 | `CAL_STATUS` | ro | `0x00000000` | `zq_busy[0]`, `cal_busy[1]`, `cal_done[2]` (sticky), `cal_err[3]` (sticky), `zq_overdue[4]`, `zqcs_total[31:16]` |

: Table 4.5.3: Training-plane registers

The sticky done / err bits survive `cal_abort`; a fresh `cal_start` re-arms
them. (`CTRL.soft_reset` is not connected.) Config-drive applies like everywhere else
in this map: a written field tracks straight into the datapath, no staging
or quiet point (see [§4.1](01_apb_interface_spec.md)).
