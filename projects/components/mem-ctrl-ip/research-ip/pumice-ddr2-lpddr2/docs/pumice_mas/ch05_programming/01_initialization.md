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

# Initialization Sequence

> Per HAS §6.2 for the architectural sequence. This chapter is the
> **software-side cookbook**: what bring-up firmware does to get from power-on
> to DRAM ready for AXI traffic. The sequence is a hardware FSM,
> `common-ip/rtl/fub/mc_xddr2_init_sequencer.sv`, inside `mc_init_plane`.

---

## How Init Starts

Init starts **by itself** when `aresetn` is released. There is no start bit:
`CTRL.init_start` is not connected. The sequencer leaves `S_RESET`, raises
`dfi_init_start_o`, waits for `dfi_init_complete_i`, then runs the chain on
whatever the CSRs hold at that moment, normally their reset values.

To run the chain on programmed values, software writes the CSRs and then
**restarts** init: a rising edge on `CTRL.init_force_restart` sends the
sequencer back to `S_RESET`, `init_done` drops, and the chain re-runs with the
current CSRs. The field is a stored bit, so software writes 1 and then 0. This
is the board host's flow (`pumice_device.init_restart`).

```c
int bring_up_dram(void) {
    // 1. Family, PHY data timing, DFI framing, address map
    csr_write(PHY_TIMING, MEMTYPE(DDR2) | T_RDDATA_EN(6) | T_PHY_WRLAT(1) | REFRESH_BURST(1));
    csr_write(DFI_PHASE,  RD_PHASE(0) | WR_PHASE(0) | ROW_PHASE(1)
                        | BL(4));   // gear_ratio is read-only (the build's log2(DFI_RATE)); not written
    csr_write(ADDR_MAP,   BANK_LSB(COL_WIDTH));             // row-major

    // 2. JEDEC timings for the part, in MC cycles (the resets are placeholders)
    csr_write(TIMINGS_RC_RCD_RP_RAS,   ...);
    csr_write(TIMINGS_RP_AP,           ...);
    csr_write(TIMINGS_RFC_REFI,        ...);
    csr_write(TIMINGS_RRD_FAW_WTR_CCD, ...);
    csr_write(TIMINGS_CL_CWL_WR,       ...);   // only tWR is used
    csr_write(TIMINGS_RTP_RTW,         ...);
    csr_write(INIT_TIMING0, ...);  csr_write(INIT_TIMING1, ...);

    // 3. The words the DDR2 chain issues (MR0 resets to 0x0433: BL8, CL3)
    csr_write(MR0, mr0);  csr_write(MR1, mr1);
    csr_write(MR2, mr2);  csr_write(MR3, mr3);

    // 4. Restart init on these values and wait for it
    csr_write_field(CTRL, init_force_restart, 1);
    csr_write_field(CTRL, init_force_restart, 0);
    while (!csr_read_field(STATUS, init_done)) ;
    return 0;
}
```

`STATUS.init_done` and the `init_done_o` port are the same signal. Nothing
else in `STATUS` is driven: `init_error`, `init_step_dbg`, `power_state`,
`pasr_active` and `version_match` read 0, and there is no init timeout or
error path ([§4.2](../ch04_apb_config/02_csr_map.md)). `INIT_TUNING` is not
connected.

**Traffic before `init_done` waits.** The AXI side accepts requests at
reset, and they wait in the record store: on every build the pick core fires
no demand command (ACT, column, demand or timeout PRE, row lane) while
`init_done` is low (`w_dmd_en = init_done_i`, `mc_cmd_arb_bank.sv:1823-1824`;
memory-controllers BUG-016, fixed 2026-12-17, before which a build without
`RESTART_QUIESCE` let demand fire in the waits between init commands)
([§3.1](../ch03_interfaces/01_axi4_interface_spec.md)). A restart is still
safe only with no row open: stop traffic and let the rows close before a
restart unless the quiescing restart below is in use (memory-controllers
BUG-018, below).

## Restart Under Traffic (`RESTART_QUIESCE`)

On a build with `RESTART_QUIESCE` = 1 and `CTRL.restart_quiesce_en` = 1, a
restart edge first quiesces the controller:

1. `init_done` drops. The pick core fires no demand command (ACT, column,
   demand PRE, timeout PRE, row lane).
2. The sequencer waits 8 cycles (`QSETTLE`) so the last demand command reaches
   the bank image, then waits in `S_QUIESCE`.
3. Between init commands the pick core closes every open bank with a PRE
   through the normal path, at its tRAS / tRTP / tWR.
4. When no bank is open and no read or write is in flight (`quiesce_done`),
   the sequencer goes to `S_RESET` and the chain re-runs.

AXI requests accepted during the restart wait in the record store and issue
after `init_done` returns. With `RESTART_QUIESCE` = 0 (the `pumice_top`
default and the board SKU) the restart goes straight to `S_RESET`, and the
quiesce is the software's job. Demand is still held while `init_done` is low
(BUG-016), but a restart with a row open loses writes: the chain's PRE-all
closes every DRAM row without clearing the controller's bank image, so after
init the pick core issues columns to banks it believes open
(memory-controllers BUG-018).

The contract (Micro Architect, 2026-12-21): **restart only when the controller
is idle**, with no transaction in flight and every row closed. No status bit
reports it, and stopping traffic is not enough, because the last rows stay
open. On a non-quiescing build, with all-bank refresh enabled:

1. Stop issuing, and wait for every outstanding B and R response.
2. Wait two refresh intervals (2 x `tREFI`). A refresh precharges every open
   bank before it issues.
3. Pulse `CTRL.init_force_restart` and wait for `init_done`.

## Init Sequence Details

The sequencer issues the commands through the pick core's override path
(highest priority until `init_done`) to `mc_xddr2_cmd_formatter`, and updates
the mode-register shadow so the live CL / CWL / BL decode tracks what was
issued. `PHY_TIMING.memtype` selects the chain.

### DDR2 chain

| Step | Command | Wait after (CSR field) |
|---|---|---|
| 1 | (`dfi_init_start`; wait `dfi_init_complete`) | `t_init_wait` |
| 2 | PREA | `t_rp_wait` |
| 3 | EMRS(2) = `MR2.VAL` | `t_mrd_wait` |
| 4 | EMRS(3) = `MR3.VAL` | `t_mrd_wait` |
| 5 | EMRS(1) = `MR1.VAL` | `t_mrd_wait` |
| 6 | MRS(0) = `MR0.VAL \| 0x100` (DLL reset) | `t_dll_wait` |
| 7 | PREA | `t_rp_wait` |
| 8 | REF | `t_rfc_wait` |
| 9 | REF | `t_rfc_wait` |
| 10 | MRS(0) = `MR0.VAL` | `t_mrd_wait` |
| 11 | EMRS(1) = `MR1.VAL \| 0x380` (OCD default) | `t_mrd_wait` |
| 12 | EMRS(1) = `MR1.VAL` (OCD exit) | `t_mrd_wait` |
| 13 | `init_done` = 1 | |

: Table 5.1.1: DDR2 init chain

The MR CSRs are what the chain issues; with their resets (MR0 0x0433, MR1..MR3
0) the chain is BL8, CL3, Rtt off, full drive strength. The EMRS order 2, 3, 1
is JESD79-2's.

### LPDDR2 chain

| Step | Command | Wait after (CSR field) |
|---|---|---|
| 1 | (`dfi_init_start`; wait `dfi_init_complete`) | `t_init_wait` |
| 2 | MRW(MR63) reset | `t_init_wait` (tINIT4) |
| 3 | MRW(MR10) ZQ init calibration | `t_dll_wait` (tZQINIT) |
| 4 | MRW(MR1) = `LP_MR1_OP` (reset 0x23: BL8, nWR3) | `t_mrd_wait` (tMRW) |
| 5 | MRW(MR2) = `LP_MR2_OP` (reset 0x01: RL3 / WL1) | `t_mrd_wait` |
| 6 | MRW(MR3) = `LP_MR3_OP` (reset 0x02: 40 ohm) | `t_mrd_wait` |
| 7 | `init_done` = 1 | |

: Table 5.1.2: LPDDR2 init chain

The MR index and OP are packed into the command's row field and unpacked by
`mc_xddr2_cmd_formatter` into the CA-bus MRW word. Only MR1, MR2 and MR3 update
the CL / CWL / BL shadow.

### Wait fields

Each wait is a down-counter in MC cycles loaded from the CSR when the command
issues ([§4.2](../ch04_apb_config/02_csr_map.md)). The resets (512, 256, 8, 8,
16) are placeholders sized for simulation; the board host derives them from
the part's datasheet and the MC clock. The chain's run time is the sum of the
waits plus one cycle per command; on DDR2 it is about
`t_init_wait + 2 t_rp_wait + 6 t_mrd_wait + t_dll_wait + 2 t_rfc_wait`.

## Post-Init

After `init_done` the refresh controller starts its tREFI count, the training
plane may run (`HAS_LPDDR2` builds), and the pick core serves demand. There is
no power-state machine: the DRAM stays active with CKE high.

## Multi-Rank

The sequencer targets one rank, the only geometry built. A multi-rank build
would need the chain to iterate per rank; that is not present.

## Recovery

There is no init error to recover from in hardware. If the board does not come
up (reads fail), re-check the PHY tuple (`DFI_PHASE`, `PHY_TIMING`, the
harness read delay) and the MR words, then restart init with
`CTRL.init_force_restart`. Configuration CSRs survive a restart.

## Open Questions / Future Work

- **Init telemetry.** `STATUS.init_step_dbg` and `init_error` are declared but
  not driven; the sequencer's state (`init_state_o`) is not exported to a CSR.
- **Start bit.** `CTRL.init_start` is declared but the chain starts at reset
  release regardless. Holding init until software has programmed the CSRs would
  remove the restart from the bring-up flow.
- **Warm reset.** No self-refresh exit path exists, so there is no partial
  init.
