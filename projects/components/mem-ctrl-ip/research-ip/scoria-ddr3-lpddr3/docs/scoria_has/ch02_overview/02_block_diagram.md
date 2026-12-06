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

# Block Diagram

## Top-level block diagram

The figure is scoria after TASK-010. AXI4 traffic enters at the top into
`mc_axi4_plane`, which maps addresses and pushes per-direction descriptors to
`mc_storage_plane`, the pooled CAM store. The scheduler plane reads the CAMs'
schedulable-entry vectors each cycle and its pick core, `mc_cmd_arb_frfcfs` by
default, chooses one command against the bank and global timers, with
`mc_page_policy` supplying the per-bank close decision.

Four maintenance sources feed the pick: the DDR3 init sequencer (with the mode
register shadow), the DDR3 refresh controller, the ZQCS half of the DDR3
training plane on its own ZQ port, and the planned rowhammer guard on the
generic maintenance slot. The winner crosses into `mc_dfi_3p1_plane`, whose
`mc_xddr3_dfi_cmd_formatter` drives the DDR3 pins; write data leaves the write
CAM in commit order and read data returns up the right side through the
return ring in issue order, draining to the R channel in AR order.

### Figure 2.1: scoria whole-unit block diagram

![scoria DDR3 / LPDDR3 whole-unit block diagram](../assets/graphviz/01_block_diagram.png)

**Source:** [01_block_diagram.dot](../assets/graphviz/01_block_diagram.dot)

## Where each block in the figure is wired

| Figure block | RTL | Status in scoria |
|--------------------|--------------------------------|-----------------------------------------------------------|
| AXI packetizers, return ring | `mc_axi4_plane` | Built; `scoria_core.sv:571` |
| Write / read command pools | `mc_storage_plane` | Built; `scoria_core.sv:699` |
| Init sequencer + mode register | `mc_xddr3_init_sequencer`, `mc_xddr3_mode_register` | Built at core level as gabbro wires them; `scoria_core.sv:810`, `:848` |
| Refresh controller | `mc_xddr3_refresh_ctrl` | Built at core level; `scoria_core.sv:888` |
| Scheduler, timers, page policy | `mc_scheduler_plane` with `mc_cmd_arb_frfcfs` (or `mc_cmd_arb_bank`), `mc_page_policy` | Built, instantiated directly; `scoria_core.sv:927`, `SCHED_CORE` at `:102` |
| ZQCS + write leveling | `mc_xddr3_training_plane` | Built; `scoria_core.sv:1150` |
| DFI 3.1 data path | `mc_dfi_3p1_plane` | Built; `scoria_core.sv:1218` |
| Ocelus monitors | `mc_ocelus_plane` | Built under `HAS_MON` (default 0); `scoria_core.sv:1354` |
| Rowhammer guard | `mc_rowhammer_guard` | Planned (MC-040); no RTL; the maintenance slot is tied off (`scoria_core.sv:1122-1129`) |
| Configuration registers | `scoria_csr` | Built; regenerated in TASK-010 (`rtl/macro/scoria_csr.rdl`, `regs/generated/`) |

: Status of each block in Figure 2.1

## Data flow summary

**Write path.** The host's AW/W burst is split at DRAM-burst boundaries and
mapped to (rank, bank, row, col); `mc_wr_data_cam` holds the command and its
data, and the entry becomes schedulable when its data is complete. The pick
core issues ACT then WR or WRA; on the write-fire strobe the DFI write
serializer drains the burst from the CAM with the PHY's write latency, and the
slot retires and the B response returns.

**Read path.** The AR burst is split and mapped; a read that hits an
unscheduled same-ID write is served from the write CAM (snarf); otherwise
`mc_rd_cmd_cam` holds it. The read takes a return-ring ticket in AR order at
insert. After RD or RDA, the read aligner opens the PHY's read window,
captures the burst into the ticket's slot, and the ring drains in AR order to
the R channel.

**Refresh path.** `mc_xddr3_refresh_ctrl` counts tREFI, accumulates up to
eight owed refreshes, postpones under demand and pulls in when idle within
JEDEC's 8 / 8 window, and raises a request; the pick core closes open banks
and issues REF (or REFpb on LPDDR3), then holds tRFC.

**Init path.** `mc_xddr3_init_sequencer` drives `RESET#` and CKE, waits the
JEDEC windows, issues MR2, MR3, MR1, MR0 and ZQCL through the scheduler's
external init port, and raises `init_done`; demand starts after it.

**Maintenance.** ZQCS requests and waits on the scheduler's ZQ port
(`mc_scheduler_plane.sv:269-271`); write leveling drives the DFI v3.1 leveling
pins directly and never uses the command bus (it follows MR1[7] and issues no
MRS itself; Chapter 3.6).
