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

# Definitions

## Interfaces

**AXI4**
The host-side slave interface, terminated by the common `mc_axi4_plane`. The
host data width may differ from the DFI word through `scoria_top_geared`.

**DFI**
DDR PHY Interface. Scoria targets **v3.1** (decision D1), through the common
`mc_dfi_3p1_plane`.

**APB / cpuif**
Configuration access to the PeakRDL-generated `scoria_csr` block. `scoria_top`
exposes the generated passthrough cpuif; an APB bridge sits above it.

## DRAM commands this book refers to

| Command | `dram_op_e` | DDR3 encoding note | Issued by |
|--------------|------------------|-----------------------------------------------------|-------------------------|
| ACT | `OP_ACT` | row on A[14:0], bank on BA[2:0] | pick core |
| RD / RDA | `OP_RD` / `OP_RDA` | column on A[9:0], A10 = auto precharge, A12 = BL8 (1) / BC4 (0) when MR0 is on-the-fly | pick core |
| WR / WRA | `OP_WR` / `OP_WRA` | as RD | pick core |
| PRE / PREA | `OP_PRE` / `OP_PREA` | A10 = 0 one bank, 1 all banks | pick core, page policy |
| REF | `OP_REF` | all-bank refresh | pick core on the refresh request |
| REFpb | `OP_REFPB` | LPDDR3 only; the device picks the bank | pick core (LPDDR3) |
| MRS | `OP_MRS` | BA selects MR0..MR3, A carries the operand | init sequencer, write leveling |
| ZQCL / ZQCS | `OP_ZQCL` / `OP_ZQCS` | A10 = 1 long, 0 short | init (ZQCL), ZQ controller (ZQCS) |
| SRE / SRX | `OP_SREFE` / `OP_SREFX` | CKE low with REF / CKE high | not issued (Ch 3.5) |
| DPD | `OP_DPDE` | LPDDR3 only | not issued (Ch 3.5) |

: DRAM commands and who issues them

`dram_op_e` is the family enum in `mc_common_pkg`
(`common-ip/rtl/includes/mc_common_pkg.sv:60-76`).

## Timing parameters DDR3 adds over DDR2

| Parameter | Governs |
|----------------|-----------------------------------------------------------|
| `tXPR` | CKE high to the first MRS during init: max(tXS, 5 nCK) |
| `tDLLK` | DLL lock after the MR0 DLL reset (512 nCK) |
| `tMOD` | MRS to a non-MRS command |
| `tZQinit` | the init-time ZQCL |
| `tZQoper` | a ZQCL outside init |
| `tZQCS` | the periodic short calibration |
| `tWLMRD` | leveling-mode MRS to the first DQS pulse (40 nCK min; maximum controller-defined) |
| `tWLDQSEN` | leveling-mode MRS to driving DQS (25 nCK min) |
| `tWLO` / `tWLOE` | leveling result output delay / spread across DQ bits |

: DDR3 timing parameters new to the family's DDR3 member

All are runtime CSRs (Chapter 6.3). The DDR3 refresh, burst and latency facts
behind them are collected in Chapter 2.6.

## Terms used with a specific meaning

**Demand traffic**
Reads and writes from the AXI port.

**Store**
The scheduler's queue of pending accesses. Scoria uses the **pooled CAM
store** (`mc_storage_plane`: `mc_wr_data_cam` + `mc_rd_cmd_cam`), as pumice
does. Gabbro and granite use the **per-bank FIFO store**
(`mc_bank_fifo_store`). Never "the store" unqualified when the two could be
confused.

**Fire**
The cycle a pick core's chosen command is accepted into the command FIFO
(`cmd_valid && cmd_ready`). Bank timers, page policy and telemetry all key off
the fire event, never the pick.

**Firmware-driven / host-driven**
Done by software over the CSR interface rather than by a hardware state
machine. Write-leveling and read-leveling searches are host-driven.

**Column payload**
The column fields the pick core carries with a column command to the DFI
formatter: column address, auto-precharge, and (planned, MC-037) the burst-chop
bit that becomes A12.
