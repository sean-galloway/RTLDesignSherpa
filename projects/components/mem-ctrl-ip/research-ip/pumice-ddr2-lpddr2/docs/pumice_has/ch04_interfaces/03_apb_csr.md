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

# CSR Register Interface (PeakRDL cpuif)

Configuration and observation registers are exposed through a
**PeakRDL-generated register block** (`pumice_csr`), not a hand-written APB
slave. The register map is authored in `rtl/macro/pumice_csr.rdl` and generated
with the passthrough cpuif (`bin/peakrdl_generate.py`); `pumice_top`
instantiates the generated `pumice_csr` and drives the core by name from
`hwif_out.*` (see §6.3 for the full map). The DV mirror used for by-name access
is `dv/tbclasses/pumice_regmap.py`.

The SoC-facing bus is therefore the PeakRDL **passthrough cpuif**, a simple
request/ack register interface. An SoC that natively speaks APB / AXI-Lite
places a thin protocol adapter in front of this cpuif; the controller itself
does not embed one in this generation.

## cpuif Signals

`CSR_ADDR_W = 12` (4 KB, 32-bit registers). The block runs on `aclk` / `~aresetn`
(the controller clock/reset — see below).

| Signal                   | Width | Direction | Notes                                        |
|--------------------------|-------|-----------|----------------------------------------------|
| `s_cpuif_req`            | 1     | input     | Request valid                                |
| `s_cpuif_req_is_wr`      | 1     | input     | 1 = write, 0 = read                          |
| `s_cpuif_addr`           | 12    | input     | Register byte address (4 KB space)           |
| `s_cpuif_wr_data`        | 32    | input     | Write data                                   |
| `s_cpuif_wr_biten`       | 32    | input     | Per-bit write enable                         |
| `s_cpuif_req_stall_wr`   | 1     | output    | Back-pressure a write request                |
| `s_cpuif_req_stall_rd`   | 1     | output    | Back-pressure a read request                 |
| `s_cpuif_rd_ack`         | 1     | output    | Read data valid                              |
| `s_cpuif_rd_err`         | 1     | output    | Read error (e.g. unmapped address)           |
| `s_cpuif_rd_data`        | 32    | output    | Read data                                    |
| `s_cpuif_wr_ack`         | 1     | output    | Write accepted                               |
| `s_cpuif_wr_err`         | 1     | output    | Write error                                  |

## Access Semantics

Standard PeakRDL passthrough behavior:

- Single-cycle accepts for the typical case; the `*_stall_*` outputs allow the
  block to hold a request when needed.
- `s_cpuif_rd_err` / `s_cpuif_wr_err` are raised for unmapped addresses; the
  error terminates the access and does not disturb controller state.
- Read-only fields ignore writes (`DFI_PHASE.gear_ratio` among them since
  the 2026-12-17 CSR reset ruling: it reports the build's gear).
  `CAL_CTRL.cal_start` and `cal_abort` are `singlepulse`: a write of 1 is a
  one-cycle command, a write of 0 does nothing, and they read 0
  (memory-controllers BUG-017, 2026-12-17; they were `swmod` strobes that fired
  on any write of their byte). `PERF_CTRL.snap` is a single-cycle pulse.
  `CTRL.init_force_restart` is a stored bit whose rising edge restarts init.
  `CTRL.init_start` and `CTRL.soft_reset` are not read by the current RTL.

## Clock Domain

The register block is clocked by `aclk` (the controller / host-AXI clock) and
reset by `~aresetn`. It is **not** on a separate management clock in this
generation — there is no independent `apb_pclk`. Config fields (`hwif_out.*`,
`hw = r`) are read combinationally by `pumice_top` and fanned out to the core;
the datapath clock-domain crossing to the PHY side (`dfi_clk`) lives inside
`mc_dfi_2p1_plane` (async gaxi FIFOs), not in the register block. Observation
fields (`hwif_in.*`, `hw = w`) are written from the core clock domain.

## Register Map

The full address map is documented in §6.3, reconciled against
`rtl/macro/pumice_csr.rdl` and `dv/tbclasses/pumice_regmap.py`.

## Configuration Sequencing

The register block is reset with the controller (`~aresetn`), so it cannot be
programmed while `aresetn` is asserted. Init starts on its own after reset: the
sequencer raises `dfi_init_start_o`, waits for `dfi_init_complete_i`, and
latches `PHY_TIMING.memtype` when it leaves that state. Recommended bring-up
order (see §6.1 for reset details):

1. Release `aresetn` / `dfi_rstn`.
2. Program timing parameters (`TIMINGS_*`, `INIT_TIMING*`), the MR values
   (`MR0..MR3` for DDR2, `LP_MR1..3_OP` for LPDDR2) and `PHY_TIMING`
   (including `memtype` and `t_phy_wrlat` / `t_rddata_en`), before the PHY
   asserts `dfi_init_complete_i`. The DV bench holds init-complete until this is
   done (`pumice_top_csr_tb.py`, `reset()`).
3. Program `ADDR_MAP` (`bank_lsb` / `hash_en` / `hash_seed`) and `DFI_PHASE`.
4. Wait for `STATUS.init_done`.
5. Begin AXI traffic.

If the PHY completes its init before software can program the registers,
program them and then re-run init with `CTRL.init_force_restart` on an idle
controller (§3.5). The PASR registers are not read by the current RTL.

Runtime tuning writes (scheduler / refresh / page policy) take effect at the
next configuration quiet point; the SoC owns the drain — see §5.4.
