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

# Clocks and Reset

## Clock Domains

The controller uses two independent clocks. The register block is a PeakRDL
passthrough `cpuif` clocked by `aclk` — there is no separate management clock.

### `aclk`

Controller clock. All host-AXI4 logic, the record store, the scheduler, the
bank timers, the init and training planes, and the register block
(`pumice_csr`) run on `aclk`. The
controller-side of the command / write-data / read-data streams into the DFI
plane is on `aclk`.

The Nexys A7 board build runs `aclk` at 75 MHz (MC-049 closed timing there with a 0.2 ns uncertainty budget, 2026-12-15). Higher frequencies have not been closed on FPGA.

> **Warning — `aclk`'s frequency is a CSR-visible property.** Every timing
> CSR in the register map (§6.3) is a count of `aclk` cycles. Change this
> clock's frequency and all of them — JEDEC timings, init waits, ZQ and
> calibration intervals, PHY round-trip latencies — must be re-derived at the
> new frequency and reprogrammed before traffic resumes. A stale value
> violates a real DRAM timing and presents as data corruption, not as an
> error; there is no hardware frequency-change protocol, so reprogramming is
> software's job.

### `dfi_clk`

PHY / DFI-side clock. The DFI 2.1 command bus, write serializer, and read
aligner run on `dfi_clk`; the PHY consumes and drives the DFI pin bus on this
clock. The gear ratio (`DFI_RATE`) sets how many DRAM phases each `dfi_clk`
cycle carries.

With `DFI_CDC_EN = 1` (default) `aclk` and `dfi_clk` are asynchronous to each
other; the datapath crossing between them lives inside `mc_dfi_2p1_plane` (see
the CDC summary below). With `DFI_CDC_EN = 0` they must be one clock.

## Reset Signals

Both resets are active-low.

### `aresetn` (active low, controller / AXI domain)

Controller reset, tied to the `aclk` domain. The register block resets on
`~aresetn` (`pumice_csr` `.rst(~aresetn)`). Resets:

- Host AXI4 interface state and the record store (`mc_axi4_rec_plane`)
- Init sequencer and mode-register shadow (`mc_init_plane`)
- Command scheduler, bank timers and refresh control (`mc_scheduler_plane`)
- Training-plane `aclk` state (`mc_training_plane`)
- Performance counters and Ocelus plane, when built
- Register block (`pumice_csr`) and observation state

### `dfi_rstn` (active low, DFI / PHY domain)

DFI-domain reset, tied to the `dfi_clk` domain. Resets the DFI command path,
the write serializer, the read aligner, and the DFI-side of the CDC FIFOs
inside `mc_dfi_2p1_plane`.

> Note: `mc_xddr2_init_sequencer` and `mc_xddr2_refresh_ctrl` name their ports `mc_clk` / `mc_rst_n` internally; `pumice_core` ties these to `aclk` / `aresetn`.

## Reset Sequencing

### Cold Boot

1. Both resets asserted (`aresetn`, `dfi_rstn`)
2. Clocks stable
3. `dfi_rstn` deasserted; `aresetn` deasserted. Software programs the CSR
   timings, phases, MR values and memtype through the register `cpuif`
   before the PHY asserts `dfi_init_complete_i`, or the reset values are used
   (§4.3)
4. The init sequencer asserts `dfi_init_start_o` and waits on
   `dfi_init_complete_i` (the PHY runs its own DLL-lock / IO training)
5. The init sequencer walks the JEDEC MRS / precharge / refresh sequence
   (see the Init Sequences chapter)
6. On `init_done_o`, the controller begins servicing AXI traffic

### Warm Reset (Clock-Gated)

The SoC can warm-reset the controller without losing DRAM content:

1. SoC requests self-refresh entry (not yet implemented: the controller has no power-down block since `powerdown_ctrl` was removed; see Ch 3.5)
2. Controller acknowledges; DRAM is in self-refresh
3. SoC asserts `aresetn`; clocks may be gated
4. SoC deasserts `aresetn`; clocks resume
5. Controller re-runs the init sequence
6. Controller resumes normal operation

## Clock Domain Crossing Summary

There are two crossings. The datapath crossing is the `aclk` ↔ `dfi_clk`
crossing inside `mc_dfi_2p1_plane` (`mc_dfi_cdc.sv`). It is built
from asynchronous `gaxi` FIFOs only — command, write-data, and read-data each
get their own async FIFO, plus the `init_start` / `init_complete` handshake.
The second is the training plane's narrow calibration sideband
(`mc_training_shell`: `cal_expect` down to `dfi_clk`, the captured MRR beat back
to `aclk`, through `sync_pulse` / `cdc_synchronizer`, not FIFOs; §3.9). The
register `cpuif` shares the `aclk` domain, so there is no CSR-clock CDC.

| Crossing              | Mechanism                                          | Latency                     |
|-----------------------|----------------------------------------------------|-----------------------------|
| `aclk` → `dfi_clk`    | Async `gaxi` FIFOs (cmd / wrdata) in `mc_dfi_cdc` | FIFO + `N_FLOP_CROSS`-flop sync |
| `dfi_clk` → `aclk`    | Async `gaxi` FIFO (rddata) in `mc_dfi_cdc`     | FIFO + `N_FLOP_CROSS`-flop sync |
| `aclk` ↔ `dfi_clk` (calibration sideband) | `sync_pulse` / `cdc_synchronizer` in `mc_training_shell` | synchronizer |

## Reset and Power Considerations

DFI v2.1 requires `dfi_init_start` to be asserted by the controller as part of
init; the init sequencer drives `dfi_init_start_o` out of reset (once it leaves
`S_RESET`) and waits on the PHY's `dfi_init_complete_i` before proceeding to
the MRS / precharge / refresh walk. The `init_start` / `init_complete` handshake
crosses the `aclk` ↔ `dfi_clk` boundary through the same CDC as the command and
data streams.
