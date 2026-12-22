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

The controller has exactly two clock domains. Everything from the host AXI face
through the command scheduler runs on `aclk`; the DFI datapath and PHY pin bus
run on `dfi_clk`. The register block `pumice_csr` runs on `aclk` (there is no
separate APB CSR clock).

| Clock       | Polarity | Domain members                                                                 |
|-------------|----------|--------------------------------------------------------------------------------|
| `aclk`      | Posedge  | `pumice_csr`, `mc_axi4_rec_plane` (AXI slaves, record intakes, record CAMs, head records, read return FIFO, aggregation CAM when built), `mc_init_plane` (init sequencer, mode register), `mc_scheduler_plane` (pick core, bank/global timers, refresh, page policy, command release), `mc_training_plane` (ZQ + DQ-cal clients), `mc_perf_counters`, `mc_ocelus_plane` |
| `dfi_clk`   | Posedge  | `mc_dfi_2p1_plane` command path, write serializer, read aligner; the DFI 2.1 pin bus |

`aclk` and `dfi_clk` are independent. The DFI-word datapath unit means one FIFO
word equals one `dfi_clk` cycle, so the crossing is bubble-free at rate.
The only other crossing is the calibration sideband inside `mc_training_plane`
(`mc_training_shell`), which carries no datapath traffic.

## Reset Topology

| Reset       | Polarity   | Type                         | Domain    |
|-------------|------------|------------------------------|-----------|
| `aresetn`   | Active-low | Async assert                 | `aclk`    |
| `dfi_rstn`  | Active-low | Async assert                 | `dfi_clk` |

Each domain has its own reset. `pumice_csr` takes `rst = ~aresetn` (the PeakRDL
block uses active-high internally). All flops use the repo reset macros
(`reset_defs.svh`); SRAMs inside the CAMs have no reset port. The SoC's PMU is
expected to drive clean, de-glitched resets -- there is no reset-glitch filter
in the controller.

## CDC

There is exactly **one datapath** clock-domain crossing in the controller, and it
lives in `mc_dfi_cdc` inside `mc_dfi_2p1_plane`. It is built from **async
gaxi FIFOs only** (`N_FLOP_CROSS` = 2 by default). Four things cross it:

| Stream               | Direction            | Payload                                  |
|----------------------|----------------------|------------------------------------------|
| Command              | `aclk` -> `dfi_clk`  | `{mrr, ap, col, row, bank, rank, op}`, prefixed with the row lane `{act, pre, bank, row}` when `DUAL_ISSUE` (`CMD_DW`) |
| Write data           | `aclk` -> `dfi_clk`  | `{last, strb, data}` DFI-word (`WD_DW`)   |
| Read data            | `dfi_clk` -> `aclk`  | `{last, resp, data}` DFI-word (`RD_DW`)   |
| Init handshake       | both                 | `init_start` out, `init_complete` back    |

There is **no** APB-to-MC CSR crossing, no quiet-point override-staging
crossing, and no CDC in the AXI4 datapath -- `mc_axi4_rec_plane` runs entirely on
`aclk`. With `DFI_CDC_EN = 0` the two clocks are one and `mc_dfi_cdc` builds
synchronous FIFOs in place of the async ones. If the SoC's AXI master is on a different clock, an external clock
converter is required upstream. The register block also runs on `aclk`, so CSR
writes take effect combinationally through `hwif_out.*` into the config ports of
`pumice_core` (no staging register). Timing/phase/policy fields should be
programmed while the controller is idle (before `init_start`, or at a quiet
point) since they feed the timers and phase-packers directly.

Sideband note: the training plane owns a second, non-datapath crossing for the
read-aligner calibration capture (`cal_expect` down, captured beat up) — see
[ch02/25](../ch02_macros/05_training_plane_macro.md). It touches no AXI or DRAM
data stream.

## Reset / Init Sequence

On power-on:

1. `aresetn` and `dfi_rstn` are asserted (both low). The PHY drives
   `dfi_init_complete_i = 0`.
2. The SoC deasserts both resets. `pumice_csr` becomes R/W-able on `aclk`;
   software programs the timing, DFI-phase, page-policy, and address-map fields
   by name (never by hardcoded offset -- see `dv/tbclasses/pumice_regmap.py`).
   The controller idles with `init_done_o = 0`. The record store may accept
   AXI requests in this window, but the pick core fires no demand command
   while `init_done` is low, on every build (memory-controllers BUG-016,
   fixed 2026-12-17).
3. The `mc_xddr2_init_sequencer` inside `mc_init_plane` (`u_init_plane`,
   `rtl/top/pumice_core.sv:999`) drives the PHY init handshake
   (`dfi_init_start` through the DFI plane) and walks the per-memtype JEDEC
   init sequence, injecting init commands on the scheduler plane's external
   init port (the scheduler is built with `HAS_INIT_SEQUENCER = 0`); while
   init is not done the pick core forwards them unarbitrated. It waits on the
   programmed init timings (`t_init_wait`, `t_dll_wait`, `t_mrd_wait`,
   `t_rp_wait`, `t_rfc_wait`) plus `dfi_init_complete_i` from the PHY. The
   `mc_xddr2_mode_register` shadow in the same plane captures the MRS writes
   and decodes CL / CWL / BL onto `pumice_core`'s `cl_o` / `cwl_o` / `bl_o`
   (left unconnected in `pumice_top`).
4. On completion the sequencer asserts `init_done_o`; the pick core begins
   issuing demand commands and the refresh controller is enabled. A runtime
   restart (`CTRL.init_force_restart`) re-runs the chain; with
   `RESTART_QUIESCE` built and `CTRL.restart_quiesce_en` set it first drains
   in-flight reads and writes and closes every bank. Without it, restart only an idle
   controller: no transaction in flight and every row closed
   ([§5.1](../ch05_programming/01_initialization.md)).

Because the CSR block and the scheduler share `aclk`, no inter-clock handshake
gates step 2; software only needs both resets released and the register bus
alive.
