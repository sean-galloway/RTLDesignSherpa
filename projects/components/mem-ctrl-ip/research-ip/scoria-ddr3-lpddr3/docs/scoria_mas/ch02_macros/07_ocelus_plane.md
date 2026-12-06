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

# Ocelus Plane (`mc_ocelus_plane`, common-ip)

**Module:** `common-ip/rtl/macro/mc_ocelus_plane.sv` / **Instance:** `scoria_core.sv:1354` (`u_ocelus_plane`); pumice `pumice_core.sv:1273`, gabbro `gabbro_core.sv:1522` / **Status:** built

> **Owned by common-ip.** Microarchitecture:
> `common-ip/docs/common_mas/ch11_ocelus_plane/01_mc_ocelus_plane.md`.

## Purpose

Observability. Ocelus port monitors on the host AXI slave plus core events
(refresh backlog, stalls), packed onto the monitor bus and written out through
an AXI-Lite master (`m_axil_mon_*`) into a trace window and an error window in
memory. `HAS_MON = 0` removes the plane's logic.

## What scoria takes

The plane is instantiated as pumice and gabbro do, with `HAS_MON` default 0
(`scoria_core.sv:149`), the unit and agent IDs as parameters (`MON_UNIT_ID =
0x20`, `MON_AGENT_RD/WR/CORE = 0x10/0x11/0x12`, `:150-154`) and `ACLK_MHZ` from
`MON_ACLK_MHZ` (100). The port taps are the host `s_axi_*` channels; the core
events are the ZQ overdue flag, the refresh backlog from `mc_xddr3_refresh_ctrl`,
the AXI-plane ragged-burst and orphan-return flags, the DFI plane's lost read
beat, init done, the scheduler's direction flips and command accepts, and the
store / ring full conditions (`scoria_core.sv:1389-1406`). Two inputs are tied:
`ev_cal_err_i` (no LPDDR2 DQ calibration on DDR3) and `ev_init_state_i`, because
the DDR3 init sequencer exports no state (`:1389`, `:1396`).

The register block carries the `MON_*` group at 0x200-0x230 (Chapter 5),
mapped onto the plane's configuration struct in `scoria_top`
(`scoria_top.sv:252-273`). The Genesys2 board build keeps `HAS_MON = 0`
(`projects/fpga-systems/Genesys2/mem-ctrl-ip/scoria/rtl/scoria_char_macro.sv:80`);
block observers (`USE_MONITOR = 1`) in board builds are a separate switch from
the Ocelus bus monitors.

Nothing in this plane is DDR3-specific. Its `REF_BACKLOG_MAX` parameter
(`mc_ocelus_plane.sv:66`) is the JEDEC 8 that `mc_xddr3_refresh_ctrl` also
uses.
