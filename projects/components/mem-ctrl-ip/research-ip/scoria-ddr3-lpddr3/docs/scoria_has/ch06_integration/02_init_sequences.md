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

# Init Programming Sequence

What software does to bring scoria up on the Genesys 2. The DRAM-side JEDEC
sequence the hardware runs is Chapter 3.5; this is the host-side order around
it. Registers are named, never addressed by offset.

## Cold boot

| Step | Host action | Registers |
|-----------|--------------------------------------------------------------------|-------------------------------|
| 1 | Hold the controller in reset until the PHY's clocks are locked | board |
| 2 | Program the JEDEC timings, derived at the `aclk` frequency in use | `TIMINGS_*` |
| 3 | Program the init waits: tINIT and tDLLK, tMRD and the init tRFC, tXPR and tZQinit | `INIT_TIMING0`, `INIT_TIMING1`, `INIT_TIMING2` |
| 4 | Program the mode-register images: MR0 with BL = `00` (fixed BL8), CL and tWR; MR1 with DLL enable, AL, RTT_NOM; MR2 with CWL and RTT_WR; MR3 = 0 | `MR0` .. `MR3` |
| 5 | Program the DFI timing from RL = AL + CL and WL = AL + CWL and the PHY's latency | `DFI_PHASE`, `PHY_TIMING` (with `memtype` = DDR3) |
| 6 | Program the address map and the policy axes, or leave them at reset | `ADDR_MAP`, `SCHED_POLICY`, `SCHED_WR_WM`, `PAGE_*`, `REF_CTRL` |
| 7 | Program ZQ: interval, tZQCS, placement; enable | `ZQ_INTERVAL`, `ZQ_CFG` |
| 8 | Release the controller; the init sequencer starts when the PHY raises `dfi_init_complete` and `STATUS.init_done` rises when it finishes (`CTRL.init_start` is not wired; `scoria_top.sv:21-22`) | `STATUS` |
| 9 | Level: write leveling over `WRLVL_CFG` / `WRLVL_STATUS*` with MR1[7] set through an init re-run, then read capture through the PHY's delay CSRs | Chapter 3.6 |
| 10 | Start traffic | |

: Cold-boot programming order

Steps 2 to 7 may be in any order; all must precede step 8, because the
sequencer reads the init waits and MR images as it runs and the scheduler
reads the timings from the first command. The timing, init-wait, MR and
write-leveling CSRs reset to the Genesys 2 point at 100 MHz
(`scoria_csr.rdl:18-21`), so on that board at that clock steps 2 to 4 may be
skipped. If the CSRs are programmed after the PHY is already up, pulse
`CTRL.init_force_restart` to re-run init with them.

## Re-init

To change mode registers (an MR field, or MR1[7] for write leveling), quiesce
traffic, write the new images and pulse `CTRL.init_force_restart`. The
restart drops `RESET#` immediately (`RESTART_QUIESCE = 0`,
`scoria_core.sv:813`), so the host must first drain all traffic and let the
page policy or a refresh close every row. The FR-FCFS core cannot have a
quiescing restart (`mc_scheduler_plane.sv:374-377`), and scoria's BANK_PICK
build does not wire the one gabbro uses (Chapter 3.5).

## The board bring-up point

The `K7DDRPHY` bring-up tuple (write latency, `t_rddata_en`, read-data delay,
bitslip and delay taps) is the board's, measured on gabbro's flow, which
the scoria Genesys 2 gate reuses (`projects/fpga-systems/Genesys2/mem-ctrl-ip/scoria/`).
It is recorded with the board results, not in this book.
