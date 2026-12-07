# Clocking and timing for the scoria DDR3 build on the Genesys 2 -- gabbro's
# (gabbro/build-gabbro/fpga/constraints/timing.xdc) with scoria's hierarchy and
# scoria's extra configuration registers, so the two controllers are built
# under the same conventions.
#
# The input clock is constrained in board_pins.xdc (create_clock on clk200_p,
# 5 ns). The MMCM outputs are NOT re-declared: Vivado derives them, and a hand
# create_generated_clock beside the derived one is how this family produced a
# phantom -23.5 ns WNS (project_ddr2_char_wsysi_invalid_genclock). They are
# referenced by pin below.
#   CLKOUT0  400 MHz  sys4x (DDR3 CK, the PHY's serialisers; 320 at 80 MHz)
#   CLKOUT1  100 MHz  sys   (controller, harness, PHY sys_clk; SYS_CLK_HZ)
#   CLKOUT2  200 MHz  IDELAYCTRL reference
# Nothing below names a frequency: the derived clocks follow scoria_char_top's
# CLK_HZ generic, and the 0.2 ns budget applies at either point.

# ---- asynchronous board I/O ------------------------------------------------
set_false_path -from [get_ports uart_rx]
set_false_path -to   [get_ports uart_tx]
set_false_path -from [get_ports cpu_reset_n]
set_false_path -to   [get_ports {led[*]}]

##==============================================================================
## Configuration CSRs are FALSE PATHS (Micro Architect, 2026-11-08; handbook
## fpga/cmn-infra/build-flows "Configuration CSRs are false paths").
##
## The host programs scoria's configuration -- JEDEC timings, DFI phase and PHY
## timing, init waits and mode registers, ZQ and write-leveling timings,
## scheduler / page-policy / refresh knobs, the address map, the monitor's
## thresholds and windows -- before traffic and never during it. Declared false
## from the PeakRDL field storage of scoria_csr (u_ctrl = scoria_top_geared,
## u_core = scoria_top, u_csr = scoria_csr; gabbro's csr sits one level up).
##
## gabbro's list, plus scoria's own configuration registers (scoria TASK-012):
## SCHED_KNOBS / SCHED_FR_DIR / SCHED_BANK_DIR (latched by mc_scheduler_plane
## at a 512-cycle quiet point, so never live under traffic), SCHED_FAIR_CFG
## (MC-037 cap / mode; the host writes it before a run like every other knob),
## and REF_TIMING_PB (LPDDR3 per-bank refresh timings). SCHED_WR_WM and
## REF_CTRL are in gabbro's list already.
##
## NOT in the list, deliberately: CTRL (init_force_restart, a pulse;
## restart_quiesce_en is sampled at the restart edge), WRLVL_CFG (wrlvl_strobe
## is a single pulse), MON_CTRL (enables that clear tables), MON_WATERMARK
## (flush pulses), and every status / statistics register. A field software
## toggles while traffic runs stays timed. A new scoria_csr configuration
## register goes into this list in the same change that adds it.
##==============================================================================
set_false_path -from [get_cells -hierarchical -regexp \
    {.*u_ctrl/u_core/u_csr/field_storage_reg\[(TIMINGS_[A-Z_0-9]+|DFI_PHASE|PHY_TIMING|REFRESH_TUNING|ADDR_MAP|INIT_TIMING[012]|MR[0-3]|ZQ_CFG|ZQ_INTERVAL|WRLVL_TIMING[012]|SCHED_POLICY|SCHED_WR_WM|PAGE_POLICY_CFG|PAGE_TIMEOUT_CFG|REF_CTRL|SCHED_KNOBS|SCHED_FR_DIR|SCHED_BANK_DIR|SCHED_FAIR_CFG|REF_TIMING_PB|MON_LATENCY_THRESH|MON_ROUTE|MON_CORE_EV|MON_BASE_ADDR|MON_LIMIT_ADDR|MON_ERR_BASE_ADDR|MON_ERR_LIMIT_ADDR)\].*}]

## The harness CSR's static configuration words: DFI tuning (cmd_delay and
## the read-data delay), the controller cfg / capability words, the
## response-delay knobs, the timer's expected beats, the histogram select.
## The PHY CSR indirection (r_phy_csr_*) is a pulse-and-data handshake and
## stays timed, as do clear / freeze / soft-reset.
set_false_path -from [get_cells -hierarchical -regexp \
    {.*u_harness_csr/r_(ctrlr_cfg|ctrlr_cap|dfi_tuning|rd_resp_delay_cyc|wr_resp_delay_cyc|timer_expected_beats|obs_hist_sel)_reg.*}]

##==============================================================================
## Timing budget (Micro Architect, 2026-11-08; handbook fpga/cmn-infra/timing-closure):
## the placement spread is paid for in the constraint. A report is "closed"
## only when WNS >= 0 under this uncertainty on the controller clock.
##==============================================================================
set_clock_uncertainty -setup 0.200 [get_clocks -of_objects [get_pins u_mmcm/CLKOUT1]]
