# Timing for the LiteDRAM DDR3 yardstick on the Genesys 2.
#
# The input clock is created in board_pins.xdc; the core's PLL outputs are
# derived by Vivado, never re-declared (a hand create_generated_clock beside
# a derived one is this family's phantom -23.5 ns WNS). The core's own XDC
# (gen/board/gateware/litedram_genesys2_ddr3.xdc: mr_ff / ars_ff CDC) is added
# by create_project.tcl.

# ---- asynchronous board I/O -------------------------------------------------
set_false_path -from [get_ports uart_rx]
set_false_path -to   [get_ports uart_tx]
set_false_path -from [get_ports cpu_reset_n]
set_false_path -to   [get_ports {led[*]}]

# ---- the core's CRG reset crossing (scoria/build-litedram board_pins.xdc) ---
# The core's reset synchroniser is bare FDCEs clocked by the raw 200 MHz
# input; the first stage takes its D from sys-domain reset CSR logic. That
# single pin is the asynchronous crossing; the chain behind it stays timed.
# No -quiet: if the name moves, WNS goes negative and says so.
set_false_path -to [get_pins u_litedram/FDCE/D]

# ---- the harness CSR's static configuration words (gabbro's timing.xdc list,
# minus the gabbro_csr fields this build does not have). ------------------------
set_false_path -from [get_cells -hierarchical -regexp \
    {.*u_harness_csr/r_(ctrlr_cfg|ctrlr_cap|dfi_tuning|rd_resp_delay_cyc|wr_resp_delay_cyc|timer_expected_beats|obs_hist_sel)_reg.*}]

# ---- the 0.2 ns placement budget on the controller clock ----------------------
# (handbook fpga/cmn-infra/timing-closure): closed only with WNS >= 0 under it.
# The sys clock is the one clocking the harness (= the core's user_clk).
set_clock_uncertainty -setup 0.200 [get_clocks -of_objects [get_pins u_harness/r_soft_rst_n_reg/C]]
