## basalt TASK-002 board build: the EXT_AXI client's configuration CSRs are
## FALSE PATHS (Micro Architect, 2026-11-08; handbook fpga/cmn-infra/build-flows
## "Configuration CSRs are false paths"). The same set rig (b) declares in
## granite's XDC, here in a file only this build reads (fpga/tcl/
## create_project.tcl adds it after gabbro's three), so gabbro's own build is
## unchanged.
##
## The client's CTRL fields: the selection in effect (r_l2_en, which changes
## only with both ports quiet) and the AxCACHE override. The host changes them
## only with the engines idle and basalt flushed. The counter select and the
## counters stay timed.
set_false_path -from [get_cells -quiet -hier -filter {NAME =~ *u_client/r_l2_en_reg*}]
set_false_path -from [get_cells -quiet -hier -filter {NAME =~ *u_client/r_cache_ovr_reg*}]
set_false_path -from [get_cells -quiet -hier -filter {NAME =~ *u_client/r_cache_ovr_en_reg*}]

## basalt's MonBus observer configuration (basalt_top mon_cfg_*: enables,
## perf / packet / error masks, the address window). Static between runs: the
## host sets them before a pass starts. The tally's clear / freeze and its
## count / config ports stay timed.
set_false_path -from [get_cells -quiet -hier -filter {NAME =~ *u_client/r_mon_enable_reg*}]
set_false_path -from [get_cells -quiet -hier -filter {NAME =~ *u_client/r_mon_perf_enable_reg*}]
set_false_path -from [get_cells -quiet -hier -filter {NAME =~ *u_client/r_mon_error_enable_reg*}]
set_false_path -from [get_cells -quiet -hier -filter {NAME =~ *u_client/r_mon_win_enable_reg*}]
set_false_path -from [get_cells -quiet -hier -filter {NAME =~ *u_client/r_mon_perf_mask_reg*}]
set_false_path -from [get_cells -quiet -hier -filter {NAME =~ *u_client/r_mon_pkt_mask_reg*}]
set_false_path -from [get_cells -quiet -hier -filter {NAME =~ *u_client/r_mon_error_mask_reg*}]
set_false_path -from [get_cells -quiet -hier -filter {NAME =~ *u_client/r_mon_win_lo_reg*}]
set_false_path -from [get_cells -quiet -hier -filter {NAME =~ *u_client/r_mon_win_hi_reg*}]
