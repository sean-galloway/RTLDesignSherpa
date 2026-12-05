# monbus_tally_lanes_axil -- the MonBus tally with one packet-stream lane per
# client (each its own monbus_pkt_tally) behind monbus_tally_axil's count and
# config ports; control registers in the generated tally_regs regblock.
-f $REPO_ROOT/rtl/amba/filelists/monitor_pkgs.f
-f $REPO_ROOT/projects/components/utility-ip/misc/rtl/filelists/monbus_pkt_tally.f
$REPO_ROOT/projects/components/utility-ip/misc/rtl/regs/generated/rtl/tally_regs_top_pkg.sv
$REPO_ROOT/projects/components/utility-ip/misc/rtl/regs/generated/rtl/tally_regs_top.sv
$REPO_ROOT/projects/components/utility-ip/misc/rtl/monbus_tally_lanes_axil.sv
