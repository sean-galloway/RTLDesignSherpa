# Golden copy of mc_cmd_arb_frfcfs for the equivalence proof (see mc_cmd_arb_frfcfs_gold.sv).
# mc_row_lane is not listed: the copy instantiates the live mc_row_lane from the DUT flat.
+incdir+$REPO_ROOT/projects/components/mem-ctrl-ip/common-ip/rtl/includes
+incdir+$REPO_ROOT/rtl/amba/includes
$REPO_ROOT/rtl/amba/includes/reset_defs.svh
-f $REPO_ROOT/projects/components/mem-ctrl-ip/common-ip/rtl/filelists/includes/mc_common_pkg.f
$REPO_ROOT/formal/mc_common/mc_cmd_arb_frfcfs/mc_cmd_arb_frfcfs_gold.sv
