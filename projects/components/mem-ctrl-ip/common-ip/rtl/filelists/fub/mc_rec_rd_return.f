# Filelist for mc_rec_rd_return (common-ip; memory-controllers MC-043): the
# record store's read return, a plain FIFO in issue order -- burst entries
# taken at issue (the credit), a block-RAM beat FIFO and its latency skid,
# and the R beat window. Built on the shared gaxi_fifo_sync.
+incdir+$REPO_ROOT/projects/components/mem-ctrl-ip/common-ip/rtl/includes
+incdir+$REPO_ROOT/rtl/amba/includes
$REPO_ROOT/rtl/amba/includes/reset_defs.svh
-f $REPO_ROOT/rtl/amba/filelists/gaxi_fifo_sync.f
$REPO_ROOT/projects/components/mem-ctrl-ip/common-ip/rtl/fub/mc_rec_rd_return.sv
