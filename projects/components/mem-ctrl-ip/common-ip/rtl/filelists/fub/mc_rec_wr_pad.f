# Filelist for mc_rec_wr_pad (common-ip): the axi4-plane's write padder. It
# turns the host's W beats into whole DRAM bursts with zero-strobe padding,
# for every storage-plane (Micro Architect ruling 2026-12-27).
+incdir+$REPO_ROOT/projects/components/mem-ctrl-ip/common-ip/rtl/includes
+incdir+$REPO_ROOT/rtl/amba/includes
$REPO_ROOT/rtl/amba/includes/reset_defs.svh
-f $REPO_ROOT/projects/components/mem-ctrl-ip/common-ip/rtl/filelists/includes/mc_rec_pkg.f
-f $REPO_ROOT/rtl/amba/filelists/gaxi_fifo_sync.f
$REPO_ROOT/projects/components/mem-ctrl-ip/common-ip/rtl/fub/mc_rec_wr_pad.sv
