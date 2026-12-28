# Filelist for mc_store_bank_fifo (common-ip): the per-bank FIFO
# storage-plane. Record expanders (one queue entry per DRAM burst) in front
# of mc_bank_fifo_store.
+incdir+$REPO_ROOT/projects/components/mem-ctrl-ip/common-ip/rtl/includes
+incdir+$REPO_ROOT/rtl/amba/includes
$REPO_ROOT/rtl/amba/includes/reset_defs.svh
-f $REPO_ROOT/projects/components/mem-ctrl-ip/common-ip/rtl/filelists/includes/mc_rec_pkg.f
-f $REPO_ROOT/projects/components/mem-ctrl-ip/common-ip/rtl/filelists/fub/mc_bank_fifo_store.f
$REPO_ROOT/projects/components/mem-ctrl-ip/common-ip/rtl/macro/mc_store_bank_fifo.sv
