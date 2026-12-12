# Filelist for mc_rec_rd_intake (common-ip; memory-controllers MC-043 record store)
# Read record intake: whole AR in, one record per page chunk out, R framed by
# the issue-time beat window. Replaces chopper + mc_rd_intake on the record path.
+incdir+$REPO_ROOT/projects/components/mem-ctrl-ip/common-ip/rtl/includes
+incdir+$REPO_ROOT/rtl/amba/includes
$REPO_ROOT/rtl/amba/includes/reset_defs.svh
-f $REPO_ROOT/projects/components/mem-ctrl-ip/common-ip/rtl/filelists/includes/mc_rec_pkg.f
-f $REPO_ROOT/rtl/amba/filelists/gaxi_skid_buffer.f
-f $REPO_ROOT/rtl/amba/filelists/axi4_slave_rd.f
-f $REPO_ROOT/projects/components/mem-ctrl-ip/common-ip/rtl/filelists/fub/mc_addr_mapper.f
-f $REPO_ROOT/projects/components/mem-ctrl-ip/common-ip/rtl/filelists/fub/mc_rec_page_split.f
$REPO_ROOT/projects/components/mem-ctrl-ip/common-ip/rtl/fub/mc_rec_rd_intake.sv
