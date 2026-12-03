# ref_mem_lat: the reference rig's programmable memory read latency, an AR
# delay line in front of the block RAM (basalt TASK-001 step 6, basalt PRD
# D11). Consumer: ref_genesys2_top.f (REF_CACHE_SEL 4 to 6 instantiate it).
-f $REPO_ROOT/rtl/amba/filelists/reset_defs.f
-f $REPO_ROOT/rtl/amba/filelists/gaxi_fifo_sync.f
$REF_FRAMEWORK_ROOT/rtl/ref_mem_lat.sv
