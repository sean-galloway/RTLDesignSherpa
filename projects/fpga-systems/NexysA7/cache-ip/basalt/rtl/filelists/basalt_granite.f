#==============================================================================
# basalt_granite.f -- rig (b) board build (build-granite): granite_char_top
# (75 MHz) with basalt at the harness's EXT_AXI insertion point
#==============================================================================
# GRANITE_EXT_CLIENT builds granite_ext_client in granite_char_top.
#==============================================================================

+define+GRANITE_EXT_CLIENT

-f $REPO_ROOT/projects/fpga-systems/NexysA7/mem-ctrl-ip-ddr2/targets/granite/rtl/filelists/granite_char_harness.f
-f $REPO_ROOT/projects/fpga-systems/NexysA7/cache-ip/basalt/rtl/filelists/granite_ext_client.f
