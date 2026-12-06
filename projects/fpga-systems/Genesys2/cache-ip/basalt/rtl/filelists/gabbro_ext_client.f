#==============================================================================
# gabbro_ext_client.f -- basalt TASK-002: basalt, with a bypass, between
# gabbro's engines and the gabbro DDR3 controller on the Genesys2
#==============================================================================
# The client is rig (b)'s granite_ext_client (its own filelist, by reference)
# behind the name gabbro_char_top's GABBRO_EXT_CLIENT hook instantiates.
# Env: REPO_ROOT, BASALT_ROOT, CACHE_COMMON_ROOT (the build Makefile and the
# sim wrapper set them).
#==============================================================================

-f $REPO_ROOT/projects/fpga-systems/NexysA7/cache-ip/basalt/rtl/filelists/granite_ext_client.f
$REPO_ROOT/projects/fpga-systems/Genesys2/cache-ip/basalt/rtl/gabbro_ext_client.sv
