# Filelist for diorite_top_geared_tb (the cocotb DV wrapper around diorite_top_geared).
#
# The DUT closure comes from the product's OWN filelist -- never hand-list
# common-ip sources here.
-f $REPO_ROOT/projects/components/mem-ctrl-ip/perf-efficient-ip/diorite-ddr4-lpddr4/rtl/filelists/top/diorite_top_geared.f
$REPO_ROOT/projects/components/mem-ctrl-ip/perf-efficient-ip/diorite-ddr4-lpddr4/dv/tb/diorite_top_geared_tb.sv
