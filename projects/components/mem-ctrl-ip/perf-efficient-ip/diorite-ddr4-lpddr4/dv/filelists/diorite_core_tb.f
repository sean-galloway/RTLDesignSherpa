# Filelist for diorite_core_tb (the cocotb DV wrapper around diorite_core).
#
# The DUT closure comes from the product's OWN filelist -- never hand-list
# common-ip sources here; they rot when a block's internal deps change.
-f $REPO_ROOT/projects/components/mem-ctrl-ip/perf-efficient-ip/diorite-ddr4-lpddr4/rtl/filelists/top/diorite.f
$REPO_ROOT/projects/components/mem-ctrl-ip/perf-efficient-ip/diorite-ddr4-lpddr4/dv/tb/diorite_core_tb.sv
