# Filelist for gabbro_core_tb (the cocotb DV wrapper around gabbro_core).
#
# The DUT closure comes from the product's OWN filelist -- never hand-list
# common-ip sources here; they rot when a block's internal deps change.
-f $REPO_ROOT/projects/components/mem-ctrl-ip/perf-efficient-ip/gabbro-ddr3-lpddr3/rtl/filelists/top/gabbro.f
$REPO_ROOT/projects/components/mem-ctrl-ip/perf-efficient-ip/gabbro-ddr3-lpddr3/dv/tb/gabbro_core_tb.sv
