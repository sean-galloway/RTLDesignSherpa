# Filelist for gabbro_top_geared_tb (the cocotb DV wrapper around gabbro_top_geared).
#
# The DUT closure comes from the product's OWN filelist -- never hand-list
# common-ip sources here.
-f $REPO_ROOT/projects/components/mem-ctrl-ip/perf-efficient-ip/gabbro-ddr3-lpddr3/rtl/filelists/top/gabbro_top_geared.f
$REPO_ROOT/projects/components/mem-ctrl-ip/perf-efficient-ip/gabbro-ddr3-lpddr3/dv/tb/gabbro_top_geared_tb.sv
