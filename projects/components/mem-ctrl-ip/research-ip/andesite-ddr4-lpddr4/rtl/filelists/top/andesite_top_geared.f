# Filelist for andesite_top_geared (andesite_top + the formal AXI dwidth
# converters). Composes andesite_top.f rather than re-listing its closure
# (scoria_top_geared.f's rule: two lists that must agree will not stay agreed).
-f $REPO_ROOT/projects/components/mem-ctrl-ip/research-ip/andesite-ddr4-lpddr4/rtl/filelists/top/andesite_top.f

# ---- AXI data-width converters (host <-> DW), the only thing geared adds ----
-f $REPO_ROOT/projects/components/utility-ip/converters/rtl/filelists/axi_data_upsize.f
-f $REPO_ROOT/projects/components/utility-ip/converters/rtl/filelists/axi_data_dnsize.f
-f $REPO_ROOT/projects/components/utility-ip/converters/rtl/filelists/axi4_dwidth_converter_wr.f
-f $REPO_ROOT/projects/components/utility-ip/converters/rtl/filelists/axi4_dwidth_converter_rd.f

# ---- geared wrapper ----
$REPO_ROOT/projects/components/mem-ctrl-ip/research-ip/andesite-ddr4-lpddr4/rtl/top/andesite_top_geared.sv
