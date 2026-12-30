# Filelist for diorite_top_geared (diorite_core + CSR + reset synchronizers +
# formal AXI dwidth converters). Host AXI width decoupled from the 256-bit DFI
# word via axi4_dwidth_converter_wr/rd.
#
# COMPOSES diorite.f rather than re-listing its closure (gabbro_top_geared.f's
# shape): two lists that must agree will not stay agreed.

# ---- diorite SKU plane selection (common-ip only) ----
-f $REPO_ROOT/projects/components/mem-ctrl-ip/perf-efficient-ip/diorite-ddr4-lpddr4/rtl/filelists/top/diorite.f

# ---- PeakRDL CSR regblock ----
-f $REPO_ROOT/projects/components/mem-ctrl-ip/perf-efficient-ip/diorite-ddr4-lpddr4/rtl/filelists/top/diorite_csr.f

# ---- boundary reset synchronizers (one per clock domain) ----
-f $REPO_ROOT/rtl/cdc/filelists/reset_sync.f

# ---- AXI data-width converters (host <-> DW) ----
-f $REPO_ROOT/projects/components/utility-ip/converters/rtl/filelists/axi_data_upsize.f
-f $REPO_ROOT/projects/components/utility-ip/converters/rtl/filelists/axi_data_dnsize.f
-f $REPO_ROOT/projects/components/utility-ip/converters/rtl/filelists/axi4_dwidth_converter_wr.f
-f $REPO_ROOT/projects/components/utility-ip/converters/rtl/filelists/axi4_dwidth_converter_rd.f

# ---- geared wrapper ----
$REPO_ROOT/projects/components/mem-ctrl-ip/perf-efficient-ip/diorite-ddr4-lpddr4/rtl/top/diorite_top_geared.sv
