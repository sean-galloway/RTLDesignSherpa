# ==============================================================================
# diorite (DDR4 perf-efficient product controller) - Master Filelist for Verilator Lint
# ==============================================================================
#
# Purpose: the compile closure for every module this area owns.
# Usage:   verilator --lint-only -f filelists/diorite_all.f
#
# `-f` includes each block's own filelist; never hand-list sources here.

+incdir+$REPO_ROOT/rtl/amba/includes

# --- SKU package ---
-f $REPO_ROOT/projects/components/mem-ctrl-ip/perf-efficient-ip/diorite-ddr4-lpddr4/rtl/filelists/includes/diorite_pkg.f

# --- CSR ---
-f $REPO_ROOT/projects/components/mem-ctrl-ip/perf-efficient-ip/diorite-ddr4-lpddr4/rtl/filelists/top/diorite_csr.f

# --- Tops ---
-f $REPO_ROOT/projects/components/mem-ctrl-ip/perf-efficient-ip/diorite-ddr4-lpddr4/rtl/filelists/top/diorite.f
-f $REPO_ROOT/projects/components/mem-ctrl-ip/perf-efficient-ip/diorite-ddr4-lpddr4/rtl/filelists/top/diorite_top_geared.f
