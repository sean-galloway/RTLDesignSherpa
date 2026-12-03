# ==============================================================================
# gabbro (DDR3 v3 product controller) - Master Filelist for Verilator Lint
# ==============================================================================
#
# Purpose: the compile closure for every module this area owns.
# Usage:   verilator --lint-only -f filelists/gabbro_all.f
#
# `-f` includes each block's own filelist; never hand-list sources here.
# No CSR block or geared top yet (the next step); add their lists here when
# they land.

+incdir+$REPO_ROOT/rtl/amba/includes

# --- SKU package ---
-f $REPO_ROOT/projects/components/mem-ctrl-ip/product-ip/gabbro-ddr3-lpddr3/rtl/filelists/includes/gabbro_pkg.f

# --- Tops ---
-f $REPO_ROOT/projects/components/mem-ctrl-ip/product-ip/gabbro-ddr3-lpddr3/rtl/filelists/top/gabbro.f
