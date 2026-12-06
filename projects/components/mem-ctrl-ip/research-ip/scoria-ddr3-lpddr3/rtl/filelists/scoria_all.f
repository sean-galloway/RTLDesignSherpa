# ==============================================================================
# scoria (DDR3/LPDDR3 memory controller) - Master Filelist for Verilator Lint
# ==============================================================================
#
# Purpose: the compile closure for every module this area owns, so that
#          `make lint-mem-ctrl-ip/research-ip/scoria-ddr3-lpddr3` has sources.
# Usage:   verilator --lint-only -f filelists/scoria_all.f
#
# `-f` includes each block's own filelist; never hand-list sources here.
#
# Written 2026-09-30. Until then this area had no rtl/Makefile and no master
# filelist, so it had NO lint gate at all -- and registering it in
# projects/components/Makefile's COMPONENTS list would have broken the repo's
# `make lint-all`, which runs `make -C <comp>/rtl lint-all` for every entry and
# exits on the first failure.
#
# scoria TASK-010 (2026-12-05): scoria is the common-ip plane stack now; the
# scoria-only FUBs and the scoria_scheduler_plane macro are retired. What this
# area owns is scoria_pkg, scoria_core, scoria_csr, scoria_top and
# scoria_top_geared; each top list carries its own closure.
# ==============================================================================

+incdir+$REPO_ROOT/rtl/amba/includes
+incdir+$REPO_ROOT/projects/components/mem-ctrl-ip/research-ip/scoria-ddr3-lpddr3/rtl/includes

# --- top tier (pulls the generated CSR block and every common plane) ---
-f $REPO_ROOT/projects/components/mem-ctrl-ip/research-ip/scoria-ddr3-lpddr3/rtl/filelists/top/scoria_top_geared.f
