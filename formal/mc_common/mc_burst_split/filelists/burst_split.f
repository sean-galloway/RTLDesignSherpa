# Formal unit for the old path's host-burst split (memory-controllers BUG-010):
# the DUTs' own filelists and the two harnesses. sby reads the sv2v flat the
# Makefile builds; this .f is the unit a linter parses.
-f $REPO_ROOT/projects/components/mem-ctrl-ip/common-ip/rtl/filelists/archive/mc_wr_splitter.f
-f $REPO_ROOT/projects/components/mem-ctrl-ip/common-ip/rtl/filelists/archive/mc_wr_intake.f
-f $REPO_ROOT/projects/components/mem-ctrl-ip/common-ip/rtl/filelists/archive/mc_rd_intake.f
$REPO_ROOT/formal/mc_common/mc_burst_split/formal_wr_split.sv
$REPO_ROOT/formal/mc_common/mc_burst_split/formal_rd_split.sv
