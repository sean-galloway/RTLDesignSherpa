# Equivalence unit for mc_cmd_arb_frfcfs (memory-controllers MC-032 classify fold):
# the DUT's own filelist and the golden copy's. yosys reads the two sv2v flats
# (see Makefile, equiv.ys); this .f is the unit a linter parses.
-f $REPO_ROOT/projects/components/mem-ctrl-ip/common-ip/rtl/filelists/fub/mc_cmd_arb_frfcfs.f
-f $REPO_ROOT/formal/mc_common/mc_cmd_arb_frfcfs/filelists/gold.f
