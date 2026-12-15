# Formal unit for mc_cmd_arb_bank's adaptive direction switch with no batch cap
# (memory-controllers MC-045): the DUT's own filelists and the harness. sby reads
# the sv2v flat the Makefile builds (with dir_adapt_props.svh spliced into the
# core); this .f is the unit a linter parses.
-f $REPO_ROOT/projects/components/mem-ctrl-ip/common-ip/rtl/filelists/fub/mc_cmd_arb_bank.f
-f $REPO_ROOT/projects/components/mem-ctrl-ip/common-ip/rtl/filelists/fub/mc_sched_blk_mask.f
$REPO_ROOT/formal/mc_common/mc_dir_adapt/formal_dir_adapt.sv
