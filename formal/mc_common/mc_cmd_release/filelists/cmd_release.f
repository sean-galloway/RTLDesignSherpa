# Formal unit for mc_cmd_release (memory-controllers BUG-009): the release
# line and the harness. sby reads the sv2v flat (see Makefile); this .f is the
# unit a linter parses.
-f $REPO_ROOT/projects/components/mem-ctrl-ip/common-ip/rtl/filelists/fub/mc_cmd_release.f
$REPO_ROOT/formal/mc_common/mc_cmd_release/formal_cmd_release.sv
