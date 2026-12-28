# Formal unit for mc_row_hit_track (memory-controllers MC-033 cut 1): the
# tracker, the storage plane it shadows, and the harness. sby reads the sv2v
# flat (see Makefile); this .f is the unit a linter parses.
-f $REPO_ROOT/projects/components/mem-ctrl-ip/common-ip/rtl/filelists/archive/mc_storage_plane.f
-f $REPO_ROOT/projects/components/mem-ctrl-ip/common-ip/rtl/filelists/fub/mc_row_hit_track.f
$REPO_ROOT/formal/mc_common/mc_row_hit_track/formal_row_hit_track.sv
