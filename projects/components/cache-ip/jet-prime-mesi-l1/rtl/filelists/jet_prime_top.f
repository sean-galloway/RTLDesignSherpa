# Filelist for jet_prime_top
# Location: projects/components/cache-ip/jet-prime-mesi-l1/rtl/filelists/jet_prime_top.f
#
# The jet pair-rig top (Task 8), recomposed onto the cache-ip planes
# (Task 4): jet_prime_cpu_plane (GAXI frontend + D-6 request skid + J4 response
# sequencer) + jet_prime_coh_core (jet control closure + the UNCHANGED
# common-ip slice + the integration glue) + l1_axi4_plane (ACE snoop
# responder + the house AXI4 monlite transports, DECISION D3 + the
# AC-pending sn_want throttle), plus the D-7 MonBus merge (jet_prime_mon_merge) and the
# boundary reset_sync.  Own RTL: the top itself; foreign sources only via
# their own filelists.

# CPU plane (frontend + D-6 request skid + J4 response sequencer)
-f $JET_PRIME_ROOT/rtl/filelists/plane/jet_prime_cpu_plane.f

# Coherence-core plane (jet control closure + arrays/repl/engines +
# observers + the integration glue)
-f $JET_PRIME_ROOT/rtl/filelists/plane/jet_prime_coh_core.f

# AXI4 fabric plane (l1_snoop_resp, axi4_master_rd/wr_monlite, D-8
# sideband pass-through, sn_want_o)
-f $CACHE_COMMON_ROOT/rtl/filelists/plane/l1_axi4_plane.f

# Boundary reset synchronizer (complete closure)
-f $REPO_ROOT/rtl/cdc/filelists/reset_sync.f

# The top's MonBus merge (core, fabric and J7 observers -> one port)
-f $JET_PRIME_ROOT/rtl/filelists/jet_prime_mon_merge.f

# monbus_arbiter is no longer instantiated by the top (jet_prime_mon_merge
# replaced it, delta 07); it stays in this closure because the pair-rig
# benches that merge this list (jet_prime_pair_rig_tb, onyx_pair_rig_tb)
# instantiate it to merge the two caches' streams.
-f $REPO_ROOT/rtl/amba/filelists/monbus_arbiter.f

# Pair-rig bench memory slave (AXI4 SDP RAM, complete closure); carried
# here because jet_prime_pair_rig_tb merges jet_prime_top.f + jet_prime_pair_fabric.f.
-f $REPO_ROOT/rtl/amba/filelists/sdpram_slave_axi4_axi4.f

# The pair-rig top itself
$JET_PRIME_ROOT/rtl/top/jet_prime_top.sv
