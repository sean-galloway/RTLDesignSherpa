# Filelist for l1_mon_group_queue
# Location: projects/components/cache-ip/common-ip/rtl/filelists/l1_mon_group_queue.f
#
# The cycle-group output engine of the cache-ip drop-and-count MonBus
# observers (l1_monlite / jet_prime_monlite with GROUP_QUEUE=1): one queue
# entry per busy cycle carrying every co-firing class, serialized one
# packet a cycle.

# reset_defs.svh -- ALWAYS_FF_RST/RST_ASSERTED macros.
-f $REPO_ROOT/rtl/amba/filelists/reset_defs.f

# House monitor packet format (single source of truth for the 128-bit layout)
+incdir+$REPO_ROOT/rtl/amba/includes
-f $REPO_ROOT/rtl/amba/filelists/monitor_pkgs.f

# Queue storage (gaxi_fifo_sync, distributed memory, mux read)
-f $REPO_ROOT/rtl/amba/filelists/gaxi_fifo_sync.f

$CACHE_COMMON_ROOT/rtl/fub/l1_mon_group_queue.sv
