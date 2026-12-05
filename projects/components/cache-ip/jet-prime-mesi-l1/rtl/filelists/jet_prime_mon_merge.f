# Filelist for jet_prime_mon_merge
# Location: projects/components/cache-ip/jet-prime-mesi-l1/rtl/filelists/jet_prime_mon_merge.f
#
# jet_prime_top's MonBus merge: the core, fabric and J7 observer streams
# onto the top's one MonBus port, round-robin, one packet a cycle.

# reset_defs.svh -- ALWAYS_FF_RST/RST_ASSERTED macros.
-f $REPO_ROOT/rtl/amba/filelists/reset_defs.f

# House monitor packet format
+incdir+$REPO_ROOT/rtl/amba/includes
-f $REPO_ROOT/rtl/amba/filelists/monitor_pkgs.f

# Output stage (gaxi_skid_buffer)
-f $REPO_ROOT/rtl/amba/filelists/gaxi_skid_buffer.f

$JET_PRIME_ROOT/rtl/fub/jet_prime_mon_merge.sv
