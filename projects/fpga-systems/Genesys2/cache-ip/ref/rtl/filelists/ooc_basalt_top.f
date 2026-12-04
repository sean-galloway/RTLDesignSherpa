# basalt_top (the basalt memory-side L2 with its counters and, unless
# USE_MONITOR=0, its D9 observer) for the out-of-context cost rows
# (basalt PRD criterion 6, TASK-001 step 8).
+incdir+$REPO_ROOT/rtl/amba/includes
+incdir+$REPO_ROOT/projects/components/cache-ip/common-ip/rtl/includes
-f $BASALT_ROOT/rtl/filelists/basalt_top.f
