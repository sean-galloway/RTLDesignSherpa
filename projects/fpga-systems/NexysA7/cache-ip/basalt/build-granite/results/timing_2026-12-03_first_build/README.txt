basalt TASK-001 step 7, rig (b), first build (2026-12-03): the old-layout build
(NexysA7/cache-ip/basalt-granite, since removed), whose client RTL differs from
rtl/granite_ext_client.sv only in its register block. Routed: 45,240 LUT, 70 BRAM
tiles, WNS -2.185 ns under the 0.2 ns budget, 1,955 failing endpoints, 1,949 in
basalt. timing_buckets.tsv: bin/vivado_timing_failures.py --bucketize;
path_*.txt: report_timing on the routed dcp per cone. Evidence for basalt ISSUE-003.
