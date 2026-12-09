basalt TASK-005 board re-run on gabbro's fast-read release fix
(mem-ctrl memory-controllers BUG-009, 93c66f435), Genesys2, 2026-12-09.

Built from clean worktrees of 93c66f435. basalt is unchanged from
../readmiss_2026-12-08/ (t5v8: 128 KB, 8 ways, 8 MSHRs, victim 8, 3 write
slots). The only design change is gabbro's: the fast-read release re-arms
on the spans of the delayed commands (FAST_REARM_SPAN, gabbro default 1)
instead of an idle run of the largest timing CSR. Each worktree sourced its
own env_python; every Vivado log names 583 worktree sources and none from
the main tree. Not built at HEAD: d86eca38c (pumice TASK-063 round 8)
changes mc_scheduler_plane / mc_axi4_plane again after the fix.

  t5v8g  (bitstream kept here)

All four sequences pass, 30/30 A/B rows, 0 failed rows, one programming
(program rc=0; the first run-basalt_ab stopped in init on a missing,
gitignored PHY CSR map in the worktree, before any DRAM access; the map
was copied from the main tree and the A/B re-run on the same programming).
GEOM read back as above.

rd1 (the first over-capacity pass), cycles. The rd1 fixed-ID regression
of t5v8 is gone, and those rows are now faster than before TASK-005:
                    t4v8      t5v8     t5v8g
  256k d4 fixed   201,089   207,465   190,737
  256k d16 fixed  201,183   207,486   196,057
  1m d4 fixed     710,381   755,179   675,191   (-5.0% vs t4v8)
  1m d16 fixed    710,237   755,159   675,229
  1m d4 counter   234,598   229,852   206,297   (-10.2% vs t5v8)
  256k d4 counter  69,277    69,445    66,659
Other rd1 rows unchanged (within 0.6%).

rd2 ratio to the bypass: unchanged from t5v8 (1m d1 1.286, 1m d4 counter
1.277, 1m d16 counter 1.067, 1m d4 fixed 1.375). rd2 already ran with the
fast release armed in t5v8.

Writes and the bypass: unchanged (within 0.1%). The gain is the shape the
BUG-009 trace named: reads interleaved with dirty write-backs, which kept
clearing the fast release and (with TASK-005's earlier AR) never let it
re-arm.

Timing (sys 100 MHz, 0.200 ns uncertainty budget, 0 failing endpoints):
                       t5v8g            t5v8 (12-08)
  AltSpreadLogic_high  +0.585 / +0.011  +0.521 / +0.009  (the board bitstream)
  Explore              +0.885 / +0.032  +0.975 / +0.032
  ExtraNetDelay_high   +0.966 / +0.034  +0.568 / +0.050

csv/basalt_gabbrofix_2026-12-09.csv: per row, wr / rd1 / rd2 cycles for
t5v8 and t5v8g (rd1 also t4v8), the bypass rd2 of both runs, the rd2
ratios and the t5v8g rd2 latency mean.
