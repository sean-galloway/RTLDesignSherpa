basalt TASK-005 (read-miss path: the fill AR leaves one cycle after the
verdict) on the Genesys2, 2026-12-08.

Built from clean worktrees of 014d7964b with only basalt_ctrl.sv changed:
  (a) r_m_vd is set at allocation when the victim is clean and the way is
      not fenced (no victim job to wait for);
  (b) the fill allocated in the verdict cycle is an AR candidate in that
      same cycle.
Sim: read miss AR to first R 14 -> 12, AR to last R 21 -> 19. Geometry as
TASK-004's adopted build (../dirty_2026-12-07/, t4v8): 128 KB, 8 ways,
8 MSHRs, victim 8, 3 write slots.

  t5v8  ADOPTED (bitstream kept here)

All four sequences pass, 30/30 A/B rows, 0 failed rows, one programming
(program rc=0, run rc=0); GEOM read back as above.

rd2 (over-capacity re-read, every read a clean miss), cycles a line
ratio to the bypass:
                    t4v8    t5v8
  256k d1          1.383   1.286
  1m d1            1.383   1.286
  1m d4 counter    1.347   1.277
  1m d16 counter   1.069   1.067
  1m d4 fixed      1.461   1.375
rd2 latency mean, AR to first R: 1m d4 counter 38.0 -> 35.5, 1m d1 37.94
-> 34.57.

rd1 (the first over-capacity pass, every miss also evicts a dirty line for
the first 2/3 of the region):
  counter rows improve (1m d1 815,096 -> 766,819; 1m d4 234,598 ->
  229,852);
  fixed rows at depth >= 4 are SLOWER: 1m d4 fixed 710,381 -> 755,179
  (+6.3%), 256k d4 fixed 201,089 -> 207,465 (+3.2%); d16 fixed the same.
  Eight earlier t4v8-family runs held 1m d4 fixed at 710.3k +-100, so this
  is the build, not run-to-run spread. The cause is in gabbro, not
  basalt; see basalt TASK-005 ("gabbro interaction").
Fit rows (16k-128k), every write pass: unchanged.

Timing (sys 100 MHz, 0.200 ns uncertainty budget, 0 failing endpoints):
  AltSpreadLogic_high  WNS +0.521 / WHS +0.009  (the board bitstream)
  Explore              WNS +0.975 / WHS +0.032
  ExtraNetDelay_high   WNS +0.568 / WHS +0.050
The Nexys A7 rig (b) at 75 MHz was built (no board run) to check the new
verdict-to-AR path: ../../../../../NexysA7/cache-ip/basalt/build-granite/
results/readmiss_2026-12-08/.

csv/basalt_readmiss_2026-12-08.csv: wr, rd1, rd2 cycles per row for t4v8
and t5v8, the bypass rd2, and the rd2 latency means.
