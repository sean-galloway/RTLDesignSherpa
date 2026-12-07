basalt TASK-003 (a third write slot) on the Genesys2, 2026-12-06.

Built from clean worktrees of b5752eb70 with only the cache-ip changes
(basalt_ctrl's WR_SLOTS generalisation, the BASALT_WR_SLOTS define and the
client's GEOM2 register). Victim 4 in both. The 2-slot comparison row is the
perf pass's adopted build (../perf_2026-12-06/, t_v4).

  ws3  3 write slots   ADOPTED as this rig's default
  ws4  4 write slots   +1..3% over capacity only, +258 LUT over ws3

Both: all four sequences pass, 30/30 A/B rows, 0 failed rows, each on a fresh
programming; GEOM2 read back 3 and 4. (The first attempt at both builds was
terminated by an outside SIGTERM at 22:22:28 mid-implementation; rebuilt.)

Write passes, basalt cycles (bypass in the CSV):
  16k-128k, depth 4/16: 2,704 (2 slots) -> 2,069 (3), 8.08 a line: the W
                        channel's bound; basalt now 1.00-1.06x the bypass
  1m depth 4:           245,174 -> 173,243 (-29%); 4 slots 168,035
  256k depth 4:          53,477 ->  38,822 (-27%); 4 slots 38,086
  depth 1 and all reads: unchanged

ws3 timing over three placements (sys 100 MHz, 0.200 ns budget, 0 failing):
  AltSpreadLogic_high +0.831 / WHS +0.048  (the board bitstream, kept)
  Explore             +0.981 / +0.037
  ExtraNetDelay_high  +0.962 / +0.040
ws3 basalt 9,323 LUT / 5,936 FF (2 slots 8,831 / 5,785); ws4 9,581 / 6,083.
