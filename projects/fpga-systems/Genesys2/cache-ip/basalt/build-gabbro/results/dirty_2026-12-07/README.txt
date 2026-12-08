basalt TASK-004 (writes that evict dirty lines) on the Genesys2, 2026-12-07.

Built from clean worktrees of 0602db4ff (TASK-003) with only basalt's three
RTL files applied (basalt_ctrl, basalt_victim, basalt_top): the allocating
write follows its victim's copy-out beat by beat, the copy engine streams
lines back to back, the drain sequencer queues the next AW under the
current W. 3 write slots in both. The "before" column is TASK-003's adopted
build (../wrslots_2026-12-06/, ws3, victim 4).

  t4v8  victim 8   ADOPTED as this rig's default (bitstream kept here)
  t4v4  victim 4   the victim buffer bounds the new path (victim-full on
                   10,411 of 16,384 lines at 1m d4)

Both: all four sequences pass, 30/30 A/B rows, 0 failed rows, each on a
fresh programming; GEOM read back victim 8 / 4, 3 write slots. (The first
t4v8 run had init fail: the worktree lacked the untracked generated
scoria PHY CSR map, so DDR3 was never levelled and every row, bypass
included, mismatched. Copied in, reprogrammed, rerun: the run kept here.)

Over-capacity write passes, cycles a line (bypass in the CSV):
                   before   t4v4   t4v8   bypass
  256k d4           9.48    9.04   8.07    8.44
  256k d16          9.47    9.04   8.07    8.01
  1m d4            10.57    9.81   8.12    8.43
  1m d16           10.57    9.81   8.12    8.00
  1m d1            33.75   25.88  25.88   28.36
Fit write passes (16k-128k) and every read pass: unchanged.

t4v8 timing over three placements (sys 100 MHz, 0.200 ns budget, 0 failing):
  AltSpreadLogic_high +0.230 / WHS +0.015  (the board bitstream; the worst
                      path is gabbro's read-converter reset fanout, a
                      0-level route; no basalt path among the 20 worst)
  Explore             +0.737 / +0.042  (basalt's r_c_mset -> rtab)
  ExtraNetDelay_high  +0.845 / +0.049
t4v4 AltSpreadLogic_high +0.682 / +0.038.
basalt t4v8 9,680 LUT / 6,163 FF; t4v4 9,313 / 5,946; before (ws3, victim
4) 9,323 / 5,936: the RTL change is area-neutral, 8 entries cost +367 LUTs.

csv/basalt_dirty_2026-12-07.csv: write and rd2 cycles per row and build.
