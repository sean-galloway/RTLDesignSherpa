basalt TASK-002 perf pass on the Genesys2, 2026-12-06 (basalt ISSUE-006).

Every build is HEAD 8dc8f841e plus the GEOM plumbing (BASALT_* geometry defines,
client GEOM register at 0x40), built in clean worktrees so the mem-ctrl area's
uncommitted edits stayed out. Hashes in bitstreams.sha256; only the candidate's
bitstream is kept (the other worktree builds were overwritten by later builds).

  perf_v2   PRD geometry (victim 2)          baseline; matches the morning run
  perf_v4   victim 4                          over-capacity writes -13..-19%
  t_v4      copy-start trim + victim 4        THE CANDIDATE: fit writes -4.5%
  t_v4m16   copy-start trim + victim 4, MSHR 16  only the two over-capacity d16
                                              counter read rows, -6%, for +4,350 LUT
  (victim 8: rejected by basalt's elaboration check, VICTIM_DEPTH is 1 to 4)

All four: 30/30 A/B rows, 0 failed rows. perf_v4's log shows a basalt_regs walk
failure (MON_PERF_MASK 0xF800): that run reused a programming left by an
aborted run (missing host file in the fresh worktree, init never levelled), so
the client's registers were not at reset; every other sequence passed. The
others were each run on a fresh programming and pass every sequence.

The candidate's timing over three placements (sys 100 MHz, 0.200 ns budget),
0 failing endpoints: AltSpreadLogic_high WNS +0.910 / WHS +0.024 (the bitstream
run on the board), Explore +0.565 / +0.053, ExtraNetDelay_high +0.946 / +0.038.
basalt 8,831 LUT / 5,785 FF (perf_v2 8,734 / 5,669).

csv/basalt_perf_pass_2026-12-06.csv: write and rd2 cycles per row and build.
