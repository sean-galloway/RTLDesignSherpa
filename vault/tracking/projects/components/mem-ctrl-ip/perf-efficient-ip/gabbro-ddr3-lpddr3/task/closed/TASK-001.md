# TASK-001: gabbro, the DDR3 product -- granite's composition on the DDR3 stack, Genesys2

> Source: Micro Architect, 2026-12-03: "can you also work on a ddr3 granite
> equivalent?" and "use the Genesys2 board for gabbro". DDR3 only (LPDDR is
> deferred on every product until summer 2027, memory-controllers INDEX).

**Status:** closed 2026-12-21 (Micro Architect). Active 2026-12-03; phases
through 5b (row lane on the board, 2026-12-04) done.
**Owner:** TBD

## Decisions (Micro Architect, 2026-12-03)

1. **Board: Genesys2** (Kintex-7 XC7K325T-2, 2 x MT41J256M16, 32-bit DDR3,
   LiteDRAM `k7ddrphy`), reusing `projects/fpga-systems/Genesys2/mem-ctrl-ip/scoria/`'s
   PHY, pin and constraint generators.
2. **scoria's DDR3 blocks are promoted to common-ip** (`mc_xddr3_*`), the
   way every plane granite uses is common-ip: the init sequencer (with
   ZQCL), mode register, ZQCS controller, write-leveling interface, elastic
   refresh and the DDR3 DFI command formatter (which `mc_dfi_3p1_cmd_path`
   already pulls from the scoria tree). scoria switches to the common
   copies and its suite is re-run once; no other scoria work.
3. **Board time after sim is green.** The Genesys2 is shared with the
   cache-ip sessions; bring-up starts by re-proving the PHY with the
   LiteDRAM build, then gabbro.

## Starting point (survey, 2026-12-03)

- granite = `granite_core` / `granite_top_geared` composing common planes
  only (`mc_axi4_plane`, `mc_bank_fifo_store`, `mc_init_plane`,
  `mc_scheduler_plane` with `SCHED_CORE` = BANK_PICK, `mc_training_plane`,
  `mc_dfi_2p1_plane`, `mc_ocelus_plane`), its CSR block derived from
  pumice's RDL, and a top-level suite with its own replay DFI model.
- BANK_PICK (`mc_cmd_arb_bank`) has a ZQ branch (`HAS_ZQ`, tZQCS recovery,
  init > refresh > ZQ > maintenance), never exercised by any test.
- `mc_dfi_3p1_plane` lacks 2p1's `rd_ret_busy_o`, `rd_beat_lost_o`,
  `CMD_FALLTHRU`, the row lane (`DUAL_ISSUE`, `row_phase_i`).
- The DDR3 formatter drives no ODT and no A12 (fixed BL8 only).
- No CKE output exists anywhere; the scoria Genesys2 macro ties CKE high,
  which breaks JEDEC's CKE-low 500 us step.
- RDS-DV's DFI slave PHY decodes ZQCS / ZQCL as NOP and records no DDR3
  MRS; `DramStateModel` ignores init and ZQ.

## Plan

Phase 1 -- common-ip DDR3 blocks (promotion, no behaviour change):
- `scoria_dfi_cmd_formatter` (+ the history checker `mc_dfi_3p1_cmd_path`
  instantiates) -> common-ip; `mc_dfi_3p1_cmd_path.f` common-only.
- `scoria_init_sequencer`, `scoria_mode_register` -> `mc_xddr3_*`, selectable
  in `mc_init_plane`; a real CKE output.
- `scoria_zq_ctrl`, `scoria_wrlvl_ifc` -> `mc_training_plane` options.
- `scoria_refresh_ctrl`'s elastic refresh -> a `mc_scheduler_plane` option.
- scoria re-pointed at the common copies; scoria suite re-run.

Phase 2 -- gabbro RTL: `gabbro_pkg`, `gabbro_core` (granite's composition,
`HAS_ZQ` 1, the DDR3 init / training, `mc_dfi_3p1_plane`, BANK_PICK,
`DUAL_ISSUE` 0 to start), `gabbro_top_geared`, `gabbro_csr.rdl` (granite's
map + scoria's `INIT_TIMING2` / `ZQ_*` / `WRLVL_*` / `REF_CTRL`, `memtype`
able to say DDR3), filelists registered in `bin/filelists.toml`.
`mc_dfi_3p1_plane` gains `rd_ret_busy_o` / `rd_beat_lost_o`.

Phase 3 -- DV: RDS-DV DFI model gains ZQ decode, DDR3 MRS capture and the
tZQ / tMOD / tMRD checks; gabbro `dv/tests/top` on `DFISlavePHY` +
`DramStateModel` (DDR3, gear 1:4, BL8): init order, ZQ on, refresh, data
integrity; BANK_PICK + `HAS_ZQ` covered in common-ip.

Phase 4 -- Genesys2: LiteDRAM PHY re-proof, a gabbro char target (CKE wired,
read alignment), A/B against LiteDRAM.

Later, not in this task: read leveling, dynamic ODT. (The DDR3 row lane,
first deferred here, was built as phase 5 on 2026-12-04 -- see Progress.)

## Progress

- 2026-12-03 phase 1a (8aaf54ac1): scoria's DDR3 blocks promoted to
  common-ip as `mc_xddr3_*` (dfi_cmd_formatter, init_sequencer,
  mode_register, zq_ctrl, wrlvl_ifc, refresh_ctrl, training_plane);
  `scoria_cmd_history_checker` was a duplicate of `mc_cmd_history_checker`
  and is gone. scoria fub / macro fail the same 10 / 7 tests as HEAD before
  the move (pre-existing: bank_timer x9, cmd_arbiter column_pick_smoke,
  scheduler_plane x7).
- 2026-12-03 phase 2 (gabbro_core): `gabbro_pkg`, `gabbro_core`, filelists,
  `bin/filelists.toml` area. `mc_xddr3_init_sequencer` gains `cke_o` (CKE low
  for the reset wait after RESET# rises, high tXPR before MR2; scoria's init
  is ~500 us longer on the board, its sims unchanged); `mc_dfi_3p1_plane`
  gains `rd_ret_busy_o` / `rd_beat_lost_o` (as 2p1) and `CMD_FALLTHRU`.
  Review fixes: the BANK_PICK core (`mc_cmd_arb_bank`) never blocked
  commands inside tZQCS -- the FRFCFS core's scoria BUG-002 fix was never
  carried over, and gabbro is the first BANK_PICK build with `HAS_ZQ`; now
  every demand ACT, refresh and the row lane wait it out (`w_rank_busy`),
  proven by the new `zq` task in `formal/mc_common/mc_cmd_arb_bank`
  (mutation-checked). The read-enable window is one read's DQ occupancy in
  DFI cycles, ceil(BL_PUMICE / DFI_RATE) = 1 at the Genesys2 geometry (64 b
  per phase on 32-bit DQ); scoria's ceil(DRAM_BL / DFI_RATE) = 2 there would
  capture the empty second cycle as the next read's data.

- 2026-12-03 runtime init restart made safe (the review's open item;
  uncommitted). `init_restart_i` re-ran RESET# with the controller live: open
  rows stayed open in the bank timers (DDR3 init sends no PREA), demand kept
  firing through the re-init (`mc_cmd_arb_bank`'s demand path had no
  init_done term), and reads on the wire at RESET# never returned (aligner
  hang). New knob `RESTART_QUIESCE`, default 0 (bit-identical: granite,
  pumice, scoria, `make equiv equiv_n4` pass), on in gabbro_core:
  `mc_cmd_arb_bank` fires no demand while init_done is low and closes every
  open bank with a PRE through the override path (the refresh drain's close);
  `mc_xddr3_init_sequencer` drops init_done on the edge but holds RESET# / CKE
  high, waits for gabbro_core's quiesce condition (no bank open, every issued
  read returned, every committed write's data handed to the DFI plane), runs
  the S_DFI_INIT t_init_wait with RESET# still high (the command path drains),
  and drops RESET# / CKE at S_D3_RSTN. Power-up unchanged. Proven by the
  `restart` / `restart_1clk` cells in dv/tests/top (`restart` fails 9 checks on the old RTL, RESET# fell
  with all 8 banks open and 40 read bursts in flight) and the `restart` formal
  task (no demand while !init_done, mutation-checked). Same pass: the review's
  smaller items (tRTW floor clamps at 255, DFI_PHASE phases 2 bits + clamp,
  CSR text: PHY placeholders, t_init_wait used three times, timer ceilings)
  and cells data_h256 / rtw_floor / zq. ISSUE-010 (memory-controllers) filed:
  a CSR above a narrow timer's range is enforced shorter than programmed.

Open, found by the review, not yet fixed:
- scoria's own Genesys2 build (`scoria_char_harness`, 64 b per phase) has the
  2-cycle read window; not touched here (scoria).

- 2026-12-03 phase 4a, Genesys2 target (no board touched):
  `projects/fpga-systems/Genesys2/mem-ctrl-ip/gabbro/` (char top / harness /
  macro on gabbro_top_geared; scoria's k7ddrphy, pin XDC, DFI adapter and
  bridge by reference; host `gabbro_device.py` / `gabbro_char.py` subclass
  scoria's). k7ddrphy alignment derived at CL6 / CWL5, 80 MHz, nphases 4:
  rd_phase 2, wr_phase 3, t_rddata_en 0, t_phy_wrlat 0 plus a one-cycle
  wrdata register in the harness. Sim gate (host program over the cocotb
  UART): smoke 64 beats and rows 512 beats, 0 mismatched; three alignment
  mutants killed. Bitstream at 80 MHz: sys WNS +1.978 ns with 0.200 ns
  uncertainty; gabbro_top_geared 16,087 LUT / 17,026 FF / 8 BRAM36.
  `mc_xddr3_zq_ctrl` inferred 32 latches (a CSR input loaded in the async
  reset branch) -- fixed, seeded on the first cycle out of reset.

Open (board side):
- PHY leveling (IDELAY taps, read bitslip, write leveling) has no host flow
  for k7ddrphy yet; reads on silicon mean nothing until it exists (LiteDRAM's
  BIOS does it at every boot).
- ODT is never driven by the controller (the DDR3 formatter holds it 0,
  mc_xddr3_mode_register's odt_o is unused); the harness forces static ODT
  high after init_done, as LiteDRAM runs. Belongs in gabbro's RTL.
- The DFI write path has no write-data offset knob; the k7ddrphy wants data
  one cycle after wrdata_en, met by a harness register.
- memory-controllers ISSUE-011: the char framework's read CRC reports a match
  while beats mismatch.
- scoria's Genesys2 host and build were never exercised (REG.field register
  names, an unadapted LiteDRAM tcl, a soft reset that drops its own write);
  gabbro overrides what it uses, scoria untouched.

- 2026-12-03 phase 4b, FIRST SILICON on the Genesys2 (board lock taken for
  every hardware step). LiteDRAM reference re-proven first (BIOS memtest OK,
  same calibration as 2026-09-30). New host k7ddrphy leveling
  (`host/gabbro_leveling.py`, `host_level.py`; handbook
  [[litedram-phy-leveling]]): cdly 25, write bitslip 6, read bitslip 2 on all
  four lanes, read taps 16 / 17 / 19 / 19 (eyes 8..24 .. 11..28), wdly_dq 4;
  verify 2048 beats clean. gabbro: init_done, MR decode CL6 / CWL5 / BL8,
  smoke 64 / 64, rows 8 x 2048 beats across the whole 1 GiB, 0 mismatched,
  0 error flags. First bandwidth (4 generators, sequential, one GO): 1209 /
  1209.6 MB/s write / read at 64-beat bursts (94.5 % of the 128-bit port at
  80 MHz), 1048.8 / 1065.4 at 16 -- lower bounds (the harness timer is tied
  off; measured over the bus-meter window incl. ~1-2 ms of UART). Bitstream
  committed as `gabbro_ddr3_2026-12-03.bit`.

- 2026-12-03 phase 4c, 100 MHz board point + ODT / write offset in RTL (no
  board touched; uncommitted).
  - ODT is gabbro's: new `gabbro_csr` field `PHY_TIMING.odt_static` [28],
    reset 1 -- gabbro_core drives DFI ODT high on every rank / phase once
    init_done is high (one dfi_clk register, a 3-flop synchronizer on a
    crossing build), low through power-up, the init MRS / ZQCL chain and from
    the cycle a restart drops init_done; ORed with the plane's (formatter) ODT
    so a later dynamic ODT keeps control. Harness `STATIC_ODT` removed.
  - Write-data offset is gabbro's: `PHY_TIMING.t_phy_wrdata` [25:24] (DFI 3.1
    tphy_wrdata), reset 0 -- dfi_wrdata / mask trail wrdata_en by 0..3 DFI
    cycles (a 3-deep no-reset delay line after mc_dfi_3p1_plane, inside
    gabbro_core; 0 is the plane output unregistered). The k7ddrphy wants 1;
    the host programs it. Harness `WRDATA_LAG` removed. No shared RTL changed
    (mc_dfi_3p1_plane / mc_dfi_wr_serializer untouched), so granite, pumice
    and scoria are bit-identical by construction.
  - gabbro_csr resets re-derived at 100 MHz (tRCD / tRP / tRP_AP 3, tRAS 5,
    tRC 6, tFAW 6, tRFC 27, tXPR 28, t_init_wait 50000, MR0 0x0420 = WR 6);
    each is also safe at 80 MHz; tREFI stays 624 (the 80 MHz count, safe at
    both, ~0.8 % bandwidth at 100 MHz; 780 if the host derives it).
    gabbro_core / gabbro_top_geared T_* defaults and gabbro_pkg (100 / 400
    MHz) follow; the top suite now runs at 10 ns / tCK 2.5 ns, so its JEDEC
    audit checks the new resets at the board point.
  - Build: `SYS_CLK_HZ ?= 100000000` reaches gabbro_char_top as the CLK_HZ
    generic (MMCM /2 sys4x, /8 sys, UART divisor 868, BUILD_CLK_HZ);
    `SYS_CLK_HZ=80000000` builds the first-silicon point. The k7ddrphy is
    gabbro's own, generated per clock into
    `build-gabbro/rtl/generated/k7ddrphy_<MHz>mhz/` ($GABBRO_PHY_DIR);
    scoria's 80 MHz PHY is no longer read (gabbro's 80 MHz regeneration is
    byte-identical to it). The 100 MHz PHY differs only in half_sys8x_taps
    (8, was 10): the 80 MHz leveling json does not carry over.
  - Timing at 100 MHz, 0.2 ns uncertainty: AltSpreadLogic_high WNS +0.911 /
    WHS +0.048 (worst: chargen shim `r_cmd_pwdata` -> chargen_regs field
    storage, 1 LUT, 8.07 ns route -- shared engines, no change needed at this
    margin); ExtraTimingOpt WNS +0.527 / WHS +0.032 (worst: u_hist_rd reset
    synchronizer -> r_hist CLR, recovery). Band +0.53 .. +0.91 over two
    directives. Worst path inside gabbro_top_geared: +1.564 (rd width
    converter AR skid -> rd_intake AR side FIFO rd_empty, 11 levels).
    gabbro_top_geared 15,995 LUT / 17,847 FF / 8 BRAM36. 0 latches in synth
    (mc_xddr3_zq_ctrl fix in). Methodology: 25 TIMING-17 (led_status_driver's
    divided clock) and the LUTAR / DPIR warnings, all pre-existing.
    Bitstream `gabbro_ddr3_100mhz_2026-12-03.bit` (not board-run). The
    80 MHz override (`SYS_CLK_HZ=80000000`) still builds: WNS +1.627 / WHS
    +0.043 under the same budget, gabbro_top_geared 15,965 LUT / 17,829 FF.
  - Verification (clean-all first): gabbro top 13 / 13; Genesys2 sim gate
    6 / 6 at 100 MHz (smoke, rows, and four mutants each killed by its
    named check: t_phy_wrdata 0 / t_rddata_en 1 / t_phy_wrlat 1 by data,
    odt_static 0 by the new PHY-bus ODT check -- ODT low at every init MRS /
    ZQCL, high at every READ / WRITE); common-ip fub 126, macro 46 + 3
    xfail; granite top 25 + 5 skip + 1 xfail; pumice top 227 + 4 skip at
    both geometries; scoria top 4; check_rdl_regen clean; board-top lint
    clean at both clocks.

Open (host side, for the board run):
- The host must program `PHY_TIMING.t_phy_wrdata = 1` (PhyAlignment /
  set_phy_alignment) and re-level at 100 MHz; deriving the JEDEC timings
  from BUILD_CLK_HZ (as granite's host does since 7fa9034b6) would buy back
  tREFI 780.

- 2026-12-03 granite's char profiles on gabbro (host + sim, no board, uncommitted):
  `host/gabbro_char_profiles.py` runs pumice_char's RUN_PROFILES (imported
  unmodified; no DDR2 file touched) against `GabbroCharDriver`, which borrows
  DDR2CharDriver's harness_csr / chargen methods by reference, programs
  `PHY_TIMING.t_phy_wrdata = 1` / `odt_static = 1` with the k7ddrphy
  alignment, and derives every DDR3 timing (TIMINGS_*, tREFI 780 at 100 MHz,
  init waits, tZQCS) from BUILD_CLK_HZ; 16-byte beats at granite's burst
  lengths. The harness gained granite's characterization timer (rebuild
  needed: earlier bitstreams have none, and the host refuses their windows).
  Sim gate: `make sim` 17 passed incl. cells char_every (36) and char_paths
  (11), 0 mismatched. Compare: `results/compare_gabbro_granite.py`.
  Board: re-level at 100 MHz (`host_level.py`; the 80 MHz json is refused),
  then `--profile granite --txn-scale 4000`.

- 2026-12-03 evening, Genesys2 board host port 128 -> 256 bits (no board
  touched; uncommitted). Why: in sim, single-ID reads reached only 17-44 % of
  the 128-bit port (incremental bl4 / 8 / 16: 265 / 454 / 697 MB/s) against
  ~1300 multi-ID -- `axi4_dwidth_converter_rd` (the 2:1 gear in front of the
  256-bit DFI word) holds one burst per ID in flight. granite's Nexys board
  runs its host at the DFI word (64), converters bypassed.
  - RTL (gabbro board dirs only): `gabbro_char_harness` / `gabbro_char_macro`
    / `gabbro_char_top` / the sim TB default `AXI_DATA_WIDTH = 256` = DW, so
    `gabbro_top_geared`'s `g_direct` generate removes both converters. One AXI
    beat = one DFI word = one BL8 burst on the 32-bit DQ (granite's shape).
    New harness / macro parameter `NARROW_EN`, board default 1
    (`mc_axi4_narrow_pack`): granite's half-burst profiles move 16-byte
    halves of the 32-byte burst, now narrow AxSIZE 4 beats. The shared
    engines / CRC checkers / harness_csr / config bridge elaborate and pass at
    256 at their own parameters (BUILD_DATA_CFG.axi_data_width reads 256); no
    shared file edited.
  - Host: the beat comes from `BUILD_DATA_CFG.axi_data_width`.
    `gabbro_sc_over` gives full-beat AxSIZE, half-burst families
    log2(DRAM burst / 2), window families burst_len 8 x (beat / 8) in 8-byte
    beats; `_program_engine` coalesces 8-byte programs into full beats of any
    width (ragged / misaligned / wider-than-port raise). compare script peak
    32 B (`--gabbro-beat 16` for 128-bit CSVs).
  - Sim (clean-all first): `make sim` 18 passed (17 cells + 1 new host unit
    test), char_every 36 / char_paths 11 records, 0 mismatched; gabbro top
    13 / 13. Single-ID reads, defaults config, MB/s and fraction of port
    (before /1600, after /3200): incremental bl4 265 0.17 -> 2825 0.88, bl8
    454 0.28 -> 2744 0.86, bl16 697 0.44 -> 2944 0.92; row_major 268 / 450 /
    708 -> 2874 / 2844 / 2918 (0.90 / 0.89 / 0.91); col_major 238 / 406 / 658
    -> 1290 / 1839 / 2279 (0.40 / 0.57 / 0.71). Single-ID now equals
    multi-ID (incremental_bl8_multiid 2931, row_major 3028). bank_interleave
    sits at ~760 MB/s both directions at either width (a map property, not
    the port). half_burst 914 / 839, windows (bl8 = 32 x 8 B) 932..2433.
  - Bitstream 100 MHz, AltSpreadLogic_high: WNS +0.704 / WHS +0.050 with the
    0.2 ns uncertainty; worst path chargen shim `r_cmd_pwdata` ->
    chargen_regs field storage (1 LUT, 8.2 ns route), the top 20 all chargen
    config paths. Whole design 44,455 LUT / 41,629 FF / 8 BRAM36 / 32 DSP
    (was 46,821 / 47,798); gabbro_top_geared 9,011 LUT / 7,954 FF / 8 BRAM36
    (was 15,995 / 17,847: the two converters), char_engine_block 29,229 /
    25,711 (was 24,810 / 22,322: 256-bit engines). Saved as
    `gabbro_ddr3_100mhz_w256_2026-12-03.bit` = `gabbro_ddr3.bit`. Not
    board-run.
  - Board next: re-level at 100 MHz, `--profile granite --txn-scale 4000`.

- 2026-12-03 phase 4e, BOARD at 100 MHz / 256-bit (Genesys2, board lock per
  step, `gabbro_ddr3_100mhz_w256_2026-12-03.bit`). Leveled at 100 MHz
  (`results/k7_leveling_100mhz.json`): cdly 15, write bitslip 6, read bitslip
  2, read taps 9 / 9 / 11 / 10 (eyes ~13 taps), wdly_dq 3; verify 2048 beats
  clean. Smoke + rows 8 x 2048 beats across 1 GiB, 0 mismatched. granite's
  eight profiles at `--txn-scale 4000` (`results/csv/char_gabbro_sku100w256_*`):
  193 cells, all ok, 0 mismatched; the 189 cells granite also ran
  (`char_granite_sku100head_*_2026-11-29`) move the same transaction counts.
  `results/compare_gabbro_sku100w256_vs_granite_sku100head_2026-12-03.md`:
  - Absolute: gabbro >= 1.33x granite on all 378 cell-directions; geomean of
    the per-profile geomeans write 3.30x, read 3.34x. Sequential 2996-3056
    MB/s (0.94-0.96 of the 3200 MB/s port; granite 0.97 of 800).
  - Fraction of port relative to granite's (gabbro frac / granite frac,
    geomean): defaults / open_page every 0.90, half_* 0.95-0.99, concurrent
    0.97, multigen 0.92-0.94; close_page 0.55-0.87; bank_interleave 0.41
    (~780-830 MB/s flat); windows defaults 0.45, open / close 0.67-0.69.
  - Why the close-page / bank-interleaved cells trail: gabbro issues one DRAM
    command per cycle (no DDR3 row lane, DUAL_ISSUE 0 -- deferred above) and
    one 32-byte beat is a whole BL8 burst, so a close-page or bank-interleaved
    stream needs ACT + CAS per beat (~0.25 of port measured); granite's row
    lane issues the ACT beside the column command and its DDR2 burst spans two
    8-byte beats. The DDR3 row lane is the lever for these cells.

- 2026-12-04 phase 5, the DDR3 row lane (DUAL_ISSUE) -- RTL + DV + host,
  sim only, NOT built or board-run. Uncommitted in the worktree.
  - `mc_dfi_3p1_cmd_path` / `mc_dfi_3p1_plane`: new `DUAL_ISSUE` (default 0).
    The command word carries `{row_phase, act, pre, bank, row}` above the main
    command, so the phase crosses WITH the command and neither port list
    changes (scoria_core instantiates the plane by name). A second
    `mc_xddr3_dfi_cmd_formatter` formats the lane's ACT / PRE; that formatter
    has no row-phase input (non-column ops on phase 0), so its registered
    output is ROTATED to row_phase, and a non-column main op is rotated the
    same way -- every row command on one phase, which is what the host's
    phase-exact derivation and granite's DFI_PHASE.row_phase assume. Columns
    and LPDDR3 words never rotate. Ported from mc_dfi_cmd_path: non-column
    ops only on sub 0, a NOP main op drives nothing. Found by the new fub
    cell: under LPDDR3 the DDR3 formatter drives its CA word whether or not
    the command is valid, so the lane output is masked to DDR3 (as the DDR2
    path's is). The formatter's ODT is constant 0 and it has no CKE / RESET#:
    nothing duplicated. DUAL_ISSUE=0: lint warning set identical to HEAD,
    scoria's 10 test_scoria_dfi_cmd_path cells pass, scoria top 4 / 4.
  - gabbro_core: `DUAL_ISSUE` (default 1, the SKU), ports `row_phase_i`,
    `dual_issue_en_i`; granite's gate less the memtype term
    (`row_phase != rd_phase && != wr_phase && n_subcmd == 1`); scheduler
    `DUAL_ISSUE` + `cmd2_*` wired. gabbro_top_geared `DUAL_ISSUE` 1;
    board macro / harness pass it (default 1).
  - CSR (regenerated, delete-then-`peakrdl_generate.py -o regs/generated`,
    `check_rdl_regen` clean): `SCHED_POLICY.dual_issue[12]` reset 0 and
    `DFI_PHASE.row_phase[14:13]` reset 0 (granite's names and bit positions;
    2 bits like gabbro's other phase fields). Row phase 0 is lane-legal on the
    board (rd 2, wr 3) and is exactly the single-issue placement.
  - Host (`gabbro_char.py`): pumice_char only turns the lane on for granite /
    pumice, so the driver supplies gabbro's SKU: `dual_issue` None -> ON,
    TEST_DUAL_ISSUE wins; row phase = GABBRO_ROW_PHASE 0 unless
    TEST_ROW_PHASE (pumice_char's default 1 is the DDR2 board's and is
    ignored); a column-phase row phase raises; the JEDEC derivation is
    phase-exact on the programmed row phase. TEST_DUAL_ISSUE / TEST_ROW_PHASE
    are no longer refused. Driver takes an explicit `env` (tests hand knobs
    in, no env patching).
  - DV: CkAudit in gabbro_core_tb (the wire in CK: tRRD, tFAW, ACT to an open
    bank, tRP / tRC / tRCD / tRAS / tRTP / tWR / tRFC incl. the RDA / WRA
    self-close, columns to closed banks, REF / MRS / ZQ with a row open), run
    on every traffic cell of both gabbro tests. Cells: core `lane` (rd/wr 0,
    row 1; 98 two-command words of 460 ACT), `lane_board` (2 / 3 / 0, single
    clock; 91), `lane_clash` (row == wr phase: gate holds, 0 words); top
    `lane` through the CSRs (256-bit host, 1 clock, board phases; 86 words,
    79 ACT + 7 PRE). New common-ip `test_mc_dfi_3p1_cmd_path.py` (7 cells,
    DUAL_ISSUE=1).
  - Mutations (each restored): core gate without the wr_phase term ->
    lane_clash fails (ACT merged onto WR decodes as 14 MRS; CkAudit 46,
    while the DFI slave's own audit reported 0); lane aimed at the main bank
    -> 276 CkAudit violations incl. ACT_open_bank; tRRD + tFAW forced to 1
    -> 6 tFAW (data still correct: only CkAudit sees it); rotation the wrong
    way -> 4 of 7 fub cells fail.
  - Regressions, clean-all first: gabbro product 17 / 17 (13 + 4 lane cells);
    Genesys2 `make sim` 21 passed (18 + 3 host tests); common-ip fub 133
    (126 + 7), macro 46 + 3 xfail; scoria top 4. scoria fub (run for the 3p1
    cells): 116 passed, 10 failed = mc_bank_timer TB still driving `t_rcd_i`
    (9) and scoria_cmd_arbiter column_pick_smoke (1), neither closure
    contains a changed file (the stale-TB classes 95d211822 records).
  - Board next: build with DUAL_ISSUE 1 (the default now), A/B the granite
    profiles TEST_DUAL_ISSUE=0 vs default; close_page / bank_interleave /
    windows-defaults are the cells to watch. Command FIFO word +22 bits.

- 2026-12-04 phase 5b, board (row lane ON):
  - Bitstream `build-gabbro/fpga/bitstream/gabbro_ddr3_100mhz_lane_2026-12-04.bit`
    (DUAL_ISSUE 1, row phase 0): WNS +0.494 / WHS +0.012 with the 0.2 ns
    uncertainty; gabbro_top_geared 9,768 LUT / 8,007 FF / 8 BRAM36
    (+757 LUT over single issue).
  - Same leveling file (results/k7_leveling_100mhz.json); 1 GiB smoke 0
    mismatched (results/host_smoke_100mhz_lane.log).
  - granite's 8 profiles, --txn-scale 4000, tag sku100lane: ALL CELLS CLEAN,
    log "row lane ON ... DFI phase 0". Report
    results/compare_gabbro_sku100lane_vs_granite_sku100head_2026-12-04.md.
  - Against granite: geomean write 3.54x, read 3.69x (was 3.30 / 3.34); every
    cell >= 1.30x absolute. Lane vs single issue on gabbro (geomean per
    group): bank_interleave 1.95x, windows defaults 1.57x, half_burst8
    close_page 1.41x, half_threads close_page 1.26x, everything else
    0.99-1.08x. Efficiency vs granite: bank_interleave 0.34-0.68 -> 0.62-1.06,
    close_page 0.36-1.03 -> 0.69-1.03.
  - Remaining gap: windows mixed_bl8 read (0.23-0.30 of port vs granite
    0.70-0.73), not a row-lane cell -- read/write mix, the next lever.

## Status 2026-12-20

- **Structure:** gabbro is on `mc_axi4_plane` + `mc_bank_fifo_store` (the
  per-bank FIFO store, `STORE_BACKEND` 1, BANK_PICK) with the DDR3 row lane.
  The Micro Architect ruled on 2026-12-20 that it stays there
  (memory-controllers MC-046 not taken; the 12-16 record-store build,
  origin 4d0b3461c, stays in history only). Gabbro builds no DIR_ADAPT.
- **Since 12-04,** gabbro has ridden along on the shared fixes with a board
  check each time: MC-042 counters (4f151edb5), ISSUE-018 (83c187076), the
  c0d1128fd pass (b3a49a006), and BUG-020 (`sku100b20`, 2026-12-18, 189
  cells 0 mismatched, WNS +0.658). BUG-010's old-path fix (959490acf) reaches
  gabbro through the shared blocks.
- **The granite ratios above** (3.54x / 3.69x, ">= 1.30x every cell") are
  against the 12-04 granite (`sku100head`). Granite has changed since
  (record store and back, the 12-19 sibling hold, per-cell direction
  register); no gabbro-vs-granite compare has been re-run on today's granite.
- **Left, as recorded here:** the `windows` / `mixed_bl8` read gap (last
  bullet of 12-04); no work on it is recorded since. Open against gabbro
  elsewhere: memory-controllers BUG-008 (ZQ demand tied 0), BUG-010 (no NQ1
  test in the gabbro suite), BUG-012 (Synth 8-7137 in the FIFO store),
  ISSUE-015 (restart formal), ISSUE-019 (board swing).

## Closed 2026-12-21

Closed on the Micro Architect's word: the product is built, on the board and on
the per-bank FIFO store. The NQ1 test is memory-controllers BUG-010's and landed
the same day (`dv/tests/top/test_gabbro_top_unaligned.py`). Not done here and
not filed elsewhere: the `windows` / `mixed_bl8` read gap (0.23-0.30 of port
against granite's 0.70-0.73, 2026-12-04 boards).
