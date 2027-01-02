<!-- Managed by the `tasks` convention: see /vault/tracking/INDEX.md. -->

# memory-controllers — bugs

**Next ID: BUG-041** — never recycle a number, even when its item closed.

A DEFECT with a reproduction in the shared `common-ip` RTL, affecting more than
one controller. If you cannot state the expected behaviour, it is an ISSUE, not
a bug. A defect confined to one controller is filed in that controller's lane.

Each item is **its own file**, `<ID>.md`, inside the directory for its
state. Moving an item between states is `git mv`, so an item is in
exactly one state by construction rather than by discipline.

| State | Count | What |
|---|---|---|
| [open/](open/) | 5 | accepted, not started (the BUG-000 template is not counted) |
| [active/](active/) | 0 | in progress right now |
| [closed/](closed/) | 35 | done (kept for history) |
| [dropped/](dropped/) | 0 | ended without completing |
| [deferred/](deferred/) | 0 | parked pending a named condition |

## Open

- **BUG-034** -- LPDDR3 init waits tDLLK where it should wait tZQinit after ZQ calibration. Reported by the 2026-12-29 external audit, not fixed.
  [open/BUG-034.md](open/BUG-034.md).
- **BUG-035** -- granite: LPDDR2 training demand is tied to zero with the bank FIFO store. Reported by the 2026-12-29 external audit, not fixed.
  [open/BUG-035.md](open/BUG-035.md).
- **BUG-036** -- DDR3 on-the-fly burst length: column commands leave A12 at 0. Reported by the 2026-12-29 external audit, not fixed.
  [open/BUG-036.md](open/BUG-036.md).
- **BUG-037** -- LPDDR2 ZQ deferral counter can wrap and issue ZQCS where ZQCL is due. Reported by the 2026-12-29 external audit, not fixed.
  [open/BUG-037.md](open/BUG-037.md).
- **BUG-010** -- AXI starts not aligned to a DRAM burst issue a burst-unaligned
  column from `mc_axi_burst_chopper`: R hang near a row end, misplaced data across
  a `bank_lsb` chunk. Fixed on the record store (pumice) and, since 12-18 (959490acf), in
  the old path (granite, gabbro); formal and the gabbro NQ1 test done 12-21. Left:
  scoria only (held). [open/BUG-010.md](open/BUG-010.md).

## Active

None.

## Closed

- **BUG-040** -- DDR4 init let the first ACT reach the DRAM before tZQinit ended (andesite 250, diorite 252 of 256).
  CLOSED 2027-01-02: the wait carries the release delay, as BUG-039. [closed/BUG-040.md](closed/BUG-040.md).
- **BUG-039** -- DDR3 init let the first ACT reach the DRAM 2 cycles before tZQinit ended (gabbro, scoria).
  CLOSED 2027-01-02: the ZQCL wait carries the release delay. [closed/BUG-039.md](closed/BUG-039.md).
- **BUG-022** -- restart quiesce could drop RESET# on a PRE still in the release line. CLOSED 2027-01-02:
  confirmed and fixed in gabbro, as scoria. [closed/BUG-022.md](closed/BUG-022.md).
- **BUG-008** -- the DDR3 training plane tied ZQ demand to 0, so ZQCS placement 1 never deferred.
  CLOSED 2027-01-02: demand port, driven in gabbro and scoria. [closed/BUG-008.md](closed/BUG-008.md).
- **BUG-038** -- the scoria, andesite, pumice top and shared scheduler benches, and andesite's CSR resets,
  programmed tWR / tWTR without the write latency and burst. CLOSED 2027-01-02: derived command to
  command; andesite resets tWTR 5, tWR 7. [closed/BUG-038.md](closed/BUG-038.md).
- **BUG-032** -- andesite fed the DDR4 init sequencer's tINIT3 (500 us) from the 8-bit `t_rp_wait`
  field. CLOSED 2026-12-30: 2 x `INIT_TIMING0.t_init_wait` on a 17-bit sequencer, as diorite;
  `INIT_TIMING1.t_rp_wait` is a hole. [closed/BUG-032.md](closed/BUG-032.md).
- **BUG-031** -- andesite had no ODT output. CLOSED 2026-12-30: `dfi_odt_o` from `odt_static` and
  init-done, as diorite; the window moved into the shared plane `mc_dfi_4p0_plane` 2026-12-30 (ruled). [closed/BUG-031.md](closed/BUG-031.md).
- **BUG-033** -- `mc_xddr4_ca_train_ifc` left `cmd_req_o` high after an MPC handshake timeout
  (andesite, diorite; outside audit). CLOSED 2026-12-29: the timeout arm clears it; new cell
  `timeout_drops_the_command_request`, red then green; 2026-12-30: status ruled last-result, cleared at sweep start, same cell extended. [closed/BUG-033.md](closed/BUG-033.md).
- **BUG-030** -- diorite `TIMINGS_RTP_RTW.tRTW` reset 8 against `diorite_core` `T_RTW` 2. CLOSED
  2026-12-29: the register resets 2 (the JEDEC term, 8 nCK) and the field is in the top bench's
  reset-equals-core table. [closed/BUG-030.md](closed/BUG-030.md).
- **BUG-029** -- MR0 / MR1 / MR6 resets out of range for DDR4-1600 and different on andesite and
  diorite; no DLL reset in the init MR0. CLOSED 2026-12-29: one derived set in both maps, A8 ORed
  into the init MR0 (gabbro's convention). [closed/BUG-029.md](closed/BUG-029.md).
- **BUG-028** -- DBI is not implemented but MR5 could switch it on (andesite, diorite). CLOSED
  2026-12-29: the init MR5 goes out with A12 / A11 forced to 0 and the DFI plane's DBI enables are
  tied 0; the registers say so. [closed/BUG-028.md](closed/BUG-028.md).
- **BUG-027** -- MR5 reset to 0, data mask disabled, on andesite and diorite while the axi4-plane
  relies on masking. CLOSED 2026-12-29: MR5 resets 0x0400; every top-suite cell holds the init MR5
  to A10 = 1. [closed/BUG-027.md](closed/BUG-027.md).
- **BUG-026** -- andesite built 8 banks with 4 bank groups: init wrote MR7 / MR6 / MR1 / MR0 for
  MR3 / MR6 / MR5 / MR4 and addresses a bank group apart aliased. CLOSED 2026-12-29: 16 flat banks
  {BG, BA} with diorite's guard; DRAM models keyed by the BG / BA pins; alias probe on both
  controllers, red under mutation. [closed/BUG-026.md](closed/BUG-026.md).
- **BUG-025** -- a DDR4 ACTIVATE did not carry row bits A16..A14 on RAS_n / CAS_n / WE_n
  (`mc_xddr4_dfi_cmd_formatter`; andesite, diorite). CLOSED 2026-12-29: the pins carry the row,
  parity counts each once, idle is DESELECT; every ACT in the top suites is checked against the
  pins. [closed/BUG-025.md](closed/BUG-025.md).
- **BUG-024** -- `mc_xddr4_dfi_cmd_formatter` drove MRS and REF with ACT_n low, a JESD79-4
  ACTIVATE (andesite, diorite). CLOSED 2026-12-29: only ACT drives ACT_n low; the formatter,
  command-path and both DFI slave decoders now hold the JESD79-4 table, diorite's
  `ddr4_encoding` cell passes with no expected-failure marker. [closed/BUG-024.md](closed/BUG-024.md).
- **BUG-023** -- the knob latch never took a write when the refresh interval was 512
  controller cycles or less. CLOSED 2026-12-28: a refresh or ZQCS no longer restarts the quiet
  count and the take waits out its window; `test_mc_sched_knob_latch.py`.
  [closed/BUG-023.md](closed/BUG-023.md).
- **BUG-021** -- an LPDDR2 MRR never raised `dfi_rddata_en`, and late MRR data after a timeout or abort could
  reach a read. CLOSED 2026-12-22 (fix 1dd9527ec; tests red then green; boards clean; formal pass after
  MC-054, rec_pick noap depth gap stays in ISSUE-016). [closed/BUG-021.md](closed/BUG-021.md).
- **BUG-019** -- the LPDDR2 DQ-calibration MRR ignored the column spacing and could capture a demand read's
  beat. CLOSED 2026-12-22 (fix 1dd9527ec; tests red then green; boards clean; formal pass after MC-054).
  [closed/BUG-019.md](closed/BUG-019.md).
- **BUG-012** -- `mc_bank_fifo_store`: 4 Synth 8-7137 (granite, gabbro). CLOSED 2026-12-21 (tags in a
  clock-only process; 0 in every build, boards clean). [closed/BUG-012.md](closed/BUG-012.md).
- **BUG-018** -- non-quiescing runtime restart with rows open loses writes. CLOSED 2026-12-21, no RTL change
  (Micro Architect): a restart is allowed only when idle, every row closed; written into the books.
  [closed/BUG-018.md](closed/BUG-018.md).
- **BUG-020** -- DIR_ADAPT starvation could not turn the bus when the waiting direction needed a row
  command first. Starvation now yields the row preference when the starved side is row-only; worst
  write wait 25,620 -> 628 cycles at starve 128. Acts on pumice only (granite builds no DIR_ADAPT
  since 12-18). CLOSED 2026-12-21 (fix b1a0f1b84; boards; formal bounded, two banks at the smallest
  timings only, streak cap assumed). [closed/BUG-020.md](closed/BUG-020.md).
- **BUG-011** -- `mc_cmd_arb_bank` `r_rslot_reg`: 16 Synth 8-7137 in the pumice
  build (class of converters BUG-017). CLOSED 2026-12-17 (fix bf0cfbf27, boards and formal). [closed/BUG-011.md](closed/BUG-011.md).
- **BUG-014** -- `mc_cmd_arb_bank` `g_no_zq`: reset-only `ALWAYS_FF_RST` (no else) will not
  elaborate in yosys-slang; tie the two constant regs off. CLOSED 2026-12-17 (tie-off c0d1128fd; yosys-slang 0 errors). [closed/BUG-014.md](closed/BUG-014.md).
- **BUG-015** -- `mc_cmd_arb_bank` gates the maintenance grant on `maint_busy_i`:
  LPDDR2 DQ calibration is never granted on BANK_PICK and demand ACTs block
  until abort (`HAS_LPDDR2` 1 builds; boards unaffected). CLOSED 2026-12-17 (fix c0d1128fd; boards, gold mirrored, 16 / 16). [closed/BUG-015.md](closed/BUG-015.md).
- **BUG-016** -- `mc_cmd_arb_bank`: demand fires while `init_done` is low unless
  RESTART_QUIESCE is on (`w_dmd_en`); FR-FCFS never allowed it. CLOSED 2026-12-17 (fix c0d1128fd; boards, formal 16 / 16). [closed/BUG-016.md](closed/BUG-016.md).
- **BUG-017** -- `CAL_CTRL.cal_start` / `cal_abort` wired from `swmod`: any write to
  byte 0 starts and aborts DQ calibration (pumice, granite). CLOSED 2026-12-17 (fix c0d1128fd; boards). [closed/BUG-017.md](closed/BUG-017.md).
- **BUG-009** -- the fast-read release re-armed only after the line idled for the largest timing CSR.
  CLOSED 2026-12-16: the span rule (`mc_cmd_release` `FAST_REARM_SPAN`) ships on gabbro, granite and pumice;
  boards 1.000 on 189 / 189 cells; formal proved. [closed/BUG-009.md](closed/BUG-009.md).
- **BUG-013** -- `mc_cmd_arb_bank`'s REC_LOCK "row just opened" decode indexed banks with
  `BKW'(p >> 1)` on an int: signed, out of range for the upper half of the banks. Verilator
  used the bit pattern, Vivado the LRM's 0 (Synth 8-324): dead on the FPGA for banks 4..7 on
  pumice and granite. CLOSED 2026-12-16 (a9345fa62, with ISSUE-018).
  [closed/BUG-013.md](closed/BUG-013.md).
- **BUG-007** -- FR-FCFS spaced a row's columns one pick-pipeline transit apart under auto-precharge;
  close_page `col_major` at half its floor. Fixed behind `AP_GUARD_SAME_ROW` plus `PRE_EARLY`,
  `AP_ON_CONFLICT`, `ANRE_LANE`, `RD_PRIO`, `REF_EARLY` (pumice on). CLOSED 2026-12-05: board fr36 1.21x
  over cut 1, fr37 1.47x granite at 75 MHz. [closed/BUG-007.md](closed/BUG-007.md).

- **BUG-006** -- pumice's row lane held a command through a refresh and the
  scheduler stopped for good (board `half_threads` at four threads, MC-028
  bitstreams). `mc_cmd_arb_frfcfs`'s `w2_core_ok` had no refresh term, so a
  held lane command (which fires only beside a column) blocked the refresh
  that blocked the columns. Fixed 2026-11-29: a pending refresh or ZQCS now drops the hold.
  Board, pumice 75 MHz with the fix: every profile ok, 0 mismatched; the
  proxy reproduction is a regression cell.
- **BUG-005** -- `char_engine_block`'s REF_ALIGN repeated only at offset 0.
  The tREFI countdown free-ran through the offset window, so a refresh could
  fire there at a point set by the host's GO. A refresh issued just before GO
  could also still be in its tRFC at the launch. Granite board at offset 300:
  7-10 of 34 rows repeated. Fixed 2026-11-29, active only while REF_ALIGN.en
  is set: GO reloads the countdown; the launch trails GO by 64 MC cycles;
  done waits for the launch. Board: offset 300 34 / 34 across three runs,
  offset 0 34 / 34 against MC-028, 0 mismatched. Granite only; pumice leaves
  the pulse open. Closed 2026-11-29. [closed/BUG-005.md](closed/BUG-005.md).

- **BUG-004** — `mc_global_timers` enforced a programmed window N as N+1 MC
  cycles (pumice TASK-034 had measured it and kept it as the contract). The
  host's tRRD of 2 became 3 cycles, 30 ns against the part's 10 ns: every
  close-page stream whose column needs its own ACT ran at one ACT per 3 cycles
  and the DUAL_ISSUE row lane never fired (its column lands inside the
  exclusion), 238 MB/s on the granite board's bank_interleave preset against a
  400 floor. Fixed 2026-11-18: the readiness compares open one cycle earlier
  (N is N, as the bank timers since MC-003), formal re-pinned with exact-N
  covers, host `rtw_guard` 6 -> 7 so the PHY-measured tRTW spacing holds, model
  `rank_ok_lag` 1 -> 0. Board (100 MHz SKU): bank_interleave 238 -> 387 MB/s on
  every row-hit cell, close_page interleaved / row_thrash / random +8 .. +67, the
  SKU's cells flat, 0 mismatched; one corner cell lost (close_page mixed 145 ->
  111 union, predicted by the model, carried in MC-021). Closed 2026-11-18. [closed/BUG-004.md](closed/BUG-004.md).

- **BUG-003** — the board host's DDR2 ns table carried tRRD 7.5 ns (the
  JESD79-2F 1 KB-page value) for a 2 KB-page x16 part whose tRRD is 10 ns.
  Fixed 2026-11-16 in `pumice_device.py` and the pumice char-perf proxy's part
  table, pinned by a host test (2 / 2 / 3 MC cycles at 75 / 100 / 200 MHz).
  The fix showed the checker's tFAW case had only ever bound on the
  inconsistent table (four rounded tRRDs cover tFAW at every legal point of
  this part); it now runs on a synthetic set. Closed 2026-11-16.
  [closed/BUG-003.md](closed/BUG-003.md).
- **BUG-001** — `mc_wr_intake` drops write responses: the store's `wr_done`
  strobe has no ready and the 4-deep B FIFO's `wr_ready` is unconnected, so a
  host holding `bready` low across more than four completions loses Bs
  silently. Both controllers. Fixed 2026-11-06: `wr_done` has a ready and the
  outstanding-B bound is applied at admission (a drain-side hold tripped tRP).
  Closed 2026-11-07. [closed/BUG-001.md](closed/BUG-001.md).
- **BUG-002** — `mc_dfi_cdc` (async branch) crosses a write burst's staged
  token and its data in two independent async FIFOs; the token can resolve a
  dfi_clk cycle before the data, so the serializer drives `dfi_wrdata` one
  cycle late against `t_phy_wrlat`. Two-clock builds only; neither board.
  Fixed 2026-11-06 (token launched a cycle after its data; granite derives the
  write-data FIFO depth for CDC builds). Closed 2026-11-07. [closed/BUG-002.md](closed/BUG-002.md).
