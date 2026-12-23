# Granite A7 bring-up — 2026-10-11 → 2026-10-12

> **Superseded (status 2026-12-20).** A dated record; current figures are in `compare_three_way_2026-12-22.md` beside this file. Granite has run the per-bank FIFO store again since 2026-12-18 (959490acf), with the close-page sibling hold and per-cell host tuning.

## Verdict

**Progress, one defect fixed, one defect precisely characterized and open.**
Fixed: a genuine `mc_xddr2_entry_store` write deadlock (fdone race, commit
`3d690ab3f`). Open: multi-beat (split) bursts still wedge on the board while
single-beat bursts pass; the board-vs-sim delta is now exactly one
interaction and the next diagnostic is named below.

## Evidence (Nexys A7-100T, serial 210292BFA3EE)

### The original symptom (2026-10-11)

init_done=1, then any engine run wedged silently. First hypothesis
("ring ticket at insert") was **wrong** — investigated and exonerated:
`mc_xddr2_entry_store` implements ticket-at-insert/issue-forward correctly
(`common-ip/rtl/fub/mc_xddr2_entry_store.sv:288-323`).

### Board localization (2026-10-12)

Probes via the framed UART protocol (`build-perf/host/ddr2_char.py` on
ttyUSB3, bench later moved to a clean dir — `/tmp` scripts shadow stdlib
`dis`):

- **WR phase wedges first** (not reads): engine produces exactly **48 beats**
  (its max-outstanding window, 6 bursts x 8 beats) then freezes; `WR_GEN0_STATUS`
  shows `crc_valid` with `done` never setting; no B responses.
- **DFI cmd monitor (0x80000) shows ZERO commands** after GO — the scheduler
  issues nothing, no ACT, no WR.
- Controller stall/sched stats all read 0 (they only count while the harness
  timer runs; timer ran, so the zeros are real: the pick machinery never saw
  a candidate).

### Config bisect on the board (fixed bitstream)

| engine cfg        | result                          |
|-------------------|---------------------------------|
| blen=1,  txn=64   | **DONE in 0.1 s** (PROD=64)     |
| blen=2,  txn=32   | wedge (PROD=30)                 |
| blen=8,  txn=1    | **wedge (PROD=8)**              |
| blen=8,  txn=64   | wedge (PROD=48)                 |

blen=1 needs no burst chopping; blen>=2 goes through `mc_wr_splitter` (one
AW -> 1-beat sub-bursts at x16). A single split burst wedges, and a **blen=1
run immediately afterwards completes instantly** — the store does NOT stay
wedged; the split-burst sub-entries complete without issuing DFI commands and
without the aggregator emitting the host B (aggregator + splitter + intake are
common with pumice and proven there at this exact geometry, so the miscount
is introduced by the granite entry-store seam).

### Fixed and verified

1. **`mc_xddr2_entry_store` fdone race (commit `3d690ab3f`)**: the staging
   FIFO accepted the NEXT sub-burst's W beats while the current entry drained
   (`wd_ready` gated only by `r_wr_valid`); the early `wd_last` set fdone, the
   next AW push cleared it, fdone could never rise again — a silent deadlock.
   Fix: `wd_ready = r_wr_valid && !r_wr_fdone`. Post-fix the board shows
   backpressure (`OBS_WR_BP=87`) and the store recovers; wedge persists for
   split bursts.
2. **DV gap closed**: prior sims never split a host burst (BFM bl_words ==
    BURST_WORDS). New `granite_top_geared` cocotb smoke reproduces the
    original deadlock at the true A7 geometry (x16 devices, 8-beat bursts,
    NUM_ENTRIES=8) and passes with the fix; DFI model is now burst-aware
    (one rddata_en window == one DRAM burst == BURST_WORDS words); a
    multi-outstanding mode (GRANITE_MANY) mirrors the engines. Committed with
    the fix.

### Trap for the next session

**`make bitstream` does NOT stage the bit**: Vivado writes
`fpga/build/vivado_project/ddr2_char.runs/impl_1/granite_char_top.bit`; it
must be copied to `fpga/bitstream/ddr2_char.bit` before `make program`, else
the OLD bit is flashed (this cost one full debug cycle — the 04:16 "fixed"
program was the 21:31 stale bit). Verify `ls -la fpga/bitstream/` timestamps.

## Whole-harness sim repro (2026-10-12, harness testing per owner)

Built `granite_char_uart_uart_tb_top` (clone of the pumice whole-harness UART
TB) + filelist + `test_granite_char_uart.py::test_granite_uart_smoke` in
`ddr2_char_framework/dv/`. Drives the REAL uart_axil_bridge + REAL char
engines + DFISlavePHY at the exact A7 geometry (rate2 / 32b beat / x16 / BL4),
host program byte-identical to the board's.

- **REPRODUCES the wedge**: `wr=False, rd=False` (engines never finish), same
  as silicon. The BFM-based `granite_top_geared` smoke passes at the identical
  geometry — the real engines' AXI flavor is required to fail.
- **A/B control**: pumice whole-harness smoke PASSES at the same geometry
  (`test_ddr2_char_uart_smoke_rate2_beat32_x16`, added in the same session).
  The defect is granite-seam-specific, not geometry-specific.
- Wedge mechanics observed (per-cycle window recorder): engine GO lands
  (APB write 0x400/0x1 observed at the macro's chargen port); the injector
  latches the correct program (txn=4, blen=4) and drives AW x4 + held WVALID;
  the controller accepts ~1 AW (AWREADY 0->1->0), W beats enter the W skid,
  then AWREADY stays 0, the store never sets r_wr_valid, **zero DFI commands
  ever**, and the run ends fully drained/idle with the engine in S_DONE
  awaiting B's. No ragged-burst $error (splitter output is clean). No harness
  watchdog reset. The AWs/W vanish between the axi-slave skid and the store.
- The intake push path is comb-simple (meta FIFO rd_valid -> aw_push ->
  pop on store ready), so the vanish needs cycle-level visibility: next step
  is a VCD parse of the failing window (FST compiled but dump didn't land —
  finish the waves plumbing) or an ILA on silicon at
  u_axi4_plane/u_wr_intake (u_slave_wr skid, u_aw_meta_fifo, aw_push_*) +
  u_entry_store — the Micro Architect pre-authorized ILA for this.

## ROOT CAUSE (2026-10-12, whole-harness UART sim + VCD)

The split-burst hang is a **B-response consolidation defect**, fixed in
`361d6cd56`. VCD of the whole-harness sim (write path, `WAVES=1` + fst2vcd +
`/tmp/granite-bringup/vcd_extract.py`) shows the write path worked end-to-end
all along: all 16 sub-bursts (4 host bursts x 4 chops at x16) pushed into the
entry store, scheduled, committed, and WR commands issued. The defect:
`mc_xddr2_entry_store` emitted `wr_done` for EVERY chopped sub-burst. The
AXI slave returned one B per sub-burst — 16 B's for 4 host AWs — the engine's
outstanding count desynced, and the run hung with the controller fully
drained, zero DFI-pin command activity, `crc_valid` set, `done` never. Pumice
never sees this because its storage plane's wr data CAM aggregates sub-burst
B's; the storage-less SKU must do the same at the seam. blen=1 escaped
because unsplit bursts are exactly one sub (agg=0/last=1).

Fix: `wr_done_valid_o` qualified by the captured `aw_push_last_i` (final
chunk of a split; unsplit bursts carry last=1). Together with the earlier
fdone gate (3d690ab3f) the write path now completes in the whole-harness sim
(`wr=True, done=1`) for the first time; granite core + top_geared
regressions (incl. dev16) PASS.

## Open: read data mismatch (the remaining defect)

With writes fixed, the READ engine fails independently: framing is correct
(4 bursts x 4 beats + RLAST at the engine; the intake's collapse
`w_sub_last && (!w_head_agg || w_head_last)` works — ar_agg_i=1,
w_head_last=1 on final subs, chopper w_total=4), but 15 of 16 beats mismatch
and `valid` never sets. Writes provably land at the right addresses (the
BFM top_geared readback passes at dev16), so the read return stream is
data-wrong: either the read sub-addresses differ from the write sub-addresses
(chopper vs splitter column stride) or the ring's ticket->data pairing is
shifted (15 returns were observed for 16 sub-reads in one window). Next
crack: same VCD flow, dump wr aw_push_{bank,row,col} vs rd
ar_push_{bank,row,col} per sub-burst and the ring fill/drain ticket order —
the tooling is proven, the window is ~10 cycles.

## Read defect CLOSED (2026-10-12): sim-model misalignment, not RTL

The read 15/16-mismatch was the DFISlavePHY model's read-valid LEADING the
controller's rddata_en window by one cycle: the rd_aligner's enable-window
credit gate (which exists to reject PHY preamble valids) discarded the very
first real return (`RD_ALIGNER probe: blocked_real=1, first_valid one cycle
before first_en`). Later returns back-filled the ring slots one position off
(`rd[k] = wr[k+1]`, 15 returns for 16 sub-reads, last read stranded). The
controller is correct here — on silicon the a7ddrphy drives data inside the
programmed window (the read_en_gated model), and the board trains
t_rddata_en. The granite smoke had t_rddata_en=6 vs the model's latency;
aligning to t_rddata_en=4 (the proven pumice whole-harness value) makes the
smoke PASS end-to-end: write engine done, read engine done, CRC match,
mism=0. Whole-harness UART sim is GREEN at the exact A7 geometry with the
real engines — the granite stack is functionally complete in the most
faithful sim available. Next: bitstream with the B-consolidation fix, A7
re-run, char matrix.

## Board re-run with the B-fix (2026-10-12): WRITE PATH FIXED ON SILICON

Bitstream rebuilt with `361d6cd56` (30,446 LUT / 48.0%, WNS +9.2 ns class).
`blen=8 x64` engine run — the exact shape that hung before:

- **WR: DONE, PROD=512** (all beats produced, BP=1867 backpressure — the
  fdone gate visibly working). First multi-beat write completion on silicon.
- RD: engines reach DONE, CRC exp==act (0xce53ec12, match, valid), but the
  engine's per-beat comparator latched BEATS_MISM=512 / data_error with
  STRAY_BEATS=0. Per-beat comparator vs aggregate CRC disagreeing is the
  untrained-read-capture signature: the board read-leveling sweep
  (rddata_delay / bitslip / IDELAY taps via host_bringup_75.py) has NEVER
  run on granite; this probe only wrote controller timing CSRs. Next board
  step is the leveling flow, then the char matrix.

## Utilization: pumice vs granite vs LiteDRAM (A7-100T, post-route)

Whole design (controller + char harness, 75 MHz):
  pumice   35,316 LUT (55.7%)  30,427 FF  2 BRAM
  granite  30,446 LUT (48.0%)  28,109 FF  (harness-dominated)

Controller only (hierarchical, the honest comparison):
  | block                | LUT   | FF    | BRAM36 |
  |----------------------|-------|-------|--------|
  | litedram_core        | 4,356 | 3,348 | 13+9   |
  | granite (top_geared) | 3,666 | 3,655 | 1      |
  | pumice (top_geared)  | 7,811 | 5,923 | 2      |

Granite plane split (u_core 3,465): axi 1,306 / entry_store **140** /
sched 1,394 / train 226 / dfi 403. Pumice plane split (u_core 7,541): axi
1,380 / **storage 2,020** / sched 3,520 / train 224 / dfi 403.
Takeaways: the storage plane (2,020 LUT) is 93% replaced by a 140-LUT entry
store; granite's scheduler is 1,394 vs pumice's 3,520 (research knobs off);
granite's controller is ~16% BELOW LiteDRAM's core in LUTs — the storage-
less product SKU meets its area goal. BRAM: both RDS stacks use ~1-2 RAMB36
(ring + staging) vs LiteDRAM's 13+9 (its datapath/FIFOs live in BRAM).

## Read training attempts (2026-10-12): no clean setting found

- `host_sweep_rddata_delay.py` (wrlat=1, rden=6): beats_mismatched=16 at
  EVERY rddata_delay 0..15 — not a pure data/valid alignment offset.
- `host_bringup_75.py` (full flow: read eye leveling + write-phase sweep):
  every readback-based check fails 16/16 at every (cmd_delay, wr_phase,
  wrlat) cell; BEST=min=16. Note the write sweep verifies by reading back,
  so broken reads contaminate it — write COMMAND/data correctness on silicon
  is not yet independently proven.
- The probe's "CRC match" is explained: the rd engine's actual-CRC appears
  generator-based (always equals expected); the per-beat comparator is the
  real check and it fails on every beat.
- Perf sweep was NOT run: with reads unclean it would report
  corrupted-data bandwidth — the tool itself warns this is a false-pass
  mode (pumice ISSUE-015). No trustworthy granite-vs-pumice-vs-LiteDRAM
  perf numbers exist yet.
- Next: ILA on the granite read path (Micro Architect pre-authorized) — DFI cmd vs
  dfi_rddata_valid/dfi_rddata at the pins, plus the aligner capture, to find
  the phase/lane failure (the pumice bringup needed exactly this ILA to
  resolve its read eye). The whole-harness sim stays green, so the defect is
  board-PHY-interface integration, not controller logic.

## BENCH-WIDE read rotation (2026-10-12 late): NOT granite-specific

Answering "does pumice still run ok" flipped the read-defect story. With
LAST NIGHT's known-good pumice bit (Oct 11 20:29, the 561 MB/s matrix build)
on the same bench, TONIGHT:

- Pumice WR: blen=1/2/8 all DONE instantly (board is healthy; writes of
  every burst shape work on both controllers).
- Pumice RD (blen=8): DONE in 0.1s with THE IDENTICAL signature granite
  showed: CRC "match" (generator-based actual-CRC — not meaningful) and
  per-beat mism ~504-512.
- The constant-pattern canary isolates it: RD in FILL mode gives mism=0
  (a constant is rotation-invariant) while the LFSR pattern gives all-mismatch
  — the read stream is the write stream ROTATED BY ONE BEAT, exactly the
  blocked-first-return signature seen in the granite sim (first return eaten
  -> ring back-fills one slot off -> every beat mismatches a shifting
  pattern). On the board it now affects BOTH controllers, so it is a
  bench/PHY-interface condition that appeared after last night's clean
  matrix (thermal drift of the read-eye is the leading suspect), not a
  granite regression and not caused by the B-fix.
- The concurrent-kick smoke (host_ddr2_smoke) HANGS on both controllers
  tonight; sequential WR/RD completes. Concurrent wr+rd is collateral of the
  same read condition (or a second, to be re-tested after reads are clean).

Next: joint t_rddata_en x rddata_delay sweep running (the measured clean
diagonal was rddata_delay=7 @ rden=6 last month; if the eye drifted, the
diagonal moved). If no (rden, delay) gives mism=0, power-cycle the board
(cold state) and re-test — thermal hypothesis check — before any ILA work.

## DECISIVE A/B (2026-10-12 evening): bench hardware is healthy

- **Pumice config space is unchanged**: nothing touched today; since Oct 1 only
  the layer->plane rename and the research-ip dir reorg (both verified
  address-preserving). The bit on the bench is Oct 11 20:29 -- the same one
  that ran the clean 561 MB/s matrix hours earlier.
- **LiteDRAM reads are clean RIGHT NOW on this bench**: full char basic
  matrix, 4/4 integrity PASS, rd 469.7-575.3 / wr 568.9-581.8 MB/s. Same
  DRAM, wires, bench. Its BIOS re-runs full PHY calibration at EVERY boot.
- Pumice + granite (a7ddrphy-based) reads: rotated stream at every setting,
  joint rden x rddata_delay sweep (80 pts) best 248/256 mismatch -- and the
  a7ddrphy leveling sweep found no eye tonight either.

Conclusion: the DRAM/board/wiring are fine; the failure is isolated to the
a7ddrphy-based read capture UNDER CURRENT BOARD CONDITIONS, and it appeared
hours after a clean run of the SAME pumice bit. LiteDRAM adapts per-boot
(recalibrates); the RDS flows carry static calibration from whenever the
leveling was last trained. IDELAY/temperature drift out of the static
window is the leading mechanism. Cool-down + retrain is the next step;
boot-time PHY recalibration in the RDS flows is the durable fix (LiteDRAM
is the model). Granite perf remains blocked on this; granite write-side
conclusions are unaffected.

## Root-cause hunt summary (2026-10-12 night) — read cliff is bench+a7ddrphy, not granite, not config

Eliminated, with evidence: (1) granite-specific RTL (LiteDRAM reads clean on
the same bench, same night, 4/4 integrity, full BW); (2) board hardware
(LiteDRAM + all write shapes on both controllers); (3) pumice config space
(nothing committed today; rename/reorg verified address-preserving; level
cache intact); (4) host tuple (matrix's own ControllerConfig.apply incl.
set_jedec_timings tRTW=20/tCCD=1 run tonight -- reads still fail); (5) PHY
tap training as the active ingredient (a7ddrphy taps0 stuck at 21: storage
CSR writes land, but rdly_dq_inc/bitslip strobes do NOT move taps -- the
generated PHY fires strobes on bus READ (`_we <= re`), the driver pokes
(writes) them; months of clean reads imply the eye was historically wide
enough that taps never mattered). Surviving hypothesis: the a7ddrphy DQ/DQS
capture drifted out of the static calibration window (temperature after the
long soak) and the one knob that could re-center it (per-lane tap retrain)
is ineffectual through the current strobe path. Next: power-cycle + cold
retest (needs the Micro Architect; no software power control without root), then ILA
on the a7ddrphy interface if cold doesn't restore it. The durable fix:
boot-time PHY recalibration in the RDS flows (LiteDRAM's model), plus fixing
the strobe path to read-trigger (or poke+peek) so retraining actually
works.

## Month-ago bisect + cold test (2026-10-12 late night): repo exonerated

- **Cold test after Micro Architect power cycle: still mism=512.** Thermal theory dead.
- **Month-ago bit (worktree /tmp/rds-2026-09-12 @ f99f0a57a, fresh build):
  also mism=512.** The "reads worked a month ago" theory is falsified as a
  repo regression — a clean month-old build fails identically on today's
  board. gen_k7ddrphy.py byte-identical then and now; pumice_csr.rdl
  byte-identical for a month; host driver strobe code unchanged.
- **a7ddrphy CSR bus anatomy (verified on the bench):** the PHY has a 3-wire
  bus (adr/we/dat_w; dat_r combinational). NO re. The rdly_dq_inc/bitslip
  STROBES ARE DEAD — they never move taps by write OR read. What works:
  direct storage writes (word 2 half_sys8x_taps0 with word 1 dly_sel lane
  mask). The driver's entire poke-based training path was always a no-op;
  months of clean reads ran on a wide enough eye that taps never mattered.
- **Direct tap sweep (0..31, dly_sel=3, rden=6/delay=7): all 128/128
  mismatch — no eye in the tap dimension.** With bitslip unsettable, the
  remaining search space is rden x delay x tap jointly, and a fully-off
  capture (all-128) points at the rddata_en/valid relationship or DQS
  gating rather than a fraction-of-UI offset.
- Net: the read cliff is NOT in the repo (month-ago A/B), NOT the config
  space (byte-identical RDL), NOT the host tuple (matrix's own apply fails),
  NOT temperature (cold fails). LiteDRAM passes because it self-calibrates
  per boot. The a7ddrphy-based flows cannot currently retrain (dead strobes,
  no-re bus, and no eye found by the only working knob). Next: (1) ILA on
  the a7ddrphy interface per the standing authorization — DQS gating /
  rddata_valid vs data at the pins; (2) the durable software fix regardless:
  direct-storage tap/bitslip control (add a bitslip storage or fix the
  strobe path) + boot-time retrain, LiteDRAM-style.

## Working hypothesis for the open defect (updated)

blen>=2 (split) sub-bursts at the 1-deep entry store: sub-entries neither
issue to the DFI nor produce their sub-B, yet the store frees itself. The
sub-burst AW stream differs from the engine's direct (blen=1) stream only in
source (splitter) and pace (back-to-back). Next diagnostic, in order:
1. **Whole-harness granite UART sim**: clone
   `ddr2_char_framework/dv/tests/test_ddr2_char_uart.py` onto
   `granite_char_harness` — real engines + real UART bridge + DFISlavePHY.
   This is the only environment that reproduces the engine's exact AXI
   flavor; the BFM-based top_geared smoke passes at the full board config.
2. If sim still passes: ILA on `u_entry_store` (r_wr_valid/fdone/sched,
   aw_push handshake, wr_done) + `u_axi4_plane` wr path, triggered on GO.

## Environment notes

- Bench: Nexys A7-100T serial 210292BFA3EE, UART ttyUSB3, currently flashed
  with the FIXED granite bit (04:24). Pumice keep bit:
  `/mnt/data/fpga-hold/nexys_a7_100t/ddr2_char/ddr2_char.bit` (stale CSR gen —
  banner clk=0.00MHz, no BUILD_ID; fine for bitstream-healthy checks only).
- Pumice post-rename reference: `char_post_rename_2026-10-11.csv`
  (matrix ALL PASS; anchor 561.2 MB/s vs in-book 561.1).
- Board probes live in `/tmp/granite-bringup/probe*.py` (diagnostic only).

## RESOLUTION (2026-10-12): the strobes are ALIVE — word 2 was the dead one

The "dead strobes / no-re bus" conclusion above is **retracted**. The full
generated-Verilog trace of `a7ddrphy_generated.v` plus a pumice whole-harness
sim wave measurement and a bench re-test show the opposite:

**PHY anatomy (corrected, line-cited into build-perf/rtl-vivado/a7ddrphy/
a7ddrphy_generated.v):**
- `rddata_valid` = `(dfi_p0_rddata_en | dfi_p1_rddata_en)` through an 8-deep
  tapped delay line (`:2369-2376` → `:556-559`). Fixed **en+8 sys cycle**
  return latency. `rddata_en` does NOT gate DQ capture — all ISERDESE2 run
  free-running (`CE1=1`, `:3168`); there is no DQS gate. This PHY relies on
  `sys2x_clk` being phase-aligned to the returned data.
- **CSR word 2 (`half_sys8x_taps`) is READ-BACK ONLY** (`:99`, `:2108`,
  `:2389`). It drives no IDELAYE2. All 16 DQ IDELAYE2s are controlled
  exclusively by `dly_sel[lane] & rdly_dq_{rst,inc}_re` (`:3195/3198`,
  `:3803/3806`). Same for word 11 `rdphase` and word 12 `wrphase` — storage
  + readback, no logic consumers. The bitslip "values" are post-ISERDES
  barrel-shifter windows (ISERDES BITSLIP pins tied 0, `:3167`); they are
  settable via words 1+7/8 with dly_sel bracketing (`:2152/2155`).
- The `_re <= we; _we <= re` decode (`:1906+`) is functional: `re` is an
  internal tie-0 (`:353`), so `_re` (bus-write-activated) is the LIVE strobe
  family. Words 5/6/7/8 + dly_sel(1) are the real training path — exactly
  what `pumice_master.A7Leveling._strobe()` already does.

**Why last night's sweeps found "no eye at any of 32 taps":** the sweep wrote
word 2 directly — a shadow register. Nothing analog moved; reading back word
2 only echoed the shadow, which is also why the strobe path "never moved
taps" in the readback check. The strobe path was never actually exercised.

**Bench proof (2026-10-12):** reflashed the Oct-11 20:29 pumice bit via
`make program` (BUILD_ID 0x44445232), then
`pumice_master.py --level-only --level-cache level_cache.json`:
`restored bitslip 0, tap 8 -> verify OK` (July eye, window 0..16, still
valid — the eye has NOT moved). `--simple`: **PASS, 0 mismatched beats**.
Reads are perfect the moment the trained level is applied.

**Corrected root cause of the whole cliff:** the PHY's power-on state is
IDELAY tap 0 + read-bitslip barrel at its reset value — out-of-eye today
(July window started at tap 0; it no longer does). Leveling state is
VOLATILE (lost on every reprogram/power cycle). Every flow that restored the
cached level passed; every raw probe after a power cycle failed. Same-bit
pass(21:26)/fail(later) on Oct 11 was purely "leveled vs not leveled".
LiteDRAM is immune because its BIOS re-levels every boot. **No RTL
regression, no config regression, no board fault.**

**Controller A/B from the sim waves (pumice whole-harness sim, FST measured;
LiteDRAM reference from litedram source + generated gateware — the LiteX sim
tree is unwired):** pumice RD→rddata_en = +4 sys cyc (both phases, 2-cyc
pulse); LiteDRAM = same-phase-as-RD-cmd, single phase. Benign here (valid is
self-timed en+8). ODT: pumice 0 vs LiteDRAM tied 1 — margin note, not
correctness. The consequential difference is training, not protocol.

Next: (1) boot-time auto-level (restore-with-relevel-fallback) wired into
the standard char flow so no post-power-cycle run can skip it; (2) granite
B-fix bit gets the same restore+verify, then the granite-vs-pumice perf
matrix; (3) ILA plan cancelled — read path is healthy analog that was simply
never retrained.
