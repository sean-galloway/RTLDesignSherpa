---
title: DV notes
summary: Verification practice - frameworks, determinism, coverage, formal.
---

# DV

- [[escape-analysis]] - the RTL defects that got past a green suite, and the
  exact test-gap that let each one through
- [[running-regressions]] - ALWAYS clean-all first; the Makefile targets, the levels; a cocotb bump runs the `val/` matrix AND every `cocotb._bridge` (UART-equivalence) suite
- [[rds-dv-axes]] - BFM / sequence / randomization are ORTHOGONAL; where the RDS-DV docs live
- [[bfm-usage]] - use RDS-DV BFMs, never re-roll; the factory map + trap list
- [[apb4-monitor-tests]] - layout of the APB monitor test classes in `bin/TBClasses/apb4_monitor/`
- [[signal-naming-audit]] - run `bin/audit_signal_naming_conflicts.py` before a TB: internal signals that match an AXI factory prefix break binding
- [[randomization]] - the 19 FlexConfigGen profiles; random traffic does NOT prove fairness; choices drawn from one linear hash with XOR keys are correlated
- [[arbiter-compliance-model]] - it advances during REPLAY, not live; the three
  defects that made a correct arbiter look broken; never quiet it by name
- [[core-head-to-head]] - comparing two cores per clock: same images, one RVFI cycle definition, trace equality across builds, every differing unit default run both ways (the multiplier decided the default comparison), per-second as stated arithmetic (gyrfalcon vs peregrine, 2026-12-02)
- [[measure-over-the-window]] - phase assertions read that phase's deltas; a
  cumulative metric scores whatever ran before it
- [[dram-cycle-model]] - Ramulator 2 + this repo's DDR2 class replays the board's
  char streams through an ideal controller; same requests, same window rule,
  the part's own ns limits; what the model cannot say
- [[async-output-capture]] - run a monitor coroutine while you drive; polling
  between stimulus steps found 5 of 12 descriptors and looked like an RTL bug
- [[blocking-send-deadlock]] - master.send() returns on acceptance; a DUT that
  waits for a later stimulus (descriptor, kick) deadlocks "send data, then
  command" -- drive the data from a bounded background task
- [[registers-by-name]] - PeakRDL regmaps; offsets are forbidden
- [[seeds-and-determinism]] - random seed per run, recorded and overridable;
  there is no such thing as a failing seed
- [[char-perf-at-component-speed]] - the board char profiles at component sim
  speed (`make perf`): harness injectors behind a direct AXIL host; the four
  things (BFM delays, seeds, refresh phase at launch, cell history) that made
  the same RTL measure differently every run
- [[tb-structure]] - how one module's verification is composed: runner holds the
  grid, a separate TB holds the stimulus; params make the matrix; gate/func/full
  as val/common actually uses them (77 / 220 / 945 cells)
- [[test-runner]] - the Makefile/pytest/run() stack; REG_LEVEL vs TEST_LEVEL,
  build-dir uniqueness; check the generator feeding the call site you edit --
  a missing `test_level` key fails 100 cells before any build, in silence
- [[test-review]] - auditing test collateral with the review pipeline: what to grab, bundle layout, checklist
- [[coverage]] - Verilator, functional bar, the monbus packet-type matrix
- [[formal]] - sv2v/SBY flow, mutation rule, vacuity traps
- [[riscv-arch-test]] - RISC-V International's golden-signature suite on the falcon RV32I cores: RISCOF's DUT-vs-spike compare in cocotb; build with -mno-relax or a relaxed c.nop hangs the reference; images exceed the 256 KiB TB memory
- [[branch-predictor-checks]] - a predictor changes only timing: report each guess at retire and hold it to a model under the states pipeline timing allows; unreset counters as value sets; one table region per aliasing stream; a stream per mutant the general ones miss (peregrine stage 3)
- [[precise-trap-checks]] - proving traps and interrupts precise: count memory requests against retired accesses (a doubled store is invisible to the program), vary the interrupt delay, register the TB interrupt source, sample in ReadOnly, lockstep against spike --priv=m with read-only-zero PMP CSRs
- [[spike-reservation-is-not-the-reference]] - spike clears an LR/SC reservation only on an SC and every 5000 steps (its hart interleave), never on a trap or mret, so lockstep cannot check SC outcomes: hold them to a TB model of the core's rule, make random SCs invisible (`sc.w x0` of the LR's value), keep reservation-across-trap tests off spike, cap aimed interrupts (gyrfalcon stage 6, 2026-12-01)
- [[cloud-sandbox]] - running sims off the workstation; the Verilator pin, the PyPI pin
- [[silent-fallbacks]] - why almost every wrong DV conclusion is something that did not happen without saying so
- [[checks-encode-events-not-cycles]] - a TB check keyed on a cycle offset between two events fails when the pipeline shortens and reads as a design bug; key on the event (FSM state, retire, the write at the hazard) and make a watcher's first sample the current cycle (jet-prime step 5: three such checks)
- [[structure-trackers]] - passive per-FUB monitors emitting one greppable table each, so a decision can be followed across structures; they rot silently on RTL renames, so validate content not existence
- [[wavedrom-generators]] - the deliverable is the JSON, so empty = FAIL; the clock-group-name and add_interface-prefix traps; the gaxi reference
- GAXI WaveDrom tutorial - the six-scenario skid-buffer walk-through (segmented capture, auto-binding, groups, arrows) is reader-facing and lives in the TestTutorial book: [wavedrom_gaxi_example.md](../../../docs/markdown/TestTutorial/wavedrom_gaxi_example.md)
- [[register-testing]] - walk every register before anything is programmed; if the registers do not work, nothing above them can
- [[bisecting-a-sim-regression]] - `git bisect run` against a cocotb suite: the 125 contract, pinning the harness, and why a pass and a failure have different runtimes
