<!-- Managed by the `tasks` convention: see /vault/tracking/INDEX.md. -->

# projects/components/dma-ip/rapids — tasks

**Next ID: TASK-049** — never recycle a number, even when its item closed.

Planned work we have decided to do: a feature, a refactor, a migration, a cleanup. It starts from intent, not from a failure.

Each item is **its own file**, `<ID>.md`, inside the directory for its state.
Moving an item between states is `git mv`, so an item is in exactly one state
by construction rather than by discipline.

| State | Count | What |
|---|---|---|
| [open/](open/) | 7 | accepted, not started |
| [active/](active/) | 0 | in progress right now |
| [closed/](closed/) | 40 | done (kept for history) |
| [dropped/](dropped/) | 1 | ended without completing |
| [deferred/](deferred/) | 0 | parked pending a named condition |

## Open

- **TASK-046** — restore complete RAPIDS regression and lint dispatch
- **TASK-047** — reconcile RAPIDS HAS/MAS/PRD with current RTL and generated books
- **TASK-048** — establish formal coverage for current RAPIDS byte, firmware, CXS and tile variants

- **TASK-031** — strap values on RAPIDS (TILE_LAND_FLITS 16, TILE_DESC_PER_CORE 2, fixed at build); TILE_STRAPS @ 0x7FC built 2026-10-19; TILE_SPEC 11.12 row remains
- **TASK-032** — Genesys 2 harness for RAPIDS as the tile I/O (rapids_tile): cell/core injectors on the CXS links, credit intake, receiver; cell sender + credit intake built 2026-10-19
- **TASK-043** — move the inline `TimeoutTB` classes out of the two scheduler timeout tests into `dv/tbclasses/` (residual of TASK-042, filed 2026-11-07)
- **TASK-033** — tagged, indexed tile intake (delta interleaves/reorders): per-flit {sender, pos, head}, landing ring (MonBus stays off the fabric); pencilled in + cycle-model validated 2026-10-19

## Active

(none)

## Dropped

- **TASK-044** — the pre-beats TASKS.md work list (its TASK-002, 004-009), superseded by the beats rearchitecture; seven dispositions and the pre-beats -> beats path map (dropped 2026-11-07)

## Closed

- **TASK-045** — CLOSED 2026-11-11: the monbus error window has its own 4 KB memory on both Genesys 2 rapids harnesses (AW/W-paired capture, `ERRCAP_*` / `ERR_REC_CNT` / `ERR_WIN_*` CSRs, MON_CAPTURE trace-only, `cocotb_test_err_window` in both flows); byte 86 / beats 5 passed from clean, 0 rerun; mon bitstreams rebuilt 2026-11-11 (met; byte WNS +0.113 ns flagged), not board-run
- **TASK-040** — autonomous descriptor chaining (TASKS.md TASK-011); beats resync 516f68164, `test_descriptor_chaining`
- **TASK-041** — channel idle composition (TASKS.md TASK-012), equivalent form in `scheduler_group_beats.sv`
- **TASK-042** — RAPIDS TB classes in `dv/tbclasses/` (TASKS.md TASK-003); residual is TASK-043

- **TASK-039** — CLOSED 2026-10-25: `monbus_axil4_group_1wr` on every RAPIDS top (byte, beats, 8/16ch, CXS, rapids-g); `s_axil_err_*` gone, `cfg_mon_err_*` + `mon_err_rec_count` ports; TBs and both Genesys 2 harnesses follow; books Beats HAS 0.18 / Beats MAS 0.15 / HAS 0.95 / MAS 0.85; board run waived (G2 is STREAM's); STREAM twin TASK-019

- **TASK-038** — CLOSED 2026-10-24: rapids-g loadable firmware memory (`FW_WRITABLE`, FW_CTRL/ADDR/DATA/RDATA, host `--fw --fw-selftest`, image hash in results, sim == board 109/109 live-loaded); first live load = the two-slot chain hook, 16ch chain 1,122 -> 2,008 MB/s; catch-up sizes MAS 5.5.11 / HAS 6.4.9; MAS 0.84, HAS 0.94, Beats HAS 0.17

- **TASK-037** — CLOSED 2026-10-23: rapids-g firmware is an executive + a 64-row policy table (`ptab`); unreachable hand path replaced by `fw_fault`; mutants 11/11 killed; board == sim 85/85, identical to the 10-22 image; MAS 0.83 5.3
- **TASK-036** — CLOSED 2026-10-23: rapids-g at 16 channels (default 8 harts, 2 slots), `rapids_g_16ch_top`/`_cxs_top`; OOC 141,067 LUTs / 0 DSP vs 126,820 / 128; STREAM ch16 idle-cast fix on the way
- **TASK-035** — CLOSED 2026-10-23: next-address selector chunk 0 [224:217]; 0 = today, 1 = Z-order run bases (rapids-g); RAPIDS refuses non-zero (CH_ERROR); HAS 0.93 5.1

- **TASK-034** — CLOSED 2026-10-22: rapids-g, one gatling per half with one hart per channel; regression 453/453 (21 skipped), board == sim 85/85, MAS 0.82 Ch. 5 + HAS 0.92 6.4; mutant set not re-run on the final image (TASK-037 does)
- **TASK-027** — CLOSED 2026-10-19: end-to-end tile credits and straps toward RAPIDS (landing space, credit returns, desc intake, resync, stall checks); 10 mutations caught, 4839/4839; TILE_SPEC 11.12 row moved to TASK-031
- **TASK-030** — CLOSED 2026-10-19: TASK-029 hardening ported to the beats-tree snk_data_path_axis tests (multi_channel dropped 144 descriptors); wrapper timeout test-settable; 3 mutations caught, 504/504 over 3 seeds
- **TASK-029** — CLOSED 2026-10-18: snk_data_path_axis tests check memory, assert zero BFM timeouts and missed takes; wrapper scheduler timeout is test-settable (limit 0 default, escalation tested); 4 mutations caught
- **TASK-028** — CLOSED 2026-10-18: two-deep descriptor skid in every scheduler, in front of the engine FIFO; 4800/4800 full regression
- **TASK-026** — CLOSED 2026-10-17: tile packet header on both ports (TILE_HDR) and cell-issued descriptors into the source channels' queues; grants moved to TASK-027
- **TASK-025** — CLOSED 2026-10-16: CXS planes frame per stream (CXSSRCID = channel); CXS_MAX_CREDIT defaults to SRAM_DEPTH; concurrent-channel cells
- **TASK-024** — CLOSED 2026-10-15: swappable AXIS/CXS network planes in
  rtl/plane; 4 tops generated by bin/gen_plane_tops.py; monbus_group_core
  now passes PROTOCOL_CXS (it dropped them)
- **TASK-022** — CLOSED 2026-10-04: both byte macro port-level proofs done
  (snk depth 15, src depth 16), mutation batteries all-caught in-budget;
  suite-wide prove/cover re-run green, 13/13 flats CURRENT; the 64
  never-compiled in-RTL SVA blocks deleted (bf5db01b7)
- **TASK-023** — CLOSED 2026-10-03: both Genesys2 rapids harnesses rebuilt on
  the fixed sdpram (71d48b6f7), timing-closed, board-verified; byte std 117/117
  + aligned 28/28, beats suite 48/48 + 7 observer campaigns (139 configs) all
  pass; small-transfer bandwidth up to +400% (1-beat sink) with zero
  regressions, saturated headline points unchanged; docs repinned
- **TASK-020** — AXI response-error injection: harness CSR + injector on both shared slaves, proven on silicon 36/36 at full; the monbus half built a capture buffer that works and showed there is no error packet to check (rapids BUG-013) (closed 2026-10-01)

- **TASK-019** — the byte-granular RAPIDS: bytes, WSTRB/TSTRB partial beats, its own Genesys 2 harness and books, board-characterized (closed 2026-09-30; sign-off fub 1521/0, fub_beats 1281/0, macro 822/0, macro_beats 771/0, top 42/0, top_beats 36/0)
- **TASK-021** — beat-aligned utilization delta versus RAPIDS Beats: start-up terms isolated in sim and accepted as by design (closed 2026-09-30)
- **TASK-001** — adopt the shared instrumentation pair (axi4_intf_master_observer + axis4_intf_observer); measured through them 2026-09-27
- **TASK-002** — RAPIDS-beats has NO contracts workbook at all
- **TASK-004** — Register-map hygiene enforced in RAPIDS DV
- **TASK-005** — one RTL harness -- move the host path down so verify-sim can reach it
- **TASK-006** — re-measure the beat-count knee on rapids (July data is stale)
- **TASK-007** — MAS/HAS trees and index table redrawn to the STREAM-wrapper hierarchy (closed 2026-09-27)
- **TASK-008** — ch01_overview/02_port_list.md regenerated from the RTL: 300/300 ports, per half (closed 2026-09-27)
- **TASK-009** — 07_beats_latency_bridge.md re-authored against latency_bridge_beats.sv (closed 2026-09-27)
- **TASK-011** — 15 `// Module:` headers now match their filenames (closed 2026-09-27)
- **TASK-012** — harness AXI observer timestamp FIFO 8 -> 32; latency sweep re-measured with no sample loss (closed 2026-09-27)
- **TASK-003** — scrub the tests for completeness (rapids) (closed 2026-09-27; residue is TASK-013)
- **TASK-013** — replace the hand-rolled protocol responders in the rapids TBs with framework BFMs (closed 2026-09-27)
- **TASK-010** — 26 ASCII placeholder figures name dead signals; 2 figures have no test to capture from (closed 2026-09-27)
- **TASK-014** — control engines drain on channel reset instead of abandoning the AXI transaction (closed 2026-09-27)
- **TASK-015** — AXIS monitor-lite in each half (Option B), one arbiter entry per half (closed 2026-09-27)
- **TASK-016** — re-prove the rapids and stream formal suites after the engine fixes; prove the control engines (closed 2026-09-28)
- **TASK-017** — placement pass: 6 filelists into filelists/ dirs, 3 trackers into this lane, 10 stale pages deleted (closed 2026-09-28)
- **TASK-018** — interleaved-channel schedule for the harness AXIS generator; sink aggregate window measured, no knee to 512 cycles (closed 2026-09-28)
