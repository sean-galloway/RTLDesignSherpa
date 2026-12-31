<!-- RTL Design Sherpa Documentation Header -->
<table>
<tr>
<td width="80">
  <a href="https://github.com/sean-galloway/RTLDesignSherpa">
    <img src="https://raw.githubusercontent.com/sean-galloway/RTLDesignSherpa/main/docs/logos/Logo_200px.png" alt="RTL Design Sherpa" width="70">
  </a>
</td>
<td>
  <strong>RTL Design Sherpa</strong> · <em>Learning Hardware Design Through Practice</em><br>
  <sub>
    <a href="https://github.com/sean-galloway/RTLDesignSherpa">GitHub</a> ·
    <a href="https://github.com/sean-galloway/RTLDesignSherpa/blob/main/docs/DOCUMENTATION_INDEX.md">Documentation Index</a> ·
    <a href="https://github.com/sean-galloway/RTLDesignSherpa/blob/main/LICENSE">MIT License</a>
  </sub>
</td>
</tr>
</table>

---

<!-- End Header -->

# Open Questions

Everything diorite has open or not yet done, in one place. The tracker is the
authority (`vault/tracking/projects/components/mem-ctrl-ip/memory-controllers/`);
this list is as of 2026-12-30 and each item names its tracker entry.

## Open tracker items that touch diorite

| Item | Subject | Effect on diorite | Chapter |
|---|---|---|---|
| MC-066 (active) | `mc_dfi_4p0_plane` brought to the level of the 3.1 plane | no row lane (`CFG_DUAL_ISSUE` 0), one command per DFI cycle, `dfi_init_complete_i` unused, init does not wait for the PHY, lost-beat and read-busy discarded, `rd_phase`, `wr_phase` and `bl` have no effect, restart drops RESET_n with no quiesce, the MPC opcode has no slot in the command word, read leveling and CA training have no CSR; step 1 is done | 5, 10, 12, 13 |
| MC-065 (active) | the bank FIFO store runs at 8 entries per direction | pool 16 and queue 8 on 16 banks is not measured on DDR4 | 6, 22 |
| ISSUE-035 | `aclk` to `dfi_clk` crossings | CKE on one flop, RESET_n unretimed, quasi-static controls read raw; no CDC tool run | 13 |
| ISSUE-036 | training plane combinational mux into `cdc_synchronizer` | not simulated; a registered mux output is the safe form | 12 |
| ISSUE-038 | ZQCS starved under open-page or hybrid paging | 2 ZQCS in 2,553 cycles at interval 150 where about 17 are expected; mechanism not diagnosed | 11 |
| ISSUE-037 | andesite's fub suite has 15 standing failures (bank_timer 9, burst_chopper 2, wr_splitter 1, cmd_arbiter 3) | diorite shares the DDR4 technology blocks through common-ip; its own suites do not run those fub tests | 22 |
| BUG-031 | andesite had no ODT output (closed 2026-12-30: the static ODT window moved into the shared `mc_dfi_4p0_plane`, ruled 2026-12-30 by the Micro Architect; its CDC form is still open) | the window is the plane's, wired from `PHY_TIMING.odt_static` (Chapter 13) | 13 |
| BUG-032 | andesite fed tINIT3 from an 8-bit field (closed 2026-12-30: andesite takes diorite's 2 x `t_init_wait`) | diorite derives tINIT3 as 2 x `INIT_TIMING0.t_init_wait` (17-bit, `TINIT_W`) | 10 |

: Table 24.1: Open tracker items

## Not built, and why

- **Row lane and dual issue.** The DFI 4.0 plane takes one command per DFI cycle
  (MC-066). `CFG_DUAL_ISSUE` is 0 and the counters' second-command taps are
  tied off (`diorite_core.sv:1471-1472`).
- **Bank-group addressing.** The axi4-plane maps the 16 banks as one flat
  index with `HAS_BG` 0 (Chapter 5). The same-group and different-group
  spacings (tCCD_L/S, tRRD_L/S) are registers wired to the scheduler plane
  (`diorite_core.sv:1103-1106`); the stand-in spaces every pair at max(plain, _L)
  (`diorite_core.sv:1102`), which is safe and costs bandwidth that has not been
  measured.
- **DBI.** Unsupported: MR5 bits 12:11 are masked (0x1800) and the plane's DBI is tied 0
  (BUG-028).
- **CA parity.** Never enabled: the init sequencer's `csr_parity_en` is tied 0
  (`diorite_core.sv:814`).
- **Read leveling, CA and WDQ training.** Built in the plane and held off; no CSR (MC-066).
- **LPDDR4.** `PHY_TIMING.memtype` 1 latches `STATUS.init_error`; LPDDR4 does not initialise.
- **Dynamic ODT.** One static level (Chapter 13).
- **Restart quiesce.** `CFG_RESTART_QUIESCE` 0: a restart drops RESET_n at once (MC-066).
- **Write leveling entry.** Only through MR1 bit 7 in the init image plus an init restart (Chapter 12).
- **Fine-granularity and per-bank refresh.** The registers (`REF_FGR_CFG`, `TIMINGS_RFC_FGR`) exist at andesite's offsets; Chapter 11 says what the refresh controller uses.

## Verification gaps

| Gap | State |
|---|---|
| FULL test level | not run |
| Formal proofs | none: diorite has no formal directory |
| Synthesis, timing, area | none (Chapter 23) |
| Board, PHY | none; no rig |
| CDC analysis | not run (ISSUE-035, ISSUE-036) |
| Throughput and latency | no measurement of any kind, and no model run for diorite's 16-bank, 1:4 geometry |

: Table 24.2: Verification gaps

## Documentation outside this book

- The README and `config/product_config.md` of diorite were reduced to pointer files on 2026-12-30.
- The header comments of the `mc_xddr4_*` common-ip files were repointed at the shared chapters on 2026-12-30; their "moved from andesite" history lines stay.
- The andesite book and the generated K-map command table carry the corrected DDR4 command encodings (BUG-024, BUG-025) since 2026-12-30.
- `mc_xddr4_*` blocks were moved from andesite into common-ip on 2026-12-29 and are
  untracked at commit bf9c051ca: until they are committed, a clean checkout of
  that commit does not build diorite.
