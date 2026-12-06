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

# Runtime Mode CSRs

Scoria carries pumice's three runtime axes, so one bitstream can run every
scheduling, paging and refresh mode the family has, and a pumice experiment
can be repeated on DDR3 by writing the same fields. Every field resets to the
build default or the measured baseline, and a 0 in a mode field means "build
default". Every field below is in the regenerated RDL and driven by name in
`scoria_top` (`scoria_top.sv:450-569`).

## Axis 1: scheduling (`SCHED_POLICY`, `SCHED_WR_WM`)

| Field | Values | Note |
|------------------------------------|------------------------------------------------|-------------------------|
| `order_mode` | 0 default, 1 in order, 2 FR-FCFS, 3 age threshold | Rixner's FR-FCFS variants |
| `prio_sub` | 0 default, 1 none, 2 load over store, 3 age boost | |
| `row_sel` / `col_sel` | 0 oldest, 1 most pending, 2 fewest pending | row and column arbiter selects |
| `access_pref` | 0 default, 1 column first, 2 row first, 3 precharge first | |
| `qos_en` | 1 = AxQOS into the pick, age tie-break | |
| `age_thresh` | age (cycles / 16) above which an entry is boosted | |
| `dual_issue` | 1 = row lane on (`DUAL_ISSUE` builds; DDR3 only, `row_phase` off both column phases) | reset 0, as pumice (`scoria_core.sv:446-453`) |
| `fast_rd_release` | 1 = fast read release (`FAST_RD_RELEASE` builds) | reset 1, as pumice |
| `SCHED_WR_WM.wr_high_wm` / `wr_low_wm` / `wr_batch_max` | write drain hysteresis and batch cap | the direction register's thresholds |

: Scheduling axis

## Axis 2: paging (`PAGE_POLICY_CFG`, `PAGE_TIMEOUT_CFG`)

| `policy_mode` | Name | Behaviour in `mc_page_policy` |
|--------------------|------------|------------------------------------------------------------------------------|
| 0 | build default | |
| 1 | static open | rows stay open until a conflict |
| 2 | static close | every column command auto-precharges |
| 3 | fixed open | open, plus a background precharge after `tr_init` idle cycles (`tr_init = 0` disables the timer) |
| 4 | drain timeout | `mc_page_policy.sv:230`; neither scoria's nor pumice's RDL description names it yet (both still call 4 retired); the TASK-010 regeneration did not fix the description |
| 5 .. 7 | retired | fall through to the build default; MC-039's predictor takes one of them (Planned, MC-039) |

: Paging axis

`PAGE_POLICY_CFG.policy_mode` resets to 3. `PAGE_TIMEOUT_CFG.tr_init` still
resets to 2 (`scoria_csr.rdl:811`), the measured pumice optimum of
2026-09-27; pumice moved its reset to 0 on 2026-10-23 once the armed
close-on-drain took over the timer's job (pumice TASK-048). Scoria builds
`PP_OPEN_DRAIN_ARM = 1` (`scoria_core.sv:117`) but TASK-010 kept the reset at
2, so scoria and pumice do not reset to the same paging behaviour. Which
reset is right on DDR3, where eight banks and a 2 KB page change the row-hit
statistics, is still to be measured (Chapter 6.5).

## Axis 3: refresh (`REF_CTRL` at 0x140, `REF_TIMING_PB` at 0x144)

| Field | Values | Note |
|---------------------------|-------------------------------|--------------|
| `mode` | 0 default (REFab), 1 REFab, 2 REFpb | REFpb is LPDDR3 only |
| `postpone_limit` | 0 .. 8, clamped to 6 internally | 0 = strict |
| `pullin_limit` | 0 .. 8 | 0 = never |
| `perbank_supported` | read-only capability strap | |
| `elastic_en` | Mode A | reset 0 |
| `tcr_en`, `trefi_derate` | Mode B; 0 = 1x, 1 = 2x, 2 = 4x | reset 0 |
| `pullin_idle_streak` | idle cycles before pull-in | reset 16 |
| `postpone_demand_streak` | demand cycles before postpone | reset 1 |
| `REF_TIMING_PB.trefi_pb` / `trfc_pb` | tREFIpb (0 = derive tREFI / 8), tRFCpb | LPDDR3 |

: Refresh axis

`PHY_TIMING.refresh_burst` (1 .. 8 REFs drained per request, reset 1)
completes the axis. `REFRESH_TUNING` now carries only the page-policy override
`page_policy_or` (0 build default, 1 open, 2 close; `scoria_top.sv:363-372`).

## DDR3-specific selects

| Register | Fields | Chapter |
|---------------|---------------------------------------------------------------------------------|--------------|
| `ZQ_CFG` | `zq_enable`, `placement` (0 expiry, 1 defer under demand: inert today, Chapter 3.5), `overdue_max`, `t_zqcs` | 3.5 |
| `ZQ_INTERVAL` | ZQCS interval | 3.5 |
| `WRLVL_CFG` | strobe, CS select (leveling mode itself is MR1[7]) | 3.6 |
| `MR0` .. `MR3` | the mode-register images the init sequence writes; MR0 bits [1:0] must be `00` (Chapter 3.7). Resets are the Genesys 2 point: MR0 `0x0420` (BL8, CL 6, WR 5), MR1 `0x0006`, MR2 `0x0200` (CWL 5), MR3 0 | 3.5 |
| `PHY_TIMING` | `t_phy_wrlat` (1), `t_rddata_en` (6), `memtype` (0 = DDR3), `refresh_burst` (1), `t_phy_wrdata` (0), `odt_static` (1) | 3.7 |
| `DFI_PHASE` | `rd_phase`, `wr_phase`, `row_phase` (0 each), `gear_ratio` (2, log2 of the active rate), `bl` (8) | 3.7 |

: DDR3 selects

## The four modes (Planned, MC-037 .. MC-040)

Each mode adds its enable and thresholds in TASK-010's RDL style; none has an
offset yet. Each enable resets to 0.

| Mode | Fields the architecture requires |
|------------------|--------------------------------------------------------------------------------------------|
| MC-037 BC4 | enable; MR0 OTF accepted only with it |
| MC-038 elastic write drain | `ref_soon` threshold (remaining postpone credit); enable; telemetry: refreshes postponed / on time / pulled in, reads delayed by a refresh |
| MC-039 predictor | a `policy_mode` encoding; counter thresholds; telemetry: predicted close, predicted open, mispredicts |
| MC-040 rowhammer | mode (PARA or counter table), probability, threshold, table reset per tREFW; telemetry: neighbour refreshes issued, bandwidth spent |

: Mode CSRs required by MC-037 .. MC-040
