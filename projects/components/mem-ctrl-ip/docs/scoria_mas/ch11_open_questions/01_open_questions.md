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


# Open Questions and Known Gaps

This chapter collects what the book could not settle from the RTL, what the
RTL does that looks unintended, and what is stale beside the code. Each item
names the chapter that holds the detail. Nothing here was simulated unless
the item says so; every item is from reading the working tree of
2026-12-27, with the scheduler settings and the citations rechecked
against the tree of 2026-12-28. Paths are relative to `projects/components/mem-ctrl-ip/`.

## What this build does not do

| Item | State | Where |
|---|---|---|
| FR-FCFS pick core | cannot be built; `SCHED_KNOBS.fr_*` and `SCHED_FR_DIR` are latched and inert | "The scheduler plane as scoria builds it", "The CSR map" |
| Merge | none; the merge counters read 0 | "The Core" |
| Narrow transfers | not supported; `NARROW_EN` = 1 stops elaboration | "Overview" |
| R in global AR order | not kept; R interleaves across ids, AR order within an id | "Overview" |
| Performance-counter block | not built | "The Ocelus plane as scoria connects it" |
| Burst chop (BC4) | not built; `SCHED_FAIR_CFG.bc4_otf` only turns the streak cap off | "The scheduler plane as scoria builds it" |
| Board results | measured 2026-12-27 and 2026-12-28. On the first build 33 of 189 cells fell 2 percent or more against the 2026-12-06 pass. With every scheduler setting at pumice's value (2026-12-28) 105 cells are up and none is down. Still open: the read latency of four multi-generator column-major cells (475.3 and 589.0 cycles against 126.7 to 180.3), not root-caused; and read priority at reset lowers three `windows` mixed cells against the build without it | "Area, Timing and Board Results" |

: Table 20.1: What the single-plane build does not do

## Verification gaps

1. `dv/tests/fub` has three failing random-soak cells, in the tests of
   `mc_axi_burst_chopper` and `mc_wr_splitter`. scoria no longer builds
   either block. The failures are not root-caused.
2. No scoria suite builds `HAS_MON` = 1, the core's default `DFI_RATE` of 2,
   or a `HOST_AXI_DATA_WIDTH` different from DW.
3. No ZQ, write-leveling or LPDDR3 stimulus was found in `dv/tests/top`.
4. The effect of `SCHED_KNOBS.bank_dir_hold_idle` with the adaptive switch
   on was read from the code, not simulated.

## Settings that are wired and have no effect

5. `FR_FAST_CLASSIFY` = 1 and `DEMAND_PIPE` = 1 are passed to the scheduler
   plane (`research-ip/scoria-ddr3-lpddr3/rtl/top/scoria_core.sv:1184`,
   `:1166`) and change nothing on BANK_PICK. `RUNTIME_PICK_MODES` = 1
   (`:1174`) is the same. `CFG_FR_FAST_CLASSIFY` and
   `CFG_RUNTIME_PICK_MODES` differ from pumice's 0 and are marked "not yet
   aligned" in `scoria_sched_cfg.svh`.
6. `SCHED_POLICY.order_mode`, `prio_sub`, `row_sel`, `col_sel`,
   `access_pref`, `qos_en` and `SCHED_WR_WM.wr_high_wm`, `wr_low_wm` are
   wired through `scoria_top` and the core and are unread on BANK_PICK.
7. `CTRL.init_start`, the `CTRL.pwr_req_*` fields, `CTRL.soft_reset`,
   `PASR_*`, `TEMP_DERATE_RANK0` and `INIT_TUNING` are declared and not
   connected. `STATUS.init_error`, `power_state`, `pasr_active`,
   `init_step_dbg`, `version_match` and `STATUS_HISTORY` read 0.
8. `INIT_TIMING1.t_rp_wait` and `t_rfc_wait` reach the init sequencer and
   are never loaded there.
9. `ZQ_CFG.placement` and `overdue_max` do nothing: the training plane ties
   the ZQ controller's demand input to 0, so `ZQ_STATUS.zq_overdue` and the
   Ocelus ZQ-overdue event never fire.
10. `PHY_TIMING.refresh_burst` appears to have little effect on BANK_PICK:
    every use of the drain input in the pick core is ORed with the refresh
    request.
11. The decoded CL, CWL, BL and WR from the mode register are status only.
    Framing and latencies come from `DFI_PHASE` and `PHY_TIMING`; a mismatch
    with the `MRn` values is not detected.
12. `WR_B_AW_ORDER` is a parameter of `scoria_core` that the core does not
    read.

## RTL that looks unintended

Each of these is described, with its citations, in the chapter named.

13. **`DFI_RATE` 2 at CSR reset: closed 2026-12-28.** The DFI plane
    computes the active rate as a 1 shifted by `gear_i` in a field too
    narrow for the old reset `DFI_PHASE.gear_ratio` of 2 on a `DFI_RATE` 2
    build, so the write and read enables stayed 0 until software wrote the
    gear. `scoria_top` now drives `gear_i` from the build's `DFI_RATE` and
    the field is read-only. ("The DFI 3.1 plane")
14. **Run-time restart and the PHY.** The DFI crossing holds the init
    handshake in set-only flops, so a run-time restart does not handshake
    with the PHY again. ("The init sequencer and the mode register", "The
    DFI 3.1 plane")
15. **`t_init_wait` sets three windows** and, on a quiescing restart, is
    the only cover for the DFI plane's command latency, with no enforced
    floor. ("The init sequencer and the mode register", "The Core")
16. **`memtype` is read combinationally** by the init sequencer for RESET#
    and CKE. ("The init sequencer and the mode register")
17. **The LPDDR3 init branch** waits `t_dll_wait` where `t_zqinit_wait`
    is expected. ("The init sequencer and the mode register")
18. **`MR0` description.** The `.rdl` text says the reset value means write
    recovery 5; the mode-register module decodes the same bits as 6. ("The
    init sequencer and the mode register")
19. **Refresh.** `REF_CTRL.postpone_limit` is documented 0 to 8 and clamped
    to 6; a tick dropped at the backlog limit is silent;
    `pullin_idle_streak` 0 with `elastic_en` 1 makes the block always idle;
    `REF_STATS_POSTPONE` and `REF_STATS_PULLIN` are 32-bit registers over
    16-bit saturating counters; `REF_CTRL.mode` 2 on DDR3 is ignored with no
    indication. ("Refresh control")
20. **Write leveling.** The chip-select guard in the write-leveling
    interface fails for two or more chip selects (latent, scoria builds
    one); the leveling acknowledge is synchronized and never read; the reset
    `t_wlo` is shorter than the leveling round trip; leveling mode is
    reachable only through an init restart. ("The training plane")
21. **ZQCS** is issued only when the pick core's maintenance-safe condition
    holds, has no precharge path of its own and no bound; `t_zqcs` 0 may
    allow a second ZQCS. ("The training plane")
22. **Read-return FIFO depth.** In the same-clock build the DFI read FIFO is
    4 deep against up to 32 admitted read bursts; the argument that makes
    this safe was not found. ("The DFI 3.1 plane")
23. **CSR values on `dfi_clk`.** Some `aclk` CSR levels are read on
    `dfi_clk` without a synchronizer; `dfi_cke_o` and `dfi_reset_n_o` are
    `aclk` levels on the DFI bus. With `DFI_CDC_EN` 0, the board's setting,
    the two clocks are one. ("The DFI 3.1 plane")
24. **`w_sub_phase_stride`** truncates to 0 (`scoria_core.sv:563`);
    harmless while `N_SUBCMD` is 1. ("The DFI 3.1 plane")
25. **Rank 0 only.** The row image to the store, `w_quiesce_done` and the
    data-phase chip selects use rank 0 or constants. ("The Core")
26. **`r_cmd_infl` width** is a hand-written 6 bits, not derived from the
    scheduler plane's command FIFO depth. ("The Core")
27. **Dead logic** in the training shell and one synchronizer in the
    scheduler plane whose output is unread in this build. ("The training
    plane")

## Things scoria cannot set

28. `scoria_top` does not expose `REC_MAX_BURSTS` or `REC_FAIR_AGE`.
29. Closed by memory-controllers MC-063. The adaptive read / write switch
    is now on `SCHED_DIR_ADAPT` and `SCHED_DIR_STARVE`, and the fast re-arm
    span select on `SCHED_POLICY.fast_rearm_span`; the resets are the
    former constants. (It was: no CSR field for either.)
30. `ID.n_phases` and `ID.memtype` are constants in the `.rdl`.
31. The init step cannot be observed: `init_busy_o` is open, the Ocelus
    init-state input is 0 and `STATUS.init_step_dbg` reads 0.

## Found on 2026-12-28

33. **Read priority after reset.** Closed by memory-controllers MC-063.
    The knob latch now resets its read-priority enable `r_rp_en` from the
    plane parameter `RD_PRIO_EN` (`CFG_RD_PRIO_EN`, 1 on scoria), the same
    value `SCHED_POLICY.dir_mode` resets to. (It was: the register, then
    `SCHED_KNOBS.bank_rd_prio`, reset to 1 and `r_rp_en` to 0, so read
    priority was off for the first 512 quiet cycles.) ("The scheduler
    plane as scoria builds it")
34. `CFG_DEMAND_PIPE` is 1 in the settings file, as on pumice, and is one
    of the two settings of item 5 that change nothing on BANK_PICK.

## Open after memory-controllers MC-063 (2026-12-28)

35. The MC-063 tree has one board result: scoria on the Genesys2 at 100 MHz, old `sku100align`, new `sku100mc063`, both from uncommitted trees: 189 cells, 0 mismatches; mean total bandwidth 3,569.9 to 3,569.4 MB/s; 0 cells moved 2 percent or more; routed LUT 67,161 to 67,669, FF 51,008 to 51,112, worst setup slack +0.595 to +0.731 ns (the convergence chapter of the common-ip MAS, "What was built and measured").
    Three things differ at
    reset from the build before it (`sku100align`):
    `SCHED_POLICY.dual_issue` resets to 1 (0 before; the row lane still
    needs a row phase clear of the column phases, and the phases reset
    equal), `PAGE_TIMEOUT_CFG.tr_init` resets to 0 (2 before), and read
    priority is on from reset rather than from the first quiet point.
    ("CSR map")
36. Seven registers moved (Table 17.7). Host software or a bitstream script
    that addresses `WRLVL_STATUS0`, `WRLVL_STATUS1`, `ZQ_OBS_INTERVAL`,
    `STALL_ZQ`, `REF_STATS_POSTPONE`, `REF_STATS_PULLIN` or the old
    `SCHED_BANK_DIR` by offset reads a hole. This book did not check the
    Genesys2 host programs for offsets. ("CSR map")
37. `SCHED_DIR_ADAPT` and `SCHED_DIR_STARVE` reach the pick core without
    the knob latch. A write while traffic runs was not simulated. ("The
    scheduler plane as scoria builds it")

## Event names that changed meaning

32. `ev_ring_full` reports "no free return FIFO entry"; `ev_aw_ragged`
    reports "an AW was answered SLVERR". ("The Ocelus plane as scoria
    connects it")

## Stale comments and documents

These describe the controller before the single-plane build, or another
controller. None changes behaviour.

- `scoria_top_geared.sv:25-29`, `:97`, `:243`; the header of
  `rtl/filelists/top/scoria_top_geared.f` names another controller's top.
- `projects/fpga-systems/Genesys2/mem-ctrl-ip/scoria/rtl/scoria_char_macro.sv:12-15`,
  `:23-24`, and that area's `README.md`.
- scoria's `README.md` and `PRD.md`, and the older specification under
  `research-ip/scoria-ddr3-lpddr3/docs/`.
- The headers of `mc_xddr3_init_sequencer.sv`, `mc_xddr3_mode_register.sv`,
  `mc_xddr3_refresh_ctrl.sv`, `mc_xddr3_zq_ctrl.sv`, `mc_xddr3_wrlvl_ifc.sv`,
  `mc_xddr3_training_plane.sv`, `mc_dfi_3p1_plane.sv`, `mc_dfi_cdc.sv`,
  `mc_dfi_3p1_cmd_path.sv`, `mc_xddr3_dfi_cmd_formatter.sv` and
  `mc_dfi_rd_aligner.sv`; the lines are listed at the end of the init,
  refresh, training and DFI chapters.
- `scoria_csr.rdl:246-252`, `:284-299`, `:563` (text from an earlier PHY and
  an earlier module name).
- Two sentences in the shared axi4-plane and store chapters still describe
  scoria's move onto those modules as future work, and the shared chapters'
  per-controller tables do not list scoria.
- `dv/tests/fub/test_scoria_axi_burst_chopper.py` and
  `test_scoria_wr_splitter.py` test blocks scoria no longer builds.
