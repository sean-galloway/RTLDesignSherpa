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

This chapter collects every open item of the book. The first is an open ruling for the Micro Architect (the ODT placement in
section 3 was ruled 2026-12-30; its CDC form stays open). The rest are gaps and oddities read from the
RTL; each names the lines that show it or the tracker id. Tracker items are
under `vault/tracking/projects/components/mem-ctrl-ip/memory-controllers/`
(`bug/`, `issue/`, `task/`).

In this chapter, `A/` stands for `research-ip/andesite-ddr4-lpddr4/` and `C/`
for `common-ip/`.

## 1. Ruled: bank-group timing under BANK_PICK (ISSUE-030, closed 2026-12-31)

**The question.** andesite's pick core is BANK_PICK, which has one tCCD and
one tRRD and no bank group. DDR4 has two of each: a longer one inside a
bank group and a shorter one across groups. What should andesite do?

**What the RTL does today.** The bank-group stand-in is in the common plane
(`C/rtl/macro/mc_scheduler_plane.sv:1029`), built for BANK_PICK with more
than one bank group.

- The column spacing the plane enforces is the larger of `t_ccd_i` and
  `t_ccd_l_i` (`:1031`); `t_ccd_i` has already been raised to `BURST_WORDS`
  by `andesite_core` if it was smaller (`A/rtl/top/andesite_core.sv:461-462`).
- The ACT spacing is the larger of `t_rrd_i` and `t_rrd_l_i` (`:1032`).
- `t_ccd_s_i` and `t_rrd_s_i` take part in neither compare, and the
  BANK_PICK branch does not read the per-group windows (`:1725-1730`).
- The bank group driven to the pins is the upper two bits of the flat bank,
  which since BUG-026 are the real group bits
  (`g_bg_standin`, `:2006-2011`).

**The effect.** Every pair of column commands and every pair of ACTs is
spaced at the same-group value, including pairs in different groups. No DRAM
timing is violated; the shorter different-group spacing is never used.

**The ruling (Micro Architect, 2026-12-31).** The DDR3 and DDR4 controllers
follow the DDR2 usage of the scheduler, so andesite schedules as pumice does:
flat banks, one tCCD and one tRRD, no bank-group view. The long value for
every pair is the intended behaviour, for andesite and diorite. Test cover: the `bg` checker
checks `cmd_bg_o` against the bank, with tCCD_L and tRRD_L one above the
plain values; `dfi_bg_o` at the pins is covered only by the BUG-026 alias
cell.

## 2. The DDR4 DFI plane (MC-066, active; step 1 done)

`mc_dfi_4p0_plane` is behind the 3.1 plane. In the working tree of
2026-12-29:

- **No row lane**: one command per DFI cycle on one pin vector.
  `CFG_DUAL_ISSUE` is 0 and `SCHED_POLICY.dual_issue` is stored and has no
  effect.
- **It discards** the PHY's init-complete (`C/rtl/macro/mc_dfi_4p0_plane.sv:179`,
  `:251`, `:417`), the lost-beat indication and the read-busy indication.
  The init sequencer therefore starts out of reset and does not wait for the
  PHY.
- **`rd_phase` and `wr_phase` are unused** (`:417-418`);
  `DFI_PHASE.rd_phase`, `wr_phase` and `bl` have no effect on DDR4.

Step 1 (the formatter into common-ip) is done; the later steps are open in
the tracker.

## 3. The static ODT window: placement done 2026-12-30, CDC form open

BUG-031 is closed (section 13): `andesite_core` drives `dfi_odt_o`. Two
questions remain.

- **Moving the window into the shared plane: DONE 2026-12-30 (ruling by the
  Micro Architect).** The window was built beside `mc_dfi_4p0_plane` in
  `andesite_core`, a copy of diorite's. It is now in the plane
  (`C/rtl/macro/mc_dfi_4p0_plane.sv:389-415`), so both DDR4 controllers take
  it from one block; the cores only wire `odt_static_i` and `dfi_odt_o`
  (`A/rtl/top/andesite_core.sv:1172`, `:1197`). Behaviour is unchanged. The
  plane test `common-ip/dv/tests/macro/test_mc_dfi_4p0_plane.py` has 8
  cells.
- **The CDC form.** `w_odt_on_src = odt_static_i & init_done_o` is a
  combinational AND of two `aclk` flops, and it feeds the three-flop
  synchronizer `u_odt_sync` directly (`C/rtl/macro/mc_dfi_4p0_plane.sv:399-406`);
  both controllers share this form.
  Registering the AND on `aclk` first would hand the synchronizer a glitch-free
  single-flop source. Not changed; no CDC tool was run.
- It is a static window, high from init done whatever the command, not a
  per-command policy. `andesite_odt_ctrl.sv` is still not instantiated, and
  the mode registers keep the RTT fields off (BUG-029).

## 4. `INIT_TIMING1.t_rfc_wait` is dead (open)

With BUG-032 closed, `INIT_TIMING1.t_rfc_wait` is the one init-wait field left
that reaches no live logic: it goes to the shared `mc_scheduler_plane`'s
DDR2 init, which andesite does not build (`HAS_INIT_SEQUENCER` 0;
`A/rtl/macro/andesite_scheduler_plane.sv:772`). diorite makes the field a
hole. andesite keeps it as a stored, read-back register; whether to make it a
hole too is not decided.

## 5. LPDDR4 does not initialise

- The init sequencer goes to `ST_ERROR` for any memory type other than DDR4
  (`C/rtl/fub/mc_xddr4_init_sequencer.sv:154-157`), and refresh, ZQ and the
  scheduler wait for `init_done`. The top cell `lpddr4_memtype_is_an_init_error`
  checks this.
- The MPC opcode of a training command is discarded: the common core's
  `cmd_extra_o` goes to the plane's unused list
  (`andesite_scheduler_plane.sv:863`, `:911`); the command word the plane
  hands the DFI plane has no field for it.
- The formatter has no encoding for `OP_MPC` or `OP_REFPB`: they deselect
  the bus, and every chip select is high for a non-DDR4 memory type
  (`C/rtl/fub/mc_xddr4_dfi_cmd_formatter.sv:169-182`).
- Per-bank refresh is enabled on `MEMTYPE_LPDDR3`, a type this controller
  does not serve (`andesite_scheduler_plane.sv:322`).

So the ZQ MPC child, the CA and write-DQ training interface and the refresh
bank rotor are present and unreachable in a working configuration.

## 6. Clock-domain crossings (ISSUE-035, ISSUE-036, open)

- ISSUE-035: signals cross from `aclk` to `dfi_clk` without a synchronizer
  or a constraint: `dfi_cke_o` is an `aclk` value captured by one `dfi_clk`
  flop (`C/rtl/macro/mc_dfi_4p0_plane.sv:379-385`); `dfi_reset_n_o` is an
  `aclk` flop driven to the pin (`andesite_core.sv:524`); quasi-static
  controls (parity enable, memory type, gear, the PHY delay fields) are read
  raw in `dfi_clk`. With one MMCM and phase-aligned clocks these are
  synchronous paths; as two unrelated clocks they are not. No CDC tool was
  run.
- ISSUE-036: `mc_xddr4_training_plane` feeds a combinational case-mux into
  `cdc_synchronizer`.
- `mpr_pattern_i`, `ca_sample_i` and `wdq_sample_i` enter `aclk` logic
  without a synchronizer (`andesite_core.sv:301`, `:324-325`, `:1089-1091`).
- `dfi_init_complete_i` is synchronized and then unused: the init sequencer
  does not wait for the PHY (item 2).

## 7. Training

The blocks are common-ip modules (the shared chapter has them); what a
reader of this book needs, read from the source of 2026-12-29:

- Write leveling is entered by MR1 bit 7 of the image the init sequencer
  writes, and by nothing else (`andesite_core.sv:926`, `:1052`). The plane
  stays in write leveling, and no other training flow can start, until the
  image is rewritten with the bit clear, which takes a re-run of init.
- The write-leveling interface does not read the PHY's acknowledge
  (`dfi_phylvl_ack_cs_n_i` is a port with no reader), and `t_wloe_i` is marked
  unused (`C/rtl/fub/mc_xddr4_wrlvl_ifc.sv:48`, `:52`).
- BUG-033 is closed (`cmd_req_o` after a CA-training timeout). The CA interface's status became last-result on 2026-12-30 (cleared when a sweep starts; ruling by the Micro Architect). The read-leveling interface still keeps a sticky timed-out status; that stays open.
- `ST_MPC_EXIT` of the CA training interface is declared and never entered
  (`C/rtl/fub/mc_xddr4_ca_train_ifc.sv:80`).
- No test starts a training flow in the integrated core, and no PHY has
  answered one.

## 8. Mode register and init

- Four bit positions of `mc_xddr4_mode_register` are placeholders to be
  confirmed (`C/rtl/fub/mc_xddr4_mode_register.sv:21-23`, `:92-93`): the
  read-DBI bit, the write-DBI bit, the MPR page field and the LPDDR4 ODT
  image number. DBI is not supported, so the first two never reach a device.
- CA parity is tied off (`csr_parity_en` 0, `andesite_scheduler_plane.sv:407`);
  the parity recovery machine cannot leave idle. Gear-down entry is an output
  of the mode register (`:441`); no register enables it in this top.
- The mode-register resets are a simulation design point: DDR4-1600, 200 MHz
  controller clock (MR0 0x0210, MR1 0x0001, MR2 0, MR3 0, MR4 0, MR5 0x0400,
  MR6 0x0400). No device has seen them; the timing resets of the register
  map are the same point.
- DBI is not supported (BUG-028, closed as a restriction): the init masks
  MR5 bits 12:11 and the plane's DBI enables are tied 0.

## 9. Page policy and the checker

- The close decisions of `andesite_page_policy` are wired to inputs the
  common core does not read with `HAS_PAGE_POLICY` 1 (the scheduler plane
  chapter). Either the block's decisions or the common policy is surplus.
- The command-history checker's four bank-group windows are not passed, and
  `andesite_core` passes only three of the other windows (tRFC, tRTW,
  tWTR).
- ISSUE-038 (diorite, open): ZQCS is starved under open-page paging on
  diorite's top suite; andesite was not checked. andesite builds the same
  `mc_xddr4_zq_ctrl` and the same default open-page policy, so the shape is
  a question for andesite too; no test holds a ZQCS rate under open-page
  paging, and the core testbench keeps ZQ off.

## 10. Scheduler settings: pumice's values, unmeasured on DDR4

- Every value of `A/rtl/includes/andesite_sched_cfg.svh` is pumice's, the
  reference of the research class, with the one declared drift
  `CFG_DUAL_ISSUE` 0.
- These values were tuned on pumice, a DDR2 controller. There is no DDR4
  model and no DDR4 board, so none of them has a throughput or latency figure
  on andesite. The evidence is simulation only (the configuration chapter).
- The per-entry core's 16 settings are bound on a core andesite cannot build
  any more (the `REC_STORE` branch is gone). Whether those lines should stay
  in andesite's file is a family question: every controller's file carries the
  same 57 names.

## 11. Structure and verification

- ISSUE-037 (open): andesite's fub suite has 15 standing failures
  (`test_andesite_bank_timer` 9, `burst_chopper` 2, `wr_splitter` 1,
  `cmd_arbiter` 3): test collateral left behind by RTL that moved, plus three
  not diagnosed.
- ISSUE-041 (open, andesite note): `andesite_top_geared` has been linted at
  three widths and never simulated.
- No test drives `andesite_scheduler_plane` on its own; the 10 archived
  cells are not ported (configuration chapter, Table 13.5).
- The event, debug and busy outputs of the axi4-plane, the store and the
  scheduler plane are open (see the core chapter, open outputs).
- Six blocks in `rtl/fub/` are not instantiated (the DFI 4.0 plane chapter).
- `andesite_core.sv:463-477` computes four nets that nothing reads.
- `andesite_top` does not expose `REC_MAX_BURSTS` or `REC_FAIR_AGE`; whether a
  build should be able to set them is not recorded.
- The register block and the core leave reset through separate synchronizers;
  no test or proof checks that they release on the same `aclk` edge.
- Not run: the FULL level, formal proofs, synthesis, timing and any board
  (the configuration and area chapters).

## 12. Stale comments, paths and generated files

- **The generated kmap table and its generator (fixed 2026-12-30).**
  `A/docs/kmaps/gen_andesite_kmaps.py` now models the corrected encoding
  (MRS 1000, REF 1001, ACT_n low with the row on the other three pins, idle
  deselect), cites `common-ip/rtl/fub/mc_xddr4_dfi_cmd_formatter.sv`, and
  fails if that formatter's case block disagrees with its model. The
  workbook and the six generated pages were regenerated. No test reads the
  generated table; `test_andesite_init_slice.py` carries its own pin map,
  which already matches.
- `A/regs/andesite_csr.rdl:56-58` says the mode-register images reset to 0;
  they reset to the set of item 8.
- `andesite_top_geared.sv:19-21` says the core requires one AXI burst per
  DRAM burst and that the converter produces that geometry: that describes the
  controller before the single axi4-plane, which splits bursts itself.
- `andesite_core.sv:60` cites `docs/uarch/ANDESITE_DFI_PLANE_UARCH.md`; no
  file of that name exists. The header of `mc_dfi_4p0_plane.sv` cites
  `docs/uarch/PUMICE_DFI_PLANE_UARCH.md`, which exists only under the pumice
  component.
- `C/rtl/fub/mc_xddr4_dfi_cmd_formatter.sv:13-16` cites
  `andesite_mas/ch02_blocks/01_cmd_formatter.md` of the older specification.
- `A/rtl/includes/andesite_pkg.sv` carries a 2026-10-10 migration note in its
  header; it was not re-read against the tops as built.
- Several andesite fub headers cite chapters of the older specification under
  `A/docs/andesite_mas/`.
- `A/rtl/filelists/top/andesite_core.f` compiles `andesite_addr_mapper.sv`
  under the comment "# pumice fubs".
- The parameter `BL_PUMICE` and the net `w_bl_pumice` keep the name of the
  controller the file was ported from. `A/PRD.md` is a stub.

## 13. Closed since the previous revision of this book

Listed so that a reader of the old text knows what was dropped:

| Item | Closed by |
|---|---|
| The DDR4 command encoding for MRS and REF (`ACT_n` low) | BUG-024, the audit confirmed it against JESD79-4; fixed in `mc_xddr4_dfi_cmd_formatter`; MRS is 1000 and REF 1001 |
| ACT without row bits A16 to A14; NOP idle | BUG-025 |
| The address map's dropped bank-group field; 8 banks with 4 groups | BUG-026: 16 flat banks, `HAS_BG` 0, `g_bad_geo` |
| MR5 reset 0 (data mask off) | BUG-027 |
| MR0, MR1, MR6 resets out of range; DBI switchable | BUG-028, BUG-029 |
| `cmd_req_o` high after a CA-training MPC timeout | BUG-033 |
| The mode register's write address truncated to `BKW` bits | the write address is `{3'b000, idx}` (`andesite_scheduler_plane.sv:449`) |
| "There is no CSR block and no wrapper above `andesite_core`" | `andesite_csr`, `andesite_top`, `andesite_top_geared` (2026-12-29) |
| BUG-031: no ODT output | 2026-12-30: `andesite_core` takes `odt_static_i` (`:347`) and drives `dfi_odt_o[NUM_RANKS-1:0]` (`:400`), built beside the DFI plane as diorite's, and since 2026-12-30 inside `mc_dfi_4p0_plane` (`w_odt_on_src = odt_static_i & init_done_i`, a three-flop `u_odt_sync` into `dfi_clk`, `{NUM_RANKS{w_odt_on}}`; `C/rtl/macro/mc_dfi_4p0_plane.sv:399-415`; the core wires it at `:1172`, `:1197`); `andesite_top` drives it from `PHY_TIMING.odt_static` (`:614`, reset 1) and exports the pin (`:148`, `:679`); `andesite_top_geared` passes it (`:153`, `:464`). Cells `odt_static_follows_init_done` (core) and `odt_static_from_phy_timing` (top); the placement is ruled and done (section 3); the CDC form stays open |
| BUG-032: tINIT3 from an 8-bit field | 2026-12-30: `TINIT_W` 17 and `w_tinit3 = {t_init_wait_i, 1'b0}` (`andesite_scheduler_plane.sv:312-314`), `TINIT_WIDTH(TINIT_W)` (`:406`), `tinit3_csr (w_tinit3)` (`:417`): tINIT3 is 2 x `INIT_TIMING0.t_init_wait`, reset 50000 gives 100000 cycles, 500 us at 200 MHz, as diorite. `t_rp_wait_i` is removed from plane, core and top; the shared plane's is tied `8'd0` (`:771`); `INIT_TIMING1.t_rp_wait` is a hole (`RSVD_15_8`) and the register resets to 0x00100004. Cell `tinit3_is_twice_t_init_wait` (t_init_wait 200: gap 400 > 255); the top init cell now waits 152000 cycles |
| Training result and counter outputs left open at the core | the 22 status outputs are connected and carried by registers |
