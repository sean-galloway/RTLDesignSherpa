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

This chapter collects every open item of the book. The first is an open
ruling for the Micro Architect. The rest are gaps and oddities read from
the RTL; each names the lines that show it.

In this chapter, `A/` stands for `research-ip/andesite-ddr4-lpddr4/`.

## 1. Open ruling: bank-group timing on the record configuration

**The question.** With the record store (`REC_STORE` 1) the pick core is
BANK_PICK, which has one tCCD and one tRRD and no bank group. DDR4 has two
of each: a longer one inside a bank group and a shorter one across groups.
What should andesite do?

**What the RTL does today** (`A/rtl/macro/andesite_scheduler_plane.sv:346-361`):

- The pick core's column spacing is the larger of `t_ccd_i` and
  `t_ccd_l_i` (`:352`). `t_ccd_i` here has already been raised to
  `BURST_WORDS` by `andesite_core` if it was smaller
  (`A/rtl/top/andesite_core.sv:364-365`).
- The pick core's ACT spacing is the larger of `t_rrd_i` and `t_rrd_l_i`
  (`:353`).
- `t_ccd_s_i` and `t_rrd_s_i` take part in neither compare. The common
  core still builds per-group windows from all four values, and the
  BANK_PICK branch does not read them
  (`common-ip/rtl/macro/mc_scheduler_plane.sv:1667-1672`).
- The bank group driven to the pins is the upper two bits of the 3-bit
  bank (`:355`).

**The effect.** Every pair of column commands and every pair of ACTs is
spaced at the same-group value, including pairs in different groups. No
DRAM timing is violated. The shorter different-group spacing is never
used.

**What needs a ruling.**

1. Is "the long value for every pair" the intended behaviour of the record
   configuration, or should the pick core apply the two spacings by group?
2. Which bits are the bank group? Today the address map carves a 2-bit
   bank-group field and drops it (item 2), and the adapter then reuses two
   of the three bank bits as the group.
3. Until the ruling: no test covers the bank-group pin or the two spacing
   values (the configuration and verification chapter, "What is not
   covered").

## 2. The address map's bank-group field is dropped

`mc_axi4_plane` is built with `HAS_BG` 1 and `BG_WIDTH` 2
(`andesite_core.sv:479-480`). `mc_addr_mapper` then takes a 2-bit
bank-group field from the address, above the bank field
(`common-ip/rtl/fub/mc_addr_mapper.sv:22-27`, `:135`, `:171`). Both intakes
leave the mapper's `bg_o` open (`mc_rec_wr_intake.sv:347`,
`mc_rec_rd_intake.sv:345`). Two host addresses that differ only in those
two bits reach the same rank, bank, row and column: they alias. The top
testbench's decode skips the same field
(`A/dv/tbclasses/andesite_core_tb.py:327-335`), so no test sees it.

## 3. LPDDR4 paths cannot run in the integrated core

- The init sequencer goes to `ST_ERROR` for any memory type other than
  DDR4 (`A/rtl/fub/andesite_init_sequencer.sv:150-153`), and refresh, ZQ
  and the scheduler wait for `init_done`.
- The MPC opcode of a training command is discarded: the common core's
  `cmd_extra_o` goes to the plane's unused list
  (`andesite_scheduler_plane.sv:793`, `:841`) and the command word has no
  field for it (`andesite_core.sv:415`).
- The formatter has no encoding for `OP_MPC` or `OP_REFPB` and raises
  every chip select for a non-DDR4 memory type
  (`A/rtl/fub/andesite_dfi_cmd_formatter.sv:103-113`).
- Per-bank refresh is enabled on `MEMTYPE_LPDDR3`, a type this controller
  does not serve (`andesite_scheduler_plane.sv:289`).

So the ZQ MPC child, the CA and write-DQ training interface and the
refresh bank rotor are present and unreachable in a working configuration.

## 4. The DDR4 command encoding for MRS and REF

The formatter drives `act_n` low for `OP_MRS` and for `OP_REF`
(`andesite_dfi_cmd_formatter.sv:85-95`). In DDR4, `ACT_n` low selects
ACTIVATE and turns the RAS, CAS and WE pins into address bits; MRS and
REF are encoded with `ACT_n` high. This reading is from the JEDEC
standard, which is not in the repository; the source comment says the
table of the older andesite specification is the contract. The top suite
passes with the encoding as it is, which says the testbench's DRAM model
decodes the same way. It needs a check against the standard.

## 5. Clock-domain crossings

- `dfi_cke_o` is an `aclk` signal captured by one `dfi_clk` flop
  (`common-ip/rtl/macro/mc_dfi_4p0_plane.sv:373-379`).
- `dfi_reset_n_o` is an `aclk` flop driven to the pin
  (`andesite_core.sv:427`).
- `mpr_pattern_i`, `ca_sample_i` and `wdq_sample_i` enter `aclk` logic
  without a synchronizer
  (`A/rtl/macro/andesite_training_plane.sv:244`, `:275-276`).
- `dfi_init_complete_i` is synchronized and then unused
  (`mc_dfi_4p0_plane.sv:382-383`): the init sequencer does not wait for
  the PHY.

## 6. Training

- Write leveling is entered by MR1 bit 7 of the image the init sequencer
  writes, and by nothing else (`andesite_core.sv:787`, `:913`). The plane
  stays in `ST_WRLVL`, and no other training flow can start, until the
  image is rewritten with the bit clear, which takes a re-run of init.
- The write-leveling interface does not read the PHY's acknowledge
  (`A/rtl/fub/andesite_wrlvl_ifc.sv:49`).
- Read leveling that times out in `ST_HANDSHAKE` goes to `ST_REPORT`
  without the MPR exit command (`A/rtl/fub/andesite_rdlvl_ifc.sv`,
  `ST_HANDSHAKE`): the DRAM is left in MPR mode.
- The timeout status of read leveling and of CA training is sticky: once
  set, `ST_REPORT` never sets "converged" again and the results counter
  stops.
- `ST_MPC_EXIT` of `andesite_ca_train_ifc` is never entered.
- Every result and counter output of the training plane is open at the
  core (`andesite_core.sv:959-979`).
- The read-leveling MRS writes MR3 on the DRAM and does not update the
  mode register's image of MR3.

## 7. Mode register and init

- Four bit positions of `andesite_mode_register` are placeholders
  (`A/rtl/fub/andesite_mode_register.sv:82-93`).
- The fine-granularity refresh factor is taken from the port
  `fgr_factor_i`, not from the MR3 image; the two can disagree.
- The tINIT3 wait is driven from `t_rp_wait_i`
  (`andesite_scheduler_plane.sv:378`). `t_rfc_wait_i` is a port of the
  core that andesite's init does not use.
- Gear-down and CA parity are tied off
  (`andesite_scheduler_plane.sv:375-376`, `:392-395`); the parity recovery
  machine cannot leave idle.
- The mode register's write address takes the MR number from a signal
  declared `BKW` bits wide (`:417`); with fewer than 8 banks the MR number
  would be truncated.

## 8. Page policy and the checker

- The close decisions of `andesite_page_policy` are wired to inputs the
  common core does not read with `HAS_PAGE_POLICY` 1 (the scheduler plane
  chapter). Either the block's decisions or the common policy is surplus.
- The command-history checker's four bank-group windows are not passed, and
  `andesite_core` passes only three of the other windows (tRFC, tRTW,
  tWTR).
- The streak cap's enable and cap have no andesite register. The enable
  runs at the common core's port default (on under the record lock); the
  cap is `CFG_FAIR_CAP`, 32 columns, from the settings file
  (`andesite_scheduler_plane.sv:629`).

## 9. Scheduler settings: pumice's values, unmeasured on DDR4

- On 2026-12-28 every value of
  `A/rtl/includes/andesite_sched_cfg.svh` was set to pumice's, the
  reference of the research class: `NUM_ENTRIES` 8 to 16, the read-priority
  register on (starvation bound 512 cycles, hold cap 128 columns), the
  adaptive read / write switch on (thresholds 0, 4, 32, 128), `DEMAND_PIPE`
  and `PP_OPEN_DRAIN_ARM` 0 to 1, the fast read release and its span re-arm
  0 to 1, and `fair_cap_i` driven with 32 (the scheduler plane chapter,
  Table 9.8).
- These values were tuned on pumice, a DDR2 controller. There is no DDR4
  model and no DDR4 board, so none of them has a throughput or latency
  figure on andesite. The evidence is simulation only, from clean on the
  final RTL of 2026-12-28: top 6 passed, macro 18 passed, lint 0 errors.
- One value is declared drift: `CFG_DUAL_ISSUE` is 0 (pumice 1) because
  `mc_dfi_4p0_plane` has no row lane. Whether the DFI 4.0 plane should gain
  a row lane is open.
- None of the settings has an andesite register; all are build constants
  (there is no CSR block, section 10).

## 10. Structure

- No CSR block and no wrapper above `andesite_core` (the registers
  chapter).
- The event, debug and busy outputs of the axi4-plane, the store and the
  scheduler plane are open (`andesite_core.sv:574-578`, `:695-697`,
  `:902`).
- The row image given to the store is rank 0 only (`:662-663`).
- The DFI command pins are single-phase with `DFI_RATE` 2.
- Six blocks in `rtl/fub/` are not instantiated (the DFI 4.0 plane
  chapter).
- `andesite_core.sv:366-380` computes four nets that nothing reads.

## 11. Stale comments and paths

- `andesite_core.sv:40` cites `docs/uarch/ANDESITE_DFI_PLANE_UARCH.md`;
  no file of that name exists. The header of `mc_dfi_4p0_plane.sv` cites
  `docs/uarch/PUMICE_DFI_PLANE_UARCH.md` (`:33`), which exists only under
  the pumice component (`research-ip/pumice-ddr2-lpddr2/docs/uarch/`).
- `A/rtl/includes/andesite_pkg.sv` mentions `andesite_top.sv`; the top is
  `andesite_core.sv`.
- Several andesite fub headers cite chapters of the older specification
  under `A/docs/andesite_mas/`.
- `A/rtl/filelists/top/andesite_core.f` compiles `andesite_addr_mapper.sv`
  under the comment "# pumice fubs".
- The parameter `BL_PUMICE` and the net `w_bl_pumice` in `andesite_core`
  keep the name of the controller the file was ported from.
- `A/PRD.md` is a stub.

## 12. Verification

- The macro scheduler test runs `REC_STORE` 0; the record configuration is
  exercised only by the six top cells.
- The fub suite was not run for this book; several of its files are named
  after blocks andesite no longer builds.
- No test covers the bank-group pin.
