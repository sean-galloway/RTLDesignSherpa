# Correctness audit result

The audit covered the current and legacy MAS/HAS documentation, 277 architecture diagram pairs, active RTL and generated CSR collateral, all controller/common DV trees, Ramulator2 collateral, `formal/mc_common`, and the linked board simulations.

**Audit cutoff:** HEAD `bf9c051ca`, plus the uncommitted MC-066 DFI 4.0 proposal document. That proposal explicitly says “Proposed, not built” and changes no RTL.

The main conclusion is:

- **Pumice, granite, scoria, and gabbro have substantial passing simulation and board evidence for their shipping DDR2/DDR3 configurations.**
- **Andesite is not functionally correct for a real DDR4 device in its current form. Its green top-level simulations reproduce some of the RTL’s mistakes.**
- Several non-default LPDDR2/LPDDR3 and runtime-restart paths also have confirmed defects.
- Formal and regression infrastructure has important false-confidence gaps.

## Confirmed RTL and design defects

### 1. Critical: Andesite’s DDR4 command encoding is wrong

`research-ip/andesite-ddr4-lpddr4/rtl/fub/andesite_dfi_cmd_formatter.sv:72-95`

- `OP_MRS` and `OP_REF` drive `ACT_n=0`. DDR4 requires `ACT_n=1` for both; low `ACT_n` denotes ACTIVATE.
- `OP_ACT` leaves `RAS_n/CAS_n/WE_n` at `111`. During ACT these pins carry row bits A16:A14, so they must be driven from `row_i[16:14]`. Configurations with more than 14 row bits can activate the wrong row.
- The MAS citation table and generated kmap repeat the incorrect encodings.

The validation mirrors the RTL instead of checking the standard:

- `dv/tests/fub/test_andesite_dfi_cmd_formatter.py:47-57` expects the incorrect values.
- `dv/tbclasses/andesite_core_tb.py:84-93` decodes MRS and REF only when `ACT_n=0`.
- No test uses ACT with nonzero A16:A14.

The MRS/REF concern was already listed in `docs/andesite_mas/ch11_open_questions/01_open_questions.md:110-119`; the missing A16:A14 drive is an additional finding. The expected encoding is also shown against JESD79-4D in [this DDR4 command table](https://github.com/AngeloJacobo/UberDDR4/blob/master/rtl/ddr4_controller.v#L219-L226).

### 2. Critical: Andesite drops the mapped bank group, causing address aliases

The mapper computes a bank-group field, but both record intakes leave it unconnected:

- `common-ip/rtl/fub/mc_rec_wr_intake.sv:347`
- `common-ip/rtl/fub/mc_rec_rd_intake.sv:345`

The record types have no BG field. Two host addresses differing only in the mapped BG bits therefore produce the same rank/bank/row/column record.

The scheduler subsequently reconstructs BG from the bank index at `common-ip/rtl/macro/mc_scheduler_plane.sv:2006-2010`, duplicating bank bits onto `dfi_bg` instead of preserving the address-mapped group.

The top-level memory model also discards BG in `andesite_core_tb.py:327-335`, hiding the aliases. This is a documented open question, but it is a confirmed functional defect for DDR4 addressing.

### 3. Andesite’s integrated LPDDR4 path is not operational

This is documented breadth rather than a newly discovered regression:

- Initialization rejects non-DDR4 types in `andesite_init_sequencer.sv:150-153`.
- The formatter has no LPDDR4 CA-bus encoder and deselects the DDR4 pins for other memory types.
- MPC/training opcodes do not reach a functioning LPDDR4 command path.
- No integrated LPDDR4 PHY or memory model validates it.

Andesite’s passing tests therefore support a limited DDR4 simulation model, not DDR4/LPDDR4 product correctness.

### 4. Gabbro runtime restart retains the command-release race

`perf-efficient-ip/gabbro-ddr3-lpddr3/rtl/top/gabbro_core.sv:840-850`

`w_quiesce_done` considers open banks and read/write inflight counters, but not commands still between the pick and DFI. Scoria’s fixed implementation adds `r_cmd_infl` at `scoria_core.sv:972-979`.

Consequently, gabbro can declare quiesce while a closing PRE remains in the release line, allowing RESET# to fall before that command reaches the PHY. This affects runtime restart and matches the known BUG-022 concern.

Gabbro also increments `r_rd_infl` on `w_rd_issue_v` without `w_rd_issue_rdy`. I am leaving that part as an **unresolved reachability risk**: the ring’s structural sizing makes a valid/ready stall unlikely, and I did not prove a reachable miscount.

### 5. Granite’s LPDDR2 training demand is permanently zero

In the supported FIFO-store configuration:

- `granite_core.sv:701-708` ties the scheduler valid vectors to zero.
- `granite_core.sv:1041` derives training `demand_i` exclusively from those vectors.

Thus ZQ deferral, ZQCL escalation, and overdue reporting cannot respond to queued work. The available per-bank head-record valid signals are the appropriate demand source. This affects granite’s LPDDR2 configuration, not its shipping DDR2 mode.

### 6. LPDDR3 initialization uses the wrong post-ZQ wait

`common-ip/rtl/fub/mc_xddr3_init_sequencer.sv:378`

The LPDDR3 `S_L_ZQ` state loads `W_DLL`, although LPDDR3 has no DLL and the module provides `W_ZQINIT`. The DDR3 path correctly takes `max(W_DLL, W_ZQINIT)` at lines 359-364. This can shorten LPDDR3 initialization when the programmed waits differ.

### 7. Additional confirmed configuration-specific issues

- **DDR3 ZQ placement disabled:** `mc_xddr3_training_plane.sv:106` ties ZQ `demand_i` to zero, making defer-under-load unreachable. This is known as BUG-008.
- **DDR3 on-the-fly burst-length mismatch:** column commands leave A12 at zero in `mc_xddr3_dfi_cmd_formatter.sv:155-189`; with MR0 selecting on-the-fly operation, this requests BC4 while the mode-register decode treats the configuration as BL8. The fixed-BL8 board configuration is unaffected.
- **Andesite CA-training timeout leaves a request asserted:** `andesite_ca_train_ifc.sv:143-170,187-199` enters `ST_REPORT` without clearing `cmd_req_o`, allowing a stale or duplicate request.
- **DFI 4.0 CKE crossing:** `mc_dfi_4p0_plane.sv:374-380` samples controller-domain `cke_i` with one DFI-clock flop. This is also acknowledged in the new MC-066 proposal.
- **Uncapped LPDDR2 ZQ deferral can wrap:** the 13-bit counter in `mc_lpddr2_zq_ctrl.sv:148-165` can wrap to zero, causing a long-deferred calibration to be issued as ZQCS rather than ZQCL.

## Validation defects and blind spots

### Pumice’s broad board-geometry pass still runs default geometry

`research-ip/pumice-ddr2-lpddr2/dv/tests/Makefile:156` exports `TEST_DRAM_*`, but the generic runner in `test_pumice_top.py:1705-1709` hardcodes `DRAM_BEAT_WIDTH=64` and `DRAM_BL=8`.

The 18 ordinary `_FUNC` cells consequently run default BL8/64-bit geometry during `run-board-geom`. Separate directed tests do build BL4/x16, so board geometry is covered partially, but the dual-geometry target overstates its breadth.

The canonical target itself passed:

- Default top: **311 passed, 4 skipped**
- Board-geometry top: **310 passed, 4 skipped, 1 xfailed**

### Granite’s required deep top-level cell remains xfailed

`test_granite_top_geared.py:336-363` marks the `NUM_ENTRIES=8, GRANITE_MANY=12` cell non-strict xfail because its DFI model replays writes in scheduler-coupled order.

The shared store+scheduler bench does cover the real store and pick core at configured depth with more than N bursts. The remaining gap is **integrated top-level data correctness with outstanding traffic exceeding the store pool**.

### Formal dispatch is incomplete

`formal/mc_common/Makefile:51-70` does not run each module’s complete configured task set.

Confirmed results:

- **19/30 proof targets passed**
- **28/30 cover targets passed**
- Five prove dispatch targets are structurally broken:
  - `mc_axi4_rec_plane`: nonexistent `mc_axi4_rec_plane.f`
  - `mc_bank_timers`
  - `mc_cmd_arb_bank`
  - `mc_cmd_release`
  - `mc_dir_adapt`
- Two cover dispatch targets fail: `mc_axi4_rec_plane` and `mc_cmd_release`
- Six proofs did not converge:
  - `mc_agg_wr`: stopped after 4 h 13 m
  - `mc_bank_queue`
  - `mc_burst_split`
  - `mc_rd_return_ring_id`
  - `mc_rec_pick`
  - `mc_rec_rd_return`

Numerous configured mutation, equivalence, and regression tasks are omitted by the area-level `make all`. Completed proofs produced no counterexample; nonconvergence must not be read as a pass.

### Other validation gaps

- Scoria `scoria_top` has CSR/gear tests but no full AXI→CSR→core→DFI→PHY traffic test; `scoria_top_geared` has no direct DV test.
- `mc_dfi_3p1_cmd_path.sv:531-550` omits lane-2 commands from its DFI history checker. Scoria also leaves the scheduler-side `HAS_CMD_HISTORY` at its default zero.
- Common-ip lacks functional-coverage testplans, and pumice’s YAML contains stale test names/status and empty coverage points.
- Ramulator2 is a cycle-approximate proxy/board calibrator, not an RTL equivalence checker; several current RTL mechanisms are explicitly absent from its models.

## Documentation errors

1. **Nine pumice scheduler diagrams are numerically wrong.** Figures 10, 14, 15, 15b, 16, 17, 18, 19, and 19b claim 53-bit board and 55-bit default command words. RTL gives **52 and 54 bits**, including the one-bit rank field. Figures 10 and 19 also add a nonexistent `bg` field. See `pumice_core.sv:572-573,669-673`.

2. **Legacy status documents remain stale.** Examples include:
   - Pumice README links to nonexistent v0.5 PDF names.
   - Scoria README/PRD say board work and 100 MHz closure are still open.
   - Andesite README says “No HAS, no RTL.”
   - Gabbro README still says “Scaffold — not built.”
   - Granite’s product config and older perf-efficient text still describe a 16-entry store; final granite uses 8.
   - Final gabbro uses a 16-entry pool with 8-deep queues; final planned diorite setting is 16.

3. **LPDDR4 simplified mode-register prose is wrong.** `simplified_lpddr4/ch02_initialization_mode_registers/02_mode_registers.md:3` says MA0–MA7, while the command table uses MA0–MA5 and the command chapter describes 64 registers.

4. **Smaller current errors** include the stale `DFI_PHASE.gear_ratio` board description, an out-of-range BUG-021 citation, stale gabbro queue-depth text at `shared_mas/ch_perf_counters/01_perf_counters.md:559`, and two unreferenced shared diagrams showing archived intake/splitter blocks.

## Verification evidence

- Final component matrix: **43/48 area-level cells green**
  - **4,244 passed**
  - **40 aggregate failures**
  - **75 skipped**
  - **21 xfailed**
- The five red cells are limited to:
  - Scoria FUB FUNC/FULL: known archived chopper/splitter soak failures.
  - Andesite FUB GATE/FUNC/FULL: stale bank-timer port names, archived chopper/splitter tests, and an uninstantiated legacy arbiter.
- All final granite and gabbro component suites passed at their committed configurations.
- All nine mixed board-harness cells passed:
  - Nexys A7 GATE/FUNC/FULL
  - Scoria GATE/FUNC/FULL
  - Gabbro GATE/FUNC/FULL
- Final dedicated reruns also passed:
  - Granite: **5/7/9** tests at GATE/FUNC/FULL
  - Gabbro: **2/8/8** tests at GATE/FUNC/FULL
- All four generated CSR trees match fresh PeakRDL output.
- All nine PDF and nine DOCX books match fresh generation body-for-body after normalizing the title-page date.
- Existing physical-board CSVs support the published zero-mismatch claims. I did not run new physical-board tests.
- Filelist-registration and testplan-reference checks passed.

No RTL, documentation source, tests, generated collateral, or tracker items were modified by this audit.

---

# Short status update

The audit is **complete**. The full report is in my previous response.

- **Component regression:** 43/48 area-level cells green; 4,244 passed, 40 aggregate failures, 75 skipped, 21 xfailed. The failures are confined to known archived/stale scoria and andesite FUB tests.
- **Board simulations:** all Nexys A7, scoria, and gabbro GATE/FUNC/FULL runs passed. Final dedicated granite and gabbro reruns also passed.
- **Formal:** 19/30 proofs and 28/30 covers passed. Five prove dispatch targets are broken and six proofs did not converge.
- **Most serious findings:** Andesite has incorrect DDR4 MRS/REF/ACT encoding and drops bank-group address bits, causing aliases. Its DV models reproduce these mistakes, so green top-level tests do not establish real DDR4 correctness.
- **Other confirmed issues:** gabbro restart-quiesce can omit queued commands, granite LPDDR2 training demand is tied off, LPDDR3 initialization uses the wrong wait, and pumice’s generic board-geometry cells remain at default geometry.
- **Documentation:** nine pumice scheduler diagrams have incorrect command widths; several legacy status documents are stale. All current PDF/DOCX books match fresh regeneration.

Audit evidence and logs are under:

`.superpowers/sdd/spider-gwen-wasp-wiccan/restart/current/`

No source code, documentation source, tests, or tracker items were changed.
