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

# The DDR4 init, mode-register, refresh and ZQ blocks: `mc_xddr4_*`

**Blocks:** `mc_xddr4_init_sequencer`, `mc_xddr4_mode_register`, `mc_xddr4_refresh_ctrl`, `mc_xddr4_zq_ctrl` (with its child `mc_xddr4_zq_mpc_lpddr4`) · **Files:** `common-ip/rtl/fub/` · **Built by:** andesite, diorite

## Overview

This chapter covers the four DDR4 technology blocks that bring the DRAM up and keep it alive: the power-up sequencer, the mode-register store, the refresh controller and the ZQ controller. Until 2026-12-29 they were andesite's own files (`andesite_init_sequencer`, `andesite_mode_register`, `andesite_refresh_ctrl`, `andesite_zq_ctrl`, `andesite_zq_mpc_lpddr4`); memory-controllers MC-066 step 1 moved them into `common-ip` under the `mc_xddr4_` prefix, on the family types of `mc_common_pkg` and on the reset macros, with the behaviour unchanged (each file header, lines 7-10). andesite and diorite instantiate the same four blocks with the same code and differ only in how they wire them. There is no init plane module: as in the DDR3 controllers, the core (diorite) or the scheduler-plane wrapper (andesite) instantiates the blocks directly and hands their requests to `mc_scheduler_plane` through its external init, refresh and ZQ ports.

The training blocks of the same family are in [the DDR4 training plane chapter](../ch_xddr4_training_plane/01_xddr4_training_plane.md). The DDR2 and DDR3 counterparts are in [the init plane chapter](../ch_init_plane/01_init_plane.md).

Citations are `file:line` in the working tree of 2026-12-29, relative to `projects/components/mem-ctrl-ip/`. Short forms: `seq` = `common-ip/rtl/fub/mc_xddr4_init_sequencer.sv`, `mreg` = `common-ip/rtl/fub/mc_xddr4_mode_register.sv`, `ref` = `common-ip/rtl/fub/mc_xddr4_refresh_ctrl.sv`, `zq` = `common-ip/rtl/fub/mc_xddr4_zq_ctrl.sv`, `mpc` = `common-ip/rtl/fub/mc_xddr4_zq_mpc_lpddr4.sv`, `diorite_core` = `perf-efficient-ip/diorite-ddr4-lpddr4/rtl/top/diorite_core.sv`, `asp` = `research-ip/andesite-ddr4-lpddr4/rtl/macro/andesite_scheduler_plane.sv`, `diorite_rdl` = `perf-efficient-ip/diorite-ddr4-lpddr4/regs/diorite_csr.rdl`, `andesite_rdl` = `research-ip/andesite-ddr4-lpddr4/regs/andesite_csr.rdl`. Tracker items (BUG, ISSUE, MC) are under `vault/tracking/projects/components/mem-ctrl-ip/memory-controllers/`. Register offsets are the same in both maps unless a table says otherwise.

## Block diagram

### Figure XI.1: the DDR4 init, mode-register, refresh and ZQ blocks

![The DDR4 init, mode-register, refresh and ZQ blocks](../assets/graphviz/xddr4_init_refresh_overview.png)

**Source:** [xddr4_init_refresh_overview.dot](../assets/graphviz/xddr4_init_refresh_overview.dot)

Read it left to right, one column per block. All four blocks run on `aclk` in both controllers. The left column is bring-up: the init register values pass a combinational fix-up in the controller (A8 ORed into MR0, A12 and A11 cleared in MR5), reach the init sequencer, and the sequencer writes each image it sends into the mode-register store. The sequencer owns the DRAM `RESET_n` and `CKE` pins and issues seven MRS commands and one ZQCL through the scheduler plane's external-init port, which acknowledges each. The centre and right columns are maintenance: the refresh controller and the ZQ controller each raise a request, the scheduler plane grants it between demand commands, and the grant comes back. Both start only after the sequencer reports init done.

| Block | What it does | Enabled by | Instance |
|---|---|---|---|
| `mc_xddr4_init_sequencer` | `RESET_n`, `CKE`, MR3 MR6 MR5 MR4 MR2 MR1 MR0, ZQCL, then ready; DDR4 only | out of reset; `CTRL.init_force_restart` re-runs it | `u_init`: `diorite_core:804`, `asp:397` |
| `mc_xddr4_mode_register` | Image store per memory type and the bit-select decode | written by the sequencer | `u_mode_reg`: `diorite_core:867`, `asp:451` |
| `mc_xddr4_refresh_ctrl` | tREFI countdown, backlog, pull-in credit, request, drain burst | init done | `u_refresh`: `diorite_core:906`, `asp:479` |
| `mc_xddr4_zq_ctrl` | Periodic ZQCS request and hold; LPDDR4 MPC path | `ZQ_CFG.zq_enable` and init done | `u_zq`: `diorite_core:952`, `asp:519` |

: Table XI.1: The four blocks and where each controller instantiates them

**What is DDR4-only and what is not.** The sequencer is DDR4-only: any other memory type latches the error state and never reaches done (`seq:154-158`), so **LPDDR4 does not initialise**. The LPDDR4 branches of the other blocks (the LPDDR4 image bank of the mode register, the MPC child of the ZQ controller) are built and present in the code, but nothing reaches them: the ZQ controller is enabled by init done (`diorite_core:949`, `asp:326`), which the sequencer never raises for LPDDR4. The refresh controller has no LPDDR4 path and its REFpb path is off (`refpb_mode_i` is 0 in diorite, `diorite_core:914`; andesite derives it from LPDDR3 only, `asp:322`).

**Method for the numbers.** Every default quoted below is a register reset from `diorite_rdl` / `andesite_rdl` at the 200 MHz design point (5 ns per controller cycle), the point the mode-register resets also assume (BUG-029). It is a simulation design point and no board has run it: there is no DDR4 board target.

## The mode-register images and what the controller sends

Both controllers hold the seven DDR4 images as registers `MR0` @0x020, `MR1` @0x024, `MR2` @0x028, `MR3` @0x02C, `MR4` @0x240, `MR5` @0x244, `MR6` @0x248 (`diorite_rdl:270`, `:285`, `:297`, `:312`, `:932`, `:954`, `:966`; `andesite_rdl:251`, `:266`, `:278`, `:293`, `:635`, `:657`, `:669`). The reset set is one valid DDR4-1600 set (CK 1.25 ns, CL 11, CWL 9) and is identical in the two maps (BUG-027, BUG-029). Each register's own description in the RDL derives the bits; the table gives the derivation in one place.

| Register | Reset | Bits that are set, and what the zeros mean |
|---|---|---|
| `MR0` | 0x0210 | A4 = 1 with A6:A5 = 00, A2 = 0: CL 11 (JESD79-4 encoding 0010). A9 = 1 with A11:A10 = 00: A11:A9 = 001 is WR 12 nCK (tWR 15 ns / 1.25 ns, the same 15 ns the TIMINGS tWR reset holds). A1:A0 = 00 fixed BL8, A3 = 0 sequential, A7 = 0 normal mode, A8 = 0 in the image (set on the wire, below), A13 = 0 |
| `MR1` | 0x0001 | A0 = 1 DLL enabled (DDR4 sense). A2:A1 = 00 output driver RZQ/7, A4:A3 = 00 AL 0, A7 = 0 write leveling off, A10:A8 = 000 RTT_NOM off, A11 = 0 TDQS off, A12 = 0 outputs enabled |
| `MR2` | 0x0000 | A5:A3 = 000 CWL 9 (1 tCK write preamble), A7:A6 = 00 manual self-refresh, A11:A9 = 000 RTT_WR off, A12 = 0 write CRC off |
| `MR3` | 0x0000 | MPR page 0 and off, gear-down off, per-DRAM addressability off, A8:A6 = 000 fine-granularity refresh 1x, A10:A9 = 00 write command latency 4 nCK, A12:A11 = 00 serial MPR read format |
| `MR4` | 0x0000 | no maximum power saving, no temperature-controlled refresh, A12:A11 = 00 1 tCK preambles, A10 = 0 read preamble training off, A8:A6 = 000 CS-to-CA latency off |
| `MR5` | 0x0400 | A10 = 1 data mask enabled (the axi4-plane pads partial bursts with zero-strobe beats and passes narrow writes as strobes, which reach the device as `dfi_wrdata_mask`; with A10 = 0 a device ignores DM_n and overwrites every masked byte, BUG-027). A2:A0 = 000 CA parity off, A8:A6 = 000 RTT_PARK off, A12:A11 = 00 DBI off |
| `MR6` | 0x0400 | A12:A10 = 001 tCCD_L 5 nCK and tDLLK 597 nCK (000 would be tCCD_L 4, below the DDR4-1600 minimum of 5: BUG-029). A5:A0 = 0 VrefDQ value and A6 = 0 range 1 (board values), A7 = 0 VrefDQ training off |

: Table XI.2: Mode-register reset images and the bit derivation (`diorite_rdl:252-312`, `:918-966`; the same values in `andesite_rdl`)

**Two images are not sent as stored.** The controller changes two of them on the wire, in two assigns (`diorite_core:798-802`, `asp:391-395`; the block diagram shows them as the fix-up box):

- **MR0 gets A8 ORed in** (`MR0_DLL_RESET` = 0x0100): the init MRS carries `MR0.VAL | 0x0100`, so the reset image 0x0210 goes out as **0x0310**. JESD79-4 requires the DLL reset bit in the init MR0 and the device clears it itself (BUG-029).
- **MR5 has A12 and A11 cleared** (`MR5_DBI_BITS` = 0x1800, `mr5_i & ~0x1800`): the init MRS never asks a device for read or write data bus inversion. **DBI is not supported**: no write DBI is computed and read data is never re-inverted, so a device must not be told to use it whatever the register holds (BUG-028). Both cores also tie the DFI plane's DBI inputs to 0 (see [the DFI 4.0 plane chapter](../ch_dfi_4p0_plane/01_dfi_4p0_plane.md), Table DC.1).

The images in the mode-register store are the images **as sent**: the store is written from the sequencer's `mr_image_out`, which is the fixed-up image, so the store holds MR0 with A8 set and MR5 with A12:A11 clear, and its `rd_dbi_en_o` / `wr_dbi_en_o` outputs are 0 in both controllers.

## The init sequencer: `mc_xddr4_init_sequencer`

### Figure XI.2: `mc_xddr4_init_sequencer`

![mc_xddr4_init_sequencer: wait counter, MR order, the power-up state machine and its outputs](../assets/graphviz/xddr4_init_sequencer.png)

**Source:** [xddr4_init_sequencer.dot](../assets/graphviz/xddr4_init_sequencer.dot)

Read it top to bottom. Three groups of ports come in across the top: the control inputs (memory type, restart trigger, command acknowledge), the wait values and the MR images. A wait counter, loaded on every state entry, and a residency watchdog count beside a combinational MR select that indexes the fixed order 3, 6, 5, 4, 2, 1, 0. The power-up state machine takes the counter's zero, the MR number and image and the control inputs, and produces two things: three flopped pin outputs (`reset_n_out`, `cke_out`, `parity_enable_out`) and a combinational command request. The dashed box on the left is the CA-parity recovery state machine, which both controllers tie off.

### State machine

`r_state` has 13 states (`seq:107-121`). The next state is computed combinationally (`seq:148-192`); the count and outputs are flopped (`seq:217-264`).

| State | What it does | Leaves when | Next |
|---|---|---|---|
| `ST_POR` | Reset state and restart entry. `r_mr_idx` cleared | the next cycle, if `csr_memtype` is DDR4 (`seq:153-158`) | `ST_RESET_ASSERT`; any other memory type: `ST_ERROR` |
| `ST_RESET_ASSERT` | `reset_n_out` low | `r_cnt` = 0, loaded with `tinit1_csr`; `reset_n_out` rises on that cycle (`seq:249-252`) | `ST_RESET_DEASSERT_WAIT` |
| `ST_RESET_DEASSERT_WAIT` | RESET_n high, CKE still low | `r_cnt` = 0, loaded with `tinit3_csr` | `ST_CKE_ENABLE` |
| `ST_CKE_ENABLE` | one cycle; `cke_out` set on entry (`seq:254-255`) | always | `ST_CKE_WAIT` |
| `ST_CKE_WAIT` | CKE high, no command | `r_cnt` = 0, loaded with `tinit4_csr` | `ST_MRS_REQ` |
| `ST_MRS_REQ` | `cmd_req` high with OP_MRS, `cmd_bank` = the MR number, `cmd_addr` = the image, `mr_load` high (`seq:280-287`) | `cmd_ack` (`seq:163`); `r_mr_idx` increments | `ST_MRS_GAP` |
| `ST_MRS_GAP` | spacing after one MRS | `r_cnt` = 0, loaded with `tmod_csr` if the MRS just acknowledged was MR0 (index 6) and `tmrd_csr` otherwise (`seq:203-207`) | `ST_MRS_REQ` while the next index is 6 or below (`seq:164-171`), else `ST_ZQCL_REQ` |
| `ST_ZQCL_REQ` | `cmd_req` high with OP_ZQCL, `cmd_addr` = 0x000400 (A10 = 1 makes it ZQCL and not ZQCS), `zq_cal_start` high (`seq:288-295`) | `cmd_ack` | `ST_DLLK_ZQINIT_WAIT` |
| `ST_DLLK_ZQINIT_WAIT` | both DLL lock and ZQ init run in parallel | `r_cnt` = 0, loaded with the larger of `tdllk_csr` and `tzqinit_csr` (`seq:208-209`) | `ST_GEARDOWN_ENTRY` if `csr_geardown_en`, else `ST_READY` |
| `ST_GEARDOWN_ENTRY` | one cycle, `gear_down_entry` high | always | `ST_GEAR_SYNC_WAIT` |
| `ST_GEAR_SYNC_WAIT` | `r_cnt` loaded with `tdllk_csr` (`seq:210`, "Q1 refines") | `r_cnt` = 0 | `ST_READY` |
| `ST_READY` | `init_done` high (Moore) | `csr_init_trigger` | `ST_POR` |
| `ST_ERROR` | `init_err` high | `csr_init_trigger` | `ST_POR` |

: Table XI.3: The init state machine (`seq:107-307`)

The sequencer comes out of reset in `ST_POR`, so init starts by itself when reset is released and needs no trigger; it does not wait for the PHY's init-complete (MC-066). `csr_init_trigger` restarts it from `ST_READY` or `ST_ERROR`, and `CTRL.init_force_restart` @0x000 bit 1 drives it in both controllers. A restart drops `RESET_n` at once, with no quiesce: banks may be open and reads in flight, and `CFG_RESTART_QUIESCE` stays 0 (`diorite_core:785-788`), so restart only while the controller is idle.

**The init order.** The MR order is the constant `MR_ORDER` = 3, 6, 5, 4, 2, 1, 0 (`seq:105`), indexed by `r_mr_idx`, which counts the acknowledged MRS commands: MR3, MR6, MR5, MR4, MR2, MR1, MR0, then ZQCL. The order is a citation of JESD79-4 (MR3 first, MR0 last), not a design choice (`seq:18`). On the wire the MR number rides the flat bank of the command: both controllers pass `cmd_bank` as the flat bank index, so MR index bits 1:0 land on BA1:BA0 and bit 2 on BG0, as JESD79-4 selects a mode register (`diorite_core:863`, `:865`; the scheduler plane's init forwarding places it).

**The waits and the registers that feed them.** Every wait loads a value captured at state entry (`seq:196-213`), so a register written during a wait changes the next wait and not the running one. A wait of N counts N + 1 controller cycles in the state: the entry cycle holds N, the state leaves in the cycle that holds 0.

| Wait | Port | Register field | Reset (cycles, at 5 ns) | Notes |
|---|---|---|---|---|
| RESET_n low, tINIT1 | `tinit1_csr` | `INIT_TIMING0.t_init_wait` @0x058 [15:0] | 50000 (250 us) | `diorite_core:815`, `asp:408` |
| RESET_n high to CKE, tINIT3 | `tinit3_csr` | diorite: 2 x `INIT_TIMING0.t_init_wait` (`diorite_core:503`) = 100000 (500 us). andesite: the same, 2 x `INIT_TIMING0.t_init_wait` (`asp:314`, `:417`) | both 100000 | both widen the counter to 17 bits (`TINIT_W`: `diorite_core:398`, `asp:312`). andesite fed the port from the 8-bit `INIT_TIMING1.t_rp_wait` (8 cycles = 40 ns, not 500 us) until 2026-12-30: BUG-032, closed; `INIT_TIMING1[15:8]` is now a hole |
| CKE high to first MRS, tINIT4 / tXPR | `tinit4_csr` | `INIT_TIMING3.t_cke_wait` @0x258 [15:0] | 54 (270 ns) | |
| MRS to MRS, tMRD | `tmrd_csr` | `INIT_TIMING1.t_mrd_wait` @0x05C [7:0] | diorite 2 (10 ns); andesite 4 | |
| MR0 to ZQCL, tMOD | `tmod_csr` | `INIT_TIMING3.t_mod_wait` @0x258 [31:16] | 6 (30 ns) | only after MR0 |
| DLL lock, tDLLK | `tdllk_csr` | `INIT_TIMING0.t_dll_wait` @0x058 [31:16] | 150 (750 ns, 597 nCK) | waited together with tZQinit |
| ZQ init, tZQinit | `tzqinit_csr` | `INIT_TIMING2.t_zqinit_wait` @0x0C0 [31:16] | 256 (1280 ns, 1024 nCK) | the larger of the two is waited |

: Table XI.4: The init waits and their register fields (`diorite_rdl:355-388`, `:1003`; `andesite_rdl:324-346`, `:706`; wiring `diorite_core:804-830`, `asp:397-425`)

**The residency watchdog.** Every state except `ST_READY` and `ST_ERROR` counts its own residency in `r_residency`; a state that holds until the counter is all ones goes to `ST_ERROR` (`seq:186-194`). That is 131071 cycles at `TINIT_WIDTH` 17 (both controllers; the sequencer's own default of 16 gives 65535). The usual trigger is a withheld `cmd_ack`, but the cap also bounds the waits: tINIT3 = 100000 fits under 131071 only because the counters are 17 bits wide.

**Unreached branches.** `csr_geardown_en` and `csr_parity_en` are tied 0 by both controllers (`diorite_core:813-814`, `asp:406-407`), so `ST_GEARDOWN_ENTRY`, `ST_GEAR_SYNC_WAIT` and `parity_enable_out` are never taken; `ca_train_start` is never asserted by any state of the sequencer; `zq_cal_start` is left open on diorite (`diorite_core:847`) and exported on andesite (`asp:440`, `:337`), as is `ca_train_start` (`asp:443`). The CA-parity recovery state machine (`seq:322-385`: `RCV_IDLE`, `RCV_ALERT_SEEN`, `RCV_RESENDING`) is entered only by `parity_alert_i`, which both controllers tie to 0 (`diorite_core:830`, `asp:423`), so it never leaves idle and its observation outputs are open.

**Not DDR4.** `ST_POR` compares `csr_memtype` with `MEMTYPE_DDR4`; any other value goes to `ST_ERROR`, which raises `init_err` (`seq:154-157`, `:302-304`) and shows as `STATUS.init_error` @0x004. The code comment calls it "an honest error rather than a half-built LPDDR4 branch".

| Parameter | Default | andesite | diorite | Meaning |
|---|---|---|---|---|
| `TINIT_WIDTH` | 16 | 17 (`asp:406`) | 17 (`diorite_core:805`) | Width of every wait value, `r_cnt` and `r_residency` |
| `ADDR_WIDTH` | 18 | 18 | 18 | Width of `cmd_addr` |
| `BANK_WIDTH` | 2 | not set | not set | Declared; no port or signal uses it (`cmd_bank` is fixed at 3 bits for the MR number, `seq:76-78`) |
| `DATA_WIDTH` | 16 | 16 | 16 | Width of the MR images |

: Table XI.5: `mc_xddr4_init_sequencer` parameters (`seq:38-43`)

| Port | Dir | Width | Meaning |
|---|---|---|---|
| `clk`, `reset_n` | in | 1 | Clock (`aclk`) and active-low reset |
| `csr_init_trigger` | in | 1 | Restart from `ST_READY` or `ST_ERROR` |
| `csr_memtype` | in | 3 | Memory type; only DDR4 initialises |
| `csr_geardown_en`, `csr_parity_en` | in | 1 | Gear-down entry; CA parity enable after MR5. Tied 0 |
| `tinit1_csr`, `tinit3_csr`, `tinit4_csr`, `tdllk_csr`, `tzqinit_csr`, `tmrd_csr`, `tmod_csr` | in | `TINIT_WIDTH` | The waits of Table XI.4 |
| `csr_mr0_image` .. `csr_mr6_image` | in | `DATA_WIDTH` | The seven images, as the controller fixes them up |
| `mr_image_out`, `mr_load` | out | `DATA_WIDTH`, 1 | The image being sent and a strobe, to the mode-register store |
| `reset_n_out`, `cke_out` | out | 1 | DRAM `RESET_n` and `CKE`, flopped |
| `cmd_req`, `cmd_ack` | out / in | 1 | Init command request and the scheduler's accept |
| `cmd_op`, `cmd_bank`, `cmd_addr` | out | `dram_op_e`, 3, `ADDR_WIDTH` | OP_MRS or OP_ZQCL; MR number; image or 0x400 |
| `zq_cal_start`, `gear_down_entry`, `parity_enable_out`, `ca_train_start` | out | 1 | Strobes; see "Unreached branches" |
| `init_done`, `init_err` | out | 1 | Moore status of `ST_READY` and `ST_ERROR` |
| `parity_alert_i`, `recovery_interval_i`, `csr_telem_clear_i`, `retract_ack_i`, `retract_req_o`, `obs_recovery_state_o`, `obs_alerts_seen_o`, `obs_cmds_dropped_o`, `obs_cmds_resent_o` | in / out | 1 / 16 / 2 | CA-parity recovery; tied off or open |

: Table XI.6: `mc_xddr4_init_sequencer` ports (`seq:44-99`)

**The acknowledge.** The sequencer holds `cmd_req` until `cmd_ack`. Both controllers derive the acknowledge from the scheduler's accept: an accepted MRS or ZQCL is the ack (`diorite_core:860-862`, `asp:359`), because MRS and ZQCL are the only operations the sequencer issues. The training plane also issues MRS, but only with write or read leveling enabled after init done, when the sequencer is idle (`diorite_core:855-859`).

## The mode-register store: `mc_xddr4_mode_register`

### Figure XI.3: `mc_xddr4_mode_register`

![mc_xddr4_mode_register: one write port from the init sequencer, two image banks, bit-select outputs](../assets/graphviz/xddr4_mode_register.png)

**Source:** [xddr4_mode_register.dot](../assets/graphviz/xddr4_mode_register.dot)

Read it top to bottom. The single write port comes from the init sequencer and fans out to two image banks by memory type; the DDR4 bank feeds a set of combinational bit selects whose results leave on the policy outputs, and the LPDDR4 bank feeds the readback register and one output, `lpddr4_odt_o`. The read port is tied off by both controllers, so the readback and last-write registers are not observed.

The block is registers plus a mux. The image store is `r_ddr4_img` (`RANKS` x 7 x 16 bits, `mreg:99`) and `r_lpddr4_img` (`RANKS` x 64 x 16 bits, `mreg:100`), both reset to 0 (`mreg:109-123`). One write port writes the DDR4 bank when `memtype_i` is DDR4 (index `wr_addr_i[2:0]`) and the LPDDR4 bank otherwise (index `wr_addr_i`). Both controllers call it with `rank_i` tied 0, `wr_addr_i` = `{3'b000, MR number}` and `wr_en_i` = the sequencer's `mr_load` (`diorite_core:867-889`, `asp:451-478`), so each of the seven MRS the sequencer sends lands in its own entry.

**The bit selects** (`mreg:150-168`; positions in the local parameters at `mreg:86-97`). The header marks the first six as review-verified and the last four as placeholders whose positions the JESD79-4 read changes, never the structure (`mreg:18-23`):

| Output | Source bits | Status in the RTL header |
|---|---|---|
| `rtt_nom_o` [2:0] | MR1 [10:8] | carried from DDR3 |
| `wrlvl_en_o` | MR1 [7] | carried from DDR3 |
| `rtt_wr_o` [2:0] | MR2 [11:9] | review-verified |
| `fgr_factor_o` [1:0] | MR3 [8:6], codes above 2 clamp to 2 (4x) | review-verified; clamp pending confirmation |
| `mpr_page_o` [1:0] | MR3 [2:1] | placeholder |
| `rtt_park_o` [2:0] | MR5 [8:6] | review-verified |
| `ca_parity_lat_o` [1:0] | MR5 [1:0] | field review-verified, encoding open |
| `rd_dbi_en_o` | MR5 [12] | placeholder |
| `wr_dbi_en_o` | MR5 [11] | placeholder |
| `lpddr4_odt_o` [2:0] | LPDDR4 image 11, bits [2:0] | placeholder |

: Table XI.7: Derived outputs of `mc_xddr4_mode_register` (`mreg:150-168`)

The MR3 mpr page bits [2:1] do not match the register description in the RDL (A1:A0 = MPR page, A2 = MPR enable). The header lists the position as a placeholder; nothing reads `mpr_page_o` in diorite (left open, `diorite_core:883`) and andesite exports it (`asp:467`). Whether it is a defect is not decided in this chapter.

How the controllers use the outputs. diorite connects `rtt_nom_o`, `rtt_wr_o`, `rtt_park_o`, `rd_dbi_en_o`, `wr_dbi_en_o` and `wrlvl_en_o` and leaves `fgr_factor_o` open ("the refresh FGR mode is `REF_FGR_CFG`", `diorite_core:884`). `wrlvl_en_o` is the write-leveling mode that the training plane takes as `wrlvl_en_i`: MR1 bit 7 of the image the sequencer sent. Because the reset MR1 has A7 = 0, write leveling is entered only when software writes MR1 with A7 set and the sequencer re-sends it.

| Parameter | Default | Meaning |
|---|---|---|
| `DATA_WIDTH` | 16 | Image width |
| `RANKS` | 1 | Ranks; both controllers pass `NUM_RANKS` |
| `DDR4_MR_COUNT` | 7 | DDR4 images per rank |
| `LPDDR4_MR_COUNT` | 64 | Working bound on the LPDDR4 mode-register space |
| `RANK_W` | `$clog2(RANKS)`, at least 1 | Width of `rank_i` |

: Table XI.8: `mc_xddr4_mode_register` parameters (`mreg:45-50`)

| Port | Dir | Width | Meaning |
|---|---|---|---|
| `clk`, `rst_n` | in | 1 | Clock and active-low reset |
| `memtype_i`, `rank_i` | in | `memtype_e`, `RANK_W` | Bank select and rank |
| `wr_en_i`, `wr_addr_i`, `wr_data_i` | in | 1, 6, 16 | Write port |
| `rd_en_i`, `rd_addr_i`, `rd_data_o` | in / out | 1, 6, 16 | Registered readback, one cycle; tied 0 / open |
| `mr_sel_o`, `mr_data_o` | out | 6, 16 | Registered copy of the last write; open |
| `mpr_page_o`, `fgr_factor_o`, `ca_parity_lat_o` | out | 2 each | Decode, Table XI.7 |
| `rtt_nom_o`, `rtt_wr_o`, `rtt_park_o`, `lpddr4_odt_o` | out | 3 each | Decode |
| `rd_dbi_en_o`, `wr_dbi_en_o`, `wrlvl_en_o` | out | 1 | Decode |

: Table XI.9: `mc_xddr4_mode_register` ports (`mreg:51-77`)
