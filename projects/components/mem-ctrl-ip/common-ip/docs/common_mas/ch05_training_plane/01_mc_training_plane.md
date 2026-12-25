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

# `mc_training_plane` — LPDDR2 training clients on the generic shell

**Modules:** `mc_training_plane.sv`, `mc_training_shell.sv`, `mc_xddr3_training_plane.sv`  
**Location:** `common-ip/rtl/macro/`  
**Category:** Plane-4 training plane (maintenance-traffic client)  
**Status:** implemented. `mc_training_plane` is instantiated directly by `pumice_core` and `granite_core` (both clients built under `HAS_LPDDR2`, default 1). The DDR3 cores, `gabbro_core` and `scoria_core`, build `mc_xddr3_training_plane` instead (section "The DDR3 training plane" below); both forms sit on the same `mc_training_shell`.

The plane-stack role of this block — where it sits between the scheduler and the PHY calibration sideband — is defined in the family architecture book ([common_has](../../common_has/common_has_index.md)). This chapter describes the plane's composition, the generic shell inside it, and how a product configures it.

### Figure 5.1: `mc_training_plane` block diagram

![mc_training_plane block diagram](../assets/graphviz/04_mc_training_plane.png)

## Composition

`mc_training_plane` is two layers (`macro/mc_training_plane.sv:7-15`):

- **The LPDDR2 training clients**, each behind a build parameter: `mc_lpddr2_zq_ctrl` (`u_zq`, slot 0, `HAS_LP_ZQ`) and `mc_lpddr2_dq_cal` (`u_lp_cal`, slot 1, `HAS_LP_DQ_CAL`) (`macro/mc_training_plane.sv:116-202`). With a parameter at 0 the client is not elaborated, its slot request is tied low, and its status outputs read 0.
- **`mc_training_shell`** (`u_shell`), the generic, dependency-inverted part: a fixed-priority maintenance-slot bus, a single generic `trn_cmd` output, and the `mc_clk`/`dfi_clk` calibration-data crossing (`macro/mc_training_shell.sv:7-16`). Its `slot_*` ports are internal to the plane; the plane drives them from the clients through its port-ownership register (`macro/mc_training_plane.sv:204-279`, `295-300`).

The plane, not a product wrapper, owns the slot mapping, the command shapes, and the sideband wiring. A product chooses only parameters. Further training children (CA training, write leveling) would be added as more slots on the shell.

### Slot mapping

| Slot | Client | Priority | Command shape | `slot_extra` (MRR flag) |
|------|--------|----------|---------------|-------------------------|
| 0 | `mc_lpddr2_zq_ctrl` | highest | MRW to MR10 (`OP_MRS`, row `{4'd0, MR10, OP}`, OP `0x56` ZQCS / `0xAB` ZQCL) | `1'b0` |
| 1 | `mc_lpddr2_dq_cal` | lowest | MRR to MR32 then MR40 (`OP_MRS`, row from `mrr_row(MA)`) | `1'b1` |

ZQ is periodic maintenance and outranks DQ calibration, which is a firmware-initiated one-shot. For `NUM_SLOTS == 2` the mapping is fixed; for other values the plane assigns ZQ to slot 0 and DQ calibration to slot 1, sets `slot_extra[s] = s[0]`, and leaves any further slots idle (`macro/mc_training_plane.sv:254-279`). The shell's `trn_cmd_extra_o[0]` leaves the plane as `trn_cmd_mrr_o` (`macro/mc_training_plane.sv:317`).

### Port ownership (plane, memory-controllers BUG-015)

The slot priority alone does not keep the two clients apart: once a ZQ MRW is granted its tZQCS / tZQCL hold runs with the slot free, and a DQ calibration issues two MRRs with a `t_mrr` gap and a readout between them. Until BUG-015 the BANK_PICK scheduler kept them apart by refusing the maintenance grant while `maint_busy_i` (this plane's `cal_busy_o`) was high, and since the DQ calibration raises its busy from `CAL_WAIT_GRANT32` on, that also meant a DQ calibration was never granted. The fix (2026-12-17) removes the term from the scheduler's grant and keeps the two clients apart here, at the source (`macro/mc_training_plane.sv:204-248`):

- `r_own_zq` / `r_own_lp` name the client that owns the slot bus; only the owner's request reaches the shell (`w_zq_req_own = w_zq_req && r_own_zq`, `w_lp_req_own = w_lp_req && r_own_lp`), so the request and its payload cannot change under the scheduler's one-cycle-early override decision (MC-043 `REC_LOCK`).
- With no owner, a ZQ request takes ownership only outside a DQ calibration (`!w_lp_quiet`: `CAL_WAIT_GRANT32` through the MR40 readout, and any MRR data still due after a timeout or an abort); otherwise a DQ-calibration request takes it only outside the ZQ hold (`!zq_busy_o`). ZQ keeps its priority when both are free.
- The owner is released by its grant, or when its request drops (a `cal_abort`). `r_own_hold` then blocks a new owner for one cycle: `mc_lpddr2_zq_ctrl`'s request and busy are registered, so in the cycle after its grant the request is still high and `zq_busy_o` is not yet up.

Each maintenance request reaches the scheduler one cycle after the client raises it. The DQ-calibration MRRs and the ZQ commands therefore never interleave on the maintenance slot; the scheduler's `maint_busy_i` still blocks demand while either client is busy. The contract is checked every cycle by the pumice and granite top-level tests (`test_pumice_lpddr2_dq_cal.py`, `test_granite_lpddr2_dq_cal.py`, cell `cal_zq`).

### Maintenance-slot arbitration (shell)

The highest-priority requesting slot drives the generic `trn_cmd_*` output to the scheduler; lower-priority slots wait. Priority is fixed, not round-robin: slot 0 > slot 1 > ... > slot `NUM_SLOTS-1` (`macro/mc_training_shell.sv:63-71`). Grant is returned only to the selected slot: `slot_grant_o[g] = slot_req_i[g] && trn_cmd_grant_i && (w_sel == g)` (`macro/mc_training_shell.sv:79-84`).

### One-active `trn_cmd` mux (shell)

Only one slot's payload reaches the scheduler at a time. The output command is assembled directly from the selected slot's `slot_op_i`, `slot_bank_i`, `slot_row_i`, and `slot_extra_i` (`macro/mc_training_shell.sv:73-77`). The shell never re-encodes the command; the clients produce the opcode, bank, row, and MRR flag.

### `mc_clk`/`dfi_clk` CDC placement (shell)

All calibration-sideband crossing for the plane lives inside the shell, using the repo's standard cells:

- `cal_expect` (mc_clk domain, from `mc_lpddr2_dq_cal`) crosses down to `cal_expect_o` (dfi_clk domain) through `sync_pulse` with three stages (`macro/mc_training_shell.sv:89-96`).
- `cal_data_i` (dfi_clk domain) crosses up to the mc_clk domain through `cdc_synchronizer` with `WIDTH = CAL_DATA_WIDTH` and three flops (`macro/mc_training_shell.sv:98-103`).
- `cal_valid_i` (dfi_clk domain) crosses up to the mc_clk domain through `sync_pulse` with three stages (`macro/mc_training_shell.sv:105-112`).

The synchronized data and valid feed `mc_lpddr2_dq_cal` directly, so both clients run entirely in the mc_clk domain.

### Status aggregation

`cal_busy_o = zq_busy_o || dq_cal quiet`, where the DQ-calibration client's `cal_quiet_o` is its busy extended until an MRR's data can no longer return (up to 96 cycles after its grant when no beat comes). Demand stays off the bus until then, so a late MRR beat cannot be taken for a read's; `cal_done_o`, `cal_err_o`, `mrr32_data_o` and `mrr40_data_o` come from `mc_lpddr2_dq_cal`; `zq_busy_o`, `zq_overdue_o` and `zqcs_total_o` from `mc_lpddr2_zq_ctrl` (`macro/mc_training_plane.sv:139-141`, `322-326`).

## Boundary doctrine: training searches stay PHY-side

The common training plane owns the JEDEC maintenance-command sequencing and the calibration-control CSR plane. The actual delay-tap, bitslip, and phase-search mechanisms stay on the PHY side of the documented contract (`../../phy_cal_csr_contract.md`). In other words, the core issues ZQ (MRW to MR10) and MRR commands and captures returned beats; firmware plus the PHY walk the taps and compare patterns.

## Parameters

| Parameter | Type | Default | Description |
|-----------|------|---------|-------------|
| `NUM_SLOTS` | `int` | 2 | Number of fixed-priority maintenance slots on the shell. (`macro/mc_training_plane.sv:27`) |
| `BKW` | `int` | 3 | Bank field width for the slots and `trn_cmd_bank_o`. (`macro/mc_training_plane.sv:28`) |
| `ROW_WIDTH` | `int` | 14 | Row field width for the slots and `trn_cmd_row_o`. (`macro/mc_training_plane.sv:29`) |
| `EXTRA_WIDTH` | `int` | 1 | Side-band width per slot; bit 0 is the MRR flag. (`macro/mc_training_plane.sv:30`) |
| `CAL_DATA_WIDTH` | `int` | 1 | Width of `cal_data_i` and the captured MRR data; set to the DFI read-data width. (`macro/mc_training_plane.sv:31`) |
| `HAS_LP_ZQ` | `bit` | 1 | Build `mc_lpddr2_zq_ctrl` on slot 0. (`macro/mc_training_plane.sv:32`) |
| `HAS_LP_DQ_CAL` | `bit` | 1 | Build `mc_lpddr2_dq_cal` on slot 1. (`macro/mc_training_plane.sv:33`) |

## Ports

### Clock and reset

| Signal | Direction | Width | Description |
|--------|-----------|-------|-------------|
| `mc_clk` | in | 1 | Controller clock. (`macro/mc_training_plane.sv:35`) |
| `mc_rst_n` | in | 1 | Active-low reset. (`macro/mc_training_plane.sv:36`) |

### Runtime enable / build guard

| Signal | Direction | Width | Description |
|--------|-----------|-------|-------------|
| `init_done_i` | in | 1 | Training FUBs run only after DRAM init completes. (`macro/mc_training_plane.sv:39`) |
| `memtype_i` | in | `memtype_e` | DRAM type (DDR2 / LPDDR2). (`macro/mc_training_plane.sv:40`) |
| `demand_i` | in | 1 | The scheduler has read or write work pending; gates the ZQ block's Mode-C deferral (pumice ISSUE-021). (`macro/mc_training_plane.sv:47`) |

### CSR controls

| Signal | Direction | Width | Description |
|--------|-----------|-------|-------------|
| `zq_en_i` | in | 1 | Enable periodic LPDDR2 ZQ calibration. (`macro/mc_training_plane.sv:50`) |
| `zq_defer_en_i` | in | 1 | Enable demand-deferred ZQ placement. (`macro/mc_training_plane.sv:51`) |
| `zq_interval_i` | in | 32 | ZQCS interval in controller clocks. (`macro/mc_training_plane.sv:52`) |
| `t_zqcs_i` | in | 16 | ZQCS command post-grant hold time. (`macro/mc_training_plane.sv:53`) |
| `t_zqcl_i` | in | 16 | ZQCL command post-grant hold time. (`macro/mc_training_plane.sv:54`) |
| `zq_overdue_max_i` | in | 13 | Overdue-escalation threshold to ZQCL. (`macro/mc_training_plane.sv:55`) |
| `cal_start_i` | in | 1 | One-shot start for LPDDR2 DQ calibration; a one-cycle pulse (pumice and granite drive it from the `singlepulse` field `CAL_CTRL.cal_start`'s value, memory-controllers BUG-017). (`macro/mc_training_plane.sv:57`) |
| `cal_abort_i` | in | 1 | Abort in-flight DQ calibration; a one-cycle pulse, as `cal_start_i`. (`macro/mc_training_plane.sv:58`) |
| `t_mrr_i` | in | 16 | MRR command interval. (`macro/mc_training_plane.sv:59`) |
| `t_readout_i` | in | 16 | Readout capture window. (`macro/mc_training_plane.sv:60`) |

### Maintenance command channel to the scheduler

| Signal | Direction | Width | Description |
|--------|-----------|-------|-------------|
| `trn_cmd_req_o` | out | 1 | Aggregate maintenance request: the owning client's request only (port ownership above). (`macro/mc_training_plane.sv:63`) |
| `trn_cmd_grant_i` | in | 1 | Arbiter grant. (`macro/mc_training_plane.sv:64`) |
| `trn_cmd_op_o` | out | `dram_op_e` | Opcode of the selected slot. (`macro/mc_training_plane.sv:65`) |
| `trn_cmd_bank_o` | out | `BKW` | Bank of the selected slot. (`macro/mc_training_plane.sv:66`) |
| `trn_cmd_row_o` | out | `ROW_WIDTH` | Row of the selected slot. (`macro/mc_training_plane.sv:67`) |
| `trn_cmd_mrr_o` | out | 1 | MRR side-band flag to the scheduler. (`macro/mc_training_plane.sv:68`) |

### DFI-plane calibration sideband

| Signal | Direction | Width | Description |
|--------|-----------|-------|-------------|
| `dfi_clk` | in | 1 | DFI/PHY clock. (`macro/mc_training_plane.sv:71`) |
| `dfi_rstn` | in | 1 | Active-low DFI reset. (`macro/mc_training_plane.sv:72`) |
| `cal_expect_o` | out | 1 | dfi_clk-domain arm pulse to the PHY/read aligner. (`macro/mc_training_plane.sv:73`) |
| `cal_data_i` | in | `CAL_DATA_WIDTH` | dfi_clk-domain captured beat. (`macro/mc_training_plane.sv:74`) |
| `cal_valid_i` | in | 1 | dfi_clk-domain "data landed" pulse. (`macro/mc_training_plane.sv:75`) |

### Telemetry / status

| Signal | Direction | Width | Description |
|--------|-----------|-------|-------------|
| `cal_busy_o` | out | 1 | Either training client is active. (`macro/mc_training_plane.sv:78`) |
| `cal_done_o` | out | 1 | DQ calibration completed (sticky). (`macro/mc_training_plane.sv:79`) |
| `cal_err_o` | out | 1 | DQ calibration error (sticky). (`macro/mc_training_plane.sv:80`) |
| `mrr32_data_o` | out | `CAL_DATA_WIDTH` | Captured MR32 read data. (`macro/mc_training_plane.sv:81`) |
| `mrr40_data_o` | out | `CAL_DATA_WIDTH` | Captured MR40 read data. (`macro/mc_training_plane.sv:82`) |
| `zq_busy_o` | out | 1 | ZQ calibration is active. (`macro/mc_training_plane.sv:83`) |
| `zq_overdue_o` | out | 1 | ZQ is overdue. (`macro/mc_training_plane.sv:84`) |
| `zqcs_total_o` | out | 16 | Count of completed ZQCS operations. (`macro/mc_training_plane.sv:85`) |

## Product integration

A product instantiates `mc_training_plane` directly and:

1. Chooses its clients with `HAS_LP_ZQ` / `HAS_LP_DQ_CAL`.
2. Sets `BKW`, `ROW_WIDTH`, `EXTRA_WIDTH` to match its scheduler's maintenance slot, and `CAL_DATA_WIDTH` to its DFI read-data width.
3. Connects `trn_cmd_*` to the scheduler's generic maintenance slot (`maint_req_i` / `maint_grant_o` / `maint_op_i` / `maint_bank_i` / `maint_row_i`, with `trn_cmd_mrr_o` on `maint_extra_i[0]` and `cal_busy_o` on `maint_busy_i`, which blocks demand and is not a term of the maintenance grant), and drives `demand_i` from its store's read and write schedulable-valid vectors.
4. Connects `cal_expect_o` / `cal_data_i` / `cal_valid_i` to the DFI plane's read-aligner calibration sideband, and the CSR controls and status to its register block.

Run gating (`init_done`, `memtype == LPDDR2`) and JEDEC command packing live in the client FUBs, not in the shell, so a DDR2 run leaves the plane inert without a rebuild.

### Pumice

`pumice_core` instantiates the plane as `u_train_plane` with `NUM_SLOTS = 2`, `EXTRA_WIDTH = 1`, `CAL_DATA_WIDTH = DFI_DATA_WIDTH`, both clients built under `HAS_LPDDR2` (default 1), and `demand_i` driven from the store's schedulable-valid vectors (`research-ip/pumice-ddr2-lpddr2/rtl/top/pumice_core.sv:1296-1338`). Until 2026-10-11 pumice reached the shell through its own `pumice_training_plane` wrapper around pumice-local `pumice_zq_ctrl` / `pumice_lp_cal`; those FUBs became `mc_lpddr2_zq_ctrl` / `mc_lpddr2_dq_cal`, the composition moved into this plane, and the wrapper was removed. The clients' behaviour and measured history are still documented in the pumice MAS ([ZQ control](../../../../research-ip/pumice-ddr2-lpddr2/docs/pumice_mas/ch02_blocks/23_zq_ctrl.md), [DQ calibration](../../../../research-ip/pumice-ddr2-lpddr2/docs/pumice_mas/ch02_blocks/24_lp_cal.md)) and the pumice HAS [Training chapter](../../../../research-ip/pumice-ddr2-lpddr2/docs/pumice_has/ch03_architecture/09_training.md).

### Granite

`granite_core` instantiates the plane as `u_train_plane` with the same parameters and the same `demand_i` term as pumice (`perf-efficient-ip/granite-ddr2-lpddr2/rtl/top/granite_core.sv:1116-1159`); the two DDR2 cores wire it identically.

## ZQ placement as a maintenance client

ZQ calibration is a maintenance-class request: it raises slot 0, waits for its grant, and never preempts an in-flight demand command. The plane preserves the BUG-003 discipline: the scheduler holds demand-class traffic during the post-grant hold (`cal_busy_o` onto `maint_busy_i`, folded into the fire stage) so that `w_fire_out == cmd_valid_o && cmd_ready_i` holds by construction, and the training plane never touches the pick cone. A maintenance request on `mc_cmd_arb_bank` blocks demand and closes the open rows itself, and no command, refresh included, issues during the ZQ hold (`maint_hold_i`, memory-controllers ISSUE-023, 2026-12-21) (pumice MAS [`23_zq_ctrl`](../../../../research-ip/pumice-ddr2-lpddr2/docs/pumice_mas/ch02_blocks/23_zq_ctrl.md)).

`mc_lpddr2_zq_ctrl.demand_i` comes from the plane's `demand_i` port (`macro/mc_training_plane.sv:41-47`, `132`), which the cores drive from the store's read and write schedulable-valid vectors. Until pumice ISSUE-021 (closed 2026-10-29) it was tied to `1'b0` inside the plane, so the Mode-C deferral entry condition (`zq_defer_en_i && demand_i`) could never fire, the overdue/ZQCL escalation path was dormant, and `zq_overdue_o` never set; the deferral, ZQCL and overdue paths are now reachable.

## Plane-only versus pumice-proven

| Capability | Provenance |
|------------|------------|
| 2-slot fixed-priority arbitration (ZQ > DQ cal) | pumice-proven |
| Port ownership (ZQ and DQ cal never interleave), against the BANK_PICK grant | pumice and granite top-level sim (2026-12-17, BUG-015); not board-run (both Nexys A7 builds compile `HAS_LPDDR2` 0) |
| Generic `trn_cmd_*` output mapped to the scheduler maintenance slot | pumice-proven |
| `sync_pulse` + `cdc_synchronizer` calibration sideband crossing | pumice-proven at `CAL_DATA_WIDTH = 128` |
| `HAS_LP_ZQ = 0` / `HAS_LP_DQ_CAL = 0` builds | plane-only; no product builds them |
| `NUM_SLOTS > 2` | plane-only; extra slots stay idle |
| `EXTRA_WIDTH > 1` or multi-bit side-band semantics | plane-only |
| Re-arbitration/round-robin policy | not implemented |
| Multi-rank ZQ overlap policy | not implemented; pumice is single-rank |
| `cal_expect` from more than one client | not implemented; only `mc_lpddr2_dq_cal` drives it |

## The DDR3 training plane: `mc_xddr3_training_plane`

**File:** `macro/mc_xddr3_training_plane.sv`. **Built by:** `gabbro_core` (`u_train_plane`, `perf-efficient-ip/gabbro-ddr3-lpddr3/rtl/top/gabbro_core.sv:1341-1380`) and `scoria_core`. Promoted from scoria to common-ip in gabbro TASK-001 phase 1a; the module header still calls it scoria-specific (`macro/mc_xddr3_training_plane.sv:8`), but gabbro builds the same module unchanged.

DDR3 has no MRW-based DQ calibration, so this plane holds the two DDR3 training FUBs instead of the LPDDR2 clients:

- **`mc_xddr3_zq_ctrl`** (`u_zq`): periodic ZQCS as maintenance traffic, on the same request/grant shape as refresh. It runs only while `zq_enable_i && init_done_i && memtype_i == MEMTYPE_DDR3` (`macro/mc_xddr3_training_plane.sv:95-96`). ZQCL at power-up is not its job: it is an init command of `mc_xddr3_init_sequencer` (chapter 10). The client never preempts; tZQCS is enforced by holding off the next interval, not by blocking traffic (`fub/mc_xddr3_zq_ctrl.sv:22-31`). `placement_i` selects the TASK-001 Mode C policy: 0 requests on interval expiry, 1 defers while `demand_i` is high, bounded by `overdue_max_i` (0 = no cap), 2 is reserved (`fub/mc_xddr3_zq_ctrl.sv:34-38`).
- **`mc_xddr3_wrlvl_ifc`** (`u_wrlvl`): the DDR3 write-leveling interface, not the search. It sequences the DFI 3.1 per-CS leveling handshake, enforces the JESD79-3F windows (tWLDQSEN, tWLMRD with a controller-defined maximum `t_wlmrd_max_i` enforced as a timeout, tWLO, tWLOE, all runtime CSRs), captures the DRAM's answer and reports attempts, flips, timeout, ever-done and state. The delay-tap walk runs in firmware over the CSRs (`fub/mc_xddr3_wrlvl_ifc.sv:8-40`). It owns the DFI leveling pins directly and does not use the command channel; the pins cross to `dfi_clk` inside `mc_dfi_3p1_plane` (chapter 8).

ZQ is the only command-channel source, so it occupies shell slot 0 with `OP_ZQCS`; slot 1 is tied off (`OP_NOP`, request 0) (`macro/mc_xddr3_training_plane.sv:146-153`). The shell is built with `NUM_SLOTS = 2`, `BKW = 3`, `ROW_WIDTH = 14`, `EXTRA_WIDTH = 1`, `CAL_DATA_WIDTH = 1`; its generic `trn_cmd_*` outputs are left open, its grant input takes the scheduler's `zq_grant_i`, and its calibration crossing is tied off with `dfi_clk` and `dfi_rstn` driven from `mc_clk` and `mc_rst_n` (`macro/mc_xddr3_training_plane.sv:158-187`). The scheduler keeps its native `zq_req_i` / `zq_grant_o` port: `zq_req_o` is the client's request directly (`macro/mc_xddr3_training_plane.sv:153`).

| Parameter | Default | Description |
|---|---|---|
| `NUM_CS` | 1 | Chip selects of the leveling handshake (`macro/mc_xddr3_training_plane.sv:27`) |
| `CSW` | `(NUM_CS > 1) ? $clog2(NUM_CS) : 1` | Chip-select index width (`macro/mc_xddr3_training_plane.sv:28`) |

: Table 5.1: mc_xddr3_training_plane parameters

| Group | Ports | Description |
|---|---|---|
| Clock, reset, guard | `mc_clk`, `mc_rst_n`, `init_done_i`, `memtype_i` | ZQ runs only after init and only on DDR3 |
| ZQ CSRs | `zq_enable_i`, `zq_interval_i[31:0]`, `t_zqcs_i[15:0]`, `zq_placement_i[1:0]`, `zq_overdue_max_i[12:0]` | Interval, post-grant hold, placement policy, deferral cap |
| ZQ channel | `zq_req_o`, `zq_grant_i` | To the scheduler's ZQ port |
| ZQ telemetry | `zq_busy_o`, `zq_total_o[15:0]`, `zq_interval_cnt_o[31:0]`, `zq_overdue_o` | Post-grant window, calibrations issued, live countdown, overdue |
| Leveling CSRs | `wrlvl_en_i`, `wrlvl_strobe_i`, `wrlvl_cs_sel_i[3:0]`, `t_wldqsen_i`, `t_wlmrd_i`, `t_wlmrd_max_i`, `t_wlo_i`, `t_wloe_i` (16 bits each) | Mode enable, one-shot strobe, CS select, JESD79-3F windows |
| Leveling pins | `dfi_phylvl_req_cs_n_o`, `dfi_phylvl_ack_cs_n_i`, `dfi_phy_wrlvl_cs_n_o` (`NUM_CS` each), `dfi_wrlvl_strobe_o`, `wrlvl_prime_dq_i` | To and from `mc_dfi_3p1_plane`'s leveling crossing |
| Leveling telemetry | `wrlvl_result_valid_o`, `wrlvl_result_o`, `wrlvl_attempts_o[15:0]`, `wrlvl_flips_o[15:0]`, `wrlvl_timeout_o`, `wrlvl_ever_done_o`, `wrlvl_state_o[2:0]` | Tells never-attempted, converged, timed out and no-flip apart |

: Table 5.2: mc_xddr3_training_plane ports (`macro/mc_xddr3_training_plane.sv:29-79`)

On gabbro, `wrlvl_en_i` is the DRAM's MR1[7] write-leveling bit as decoded by `mc_xddr3_mode_register` (`wrlvl_en_o`), so the interface runs only while the DRAM is in leveling mode (`perf-efficient-ip/gabbro-ddr3-lpddr3/rtl/top/gabbro_core.sv:1044-1068`, `1359`).

**`demand_i` is tied low.** The plane drives `mc_xddr3_zq_ctrl.demand_i` with `1'b0`, and its comment says the FUB does not use demand (`macro/mc_xddr3_training_plane.sv:104`). The FUB does use it: the Mode C deferral is entered only when `placement_i == 1` and `demand_i` is high at interval expiry, and it exits when demand drops (`fub/mc_xddr3_zq_ctrl.sv:152`, `176`, `194`). With the tie, placement 1 behaves as placement 0 and the overdue cap is never reached. This is the DDR3 twin of the pumice ISSUE-021 defect fixed in `mc_training_plane` (section "ZQ placement as a maintenance client"); it is reported to the Micro Architect as a suspected RTL defect, not documented as intended behaviour.

## Open questions

- **Slot-width defaults.** The clients produce 3-bit bank and 18-bit row fields whose top four row bits are zero, so `ROW_WIDTH` must be at least 14 to carry `{MA[5:0], OP[7:0]}`; the defaults (`BKW = 3`, `ROW_WIDTH = 14`) are exactly that floor. Is the default `EXTRA_WIDTH = 1` still useful once MRR flags graduate to a dedicated scheduler field?
- **Multi-client `cal_expect`.** If the plane ever composes more than one calibration child that needs `cal_expect`, the shell's single `cal_expect_i` must be muxed or widened. No design exists yet.
