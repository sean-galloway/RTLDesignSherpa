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

> **Status (2026-10-10): this block lives in common-ip now.** The RTL is `mc_dfi_2p1_plane`; its microarchitecture is owned by [common_mas mc_dfi_2p1_plane — DFI 2.1 Command / Write / Read Pipeline](../../../../../common-ip/docs/common_mas/ch07_dfi_2p1_plane/01_mc_dfi_2p1_plane.md). This chapter keeps the pumice provenance and measured history; for current interfaces and parameters, read the common chapter.

# DFI Plane and Host-Width Gearing (`mc_dfi_2p1_plane` + `pumice_top_geared`)

**Module:** `mc_dfi_2p1_plane.sv` (common-ip macro) / `pumice_top_geared.sv` (top wrapper)
**Location:** `projects/components/mem-ctrl-ip/common-ip/rtl/macro/` and `rtl/top/`
**Category:** Macro / Top wrapper
**Status:** Implemented (single-CDC DFI datapath; formal-IP host-width gearing wrapper)

> **Replaces the retired `gear_dfi_fub`.** The original chapter described a
> phase-packing FUB (`gear_dfi_fub` / `dfi_signal_pack`) that spread a single MC
> command and burst-of-`N` data beats into per-phase DFI slots. That
> phase-packing role is real but small — it lives inside the DFI-plane sub-FUBs
> (`mc_xddr2_cmd_formatter` for commands, the serializer and aligner for data;
> `dfi_signal_pack` was removed on 2026-10-11). This chapter now covers the two live, distinct concepts
> that carry the word "gearing" in pumice, and it keeps them separate:
>
> 1. **The DFI plane** (`mc_dfi_2p1_plane`) — the single controller/PHY
>    clock-domain crossing plus the DFI-clock command/write/read datapath. This
>    is where the internal `DW`-wide word is split into `DFI_RATE` DRAM beats.
> 2. **Host-width gearing** (`pumice_top_geared`) — an OPTIONAL top wrapper that
>    lets a host SoC use any AXI data width, inserting the repo's formally
>    verified AXI data-width converters between the host and the fixed-width core.
>
> These are orthogonal: (1) is about DRAM-beat phasing on the PHY side; (2) is
> about AXI beat width on the host side.

---

## Concept 1 — The DFI Plane (`mc_dfi_2p1_plane`)

### Purpose

`mc_dfi_2p1_plane` presents the controller-clock command/wrdata/rddata streams on
one side and the DFI 2.1 pin bus on the other. It holds the **single**
controller/PHY clock-domain crossing and the DFI-clock-side datapath. Its
internal datapath unit is the DFI word (`dfi_wrdata` width = all `DFI_RATE`
phases): one FIFO word equals one DFI cycle, which keeps the datapath bubble-free.

Two clock domains:

- **`ctl_clk`** — command from the scheduler's release FIFO, write data from the
  record store's write CAM (`mc_rec_wr_cam`), read data to the record store's
  return FIFO (`mc_rec_rd_return`), and the `init_start` / `init_complete`
  handshake. In pumice `ctl_clk` is `aclk`.
- **`dfi_clk`** — the DFI command bus, `dfi_wrdata`/en/mask, `dfi_rddata`/en/
  valid, and `dfi_init_start`/complete.

### Internal structure (verified against the RTL)

`mc_dfi_2p1_plane` instantiates exactly four sub-FUBs:

| Sub-FUB                    | Domain    | Role                                                             |
|----------------------------|-----------|-----------------------------------------------------------------|
| `mc_dfi_cdc`           | ctl↔dfi   | The **single** clock crossing — async gaxi FIFOs only (cmd, wrdata, rddata, plus init-start/complete bit crossings); synchronous FIFOs and no crossing when `DFI_CDC_EN = 0` |
| `mc_dfi_cmd_path`      | dfi_clk   | cmd FIFO → DFI command bus + `wr_fire`/`rd_fire` strobes; instantiates `mc_xddr2_cmd_formatter` (§2.14), one per packed sub-command plus one for the `DUAL_ISSUE` row lane, and drives the bus from their registered outputs |
| `mc_dfi_wr_serializer` | dfi_clk   | wrdata FIFO → `dfi_wrdata` at `t_phy_wrlat`                       |
| `mc_dfi_rd_aligner`    | dfi_clk   | `dfi_rddata` → rddata FIFO at `t_rddata_en`; the LPDDR2 calibration capture sideband (`cal_expect_i` / `cal_data_o` / `cal_valid_o`) |

: Table 2.15.1: `mc_dfi_2p1_plane` sub-FUBs (`u_cdc`, `u_cmd`, `u_wr`, `u_rd`, `common-ip/rtl/macro/mc_dfi_2p1_plane.sv:240-371`)

The CDC (`mc_dfi_cdc`) is the only place the domains meet; everything
downstream of it runs entirely in `dfi_clk`. The command path emits `wr_fire_o` /
`rd_fire_o` strobes that time the serializer and aligner relative to the issued
command.

### Key parameters

| Parameter          | Default | Pumice binding | Effect                                   |
|--------------------|---------|----------------|------------------------------------------|
| `NUM_RANKS`        | 1       | `NUM_RANKS`    | CS/rank fan-out                          |
| `NUM_BANKS`        | 8       | `NUM_BANKS`    | Bank-field width                         |
| `ROW_WIDTH`        | 14      | `ROW_WIDTH`    | Row / DFI address width                  |
| `COL_WIDTH`        | 10      | `COL_WIDTH`    | Column width                             |
| `DFI_RATE`         | 2       | `DFI_RATE`     | DRAM beats per DFI word (phase count); compile-time maximum |
| `DRAM_BEAT_WIDTH`  | 64      | `DRAM_BEAT_WIDTH` | One DRAM beat's data width            |
| `DFI_BEATS_PER_BURST` | 8    | `BL_PUMICE`    | DRAM beats per burst                     |
| `BURST_WORDS`      | `max(DFI_BEATS_PER_BURST / DFI_RATE, 1)` | `BURST_WORDS` | DFI words per burst group (1 in the sub-word regime) |
| `N_SUBCMD`         | 1       | `N_SUBCMD`     | Column commands packed per DFI word when a burst is shorter than a DFI word |
| `SUB_COL_STRIDE` / `SUB_PHASE_STRIDE` / `SUBW_MAX` | 1 / derived / derived | `DRAM_BL` / derived / derived | Column and phase step between packed sub-commands |
| `CMD_FIFO_DEPTH`   | 8       | 32 (`DFI_CMD_FIFO_DEPTH`) | Command CDC FIFO depth         |
| `WD_FIFO_DEPTH`    | 16      | 32             | Write-data CDC FIFO depth                |
| `RD_FIFO_DEPTH`    | 32      | `RD_RET_DEPTH * BURST_WORDS` | Read-data CDC FIFO depth   |
| `RD_MAX_OUTSTANDING` | 16    | `RD_RET_DEPTH` | Reads the aligner tracks in flight       |
| `N_FLOP_CROSS`     | 2       | default        | Synchronizer flop stages in the async FIFOs |
| `USE_JOHNSON`      | 0       | default        | Async-FIFO pointer code: 0 Gray, 1 Johnson |
| `DFI_CDC_EN`       | 1       | `DFI_CDC_EN` (1) | 0 = one clock, synchronous FIFOs       |
| `CMD_FALLTHRU`     | 0       | default        | Same-clock form only: skip an empty command FIFO |
| `DUAL_ISSUE`       | 0       | `DUAL_ISSUE` (1) | Carry and format the scheduler's row lane |
| `CMD_HISTORY_EN`   | 0       | `CMD_HISTORY_EN` | DFI-wire JEDEC sequencing checker (DV) |

: Table 2.15.2: `mc_dfi_2p1_plane` parameters (`common-ip/rtl/macro/mc_dfi_2p1_plane.sv`) and the `pumice_core` binding (`pumice_core.sv:1344-1373`)

Derived DFI geometry: `DFI_DATA_WIDTH = DRAM_BEAT_WIDTH * DFI_RATE`,
`DFI_STRB_WIDTH = DFI_DATA_WIDTH/8`, `DFI_EN_WIDTH = DFI_VALID_WIDTH = DFI_RATE`.
The FIFO payloads pack the command (`CMD_DW`), `{last,strb,data}` for writes
(`WD_DW`), and `{last,resp,data}` for reads (`RD_DW`).

### DFI-clock runtime knobs

| Signal          | Width | Description                                             |
|-----------------|-------|---------------------------------------------------------|
| `memtype_i`     | enum  | DDR2 / LPDDR2 selector for the command path              |
| `rd_phase_i`    | PHW   | DFI sub-phase carrying the READ command (see §2.14)      |
| `wr_phase_i`    | PHW   | DFI sub-phase carrying the WRITE command                 |
| `row_phase_i`   | PHW   | DFI sub-phase carrying every non-column command and the row lane |
| `t_phy_wrlat_i` | [7:0] | PHY write latency — when the serializer launches wrdata (`PHY_TIMING.t_phy_wrlat`, reset 1) |
| `t_rddata_en_i` | [7:0] | When the aligner strobes `dfi_rddata_en` (valid = en + PHY read_latency); `PHY_TIMING.t_rddata_en`, reset 6 |
| `gear_i`        | [1:0] | log2 of the ACTIVE DFI rate; masks the DFI enables when below the compile rate. `pumice_top` drives the build constant log2(`DFI_RATE`) (`pumice_top.sv:578-580`), which `DFI_PHASE.gear_ratio` reports read-only (Micro Architect CSR reset ruling, 2026-12-17), so on pumice it always equals the compile rate |
| `n_subcmd_i` / `sub_col_stride_i` / `sub_phase_stride_i` | — | Active sub-command framing, derived in `pumice_core` from `DFI_PHASE.bl` and `gear_i` (`pumice_core.sv:678-694`) |

: Table 2.15.3: `mc_dfi_2p1_plane` runtime inputs

These are the PHY-integration knobs surfaced through the CSR (`DFI_PHASE`,
`PHY_TIMING`); they carry the PHY-specific latencies rather than baking them into
the datapath, which is what let on-board bring-up dial in `t_rddata_en` / phase
placement without an RTL change.

---

## Concept 2 — Host-Width Gearing (`pumice_top_geared`)

### Purpose

The controller core is fixed at its natural width `DW = DRAM_BEAT_WIDTH *
DFI_RATE` (default 128): one AXI beat == one DFI word == `DFI_RATE` DRAM beats,
and one AXI burst (`BL/DFI_RATE` beats) == one DRAM burst (`BL` beats).
`pumice_top_geared` wraps `pumice_top` with a **free** `HOST_AXI_DATA_WIDTH`,
inserting the repo's formally verified data-width converters
(`axi4_dwidth_converter_wr` / `_rd`) between a host-width AXI slave and the
fixed-`DW` core.

This is the family-wide gearing path (DDR2/DDR3/DDR4/LPDDR2), reusing proven +
formal IP rather than re-verifying a bespoke gearbox inside the freshly
stabilized controller datapath.

> **The old coupling is gone.** Do not describe the retired "AXI_DATA_WIDTH ==
> DRAM_BEAT_WIDTH" constraint. Internal geometry is `DW = DRAM_BEAT_WIDTH *
> DFI_RATE`; the DW→phase split happens inside the DFI plane (serializer / aligner),
> and the host AXI width is decoupled from it by this wrapper.

### GEAR-1 bypass (bit-identical)

When `HOST_AXI_DATA_WIDTH == DW`, a `generate` selects the `g_direct` branch: the
host AXI signals are wired straight through to the core with no converter and no
added latency. Existing `DW`-width builds are therefore bit-identical whether they
instantiate `pumice_top` directly or through `pumice_top_geared`.

### Geared branch

When `HOST_AXI_DATA_WIDTH != DW`, the `g_conv` branch instantiates the two
formal converters:

```systemverilog
axi4_dwidth_converter_wr #(.S_AXI_DATA_WIDTH(HOST_AXI_DATA_WIDTH), .M_AXI_DATA_WIDTH(DW), ...)
axi4_dwidth_converter_rd #(.S_AXI_DATA_WIDTH(HOST_AXI_DATA_WIDTH), .M_AXI_DATA_WIDTH(DW), ...)
```

The host slave ports (`s_axi_*` at `HOST_AXI_DATA_WIDTH`) feed the converters; the
converters' master ports (the internal `c_*` nets at `DW`) feed `pumice_top`. The
CSR cpuif and the DFI pin bus pass straight through the wrapper unmodified.

**Burst geometry.** The core's host port is the record store
(`mc_axi4_rec_plane`): it takes full-width INCR bursts of any length and cuts
them into page-chunk records itself; FIXED and WRAP bursts answer SLVERR. The
host issues bursts at host width and the converter translates them to `DW`-width
bursts. The wrapper's header comment still states the older one-AXI-burst-per-
DRAM-burst rule (`rtl/top/pumice_top_geared.sv:26-30`), which the record store
no longer needs. The power-of-two width ratio between `HOST_AXI_DATA_WIDTH` and
`DW` is checked at elaboration. Full scope in `docs/AXI_DRAM_GEARING_SCOPE.md`;
`dv/tests/top/test_pumice_top_geared.py` is the test.

### Key parameters

| Parameter              | Default | Effect                                                   |
|------------------------|---------|----------------------------------------------------------|
| `HOST_AXI_DATA_WIDTH`  | 128     | Host AXI data width (free); == `DW` triggers the bypass  |
| `DW` (derived)         | `DRAM_BEAT_WIDTH * DFI_RATE` | Fixed core width                          |
| core geometry params   | —       | `AXI_ID_WIDTH`, `AXI_ADDR_WIDTH`, `NUM_RANKS`, `NUM_BANKS`, `ROW_WIDTH`, `COL_WIDTH`, `DFI_RATE`, `DRAM_BEAT_WIDTH`, `DRAM_DEVICE_WIDTH`, `DRAM_BL`, ... and the `pumice_core` build knobs mirror `pumice_top` |

: Table 2.15.4: `pumice_top_geared` parameters

---

## Narrow-Device (x16) Support — the Two Width Granularities

A distinction that is separate from both concepts above but which the DFI plane
must respect: the **pumice DRAM beat** (`DRAM_BEAT_WIDTH`, one DFI phase's data)
is not necessarily the **physical DRAM device word** (`DRAM_DEVICE_WIDTH`, the DQ
width — e.g. 16 for an x16 device). When a beat is wider than the device (a
32-bit beat over an x16 device packs `K = DRAM_BEAT_WIDTH / DRAM_DEVICE_WIDTH = 2`
physical DDR words), three parts of the pipeline must reason in **device-word**
units. Getting this wrong is invisible in a DFI-level behavioral sim but corrupts
real silicon — the Nexys A7 x16 bring-up hit all three:

1. **Burst length (beats per command).** The JEDEC BL (`DRAM_BL` at build,
   `DFI_PHASE.bl` at run time, BL4/BL8) is in physical device beats; the core
   shifts it right by `BL_SHIFT = log2(DRAM_BEAT_WIDTH / DRAM_DEVICE_WIDTH)` to
   pumice-beat units (`BL_PUMICE`, `w_bl_pumice`, `pumice_core.sv:334-336`,
   `:676`) before it sizes the record's DFI words and the serializer, else an
   x16 BL4 is over-counted and the controller drives/captures an extra DFI cycle.
2. **Column address stride.** DRAM columns are device-word granular, so
   `mc_addr_mapper`'s `BYTE_OFFSET_WIDTH` must be `log2(DRAM_DEVICE_WIDTH/8)`, not
   `log2(DRAM_BEAT_WIDTH/8)` (`pumice_core.sv:333`). The record store's column
   step per DRAM burst, `REC_COL_STRIDE = (BURST_WORDS * DW/8) >> BYTE_OFFSET_WIDTH`
   (`pumice_core.sv:650`), is in the same units. Using the beat width made one
   burst's data overwrite the previous burst's tail on silicon (a read scramble
   of about half the data, found at the x16 bring-up).
3. **Read-data / valid alignment.** A PHY may present read data ahead of, or on a
   different phase than, `rddata_valid`. This is handled at runtime by the
   `t_rddata_en` knob and the `DFI_PHASE` CSR (below) rather than baked-in
   latencies.

Default `DRAM_DEVICE_WIDTH = DRAM_BEAT_WIDTH` (K=1) makes all of the above
bit-identical to the wide-device behavior.

### `DFI_PHASE` CSR (rd_phase / wr_phase)

`mc_xddr2_cmd_formatter` places the READ command on `rd_phase`, the WRITE command on
`wr_phase` and every other command on `row_phase` (all reset 0), runtime-settable
via the `DFI_PHASE` CSR through `mc_dfi_2p1_plane`'s `rd_phase_i` / `wr_phase_i` /
`row_phase_i`. This
matches a PHY that consumes a per-command rdphase/wrphase off the DFI bus. The
LiteDRAM a7ddrphy instead takes the command on phase 0 and applies its rdphase
internally, so on that PHY `rd_phase` stays 0 — the CSR exists for PHYs that do
not.

---

## Interface Summary

### `mc_dfi_2p1_plane` — controller side (`ctl_clk`)

| Signal          | Direction | Description                              |
|-----------------|-----------|------------------------------------------|
| `cmd_valid_i` / `cmd_ready_o` / `cmd_data_i[CMD_DW]` | in/out/in | Command stream from the scheduler's release FIFO (row-lane fields on top with `DUAL_ISSUE`) |
| `wd_valid_i` / `wd_ready_o` / `wd_data_i[WD_DW]` | in/out/in | Write data from the record store's write CAM ({last,strb,data}) |
| `rd_valid_o` / `rd_ready_i` / `rd_data_o[RD_DW]` | out/in/out | Read data to the record store's return FIFO ({last,resp,data}) |
| `rd_ret_busy_o` | out | The aligner has a read outstanding (`r_outstanding != 0`, `mc_dfi_rd_aligner.sv:176`). A `dfi_clk`-domain level; the scheduler plane synchronizes it with two flops (`mc_scheduler_plane.sv:1051-1061`) |
| `rd_beat_lost_o` | out | The aligner offered a beat its read-data FIFO did not take, so the beat is gone (`mc_dfi_rd_aligner.sv:320`); carried to `ctl_clk` by `sync_pulse` when `DFI_CDC_EN = 1`; an Ocelus event |
| `init_start_i` / `init_complete_o` | in/out | Init handshake, controller side |

: Table 2.15.5: `mc_dfi_2p1_plane` controller-side ports

### `mc_dfi_2p1_plane` — PHY side (`dfi_clk`)

DFI command bus (`dfi_address_o`, `dfi_bank_o`, `dfi_cas_n_o`, `dfi_ras_n_o`,
`dfi_we_n_o`, `dfi_cs_n_o`, `dfi_odt_o`), write data (`dfi_wrdata_o`,
`dfi_wrdata_en_o`, `dfi_wrdata_mask_o`), read data (`dfi_rddata_en_o`,
`dfi_rddata_i`, `dfi_rddata_valid_i`), the DFI init handshake
(`dfi_init_start_o`, `dfi_init_complete_i`), the calibration sideband
(`cal_expect_i`, `cal_data_o`, `cal_valid_o`) to and from `mc_training_plane`,
plus the runtime knobs above.

### `pumice_top_geared`

Host AXI4 slave at `HOST_AXI_DATA_WIDTH`, PeakRDL cpuif passthrough
(`s_cpuif_*`), `init_done_o`, and the DFI 2.1 pin bus straight through. Internally
wires either directly (`g_direct`) or via the two converters (`g_conv`) to
`pumice_top` at `DW`.

---

## Verification Notes (cocotb test plan)

| Scenario                                                                          | What it proves                                  |
|-----------------------------------------------------------------------------------|-------------------------------------------------|
| Command/wrdata/rddata cross the CDC bubble-free at `DFI_RATE = 2`                  | Single-CDC datapath, one FIFO word = one DFI cycle |
| Write burst: `wr_fire` → serializer launches `dfi_wrdata` at `t_phy_wrlat`         | Write-latency alignment                          |
| Read burst: `rd_fire` → aligner strobes `dfi_rddata_en` at `t_rddata_en`           | Read-capture alignment                           |
| `rd_phase = 1`: RD command lands on DFI phase 1                                    | `DFI_PHASE` CSR routing                          |
| x16 device (K=2): BL4 uses one DFI cycle, columns stride by device words           | Two-granularity handling                         |
| `pumice_top_geared` with `HOST_AXI_DATA_WIDTH == DW`: `g_direct` bypass            | GEAR-1 bit-identical to bare `pumice_top`        |
| Host 64 → `DW` 128 via `axi4_dwidth_converter_wr/_rd`: burst geometry preserved    | Geared write/read path                           |
| Host 256 → `DW` 128: read data reassembled correctly at host width                 | Wide-host gearing                                |
| CSR cpuif and DFI pins identical whether geared or direct                          | Passthrough correctness                          |

---

## Open Questions / Future Work

- **Multi-command-per-cycle.** A DFI word carries one scheduler command, fanned
  out to `N_SUBCMD` column sub-commands in the sub-word regime, plus at most one
  row-lane ACT or PRE when `DUAL_ISSUE` is built and `SCHED_POLICY.dual_issue`
  is set (DDR2 only, one column command per word). Wider multi-issue is a
  scheduler-side feature.
- **`dfi_dram_clk_disable` / power-down.** Nothing drives clk-disable today and
  there is no power-state machine; adding both is future work.
- **Higher gear ratios.** `DFI_RATE = 4` (and DDR3+ higher ratios) scale the DFI
  geometry linearly; validate the CDC FIFO depths and serializer/aligner timing
  when the family controller targets them.
- **Host width coverage.** Gearing is verified for host ∈ {64, 128, 256}; add 512
  when a host SoC requires it. See `docs/AXI_DRAM_GEARING_SCOPE.md`.
