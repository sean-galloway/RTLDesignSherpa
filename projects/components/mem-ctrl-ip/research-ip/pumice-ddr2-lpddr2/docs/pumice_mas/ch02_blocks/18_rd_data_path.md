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

> **Status (2026-12-17): the read return is the record store's FIFO.** Since memory-controllers MC-043 (2026-12-12) pumice returns read data through `mc_rec_rd_return` inside `mc_axi4_rec_plane`: a plain FIFO in issue order, one entry per DRAM burst taken at issue (Micro Architect ruling 2026-12-10). The ticketed return rings `mc_rd_return_ring` / `mc_rd_return_ring_id` are not built by pumice ([ch02/22](22_rd_return_ring.md) keeps their history). The DFI half (`mc_dfi_rd_aligner`, `mc_dfi_cdc`) is unchanged by MC-043.

# Read Data Path (`mc_dfi_rd_aligner` + `mc_rec_rd_return`)

**Modules:** `mc_dfi_rd_aligner.sv`, `mc_rec_rd_return.sv` (with `mc_dfi_cdc.sv` between them)
**Location:** `common-ip/rtl/fub/`
**Category:** FUB
**Parents:** `mc_dfi_2p1_plane` (`u_rd`, `common-ip/rtl/macro/mc_dfi_2p1_plane.sv:364`), `mc_axi4_rec_plane` (`u_rd_ret`, `common-ip/rtl/macro/mc_axi4_rec_plane.sv:789-822`)
**Status:** Implemented

---

## Purpose

The read data path carries DRAM read data from the PHY to the AXI R channel:

- **`mc_dfi_rd_aligner`** (dfi_clk) drives the `dfi_rddata_en` window for
  each admitted READ and captures `BL_WORDS` DFI words per read into the read
  CDC FIFO.
- **`mc_dfi_cdc`** carries `{last, resp, data}` words from dfi_clk to aclk.
- **`mc_rec_rd_return`** (aclk) holds one entry per issued DRAM burst, in
  issue order, and frames R: it drops the beats outside each burst's beat
  window, attaches the burst's AXI id, and marks RLAST.
- **`mc_rec_rd_intake`** ([ch02/02](02_axi4_slave.md)) passes R through its
  skid to the host.

Read data comes back in issue order (one DRAM, in-order data bus), and the
read CAM's same-id gate ([ch02/04](04_rd_cmd_cam.md)) makes issue order AR
order within an id. So the return needs no reorder: it is a FIFO.

## Figure

### Figure 2.4: Read data path: DFI aligner, CDC, return FIFO in issue order

![Read data path on the record store](../assets/graphviz/16_rd_data_path.png)

**Source:** [16_rd_data_path.dot](../assets/graphviz/16_rd_data_path.dot)

---

## `mc_rec_rd_return`: the return FIFO

| Parameter | Module default | Bound in pumice | Purpose |
|-----------|----------------|-----------------|---------|
| `DEPTH` | 32 | `RD_RET_DEPTH` (`pumice_top` default 32) | DRAM bursts in flight, issue to R (power of 2) |
| `AXI_DATA_WIDTH` / `AXI_ID_WIDTH` | 64 / 8 | core `DW` / `IW` | R widths |
| `AXI_BEATS_PER_BURST` | 4 | `BURST_WORDS` | R beats per DRAM burst |
| `HAS_MLAST` | 0 | `AGG_DEPTH > 0` | carry the aggregation member mask |

: Table 2.18.1: `mc_rec_rd_return` parameters (`mc_rec_rd_return.sv:64-77`)

**Structure** (`mc_rec_rd_return.sv:35-46`), all repo FIFOs
(`gaxi_fifo_sync`), no FSM:

| FIFO | Contents | Role |
|------|----------|------|
| `u_meta` (`:136`) | `DEPTH` x `{last, keep, skip, id}` (+ member mask with `HAS_MLAST`) | pushed at issue from the read CAM's `iss_*`, popped when the burst's last beat leaves; its fullness is the issue credit (`alloc_ready_o` = its `wr_ready`) |
| `u_data` (`:157`) | `DEPTH * AXI_BEATS_PER_BURST` beats `{dfi_last, resp, data}` | block RAM, pushed by the DFI return; registered read (a beat popped in cycle t is on the output in t+1) |
| `u_skid` (`:182`) | 4 beats | credited by `r_cred` (`:197-200`) so a beat popped from block RAM always lands; four credits cover the two-cycle pop-to-visible loop, so R streams one beat per cycle with no combinational path from `r_ready_i` into the block RAM read |

: Table 2.18.2: `mc_rec_rd_return` storage

**Issue-time credit.** The read CAM issues a burst only with
`iss_ready_i` high (its `issue_ready_o` is that signal, never
slot-qualified). The burst takes its `u_meta` entry in the same cycle and
frees it when its last beat leaves on R or is dropped by the window. The beat
FIFO holds `DEPTH` bursts of beats, so a reserved burst always has room:
`dfi_ret_ready_o` is never low on a legal return.

**Beat window** (BUG-010). Every beat of a DRAM burst comes back. Beats
before `skip` (a record's first burst) and after `keep` (its last burst) are
consumed without an R beat. RLAST rides beat `keep` of a burst whose `last` is
set (the AR's last burst), or, with `HAS_MLAST`, a beat the aggregation
member mask marks as a member AR's last
(`r_last_o = (w_m_last && r_beat == w_m_keep) || w_m_mark`, `:232`). A burst
keeps at least one beat, so R ends on RLAST exactly once per AR (per member
AR when aggregated). The id comes from the burst entry, the response per beat
from the DFI return.

**Status.** `busy_o` (`:259`) is any burst holding an entry; `occ_o` the
registered entry count; `err_orphan_o` (`:260`, registered) flags a DFI beat
that arrived with no issued burst owing beats.

**R contract.** Same-id reads return in AR order (issue gate); reads of
different ids may interleave on R at DRAM-burst granularity, one burst's kept
beats contiguous (AXI4-legal; the Micro Architect's ruling of 2026-12-07,
carried to the record store). Anything that assumes uninterleaved R in AR
order across ids is wrong for pumice; match R beats to their AR by RID.

---

## `mc_dfi_rd_aligner` — the DFI-domain endpoint

This FUB mirrors `mc_dfi_wr_serializer`. Its unit is the DFI word; it captures
`BL_WORDS` words per read and drives an `EN_CYC`-cycle enable window (both
`BURST_WORDS` in pumice). It has three concerns:

**1. Admission (multi-outstanding).** A read is admitted on
`op_valid_i && op_ready_o`, where `op_valid_i` is the command path's read fire
and `op_ready_o = r_outstanding < MAX_OUTSTANDING`
(`mc_dfi_rd_aligner.sv:97-107`). `mc_dfi_cmd_path` holds a READ while
`op_ready_o` is low (`rd_op_ready_i`), so the aligner never loses track of a
read; at `MAX_OUTSTANDING = RD_RET_DEPTH` it never deasserts in steady state.
`r_outstanding` counts up on admit and down on each read's last captured word
(`:213-226`).

**2. `dfi_rddata_en` window (stateless delay line).** Each admit is shifted
through `r_age` (`MAX_RDDATA_EN + EN_CYC` deep); the enable is high whenever any
admitted read is inside its own window
`[t_rddata_en, t_rddata_en + EN_CYC - 1]` cycles after admit
(`mc_dfi_rd_aligner.sv:109-132`). Any read cadence, contiguous or
tCCD-bubbled, is handled by construction; there is no FSM and no pending-fire
counter.

**3. Capture (credit-gated).** A `dfi_rddata_valid` word is captured only while
a read is outstanding **and** the enable-window credit is non-zero
(`:140-168`). The credit accrues one per enable cycle and is spent one per
captured word; it includes the current cycle's enable (combinational), because
under the a7 gated-read model data and enable arrive in the same cycle. Its job
is to reject the a7ddrphy preamble valid that arrives one cycle before the
window. The word goes out as `rd_data_o = dfi_rddata_i`,
`rd_resp_o = OKAY`, and `rd_last_o` on word `BL_WORDS - 1` (`:169-176`).
`rd_ret_busy_o` is "a read outstanding"; the scheduler plane synchronizes it to
`aclk`.

The PHY return has no backpressure: a word presented while the CDC FIFO is
full is lost. The sizing above makes that unreachable; a simulation assertion
and the `err_beat_lost_o` pulse (to `mc_ocelus_plane` as `rd_beat_lost_o`)
catch a sizing break. A calibration sideband (`HAS_CAL_CAPTURE`, armed by
`cal_expect_i`) captures one word for the training plane's DQ calibration: the
first after every outstanding demand read has returned and the MRR's window has
opened. `mrr_fire_i` opens that window on `dfi_rddata_en`; it is not counted as
a demand read (memory-controllers BUG-019 and BUG-021, 2026-12-21).

---

## `mc_dfi_rd_aligner` interface

| Signal              | Dir | Description                                       |
|---------------------|-----|---------------------------------------------------|
| `t_rddata_en_i`     | in  | RD command to `dfi_rddata_en` delay (`PHY_TIMING` CSR) |
| `op_valid_i` / `op_ready_o` | in / out | Read admission from `mc_dfi_cmd_path` / outstanding limit |
| `dfi_rddata_en_o`   | out | Enable window, all phases                         |
| `dfi_rddata_i` / `dfi_rddata_valid_i` | in | PHY read data                         |
| `rd_valid_o` / `rd_ready_i` + `rd_{data,resp,last}_o` | out / in | Captured words into the read CDC FIFO |
| `mrr_fire_i`        | in  | An MRR went out: open its `dfi_rddata_en` window  |
| `cal_expect_i` / `cal_data_o` / `cal_valid_o` | in / out | Calibration capture sideband      |
| `rd_ret_busy_o`     | out | A read is outstanding                             |
| `err_beat_lost_o`   | out | A word was presented while the FIFO was full      |

`mc_dfi_rd_aligner.sv:52-93`. The DBI ports are tied off in the 2.1 plane.

---

## `mc_dfi_rd_aligner` parameters

| Parameter         | Default | Effect                                     |
|-------------------|---------|--------------------------------------------|
| `DFI_DATA_WIDTH`  | 128     | DFI-word width                             |
| `DFI_RATE`        | 2       | Phases per DFI word (`= DFI_EN_WIDTH`, `DFI_VALID_WIDTH`) |
| `BL_WORDS`        | 4       | DFI words captured per read; pumice `BURST_WORDS` |
| `EN_CYC`          | `BL_WORDS` | Enable-window width (DQ occupancy of one read); the plane's `RD_EN_CYC` defaults to `BL_WORDS` |
| `MAX_OUTSTANDING` | 8       | Outstanding-read tracking depth; pumice binds `RD_RET_DEPTH` (`rtl/top/pumice_core.sv`, `u_dfi_plane` `RD_MAX_OUTSTANDING`) |
| `RDEN_W`          | 8       | Width of `t_rddata_en_i`                   |
| `HAS_CAL_CAPTURE` | 1       | Calibration sideband (2.1 plane)           |
| `HAS_DBI`         | 0       | Read DBI (DFI 4.0 only)                    |

`mc_dfi_rd_aligner.sv:38-51`.

---

## Latency and sizing

- One DFI word per cycle through the aligner and the CDC; one R beat per
  cycle from the skid once the first beat of a burst is visible.
- `DEPTH` bounds the bursts in flight from issue to R. The aligner's
  `MAX_OUTSTANDING` and the read CDC FIFO (`RD_RET_DEPTH * BURST_WORDS`
  words) are sized from the same parameter in `pumice_core`, so neither
  backpressures in steady state.

## Verification

- `common-ip/dv/tests/fub/test_mc_rec_rd_intake.py` (intake with the return);
  formal `formal/mc_common/mc_rec_rd_return` (order and beat window, RLAST,
  no overflow, credit, no orphan, progress) and `formal/mc_common/mc_axi4_rec_plane`.
- Every pumice core and top test reads through this path; the
  char-framework harness matches R to AR by RID (hash mode).
