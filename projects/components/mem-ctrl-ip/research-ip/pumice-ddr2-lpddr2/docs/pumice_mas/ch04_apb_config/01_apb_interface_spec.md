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

# Register Access Interface (PeakRDL cpuif)

> Per HAS §2.4 §3 for the per-signal port list and HAS §4.3 for the architectural view. This chapter is the **wire-level contract** for the controller's register access interface.
>
> The register block is a PeakRDL-generated module (`pumice_csr`, from `rtl/macro/pumice_csr.rdl`) instantiated directly in `pumice_top`. It exposes a **PeakRDL passthrough CPU interface** (`s_cpuif_*`), not a hand-written APB slave. Any APB (or AXI-Lite) bridge is **external/optional** — the SoC attaches whatever register transport it uses and drives the cpuif. All register storage lives in the `aclk` (MC) domain; there is no separate `apb_pclk` domain and no on-die CDC inside the register block.

---

## The cpuif Contract

`pumice_top` presents the PeakRDL passthrough interface on `aclk` / `aresetn`
(`pumice_top_geared` forwards it unchanged):

| Direction | Signal | Meaning |
|---|---|---|
| in | `s_cpuif_req` | Request strobe, one cycle per access |
| in | `s_cpuif_req_is_wr` | 1 = write, 0 = read |
| in | `s_cpuif_addr[CSR_ADDR_W-1:0]` | Byte address; `CSR_ADDR_W` = 12 (4 KB region) |
| in | `s_cpuif_wr_data[31:0]` | Write data |
| in | `s_cpuif_wr_biten[31:0]` | Per-bit write enable |
| out | `s_cpuif_req_stall_wr` | Tied 0 by the generated block |
| out | `s_cpuif_req_stall_rd` | Tied 0 by the generated block |
| out | `s_cpuif_rd_ack` | Read response, same cycle as the request |
| out | `s_cpuif_rd_err` | Tied 0 |
| out | `s_cpuif_rd_data[31:0]` | Read data, same cycle as `rd_ack` |
| out | `s_cpuif_wr_ack` | Write response, same cycle as the request |
| out | `s_cpuif_wr_err` | Tied 0 |

: Table 4.1.1: Register cpuif signals

The generated block (`regs/generated/rtl/pumice_csr.sv`) never stalls and
answers every request in the cycle it arrives: `rd_ack = req & !is_wr`,
`wr_ack = req & is_wr`, with read data from a combinational OR of the decoded
registers. A write lands in the field storage at the next `aclk` edge.
Registers are 32 bits on 4-byte boundaries; sub-word writes use
`s_cpuif_wr_biten`.

## Attaching an APB / AXI-Lite Bridge

The register transport is an integration choice made outside the controller:

- An APB3 / APB4 bridge maps `psel` / `penable` / `pwrite` / `paddr` / `pwdata`
  / `prdata` to the cpuif. `pslverr` can be tied low: the block never reports
  an error.
- An AXI-Lite bridge is equally valid.
- If the register bus runs on another clock, the crossing lives in the bridge.

The Nexys A7 characterization harness reaches the block through its own
APB-to-cpuif shim. No `pumice_top` parameter selects the transport.

## Address Space

The block decodes a 4 KB region. Layout, matching `rtl/macro/pumice_csr.rdl`:

| Address range | Region |
|---|---|
| 0x000..0x008 | Control, status, status history |
| 0x010..0x01C | JEDEC timings (RC / RCD / RP / RAS, RFC / REFI, RRD / FAW / WTR / CCD, CL / CWL / WR) |
| 0x020..0x02C | DDR2 mode-register words MR0..MR3 |
| 0x030..0x038 | LPDDR2 PASR masks, temperature class (inert) |
| 0x040..0x05C | Retired `SCHED_TUNING`, `REFRESH_TUNING`, `ADDR_MAP`, `INIT_TUNING`, tRTP / tRTW, init waits |
| 0x060..0x064 | DFI phases and burst framing, PHY data timing and memtype |
| 0x068..0x07C | Scheduler policy, write watermarks, page policy, `TIMINGS_RP_AP` (0x078), `AGG` (0x07C) |
| 0x080..0x09C | Per-bank row-hit counts |
| 0x0A0..0x0F0 | LPDDR2 calibration and training |
| 0x0C0..0x0DC, 0x100..0x13C | Retired holes (pumice BUG-020) |
| 0x140..0x190 | Refresh mode, telemetry, stall counters, LPDDR2 MRW OP data, aggregation counts |
| 0x1AC..0x1D4 | Streak cap, per-bank record counts, direction switch |
| 0x200..0x230 | Ocelus observability `MON_*` (`HAS_MON` builds) |
| 0x300..0x34C | Performance counters `PERF_*` (`PUMICE_PERF_CNT` builds) |
| 0xFF0..0xFF4 | `ID`, `BUILD` (constants) |

: Table 4.1.2: Register address regions

The field-level map, with the live / inert status of every field, is
[§4.2](02_csr_map.md).

## Behavior

### Access Cycles

A request is one cycle of `s_cpuif_req` with `s_cpuif_req_is_wr`,
`s_cpuif_addr` and, for a write, `s_cpuif_wr_data` / `s_cpuif_wr_biten`. The
acknowledge and the read data come back in the same cycle.

### Sub-Word Accesses

`s_cpuif_wr_biten` is a per-bit mask, so byte or field writes are native. A
bridge without byte strobes drives all 32 bits.

### Error Conditions

There are none. A read of an unmapped address or a reserved field returns 0
with `rd_ack`; a write to an unmapped address, a reserved field or a read-only
field is acknowledged and has no effect. Software that needs to detect a bad
address must do it before the access.

## Config-Drive Model

`pumice_top` wires the block's `hwif_out.*` outputs by name into `pumice_core`:
a written field drives the datapath directly, with no staging, commit or quiet
point ([§4.3](03_runtime_overrides.md)). The read-only telemetry is driven
through `hwif_in.*`: `STATUS.init_done`, `REF_CTRL.perbank_supported`,
`OBS_ROW_HIT`, the page, scheduler, refresh and stall counters, the
aggregation counts, the per-bank record counts, the calibration status, the
`MON_*` statistics and the `PERF_*` shadows. The other read-only fields
(`STATUS` apart from `init_done`, `STATUS_HISTORY`, `TEMP_DERATE_RANK0`) are
left at 0.

## Open Questions / Future Work

- **Bridge selection.** The cpuif is transport-agnostic; a packaged APB and
  AXI-Lite bridge pair would simplify integration.
- **Decode error.** The block never errors; a bridge that wants `pslverr` on
  an unmapped address would need a decode of its own.
- **Quiet-point commit.** If a future field must not change mid-transaction, a
  per-field commit gate can be added. `RESTART_QUIESCE` already provides the
  one quiesce point pumice has, for an init restart.
