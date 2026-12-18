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

# AXI4 Slave Protocol

> This chapter is the **wire-level contract** of the controller's host AXI4
> slave face: what is supported, what is ignored, and the ordering,
> backpressure and error behaviour an integrator can rely on.
>
> Since memory-controllers MC-043 (package 5, 2026-12-10) the interface is
> implemented by the record store's host plane, `mc_axi4_rec_plane`
> (common-ip). Its write intake `mc_rec_wr_intake` and read intake
> `mc_rec_rd_intake` each wrap an `axi4_slave_wr` / `axi4_slave_rd` skid, cut
> each AW / AR into **records** (one per page chunk, `mc_rec_page_split`), map
> their addresses and push them into the write and read record CAMs. There is
> no burst splitter, no chopper, no snarf, no read or write combining and no
> narrow pack; `pumice_core` stops elaboration with `$error` if a parameter
> asks for one ([§6.1](../ch06_configuration/01_build_config.md)).

---

## Compliance Profile

| Aspect | Support level |
|---|---|
| AXI4 (ARM IHI 0022) signal set | Full AW / W / B / AR / R |
| Burst types | INCR. FIXED and WRAP are answered with SLVERR |
| Transfer size | Full data width only (`AxSIZE` is ignored) |
| AXI4-Lite, AXI4-Stream, AXI5 | Not supported (control is the register cpuif) |

: Table 3.1.1: Compliance profile

## Data Width

The core's AXI data width is the DFI word, `DW = DRAM_BEAT_WIDTH * DFI_RATE`
(128 at the `pumice_top` defaults, 64 on the board: a 32-bit beat at
`DFI_RATE` 2). One AXI beat is one DFI word, and one DRAM burst is
`BURST_WORDS = BL_PUMICE / DFI_RATE` AXI beats (at least 1), where
`BL_PUMICE = DRAM_BL / (DRAM_BEAT_WIDTH / DRAM_DEVICE_WIDTH)`. At the defaults
a DRAM burst is four AXI beats; on the board (BL4 on a x16 device, 32-bit
beat) it is one.

A host at another width wraps the core in `pumice_top_geared`, which places
the formally verified `axi4_dwidth_converter_wr` / `_rd` between a
`HOST_AXI_DATA_WIDTH` slave and the `DW` core. `HOST_AXI_DATA_WIDTH == DW` is a
generate bypass, bit-identical to bare `pumice_top`; the board build is that
case (64 to 64).

**Hard width rule (elaboration-enforced).** `HOST_AXI_DATA_WIDTH : DW` must be
an exact power-of-two ratio. An `initial assert ... $fatal` in
`pumice_top_geared` fails elaboration and synthesis on any other pairing. The gear
ratio is the build's (`DFI_RATE`; `DFI_PHASE.gear_ratio` reports it,
read-only) and the burst length is a runtime CSR (`DFI_PHASE.bl`).

## Transfer Rules

- **INCR, any length.** Every `AxLEN` is legal, 0 included. The intake cuts a
  transfer into one record per page chunk it touches (the span over which the
  address map's bank and row are constant, set by `ADDR_MAP.bank_lsb`), and
  further at `REC_MAX_BURSTS` DRAM bursts. A record issues its DRAM bursts in
  column order.
- **Partial bursts.** A transfer need not start or end on a DRAM-burst
  boundary. The record carries the first and last requested beat; the write
  store pads the rest of the burst with zero strobes, and the read return drops
  the beats nobody asked for.
- **Sub-beat start addresses** align down to the beat; on writes `WSTRB`
  carries the bytes.
- **Full-width only.** `AxSIZE` is not read. A narrow transfer is treated as
  full width, so the host must issue full-width INCR (`NARROW_EN` = 0 is
  enforced).
- **Ignored fields.** `AxLOCK` (no exclusive access), `AxCACHE`, `AxPROT`,
  `AxREGION`. `AxQOS` is carried into the records but the BANK_PICK pick core
  does not use it.
- **User signals.** `awuser`, `wuser` and `aruser` are accepted and dropped;
  `buser` and `ruser` are driven 0.

## Backpressure

| Channel | `ready` drops when |
|---|---|
| AW | The skid is full: the split stage holds the skid head until the AW's last record is pushed, and a record waits for a free write-CAM record (`NUM_ENTRIES`) |
| W | W beats are taken only once their AW has pushed its first record; then the circular write-data pool (`N_SRAM_SLOTS` burst slots) must have room |
| AR | The skid is full: the split stage holds the skid head until the AR's last record is pushed, and a record waits for a free read-CAM record (`NUM_ENTRIES`) |
| B | Standard `bready` handshake |
| R | Standard `rready` handshake; the return FIFO holds the data |

: Table 3.1.2: Backpressure sources

The skids are `axi4_slave_wr` (AW 2, W 4, B 2) and `axi4_slave_rd` (AR 2, R 4).
A read takes its read-return entries when the pick core issues its bursts,
not at AR, so the number of read bursts in flight between issue and R is
bounded by `RD_RET_DEPTH`, separately from the record count.

## Response Ordering

- **B.** One B per AW, in AW order, released once the AW's last record has
  drained to the DRAM. Because the release queue is in AW order, Bs of
  different ids do not overtake each other either.
- **R.** The read return is a FIFO in issue order. The read CAM's same-id
  issue gate keeps reads of one id in AR order, so R is in AR order per id,
  each burst's beats in order, and RLAST on the AR's last beat. Reads of
  **different ids may interleave on R** at DRAM-burst granularity (AXI4-legal).
  A reader that assumes AR-order, uninterleaved R across ids is wrong.
- **Writes and reads** are not ordered against each other: a read issued after
  a write to the same address can be scheduled before it. A host that needs
  read-after-write must wait for the B.

## Timing Contract

| Path | Behaviour |
|---|---|
| `awvalid` to `awready` | One cycle when the skid has room |
| AW accept to first record in the CAM | Through the skid and the split stage, one record per cycle |
| Record to DRAM issue | Scheduler dependent (bank state, direction, refresh) |
| Last W beat to B | After the AW's last record drains (write data reaches the DFI), and after every earlier AW's B |
| `arvalid` to first R beat | DRAM access latency plus the DFI round trip (`t_rddata_en` and the PHY) |
| Successive R beats of one burst | One per `aclk` while `rready` is high |

: Table 3.1.3: Timing contract

`PERF_RD_LAT_SUM / PERF_RD_LAT_CNT` measures the mean AR-to-first-R latency on
a `PUMICE_PERF_CNT` build ([§4.2](../ch04_apb_config/02_csr_map.md)).

## Error Responses

| Condition | Response |
|---|---|
| FIXED or WRAP write | SLVERR on B, once the AW's W beats are drained (and dropped) and every earlier AW has had its B |
| FIXED or WRAP read | `len+1` SLVERR beats with RLAST, after every earlier read has finished |
| Any INCR transfer | OKAY. The DFI read aligner returns OKAY on every beat; there is no read-data error path |

: Table 3.1.4: Error responses

DECERR is never returned; the address space is monolithic.

**Traffic before init.** The AXI side does not stall until `init_done`:
records are accepted at reset and wait in the record store. The pick core's
demand path is gated by `init_done` on every build (`w_dmd_en = init_done_i`,
`common-ip/rtl/fub/mc_cmd_arb_bank.sv:1823-1824`; memory-controllers BUG-016,
fixed 2026-12-17, before which a `RESTART_QUIESCE` = 0 build let demand
commands fire between init commands), so traffic issued before
`STATUS.init_done` (or the `init_done_o` port) completes after it
(`dv/tests/top/test_pumice_init_demand_gate.py`). Software must still stop
traffic, and let every row close, before a `CTRL.init_force_restart` unless
the build has `RESTART_QUIESCE` and `CTRL.restart_quiesce_en` is set: a
non-quiescing restart with a row open loses writes (memory-controllers
BUG-018, open; [§5.1](../ch05_programming/01_initialization.md)).

## Other Ports on the Same Face

| Port | Purpose |
|---|---|
| `init_done_o` | Same signal as `STATUS.init_done` |
| `m_axil_mon_*` (AW / W / B of an AXI-Lite master, 64-bit data) | Ocelus packet writer on a `HAS_MON` build; idle otherwise |
| `mon_irq_o` | One pulse per Ocelus error record landed (`HAS_MON`) |

: Table 3.1.5: Other host-side ports

## Open Questions / Future Work

- **Narrow transfers.** The record store does not support them; a narrow host
  must sit behind a width converter that issues full-width INCR.
- **QoS.** `AxQOS` reaches the records but not the pick.
- **Wider USER.** User signals are single-bit and dropped.
- **Read-data errors.** The aligner has no error input; a PHY-side error would
  need a DFI error path.
