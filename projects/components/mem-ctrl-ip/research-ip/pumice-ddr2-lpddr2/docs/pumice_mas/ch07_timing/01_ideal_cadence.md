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

# Ideal Command Cadence

Every diagram on this page is generated (`design/gen_waves.py`) and rendered
(`design/render_waves.py`); none is drawn by hand. They define the cadence the
RTL is written to hit, so where a diagram and the RTL disagree, one of them is a
bug and the disagreement is the point.

**Operating point.** Nexys A7, DDR2-300 at aclk 75 MHz, DFI_RATE=2, BL4 on a x16
device with a 32-bit DRAM beat. That gives `BURST_WORDS = 1` DFI word per DRAM
burst (`BURST_WORDS` in `pumice_core.sv`), so **one column moves 8 bytes in one aclk cycle**
and the peak is 600 MB/s. Timing in aclk cycles: tCCD=1, tRCD=3, tRP=3, tRAS=4,
tRC=6, tWTR=2, tRTW=2, tRRD=2, tFAW=6, CL=3, CWL=2, t_rddata_en=6,
write_latency=0. These are the diagrams' illustrative timings; the board
host derives its own from the part and the clock.

> **Corrected 2026-09-10.** These diagrams previously declared tCCD=2 and drew a
> column every *other* cycle while captioned "~100% bus util", which cannot both
> be true. `pumice_core` clamps `t_ccd_i` up to `BURST_WORDS` (`w_t_ccd_eff`), which is 1
> here, and the board sustains ~572 MB/s read (571.3 on the 2026-09-10/14
> images, 572.3 re-measured on the post-sdpram-fix image of 2026-10-03 —
> `docs/char_results/FINDINGS_litedram_ab_2026-10-03.md`). A column every cycle
> is the ideal, and that is what these now show.

## Streaming

#### Waveform 7.1: Ideal open-page read stream

![Ideal open-page read stream](../assets/waves/01_open_read_stream.png)

IDEAL open-page READ stream: a column EVERY cycle (tCCD=1 at BL4/x16/32b beat), rvalid continuous after the t_rddata_en+CL fill. 8 B/cycle = 600 MB/s peak; the board measures 572.3 (95%) post-fix 2026-10-03 (571.3 pre-fix). No occupancy stall between same-bank columns -- the per-bank mask is AP-gated, so non-AP columns are spaced by tCCD alone.

#### Waveform 7.2: Ideal open-page write stream

![Ideal open-page write stream](../assets/waves/02_open_write_stream.png)

IDEAL open-page WRITE stream: a column EVERY cycle (tCCD=1), wready never drops. Board measures 570.3 MB/s = 95% of the 600 MB/s peak. Write data LEADS the command (rate-matched commit + CMD_DELAY); a WR held at the DFI for want of data stalls the whole in-order command stream behind it.

## Paying for a row

#### Waveform 7.3: Page miss: activate then column

![Page miss: activate then column](../assets/waves/03_page_miss_act_rd.png)

PAGE MISS: ACT then wait tRCD=3 before the first column. First-access latency only -- subsequent hits stream at tCCD (see open_read_stream).

#### Waveform 7.4: Page conflict: precharge, activate, column

![Page conflict: precharge, activate, column](../assets/waves/05_page_conflict_pre_act_rd.png)

PAGE CONFLICT: PRE (after tRAS) -> tRP -> ACT -> tRCD -> RD. Worst case; open-page avoids it on hits.

#### Waveform 7.5: Bank-parallel activates

![Bank-parallel activates](../assets/waves/04_bank_parallel_act.png)

CROSS-BANK ACT pipelining: one ACT per tRRD=2, capped at 4 per tFAW window. Their tRCDs overlap so columns from multiple banks are ready together -> the 4x.

## Maintenance

#### Waveform 7.6: Refresh insertion

![Refresh insertion](../assets/waves/06_refresh_insertion.png)

REFRESH: precharge-all -> REFab -> wait tRFC -> resume (re-ACT). The only maintenance bubble; postpone/pullin credits (TASK-001) move it out of demand windows.

## Pipelining and reordering

#### Waveform 7.7: The pick pipeline is latency, not rate

![The pick pipeline is latency, not rate](../assets/waves/07_pick_pipeline_ideal.png)

IDEAL pick pipeline: A, B, C, D advance one stage per cycle and one FIRES every cycle after the fill. Pipeline = LATENCY, not throughput. Drawn for the retired per-entry FR-FCFS core's three stages; BANK_PICK's pipe is decode, pick, fire (`LA` = 2), and the rule is the same: an occupancy mask that blocks B until A drains (1 per 4 cycles, the 2026-09 bug) must not exist; only the DRAM timers gate a fire.

#### Waveform 7.8: Same-bank columns in flight

![Same-bank columns in flight](../assets/waves/08_same_bank_outstanding_fix.png)

Same-bank columns in flight: several columns to one bank are outstanding at once, spaced only by tCCD; issue is not held until the previous column returns (the one-per-bank limit of 2026-09 held the bus near 15%). The return path must hold every read in flight: the return FIFO and the aligner are both sized `RD_RET_DEPTH`.

#### Waveform 7.9: Read return FIFO

![Read return FIFO](../assets/waves/12_rd_return_ring.png)

READ RETURN FIFO (`mc_rec_rd_return`, memory-controllers MC-043): a read record lives in the read CAM from its push until its last burst issues; each burst takes a return-FIFO entry when it ISSUES, and the DRAM answers in issue order, so R drains the FIFO head. The read CAM's same-id gate keeps one id in AR order (A's r0 before r2), and different ids interleave on R. Reads in flight are bounded by `RD_RET_DEPTH` (32 default, 64 on the board), not by `NUM_ENTRIES` (16): by Little's law depth x 8 B / round trip must exceed the 8 B/cycle bus.

#### Waveform 7.10: Ideal write drain

![Ideal write drain](../assets/waves/10_write_drain_pipeline_ideal.png)

IDEAL write drain: same-bank WR columns pipeline at tCCD; the write-data path stays shallow and keeps pace with the WR fires, write data streams, one B per AW. Drawn before the record store; the record store's pool of `N_SRAM_SLOTS` burst slots replaces the per-burst write CAM in the labels.

## Latencies and Pipeline Depths

| Quantity | Value | Source |
|---|---|---|
| Command release delay | `CMD_DELAY`; 0 = `5 + 2 * BURST_WORDS` (7 on the board, 13 at the default BL8 geometry). Write data must reach the DFI before its WRITE | `pumice_core` `CMD_DELAY_EFF` |
| Fast read release | After a write phase, once re-armed, commands skip the `CMD_DELAY` lead until the next WRITE (`SCHED_POLICY.fast_rd_release`, `.fast_rearm_span`) | `mc_cmd_release` |
| tCCD used | `max(tCCD, BURST_WORDS)` | `pumice_core` `w_t_ccd_eff` |
| tRTW used | `max(tRTW, t_rddata_en + ceil(DRAM_BL / DFI_RATE) - t_phy_wrlat)` | `pumice_top` (pumice BUG-014) |
| JEDEC timing CSRs | Exactly N MC cycles between the two commands, both bank and global timers | [§4.3](../ch04_apb_config/03_runtime_overrides.md) |
| Pick pipe (BANK_PICK) | Decode, pick, fire; `LA` = 2 (the bank timers' `BANK_LA` equals it), so a request reaches the fire stage the cycle its timer opens | `mc_cmd_arb_bank` |
| Read issue into the record store | 0 extra cycles; 1 with `RD_ISS_PIPE` = 1 (scheduler unchanged cycle for cycle) | `mc_axi4_rec_plane` |
| WRITE to write data | `t_phy_wrlat` `dfi_clk` cycles | `mc_dfi_wr_serializer` |
| READ to `dfi_rddata_en` | `t_rddata_en` `dfi_clk` cycles; the window lasts `RD_EN_CYC` | `mc_dfi_rd_aligner` |
| DFI crossing | Synchronous FIFOs at `DFI_CDC_EN` = 0 (board); Gray-pointer async FIFOs with `N_FLOP_CROSS` = 2 at 1 | `mc_dfi_cdc` |
| Reads in flight | `RD_RET_DEPTH` bursts, issue to R | `mc_rec_rd_return` |
| Records per direction | `NUM_ENTRIES` | `mc_rec_rd_cam`, `mc_rec_wr_cam` |
| Write data staged | `N_SRAM_SLOTS` DRAM bursts in the pool; 32 DFI words in the DFI write FIFO | `mc_rec_wr_cam`, `mc_dfi_2p1_plane` |
| DFI command FIFO | 32 words | `pumice_core` `DFI_CMD_FIFO_DEPTH` |

: Table 7.1.1: Latencies and pipeline depths

The board's measured read round trip, issue to R drain, is about 49 MC
cycles, which is why the board builds `RD_RET_DEPTH` = 64
([Waveform 7.12](02_performance_pathologies.md)).

## Regenerating

```bash
python3 design/gen_waves.py        # JSON, self-checking
python3 design/gen_write_path.py   # JSON for the write-path pair
python3 design/render_waves.py     # -> docs/pumice_mas/assets/waves/*.png
```

`design/check_waves.py` runs inside all three. WaveDrom renders a malformed
diagram without complaining -- a short `data` list leaves buses blank, ragged
rows render out of step, a long caption runs off the image -- so an unchecked
render is a picture of a bug. It found eleven real defects in this set when it
was first written, five of them labels attached to a logic level instead of a
bus slot, which silently shifts every label in that row onto the wrong segment.
