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


# `mc_store_cam` as pumice builds it

pumice's storage-plane is the record CAM storage-plane `mc_store_cam`, instance `u_store` in `pumice_core`. It keeps every accepted AXI4 request as records in two pooled CAMs and presents per-bank head records to the scheduler. The module itself (its blocks, ports, parameters, the record CAMs, the same-id gate, the head records, the live counts and `ins_hold_o`) is described once, in the shared chapter [The storage-plane: `mc_store_cam`](../../shared_mas/ch_store_cam/01_store_cam.md). This chapter holds only what is pumice's: the instance, the values pumice passes and why, and the pumice-side notes.

Citations are `file:line`, read in the working tree of 2026-12-27 (commit `ae51a748f` plus the single axi4-plane change of that day); the `core:N` numbers are those of 2026-12-28, after the scheduler settings file `pumice_sched_cfg.svh` was included in `pumice_core.sv`. `core:N` is `research-ip/pumice-ddr2-lpddr2/rtl/top/pumice_core.sv` and `sc:N` is `common-ip/rtl/macro/mc_store_cam.sv`. Paths are relative to `projects/components/mem-ctrl-ip/`.

## The instance in context

### Figure 8.1: pumice: the `mc_store_cam` instance between the axi4-plane, the scheduler plane and the DFI plane

![pumice: the mc_store_cam instance between the axi4-plane, the scheduler plane and the DFI plane](../assets/graphviz/54_pumice_store_cam_instance.png)

**Source:** [54_pumice_store_cam_instance.dot](../assets/graphviz/54_pumice_store_cam_instance.dot)

The axi4-plane is on top, the storage-plane in the middle, the scheduler plane and the DFI plane below. Records and padded W beats come down from the axi4-plane; one B per AW, one return entry per issued read burst and the two live counts go back up (green). The storage-plane gives the scheduler plane its head records and slot vectors and takes back the commit and issue of one burst at a time, with the scheduler's registered row image, block masks and winner bank. The write data leaves to the DFI plane. What is inside the storage-plane is in the shared chapter, Figures 9.1 to 9.6.

| Item | Where |
|---|---|
| Instance `u_store` of `mc_store_cam` | `core:920-1024` (parameters `core:921-940`, ports `core:942-1023`) |
| Record interface from `u_axi_plane` | `core:944-967`; the axi4-plane instance is `core:833-918` |
| Scheduler interface to `u_sched_plane` | `core:968-1015`; the scheduler side at `core:1249-1306` |
| Write data to `u_dfi_plane` | `core:1016-1020`; taken by the DFI plane at `core:1455-1457` |
| Stall events | `core:1021-1022`; `busy_o` is left open (`core:1023`) |
| Row image | Rank 0 of the bank timers: `w_bank_row_active[0]`, `w_bank_open_row[0]` (`core:990-991`) |
| Winner bank `iss_bank_i` | The scheduler's `cand_bank_o`, a flop (`core:1008`, `core:1306`) |
| `ins_hold_o` | To the scheduler's `ins_hold_i` (`core:1007`, `core:1299`) |
| Live counts `wr_live_o`, `rd_live_o` | To the axi4-plane's `agg_wr_live_i` / `agg_rd_live_i` (`core:966-967`, `core:915-916`) |

: Table 8.1: The `u_store` instance in `pumice_core`

The axi4-plane beside it is built with `RD_RETURN_RING` 0 and `NARROW_EN` 0 (`core:847`, `core:849`): pumice's issue order is AR order for each id, so the read return is the issue-order FIFO, and the axi4-plane's `rd_iss_valid_i` is tied to 0 (`core:912`; comment at `core:815-818`).

## The parameter values pumice passes

The board value column is the Nexys A7 build, resolved through `ddr2_char_top`, `ddr2_char_harness`, `ddr2_char_macro`, `pumice_top_geared`, `pumice_top` and `pumice_core`.

| `mc_store_cam` parameter | Passed | Board value | `pumice_core` default | Line | Why |
|---|---|---|---|---|---|
| `AXI_ID_WIDTH` | `IW` | 8 | - | `core:921` | The host port's id width |
| `AXI_DATA_WIDTH` | `DW` | 64 | 128 | `core:922`, `core:343` | One AXI beat is one DFI word |
| `NUM_BANKS` | `NUM_BANKS` | 8 | 8 | `core:923`, `core:51` | The device |
| `ROW_WIDTH` | `ROW_WIDTH` | 13 | 14 | `core:924`, `core:52` | The device on the board (`ddr2_char_macro.sv:105`) |
| `COL_WIDTH` | `COL_WIDTH` | 10 | 10 | `core:925`, `core:53` | The device |
| `AXI_BEATS_PER_BURST` | `BURST_WORDS` | 1 | 4 | `core:929`, `core:332` | A CAM burst is `BURST_WORDS` DFI words (`core:926-928`) |
| `COL_STRIDE` | `REC_COL_STRIDE` | 4 | 8 | `core:930`, `core:631` | The columns one CAM burst covers |
| `NUM_ENTRIES` | `CAM_N` = `NUM_ENTRIES` | 16 | 16 | `core:931`, `core:582`, `core:62` | The pool per direction (memory-controllers MC-031) |
| `REC_MAX_BURSTS` | `REC_MAX_BURSTS` | 255 | 255 | `core:932`, `core:63-67` | The longest burst the host side issues at the shipping geometry; longer AXI bursts are cut into more records, so it only sizes counters |
| `FAIR_OLD_AGE` | `REC_FAIR_AGE` | 2048 | 2048 | `core:933`, `core:68-71` | The streak cap's age gate, sized above the suite's longest normal wait (1,303 cycles, 2026-12-12) |
| `N_SRAM_SLOTS` | `CAM_SRAM_N` = `N_SRAM_SLOTS` | 16 | `NUM_ENTRIES` | `core:934`, `core:583`, `core:82` | Write-data burst slots; a separate size from the record count |
| `AGE_WIDTH` | `AGE_WIDTH` | 16 | 16 | `core:935`, `core:299` | Age counter and stamp |
| `CAM_LOOKUP` | `HR_LOOKUP` = `CAM_LOOKUP` | row-hit lane | row-hit lane | `core:936`, `core:615`, `core:161` | The pick reads the per-bank oldest row hit (pumice TASK-063) |
| `BANK_CNT` | 1 | 1 | - | `core:937` | The per-bank counts are built |
| `ISS_FROM_BANK` | 1 | 1 | - | `core:938` | The pick core with the record lock drives the winner bank (MC-043 timing round 4) |
| `AGG_DEPTH` | `AGG_DEPTH` | 0 | 0 | `core:939`, `core:72-76` | No aggregation CAM in the axi4-plane |
| `RD_ISS_PIPE` | `RD_ISS_PIPE` | 0 | 0 | `core:940`, `core:77-81` | The read issue is not registered (MC-048) |
| `HR_ISS_OH`, `HR_GS_REG`, `HR_INS_TOT` | not passed | 1, 1, 1 | - | `sc:91-96` | The module defaults (MC-049) |

: Table 8.2: `u_store` parameters as pumice passes them

The board values of `NUM_ENTRIES` and `N_SRAM_SLOTS` come from the harness defaults `WR_CAM_DEPTH` = 16 and `N_SRAM_SLOTS` = `WR_CAM_DEPTH` (`projects/fpga-systems/NexysA7/mem-ctrl-ip-ddr2/build-perf/rtl/ddr2_char_harness.sv:42-43`).

The sizes that follow on the board build, from the expressions of the shared chapter's Table 9.2:

| Derived value | Board value | Meaning |
|---|---|---|
| `PTRW` | 4 | Slot index width |
| `CNTW` | 5 | Per-bank count and live-count width |
| `LW` | 8 | Bursts-left width |
| `BCW` | 1 | Beat-in-burst width |
| `AHW` | 12 | Read CAM `r_ahead` width |
| `PW` | 13 | Write stream position width |
| `B_Q_DEPTH` | 32 | B release queue entries |
| `FQW` | 12 | Fill queue item, `{entry, left}` |
| `MW` | 72 | Write-beat RAM word, `{strb, data}` |
| `r_mem` | 16 words of 72 bits | Write-beat RAM |
| Read CAM `ISS_OH` / `ISS_REG` / `TOT_SPLIT` / `HAS_MLAST` | 1 / 0 / 1 / 0 | From `ISS_FROM_BANK`, `RD_ISS_PIPE`, `HR_INS_TOT`, `AGG_DEPTH > 0` |
| Head records `ISS_OH_REG` | 1 (both) | `HR_ISS_OH && ISS_FROM_BANK` |
| Head records `GS_HIT_REG` | 0 write, 1 read | Registered gate-soon guard, read only |

: Table 8.3: Derived sizes on the pumice board build

With one 64-bit AXI beat per DRAM burst, a read record's `skip` and `keep` are always 0 on the board, and no write burst is ever partial, so the axi4-plane's padder adds no beats.

`pumice_core` stops elaboration for every setting this storage-plane does not build: a scheduler core other than BANK_PICK, the other store selections, write or read merging, snarf, the narrow pack, and a read return other than the per-id issue-order FIFO (`core:584-603`).

## CSR fields that reach the storage-plane

| Register | Field | Reset | Reaches |
|---|---|---|---|
| `SCHED_POLICY` (0x068) | `age_thresh[23:16]` | 0 | `sched_age_thresh_i` (`core:968`), to both CAMs: `age_exceed` at `age_thresh` x 16 cycles; 0 turns it off |
| `SCHED_BANK_CNT_RD0..3` (0x1B0-0x1BC) | per-bank counts | - | Read-only view of `rd_bank_cnt_o` |
| `SCHED_BANK_CNT_WR0..3` (0x1C0-0x1CC) | per-bank counts | - | Read-only view of `wr_bank_cnt_o` |
| `SCHED_FAIR_CFG` (0x1AC) | streak cap | - | Indirect: the scheduler's cap returns the block masks to the head records (the scheduler chapter) |
| `STORE_STATS_MERGE` (0x18C), `STORE_STATS_RD_MERGE` (0x190) | merge counts | - | Read 0 on pumice: no merge is built |
| `AGG` (0x07C) | enable, age, bypass, idle | - | Read only when `AGG_DEPTH > 0`: inert on the board |

: Table 8.4: CSR fields that reach `u_store`

Source: `common-ip/regs/mc_sched_csr.rdl` (`age_thresh` at `:121-124`, the shared scheduler register block), instanced as `SCHED_POLICY` in `research-ip/pumice-ddr2-lpddr2/rtl/macro/pumice_csr.rdl` (`:678-684`, reset 0); `pumice_top.sv:502`. The other register offsets are as the Registers chapter gives them; this chapter did not re-read their RDL lines.

## pumice-side notes

- **QoS.** `wr_sch_qos_o` and `rd_sch_qos_o` are stored and exported by the CAMs and read by nothing in pumice's scheduler: `mc_scheduler_plane.sv:1727-1737` sinks them.
- **`age_exceed` is off out of reset.** `SCHED_POLICY.age_thresh` resets to 0. The host has a setter (`projects/fpga-systems/NexysA7/mem-ctrl-ip-ddr2/build-perf/host/pumice_device.py`), and the characterization flow programs the RDL reset value unless a configuration says otherwise; the one configuration that sets it is `age_thr`, with 8 (`pumice_char.py` in the same directory). So `age_exceed` is off in every other board run.
- **Restart quiesce.** `core:1052` counts in-flight writes on `w_wr_commit_rdy` (`wr_commit_ready_o`, the decision-time predicate, `core:1011`) while the write CAM fires on `wr_commit_ready_now_o`. `RESTART_QUIESCE` defaults to 0, so the counter is not built by default. If the two predicates differ in a cycle, the quiesce count is off by one burst on a `RESTART_QUIESCE` 1 build; no simulation of that build exists.

## Open questions and stale comments

1. `ddr2_char_macro.sv:109-113` (`projects/fpga-systems/NexysA7/mem-ctrl-ip-ddr2/ddr2_char_framework/rtl/`) says N = 8 is the board point and that the harness passes 8; the parameter on the next line is 16 and the harness default is 16.
2. "Ring" names survive in pumice's tops for what is a return FIFO: "return ring" at `pumice_top_geared.sv:122`. (granite and gabbro do build a return ring, and keep it.)
3. The `SCHED_BANK_CNT_*` descriptions in the RDL say the lanes read 0 "on a build without HEAD_REC_STORE"; on pumice they are live.
4. The board values in Tables 8.2 and 8.3 were resolved through the rig's parameter chain before the single axi4-plane change and were not re-elaborated for this chapter; the parameters that set them did not change name or default in `pumice_core`.
