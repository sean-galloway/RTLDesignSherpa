<!---
Markdown description for SystemRDL register map.

Don't override. Generated from: $root
-->

## pumice_csr address map

- Absolute Address: 0x0
- Base Offset: 0x0
- Size: 0xFF8

<p>Configuration and observation registers for the DDR2/LPDDR2 controller</p>

|Offset|       Identifier      |                     Name                     |
|------|-----------------------|----------------------------------------------|
| 0x000|          CTRL         |               Control Register               |
| 0x004|         STATUS        |                Status Register               |
| 0x008|     STATUS_HISTORY    |                Status History                |
| 0x010| TIMINGS_RC_RCD_RP_RAS |       Timings: tRC / tRCD / tRP / tRAS       |
| 0x014|    TIMINGS_RFC_REFI   |             Timings: tRFC / tREFI            |
| 0x018|TIMINGS_RRD_FAW_WTR_CCD|      Timings: tRRD / tFAW / tWTR / tCCD      |
| 0x01C|   TIMINGS_CL_CWL_WR   |       Timings: CL / CWL / tWR / tRFCpb       |
| 0x020|          MR0          |                Mode Register 0               |
| 0x024|          MR1          |                Mode Register 1               |
| 0x028|          MR2          |                Mode Register 2               |
| 0x02C|          MR3          |                Mode Register 3               |
| 0x030|  PASR_BANK_MASK_RANK0 |             PASR Bank Mask Rank 0            |
| 0x034|  PASR_SEG_MASK_RANK0  |           PASR Segment Mask Rank 0           |
| 0x038|   TEMP_DERATE_RANK0   |           Temperature Derate Rank 0          |
| 0x040|      SCHED_TUNING     |               Scheduler Tuning               |
| 0x048|     REFRESH_TUNING    |                Refresh Tuning                |
| 0x04C|        ADDR_MAP       |                  Address Map                 |
| 0x050|      INIT_TUNING      |                  Init Tuning                 |
| 0x054|    TIMINGS_RTP_RTW    |             Timings: tRTP / tRTW             |
| 0x058|      INIT_TIMING0     |         Init Timing 0: tINIT / tDLLK         |
| 0x05C|      INIT_TIMING1     |    Init Timing 1: tMRD / tRP / tRFC (init)   |
| 0x060|       DFI_PHASE       |          DFI Command Phase Placement         |
| 0x064|       PHY_TIMING      |     PHY / DFI data timing + memory config    |
| 0x068|      SCHED_POLICY     |               Scheduler Policy               |
| 0x06C|      SCHED_WR_WM      |          Scheduler Write Watermarks          |
| 0x070|    PAGE_POLICY_CFG    |              Page Policy Config              |
| 0x074|    PAGE_TIMEOUT_CFG   |              Page Timeout Config             |
| 0x078|     TIMINGS_RP_AP     |  Timings: auto-precharge tRP per column path |
| 0x07C|          AGG          |                      AGG                     |
| 0x080|     OBS_ROW_HIT[0]    |         Per-Bank Row Hit Observation         |
| 0x084|     OBS_ROW_HIT[1]    |         Per-Bank Row Hit Observation         |
| 0x088|     OBS_ROW_HIT[2]    |         Per-Bank Row Hit Observation         |
| 0x08C|     OBS_ROW_HIT[3]    |         Per-Bank Row Hit Observation         |
| 0x090|     OBS_ROW_HIT[4]    |         Per-Bank Row Hit Observation         |
| 0x094|     OBS_ROW_HIT[5]    |         Per-Bank Row Hit Observation         |
| 0x098|     OBS_ROW_HIT[6]    |         Per-Bank Row Hit Observation         |
| 0x09C|     OBS_ROW_HIT[7]    |         Per-Bank Row Hit Observation         |
| 0x0A0|        CAL_CTRL       |              Calibration Control             |
| 0x0A4|    CAL_ZQ_INTERVAL    |                  ZQ Interval                 |
| 0x0A8|     CAL_ZQ_TIMING     |              ZQ Post-Grant Hold              |
| 0x0AC|    CAL_TRAIN_TIMING   |                Training Timing               |
| 0x0B0|   CAL_MRR32_DATA[0]   |              MRR32 Captured Data             |
| 0x0B4|   CAL_MRR32_DATA[1]   |              MRR32 Captured Data             |
| 0x0B8|   CAL_MRR32_DATA[2]   |              MRR32 Captured Data             |
| 0x0BC|   CAL_MRR32_DATA[3]   |              MRR32 Captured Data             |
| 0x0E0|   CAL_MRR40_DATA[0]   |              MRR40 Captured Data             |
| 0x0E4|   CAL_MRR40_DATA[1]   |              MRR40 Captured Data             |
| 0x0E8|   CAL_MRR40_DATA[2]   |              MRR40 Captured Data             |
| 0x0EC|   CAL_MRR40_DATA[3]   |              MRR40 Captured Data             |
| 0x0F0|       CAL_STATUS      |              Calibration Status              |
| 0x140|        REF_CTRL       |             Refresh Mode Control             |
| 0x144|     REF_TIMING_PB     |            Per-Bank Refresh Timing           |
| 0x148|     PAGE_STATS_HIT    |   Page Stats: Column Ops (misnamed 'Hits')   |
| 0x14C|    PAGE_STATS_MISS    |              Page Stats: Misses              |
| 0x150|    PAGE_STATS_EMPTY   |              Page Stats: Empties             |
| 0x154|    SCHED_STATS_ACT    |            Sched Stats: Activates            |
| 0x158|    SCHED_STATS_PRE    |            Sched Stats: Precharges           |
| 0x15C|     REF_STATS_REF     |           Refresh Stats: Refreshes           |
| 0x160|        STALL_BP       |            Stall: DFI backpressure           |
| 0x164|     STALL_REFRESH     |                Stall: refresh                |
| 0x168|    STALL_TURNAROUND   |             Stall: bus turnaround            |
| 0x16C|       STALL_TCCD      |             Stall: column spacing            |
| 0x170|     STALL_ACTLIMIT    |          Stall: activate rate limit          |
| 0x174|    STALL_BANKTIMER    |             Stall: per-bank timer            |
| 0x178|      STALL_NOREQ      |            Stall: nothing pending            |
| 0x17C|   REF_STATS_REF_BUSY  |     Refresh Stats: Refreshes with demand     |
| 0x180|       LP_MR1_OP       |              LPDDR2 MR1 OP Data              |
| 0x184|       LP_MR2_OP       |              LPDDR2 MR2 OP Data              |
| 0x188|       LP_MR3_OP       |              LPDDR2 MR3 OP Data              |
| 0x18C|   STORE_STATS_MERGE   |           Store Stats: Write Merges          |
| 0x190|  STORE_STATS_RD_MERGE |           Store Stats: Read Merges           |
| 0x1AC|     SCHED_FAIR_CFG    |          Scheduler Fairness (MC-037)         |
| 0x1B0|   SCHED_BANK_CNT_RD0  |        Scheduler: Per-Bank CAM Entries       |
| 0x1B4|   SCHED_BANK_CNT_RD1  |        Scheduler: Per-Bank CAM Entries       |
| 0x1B8|   SCHED_BANK_CNT_RD2  |        Scheduler: Per-Bank CAM Entries       |
| 0x1BC|   SCHED_BANK_CNT_RD3  |        Scheduler: Per-Bank CAM Entries       |
| 0x1C0|   SCHED_BANK_CNT_WR0  |        Scheduler: Per-Bank CAM Entries       |
| 0x1C4|   SCHED_BANK_CNT_WR1  |        Scheduler: Per-Bank CAM Entries       |
| 0x1C8|   SCHED_BANK_CNT_WR2  |        Scheduler: Per-Bank CAM Entries       |
| 0x1CC|   SCHED_BANK_CNT_WR3  |        Scheduler: Per-Bank CAM Entries       |
| 0x1D0|    SCHED_DIR_ADAPT    |     Scheduler: Adaptive Direction Switch     |
| 0x1D4|    SCHED_DIR_STARVE   |Scheduler: Adaptive Direction Starvation Bound|
| 0x200|        MON_CTRL       |                Ocelus: Control               |
| 0x204|   MON_LATENCY_THRESH  |           Ocelus: Latency Threshold          |
| 0x208|       MON_ROUTE       |            Ocelus: Packet Routing            |
| 0x20C|      MON_CORE_EV      |            Ocelus: Internal Events           |
| 0x210|     MON_BASE_ADDR     |           Ocelus: Trace Window Base          |
| 0x214|     MON_LIMIT_ADDR    |          Ocelus: Trace Window Limit          |
| 0x218|   MON_ERR_BASE_ADDR   |           Ocelus: Error Window Base          |
| 0x21C|   MON_ERR_LIMIT_ADDR  |          Ocelus: Error Window Limit          |
| 0x220|     MON_WATERMARK     |           Ocelus: Flush Watermarks           |
| 0x224|     MON_ERR_STATUS    |             Ocelus: Error Records            |
| 0x228|      MON_RD_STATS     |          Ocelus: Read Monitor Stats          |
| 0x22C|      MON_WR_STATS     |          Ocelus: Write Monitor Stats         |
| 0x230|     MON_CORE_STATS    |         Ocelus: Internal Event Stats         |
| 0x300|       PERF_CTRL       |          Performance Counter Control         |
| 0x304|       PERF_INFO       |           Performance Counter Build          |
| 0x308|     PERF_CYCLES_LO    |                PERF_CYCLES_LO                |
| 0x30C|     PERF_CYCLES_HI    |                PERF_CYCLES_HI                |
| 0x310|      PERF_CMD_RD      |                  PERF_CMD_RD                 |
| 0x314|      PERF_CMD_RDA     |                 PERF_CMD_RDA                 |
| 0x318|      PERF_CMD_WR      |                  PERF_CMD_WR                 |
| 0x31C|      PERF_CMD_WRA     |                 PERF_CMD_WRA                 |
| 0x320|      PERF_CMD_ACT     |                 PERF_CMD_ACT                 |
| 0x324|      PERF_CMD_PRE     |                 PERF_CMD_PRE                 |
| 0x328|      PERF_ROW_HIT     |                 PERF_ROW_HIT                 |
| 0x32C|     PERF_ROW_EMPTY    |                PERF_ROW_EMPTY                |
| 0x330|   PERF_ROW_CONFLICT   |               PERF_ROW_CONFLICT              |
| 0x334|     PERF_AR_STALL     |                 PERF_AR_STALL                |
| 0x338|  PERF_RDQ_OCC_SUM_LO  |              PERF_RDQ_OCC_SUM_LO             |
| 0x33C|  PERF_RDQ_OCC_SUM_HI  |              PERF_RDQ_OCC_SUM_HI             |
| 0x340|    PERF_RDQ_OCC_MAX   |               PERF_RDQ_OCC_MAX               |
| 0x344|   PERF_RD_LAT_SUM_LO  |              PERF_RD_LAT_SUM_LO              |
| 0x348|   PERF_RD_LAT_SUM_HI  |              PERF_RD_LAT_SUM_HI              |
| 0x34C|    PERF_RD_LAT_CNT    |                PERF_RD_LAT_CNT               |
| 0xFF0|           ID          |                   Module ID                  |
| 0xFF4|         BUILD         |                  Build Hash                  |

### CTRL register

- Absolute Address: 0x0
- Base Offset: 0x0
- Size: 0x4

<p>Init / power / soft-reset request bits</p>

|Bits|     Identifier     |Access|Reset|Name|
|----|--------------------|------|-----|----|
|  0 |     init_start     |  rw  | 0x0 |  — |
|  1 | init_force_restart |  rw  | 0x0 |  — |
| 3:2|      RSVD_3_2      |   r  | 0x0 |  — |
|  4 |  pwr_req_low_power |  rw  | 0x0 |  — |
|  5 |     pwr_req_dpd    |  rw  | 0x0 |  — |
|  6 |   pwr_req_active   |  rw  | 0x0 |  — |
|  7 |pwr_req_self_refresh|  rw  | 0x0 |  — |
|  8 | restart_quiesce_en |  rw  | 0x0 |  — |
|30:9|      RSVD_30_9     |   r  | 0x0 |  — |
| 31 |     soft_reset     |  rw  | 0x0 |  — |

#### init_start field

<p>Not wired in pumice: pumice_top does not read this field (init runs from reset; a re-init is init_force_restart). Stores the written value only.</p>

#### init_force_restart field

<p>Write 1 to force re-init even mid-sequence</p>

#### RSVD_3_2 field

<p>Reserved</p>

#### pwr_req_low_power field

<p>Request power-down state</p>

#### pwr_req_dpd field

<p>Request DPD (LPDDR2 only)</p>

#### pwr_req_active field

<p>Request return to ACTIVE</p>

#### pwr_req_self_refresh field

<p>Request self-refresh</p>

#### restart_quiesce_en field

<p>1 = a CTRL.init_force_restart QUIESCES first (RESTART_QUIESCE
builds; memory-controllers MC-041, scoria TASK-012 parity):
init_done drops, demand stops, the pick core closes every
open bank through its normal PRE path, issued reads return
and committed writes drain, and only then does the DDR2 /
LPDDR2 init chain re-run. Queued transactions are kept and
complete after the re-init. Sampled on the restart edge.
Inert unless pumice_top is built with RESTART_QUIESCE = 1
(default 0). 0 (reset) = the restart re-runs the init chain
at once: restart only an idle, precharged controller.</p>

#### RSVD_30_9 field

<p>Reserved</p>

#### soft_reset field

<p>Not wired in pumice: pumice_top does not read this field, so a write resets nothing. Stores the written value (not self-clearing).</p>

### STATUS register

- Absolute Address: 0x4
- Base Offset: 0x4
- Size: 0x4

<p>Init / power / version status</p>

| Bits|  Identifier |Access|Reset|Name|
|-----|-------------|------|-----|----|
|  0  |  init_done  |   r  |  —  |  — |
|  1  |  init_error |   r  |  —  |  — |
| 3:2 |   RSVD_3_2  |   r  | 0x0 |  — |
| 7:4 | power_state |   r  |  —  |  — |
|  8  | pasr_active |   r  |  —  |  — |
| 15:9|  RSVD_15_9  |   r  | 0x0 |  — |
|23:16|init_step_dbg|   r  |  —  |  — |
|30:24|  RSVD_30_24 |   r  | 0x0 |  — |
|  31 |version_match|   r  |  —  |  — |

#### init_done field

<p>Init complete</p>

#### init_error field

<p>Init error</p>

#### RSVD_3_2 field

<p>Reserved</p>

#### power_state field

<p>Current power-state FSM state (encoded)</p>

#### pasr_active field

<p>LPDDR2: PASR mask is non-zero</p>

#### RSVD_15_9 field

<p>Reserved</p>

#### init_step_dbg field

<p>Current init step number (for bring-up)</p>

#### RSVD_30_24 field

<p>Reserved</p>

#### version_match field

<p>Build matches expected version</p>

### STATUS_HISTORY register

- Absolute Address: 0x8
- Base Offset: 0x8
- Size: 0x4

<p>Last 8 power-state transitions, 4 bits each. Most recent in [3:0].</p>

|Bits|Identifier|Access|Reset|Name|
|----|----------|------|-----|----|
|31:0|  history |   r  |  —  |  — |

#### history field

<p>8 x 4-bit power-state history</p>

### TIMINGS_RC_RCD_RP_RAS register

- Absolute Address: 0x10
- Base Offset: 0x10
- Size: 0x4

<p>Packed core per-bank JEDEC windows, in MC (controller) cycles.
EVERY JEDEC timing field in this map is a count of MC cycles of
COMMAND SPACING: a window programmed to N is enforced as exactly
N cycles between the two commands (JEDEC-exact). The bank
windows have been exact since MC-003 (2026-10-17); the global
windows (tRRD, tCCD, tWTR, tRTW) were enforced as N+1 until
memory-controllers BUG-004 (2026-11-18), which pumice TASK-034
had documented and kept. Pinned by proof: formal/mc_common/
{mc_bank_timer,mc_global_timers} forbid opening before N and
carry c_*_exact covers that reach N. Program the JEDEC value
from the part datasheet (the host's phase margin included);
do not add or subtract a cycle for the block.</p>

| Bits|Identifier|Access|Reset|Name|
|-----|----------|------|-----|----|
| 7:0 |    tRC   |  rw  | 0x3C|  — |
| 15:8|   tRCD   |  rw  | 0xF |  — |
|23:16|    tRP   |  rw  | 0xF |  — |
|31:24|   tRAS   |  rw  | 0x28|  — |

#### tRC field

<p>tRC -- MC cycles of command spacing, enforced as exactly N</p>

#### tRCD field

<p>tRCD -- MC cycles of command spacing, enforced as exactly N</p>

#### tRP field

<p>tRP -- MC cycles of command spacing, enforced as exactly N</p>

#### tRAS field

<p>tRAS -- MC cycles of command spacing, enforced as exactly N</p>

### TIMINGS_RFC_REFI register

- Absolute Address: 0x14
- Base Offset: 0x14
- Size: 0x4

<p>Refresh interval and recovery</p>

| Bits|Identifier|Access|Reset|Name|
|-----|----------|------|-----|----|
| 15:0|   tRFC   |  rw  | 0x10|  — |
|31:16|   tREFI  |  rw  |0x79E|  — |

#### tRFC field

<p>tRFC (or tRFCab)</p>

#### tREFI field

<p>tREFI</p>

### TIMINGS_RRD_FAW_WTR_CCD register

- Absolute Address: 0x18
- Base Offset: 0x18
- Size: 0x4

<p>Inter-bank + bus turn-around</p>

| Bits|Identifier|Access|Reset|Name|
|-----|----------|------|-----|----|
| 7:0 |   tRRD   |  rw  | 0x6 |  — |
| 15:8|   tFAW   |  rw  | 0x23|  — |
|23:16|   tWTR   |  rw  | 0x4 |  — |
|31:24|   tCCD   |  rw  | 0x4 |  — |

#### tRRD field

<p>tRRD -- MC cycles of command spacing, enforced as exactly N</p>

#### tFAW field

<p>tFAW -- MC cycles; at most 4 ACTs per rank in the window</p>

#### tWTR field

<p>tWTR -- MC cycles of command spacing, enforced as exactly N</p>

#### tCCD field

<p>tCCD -- MC cycles of command spacing, enforced as exactly N</p>

### TIMINGS_CL_CWL_WR register

- Absolute Address: 0x1C
- Base Offset: 0x1C
- Size: 0x4

<p>CAS latencies + write recovery + LPDDR2 per-bank tRFC</p>

| Bits|Identifier|Access|Reset|Name|
|-----|----------|------|-----|----|
| 7:0 |    CL    |  rw  | 0x6 |  — |
| 15:8|    CWL   |  rw  | 0x4 |  — |
|23:16|    tWR   |  rw  | 0xF |  — |
|31:24|  tRFCpb  |  rw  | 0x46|  — |

#### CL field

<p>CAS latency</p>

#### CWL field

<p>CAS write latency</p>

#### tWR field

<p>Write recovery (tWR, from end of burst) -- MC cycles of command spacing, enforced as exactly N</p>

#### tRFCpb field

<p>LPDDR2 per-bank tRFC</p>

### MR0 register

- Absolute Address: 0x20
- Base Offset: 0x20
- Size: 0x4

<p>MR0 base value loaded during the init MRS chain (low 16 bits).
Default 0x433 is DDR2 BL8/CL3/tWR3. The init FSM ORs in the DLL
reset bit for the first MR0 load. Runtime-writable so software can
retune the mode register AND sweep the value to defeat an
arbitrary board A-lane mapping on MRS commands: write MRx.VAL then
pulse CTRL.init_force_restart.</p>

| Bits|Identifier|Access|Reset|Name|
|-----|----------|------|-----|----|
| 15:0|    VAL   |  rw  |0x433|  — |
|31:16|   RSVD   |   r  | 0x0 |  — |

#### VAL field

<p>MR0 value, DDR2 BL8/CL3/tWR3 default</p>

#### RSVD field

<p>Reserved</p>

### MR1 register

- Absolute Address: 0x24
- Base Offset: 0x24
- Size: 0x4

<p>MR1 value loaded during init (low 16 bits)</p>

| Bits|Identifier|Access|Reset|Name|
|-----|----------|------|-----|----|
| 15:0|    VAL   |  rw  | 0x0 |  — |
|31:16|   RSVD   |   r  | 0x0 |  — |

#### VAL field

<p>MR1 value</p>

#### RSVD field

<p>Reserved</p>

### MR2 register

- Absolute Address: 0x28
- Base Offset: 0x28
- Size: 0x4

<p>MR2 value loaded during init (low 16 bits)</p>

| Bits|Identifier|Access|Reset|Name|
|-----|----------|------|-----|----|
| 15:0|    VAL   |  rw  | 0x0 |  — |
|31:16|   RSVD   |   r  | 0x0 |  — |

#### VAL field

<p>MR2 value</p>

#### RSVD field

<p>Reserved</p>

### MR3 register

- Absolute Address: 0x2C
- Base Offset: 0x2C
- Size: 0x4

<p>MR3 value loaded during init (low 16 bits)</p>

| Bits|Identifier|Access|Reset|Name|
|-----|----------|------|-----|----|
| 15:0|    VAL   |  rw  | 0x0 |  — |
|31:16|   RSVD   |   r  | 0x0 |  — |

#### VAL field

<p>MR3 value</p>

#### RSVD field

<p>Reserved</p>

### PASR_BANK_MASK_RANK0 register

- Absolute Address: 0x30
- Base Offset: 0x30
- Size: 0x4

<p>LPDDR2 PASR per-bank mask for rank 0 (MR16). Bit N=1 masks bank N.</p>

|Bits|Identifier|Access|Reset|Name|
|----|----------|------|-----|----|
| 7:0|pasr_banks|  rw  | 0x0 |  — |
|31:8|   RSVD   |   r  | 0x0 |  — |

#### pasr_banks field

<p>Bank mask</p>

#### RSVD field

<p>Reserved</p>

### PASR_SEG_MASK_RANK0 register

- Absolute Address: 0x34
- Base Offset: 0x34
- Size: 0x4

<p>LPDDR2 PASR segment mask for rank 0</p>

|Bits|Identifier|Access|Reset|Name|
|----|----------|------|-----|----|
| 7:0| pasr_segs|  rw  | 0x0 |  — |
|31:8|   RSVD   |   r  | 0x0 |  — |

#### pasr_segs field

<p>Segment mask</p>

#### RSVD field

<p>Reserved</p>

### TEMP_DERATE_RANK0 register

- Absolute Address: 0x38
- Base Offset: 0x38
- Size: 0x4

<p>LPDDR2 MR4 temperature class for rank 0</p>

|Bits|Identifier|Access|Reset|Name|
|----|----------|------|-----|----|
| 1:0|temp_class|   r  |  —  |  — |
|31:2|   RSVD   |   r  | 0x0 |  — |

#### temp_class field

<p>00 = nominal, 01 = 2x refresh, 10 = 4x refresh</p>

#### RSVD field

<p>Reserved</p>

### SCHED_TUNING register

- Absolute Address: 0x40
- Base Offset: 0x40
- Size: 0x4

<p>RETIRED 2026-09-09. lookahead_active / force_inorder / age_max_runtime / txn_queue_high_water / lookahead_max_obs belonged to the pre-rearchitecture scheduler; nothing has consumed them since the CAM+arbiter scheduler (pumice_scheduler_plane) landed, so a write here was a silent no-op. Scheduling is the BANK_PICK core on the record store (pumice's only core since MC-043), so there is no lookahead window to size. The address is kept so the map does not shift.</p>

|Bits|Identifier|Access|Reset|Name|
|----|----------|------|-----|----|
|31:0|   RSVD   |   r  | 0x0 |  — |

#### RSVD field

<p>Reserved (retired scheduler knobs)</p>

### REFRESH_TUNING register

- Absolute Address: 0x48
- Base Offset: 0x48
- Size: 0x4

<p>Page-policy override. The refresh fields that lived here (refpb_policy_or, refresh_defer_active, zqcs_freq_hz) were retired 2026-09-09: refresh mode and the JEDEC postpone/pull-in credits are REF_CTRL, and no ZQCS engine consumed the interval. The address is kept so the map does not shift.</p>

| Bits|  Identifier  |Access|Reset|Name|
|-----|--------------|------|-----|----|
| 1:0 |   RSVD_1_0   |   r  | 0x0 |  — |
| 3:2 |page_policy_or|  rw  | 0x0 |  — |
| 15:4|   RSVD_15_4  |   r  | 0x0 |  — |
|31:16|  RSVD_31_16  |   r  | 0x0 |  — |

#### RSVD_1_0 field

<p>Reserved (was refpb_policy_or; see REF_CTRL.mode)</p>

#### page_policy_or field

<p>00=build-time, 01=OPEN, 10=CLOSE, 11=reserved (was HYBRID; maps to build default)</p>

#### RSVD_15_4 field

<p>Reserved (was refresh_defer_active; see REF_CTRL.postpone_limit)</p>

#### RSVD_31_16 field

<p>Reserved (was zqcs_freq_hz; no ZQCS engine)</p>

### ADDR_MAP register

- Absolute Address: 0x4C
- Base Offset: 0x4C
- Size: 0x4

<p>AXI-address -&gt; {rank,row,bank,col} mapping. bank_lsb is where the
bank field sits in the (byte-offset-stripped) word address; the
column fills below (col_lo) and above (col_hi) it, row/rank stack
above. ROW_MAJOR / BANK_INTERLEAVE / XOR_HASH are just settings of
this register (no separate scheme selector). See addr_mapper.sv.</p>

| Bits|Identifier|Access|Reset|Name|
|-----|----------|------|-----|----|
| 4:0 | bank_lsb |  rw  | 0xA |  — |
| 7:5 | RSVD_7_5 |   r  | 0x0 |  — |
|  8  |  hash_en |  rw  | 0x0 |  — |
| 15:9| RSVD_15_9|   r  | 0x0 |  — |
|23:16| hash_seed|  rw  | 0x0 |  — |
|31:24|RSVD_31_24|   r  | 0x0 |  — |

#### bank_lsb field

<p>Bank field LSB in the word address (=COL_WIDTH -&gt; ROW_MAJOR)</p>

#### RSVD_7_5 field

<p>Reserved</p>

#### hash_en field

<p>Enable bank XOR-hash: bank ^= fold(row) ^ hash_seed</p>

#### RSVD_15_9 field

<p>Reserved</p>

#### hash_seed field

<p>XOR-hash seed (bank ^= fold(row) ^ seed[BW-1:0])</p>

#### RSVD_31_24 field

<p>Reserved</p>

### INIT_TUNING register

- Absolute Address: 0x50
- Base Offset: 0x50
- Size: 0x4

<p>ZQ retries + per-step init timeout</p>

| Bits|   Identifier  |Access|Reset|Name|
|-----|---------------|------|-----|----|
| 3:0 |   zq_retries  |  rw  | 0x3 |  — |
| 7:4 |    RSVD_7_4   |   r  | 0x0 |  — |
| 15:8|init_timeout_ms|  rw  | 0xA |  — |
|31:16|   RSVD_31_16  |   r  | 0x0 |  — |

#### zq_retries field

<p>ZQ retries (1..8)</p>

#### RSVD_7_4 field

<p>Reserved</p>

#### init_timeout_ms field

<p>Init timeout ms (1..255)</p>

#### RSVD_31_16 field

<p>Reserved</p>

### TIMINGS_RTP_RTW register

- Absolute Address: 0x54
- Base Offset: 0x54
- Size: 0x4

<p>Read-to-precharge and read-to-write turn-around (JEDEC), in MC
cycles. Previously tRTP was hardcoded (8'd4, 'not yet in CSR map')
and tRTW was tied to tRTP; now both are independent configs.</p>

| Bits|Identifier|Access|Reset|Name|
|-----|----------|------|-----|----|
| 7:0 |   tRTP   |  rw  | 0x4 |  — |
| 15:8|   tRTW   |  rw  | 0x6 |  — |
|31:16|   RSVD   |   r  | 0x0 |  — |

#### tRTP field

<p>Read to precharge (tRTP) -- MC cycles of command spacing, enforced as exactly N</p>

#### tRTW field

<p>Read to write (tRTW) -- MC cycles of command spacing, enforced as exactly N</p>

#### RSVD field

<p>Reserved</p>

### INIT_TIMING0 register

- Absolute Address: 0x58
- Base Offset: 0x58
- Size: 0x4

<p>JEDEC init-sequence waits (MC cycles): CKE/tINIT settle and DLL
lock. Previously hardcoded in init_sequencer.</p>

| Bits| Identifier|Access|Reset|Name|
|-----|-----------|------|-----|----|
| 15:0|t_init_wait|  rw  |0x200|  — |
|31:16| t_dll_wait|  rw  |0x100|  — |

#### t_init_wait field

<p>CKE/tINIT settle</p>

#### t_dll_wait field

<p>DLL lock (tDLLK)</p>

### INIT_TIMING1 register

- Absolute Address: 0x5C
- Base Offset: 0x5C
- Size: 0x4

<p>JEDEC init-sequence waits (MC cycles): post-MRS (tMRD),
post-precharge (tRP), post-refresh (tRFC). Previously hardcoded.</p>

| Bits|Identifier|Access|Reset|Name|
|-----|----------|------|-----|----|
| 7:0 |t_mrd_wait|  rw  | 0x8 |  — |
| 15:8| t_rp_wait|  rw  | 0x8 |  — |
|23:16|t_rfc_wait|  rw  | 0x10|  — |
|31:24|   RSVD   |   r  | 0x0 |  — |

#### t_mrd_wait field

<p>tMRD (post mode-reg)</p>

#### t_rp_wait field

<p>tRP (post precharge)</p>

#### t_rfc_wait field

<p>tRFC (post refresh)</p>

#### RSVD field

<p>Reserved</p>

### DFI_PHASE register

- Absolute Address: 0x60
- Base Offset: 0x60
- Size: 0x4

<p>Which DFI sub-phase carries the READ vs WRITE command, to match
the PHY's rdphase/wrphase contract. For the Nexys A7 a7ddrphy
(DDR2/CL3/nphases=2) the on-silicon ILA showed the READ burst is
delivered aligned to rdphase=1 (wrphase=0): issuing RD on phase 0
misaligns the returned burst (1st DFI cycle good, tail corrupt).
Defaults 0/0 preserve the legacy all-on-phase-0 behavior. Fields
are sliced to clog2(DFI_RATE) bits downstream; upper bits ignored
when DFI_RATE &lt; the field width.</p>

| Bits|Identifier|Access|Reset|Name|
|-----|----------|------|-----|----|
| 2:0 | rd_phase |  rw  | 0x0 |  — |
| 6:4 | wr_phase |  rw  | 0x0 |  — |
| 8:7 |gear_ratio|   r  |  —  |  — |
| 12:9|    bl    |  rw  | 0x8 |  — |
|15:13| row_phase|  rw  | 0x0 |  — |
|31:16|   RSVD   |   r  | 0x0 |  — |

#### rd_phase field

<p>READ command DFI sub-phase</p>

#### wr_phase field

<p>WRITE command DFI sub-phase</p>

#### gear_ratio field

<p>gear_ratio = log2(DFI_RATE), read-only: the build's DFI gear (pumice_top DFI_RATE), which the DFI plane runs at. Must equal the PHY's nphases (Nexys A7 a7ddrphy: 4, reads 2). Writes are ignored.</p>

#### bl field

<p>JEDEC burst length (MR0 device beats): 4/8/16</p>

#### row_phase field

<p>Non-column (row) command DFI sub-phase</p>

#### RSVD field

<p>Reserved</p>

### PHY_TIMING register

- Absolute Address: 0x64
- Base Offset: 0x64
- Size: 0x4

<p>t_phy_wrlat: WRITE command -&gt; dfi_wrdata_en. t_rddata_en:
RD command -&gt; dfi_rddata_en window.
t_phy_wrlat resets to 1 because BOTH board host paths program 1,
and the old reset of 0 agreed with neither (TASK-015 plane 0).
t_rddata_en resets to 6 -- what <code>init</code> programs
(pumice_master.SimpleTest: the ILA-validated tuple wrlat=1,
rden=6, rddata_delay=7). pumice_char.ControllerConfig programs 1
with rddata_delay=2 instead, a DIFFERENT valid point on the
measured diagonal rddata_delay = t_rddata_en + 1 (the a7ddrphy
data-vs-valid offset is a fixed 1 cycle). Two host paths
programming two points is pumice ISSUE-015; the reset follows
<code>init</code>, the bring-up authority. Do NOT pin a stale tuple here:
overriding these to 0/6 on 2026-09-21 corrupted data on all four
cells while still reporting healthy bandwidth.
memtype: 0=DDR2, 1=LPDDR2. refresh_burst: 1..8 REFs drained per
request. All hw-readable so they drive the controller core.</p>

| Bits|  Identifier |Access|Reset|Name|
|-----|-------------|------|-----|----|
| 7:0 | t_phy_wrlat |  rw  | 0x1 |  — |
| 15:8| t_rddata_en |  rw  | 0x6 |  — |
|  16 |   memtype   |  rw  | 0x0 |  — |
|19:17|    RSVD0    |   r  | 0x0 |  — |
|23:20|refresh_burst|  rw  | 0x1 |  — |
|31:24|    RSVD1    |   r  | 0x0 |  — |

#### t_phy_wrlat field

<p>t_phy_wrlat (WR cmd -&gt; wrdata_en)</p>

#### t_rddata_en field

<p>t_rddata_en (RD cmd -&gt; rddata_en)</p>

#### memtype field

<p>0=DDR2, 1=LPDDR2</p>

#### RSVD0 field

<p>Reserved</p>

#### refresh_burst field

<p>REFs drained per request (1..8)</p>

#### RSVD1 field

<p>Reserved</p>

### SCHED_POLICY register

- Absolute Address: 0x68
- Base Offset: 0x68
- Size: 0x4

<p>Axis 1 (Rixner FR-FCFS variants). All fields 0 = build default. On pumice (BANK_PICK only since MC-043) order_mode, prio_sub, row_sel, col_sel, access_pref and qos_en feed only the retired FR-FCFS core and are inert; dual_issue, fast_rd_release and fast_rearm_span are live.</p>

| Bits|   Identifier  |Access|Reset|Name|
|-----|---------------|------|-----|----|
| 1:0 |   order_mode  |  rw  | 0x0 |  — |
| 3:2 |    prio_sub   |  rw  | 0x0 |  — |
| 5:4 |    row_sel    |  rw  | 0x0 |  — |
| 7:6 |    col_sel    |  rw  | 0x0 |  — |
| 9:8 |  access_pref  |  rw  | 0x0 |  — |
|  10 |    RSVD_10    |   r  | 0x0 |  — |
|  11 |     qos_en    |  rw  | 0x0 |  — |
|  12 |   dual_issue  |  rw  | 0x1 |  — |
|  13 |fast_rd_release|  rw  | 0x1 |  — |
|  14 |fast_rearm_span|  rw  | 0x1 |  — |
|  15 |    RSVD_15    |   r  | 0x0 |  — |
|23:16|   age_thresh  |  rw  | 0x0 |  — |
|31:24|   RSVD_31_24  |   r  | 0x0 |  — |

#### order_mode field

<p>0=build default, 1=in_order, 2=fr_fcfs, 3=age_threshold</p>

#### prio_sub field

<p>Priority sub-policy: 0=default, 1=none, 2=load_over_store, 3=age_boost</p>

#### row_sel field

<p>Row-arbiter select: 0=default(oldest), 1=most_pending, 2=fewest_pending</p>

#### col_sel field

<p>Column-arbiter select: 0=default(oldest), 1=most_pending, 2=fewest_pending</p>

#### access_pref field

<p>Address-arbiter class preference. 0=default: BANK PREPARATION -- the classes alternate as mc_cmd_arb_bank's do (after a column a ready row command takes the slot: an ACT to an idle bank, the demand PRE of a drained one; after a row command, columns; with one class pending the other falls through), so the next bank's ACT rides inside the current column run and tRCD is hidden. TASK-045, 2026-10-23: the research core's col_major_interleaved went 383 -&gt; 455 MB/s one thread, 469 -&gt; 502 eight threads (FR-FCFS core, perf proxy). 1=column_first: the pre-TASK-045 default, every row command behind the column stream (identical to 0 at tCCD &gt;= 2, where the ACT already lands in the column's dead time). 2=row_first, 3=precharge_first: fixed class orders (TASK-002). FR-FCFS core only; BANK_PICK ignores the field, so it is inert on pumice (BANK_PICK only since MC-043).</p>

#### RSVD_10 field

<p>Reserved (was auto_precharge_en, never consumed: auto-precharge is driven by PAGE_POLICY_CFG.policy_mode -- static_close, and mode 4 drain_timeout's conflict close)</p>

#### qos_en field

<p>1 = factor AxQOS into the pick (highest ready first, age tie-break)</p>

#### dual_issue field

<p>TASK-047 dual issue: a ready demand ACT or PRE rides the same DFI word as a column (on DFI_PHASE.row_phase) instead of taking a command slot of its own; under the default access_pref a row command that can ride the lane no longer takes a column's slot (one whose bank a column candidate holds still does). Takes effect only on a DUAL_ISSUE build, on DDR2, with row_phase different from rd_phase and wr_phase and one column command per DFI word. Read by the BANK_PICK core's row lane (mc_cmd_arb_bank DUAL_ISSUE), pumice's only core since MC-043. Resets ON (the recommended setting since TASK-047; CSR reset ruling 2026-12-17): with DFI_PHASE.row_phase at its reset (equal to the column phases) the lane stays inert until row_phase is moved off them.</p>

#### fast_rd_release field

<p>Fast read release (mc_scheduler_plane FAST_RD_RELEASE): after the command line has been idle for CMD_DELAY plus the largest programmed timing, commands skip the CMD_DELAY write-data lead until the next WRITE, which takes the full delay again. 0 = the uniform delay. Reset ON (2026-11-07): it was reset OFF from 2026-11-04 as the pumice BUG-033 workaround (board read corruption about 1 run in 3 at 50 MHz); the cause was a lost release token in the scheduler plane, fixed e91fb524e, 16 / 16 interleaved board runs clean, 6 cycles less read latency with the bit on. Takes effect only on a FAST_RD_RELEASE build; safe to change at any time (clearing only returns the stream to the uniform delay).</p>

#### fast_rearm_span field

<p>Fast read release re-arm (memory-controllers BUG-009; mc_cmd_release FAST_REARM_SPAN). 0 = the idle-run rule (the reset until 2026-12-09): after a WRITE the release re-arms only once the command line has been idle CMD_DELAY plus the largest programmed timing (tRFC-class), so single reads spaced closer than that stay on the full delay for the whole read phase. 1 = the span rule: it re-arms as soon as every spacing an earlier delayed command started has expired at the DFI (ACT tRCD / tRAS / tRC / tRRD / tFAW and its auto-precharge close, RD tRTP / tCCD, WR tWTR / tWR, PRE tRP, REF tRFC, ZQCS tZQCS) and the line is empty. Both are proved in formal/mc_common/mc_cmd_release. Reset ON since 2026-12-09 (the Micro Architect). Takes effect only on a FAST_REARM_SPAN build with fast_rd_release set; safe to change at any time.</p>

#### RSVD_15 field

<p>Reserved</p>

#### age_thresh field

<p>age_threshold mode: age (MC cycles/16) above which a reference is boosted</p>

#### RSVD_31_24 field

<p>Reserved</p>

### SCHED_WR_WM register

- Absolute Address: 0x6C
- Base Offset: 0x6C
- Size: 0x4

<p>Write-batching drain hysteresis. 0/0 disables it; default
2/1 = ON.</p>
<p>Amortises tWTR/tRTW over a drain instead of paying it per
direction switch. Worth +11.9%..+30.5% bus on the Nexys A7 at
1+1 across gaps 4..15, and never below +0% -- at gap 0 and with
2+2 generators there is no turnaround left to amortise, so it is
a no-op there, not a cost.</p>
<p>Shipped disabled until 2026-09-18 because it corrupted. Three
defects, all fixed (TASK-007): tRFC compression from DFI-side
pacing, tRTW classify-time staleness, and a one-cycle turnaround
seam. Evidence for this default:</p>
<pre><code>210 concurrent runs at open_page      0 failures
4 x full 14-config matrix (1008 cells) 1 mismatched beat
</code></pre>
<p>That one beat was seen once and never reproduced in the 756
cells after it; it is unattributed (BUG-001), NOT a known
batching defect. 2/1 over 8/4 because it wins at gaps 12 and 15,
ties at 4, and a shallower drain parks reads behind a shorter
write run. Still a runtime CSR: this is only the reset value.</p>

| Bits| Identifier |Access|Reset|Name|
|-----|------------|------|-----|----|
| 7:0 | wr_high_wm |  rw  | 0x2 |  — |
| 15:8|  wr_low_wm |  rw  | 0x1 |  — |
|23:16|wr_batch_max|  rw  | 0x10|  — |
|31:24|    RSVD    |   r  | 0x0 |  — |

#### wr_high_wm field

<p>Start back-to-back write drain when the write buffer crosses this</p>

#### wr_low_wm field

<p>Stop the drain when occupancy falls to this</p>

#### wr_batch_max field

<p>Maximum consecutive write columns in one batch drain before
the arbiter yields a slot to reads. 0 = unbounded (the
pre-2026-09-23 behaviour, which STARVES reads under a
continuous writer -- the drain latches at wr_high_wm and
clears only at wr_low_wm, and a writer that refills as fast
as it drains holds it high forever). tRTW amortises ACROSS
the batch, so the benefit saturates: 20 cycles over 16
writes is 1.25 cycles each, and going longer buys no
further amortisation while costing read forward progress.</p>

#### RSVD field

<p>Reserved</p>

### PAGE_POLICY_CFG register

- Absolute Address: 0x70
- Base Offset: 0x70
- Size: 0x4

<p>Axis 2 mode select + adapt_access counter shape. 0 = build default. Resets to 3 (fixed_open) -- see policy_mode.</p>

| Bits| Identifier|Access|Reset|Name|
|-----|-----------|------|-----|----|
| 2:0 |policy_mode|  rw  | 0x3 |  — |
|  3  |   RSVD_3  |   r  | 0x0 |  — |
| 5:4 |  RSVD_5_4 |   r  | 0x0 |  — |
| 9:6 |  RSVD_9_6 |   r  | 0x0 |  — |
|13:10| RSVD_13_10|   r  | 0x0 |  — |
|31:14|    RSVD   |   r  | 0x0 |  — |

#### policy_mode field

<p>0=build default, 1=static_open, 2=static_close, 3=fixed_open, 4=drain_timeout (live since 2026-10-30, mc_page_policy MODE_DRAIN_TIMEOUT: the idle timeout plus an auto-precharge on a known conflict, and on a drained queue only where the bank's history arms it). 5 RETIRED 2026-09-27 (was adapt_access; 4 was adapt_time until then, now reused) and 6/7 RETIRED 2026-09-26 (were rbl_static/rbl_dyn) -- a write of 5..7 falls through to the build default. RESET IS 3 (fixed_open). Mode 3 (fixed_open) is the RECOMMENDED default; since 2026-10-23 its reset companion tr_init is 0 (no idle timer -- the armed close-on-drain carries the row walk, see PAGE_TIMEOUT_CFG). The 2026-09-27 board result below was measured with tr_init 2 and before close-on-drain existed: strictly dominant over open page on the board across every scenario -- +41.2% col_major_interleaved, +8.6..11.6% col_major, and EXACTLY flat on incremental/row_major, with no scenario regressing. The win is the background precharge gated on bank idle (timeout_pre_req_o), not a predictor. The retired adapt_time (the old mode 4) was measured to BE fixed_open(tr_min): moving only tr_min moved the result onto the matching fixed point every time, because its mistake counter is dominated by the held-too-long case so TR decayed to the floor and stayed. Mode 5 drove auto-precharge, which costs 4.9x the activations of a background precharge and double the read latency, and AP commits at the column op before it is known whether more same-row requests are coming -- it fights the FR-FCFS reordering that justifies this design. See TASK-013 and TASK-014.</p>

#### RSVD_3 field

<p>Reserved (was policy_scope, 0=per-bank / 1=global decision state). RETIRED 2026-09-27 with adapt_time: the mistake counter was a single GLOBAL register driving all eight per-bank TR registers from one decision, so per-bank scope could not diverge from global and the field selected between two identical behaviours.</p>

#### RSVD_5_4 field

<p>Reserved (was ctr_width; the adapt_access counter is the 2-bit saturating counter of the paper, not selectable)</p>

#### RSVD_9_6 field

<p>Reserved (was ctr_open_max, the adapt_access close threshold). RETIRED 2026-09-27 with mode 5.</p>

#### RSVD_13_10 field

<p>Reserved (was ctr_init, the adapt_access counter init). RETIRED 2026-09-27 with mode 5.</p>

#### RSVD field

<p>Reserved</p>

### PAGE_TIMEOUT_CFG register

- Absolute Address: 0x74
- Base Offset: 0x74
- Size: 0x4

<p>fixed_open idle-timeout register (MC cycles). tr_init is the only live field; the adapt_time clamps and step retired 2026-09-27 with mode 4.</p>

| Bits|Identifier|Access|Reset|Name|
|-----|----------|------|-----|----|
| 7:0 |  tr_init |  rw  | 0x0 |  — |
| 15:8| RSVD_15_8|   r  | 0x0 |  — |
|23:16|RSVD_23_16|   r  | 0x0 |  — |
|31:24|RSVD_31_24|   r  | 0x0 |  — |

#### tr_init field

<p>TR init: idle MC cycles a row is held open before the background precharge fires; 0 = no idle timer. RESET IS 0 since 2026-10-23 (pumice TASK-048): under fixed_open the row walk is now closed by the armed close-on-drain (TASK-044/045, an auto-precharge on the row's last visible column), which does what the timer did for one thread, and at two or more threads the 2-cycle timer closed banks whose generator merely had nothing in the 16-entry window -- 539 vs 555 MB/s streaming writes at eight threads, never more than 8 MB/s better in any cell (perf proxy, board geometry). Mode 3 with tr_init 0 is therefore NOT open page: it is open page plus the predictor-armed drain close. HISTORY: reset was 2 from 2026-09-27 to 2026-10-23, the measured optimum THEN ( changed from 0 on 2026-09-27 together with policy_mode. tr_init=0 DISABLES the timeout entirely (see f_tr/r_idle in pumice_page_policy.sv) -- it is not a build-default sentinel on this field, so a reset of 0 silently disabled mode 3 and is why these two resets must move together. MEASURED ON THE BOARD 2026-09-27 at 75 MHz BL4 x16 against a 600 MB/s peak, 24 cells over four scenario families, all integrity-clean: TR=1 and TR=2 identical, and TR=2 gives +9.1% col_major (195.2 -&gt; 212.9 MB/s) and +35.1% col_major_interleaved (262.1 -&gt; 354.1), exactly flat on incremental (561.1) and row_major (572.0), with no scenario regressing. The cliff is between 2 and 3 on col_major, which is why 2 and not 4. This change was made and REVERTED on 2026-09-26 because BUG-003 let a short timeout push a rejected pick to the DRAM; BUG-003 was fixed 2026-09-27 and the board run above is post-fix with mismatched=0 on every cell.</p>

#### RSVD_15_8 field

<p>Reserved (was tr_min, the adapt_time TR lower clamp). RETIRED 2026-09-27 with mode 4 -- fixed_open uses tr_init alone. Bit position held so tr_init does not move.</p>

#### RSVD_23_16 field

<p>Reserved (was tr_max, the adapt_time TR upper clamp). RETIRED 2026-09-27 with mode 4.</p>

#### RSVD_31_24 field

<p>Reserved (was tr_step, the adapt_time TR adjustment step). RETIRED 2026-09-27 with mode 4.</p>

### TIMINGS_RP_AP register

- Absolute Address: 0x78
- Base Offset: 0x78
- Size: 0x4

<p>The tRP the bank timer's auto-precharge self-close reloads, in
MC cycles, per column path (granite's TIMINGS_RP_AP,
memory-controllers MC-020 decision 2; on pumice since MC-031,
2026-11-30). The self-close fires the cycle its later counter
reaches zero -- tRAS from the ACT, or the column's recovery
(tRTP / tWR) -- and the DRAM starts its internal precharge at
the CK that recovery ends, so the distance from the fire to
the next ACT is not the explicit PRE's tRP. The host derives
each field as the exact hop to an ACT on the row phase
(pumice_device.ddr2_timings_mc_cycles). Enforced as exactly N
from the fire. Reset = tRP's reset, so an unprogrammed
register is the shared tRP of the RTL before the field.</p>

| Bits|Identifier|Access|Reset|Name|
|-----|----------|------|-----|----|
| 7:0 | tRP_AP_RD|  rw  | 0xF |  — |
| 15:8| tRP_AP_WR|  rw  | 0xF |  — |
|31:16|   RSVD   |   r  | 0x0 |  — |

#### tRP_AP_RD field

<p>tRP after an RDA's self-close -- MC cycles to the ACT, enforced as exactly N</p>

#### tRP_AP_WR field

<p>tRP after a WRA's self-close -- MC cycles to the ACT, enforced as exactly N</p>

#### RSVD field

<p>Reserved</p>

### AGG register

- Absolute Address: 0x7C
- Base Offset: 0x7C
- Size: 0x4

<p>Aggregation CAM in front of the record store (memory-controllers MC-044).
Consecutive same-id sub-burst AXI transactions to one DRAM burst are
gathered into one record; each AW still gets its own B and each AR its
own RLAST. Read by the build only when AGG_DEPTH &gt; 0. Config: false-path
in the board XDCs.</p>

| Bits|  Identifier |Access|Reset|Name|
|-----|-------------|------|-----|----|
|  0  |    enable   |  rw  | 0x1 |  — |
| 6:1 |     age     |  rw  | 0x10|  — |
| 11:7|bypass_thresh|  rw  | 0x0 |  — |
|15:12|     idle    |  rw  | 0x2 |  — |
|31:16|     RSVD    |   r  | 0x0 |  — |

#### enable field

<p>1 = gather sub-burst transactions (ruled Q4)</p>

#### age field

<p>Cycles an entry may wait for members, from its allocation (fixed reload; 0 = never wait). Default 16 (ruled Q4)</p>

#### bypass_thresh field

<p>An entry waits only while more than this many records of its direction are queued (backlog-gated wait, ruled Q5). Default 0</p>

#### idle field

<p>Idle evict: an entry leaves once its direction's host channel has carried no request for this many cycles (0 = off). Exact, no prediction (Micro Architect 2026-12-14); default by measurement</p>

#### RSVD field

<p>Reserved</p>

## OBS_ROW_HIT register file

- Absolute Address: 0x80
- Base Offset: 0x80
- Size: 0x4
- Array Dimensions: [8]
- Array Stride: 0x4
- Total Size: 0x20

<p>Free-running row-hit count per bank: column ops issued to a bank
whose row was ALREADY OPEN. Driven by pumice_page_policy from the
issued command stream (pumice BUG-020 wired these; before that
they, and every other OBS_* register, read zero forever).</p>
<p>Read two and subtract for a window, as with PAGE_STATS_<em> and
SCHED_STATS_</em>; they clear only on aresetn. This used to be
<code>sw=rw, onread=rclr</code>, which could never have worked: the field is
hw=w and driven every cycle, so the hardware rewrites the value
the read cleared.</p>
<p>These are the SOUND row-hit count. Do not re-derive hits as
PAGE_STATS_HIT - SCHED_STATS_ACT: that goes negative under a
background-close mode, because a row can be opened, hit by the
timeout precharge before its column command issues, and reopened
(pumice ISSUE-014).</p>

|Offset|Identifier|Name|
|------|----------|----|
|  0x0 |  ROW_HIT |  — |

### ROW_HIT register

- Absolute Address: 0x80
- Base Offset: 0x0
- Size: 0x4

|Bits|Identifier|Access|Reset|Name|
|----|----------|------|-----|----|
|31:0|    VAL   |   r  |  —  |  — |

#### VAL field

<p>Row-hit count</p>

## OBS_ROW_HIT register file

- Absolute Address: 0x84
- Base Offset: 0x80
- Size: 0x4
- Array Dimensions: [8]
- Array Stride: 0x4
- Total Size: 0x20

<p>Free-running row-hit count per bank: column ops issued to a bank
whose row was ALREADY OPEN. Driven by pumice_page_policy from the
issued command stream (pumice BUG-020 wired these; before that
they, and every other OBS_* register, read zero forever).</p>
<p>Read two and subtract for a window, as with PAGE_STATS_<em> and
SCHED_STATS_</em>; they clear only on aresetn. This used to be
<code>sw=rw, onread=rclr</code>, which could never have worked: the field is
hw=w and driven every cycle, so the hardware rewrites the value
the read cleared.</p>
<p>These are the SOUND row-hit count. Do not re-derive hits as
PAGE_STATS_HIT - SCHED_STATS_ACT: that goes negative under a
background-close mode, because a row can be opened, hit by the
timeout precharge before its column command issues, and reopened
(pumice ISSUE-014).</p>

|Offset|Identifier|Name|
|------|----------|----|
|  0x0 |  ROW_HIT |  — |

### ROW_HIT register

- Absolute Address: 0x84
- Base Offset: 0x0
- Size: 0x4

|Bits|Identifier|Access|Reset|Name|
|----|----------|------|-----|----|
|31:0|    VAL   |   r  |  —  |  — |

#### VAL field

<p>Row-hit count</p>

## OBS_ROW_HIT register file

- Absolute Address: 0x88
- Base Offset: 0x80
- Size: 0x4
- Array Dimensions: [8]
- Array Stride: 0x4
- Total Size: 0x20

<p>Free-running row-hit count per bank: column ops issued to a bank
whose row was ALREADY OPEN. Driven by pumice_page_policy from the
issued command stream (pumice BUG-020 wired these; before that
they, and every other OBS_* register, read zero forever).</p>
<p>Read two and subtract for a window, as with PAGE_STATS_<em> and
SCHED_STATS_</em>; they clear only on aresetn. This used to be
<code>sw=rw, onread=rclr</code>, which could never have worked: the field is
hw=w and driven every cycle, so the hardware rewrites the value
the read cleared.</p>
<p>These are the SOUND row-hit count. Do not re-derive hits as
PAGE_STATS_HIT - SCHED_STATS_ACT: that goes negative under a
background-close mode, because a row can be opened, hit by the
timeout precharge before its column command issues, and reopened
(pumice ISSUE-014).</p>

|Offset|Identifier|Name|
|------|----------|----|
|  0x0 |  ROW_HIT |  — |

### ROW_HIT register

- Absolute Address: 0x88
- Base Offset: 0x0
- Size: 0x4

|Bits|Identifier|Access|Reset|Name|
|----|----------|------|-----|----|
|31:0|    VAL   |   r  |  —  |  — |

#### VAL field

<p>Row-hit count</p>

## OBS_ROW_HIT register file

- Absolute Address: 0x8C
- Base Offset: 0x80
- Size: 0x4
- Array Dimensions: [8]
- Array Stride: 0x4
- Total Size: 0x20

<p>Free-running row-hit count per bank: column ops issued to a bank
whose row was ALREADY OPEN. Driven by pumice_page_policy from the
issued command stream (pumice BUG-020 wired these; before that
they, and every other OBS_* register, read zero forever).</p>
<p>Read two and subtract for a window, as with PAGE_STATS_<em> and
SCHED_STATS_</em>; they clear only on aresetn. This used to be
<code>sw=rw, onread=rclr</code>, which could never have worked: the field is
hw=w and driven every cycle, so the hardware rewrites the value
the read cleared.</p>
<p>These are the SOUND row-hit count. Do not re-derive hits as
PAGE_STATS_HIT - SCHED_STATS_ACT: that goes negative under a
background-close mode, because a row can be opened, hit by the
timeout precharge before its column command issues, and reopened
(pumice ISSUE-014).</p>

|Offset|Identifier|Name|
|------|----------|----|
|  0x0 |  ROW_HIT |  — |

### ROW_HIT register

- Absolute Address: 0x8C
- Base Offset: 0x0
- Size: 0x4

|Bits|Identifier|Access|Reset|Name|
|----|----------|------|-----|----|
|31:0|    VAL   |   r  |  —  |  — |

#### VAL field

<p>Row-hit count</p>

## OBS_ROW_HIT register file

- Absolute Address: 0x90
- Base Offset: 0x80
- Size: 0x4
- Array Dimensions: [8]
- Array Stride: 0x4
- Total Size: 0x20

<p>Free-running row-hit count per bank: column ops issued to a bank
whose row was ALREADY OPEN. Driven by pumice_page_policy from the
issued command stream (pumice BUG-020 wired these; before that
they, and every other OBS_* register, read zero forever).</p>
<p>Read two and subtract for a window, as with PAGE_STATS_<em> and
SCHED_STATS_</em>; they clear only on aresetn. This used to be
<code>sw=rw, onread=rclr</code>, which could never have worked: the field is
hw=w and driven every cycle, so the hardware rewrites the value
the read cleared.</p>
<p>These are the SOUND row-hit count. Do not re-derive hits as
PAGE_STATS_HIT - SCHED_STATS_ACT: that goes negative under a
background-close mode, because a row can be opened, hit by the
timeout precharge before its column command issues, and reopened
(pumice ISSUE-014).</p>

|Offset|Identifier|Name|
|------|----------|----|
|  0x0 |  ROW_HIT |  — |

### ROW_HIT register

- Absolute Address: 0x90
- Base Offset: 0x0
- Size: 0x4

|Bits|Identifier|Access|Reset|Name|
|----|----------|------|-----|----|
|31:0|    VAL   |   r  |  —  |  — |

#### VAL field

<p>Row-hit count</p>

## OBS_ROW_HIT register file

- Absolute Address: 0x94
- Base Offset: 0x80
- Size: 0x4
- Array Dimensions: [8]
- Array Stride: 0x4
- Total Size: 0x20

<p>Free-running row-hit count per bank: column ops issued to a bank
whose row was ALREADY OPEN. Driven by pumice_page_policy from the
issued command stream (pumice BUG-020 wired these; before that
they, and every other OBS_* register, read zero forever).</p>
<p>Read two and subtract for a window, as with PAGE_STATS_<em> and
SCHED_STATS_</em>; they clear only on aresetn. This used to be
<code>sw=rw, onread=rclr</code>, which could never have worked: the field is
hw=w and driven every cycle, so the hardware rewrites the value
the read cleared.</p>
<p>These are the SOUND row-hit count. Do not re-derive hits as
PAGE_STATS_HIT - SCHED_STATS_ACT: that goes negative under a
background-close mode, because a row can be opened, hit by the
timeout precharge before its column command issues, and reopened
(pumice ISSUE-014).</p>

|Offset|Identifier|Name|
|------|----------|----|
|  0x0 |  ROW_HIT |  — |

### ROW_HIT register

- Absolute Address: 0x94
- Base Offset: 0x0
- Size: 0x4

|Bits|Identifier|Access|Reset|Name|
|----|----------|------|-----|----|
|31:0|    VAL   |   r  |  —  |  — |

#### VAL field

<p>Row-hit count</p>

## OBS_ROW_HIT register file

- Absolute Address: 0x98
- Base Offset: 0x80
- Size: 0x4
- Array Dimensions: [8]
- Array Stride: 0x4
- Total Size: 0x20

<p>Free-running row-hit count per bank: column ops issued to a bank
whose row was ALREADY OPEN. Driven by pumice_page_policy from the
issued command stream (pumice BUG-020 wired these; before that
they, and every other OBS_* register, read zero forever).</p>
<p>Read two and subtract for a window, as with PAGE_STATS_<em> and
SCHED_STATS_</em>; they clear only on aresetn. This used to be
<code>sw=rw, onread=rclr</code>, which could never have worked: the field is
hw=w and driven every cycle, so the hardware rewrites the value
the read cleared.</p>
<p>These are the SOUND row-hit count. Do not re-derive hits as
PAGE_STATS_HIT - SCHED_STATS_ACT: that goes negative under a
background-close mode, because a row can be opened, hit by the
timeout precharge before its column command issues, and reopened
(pumice ISSUE-014).</p>

|Offset|Identifier|Name|
|------|----------|----|
|  0x0 |  ROW_HIT |  — |

### ROW_HIT register

- Absolute Address: 0x98
- Base Offset: 0x0
- Size: 0x4

|Bits|Identifier|Access|Reset|Name|
|----|----------|------|-----|----|
|31:0|    VAL   |   r  |  —  |  — |

#### VAL field

<p>Row-hit count</p>

## OBS_ROW_HIT register file

- Absolute Address: 0x9C
- Base Offset: 0x80
- Size: 0x4
- Array Dimensions: [8]
- Array Stride: 0x4
- Total Size: 0x20

<p>Free-running row-hit count per bank: column ops issued to a bank
whose row was ALREADY OPEN. Driven by pumice_page_policy from the
issued command stream (pumice BUG-020 wired these; before that
they, and every other OBS_* register, read zero forever).</p>
<p>Read two and subtract for a window, as with PAGE_STATS_<em> and
SCHED_STATS_</em>; they clear only on aresetn. This used to be
<code>sw=rw, onread=rclr</code>, which could never have worked: the field is
hw=w and driven every cycle, so the hardware rewrites the value
the read cleared.</p>
<p>These are the SOUND row-hit count. Do not re-derive hits as
PAGE_STATS_HIT - SCHED_STATS_ACT: that goes negative under a
background-close mode, because a row can be opened, hit by the
timeout precharge before its column command issues, and reopened
(pumice ISSUE-014).</p>

|Offset|Identifier|Name|
|------|----------|----|
|  0x0 |  ROW_HIT |  — |

### ROW_HIT register

- Absolute Address: 0x9C
- Base Offset: 0x0
- Size: 0x4

|Bits|Identifier|Access|Reset|Name|
|----|----------|------|-----|----|
|31:0|    VAL   |   r  |  —  |  — |

#### VAL field

<p>Row-hit count</p>

### CAL_CTRL register

- Absolute Address: 0xA0
- Base Offset: 0xA0
- Size: 0x4

<p>ZQ + DQ calibration control strobes and enables</p>

| Bits|  Identifier  |Access|Reset|Name|
|-----|--------------|------|-----|----|
|  0  |     zq_en    |  rw  | 0x0 |  — |
|  1  |  zq_defer_en |  rw  | 0x0 |  — |
| 3:2 |   RSVD_3_2   |   r  | 0x0 |  — |
|  4  |   cal_start  |  rw  | 0x0 |  — |
|  5  |   cal_abort  |  rw  | 0x0 |  — |
| 15:6|   RSVD_15_6  |   r  | 0x0 |  — |
|28:16|zq_overdue_max|  rw  | 0x0 |  — |
|31:29|  RSVD_31_29  |   r  | 0x0 |  — |

#### zq_en field

<p>Enable periodic ZQCS/ZQCL</p>

#### zq_defer_en field

<p>Mode-C deferral: hold ZQ under demand</p>

#### RSVD_3_2 field

<p>Reserved</p>

#### cal_start field

<p>DQ-cal start command. Write 1 to start one DQ-cal sequence (ignored while one is running); writing 0 does nothing. Single pulse: the calibrator sees the field's value for the one cycle after the write, and it reads back 0. Only the value written acts, so a write of CAL_CTRL that changes only the ZQ enables (cal_start 0) starts nothing (memory-controllers BUG-017).</p>

#### cal_abort field

<p>DQ-cal abort command. Write 1 to abort the running DQ-cal sequence (cal_done / cal_err keep their values); writing 0 does nothing. Single pulse, reads back 0, as cal_start (memory-controllers BUG-017).</p>

#### RSVD_15_6 field

<p>Reserved</p>

#### zq_overdue_max field

<p>Max ZQ deferral cycles before overdue (0 = no cap)</p>

#### RSVD_31_29 field

<p>Reserved</p>

### CAL_ZQ_INTERVAL register

- Absolute Address: 0xA4
- Base Offset: 0xA4
- Size: 0x4

<p>ZQCS interval in MC cycles, 0 = disabled</p>

|Bits|Identifier|Access|Reset|Name|
|----|----------|------|-----|----|
|31:0|    VAL   |  rw  | 0x0 |  — |

#### VAL field

<p>ZQCS interval</p>

### CAL_ZQ_TIMING register

- Absolute Address: 0xA8
- Base Offset: 0xA8
- Size: 0x4

<p>Bus-quiet window after a ZQCS/ZQCL MRW grant</p>

| Bits|Identifier|Access|Reset|Name|
|-----|----------|------|-----|----|
| 15:0|  t_zqcs  |  rw  | 0x0 |  — |
|31:16|  t_zqcl  |  rw  | 0x0 |  — |

#### t_zqcs field

<p>ZQCS post-grant hold</p>

#### t_zqcl field

<p>ZQCL post-grant hold</p>

### CAL_TRAIN_TIMING register

- Absolute Address: 0xAC
- Base Offset: 0xAC
- Size: 0x4

<p>MRR spacing and readout timeout for DQ calibration</p>

| Bits|Identifier|Access|Reset|Name|
|-----|----------|------|-----|----|
| 15:0|   t_mrr  |  rw  | 0x2 |  — |
|31:16| t_readout|  rw  | 0x0 |  — |

#### t_mrr field

<p>MRR-to-MRR spacing (MC cycles)</p>

#### t_readout field

<p>MRR issue -&gt; data timeout</p>

## CAL_MRR32_DATA register file

- Absolute Address: 0xB0
- Base Offset: 0xB0
- Size: 0x4
- Array Dimensions: [4]
- Array Stride: 0x4
- Total Size: 0x10

<p>First captured DFI read-data beat for MRR MR32 (pattern A).</p>

|Offset|Identifier|Name|
|------|----------|----|
|  0x0 |    VAL   |  — |

### VAL register

- Absolute Address: 0xB0
- Base Offset: 0x0
- Size: 0x4

|Bits|Identifier|Access|Reset|Name|
|----|----------|------|-----|----|
|31:0|    VAL   |   r  |  —  |  — |

#### VAL field

<p>32-bit slice of captured MRR32 data</p>

## CAL_MRR32_DATA register file

- Absolute Address: 0xB4
- Base Offset: 0xB0
- Size: 0x4
- Array Dimensions: [4]
- Array Stride: 0x4
- Total Size: 0x10

<p>First captured DFI read-data beat for MRR MR32 (pattern A).</p>

|Offset|Identifier|Name|
|------|----------|----|
|  0x0 |    VAL   |  — |

### VAL register

- Absolute Address: 0xB4
- Base Offset: 0x0
- Size: 0x4

|Bits|Identifier|Access|Reset|Name|
|----|----------|------|-----|----|
|31:0|    VAL   |   r  |  —  |  — |

#### VAL field

<p>32-bit slice of captured MRR32 data</p>

## CAL_MRR32_DATA register file

- Absolute Address: 0xB8
- Base Offset: 0xB0
- Size: 0x4
- Array Dimensions: [4]
- Array Stride: 0x4
- Total Size: 0x10

<p>First captured DFI read-data beat for MRR MR32 (pattern A).</p>

|Offset|Identifier|Name|
|------|----------|----|
|  0x0 |    VAL   |  — |

### VAL register

- Absolute Address: 0xB8
- Base Offset: 0x0
- Size: 0x4

|Bits|Identifier|Access|Reset|Name|
|----|----------|------|-----|----|
|31:0|    VAL   |   r  |  —  |  — |

#### VAL field

<p>32-bit slice of captured MRR32 data</p>

## CAL_MRR32_DATA register file

- Absolute Address: 0xBC
- Base Offset: 0xB0
- Size: 0x4
- Array Dimensions: [4]
- Array Stride: 0x4
- Total Size: 0x10

<p>First captured DFI read-data beat for MRR MR32 (pattern A).</p>

|Offset|Identifier|Name|
|------|----------|----|
|  0x0 |    VAL   |  — |

### VAL register

- Absolute Address: 0xBC
- Base Offset: 0x0
- Size: 0x4

|Bits|Identifier|Access|Reset|Name|
|----|----------|------|-----|----|
|31:0|    VAL   |   r  |  —  |  — |

#### VAL field

<p>32-bit slice of captured MRR32 data</p>

## CAL_MRR40_DATA register file

- Absolute Address: 0xE0
- Base Offset: 0xE0
- Size: 0x4
- Array Dimensions: [4]
- Array Stride: 0x4
- Total Size: 0x10

<p>First captured DFI read-data beat for MRR MR40 (pattern B).</p>

|Offset|Identifier|Name|
|------|----------|----|
|  0x0 |    VAL   |  — |

### VAL register

- Absolute Address: 0xE0
- Base Offset: 0x0
- Size: 0x4

|Bits|Identifier|Access|Reset|Name|
|----|----------|------|-----|----|
|31:0|    VAL   |   r  |  —  |  — |

#### VAL field

<p>32-bit slice of captured MRR40 data</p>

## CAL_MRR40_DATA register file

- Absolute Address: 0xE4
- Base Offset: 0xE0
- Size: 0x4
- Array Dimensions: [4]
- Array Stride: 0x4
- Total Size: 0x10

<p>First captured DFI read-data beat for MRR MR40 (pattern B).</p>

|Offset|Identifier|Name|
|------|----------|----|
|  0x0 |    VAL   |  — |

### VAL register

- Absolute Address: 0xE4
- Base Offset: 0x0
- Size: 0x4

|Bits|Identifier|Access|Reset|Name|
|----|----------|------|-----|----|
|31:0|    VAL   |   r  |  —  |  — |

#### VAL field

<p>32-bit slice of captured MRR40 data</p>

## CAL_MRR40_DATA register file

- Absolute Address: 0xE8
- Base Offset: 0xE0
- Size: 0x4
- Array Dimensions: [4]
- Array Stride: 0x4
- Total Size: 0x10

<p>First captured DFI read-data beat for MRR MR40 (pattern B).</p>

|Offset|Identifier|Name|
|------|----------|----|
|  0x0 |    VAL   |  — |

### VAL register

- Absolute Address: 0xE8
- Base Offset: 0x0
- Size: 0x4

|Bits|Identifier|Access|Reset|Name|
|----|----------|------|-----|----|
|31:0|    VAL   |   r  |  —  |  — |

#### VAL field

<p>32-bit slice of captured MRR40 data</p>

## CAL_MRR40_DATA register file

- Absolute Address: 0xEC
- Base Offset: 0xE0
- Size: 0x4
- Array Dimensions: [4]
- Array Stride: 0x4
- Total Size: 0x10

<p>First captured DFI read-data beat for MRR MR40 (pattern B).</p>

|Offset|Identifier|Name|
|------|----------|----|
|  0x0 |    VAL   |  — |

### VAL register

- Absolute Address: 0xEC
- Base Offset: 0x0
- Size: 0x4

|Bits|Identifier|Access|Reset|Name|
|----|----------|------|-----|----|
|31:0|    VAL   |   r  |  —  |  — |

#### VAL field

<p>32-bit slice of captured MRR40 data</p>

### CAL_STATUS register

- Absolute Address: 0xF0
- Base Offset: 0xF0
- Size: 0x4

<p>Training plane telemetry; sticky done/err, cleared by soft reset</p>

| Bits|Identifier|Access|Reset|Name|
|-----|----------|------|-----|----|
|  0  |  zq_busy |   r  |  —  |  — |
|  1  | cal_busy |   r  |  —  |  — |
|  2  | cal_done |   r  |  —  |  — |
|  3  |  cal_err |   r  |  —  |  — |
|  4  |zq_overdue|   r  |  —  |  — |
| 15:5| RSVD_15_5|   r  | 0x0 |  — |
|31:16|zqcs_total|   r  | 0x0 |  — |

#### zq_busy field

<p>ZQ calibration busy</p>

#### cal_busy field

<p>DQ calibration busy</p>

#### cal_done field

<p>DQ calibration done (sticky)</p>

#### cal_err field

<p>DQ calibration error (sticky)</p>

#### zq_overdue field

<p>ZQ interval expired without grant</p>

#### RSVD_15_5 field

<p>Reserved</p>

#### zqcs_total field

<p>ZQCS/ZQCL commands issued since reset</p>

### REF_CTRL register

- Absolute Address: 0x140
- Base Offset: 0x140
- Size: 0x4

<p>Axis 3 mode + JEDEC +-8 credit limits. tREFI/tRFCab live in TIMINGS_RFC_REFI (not duplicated).</p>

| Bits|    Identifier   |Access|Reset|Name|
|-----|-----------------|------|-----|----|
| 1:0 |       mode      |  rw  | 0x0 |  — |
| 3:2 |     RSVD_3_2    |   r  | 0x0 |  — |
| 7:4 |  postpone_limit |  rw  | 0x0 |  — |
| 11:8|   pullin_limit  |  rw  | 0x0 |  — |
|  12 |perbank_supported|   r  |  —  |  — |
|31:13|    RSVD_31_13   |   r  | 0x0 |  — |

#### mode field

<p>0=build default (REFab), 1=REFab, 2=REFpb round-robin (LPDDR2)</p>

#### RSVD_3_2 field

<p>Reserved</p>

#### postpone_limit field

<p>Max refreshes postponed under demand (0..8; 0 = strict)</p>

#### pullin_limit field

<p>Max refreshes pulled in on idle (0..8; 0 = strict)</p>

#### perbank_supported field

<p>Capability strap: 1 = the DRAM supports per-bank refresh</p>

#### RSVD_31_13 field

<p>Reserved</p>

### REF_TIMING_PB register

- Absolute Address: 0x144
- Base Offset: 0x144
- Size: 0x4

<p>REFpb intervals (MC cycles). All-bank tREFI/tRFCab stay in TIMINGS_RFC_REFI.</p>

| Bits|Identifier|Access|Reset|Name|
|-----|----------|------|-----|----|
| 15:0| trefi_pb |  rw  | 0x0 |  — |
|23:16|  trfc_pb |  rw  | 0x0 |  — |
|31:24|   RSVD   |   r  | 0x0 |  — |

#### trefi_pb field

<p>tREFIpb (~tREFI/8; 0 = derive from tREFI)</p>

#### trfc_pb field

<p>tRFCpb recovery</p>

#### RSVD field

<p>Reserved</p>

### PAGE_STATS_HIT register

- Absolute Address: 0x148
- Base Offset: 0x148
- Size: 0x4

|Bits|Identifier|Access|Reset|Name|
|----|----------|------|-----|----|
|31:0|    VAL   |   r  |  —  |  — |

#### VAL field

<p>EVERY column op issued (READ/WRITE, with or without AP). NOT a hit count despite the register name -- the RTL increments it on every column command. For ROW HITS read OBS_ROW_HIT[8] (0x080), which counts them directly. Do NOT derive hits as PAGE_STATS_HIT - SCHED_STATS_ACT, which this field used to recommend: it goes NEGATIVE under a background-close mode, because a row can be opened, hit by the timeout precharge before its column command issues, and reopened -- two activations, one column op (pumice ISSUE-014, measured 49 ACTs against 48 column ops). It is a lower bound on hits, not hits.</p>

### PAGE_STATS_MISS register

- Absolute Address: 0x14C
- Base Offset: 0x14C
- Size: 0x4

|Bits|Identifier|Access|Reset|Name|
|----|----------|------|-----|----|
|31:0|    VAL   |   r  |  —  |  — |

#### VAL field

<p>Column ops that required PRE+ACT (conflict)</p>

### PAGE_STATS_EMPTY register

- Absolute Address: 0x150
- Base Offset: 0x150
- Size: 0x4

|Bits|Identifier|Access|Reset|Name|
|----|----------|------|-----|----|
|31:0|    VAL   |   r  |  —  |  — |

#### VAL field

<p>Column ops that required ACT only (bank closed)</p>

### SCHED_STATS_ACT register

- Absolute Address: 0x154
- Base Offset: 0x154
- Size: 0x4

|Bits|Identifier|Access|Reset|Name|
|----|----------|------|-----|----|
|31:0|    VAL   |   r  |  —  |  — |

#### VAL field

<p>ACT commands issued</p>

### SCHED_STATS_PRE register

- Absolute Address: 0x158
- Base Offset: 0x158
- Size: 0x4

|Bits|Identifier|Access|Reset|Name|
|----|----------|------|-----|----|
|31:0|    VAL   |   r  |  —  |  — |

#### VAL field

<p>PRE + PREA commands issued</p>

### REF_STATS_REF register

- Absolute Address: 0x15C
- Base Offset: 0x15C
- Size: 0x4

|Bits|Identifier|Access|Reset|Name|
|----|----------|------|-----|----|
|31:0|    VAL   |   r  |  —  |  — |

#### VAL field

<p>REFab + REFpb commands issued. FREE-RUNNING: refresh is autonomous, so a host-bracketed delta counts the UART round trips too -- measured on the board, a 186us window carried a delta implying 479ms (2584x). Use REF_STATS_REF_BUSY to attribute refresh cost to a workload; this one is for absolute accounting.</p>

### STALL_BP register

- Absolute Address: 0x160
- Base Offset: 0x160
- Size: 0x4

|Bits|Identifier|Access|Reset|Name|
|----|----------|------|-----|----|
|31:0|    VAL   |   r  |  —  |  — |

#### VAL field

<p>A command was picked and the DFI would not take it</p>

### STALL_REFRESH register

- Absolute Address: 0x164
- Base Offset: 0x164
- Size: 0x4

|Bits|Identifier|Access|Reset|Name|
|----|----------|------|-----|----|
|31:0|    VAL   |   r  |  —  |  — |

#### VAL field

<p>Refresh pending or draining owns the bus</p>

### STALL_TURNAROUND register

- Absolute Address: 0x168
- Base Offset: 0x168
- Size: 0x4

|Bits|Identifier|Access|Reset|Name|
|----|----------|------|-----|----|
|31:0|    VAL   |   r  |  —  |  — |

#### VAL field

<p>tWTR or tRTW blocked the opposite direction</p>

### STALL_TCCD register

- Absolute Address: 0x16C
- Base Offset: 0x16C
- Size: 0x4

|Bits|Identifier|Access|Reset|Name|
|----|----------|------|-----|----|
|31:0|    VAL   |   r  |  —  |  — |

#### VAL field

<p>tCCD blocked the next column op</p>

### STALL_ACTLIMIT register

- Absolute Address: 0x170
- Base Offset: 0x170
- Size: 0x4

|Bits|Identifier|Access|Reset|Name|
|----|----------|------|-----|----|
|31:0|    VAL   |   r  |  —  |  — |

#### VAL field

<p>tFAW or tRRD blocked an activate</p>

### STALL_BANKTIMER register

- Absolute Address: 0x174
- Base Offset: 0x174
- Size: 0x4

|Bits|Identifier|Access|Reset|Name|
|----|----------|------|-----|----|
|31:0|    VAL   |   r  |  —  |  — |

#### VAL field

<p>tRCD / tRP / tRAS on the target bank</p>

### STALL_NOREQ register

- Absolute Address: 0x178
- Base Offset: 0x178
- Size: 0x4

|Bits|Identifier|Access|Reset|Name|
|----|----------|------|-----|----|
|31:0|    VAL   |   r  |  —  |  — |

#### VAL field

<p>Both CAMs empty -- requester-bound, not DRAM-bound</p>

### REF_STATS_REF_BUSY register

- Absolute Address: 0x17C
- Base Offset: 0x17C
- Size: 0x4

<p>TASK-012. REFab/REFpb commands that issued while at least one CAM entry was schedulable -- i.e. refreshes that actually took a command slot from pending work. Contamination-free by construction: the CAMs are empty while the host is idle between reads, so host round-trip time is not counted. This is the number axis 3 wants -- a refresh during idle costs the workload nothing, one during traffic costs bandwidth.</p>

|Bits|Identifier|Access|Reset|Name|
|----|----------|------|-----|----|
|31:0|    VAL   |   r  |  —  |  — |

#### VAL field

<p>REF commands issued with work pending</p>

### LP_MR1_OP register

- Absolute Address: 0x180
- Base Offset: 0x180
- Size: 0x4

<p>MRW OP value written to LPDDR2 MR1 (nWR/WC/BT/BL) during init.
JESD209-2F default 0x23 = nWR3/WC0/BT0/BL8.</p>

|Bits|Identifier|Access|Reset|Name|
|----|----------|------|-----|----|
| 7:0|    VAL   |  rw  | 0x23|  — |
|31:8|   RSVD   |   r  | 0x0 |  — |

#### VAL field

<p>LPDDR2 MR1 OP value</p>

#### RSVD field

<p>Reserved</p>

### LP_MR2_OP register

- Absolute Address: 0x184
- Base Offset: 0x184
- Size: 0x4

<p>MRW OP value written to LPDDR2 MR2 (RL/WL) during init.
JESD209-2F default 0x01 = RL3/WL1.</p>

|Bits|Identifier|Access|Reset|Name|
|----|----------|------|-----|----|
| 7:0|    VAL   |  rw  | 0x1 |  — |
|31:8|   RSVD   |   r  | 0x0 |  — |

#### VAL field

<p>LPDDR2 MR2 OP value</p>

#### RSVD field

<p>Reserved</p>

### LP_MR3_OP register

- Absolute Address: 0x188
- Base Offset: 0x188
- Size: 0x4

<p>MRW OP value written to LPDDR2 MR3 (drive strength) during init.
JESD209-2F default 0x02 = DS 40ohm.</p>

|Bits|Identifier|Access|Reset|Name|
|----|----------|------|-----|----|
| 7:0|    VAL   |  rw  | 0x2 |  — |
|31:8|   RSVD   |   r  | 0x0 |  — |

#### VAL field

<p>LPDDR2 MR3 OP value</p>

#### RSVD field

<p>Reserved</p>

### STORE_STATS_MERGE register

- Absolute Address: 0x18C
- Base Offset: 0x18C
- Size: 0x4

<p>TASK-060. Writes COMBINED into an older uncommitted write to the same
{bank,row,col} in the wr CAM (two partial writes, one DRAM burst, two
Bs). Free-running; read as a delta around a run. With PAGE_STATS_HIT
(column ops) the aggregation ratio is (host writes - merges) / host
writes per column op. 0 when WR_MERGE_EN = 0. Under the record store
(WR_MERGE_EN = 0) with the MC-044 aggregation CAM built (AGG_DEPTH &gt; 0):
the AWs that joined an aggregation entry.</p>

|Bits|Identifier|Access|Reset|Name|
|----|----------|------|-----|----|
|31:0|    VAL   |   r  |  —  |  — |

#### VAL field

<p>write merges performed</p>

### STORE_STATS_RD_MERGE register

- Absolute Address: 0x190
- Base Offset: 0x190
- Size: 0x4

<p>TASK-060. Reads COMBINED into an older unissued read of the same
{bank,row,col} in the rd CAM (one DRAM burst, returned twice through
the pre-record-store return ring, each read framed to its own AxLEN;
not built on the record store). Free-running;
read as a delta around a run. With PAGE_STATS_HIT (column ops) the
aggregation ratio is (host reads - merges) / host reads per column
op. 0 when RD_MERGE_EN = 0. Under the record store with the MC-044
aggregation CAM built (AGG_DEPTH &gt; 0): the ARs that joined an
aggregation entry.</p>

|Bits|Identifier|Access|Reset|Name|
|----|----------|------|-----|----|
|31:0|    VAL   |   r  |  —  |  — |

#### VAL field

<p>read merges performed</p>

### SCHED_FAIR_CFG register

- Absolute Address: 0x1AC
- Base Offset: 0x1AC
- Size: 0x4

<p>Row-hit streak cap + batch fairness by AXI id. Once one (bank,
row) has taken streak_cap consecutive column commands while
records of other AXI ids wait, the waiting records are served
as a batch before the stream's next column (the batch also ends
the record lock). Takes effect immediately.</p>

| Bits|Identifier|Access|Reset|Name|
|-----|----------|------|-----|----|
|  0  | streak_en|  rw  | 0x1 |  — |
| 7:1 | RSVD_7_1 |   r  | 0x0 |  — |
| 15:8|streak_cap|  rw  | 0x20|  — |
|31:16|RSVD_31_16|   r  | 0x0 |  — |

#### streak_en field

<p>streak cap enable</p>

#### RSVD_7_1 field

<p>Reserved</p>

#### streak_cap field

<p>row-hit streak cap, consecutive column commands to one (bank, row) (0 = off)</p>

#### RSVD_31_16 field

<p>Reserved</p>

### SCHED_BANK_CNT_RD0 register

- Absolute Address: 0x1B0
- Base Offset: 0x1B0
- Size: 0x4

<p>Allocated entries per bank in one CAM, four banks per register,
an 8-bit lane each (bank 4k+i in bits [8i+7:8i] of register k).
A write counts from AW admission (data pending included) to its
eviction after the drain; a read from insert to issue. Range
0..the CAM's entries. Flopped in the store on aclk, the clock of
this block, so a read is a one-cycle-old snapshot. Lanes of banks
at or above the built NUM_BANKS read 0; all lanes read 0 on a
build without HEAD_REC_STORE.</p>

| Bits|Identifier|Access|Reset|Name|
|-----|----------|------|-----|----|
| 7:0 |    b0    |   r  |  —  |  — |
| 15:8|    b1    |   r  |  —  |  — |
|23:16|    b2    |   r  |  —  |  — |
|31:24|    b3    |   r  |  —  |  — |

#### b0 field

<p>entries of bank 4k+0</p>

#### b1 field

<p>entries of bank 4k+1</p>

#### b2 field

<p>entries of bank 4k+2</p>

#### b3 field

<p>entries of bank 4k+3</p>

### SCHED_BANK_CNT_RD1 register

- Absolute Address: 0x1B4
- Base Offset: 0x1B4
- Size: 0x4

<p>Allocated entries per bank in one CAM, four banks per register,
an 8-bit lane each (bank 4k+i in bits [8i+7:8i] of register k).
A write counts from AW admission (data pending included) to its
eviction after the drain; a read from insert to issue. Range
0..the CAM's entries. Flopped in the store on aclk, the clock of
this block, so a read is a one-cycle-old snapshot. Lanes of banks
at or above the built NUM_BANKS read 0; all lanes read 0 on a
build without HEAD_REC_STORE.</p>

| Bits|Identifier|Access|Reset|Name|
|-----|----------|------|-----|----|
| 7:0 |    b0    |   r  |  —  |  — |
| 15:8|    b1    |   r  |  —  |  — |
|23:16|    b2    |   r  |  —  |  — |
|31:24|    b3    |   r  |  —  |  — |

#### b0 field

<p>entries of bank 4k+0</p>

#### b1 field

<p>entries of bank 4k+1</p>

#### b2 field

<p>entries of bank 4k+2</p>

#### b3 field

<p>entries of bank 4k+3</p>

### SCHED_BANK_CNT_RD2 register

- Absolute Address: 0x1B8
- Base Offset: 0x1B8
- Size: 0x4

<p>Allocated entries per bank in one CAM, four banks per register,
an 8-bit lane each (bank 4k+i in bits [8i+7:8i] of register k).
A write counts from AW admission (data pending included) to its
eviction after the drain; a read from insert to issue. Range
0..the CAM's entries. Flopped in the store on aclk, the clock of
this block, so a read is a one-cycle-old snapshot. Lanes of banks
at or above the built NUM_BANKS read 0; all lanes read 0 on a
build without HEAD_REC_STORE.</p>

| Bits|Identifier|Access|Reset|Name|
|-----|----------|------|-----|----|
| 7:0 |    b0    |   r  |  —  |  — |
| 15:8|    b1    |   r  |  —  |  — |
|23:16|    b2    |   r  |  —  |  — |
|31:24|    b3    |   r  |  —  |  — |

#### b0 field

<p>entries of bank 4k+0</p>

#### b1 field

<p>entries of bank 4k+1</p>

#### b2 field

<p>entries of bank 4k+2</p>

#### b3 field

<p>entries of bank 4k+3</p>

### SCHED_BANK_CNT_RD3 register

- Absolute Address: 0x1BC
- Base Offset: 0x1BC
- Size: 0x4

<p>Allocated entries per bank in one CAM, four banks per register,
an 8-bit lane each (bank 4k+i in bits [8i+7:8i] of register k).
A write counts from AW admission (data pending included) to its
eviction after the drain; a read from insert to issue. Range
0..the CAM's entries. Flopped in the store on aclk, the clock of
this block, so a read is a one-cycle-old snapshot. Lanes of banks
at or above the built NUM_BANKS read 0; all lanes read 0 on a
build without HEAD_REC_STORE.</p>

| Bits|Identifier|Access|Reset|Name|
|-----|----------|------|-----|----|
| 7:0 |    b0    |   r  |  —  |  — |
| 15:8|    b1    |   r  |  —  |  — |
|23:16|    b2    |   r  |  —  |  — |
|31:24|    b3    |   r  |  —  |  — |

#### b0 field

<p>entries of bank 4k+0</p>

#### b1 field

<p>entries of bank 4k+1</p>

#### b2 field

<p>entries of bank 4k+2</p>

#### b3 field

<p>entries of bank 4k+3</p>

### SCHED_BANK_CNT_WR0 register

- Absolute Address: 0x1C0
- Base Offset: 0x1C0
- Size: 0x4

<p>Allocated entries per bank in one CAM, four banks per register,
an 8-bit lane each (bank 4k+i in bits [8i+7:8i] of register k).
A write counts from AW admission (data pending included) to its
eviction after the drain; a read from insert to issue. Range
0..the CAM's entries. Flopped in the store on aclk, the clock of
this block, so a read is a one-cycle-old snapshot. Lanes of banks
at or above the built NUM_BANKS read 0; all lanes read 0 on a
build without HEAD_REC_STORE.</p>

| Bits|Identifier|Access|Reset|Name|
|-----|----------|------|-----|----|
| 7:0 |    b0    |   r  |  —  |  — |
| 15:8|    b1    |   r  |  —  |  — |
|23:16|    b2    |   r  |  —  |  — |
|31:24|    b3    |   r  |  —  |  — |

#### b0 field

<p>entries of bank 4k+0</p>

#### b1 field

<p>entries of bank 4k+1</p>

#### b2 field

<p>entries of bank 4k+2</p>

#### b3 field

<p>entries of bank 4k+3</p>

### SCHED_BANK_CNT_WR1 register

- Absolute Address: 0x1C4
- Base Offset: 0x1C4
- Size: 0x4

<p>Allocated entries per bank in one CAM, four banks per register,
an 8-bit lane each (bank 4k+i in bits [8i+7:8i] of register k).
A write counts from AW admission (data pending included) to its
eviction after the drain; a read from insert to issue. Range
0..the CAM's entries. Flopped in the store on aclk, the clock of
this block, so a read is a one-cycle-old snapshot. Lanes of banks
at or above the built NUM_BANKS read 0; all lanes read 0 on a
build without HEAD_REC_STORE.</p>

| Bits|Identifier|Access|Reset|Name|
|-----|----------|------|-----|----|
| 7:0 |    b0    |   r  |  —  |  — |
| 15:8|    b1    |   r  |  —  |  — |
|23:16|    b2    |   r  |  —  |  — |
|31:24|    b3    |   r  |  —  |  — |

#### b0 field

<p>entries of bank 4k+0</p>

#### b1 field

<p>entries of bank 4k+1</p>

#### b2 field

<p>entries of bank 4k+2</p>

#### b3 field

<p>entries of bank 4k+3</p>

### SCHED_BANK_CNT_WR2 register

- Absolute Address: 0x1C8
- Base Offset: 0x1C8
- Size: 0x4

<p>Allocated entries per bank in one CAM, four banks per register,
an 8-bit lane each (bank 4k+i in bits [8i+7:8i] of register k).
A write counts from AW admission (data pending included) to its
eviction after the drain; a read from insert to issue. Range
0..the CAM's entries. Flopped in the store on aclk, the clock of
this block, so a read is a one-cycle-old snapshot. Lanes of banks
at or above the built NUM_BANKS read 0; all lanes read 0 on a
build without HEAD_REC_STORE.</p>

| Bits|Identifier|Access|Reset|Name|
|-----|----------|------|-----|----|
| 7:0 |    b0    |   r  |  —  |  — |
| 15:8|    b1    |   r  |  —  |  — |
|23:16|    b2    |   r  |  —  |  — |
|31:24|    b3    |   r  |  —  |  — |

#### b0 field

<p>entries of bank 4k+0</p>

#### b1 field

<p>entries of bank 4k+1</p>

#### b2 field

<p>entries of bank 4k+2</p>

#### b3 field

<p>entries of bank 4k+3</p>

### SCHED_BANK_CNT_WR3 register

- Absolute Address: 0x1CC
- Base Offset: 0x1CC
- Size: 0x4

<p>Allocated entries per bank in one CAM, four banks per register,
an 8-bit lane each (bank 4k+i in bits [8i+7:8i] of register k).
A write counts from AW admission (data pending included) to its
eviction after the drain; a read from insert to issue. Range
0..the CAM's entries. Flopped in the store on aclk, the clock of
this block, so a read is a one-cycle-old snapshot. Lanes of banks
at or above the built NUM_BANKS read 0; all lanes read 0 on a
build without HEAD_REC_STORE.</p>

| Bits|Identifier|Access|Reset|Name|
|-----|----------|------|-----|----|
| 7:0 |    b0    |   r  |  —  |  — |
| 15:8|    b1    |   r  |  —  |  — |
|23:16|    b2    |   r  |  —  |  — |
|31:24|    b3    |   r  |  —  |  — |

#### b0 field

<p>entries of bank 4k+0</p>

#### b1 field

<p>entries of bank 4k+1</p>

#### b2 field

<p>entries of bank 4k+2</p>

#### b3 field

<p>entries of bank 4k+3</p>

### SCHED_DIR_ADAPT register

- Absolute Address: 0x1D0
- Base Offset: 0x1D0
- Size: 0x4

<p>The bus leaves the current direction only when the other side
has work and the current one is dry, has fired no column of its
own for max(idle, the turnaround the switch costs: tRTW leaving
reads, tWTR leaving writes) cycles, the other side starves
(SCHED_DIR_STARVE), or the write queue
depth (schedulable head + head2 records over all banks, 0..2 x
NUM_BANKS) reaches wr_hi (0 = off) -- the writes then keep the bus
until it falls to wr_lo. Resets are the recommended values.</p>

| Bits|Identifier|Access|Reset|Name|
|-----|----------|------|-----|----|
|  0  |    en    |  rw  | 0x1 |  — |
|  1  |close_excl|  rw  | 0x0 |  — |
| 3:2 | RSVD_3_2 |   r  | 0x0 |  — |
| 7:4 |   close  |  rw  | 0x0 |  — |
| 13:8|   wr_hi  |  rw  | 0x0 |  — |
|15:14|RSVD_15_14|   r  | 0x0 |  — |
|21:16|   wr_lo  |  rw  | 0x4 |  — |
|23:22|RSVD_23_22|   r  | 0x0 |  — |
|31:24|   idle   |  rw  | 0x20|  — |

#### en field

<p>1 = the adaptive switch; 0 = BANK_PICK's register as before</p>

#### close_excl field

<p>1 = the owner closes the other side's row only while it has no column request in any bank</p>

#### RSVD_3_2 field

<p>Reserved</p>

#### close field

<p>own-column drought after which a BLOCKED owner may close a row the other direction holds open (the precharge courtesy otherwise parks it there until the bus turns). Reset 0: close at once, as the per-entry arbiter's owner does -- 1 / 2 / 4 cost the concurrent col_major_interleaved cell 0.89 / 0.85 / 0.81x in the proxy</p>

#### wr_hi field

<p>write depth that forces the writes (0 = no watermark, the reset: pumice runs read priority, where a watermark drain turned the bus every ~100 cycles on concurrent col_major_interleaved)</p>

#### RSVD_15_14 field

<p>Reserved</p>

#### wr_lo field

<p>write depth that releases a watermark drain</p>

#### RSVD_23_22 field

<p>Reserved</p>

#### idle field

<p>own-column drought before a switch, cycles (raised to the turnaround)</p>

### SCHED_DIR_STARVE register

- Absolute Address: 0x1D4
- Base Offset: 0x1D4
- Size: 0x4

<p>Cycles the waiting direction may hold live work with no column
of its own before it takes the bus (0 = no bound).</p>

| Bits|Identifier|Access|Reset|Name|
|-----|----------|------|-----|----|
| 11:0|  starve  |  rw  | 0x80|  — |
|31:12|RSVD_31_12|   r  | 0x0 |  — |

#### starve field

<p>starvation bound, cycles (reset 128 since 2026-12-17, ISSUE-025: the worst write wait is least near 128; a smaller bound turns the bus so often the writes get less service)</p>

#### RSVD_31_12 field

<p>Reserved</p>

### MON_CTRL register

- Absolute Address: 0x200
- Base Offset: 0x200
- Size: 0x4

<p>Source enables, the port monitors' packet classes, and their no-progress timeout.</p>

| Bits|Identifier|Access|Reset|Name|
|-----|----------|------|-----|----|
|  0  |   RD_EN  |  rw  | 0x0 |  — |
|  1  |   WR_EN  |  rw  | 0x0 |  — |
|  2  |  CORE_EN |  rw  | 0x0 |  — |
|  3  | ERROR_EN |  rw  | 0x1 |  — |
|  4  | COMPL_EN |  rw  | 0x0 |  — |
|  5  |TIMEOUT_EN|  rw  | 0x1 |  — |
|  6  | THRESH_EN|  rw  | 0x0 |  — |
| 11:8| FREQ_SEL |  rw  | 0x0 |  — |
|31:16|TIMEOUT_US|  rw  |0x3E8|  — |

#### RD_EN field

<p>read-port monitor enable (0 also clears its table)</p>

#### WR_EN field

<p>write-port monitor enable (0 also clears its table)</p>

#### CORE_EN field

<p>internal-event monitor (mc_monlite) enable</p>

#### ERROR_EN field

<p>port monitors: error packets (response errors, orphan beats, burst length)</p>

#### COMPL_EN field

<p>port monitors: completion packets with latency (one per transaction: trace volume)</p>

#### TIMEOUT_EN field

<p>port monitors: timeout packets (TIMEOUT_US with no progress)</p>

#### THRESH_EN field

<p>port monitors: threshold packets (ACTIVE_THRESH / LATENCY_THRESH)</p>

#### FREQ_SEL field

<p>counter_freq_invariant table index for the microsecond tick</p>

#### TIMEOUT_US field

<p>no-progress timeout in microseconds; 0 = never</p>

### MON_LATENCY_THRESH register

- Absolute Address: 0x204
- Base Offset: 0x204
- Size: 0x4

<p>Port monitors: a completion slower than this many cycles raises a Threshold packet (THRESH_EN).</p>

|Bits|Identifier|Access| Reset|Name|
|----|----------|------|------|----|
|31:0|    VAL   |  rw  |0x1000|  — |

#### VAL field

<p>cycles</p>

### MON_ROUTE register

- Absolute Address: 0x208
- Base Offset: 0x208
- Size: 0x4

<p>Bit [packet type] (ocelus_common_pkg PktType*): PKT_MASK drops that type at the port
monitors; ERR_SELECT sends that type to the error window, for both the port monitors
and mc_monlite. Default: Error (0) and Timeout (3) to the error window.</p>

| Bits|Identifier|Access|Reset|Name|
|-----|----------|------|-----|----|
| 15:0| PKT_MASK |  rw  | 0x0 |  — |
|31:16|ERR_SELECT|  rw  | 0x9 |  — |

#### PKT_MASK field

<p>port monitors: 1 drops the packet type</p>

#### ERR_SELECT field

<p>1 routes the packet type to the error window</p>

### MON_CORE_EV register

- Absolute Address: 0x20C
- Base Offset: 0x20C
- Size: 0x4

<p>mc_monlite event enables, bit [mc_event_e] (0x00-0x06 errors, 0x08-0x0F debug); the
port monitors' outstanding-transaction threshold. Default: every error event, no
debug events.</p>

| Bits|  Identifier |Access|Reset|Name|
|-----|-------------|------|-----|----|
| 15:0|    EV_EN    |  rw  | 0x7F|  — |
|31:16|ACTIVE_THRESH|  rw  | 0x8 |  — |

#### EV_EN field

<p>event enables, bit = event code</p>

#### ACTIVE_THRESH field

<p>port monitors: outstanding transactions above this -&gt; Threshold</p>

### MON_BASE_ADDR register

- Absolute Address: 0x210
- Base Offset: 0x210
- Size: 0x4

<p>First byte of the trace window (non-error packets).</p>

|Bits|Identifier|Access|Reset|Name|
|----|----------|------|-----|----|
|31:0|    VAL   |  rw  | 0x0 |  — |

### MON_LIMIT_ADDR register

- Absolute Address: 0x214
- Base Offset: 0x214
- Size: 0x4

<p>Last byte of the trace window; the writer wraps to BASE.</p>

|Bits|Identifier|Access|Reset|Name|
|----|----------|------|-----|----|
|31:0|    VAL   |  rw  | 0x0 |  — |

### MON_ERR_BASE_ADDR register

- Absolute Address: 0x218
- Base Offset: 0x218
- Size: 0x4

<p>First byte of the error window (3-beat records).</p>

|Bits|Identifier|Access|Reset|Name|
|----|----------|------|-----|----|
|31:0|    VAL   |  rw  | 0x0 |  — |

### MON_ERR_LIMIT_ADDR register

- Absolute Address: 0x21C
- Base Offset: 0x21C
- Size: 0x4

<p>Last byte of the error window.</p>

|Bits|Identifier|Access|Reset|Name|
|----|----------|------|-----|----|
|31:0|    VAL   |  rw  | 0x0 |  — |

### MON_WATERMARK register

- Absolute Address: 0x220
- Base Offset: 0x220
- Size: 0x4

<p>Beats buffered before the group writes them out (it also flushes on a timeout).</p>

| Bits|Identifier|Access|Reset|Name|
|-----|----------|------|-----|----|
| 15:0|   FLUSH  |  rw  | 0x8 |  — |
|31:16| ERR_FLUSH|  rw  | 0x3 |  — |

#### FLUSH field

<p>trace window, beats</p>

#### ERR_FLUSH field

<p>error window, beats (3 = every record)</p>

### MON_ERR_STATUS register

- Absolute Address: 0x224
- Base Offset: 0x224
- Size: 0x4

<p>Whole error records landed in the error window, and events the three sources lost
to a busy monitor bus. Both wrap / saturate; read as a delta.</p>

| Bits|Identifier|Access|Reset|Name|
|-----|----------|------|-----|----|
| 15:0| REC_COUNT|   r  |  —  |  — |
|31:16|  DROPPED |   r  |  —  |  — |

#### REC_COUNT field

<p>error records landed (wraps)</p>

#### DROPPED field

<p>events lost at the sources (saturating sum)</p>

### MON_RD_STATS register

- Absolute Address: 0x228
- Base Offset: 0x228
- Size: 0x4

| Bits| Identifier|Access|Reset|Name|
|-----|-----------|------|-----|----|
| 15:0|   ERRORS  |   r  |  —  |  — |
|31:16|COMPLETIONS|   r  |  —  |  — |

#### ERRORS field

<p>error + timeout packets emitted</p>

#### COMPLETIONS field

<p>completion packets emitted</p>

### MON_WR_STATS register

- Absolute Address: 0x22C
- Base Offset: 0x22C
- Size: 0x4

| Bits| Identifier|Access|Reset|Name|
|-----|-----------|------|-----|----|
| 15:0|   ERRORS  |   r  |  —  |  — |
|31:16|COMPLETIONS|   r  |  —  |  — |

#### ERRORS field

<p>error + timeout packets emitted</p>

#### COMPLETIONS field

<p>completion packets emitted</p>

### MON_CORE_STATS register

- Absolute Address: 0x230
- Base Offset: 0x230
- Size: 0x4

| Bits|Identifier|Access|Reset|Name|
|-----|----------|------|-----|----|
| 15:0|  ERRORS  |   r  |  —  |  — |
|31:16|   RSVD   |   r  | 0x0 |  — |

#### ERRORS field

<p>mc_monlite error packets emitted</p>

#### RSVD field

<p>reserved</p>

### PERF_CTRL register

- Absolute Address: 0x300
- Base Offset: 0x300
- Size: 0x4

<p>Write 1 to snap: every live counter is copied to its PERF_*
shadow and restarted in the same cycle -- from THAT cycle's
increment, not from zero, so no event is lost across the snap
(the row-outcome counters take a two-cycle-delayed snap; see
mc_perf_counters).</p>

|Bits|Identifier|Access|Reset|Name|
|----|----------|------|-----|----|
|  0 |   snap   |   w  | 0x0 |  — |
|31:1|   RSVD   |   r  | 0x0 |  — |

#### snap field

<p>pulse: snapshot and clear the performance counters</p>

#### RSVD field

<p>Reserved</p>

### PERF_INFO register

- Absolute Address: 0x304
- Base Offset: 0x304
- Size: 0x4

<p>Whether this build carries the counters.</p>

|Bits|Identifier|Access|Reset|Name|
|----|----------|------|-----|----|
|  0 |   built  |   r  |  —  |  — |
|31:1|   RSVD   |   r  | 0x0 |  — |

#### built field

<p>1 = the counters are built (<PRODUCT><em>PERF_CNT = 1); 0 = every PERF</em>* register reads 0</p>

#### RSVD field

<p>Reserved</p>

### PERF_CYCLES_LO register

- Absolute Address: 0x308
- Base Offset: 0x308
- Size: 0x4

<p>Cycles between the last two snaps, bits 31:0 (saturates at 2^48-1). Snapped by PERF_CTRL.snap.</p>

|Bits|Identifier|Access|Reset|Name|
|----|----------|------|-----|----|
|31:0|    VAL   |   r  |  —  |  — |

#### VAL field

<p>Cycles between the last two snaps, bits 31:0 (saturates at 2^48-1)</p>

### PERF_CYCLES_HI register

- Absolute Address: 0x30C
- Base Offset: 0x30C
- Size: 0x4

<p>Cycles between the last two snaps, bits 47:32. Snapped by PERF_CTRL.snap.</p>

| Bits|Identifier|Access|Reset|Name|
|-----|----------|------|-----|----|
| 15:0|    VAL   |   r  |  —  |  — |
|31:16|   RSVD   |   r  | 0x0 |  — |

#### VAL field

<p>Cycles between the last two snaps, bits 47:32</p>

#### RSVD field

<p>Reserved</p>

### PERF_CMD_RD register

- Absolute Address: 0x310
- Base Offset: 0x310
- Size: 0x4

<p>Read columns issued (RD + RDA). Snapped by PERF_CTRL.snap.</p>

|Bits|Identifier|Access|Reset|Name|
|----|----------|------|-----|----|
|31:0|    VAL   |   r  |  —  |  — |

#### VAL field

<p>Read columns issued (RD + RDA)</p>

### PERF_CMD_RDA register

- Absolute Address: 0x314
- Base Offset: 0x314
- Size: 0x4

<p>Read columns with auto-precharge (RDA; also in PERF_CMD_RD). Snapped by PERF_CTRL.snap.</p>

|Bits|Identifier|Access|Reset|Name|
|----|----------|------|-----|----|
|31:0|    VAL   |   r  |  —  |  — |

#### VAL field

<p>Read columns with auto-precharge (RDA; also in PERF_CMD_RD)</p>

### PERF_CMD_WR register

- Absolute Address: 0x318
- Base Offset: 0x318
- Size: 0x4

<p>Write columns issued (WR + WRA). Snapped by PERF_CTRL.snap.</p>

|Bits|Identifier|Access|Reset|Name|
|----|----------|------|-----|----|
|31:0|    VAL   |   r  |  —  |  — |

#### VAL field

<p>Write columns issued (WR + WRA)</p>

### PERF_CMD_WRA register

- Absolute Address: 0x31C
- Base Offset: 0x31C
- Size: 0x4

<p>Write columns with auto-precharge (WRA; also in PERF_CMD_WR). Snapped by PERF_CTRL.snap.</p>

|Bits|Identifier|Access|Reset|Name|
|----|----------|------|-----|----|
|31:0|    VAL   |   r  |  —  |  — |

#### VAL field

<p>Write columns with auto-precharge (WRA; also in PERF_CMD_WR)</p>

### PERF_CMD_ACT register

- Absolute Address: 0x320
- Base Offset: 0x320
- Size: 0x4

<p>ACTs issued, both command lanes. Snapped by PERF_CTRL.snap.</p>

|Bits|Identifier|Access|Reset|Name|
|----|----------|------|-----|----|
|31:0|    VAL   |   r  |  —  |  — |

#### VAL field

<p>ACTs issued, both command lanes</p>

### PERF_CMD_PRE register

- Absolute Address: 0x324
- Base Offset: 0x324
- Size: 0x4

<p>Precharges: PRE + PREA + every auto-precharge (RDA, WRA), both lanes. Snapped by PERF_CTRL.snap.</p>

|Bits|Identifier|Access|Reset|Name|
|----|----------|------|-----|----|
|31:0|    VAL   |   r  |  —  |  — |

#### VAL field

<p>Precharges: PRE + PREA + every auto-precharge (RDA, WRA), both lanes</p>

### PERF_ROW_HIT register

- Absolute Address: 0x328
- Base Offset: 0x328
- Size: 0x4

<p>Read columns whose first command at the pick was the column itself (row open). Snapped by PERF_CTRL.snap.</p>

|Bits|Identifier|Access|Reset|Name|
|----|----------|------|-----|----|
|31:0|    VAL   |   r  |  —  |  — |

#### VAL field

<p>Read columns whose first command at the pick was the column itself (row open)</p>

### PERF_ROW_EMPTY register

- Absolute Address: 0x32C
- Base Offset: 0x32C
- Size: 0x4

<p>Read columns whose first command at the pick was an ACT of their row (bank closed). Snapped by PERF_CTRL.snap.</p>

|Bits|Identifier|Access|Reset|Name|
|----|----------|------|-----|----|
|31:0|    VAL   |   r  |  —  |  — |

#### VAL field

<p>Read columns whose first command at the pick was an ACT of their row (bank closed)</p>

### PERF_ROW_CONFLICT register

- Absolute Address: 0x330
- Base Offset: 0x330
- Size: 0x4

<p>Read columns whose first command at the pick was a PRE of another open row. Snapped by PERF_CTRL.snap.</p>

|Bits|Identifier|Access|Reset|Name|
|----|----------|------|-----|----|
|31:0|    VAL   |   r  |  —  |  — |

#### VAL field

<p>Read columns whose first command at the pick was a PRE of another open row</p>

### PERF_AR_STALL register

- Absolute Address: 0x334
- Base Offset: 0x334
- Size: 0x4

<p>Cycles with arvalid high and arready low at the core's AXI port. Snapped by PERF_CTRL.snap.</p>

|Bits|Identifier|Access|Reset|Name|
|----|----------|------|-----|----|
|31:0|    VAL   |   r  |  —  |  — |

#### VAL field

<p>Cycles with arvalid high and arready low at the core's AXI port</p>

### PERF_RDQ_OCC_SUM_LO register

- Absolute Address: 0x338
- Base Offset: 0x338
- Size: 0x4

<p>Sum over cycles of the read bursts outstanding (AR handshake to RLAST), bits 31:0. Snapped by PERF_CTRL.snap.</p>

|Bits|Identifier|Access|Reset|Name|
|----|----------|------|-----|----|
|31:0|    VAL   |   r  |  —  |  — |

#### VAL field

<p>Sum over cycles of the read bursts outstanding (AR handshake to RLAST), bits 31:0</p>

### PERF_RDQ_OCC_SUM_HI register

- Absolute Address: 0x33C
- Base Offset: 0x33C
- Size: 0x4

<p>Same sum, bits 47:32. Snapped by PERF_CTRL.snap.</p>

| Bits|Identifier|Access|Reset|Name|
|-----|----------|------|-----|----|
| 15:0|    VAL   |   r  |  —  |  — |
|31:16|   RSVD   |   r  | 0x0 |  — |

#### VAL field

<p>Same sum, bits 47:32</p>

#### RSVD field

<p>Reserved</p>

### PERF_RDQ_OCC_MAX register

- Absolute Address: 0x340
- Base Offset: 0x340
- Size: 0x4

<p>Most read bursts outstanding in any cycle. Snapped by PERF_CTRL.snap.</p>

| Bits|Identifier|Access|Reset|Name|
|-----|----------|------|-----|----|
| 15:0|    VAL   |   r  |  —  |  — |
|31:16|   RSVD   |   r  | 0x0 |  — |

#### VAL field

<p>Most read bursts outstanding in any cycle</p>

#### RSVD field

<p>Reserved</p>

### PERF_RD_LAT_SUM_LO register

- Absolute Address: 0x344
- Base Offset: 0x344
- Size: 0x4

<p>Sum over cycles of the read bursts with an AR handshake and no R beat yet, bits 31:0 (Little's law: / PERF_RD_LAT_CNT = mean AR-to-first-R cycles). Snapped by PERF_CTRL.snap.</p>

|Bits|Identifier|Access|Reset|Name|
|----|----------|------|-----|----|
|31:0|    VAL   |   r  |  —  |  — |

#### VAL field

<p>Sum over cycles of the read bursts with an AR handshake and no R beat yet, bits 31:0 (Little's law: / PERF_RD_LAT_CNT = mean AR-to-first-R cycles)</p>

### PERF_RD_LAT_SUM_HI register

- Absolute Address: 0x348
- Base Offset: 0x348
- Size: 0x4

<p>Same sum, bits 47:32. Snapped by PERF_CTRL.snap.</p>

| Bits|Identifier|Access|Reset|Name|
|-----|----------|------|-----|----|
| 15:0|    VAL   |   r  |  —  |  — |
|31:16|   RSVD   |   r  | 0x0 |  — |

#### VAL field

<p>Same sum, bits 47:32</p>

#### RSVD field

<p>Reserved</p>

### PERF_RD_LAT_CNT register

- Absolute Address: 0x34C
- Base Offset: 0x34C
- Size: 0x4

<p>AR handshakes. Snapped by PERF_CTRL.snap.</p>

|Bits|Identifier|Access|Reset|Name|
|----|----------|------|-----|----|
|31:0|    VAL   |   r  |  —  |  — |

#### VAL field

<p>AR handshakes</p>

### ID register

- Absolute Address: 0xFF0
- Base Offset: 0xFF0
- Size: 0x4

| Bits|Identifier|Access|Reset|Name|
|-----|----------|------|-----|----|
| 7:0 |  version |   r  | 0x1 |  — |
| 15:8|  memtype |   r  | 0x0 |  — |
|23:16| n_phases |   r  | 0x2 |  — |
|31:24| module_id|   r  | 0xD2|  — |

#### version field

<p>Build version</p>

#### memtype field

<p>0=DDR2, 1=LPDDR2</p>

#### n_phases field

<p>Gear ratio (1, 2, or 4)</p>

#### module_id field

<p>Fixed 0xD2</p>

### BUILD register

- Absolute Address: 0xFF4
- Base Offset: 0xFF4
- Size: 0x4

|Bits|Identifier|Access|Reset|Name|
|----|----------|------|-----|----|
|31:0|    VAL   |   r  | 0x0 |  — |

#### VAL field

<p>Build hash word</p>
