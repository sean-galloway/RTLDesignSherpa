<!---
Markdown description for SystemRDL register map.

Don't override. Generated from: $root
-->

## granite_csr address map

- Absolute Address: 0x0
- Base Offset: 0x0
- Size: 0xFF8

<p>Configuration and observation registers for the granite DDR2/LPDDR2 product SKU. Address-for-address derived from pumice_csr.rdl; absent features are reserved rather than removed.</p>

|Offset|       Identifier      |                    Name                   |
|------|-----------------------|-------------------------------------------|
| 0x000|          CTRL         |              Control Register             |
| 0x004|         STATUS        |              Status Register              |
| 0x010| TIMINGS_RC_RCD_RP_RAS |      Timings: tRC / tRCD / tRP / tRAS     |
| 0x014|    TIMINGS_RFC_REFI   |           Timings: tRFC / tREFI           |
| 0x018|TIMINGS_RRD_FAW_WTR_CCD|     Timings: tRRD / tFAW / tWTR / tCCD    |
| 0x01C|   TIMINGS_CL_CWL_WR   |      Timings: CL / CWL / tWR / tRFCpb     |
| 0x020|          MR0          |              Mode Register 0              |
| 0x024|          MR1          |              Mode Register 1              |
| 0x028|          MR2          |              Mode Register 2              |
| 0x02C|          MR3          |              Mode Register 3              |
| 0x048|     REFRESH_TUNING    |               Refresh Tuning              |
| 0x04C|        ADDR_MAP       |                Address Map                |
| 0x050|     TIMINGS_RP_AP     |Timings: auto-precharge tRP per column path|
| 0x054|    TIMINGS_RTP_RTW    |            Timings: tRTP / tRTW           |
| 0x058|      INIT_TIMING0     |        Init Timing 0: tINIT / tDLLK       |
| 0x05C|      INIT_TIMING1     |  Init Timing 1: tMRD / tRP / tRFC (init)  |
| 0x060|       DFI_PHASE       |        DFI Command Phase Placement        |
| 0x064|       PHY_TIMING      |   PHY / DFI data timing + memory config   |
| 0x068|      SCHED_POLICY     |              Scheduler Policy             |
| 0x06C|      SCHED_WR_WM      |         Scheduler Write Watermarks        |
| 0x070|    PAGE_POLICY_CFG    |             Page Policy Config            |
| 0x074|    PAGE_TIMEOUT_CFG   |            Page Timeout Config            |
| 0x0A0|        CAL_CTRL       |            Calibration Control            |
| 0x0A4|    CAL_ZQ_INTERVAL    |                ZQ Interval                |
| 0x0A8|     CAL_ZQ_TIMING     |             ZQ Post-Grant Hold            |
| 0x0AC|    CAL_TRAIN_TIMING   |              Training Timing              |
| 0x0B0|   CAL_MRR32_DATA[0]   |            MRR32 Captured Data            |
| 0x0B4|   CAL_MRR32_DATA[1]   |            MRR32 Captured Data            |
| 0x0B8|   CAL_MRR32_DATA[2]   |            MRR32 Captured Data            |
| 0x0BC|   CAL_MRR32_DATA[3]   |            MRR32 Captured Data            |
| 0x0E0|   CAL_MRR40_DATA[0]   |            MRR40 Captured Data            |
| 0x0E4|   CAL_MRR40_DATA[1]   |            MRR40 Captured Data            |
| 0x0E8|   CAL_MRR40_DATA[2]   |            MRR40 Captured Data            |
| 0x0EC|   CAL_MRR40_DATA[3]   |            MRR40 Captured Data            |
| 0x0F0|       CAL_STATUS      |             Calibration Status            |
| 0x180|       LP_MR1_OP       |             LPDDR2 MR1 OP Data            |
| 0x184|       LP_MR2_OP       |             LPDDR2 MR2 OP Data            |
| 0x188|       LP_MR3_OP       |             LPDDR2 MR3 OP Data            |
| 0x18C|   STORE_STATS_MERGE   |         Store Stats: Write Merges         |
| 0x190|  STORE_STATS_RD_MERGE |          Store Stats: Read Merges         |
| 0x194|      SCHED_DIR_RP     | Scheduler Read-Priority Direction Register|
| 0x200|        MON_CTRL       |              Ocelus: Control              |
| 0x204|   MON_LATENCY_THRESH  |         Ocelus: Latency Threshold         |
| 0x208|       MON_ROUTE       |           Ocelus: Packet Routing          |
| 0x20C|      MON_CORE_EV      |          Ocelus: Internal Events          |
| 0x210|     MON_BASE_ADDR     |         Ocelus: Trace Window Base         |
| 0x214|     MON_LIMIT_ADDR    |         Ocelus: Trace Window Limit        |
| 0x218|   MON_ERR_BASE_ADDR   |         Ocelus: Error Window Base         |
| 0x21C|   MON_ERR_LIMIT_ADDR  |         Ocelus: Error Window Limit        |
| 0x220|     MON_WATERMARK     |          Ocelus: Flush Watermarks         |
| 0x224|     MON_ERR_STATUS    |           Ocelus: Error Records           |
| 0x228|      MON_RD_STATS     |         Ocelus: Read Monitor Stats        |
| 0x22C|      MON_WR_STATS     |        Ocelus: Write Monitor Stats        |
| 0x230|     MON_CORE_STATS    |        Ocelus: Internal Event Stats       |
| 0x300|       PERF_CTRL       |        Performance Counter Control        |
| 0x304|       PERF_INFO       |         Performance Counter Build         |
| 0x308|     PERF_CYCLES_LO    |               PERF_CYCLES_LO              |
| 0x30C|     PERF_CYCLES_HI    |               PERF_CYCLES_HI              |
| 0x310|      PERF_CMD_RD      |                PERF_CMD_RD                |
| 0x314|      PERF_CMD_RDA     |                PERF_CMD_RDA               |
| 0x318|      PERF_CMD_WR      |                PERF_CMD_WR                |
| 0x31C|      PERF_CMD_WRA     |                PERF_CMD_WRA               |
| 0x320|      PERF_CMD_ACT     |                PERF_CMD_ACT               |
| 0x324|      PERF_CMD_PRE     |                PERF_CMD_PRE               |
| 0x328|      PERF_ROW_HIT     |                PERF_ROW_HIT               |
| 0x32C|     PERF_ROW_EMPTY    |               PERF_ROW_EMPTY              |
| 0x330|   PERF_ROW_CONFLICT   |             PERF_ROW_CONFLICT             |
| 0x334|     PERF_AR_STALL     |               PERF_AR_STALL               |
| 0x338|  PERF_RDQ_OCC_SUM_LO  |            PERF_RDQ_OCC_SUM_LO            |
| 0x33C|  PERF_RDQ_OCC_SUM_HI  |            PERF_RDQ_OCC_SUM_HI            |
| 0x340|    PERF_RDQ_OCC_MAX   |              PERF_RDQ_OCC_MAX             |
| 0x344|   PERF_RD_LAT_SUM_LO  |             PERF_RD_LAT_SUM_LO            |
| 0x348|   PERF_RD_LAT_SUM_HI  |             PERF_RD_LAT_SUM_HI            |
| 0x34C|    PERF_RD_LAT_CNT    |              PERF_RD_LAT_CNT              |
| 0x350|      PERF_AGE_RET     |                PERF_AGE_RET               |
| 0x354|    PERF_AGE_RET_OOO   |              PERF_AGE_RET_OOO             |
| 0x358|    PERF_AGE_RET_TIE   |              PERF_AGE_RET_TIE             |
| 0x35C|   PERF_AGE_CYC_ANY0   |             PERF_AGE_CYC_ANY0             |
| 0x360|  PERF_AGE_CYC_MULTI0  |            PERF_AGE_CYC_MULTI0            |
| 0x364|  PERF_AGE_HEADS0_MAX  |            PERF_AGE_HEADS0_MAX            |
| 0x368|   PERF_AGE_RET_NONE0  |             PERF_AGE_RET_NONE0            |
| 0x36C|   PERF_AGE_RET_H2_0   |             PERF_AGE_RET_H2_0             |
| 0x370|   PERF_AGE_CYC_H2_0   |             PERF_AGE_CYC_H2_0             |
| 0x374|    PERF_QDEPTH_CFG    |              PERF_QDEPTH_CFG              |
| 0x378|   PERF_QDEPTH_WR_MAX  |             PERF_QDEPTH_WR_MAX            |
| 0x37C|   PERF_QDEPTH_RD_MAX  |             PERF_QDEPTH_RD_MAX            |
| 0x380|  PERF_QDEPTH_WR_OVER  |            PERF_QDEPTH_WR_OVER            |
| 0x384|  PERF_QDEPTH_RD_OVER  |            PERF_QDEPTH_RD_OVER            |
| 0xFF0|           ID          |                 Module ID                 |
| 0xFF4|         BUILD         |                 Build Hash                |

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
|30:8|      RSVD_30_8     |   r  | 0x0 |  — |
| 31 |     soft_reset     |  rw  | 0x0 |  — |

#### init_start field

<p>Write 1 to start init</p>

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

#### RSVD_30_8 field

<p>Reserved</p>

#### soft_reset field

<p>Write 1 to assert internal soft reset (self-clearing)</p>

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
memory-controllers BUG-004 (2026-11-18). Pinned by proof in
formal/mc_common/{mc_bank_timer,mc_global_timers}. Program the
JEDEC value from the part datasheet (the host's phase margin
included); do not add or subtract a cycle for the block.
PERFORMANCE CEILING: the per-bank windows (tRC, tRCD, tRP, tRAS
here, tWR, tRTP, tRP_AP_RD / tRP_AP_WR) run in 5-bit per-bank
timers (granite_core BANK_TW = 5). Every value 0..255 is still
enforced in full: a value above 31 arms the bank timers'
out-of-range guard (memory-controllers ISSUE-010), which holds
every bank for 2 x the largest of these fields after each
command, so no window is ever SHORTER than programmed -- but the
controller then issues one command per guard window, a large
throughput loss. DDR2 bank windows at &lt;= 100 MHz fit (tRC 7
worst case, pumice_device.ddr2_timings_mc_cycles).
RESETS: every bank-window reset is &lt;= 31, so an unprogrammed
controller never arms the guard. tRC and tRAS reset to 31 (they
were 60 and 40, which the pre-guard RTL saturated and enforced
as 31: the same windows, now stated as programmed). 31 MC
cycles is 310 ns at granite's fastest clock (100 MHz), against
the part's tRC 60 ns / tRAS 45 ns (MT47H64M16): JEDEC-safe at
any MC clock up to ~500 MHz. The host still programs the
derived timings before traffic (the board host does).</p>

| Bits|Identifier|Access|Reset|Name|
|-----|----------|------|-----|----|
| 7:0 |    tRC   |  rw  | 0x1F|  — |
| 15:8|   tRCD   |  rw  | 0xF |  — |
|23:16|    tRP   |  rw  | 0xF |  — |
|31:24|   tRAS   |  rw  | 0x1F|  — |

#### tRC field

<p>tRC -- MC cycles of command spacing, enforced as exactly N. Reset 31 (310 ns at 100 MHz &gt;= 60 ns)</p>

#### tRCD field

<p>tRCD -- MC cycles of command spacing, enforced as exactly N</p>

#### tRP field

<p>tRP -- MC cycles of command spacing, enforced as exactly N</p>

#### tRAS field

<p>tRAS -- MC cycles of command spacing, enforced as exactly N. Reset 31 (310 ns at 100 MHz &gt;= 45 ns)</p>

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

<p>tRFC (or tRFCab); the recovery counter is the full 16 bits, enforced as exactly N over the whole field (ISSUE-010)</p>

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

### TIMINGS_RP_AP register

- Absolute Address: 0x50
- Base Offset: 0x50
- Size: 0x4

<p>The tRP the bank timer's auto-precharge self-close reloads, in
MC cycles, per column path (memory-controllers MC-020 decision
2, 2026-11-22). The self-close fires the cycle its later
counter reaches zero -- tRAS from the ACT, or the column's
recovery (tRTP / tWR) -- and the DRAM starts its internal
precharge at the CK that recovery (or tRAS) ends, so the
distance from the fire to the next ACT is not the explicit
PRE's tRP: the read's internal close is BL/2 + tRTP - 2 CK
after the RD, the write's WL + BL/2 + tWR after the WR, and
the host derives each field as the exact hop to an ACT on the
row phase (pumice_device.ddr2_timings_mc_cycles: at 100 MHz
on the SKU's phases RD 1, WR 2, where the shared tRP of 2 put
the one-bank chain ACT -&gt; RDA -&gt; ACT at 7 MC against tRC's
6). Enforced as exactly N from the fire. Reset = tRP's reset,
so an unprogrammed register is the shared tRP of the RTL
before the fields; a host under the one-CK phase margin
programs tRP into both.</p>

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

<p>gear_ratio = log2(DFI_RATE), read-only: the build's DFI gear (granite_top_geared GEAR_RATIO), which the DFI plane runs. The Nexys A7 board build (DFI_RATE 4) reads 2; the DV default (DFI_RATE 2) reads 1.</p>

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

<p>Axis 1 (Rixner FR-FCFS variants). All fields 0 = build default.</p>

| Bits| Identifier|Access|Reset|Name|
|-----|-----------|------|-----|----|
| 1:0 | order_mode|  rw  | 0x0 |  — |
| 3:2 |  prio_sub |  rw  | 0x0 |  — |
| 5:4 |  row_sel  |  rw  | 0x0 |  — |
| 7:6 |  col_sel  |  rw  | 0x0 |  — |
| 9:8 |access_pref|  rw  | 0x0 |  — |
|  10 |  RSVD_10  |   r  | 0x0 |  — |
|  11 |   qos_en  |  rw  | 0x0 |  — |
|  12 | dual_issue|  rw  | 0x1 |  — |
|15:13| RSVD_15_13|   r  | 0x0 |  — |
|23:16| age_thresh|  rw  | 0x4 |  — |
|  24 |  dir_mode |  rw  | 0x0 |  — |
|31:25| RSVD_31_25|   r  | 0x0 |  — |

#### order_mode field

<p>0=build default, 1=in_order, 2=fr_fcfs, 3=age_threshold</p>

#### prio_sub field

<p>Priority sub-policy: 0=default, 1=none, 2=load_over_store, 3=age_boost</p>

#### row_sel field

<p>Row-arbiter select: 0=default(oldest), 1=most_pending, 2=fewest_pending</p>

#### col_sel field

<p>Column-arbiter select: 0=default(oldest), 1=most_pending, 2=fewest_pending</p>

#### access_pref field

<p>Address-arbiter class preference: 0=default, 1=column_first, 2=row_first, 3=precharge_first</p>

#### RSVD_10 field

<p>Reserved (was auto_precharge_en, never consumed: auto-precharge is driven by PAGE_POLICY_CFG.policy_mode -- static_close and the modes 5..7 predictors)</p>

#### qos_en field

<p>1 = factor AxQOS into the pick (highest ready first, age tie-break)</p>

#### dual_issue field

<p>Dual issue (memory-controllers MC-014): a ready demand ACT or PRE to another bank rides the same DFI word as a column (on DFI_PHASE.row_phase) instead of taking a command slot of its own; a row command that can ride the lane no longer takes a column's slot (one whose bank has columns pending still does). Takes effect only on a DUAL_ISSUE build, on DDR2, with row_phase different from rd_phase and wr_phase and one column command per DFI word. Filed from the 2026-11-12 sim: the single slot per MC cycle is the measured ceiling on the bank-parallel miss families (97 percent occupancy, an ACT every 9 cycles). Resets ON (the recommended setting; CSR reset ruling 2026-12-17): with DFI_PHASE.row_phase at its reset (equal to the column phases) the lane stays inert until row_phase is moved off them.</p>

#### RSVD_15_13 field

<p>Reserved</p>

#### age_thresh field

<p>Pool-age threshold of the FIFO store (HAS_AGE builds; granite's default since memory-controllers MC-058, the Micro Architect 2026-12-25). An entry is pushed at the largest live age across ALL bank queues (both directions), plus one unless a retirement lands at the same edge, 0 into an empty pool; every age steps toward 0 on each retirement and saturates there, so age 0 marks the pool's oldest. A bank-queue head at age 0 that has waited age_thresh - 1 cycles there is aged, and BANK_PICK takes aged heads first inside a class, round-robin among them (the tie-break only: the PRE courtesy and the row lane ignore it, LANE_AGED / PRE_COURTESY_AGED 0). 0 = off: the class pick round-robins. RESET 4: against 0 on the 285-cell char suite, bandwidth 0.999x and read latency mean 0.955x (1: 0.994x / 0.937x, single-direction column streams lose a cycle at each bank change; 16: 1.000x / 0.985x; 64: never fires). Inert at HAS_AGE 0</p>

#### dir_mode field

<p>Direction register mode (memory-controllers MC-024). 0 = symmetric (RESET: the most generic setting, the Micro Architect's 2026-11-24 rule): both directions capped at SCHED_WR_WM.wr_batch_max, the bus turns when a direction drains or hits the cap. 1 = read priority: a read hold has no cap, a write hold is capped at SCHED_DIR_RP.wr_burst columns, and the bus also turns to the writes when a write head has waited SCHED_DIR_RP.wr_starve cycles with no write column. Priced in the SKU model at wr_starve 512 / wr_burst 128 on the mixed cell: 299 / 454 MB/s write / read (union 599 against 555), read latency 12.8 mean / 256 max cycles (19 / 450), 140 MB/s of writes while reads keep the bus busy, one mode on every refresh phase. Change it only while the controller is idle.</p>

#### RSVD_31_25 field

<p>Reserved</p>

### SCHED_WR_WM register

- Absolute Address: 0x6C
- Base Offset: 0x6C
- Size: 0x4

<p>INERT in granite: wr_high_wm / wr_low_wm are read only by the
FRFCFS research arbiter (mc_cmd_arb_frfcfs). granite builds the
per-bank pick core (SCHED_CORE = BANK_PICK, required by the FIFO
store), and mc_scheduler_plane ties both fields off for it, so
writing them changes nothing; the pick's direction register
(held while a direction has work pending, capped by
wr_batch_max) does this job. Found 2026-11-01 (granite TASK-003):
a 4/2 setting looked like a fix for the mixed window's run-length
states in sim and on the board, and both were the run-to-run
state change, not the register. The text below is pumice's,
where the fields are live.</p>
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
|23:16|wr_batch_max|   r  | 0xFF|  — |
|31:24|    RSVD    |   r  | 0x0 |  — |

#### wr_high_wm field

<p>Start back-to-back write drain when the write buffer crosses this. INERT in granite (see the register).</p>

#### wr_low_wm field

<p>Stop the drain when occupancy falls to this. INERT in granite (see the register).</p>

#### wr_batch_max field

<p>Direction batch cap: consecutive column fires in one
direction (read or write) before the scheduler hands the
bus to the other direction while it is waiting. Read-only
in granite at GRANITE_DIR_BATCH_MAX (=255, the field
maximum; measured best of 64/128/255 on concurrent
read+write, 2026-10-30). Until then the controller was
built with no cap at all while this field read 16.</p>

#### RSVD field

<p>Reserved</p>

### PAGE_POLICY_CFG register

- Absolute Address: 0x70
- Base Offset: 0x70
- Size: 0x4

<p>Axis 2 mode select + adapt_access counter shape. 0 = build default. Resets to 4 (hybrid) -- see policy_mode.</p>

| Bits| Identifier|Access|Reset|Name|
|-----|-----------|------|-----|----|
| 2:0 |policy_mode|  rw  | 0x4 |  — |
|  3  |   RSVD_3  |   r  | 0x0 |  — |
| 5:4 |  RSVD_5_4 |   r  | 0x0 |  — |
| 9:6 |  RSVD_9_6 |   r  | 0x0 |  — |
|13:10| RSVD_13_10|   r  | 0x0 |  — |
|31:14|    RSVD   |   r  | 0x0 |  — |

#### policy_mode field

<p>0=build default, 1=static_open, 2=static_close, 3=fixed_open, 4=hybrid. RESET IS 4 (hybrid), with PAGE_TIMEOUT_CFG.tr_init 2 (changed from 3 on 2026-10-31, granite TASK-003). Hybrid: auto-precharge on the column when a different row is already queued behind it in its bank; on a drained queue only where the bank's close history allows it (rows short-lived and followed by a different row, no re-open of a closed row since); the fixed_open idle timeout closes everything else. MEASURED ON THE BOARD 2026-10-31 at 100 MHz (DDR2-400, peak 800 MB/s), 60 cells shared with LiteDRAM, all integrity-clean: the hybrid is within 1 percent of the best granite mode on 59 of 60 (fixed_open 50, open page 46) and against LiteDRAM wins 42, ties 15, loses 3. It keeps open page's bank-interleaved column walk (686 MB/s; fixed_open 616) and fixed_open's multi-thread half_oct (380 at 4 threads; open page 310). The one cell more than 1 percent behind was col_major_interleaved at 16-beat bursts (704, open page 730): the close-on-drain predictor disarmed after every correct auto-precharge on rows over 8 columns. Fixed the same day (mc_page_policy, an AP followed by a different row keeps the bank armed): 729 on the board, and the hybrid is within 1 percent of the best granite mode on all 60 cells. Mode 3 (fixed_open, background precharge on bank idle, no auto-precharge) was the reset until 2026-10-31 and stays the pumice default. 5 RETIRED 2026-09-27 (was adapt_access) and 6/7 RETIRED 2026-09-26 (were rbl_static/rbl_dyn) -- a write of 5..7 falls through to the build default. See granite TASK-003 and pumice TASK-013/014.</p>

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
| 7:0 |  tr_init |  rw  | 0x2 |  — |
| 15:8| RSVD_15_8|   r  | 0x0 |  — |
|23:16|RSVD_23_16|   r  | 0x0 |  — |
|31:24|RSVD_31_24|   r  | 0x0 |  — |

#### tr_init field

<p>TR init: idle MC cycles a row is held open before the background precharge fires. fixed_open (policy_mode=3) uses this alone; the hybrid (policy_mode=4, the reset) uses it for the rows it does not auto-precharge. RESET IS 2, the measured optimum, changed from 0 on 2026-09-27 together with policy_mode. tr_init=0 DISABLES the timeout entirely (see f_tr/r_idle in pumice_page_policy.sv) -- it is not a build-default sentinel on this field, so a reset of 0 silently disabled mode 3 and is why these two resets must move together. MEASURED ON THE BOARD 2026-09-27 at 75 MHz BL4 x16 against a 600 MB/s peak, 24 cells over four scenario families, all integrity-clean: TR=1 and TR=2 identical, and TR=2 gives +9.1% col_major (195.2 -&gt; 212.9 MB/s) and +35.1% col_major_interleaved (262.1 -&gt; 354.1), exactly flat on incremental (561.1) and row_major (572.0), with no scenario regressing. The cliff is between 2 and 3 on col_major, which is why 2 and not 4. This change was made and REVERTED on 2026-09-26 because BUG-003 let a short timeout push a rejected pick to the DRAM; BUG-003 was fixed 2026-09-27 and the board run above is post-fix with mismatched=0 on every cell.</p>

#### RSVD_15_8 field

<p>Reserved (was tr_min, the adapt_time TR lower clamp). RETIRED 2026-09-27 with mode 4 -- fixed_open uses tr_init alone. Bit position held so tr_init does not move.</p>

#### RSVD_23_16 field

<p>Reserved (was tr_max, the adapt_time TR upper clamp). RETIRED 2026-09-27 with mode 4.</p>

#### RSVD_31_24 field

<p>Reserved (was tr_step, the adapt_time TR adjustment step). RETIRED 2026-09-27 with mode 4.</p>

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

<p>TASK-006. Writes MERGED into a live, uncommitted write entry of the same
{bank,row,col} in the FIFO store (their strobed bytes land in that entry,
which then owes a second B). Free-running; read as a delta around a run.
0 when STORE_MERGE_EN = 0.</p>

|Bits|Identifier|Access|Reset|Name|
|----|----------|------|-----|----|
|31:0|    VAL   |   r  |  —  |  — |

#### VAL field

<p>write merges performed</p>

### STORE_STATS_RD_MERGE register

- Absolute Address: 0x190
- Base Offset: 0x190
- Size: 0x4

<p>TASK-006. Reads COMBINED into a live, unissued read entry of the same
{bank,row,col} in the FIFO store (one DRAM burst, returned twice through
the return ring as a shadow ticket). Free-running; read as a delta around
a run. 0 when STORE_MERGE_EN = 0.</p>

|Bits|Identifier|Access|Reset|Name|
|----|----------|------|-----|----|
|31:0|    VAL   |   r  |  —  |  — |

#### VAL field

<p>read merges performed</p>

### SCHED_DIR_RP register

- Absolute Address: 0x194
- Base Offset: 0x194
- Size: 0x4

<p>The read-priority direction register's two knobs (memory-controllers MC-024), read only when SCHED_POLICY.dir_mode = 1. Together they set the write share while reads keep the bus busy, and the mixed cell's union falls as that share rises (char_results/model_mc024_read_priority_2026-11-24.md). Reset 512 / 128, the Micro Architect's choice of 2026-11-24. Static configuration: change only while the controller is idle.</p>

| Bits|Identifier|Access|Reset|Name|
|-----|----------|------|-----|----|
| 11:0| wr_starve|  rw  |0x200|  — |
|15:12|RSVD_15_12|   r  | 0x0 |  — |
|23:16| wr_burst |  rw  | 0x80|  — |
|31:24|RSVD_31_24|   r  | 0x0 |  — |

#### wr_starve field

<p>Write-starvation bound, MC cycles: the direction register turns to the writes when a write head has been queued this long with no write column fired. 0 = never (writes wait for the reads to drain). Reset 512.</p>

#### RSVD_15_12 field

<p>Reserved</p>

#### wr_burst field

<p>Write hold cap, columns: a write hold turns the bus back to waiting reads after this many write columns. 0 = no cap. Reset 128. Longer bursts give the writes more of a contended bus with fewer turnarounds; the worst read waits about one burst (~2 cycles a column).</p>

#### RSVD_31_24 field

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
shadow and restarted from zero in the same cycle.</p>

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

### PERF_AGE_RET register

- Absolute Address: 0x350
- Base Offset: 0x350
- Size: 0x4

<p>Retirements (bank-queue pops: one per column command). Snapped by PERF_CTRL.snap.</p>

|Bits|Identifier|Access|Reset|Name|
|----|----------|------|-----|----|
|31:0|    VAL   |   r  |  —  |  — |

#### VAL field

<p>Retirements (bank-queue pops)</p>

### PERF_AGE_RET_OOO register

- Absolute Address: 0x354
- Base Offset: 0x354
- Size: 0x4

<p>Retirements of a queue head that was NOT at age 0 while another head WAS at age 0: the pick passed over the oldest class, out of age order (also in PERF_AGE_RET). Snapped by PERF_CTRL.snap.</p>

|Bits|Identifier|Access|Reset|Name|
|----|----------|------|-----|----|
|31:0|    VAL   |   r  |  —  |  — |

#### VAL field

<p>Retirements of a head not at age 0 while another head was at age 0 (out of age order)</p>

### PERF_AGE_RET_TIE register

- Absolute Address: 0x358
- Base Offset: 0x358
- Size: 0x4

<p>Retirements of a head at age 0 while two or more heads were at age 0: the pick's rotation chose among them (also in PERF_AGE_RET). Snapped by PERF_CTRL.snap.</p>

|Bits|Identifier|Access|Reset|Name|
|----|----------|------|-----|----|
|31:0|    VAL   |   r  |  —  |  — |

#### VAL field

<p>Retirements of a head at age 0 with two or more heads at age 0</p>

### PERF_AGE_CYC_ANY0 register

- Absolute Address: 0x35C
- Base Offset: 0x35C
- Size: 0x4

<p>Cycles with one or more queue heads at age 0. Snapped by PERF_CTRL.snap.</p>

|Bits|Identifier|Access|Reset|Name|
|----|----------|------|-----|----|
|31:0|    VAL   |   r  |  —  |  — |

#### VAL field

<p>Cycles with one or more queue heads at age 0</p>

### PERF_AGE_CYC_MULTI0 register

- Absolute Address: 0x360
- Base Offset: 0x360
- Size: 0x4

<p>Cycles with two or more queue heads at age 0 (also in PERF_AGE_CYC_ANY0). Snapped by PERF_CTRL.snap.</p>

|Bits|Identifier|Access|Reset|Name|
|----|----------|------|-----|----|
|31:0|    VAL   |   r  |  —  |  — |

#### VAL field

<p>Cycles with two or more queue heads at age 0</p>

### PERF_AGE_HEADS0_MAX register

- Absolute Address: 0x364
- Base Offset: 0x364
- Size: 0x4

<p>Most queue heads at age 0 in any cycle (0 .. 16). Snapped by PERF_CTRL.snap.</p>

|Bits|Identifier|Access|Reset|Name|
|----|----------|------|-----|----|
| 7:0|    VAL   |   r  |  —  |  — |
|31:8|   RSVD   |   r  | 0x0 |  — |

#### VAL field

<p>Most queue heads at age 0 in any cycle</p>

#### RSVD field

<p>Reserved</p>

### PERF_AGE_RET_NONE0 register

- Absolute Address: 0x368
- Base Offset: 0x368
- Size: 0x4

<p>Retirements while NO queue head was at age 0: the store's registered retirement strobe had not stepped the ages yet (back-to-back columns), so the pick had no age class to honour (also in PERF_AGE_RET). Snapped by PERF_CTRL.snap.</p>

|Bits|Identifier|Access|Reset|Name|
|----|----------|------|-----|----|
|31:0|    VAL   |   r  |  —  |  — |

#### VAL field

<p>Retirements while no queue head was at age 0</p>

### PERF_AGE_RET_H2_0 register

- Absolute Address: 0x36C
- Base Offset: 0x36C
- Size: 0x4

<p>Retirements of a queue whose SECOND record (head2) was at age 0 as well: after the pop that queue still shows an aged head (also in PERF_AGE_RET). Snapped by PERF_CTRL.snap.</p>

|Bits|Identifier|Access|Reset|Name|
|----|----------|------|-----|----|
|31:0|    VAL   |   r  |  —  |  — |

#### VAL field

<p>Retirements whose queue's second record was at age 0</p>

### PERF_AGE_CYC_H2_0 register

- Absolute Address: 0x370
- Base Offset: 0x370
- Size: 0x4

<p>Cycles with one or more second records (head2) at age 0: two entries of one bank queue at age 0. Snapped by PERF_CTRL.snap.</p>

|Bits|Identifier|Access|Reset|Name|
|----|----------|------|-----|----|
|31:0|    VAL   |   r  |  —  |  — |

#### VAL field

<p>Cycles with one or more second records at age 0</p>

### PERF_QDEPTH_CFG register

- Absolute Address: 0x374
- Base Offset: 0x374
- Size: 0x4

<p>Bank-queue depth under test, per direction. PERF_QDEPTH_WR_OVER / RD_OVER count the pushes into a queue that already holds this many entries or more: the pushes a queue of this depth would have refused. Measurement only; it changes no behaviour.</p>

|Bits|Identifier|Access|Reset|Name|
|----|----------|------|-----|----|
| 7:0| wr_thresh|  rw  | 0x8 |  — |
|15:8| rd_thresh|  rw  | 0x8 |  — |

#### wr_thresh field

<p>Write bank-queue depth under test</p>

#### rd_thresh field

<p>Read bank-queue depth under test</p>

### PERF_QDEPTH_WR_MAX register

- Absolute Address: 0x378
- Base Offset: 0x378
- Size: 0x4

<p>The deepest any write bank queue got in the window. Snapped by PERF_CTRL.snap.</p>

|Bits|Identifier|Access|Reset|Name|
|----|----------|------|-----|----|
| 7:0|    VAL   |   r  |  —  |  — |

#### VAL field

<p>Entries in the deepest write bank queue</p>

### PERF_QDEPTH_RD_MAX register

- Absolute Address: 0x37C
- Base Offset: 0x37C
- Size: 0x4

<p>The deepest any read bank queue got in the window. Snapped by PERF_CTRL.snap.</p>

|Bits|Identifier|Access|Reset|Name|
|----|----------|------|-----|----|
| 7:0|    VAL   |   r  |  —  |  — |

#### VAL field

<p>Entries in the deepest read bank queue</p>

### PERF_QDEPTH_WR_OVER register

- Absolute Address: 0x380
- Base Offset: 0x380
- Size: 0x4

<p>Write pushes into a bank queue already holding PERF_QDEPTH_CFG.wr_thresh entries or more. Snapped by PERF_CTRL.snap.</p>

|Bits|Identifier|Access|Reset|Name|
|----|----------|------|-----|----|
|31:0|    VAL   |   r  |  —  |  — |

#### VAL field

<p>Write pushes at or over the depth under test</p>

### PERF_QDEPTH_RD_OVER register

- Absolute Address: 0x384
- Base Offset: 0x384
- Size: 0x4

<p>Read pushes into a bank queue already holding PERF_QDEPTH_CFG.rd_thresh entries or more. Snapped by PERF_CTRL.snap.</p>

|Bits|Identifier|Access|Reset|Name|
|----|----------|------|-----|----|
|31:0|    VAL   |   r  |  —  |  — |

#### VAL field

<p>Read pushes at or over the depth under test</p>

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
