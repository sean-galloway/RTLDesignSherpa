<!---
Markdown description for SystemRDL register map.

Don't override. Generated from: $root
-->

## diorite_csr address map

- Absolute Address: 0x0
- Base Offset: 0x0
- Size: 0xFF8

<p>Configuration and observation registers for the diorite DDR4 product SKU. gabbro's map with the DDR4 treatment of the shared registers, plus andesite's DDR4 registers.</p>

|Offset|       Identifier      |                    Name                   |
|------|-----------------------|-------------------------------------------|
| 0x000|          CTRL         |              Control Register             |
| 0x004|         STATUS        |              Status Register              |
| 0x010| TIMINGS_RC_RCD_RP_RAS |      Timings: tRC / tRCD / tRP / tRAS     |
| 0x014|    TIMINGS_RFC_REFI   |           Timings: tRFC / tREFI           |
| 0x018|TIMINGS_RRD_FAW_WTR_CCD|     Timings: tRRD / tFAW / tWTR / tCCD    |
| 0x01C|   TIMINGS_CL_CWL_WR   |                Timings: tWR               |
| 0x020|          MR0          |              Mode Register 0              |
| 0x024|          MR1          |              Mode Register 1              |
| 0x028|          MR2          |              Mode Register 2              |
| 0x02C|          MR3          |              Mode Register 3              |
| 0x048|     REFRESH_TUNING    |               Refresh Tuning              |
| 0x04C|        ADDR_MAP       |                Address Map                |
| 0x054|    TIMINGS_RTP_RTW    |            Timings: tRTP / tRTW           |
| 0x058|      INIT_TIMING0     |        Init Timing 0: tINIT / tDLLK       |
| 0x05C|      INIT_TIMING1     |            Init Timing 1: tMRD            |
| 0x060|       DFI_PHASE       |        DFI Command Phase Placement        |
| 0x064|       PHY_TIMING      |   PHY / DFI data timing + memory config   |
| 0x068|      SCHED_POLICY     |              Scheduler Policy             |
| 0x06C|      SCHED_WR_WM      |         Scheduler Write Watermarks        |
| 0x070|    PAGE_POLICY_CFG    |             Page Policy Config            |
| 0x074|    PAGE_TIMEOUT_CFG   |            Page Timeout Config            |
| 0x078|     TIMINGS_RP_AP     |Timings: auto-precharge tRP per column path|
| 0x0C0|      INIT_TIMING2     |               Init Timings 2              |
| 0x0C4|         ZQ_CFG        |           ZQ Calibration Config           |
| 0x0C8|      ZQ_INTERVAL      |          ZQ Calibration Interval          |
| 0x0CC|       ZQ_STATUS       |           ZQ Calibration Status           |
| 0x0D0|       WRLVL_CFG       |           Write Leveling Config           |
| 0x0D4|     WRLVL_TIMING0     |          Write Leveling Timings 0         |
| 0x0D8|     WRLVL_TIMING1     |          Write Leveling Timings 1         |
| 0x0DC|     WRLVL_TIMING2     |          Write Leveling Timings 2         |
| 0x0F4|     WRLVL_STATUS0     |           Write Leveling Status           |
| 0x0F8|     WRLVL_STATUS1     |          Write Leveling Status 1          |
| 0x0FC|    ZQ_OBS_INTERVAL    |    ZQ Calibration Interval Observation    |
| 0x140|        REF_CTRL       |            Refresh Mode Control           |
| 0x15C|     REF_STATS_REF     |          Refresh Stats: Refreshes         |
| 0x18C|   STORE_STATS_MERGE   |         Store Stats: Write Merges         |
| 0x190|  STORE_STATS_RD_MERGE |          Store Stats: Read Merges         |
| 0x194|      SCHED_DIR_RP     | Scheduler Read-Priority Direction Register|
| 0x198|       REF_STATUS      |               Refresh Status              |
| 0x1D8|   REF_STATS_POSTPONE  |       Refresh Stats: Postpone Events      |
| 0x1DC|    REF_STATS_PULLIN   |       Refresh Stats: Pull-In Events       |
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
| 0x240|          MR4          |              Mode Register 4              |
| 0x244|          MR5          |              Mode Register 5              |
| 0x248|          MR6          |              Mode Register 6              |
| 0x24C|     TIMINGS_BG_LS     |       Timings: DDR4 bank-group L / S      |
| 0x250|      REF_FGR_CFG      |      Fine-Granularity Refresh Config      |
| 0x254|    TIMINGS_RFC_FGR    |           Timings: tRFC 2x / 4x           |
| 0x258|      INIT_TIMING3     |       Init Timing 3: DDR4 CKE / tMOD      |
| 0x25C|       ZQ_LP4_CFG      |         ZQ Calibration: LPDDR4 MPC        |
| 0x2A0|       MR_DECODE       |        Mode-Register Policy Decode        |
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

<p>Init restart. Init starts by itself out of reset (the DDR4
sequencer does not wait for dfi_init_complete, MC-066): program
every init-time register (INIT_*, MR0..MR6) and restart init
after changing them.</p>

|Bits|    Identifier    |Access|Reset|Name|
|----|------------------|------|-----|----|
|  0 |      RSVD_0      |   r  | 0x0 |  — |
|  1 |init_force_restart|  rw  | 0x0 |  — |
|31:2|     RSVD_31_2    |   r  | 0x0 |  — |

#### RSVD_0 field

<p>Reserved (init_start in the DDR2 / DDR3 research maps: diorite's init starts out of reset)</p>

#### init_force_restart field

<p>Write 1 to re-run the DDR4 init sequence
(mc_xddr4_init_sequencer csr_init_trigger) with the current
INIT_* and MR0..MR6 values (single pulse, reads 0).
STATUS.init_done drops and no new ACT / RD / WR is issued
until it is set again; host requests keep being accepted and
wait in the queues. NO QUIESCE (MC-066): unlike gabbro, the
DDR4 sequencer drops RESET# at once, so restart only while
the controller is idle (no outstanding AXI transaction).
JESD79-4 does not promise array contents across RESET#.</p>

#### RSVD_31_2 field

<p>Reserved</p>

### STATUS register

- Absolute Address: 0x4
- Base Offset: 0x4
- Size: 0x4

<p>Init status (andesite's layout).</p>

|Bits|Identifier|Access|Reset|Name|
|----|----------|------|-----|----|
|  0 | init_done|   r  |  —  |  — |
|  1 |init_error|   r  |  —  |  — |
|31:2| RSVD_31_2|   r  | 0x0 |  — |

#### init_done field

<p>Init complete</p>

#### init_error field

<p>Init error: a memory type the sequencer does not build (the DDR4 branch only)</p>

#### RSVD_31_2 field

<p>Reserved</p>

### TIMINGS_RC_RCD_RP_RAS register

- Absolute Address: 0x10
- Base Offset: 0x10
- Size: 0x4

<p>Packed core per-bank JEDEC windows, in MC (controller) cycles.
EVERY JEDEC timing field in this map is a count of MC cycles of
COMMAND SPACING: a window programmed to N is enforced as exactly
N cycles between the two commands. Program the JEDEC value from
the part datasheet. Resets are the diorite_core T_* defaults
(DDR4-1600 x8 at 200 MHz).
PERFORMANCE CEILING: the per-bank windows (tRC, tRCD, tRP, tRAS
here, tWR, tRTP, tRP_AP_RD / tRP_AP_WR) run in 5-bit per-bank
timers (diorite_core BANK_TW = 5). Every value 0..255 is still
enforced in full: a value above 31 arms the bank timers'
out-of-range guard (memory-controllers ISSUE-010), which holds
every bank for 2 x the largest of these fields after each
command, so no window is ever SHORTER than programmed -- but the
controller then issues one command per guard window, a large
throughput loss.</p>

| Bits|Identifier|Access|Reset|Name|
|-----|----------|------|-----|----|
| 7:0 |    tRC   |  rw  | 0xA |  — |
| 15:8|   tRCD   |  rw  | 0x3 |  — |
|23:16|    tRP   |  rw  | 0x3 |  — |
|31:24|   tRAS   |  rw  | 0x7 |  — |

#### tRC field

<p>tRC -- MC cycles of command spacing, enforced as exactly N up to 31, never shorter above it (out-of-range guard, slow) (48.75 ns -&gt; 10)</p>

#### tRCD field

<p>tRCD -- MC cycles of command spacing, enforced as exactly N up to 31, never shorter above it (out-of-range guard, slow) (13.75 ns -&gt; 3)</p>

#### tRP field

<p>tRP -- MC cycles of command spacing, enforced as exactly N up to 31, never shorter above it (out-of-range guard, slow) (13.75 ns -&gt; 3)</p>

#### tRAS field

<p>tRAS -- MC cycles of command spacing, enforced as exactly N up to 31, never shorter above it (out-of-range guard, slow) (35 ns -&gt; 7)</p>

### TIMINGS_RFC_REFI register

- Absolute Address: 0x14
- Base Offset: 0x14
- Size: 0x4

<p>All-bank refresh recovery and interval, MC cycles. tRFC is the
1x (normal) recovery; the 2x / 4x fine-granularity values are
TIMINGS_RFC_FGR, the mode REF_FGR_CFG. The elastic refresh
options are REF_CTRL.</p>

| Bits|Identifier|Access|Reset|Name|
|-----|----------|------|-----|----|
| 15:0|   tRFC   |  rw  | 0x34|  — |
|31:16|   tREFI  |  rw  |0x618|  — |

#### tRFC field

<p>tRFC (1x, tRFC1) -- REF to the next ACT/REF (4 Gb: 260 ns -&gt; 52). The recovery counter is the full 16 bits: enforced as exactly N over the whole field (ISSUE-010)</p>

#### tREFI field

<p>tREFI -- average refresh interval (7.8 us -&gt; 1560)</p>

### TIMINGS_RRD_FAW_WTR_CCD register

- Absolute Address: 0x18
- Base Offset: 0x18
- Size: 0x4

<p>Inter-bank + bus turn-around, MC cycles. tRRD and tCCD here are
the plain (different bank group) values; the same-group values
are TIMINGS_BG_LS. mc_scheduler_plane's bank-group stand-in
(BANK_PICK, NUM_BG &gt; 1) spaces EVERY pair at the larger of the
plain and the _L value.</p>

| Bits|Identifier|Access|Reset|Name|
|-----|----------|------|-----|----|
| 7:0 |   tRRD   |  rw  | 0x1 |  — |
| 15:8|   tFAW   |  rw  | 0x5 |  — |
|23:16|   tWTR   |  rw  | 0x5 |  — |
|31:24|   tCCD   |  rw  | 0x1 |  — |

#### tRRD field

<p>tRRD -- MC cycles of command spacing, enforced as exactly N (tRRD_S 5 ns -&gt; 1)</p>

#### tFAW field

<p>tFAW -- MC cycles; at most 4 ACTs per rank in the window (25 ns -&gt; 5)</p>

#### tWTR field

<p>tWTR -- WR to RD, command to command (CWL + BL/2 + tWTR_L: 19 nCK -&gt; 5)</p>

#### tCCD field

<p>tCCD -- MC cycles; the core floors it at one burst's DQ occupancy</p>

### TIMINGS_CL_CWL_WR register

- Absolute Address: 0x1C
- Base Offset: 0x1C
- Size: 0x4

<p>Write recovery (andesite's layout). CL, CWL and bl_dec are holes
here: mc_xddr4_mode_register exports no CL / CWL / BL decode
(MC-066).</p>

| Bits|Identifier|Access|Reset|Name|
|-----|----------|------|-----|----|
| 15:0| RSVD_15_0|   r  | 0x0 |  — |
|23:16|    tWR   |  rw  | 0x7 |  — |
|31:24|RSVD_31_24|   r  | 0x0 |  — |

#### RSVD_15_0 field

<p>Reserved (CL / CWL decode in the DDR3 maps)</p>

#### tWR field

<p>tWR -- WR to PRE, command to command (CWL + BL/2 + tWR: 25 nCK -&gt; 7) -- MC cycles of command spacing, enforced as exactly N up to 31, never shorter above it (out-of-range guard, slow)</p>

#### RSVD_31_24 field

<p>Reserved</p>

### MR0 register

- Absolute Address: 0x20
- Base Offset: 0x20
- Size: 0x4

<p>MR0 image for the init MRS chain (MR3, MR6, MR5, MR4, MR2, MR1,
MR0, then ZQCL). Runtime-writable: write MRx.VAL, then pulse
CTRL.init_force_restart. The init MRS carries VAL | 0x0100: the
controller ORs in A8, DLL reset, which JESD79-4 requires in the
init MR0 and which is self-clearing in the device (diorite_core; the
same convention as gabbro's DDR3 map, where the init sequencer
ORs it in). Reset 0x0210, bit by bit:
A1:A0 = 00 fixed BL8; A2 = 0 with A6:A4 = 001 and A12 = 0: CL 11;
A3 = 0 sequential burst; A7 = 0 normal mode (not test);
A8 = 0 in the image (ORed to 1 on the wire, above);
A11:A9 = 001: WR 12 nCK = tWR 15 ns / 1.25 ns, the same 15 ns the
TIMINGS tWR reset holds; A13 = 0. Wire value 0x0310.</p>

| Bits|Identifier|Access|Reset|Name|
|-----|----------|------|-----|----|
| 15:0|    VAL   |  rw  |0x210|  — |
|31:16|   RSVD   |   r  | 0x0 |  — |

#### VAL field

<p>MR0 value (DDR4-1600: BL8, CL 11, WR 12; A8 DLL reset is added on the wire)</p>

#### RSVD field

<p>Reserved</p>

### MR1 register

- Absolute Address: 0x24
- Base Offset: 0x24
- Size: 0x4

<p>MR1 image for init. Reset 0x0001, bit by bit:
A0 = 1 DLL ENABLED (DDR4 sense: 1 = enabled, the reverse of DDR3;
0 here would run the part DLL-off, where synchronous ODT is not
supported); A2:A1 = 00 output driver RZQ/7; A4:A3 = 00 AL 0;
A7 = 0 write leveling off (the leveling sequence sets it itself);
A10:A8 = 000 RTT_NOM off; A11 = 0 TDQS off (TDQS on would disable
the data mask MR5 enables); A12 = 0 outputs enabled.</p>

| Bits|Identifier|Access|Reset|Name|
|-----|----------|------|-----|----|
| 15:0|    VAL   |  rw  | 0x1 |  — |
|31:16|   RSVD   |   r  | 0x0 |  — |

#### VAL field

<p>MR1 value (DLL enabled, AL 0, RTT_NOM off, TDQS off)</p>

#### RSVD field

<p>Reserved</p>

### MR2 register

- Absolute Address: 0x28
- Base Offset: 0x28
- Size: 0x4

<p>MR2 image for init. Reset 0x0000, bit by bit:
A5:A3 = 000 CWL 9 (DDR4-1600, 1 tCK write preamble);
A7:A6 = 00 manual self-refresh, normal temperature;
A11:A9 = 000 RTT_WR (dynamic ODT) off; A12 = 0 write CRC off.</p>

| Bits|Identifier|Access|Reset|Name|
|-----|----------|------|-----|----|
| 15:0|    VAL   |  rw  | 0x0 |  — |
|31:16|   RSVD   |   r  | 0x0 |  — |

#### VAL field

<p>MR2 value (CWL 9, RTT_WR off, write CRC off)</p>

#### RSVD field

<p>Reserved</p>

### MR3 register

- Absolute Address: 0x2C
- Base Offset: 0x2C
- Size: 0x4

<p>MR3 image for init. Reset 0x0000, bit by bit:
A1:A0 = 00 MPR page 0 and A2 = 0 MPR off (normal array);
A3 = 0 gear-down off (1N); A4 = 0 per-DRAM addressability off;
A5 = 0 temperature readout off; A8:A6 = 000 fine-granularity
refresh fixed 1x (program it to the mode in REF_FGR_CFG);
A10:A9 = 00 write command latency 4 nCK (only used with CRC + DM);
A12:A11 = 00 serial MPR read format.</p>

| Bits|Identifier|Access|Reset|Name|
|-----|----------|------|-----|----|
| 15:0|    VAL   |  rw  | 0x0 |  — |
|31:16|   RSVD   |   r  | 0x0 |  — |

#### VAL field

<p>MR3 value (MPR off, gear-down off, refresh 1x)</p>

#### RSVD field

<p>Reserved</p>

### REFRESH_TUNING register

- Absolute Address: 0x48
- Base Offset: 0x48
- Size: 0x4

<p>Page-policy override (granite's register, address kept).</p>

|Bits|  Identifier  |Access|Reset|Name|
|----|--------------|------|-----|----|
| 1:0|   RSVD_1_0   |   r  | 0x0 |  — |
| 3:2|page_policy_or|  rw  | 0x0 |  — |
|31:4|   RSVD_31_4  |   r  | 0x0 |  — |

#### RSVD_1_0 field

<p>Reserved</p>

#### page_policy_or field

<p>00=build-time, 01=OPEN, 10=CLOSE, 11=reserved (maps to build default)</p>

#### RSVD_31_4 field

<p>Reserved</p>

### ADDR_MAP register

- Absolute Address: 0x4C
- Base Offset: 0x4C
- Size: 0x4

<p>AXI-address -&gt; {rank,row,bank,col} mapping. The bank field is
the flat 4-bit {BG, BA} (diorite_core folds the bank group into
the bank index). bank_lsb is where the bank field sits in the
device-word address; the column fills below (col_lo) and above
(col_hi) it. Constraint: log2(DRAM_BL) &lt;= bank_lsb &lt;= COL_WIDTH
(RTL clamps). Reset 10 = COL_WIDTH = ROW_MAJOR.</p>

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

### TIMINGS_RTP_RTW register

- Absolute Address: 0x54
- Base Offset: 0x54
- Size: 0x4

<p>Read-to-precharge and read-to-write turn-around, MC cycles.
diorite_top_geared floors tRTW at the PHY read window
(t_rddata_en + read-enable cycles - t_phy_wrlat), so a value
below that is raised, never enforced short. The tRTW reset is
diorite_core's T_RTW, the JEDEC term at the reset mode registers:
RL - WL + BL/2 + 1 + tWPRE = 11 - 9 + 4 + 1 + 1 = 8 nCK = 2 MC
cycles at 4 nCK per MC cycle (CL 11, CWL 9, BL8, 1 tCK write
preamble). It was 8 until memory-controllers BUG-030, against
the core's 2.</p>

| Bits|Identifier|Access|Reset|Name|
|-----|----------|------|-----|----|
| 7:0 |   tRTP   |  rw  | 0x2 |  — |
| 15:8|   tRTW   |  rw  | 0x2 |  — |
|31:16|   RSVD   |   r  | 0x0 |  — |

#### tRTP field

<p>Read to precharge (tRTP 7.5 ns -&gt; 2) -- MC cycles of command spacing, enforced as exactly N up to 31, never shorter above it (out-of-range guard, slow)</p>

#### tRTW field

<p>Read to write (tRTW) -- MC cycles of command spacing, enforced as exactly N (floored at the PHY read window)</p>

#### RSVD field

<p>Reserved</p>

### INIT_TIMING0 register

- Absolute Address: 0x58
- Base Offset: 0x58
- Size: 0x4

<p>JESD79-4 power-up waits. t_init_wait is RESET# low (tINIT1,</p>
<blockquote>
<p>= 200 us), and TWICE it is RESET# high to CKE (tINIT3,
= 500 us): a 16-bit field cannot hold 500 us at 200 MHz
(100000), so diorite_core feeds the sequencer 2 x t_init_wait.
Reset 50000 = 250 us, so tINIT3 = 500 us. t_dll_wait is tDLLK
(DDR4-1600: 597 nCK -&gt; 150), waited together with
INIT_TIMING2.t_zqinit_wait after the ZQCL.</p>
</blockquote>

| Bits| Identifier|Access| Reset|Name|
|-----|-----------|------|------|----|
| 15:0|t_init_wait|  rw  |0xC350|  — |
|31:16| t_dll_wait|  rw  | 0x96 |  — |

#### t_init_wait field

<p>RESET# low (tINIT1); 2x = RESET# high to CKE (tINIT3) (250 us -&gt; 50000)</p>

#### t_dll_wait field

<p>tDLLK (597 nCK -&gt; 150)</p>

### INIT_TIMING1 register

- Absolute Address: 0x5C
- Base Offset: 0x5C
- Size: 0x4

<p>MRS to MRS spacing during init, MC cycles (DDR4 tMRD 8 nCK -&gt; 2).
MRS to non-MRS (tMOD) is INIT_TIMING3.t_mod_wait. t_rp_wait /
t_rfc_wait [23:8] are holes: andesite uses t_rp_wait as tINIT3,
diorite takes tINIT3 from INIT_TIMING0 (an 8-bit field cannot
hold 500 us).</p>

|Bits|Identifier|Access|Reset|Name|
|----|----------|------|-----|----|
| 7:0|t_mrd_wait|  rw  | 0x2 |  — |
|31:8|   RSVD   |   r  | 0x0 |  — |

#### t_mrd_wait field

<p>tMRD, MRS to MRS during init (8 nCK -&gt; 2)</p>

#### RSVD field

<p>Reserved (t_rp_wait / t_rfc_wait in the other maps)</p>

### DFI_PHASE register

- Absolute Address: 0x60
- Base Offset: 0x60
- Size: 0x4

<p>Which DFI sub-phase carries the READ vs WRITE command, the
build's gear, and the JEDEC burst length (andesite's layout).
A value above DFI_RATE-1 is not legal; diorite_top_geared clamps
it to the build's last phase, it never wraps. gear_ratio is
read-only and driven by the build (log2(DFI_RATE), the same
constant the DFI plane runs at: 4 phases -&gt; reads 2). The
row_phase field [15:13] is a hole: mc_dfi_4p0_plane has no row
lane and takes no row phase (MC-066).</p>

| Bits|Identifier|Access|Reset|Name|
|-----|----------|------|-----|----|
| 2:0 | rd_phase |  rw  | 0x0 |  — |
|  3  |  RSVD_3  |   r  | 0x0 |  — |
| 6:4 | wr_phase |  rw  | 0x0 |  — |
| 8:7 |gear_ratio|   r  |  —  |  — |
| 12:9|    bl    |  rw  | 0x8 |  — |
|31:13|RSVD_31_13|   r  | 0x0 |  — |

#### rd_phase field

<p>READ command DFI sub-phase. NO EFFECT on DDR4 until memory-controllers MC-066 step 2: mc_dfi_4p0_plane takes the value and does not use it, the READ command always rides phase 0. Kept so the offset and layout match the other maps</p>

#### RSVD_3 field

<p>Reserved</p>

#### wr_phase field

<p>WRITE command DFI sub-phase. NO EFFECT on DDR4 until memory-controllers MC-066 step 2: mc_dfi_4p0_plane takes the value and does not use it, the WRITE command always rides phase 0. Kept so the offset and layout match the other maps</p>

#### gear_ratio field

<p>gear_ratio = log2(DFI_RATE), read-only: the build's DFI gear (diorite_top_geared GEAR_RATIO), which the DFI plane runs. Writes are ignored.</p>

#### bl field

<p>JEDEC burst length (MR0 device beats). NO EFFECT on DDR4 until memory-controllers MC-066 step 2: the DFI 4.0 plane frames at the build's DRAM_BL (8) and nothing reads this field. Kept so the offset and layout match the other maps</p>

#### RSVD_31_13 field

<p>Reserved (row_phase in the other maps: no row lane on mc_dfi_4p0_plane, MC-066)</p>

### PHY_TIMING register

- Absolute Address: 0x64
- Base Offset: 0x64
- Size: 0x4

<p>t_phy_wrlat: WRITE command -&gt; dfi_wrdata_en. t_rddata_en: READ
command -&gt; dfi_rddata_en, in DFI cycles. No board point: the
resets are the values the diorite_core suite runs against the
DFI slave model. memtype: 0 = DDR4, 1 = LPDDR4 (andesite's rw
bit; the sequencer builds the DDR4 branch only, LPDDR4 latches
STATUS.init_error). refresh_burst: 1..8 REFs drained per
refresh request. t_phy_wrdata: DFI tphy_wrdata, the DFI cycles
dfi_wrdata / dfi_wrdata_mask trail dfi_wrdata_en (0 = data with
its enable). odt_static: drive DFI ODT high on every rank once
init is done (gabbro's static ODT stage, in diorite_core).</p>

| Bits|  Identifier |Access|Reset|Name|
|-----|-------------|------|-----|----|
| 7:0 | t_phy_wrlat |  rw  | 0x0 |  — |
| 15:8| t_rddata_en |  rw  | 0x0 |  — |
|  16 |   memtype   |  rw  | 0x0 |  — |
|19:17|    RSVD0    |   r  | 0x0 |  — |
|23:20|refresh_burst|  rw  | 0x1 |  — |
|25:24| t_phy_wrdata|  rw  | 0x0 |  — |
|27:26|    RSVD1    |   r  | 0x0 |  — |
|  28 |  odt_static |  rw  | 0x1 |  — |
|31:29|    RSVD2    |   r  | 0x0 |  — |

#### t_phy_wrlat field

<p>t_phy_wrlat (WR cmd -&gt; wrdata_en), DFI cycles</p>

#### t_rddata_en field

<p>t_rddata_en (RD cmd -&gt; rddata_en), DFI cycles</p>

#### memtype field

<p>0 = DDR4, 1 = LPDDR4</p>

#### RSVD0 field

<p>Reserved</p>

#### refresh_burst field

<p>REFs drained per request (1..8)</p>

#### t_phy_wrdata field

<p>t_phy_wrdata (DFI tphy_wrdata): wrdata_en -&gt; wrdata, DFI cycles (0..3)</p>

#### RSVD1 field

<p>Reserved</p>

#### odt_static field

<p>1 = static ODT: DFI ODT high on every rank once init is done</p>

#### RSVD2 field

<p>Reserved</p>

### SCHED_POLICY register

- Absolute Address: 0x68
- Base Offset: 0x68
- Size: 0x4

<p>The scheduler's run-time policy bits. order_mode, prio_sub,
row_sel, col_sel, access_pref and qos_en are the per-entry
(FR-FCFS) core's pick modes: 0 = build default, and they are
inert on a BANK_PICK build (every controller's pick core since
MC-043 / MC-060). dual_issue, fast_rd_release, fast_rearm_span
and dir_mode are live on every controller; age_thresh is read by
the store that has an age (the per-bank FIFO store's pool age on
the perf-efficient class).</p>

| Bits|   Identifier  |Access|Reset|Name|
|-----|---------------|------|-----|----|
| 1:0 |   order_mode  |  rw  | 0x0 |  — |
| 3:2 |    prio_sub   |  rw  | 0x0 |  — |
| 5:4 |    row_sel    |  rw  | 0x0 |  — |
| 7:6 |    col_sel    |  rw  | 0x0 |  — |
| 9:8 |  access_pref  |  rw  | 0x0 |  — |
|  10 |    RSVD_10    |   r  | 0x0 |  — |
|  11 |     qos_en    |  rw  | 0x0 |  — |
|  12 |   dual_issue  |  rw  | 0x0 |  — |
|  13 |fast_rd_release|  rw  | 0x1 |  — |
|  14 |fast_rearm_span|  rw  | 0x1 |  — |
|  15 |    RSVD_15    |   r  | 0x0 |  — |
|23:16|   age_thresh  |  rw  | 0x4 |  — |
|  24 |    dir_mode   |  rw  | 0x0 |  — |
|31:25|   RSVD_31_25  |   r  | 0x0 |  — |

#### order_mode field

<p>0=build default, 1=in_order, 2=fr_fcfs, 3=age_threshold</p>

#### prio_sub field

<p>Priority sub-policy: 0=default, 1=none, 2=load_over_store, 3=age_boost</p>

#### row_sel field

<p>Row-arbiter select: 0=default(oldest), 1=most_pending, 2=fewest_pending</p>

#### col_sel field

<p>Column-arbiter select: 0=default(oldest), 1=most_pending, 2=fewest_pending</p>

#### access_pref field

<p>Address-arbiter class preference. 0=default: BANK PREPARATION -- the classes alternate as mc_cmd_arb_bank's do (after a column a ready row command takes the slot: an ACT to an idle bank, the demand PRE of a drained one; after a row command, columns; with one class pending the other falls through), so the next bank's ACT rides inside the current column run and tRCD is hidden (pumice TASK-045, 2026-10-23). 1=column_first: every row command behind the column stream (identical to 0 at tCCD &gt;= 2, where the ACT already lands in the column's dead time). 2=row_first, 3=precharge_first: fixed class orders (TASK-002). Per-entry core only; BANK_PICK ignores the field.</p>

#### RSVD_10 field

<p>Reserved (was auto_precharge_en, never consumed: auto-precharge is driven by PAGE_POLICY_CFG.policy_mode)</p>

#### qos_en field

<p>1 = factor AxQOS into the pick (highest ready first, age tie-break). Per-entry core only.</p>

#### dual_issue field

<p>Dual issue (the row lane). NO EFFECT on DDR4 until memory-controllers MC-066 step 2: mc_dfi_4p0_plane has no row lane, so the bit is stored and read back and changes nothing. Resets 0 (CFG_DUAL_ISSUE). Kept so the offset and layout match the other maps.</p>

#### fast_rd_release field

<p>Fast read release (mc_scheduler_plane FAST_RD_RELEASE): after the command line has been idle for CMD_DELAY plus the largest programmed timing, commands skip the CMD_DELAY write-data lead until the next WRITE, which takes the full delay again. 0 = the uniform delay. Reset = CFG_FAST_RD_RELEASE (on since 2026-11-07: pumice BUG-033, a lost release token in the scheduler plane, fixed e91fb524e; 6 cycles less read latency with the bit on). Takes effect only on a FAST_RD_RELEASE build; safe to change at any time (clearing only returns the stream to the uniform delay). A live register bit on the perf-efficient class since MC-063 (tied on before).</p>

#### fast_rearm_span field

<p>Fast read release re-arm (memory-controllers BUG-009; mc_cmd_release FAST_REARM_SPAN). 0 = the idle-run rule: after a WRITE the release re-arms only once the command line has been idle CMD_DELAY plus the largest programmed timing (tRFC-class), so single reads spaced closer than that stay on the full delay for the whole read phase. 1 = the span rule: it re-arms as soon as every spacing an earlier delayed command started has expired at the DFI (ACT tRCD / tRAS / tRC / tRRD / tFAW and its auto-precharge close, RD tRTP / tCCD, WR tWTR / tWR, PRE tRP, REF tRFC, ZQCS tZQCS) and the line is empty. Both are proved in formal/mc_common/mc_cmd_release. Reset = CFG_FAST_REARM_SPAN (on since 2026-12-09, the Micro Architect). Takes effect only on a FAST_REARM_SPAN build with fast_rd_release set; safe to change at any time. A register bit on scoria, granite and gabbro since MC-063 (tied to the setting before).</p>

#### RSVD_15 field

<p>Reserved</p>

#### age_thresh field

<p>Age threshold. Per-bank FIFO store (HAS_AGE builds, memory-controllers MC-058): the pool-age threshold. An entry is pushed at the largest live age across ALL bank queues (both directions), plus one unless a retirement lands at the same edge, 0 into an empty pool; every age steps toward 0 on each retirement and saturates there, so age 0 marks the pool's oldest. A bank-queue head at age 0 that has waited age_thresh - 1 cycles there is aged, and BANK_PICK takes aged heads first inside a class, round-robin among them. 0 = off: the class pick round-robins. Reset 4 on the perf-efficient class: against 0 on the 285-cell char suite, bandwidth 0.999x and read latency mean 0.955x (1: 0.994x / 0.937x; 16: 1.000x / 0.985x; 64: never fires). Per-entry core (research class, order_mode 3): age in MC cycles / 16 above which a reference is boosted; reset 0, inert on BANK_PICK.</p>

#### dir_mode field

<p>Direction register mode: the BANK_PICK read priority (memory-controllers MC-024). 0 = symmetric: both directions capped at SCHED_WR_WM.wr_batch_max, the bus turns when a direction drains or hits the cap. 1 = read priority: a read hold has no cap, a write hold is capped at SCHED_DIR_RP.wr_burst columns, and the bus also turns to the writes when a write head has waited SCHED_DIR_RP.wr_starve cycles with no write column. Reset = CFG_RD_PRIO_EN: 1 on the research class (read priority, as its build parameter and scoria's SCHED_KNOBS.bank_rd_prio were before MC-063), 0 on the perf-efficient class (the most generic setting, the Micro Architect's 2026-11-24 rule). Change it only while the controller is idle; on a controller with the knob latch (research class) it is taken at the next quiescent point, with SCHED_DIR_RP.</p>

#### RSVD_31_25 field

<p>Reserved</p>

### SCHED_WR_WM register

- Absolute Address: 0x6C
- Base Offset: 0x6C
- Size: 0x4

<p>Write-batching drain hysteresis and the direction batch cap.</p>
<p>wr_high_wm / wr_low_wm are read only by the per-entry (FR-FCFS)
core: 0/0 disables the hysteresis, 2/1 is the reset. They are
INERT on a BANK_PICK build (mc_scheduler_plane ties both off for
it; found 2026-11-01, granite TASK-003), where the pick's
direction register does this job.</p>
<p>On the per-entry core the hysteresis amortises tWTR/tRTW over a
drain instead of paying it per direction switch: +11.9%..+30.5%
bus on the Nexys A7 at 1+1 across gaps 4..15, and never below
+0%. 2/1 over 8/4 because it wins at gaps 12 and 15, ties at 4,
and a shallower drain parks reads behind a shorter write run
(pumice TASK-007).</p>
<p>wr_batch_max is the direction batch cap of the symmetric
direction register (SCHED_POLICY.dir_mode 0). On the
perf-efficient class it is read-only at the build's
DIR_BATCH_MAX.</p>

| Bits| Identifier |Access|Reset|Name|
|-----|------------|------|-----|----|
| 7:0 | wr_high_wm |  rw  | 0x2 |  — |
| 15:8|  wr_low_wm |  rw  | 0x1 |  — |
|23:16|wr_batch_max|   r  | 0xFF|  — |
|31:24|    RSVD    |   r  | 0x0 |  — |

#### wr_high_wm field

<p>Start back-to-back write drain when the write buffer crosses this. Per-entry core only; inert on BANK_PICK.</p>

#### wr_low_wm field

<p>Stop the drain when occupancy falls to this. Per-entry core only; inert on BANK_PICK.</p>

#### wr_batch_max field

<p>Direction batch cap: consecutive column fires in one direction before the scheduler hands the bus to the other direction while it is waiting. 0 = unbounded, which starves reads under a continuous writer. Research class: read-write, reset 16 (tRTW amortises across the batch, so the benefit saturates: 20 cycles over 16 writes is 1.25 cycles each). Perf-efficient class: read-only at the build's DIR_BATCH_MAX, 255, the field maximum (measured best of 64/128/255 on concurrent read+write, 2026-10-30).</p>

#### RSVD field

<p>Reserved</p>

### PAGE_POLICY_CFG register

- Absolute Address: 0x70
- Base Offset: 0x70
- Size: 0x4

<p>Page-policy mode select (mc_page_policy). 0 = build default.</p>

|Bits| Identifier|Access|Reset|Name|
|----|-----------|------|-----|----|
| 2:0|policy_mode|  rw  | 0x4 |  — |
|31:3|    RSVD   |   r  | 0x0 |  — |

#### policy_mode field

<p>0=build default, 1=static_open, 2=static_close, 3=fixed_open, 4=drain_timeout (the hybrid; live since 2026-10-30, mc_page_policy MODE_DRAIN_TIMEOUT). 5..7 retired (5 adapt_access 2026-09-27; 6/7 rbl_static / rbl_dyn 2026-09-26): a write of 5..7 falls through to the build default. Mode 3, fixed_open: no auto-precharge from the policy; a row idle for PAGE_TIMEOUT_CFG.tr_init cycles is precharged in the background, and with tr_init 0 the predictor-armed close-on-drain carries the row walk. Mode 4, hybrid: auto-precharge on the column when a different row is already queued behind it in its bank; on a drained queue only where the bank's close history allows it (rows short-lived and followed by a different row, no re-open of a closed row since); the idle timeout closes everything else. RESET: 3 on the research class with tr_init 0 (pumice TASK-013 / TASK-048); 4 on the perf-efficient class with tr_init 2 (granite TASK-003: on the board 2026-10-31 at 100 MHz, 60 cells shared with LiteDRAM, the hybrid is within 1 percent of the best granite mode on all 60).</p>

#### RSVD field

<p>Reserved (bits 13:3 were policy_scope, ctr_width, ctr_open_max and ctr_init of the adapt_time / adapt_access modes, retired 2026-09-27)</p>

### PAGE_TIMEOUT_CFG register

- Absolute Address: 0x74
- Base Offset: 0x74
- Size: 0x4

<p>The page policy's idle timeout (MC cycles). tr_init is the only
live field; the adapt_time clamps and step retired 2026-09-27.</p>

|Bits|Identifier|Access|Reset|Name|
|----|----------|------|-----|----|
| 7:0|  tr_init |  rw  | 0x2 |  — |
|31:8|   RSVD   |   r  | 0x0 |  — |

#### tr_init field

<p>TR init: idle MC cycles a row is held open before the background precharge fires, in policy_mode 3 (fixed_open) and for the rows mode 4 (hybrid) does not auto-precharge. 0 = no idle timer (it is not a build-default sentinel on this field). RESET 0 on the research class (pumice TASK-048, 2026-10-23; scoria since MC-063): under fixed_open the row walk is closed by the armed close-on-drain (an auto-precharge on the row's last visible column), which does what the timer did for one thread, and at two or more threads a 2-cycle timer closed banks whose generator merely had nothing in the window -- 539 vs 555 MB/s streaming writes at eight threads, never more than 8 MB/s better in any cell (perf proxy, board geometry). RESET 2 on the perf-efficient class, the measured optimum under the hybrid (board 2026-09-27 at 75 MHz: TR=1 and TR=2 identical, the cliff is between 2 and 3 on col_major).</p>

#### RSVD field

<p>Reserved (was tr_min, tr_max and tr_step of adapt_time, retired 2026-09-27; bit positions held so tr_init does not move)</p>

### TIMINGS_RP_AP register

- Absolute Address: 0x78
- Base Offset: 0x78
- Size: 0x4

<p>The tRP the bank timer's auto-precharge self-close reloads, in
MC cycles, per column path (memory-controllers MC-020 decision
2). The self-close fires the cycle its later counter reaches
zero -- tRAS from the ACT, or the column's recovery (tRTP / tWR)
-- and the DRAM starts its internal precharge at the CK that
recovery ends, so the distance from the fire to the next ACT is
not the explicit PRE's tRP. The host derives each field as the
exact hop to an ACT on the row phase. Enforced as exactly N from
the fire. Reset = the controller's tRP reset, so an unprogrammed
register is the shared tRP. At 0x078 in every map since MC-063
(granite and gabbro had it at 0x050, INIT_TUNING's offset in the
research class).</p>

| Bits|Identifier|Access|Reset|Name|
|-----|----------|------|-----|----|
| 7:0 | tRP_AP_RD|  rw  | 0x3 |  — |
| 15:8| tRP_AP_WR|  rw  | 0x3 |  — |
|31:16|   RSVD   |   r  | 0x0 |  — |

#### tRP_AP_RD field

<p>tRP after an RDA's self-close -- MC cycles to the ACT, enforced as exactly N</p>

#### tRP_AP_WR field

<p>tRP after a WRA's self-close -- MC cycles to the ACT, enforced as exactly N</p>

#### RSVD field

<p>Reserved</p>

### INIT_TIMING2 register

- Absolute Address: 0xC0
- Base Offset: 0xC0
- Size: 0x4

<p>tZQinit, scoria's field position (andesite's layout). [15:0] is a
hole (t_xpr_wait in the DDR3 maps; the DDR4 CKE wait is
INIT_TIMING3.t_cke_wait).</p>

| Bits|  Identifier |Access|Reset|Name|
|-----|-------------|------|-----|----|
| 15:0|  RSVD_15_0  |   r  | 0x0 |  — |
|31:16|t_zqinit_wait|  rw  |0x100|  — |

#### RSVD_15_0 field

<p>Reserved</p>

#### t_zqinit_wait field

<p>tZQinit (1024 nCK -&gt; 256), waited with tDLLK after ZQCL</p>

### ZQ_CFG register

- Absolute Address: 0xC4
- Base Offset: 0xC4
- Size: 0x4

<p>Periodic ZQCS through the scheduler's ZQ port. Maintenance traffic:
requests the bus, never preempts. Off at reset, as scoria; the
init ZQCL runs regardless.</p>

| Bits| Identifier|Access|Reset|Name|
|-----|-----------|------|-----|----|
|  0  | zq_enable |  rw  | 0x0 |  — |
| 2:1 | placement |  rw  | 0x0 |  — |
| 15:3|overdue_max|  rw  | 0x0 |  — |
|31:16|   t_zqcs  |  rw  | 0x20|  — |

#### zq_enable field

<p>1 = issue periodic ZQCS (DDR4, mc_xddr4_zq_ctrl)</p>

#### placement field

<p>0 = request on expiry (baseline); 1 = defer under demand</p>

#### overdue_max field

<p>deferral cap in MC cycles; 0 = uncapped</p>

#### t_zqcs field

<p>tZQCS, held after a grant (DDR4 tZQCS 128 nCK -&gt; 32); the recovery counter is the full 16 bits, enforced as exactly N over the whole field</p>

### ZQ_INTERVAL register

- Absolute Address: 0xC8
- Base Offset: 0xC8
- Size: 0x4

<p>MC cycles between calibrations. 0 = disabled.</p>

|Bits| Identifier|Access|Reset|Name|
|----|-----------|------|-----|----|
|31:0|zq_interval|  rw  | 0x0 |  — |

#### zq_interval field

<p>ZQCS interval</p>

### ZQ_STATUS register

- Absolute Address: 0xCC
- Base Offset: 0xCC
- Size: 0x4

<p>Makes the interval confirmable from the host rather than assumed.</p>

| Bits|Identifier|Access|Reset|Name|
|-----|----------|------|-----|----|
| 15:0|zqcs_total|   r  |  —  |  — |
|  16 |  zq_busy |   r  |  —  |  — |
|  17 |zq_overdue|   r  |  —  |  — |
|31:18|   RSVD   |   r  | 0x0 |  — |

#### zqcs_total field

<p>ZQCS issued since reset</p>

#### zq_busy field

<p>in the post-grant tZQCS window</p>

#### zq_overdue field

<p>interval expired, still no grant</p>

#### RSVD field

<p>Reserved</p>

### WRLVL_CFG register

- Absolute Address: 0xD0
- Base Offset: 0xD0
- Size: 0x4

<p>Enable-plus-strobe. The SEARCH runs in host software; this is the
interface. wrlvl_strobe is singlepulse: a level left high would
emit a strobe train instead of ONE DQS edge.</p>

|Bits| Identifier |Access|Reset|Name|
|----|------------|------|-----|----|
|  0 |wrlvl_strobe|   w  | 0x0 |  — |
| 3:1|  RSVD_3_1  |   r  | 0x0 |  — |
| 7:4|wrlvl_cs_sel|  rw  | 0x0 |  — |
|31:8|  RSVD_31_8 |   r  | 0x0 |  — |

#### wrlvl_strobe field

<p>pulse: emit ONE DQS edge</p>

#### RSVD_3_1 field

<p>Reserved</p>

#### wrlvl_cs_sel field

<p>chip select under leveling</p>

#### RSVD_31_8 field

<p>Reserved</p>

### WRLVL_TIMING0 register

- Absolute Address: 0xD4
- Base Offset: 0xD4
- Size: 0x4

<p>JESD79-3F minimums: tWLDQSEN 25 nCK (-&gt; 7), tWLMRD 40 nCK (-&gt; 11).</p>

| Bits|Identifier|Access|Reset|Name|
|-----|----------|------|-----|----|
| 15:0| t_wldqsen|  rw  | 0x7 |  — |
|31:16|  t_wlmrd |  rw  | 0xB |  — |

#### t_wldqsen field

<p>tWLDQSEN, 25 nCK min</p>

#### t_wlmrd field

<p>tWLMRD, 40 nCK min</p>

### WRLVL_TIMING1 register

- Absolute Address: 0xD8
- Base Offset: 0xD8
- Size: 0x4

<p>t_wlmrd_max is OURS: JESD79-3F leaves tWLMRD's maximum to the
controller, so it is a timeout here. 0 disables it. tWLO 7.5 ns
max (DDR3-800 bin) -&gt; 2.</p>

| Bits| Identifier|Access| Reset|Name|
|-----|-----------|------|------|----|
| 15:0|t_wlmrd_max|  rw  |0x1000|  — |
|31:16|   t_wlo   |  rw  |  0x2 |  — |

#### t_wlmrd_max field

<p>tWLMRD max -- our timeout</p>

#### t_wlo field

<p>tWLO, result-return delay</p>

### WRLVL_TIMING2 register

- Absolute Address: 0xDC
- Base Offset: 0xDC
- Size: 0x4

<p>tWLOE is INERT: the prime DQ bit only is sampled. Present so a
wider implementation needs no map change.</p>

| Bits|Identifier|Access|Reset|Name|
|-----|----------|------|-----|----|
| 15:0|  t_wloe  |  rw  | 0x1 |  — |
|31:16|   RSVD   |   r  | 0x0 |  — |

#### t_wloe field

<p>tWLOE (unused: prime bit only)</p>

#### RSVD field

<p>Reserved</p>

### WRLVL_STATUS0 register

- Absolute Address: 0xF4
- Base Offset: 0xF4
- Size: 0x4

<p>Four outcomes must be distinguishable: never attempted, converged,
timed out, swept with no flip.</p>

| Bits|  Identifier  |Access|Reset|Name|
|-----|--------------|------|-----|----|
| 15:0|wrlvl_attempts|   r  |  —  |  — |
|31:16|  wrlvl_flips |   r  |  —  |  — |

#### wrlvl_attempts field

<p>strobes emitted</p>

#### wrlvl_flips field

<p>result transitions seen</p>

### WRLVL_STATUS1 register

- Absolute Address: 0xF8
- Base Offset: 0xF8
- Size: 0x4

<p>Sampled result, the outcome bits, and the mode-register shadow's
MR1 write-leveling decode. mr_wr [12:8] is a hole (no WR decode in
the DDR4 mode register).</p>

| Bits|    Identifier    |Access|Reset|Name|
|-----|------------------|------|-----|----|
|  0  |   wrlvl_result   |   r  |  —  |  — |
|  1  |wrlvl_result_valid|   r  |  —  |  — |
|  2  |   wrlvl_timeout  |   r  |  —  |  — |
|  3  |  wrlvl_ever_done |   r  |  —  |  — |
| 6:4 |    wrlvl_state   |   r  |  —  |  — |
|  7  |      RSVD_7      |   r  | 0x0 |  — |
| 12:8|     RSVD_12_8    |   r  | 0x0 |  — |
|15:13|    RSVD_15_13    |   r  | 0x0 |  — |
|  16 |     wrlvl_en     |   r  |  —  |  — |
|31:17|    RSVD_31_17    |   r  | 0x0 |  — |

#### wrlvl_result field

<p>sampled prime DQ</p>

#### wrlvl_result_valid field

<p>result is valid</p>

#### wrlvl_timeout field

<p>tWLMRD max expired</p>

#### wrlvl_ever_done field

<p>a pass has completed</p>

#### wrlvl_state field

<p>interface state</p>

#### RSVD_7 field

<p>Reserved</p>

#### RSVD_12_8 field

<p>Reserved (mr_wr in the DDR3 maps: mc_xddr4_mode_register has no WR decode, MC-066)</p>

#### RSVD_15_13 field

<p>Reserved</p>

#### wrlvl_en field

<p>MR1[7]: in leveling mode</p>

#### RSVD_31_17 field

<p>Reserved</p>

### ZQ_OBS_INTERVAL register

- Absolute Address: 0xFC
- Base Offset: 0xFC
- Size: 0x4

<p>Live countdown to the next ZQCS, MC cycles. Read twice and
subtract to confirm the interval is running.</p>

|Bits|   Identifier  |Access|Reset|Name|
|----|---------------|------|-----|----|
|31:0|zq_interval_cnt|   r  |  —  |  — |

#### zq_interval_cnt field

<p>cycles to the next ZQCS</p>

### REF_CTRL register

- Absolute Address: 0x140
- Base Offset: 0x140
- Size: 0x4

<p>DDR4 elastic refresh (mc_xddr4_refresh_ctrl), scoria's register
and bit positions, as gabbro. tREFI / tRFC live in TIMINGS_RFC_REFI,
the fine-granularity mode in REF_FGR_CFG. Every field at 0 keeps
strict refresh; the resets are gabbro's. REF_CTRL.mode and
perbank_supported are holes (DDR4 is all-bank refresh).</p>

| Bits|      Identifier      |Access|Reset|Name|
|-----|----------------------|------|-----|----|
| 3:0 |       RSVD_3_0       |   r  | 0x0 |  — |
| 7:4 |    postpone_limit    |  rw  | 0x0 |  — |
| 11:8|     pullin_limit     |  rw  | 0x0 |  — |
|  12 |        RSVD_12       |   r  | 0x0 |  — |
|  13 |      elastic_en      |  rw  | 0x0 |  — |
|  14 |        tcr_en        |  rw  | 0x0 |  — |
|16:15|     trefi_derate     |  rw  | 0x0 |  — |
|24:17|  pullin_idle_streak  |  rw  | 0x10|  — |
|31:25|postpone_demand_streak|  rw  | 0x1 |  — |

#### RSVD_3_0 field

<p>Reserved (scoria mode: DDR4 is all-bank refresh)</p>

#### postpone_limit field

<p>Max refreshes postponed under demand (0..8; 0 = strict)</p>

#### pullin_limit field

<p>Max refreshes pulled in on idle (0..8; 0 = strict)</p>

#### RSVD_12 field

<p>Reserved (scoria perbank_supported)</p>

#### elastic_en field

<p>1 = demand-aware elastic refresh (Mode A)</p>

#### tcr_en field

<p>1 = temperature-compensated refresh (Mode B)</p>

#### trefi_derate field

<p>refresh-rate derate: 0=1x, 1=2x, 2=4x (3 clamps to 4x)</p>

#### pullin_idle_streak field

<p>idle streak (MC cycles) before pull-in; reset 16 = baseline</p>

#### postpone_demand_streak field

<p>demand streak before postpone engages; reset 1 = baseline</p>

### REF_STATS_REF register

- Absolute Address: 0x15C
- Base Offset: 0x15C
- Size: 0x4

<p>REF commands granted since reset. The counter is 16 bits and wraps;
the field is 32 bits as in the other maps, upper half 0.
Free-running; read as a delta around a run.</p>

|Bits|Identifier|Access|Reset|Name|
|----|----------|------|-----|----|
|31:0|    VAL   |   r  |  —  |  — |

#### VAL field

<p>REF grants since reset (16-bit counter, zero-extended)</p>

### STORE_STATS_MERGE register

- Absolute Address: 0x18C
- Base Offset: 0x18C
- Size: 0x4

<p>Writes merged into a live write entry of the same {bank,row,col}.
Free-running. 0 when STORE_MERGE_EN = 0 (the SKU).</p>

|Bits|Identifier|Access|Reset|Name|
|----|----------|------|-----|----|
|31:0|    VAL   |   r  |  —  |  — |

#### VAL field

<p>write merges performed</p>

### STORE_STATS_RD_MERGE register

- Absolute Address: 0x190
- Base Offset: 0x190
- Size: 0x4

<p>Reads combined into a live read entry of the same {bank,row,col}.
Free-running. 0 when STORE_MERGE_EN = 0 (the SKU).</p>

|Bits|Identifier|Access|Reset|Name|
|----|----------|------|-----|----|
|31:0|    VAL   |   r  |  —  |  — |

#### VAL field

<p>read merges performed</p>

### SCHED_DIR_RP register

- Absolute Address: 0x194
- Base Offset: 0x194
- Size: 0x4

<p>The read-priority direction register's two knobs
(memory-controllers MC-024), read only when SCHED_POLICY.dir_mode
= 1. Together they set the write share while reads keep the bus
busy, and the mixed cell's union falls as that share rises.
Reset 512 / 128, the Micro Architect's choice of 2026-11-24.
Static configuration: change only while the controller is idle;
on a controller with the knob latch (research class) the values
are taken at the next quiescent point. scoria's SCHED_BANK_DIR
(0x1A8) until MC-063.</p>

| Bits|Identifier|Access|Reset|Name|
|-----|----------|------|-----|----|
| 11:0| wr_starve|  rw  |0x200|  — |
|15:12|RSVD_15_12|   r  | 0x0 |  — |
|23:16| wr_burst |  rw  | 0x80|  — |
|31:24|RSVD_31_24|   r  | 0x0 |  — |

#### wr_starve field

<p>Write-starvation bound, MC cycles: the direction register turns to the writes when a write head has been queued this long with no write column fired. 0 = never (writes wait for the reads to drain).</p>

#### RSVD_15_12 field

<p>Reserved</p>

#### wr_burst field

<p>Write hold cap, columns: a write hold turns the bus back to waiting reads after this many write columns. 0 = no cap. Longer bursts give the writes more of a contended bus with fewer turnarounds; the worst read waits about one burst (~2 cycles a column).</p>

#### RSVD_31_24 field

<p>Reserved</p>

### REF_STATUS register

- Absolute Address: 0x198
- Base Offset: 0x198
- Size: 0x4

<p>gabbro's register (0x198 is a hole in granite and scoria). Live
state of mc_xddr4_refresh_ctrl: REFs owed, the burst drain in
progress, the pull-in credit held, and the tREFI countdown.</p>

| Bits|   Identifier  |Access|Reset|Name|
|-----|---------------|------|-----|----|
| 3:0 |  ref_pending  |   r  |  —  |  — |
| 7:4 |drain_remaining|   r  |  —  |  — |
| 11:8| pullin_credit |   r  |  —  |  — |
|15:12|   RSVD_15_12  |   r  | 0x0 |  — |
|31:16|    refi_cnt   |   r  |  —  |  — |

#### ref_pending field

<p>refreshes pending (owed)</p>

#### drain_remaining field

<p>REFs left in the current drain</p>

#### pullin_credit field

<p>pull-in credit held</p>

#### RSVD_15_12 field

<p>Reserved</p>

#### refi_cnt field

<p>tREFI countdown, MC cycles</p>

### REF_STATS_POSTPONE register

- Absolute Address: 0x1D8
- Base Offset: 0x1D8
- Size: 0x4

<p>Mode A telemetry: tREFI expiries withheld by the sustained-demand
postpone. The field is 32 bits, scoria's layout (converged
2026-12-28); the counter behind it (mc_xddr4_refresh_ctrl, the
same one scoria reads) is 16 bits and saturates at 0xFFFF, zero-
extended here as it is on scoria.</p>

|Bits|Identifier|Access|Reset|Name|
|----|----------|------|-----|----|
|31:0|    VAL   |   r  |  —  |  — |

#### VAL field

<p>refi-expiry events withheld by postpone</p>

### REF_STATS_PULLIN register

- Absolute Address: 0x1DC
- Base Offset: 0x1DC
- Size: 0x4

<p>Mode A telemetry: early grants taken under pull-in credit. The
field is 32 bits, scoria's layout (converged 2026-12-28); the
counter behind it (mc_xddr4_refresh_ctrl, the same one scoria
reads) is 16 bits and saturates at 0xFFFF, zero-extended here as it
is on scoria.</p>

|Bits|Identifier|Access|Reset|Name|
|----|----------|------|-----|----|
|31:0|    VAL   |   r  |  —  |  — |

#### VAL field

<p>early grants under pull-in credit</p>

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
|  7  |  RSVD_7  |   r  | 0x0 |  — |
| 11:8| FREQ_SEL |  rw  | 0x0 |  — |
|15:12|RSVD_15_12|   r  | 0x0 |  — |
|31:16|TIMEOUT_US|  rw  |0x3E8|  — |

#### RD_EN field

<p>read-port monitor enable (0 also clears its table)</p>

#### WR_EN field

<p>write-port monitor enable (0 also clears its table)</p>

#### CORE_EN field

<p>internal-event monitor (mc_monlite) enable</p>

#### ERROR_EN field

<p>port monitors: error packets</p>

#### COMPL_EN field

<p>port monitors: completion packets with latency</p>

#### TIMEOUT_EN field

<p>port monitors: timeout packets</p>

#### THRESH_EN field

<p>port monitors: threshold packets</p>

#### RSVD_7 field

<p>Reserved</p>

#### FREQ_SEL field

<p>counter_freq_invariant table index for the microsecond tick</p>

#### RSVD_15_12 field

<p>Reserved</p>

#### TIMEOUT_US field

<p>no-progress timeout in microseconds; 0 = never</p>

### MON_LATENCY_THRESH register

- Absolute Address: 0x204
- Base Offset: 0x204
- Size: 0x4

<p>A completion slower than this many cycles raises a Threshold packet (THRESH_EN).</p>

|Bits|Identifier|Access| Reset|Name|
|----|----------|------|------|----|
|31:0|    VAL   |  rw  |0x1000|  — |

#### VAL field

<p>cycles</p>

### MON_ROUTE register

- Absolute Address: 0x208
- Base Offset: 0x208
- Size: 0x4

<p>Bit [packet type]: PKT_MASK drops that type at the port monitors;
ERR_SELECT sends it to the error window. Default: Error (0) and
Timeout (3) to the error window.</p>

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

<p>mc_monlite event enables, bit [mc_event_e]; the port monitors'
outstanding-transaction threshold.</p>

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

<p>Whole error records landed, and events lost to a busy monitor bus.</p>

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

### MR4 register

- Absolute Address: 0x240
- Base Offset: 0x240
- Size: 0x4

<p>MR4 image for init. Reset 0x0000, bit by bit: A1 = 0 maximum
power saving off; A2 = 0 / A3 = 0 temperature-controlled refresh
off; A4 = 0 internal Vref monitor off; A8:A6 = 000 CS-to-CA
latency off; A9 = 0 self-refresh abort off; A10 = 0 read preamble
training off; A11 = 0 read preamble 1 tCK; A12 = 0 write preamble
1 tCK (the tRTW reset assumes it); A0, A5, A13 = 0 no PPR.</p>

| Bits|Identifier|Access|Reset|Name|
|-----|----------|------|-----|----|
| 15:0|    VAL   |  rw  | 0x0 |  — |
|31:16|   RSVD   |   r  | 0x0 |  — |

#### VAL field

<p>MR4 value (1 tCK preambles, CAL off)</p>

#### RSVD field

<p>Reserved</p>

### MR5 register

- Absolute Address: 0x244
- Base Offset: 0x244
- Size: 0x4

<p>MR5 image for init. Reset 0x0400, bit by bit:
A2:A0 = 000 CA parity off; A3 = 0 / A4 = 0 CRC and parity error
status clear; A5 = 0 ODT input buffer active in power-down;
A8:A6 = 000 RTT_PARK off; A9 = 0 no persistent parity error mode;
A10 = 1 DATA MASK ENABLED: the controller relies on it. The
axi4-plane pads a partial burst with zero-strobe beats and passes
narrow writes as strobes, and those reach the device as
dfi_wrdata_mask; with A10 = 0 a device ignores DM_n and every
masked byte is overwritten (memory-controllers BUG-027). Keep
A10 = 1 (and MR1 A11 TDQS = 0) on any part with DM_n pins;
A11 = 0 write DBI and A12 = 0 read DBI: DBI IS NOT SUPPORTED.
The controller does not compute write DBI and does not undo
read DBI, so these two bits are IGNORED: the init MRS carries
VAL with A12 and A11 forced to 0, and the DFI plane's DBI
enables are tied off, whatever is written here (diorite_core;
memory-controllers BUG-028).</p>

| Bits|Identifier|Access|Reset|Name|
|-----|----------|------|-----|----|
| 15:0|    VAL   |  rw  |0x400|  — |
|31:16|   RSVD   |   r  | 0x0 |  — |

#### VAL field

<p>MR5 value (data mask on; A12 / A11 DBI are not supported and are sent as 0)</p>

#### RSVD field

<p>Reserved</p>

### MR6 register

- Absolute Address: 0x248
- Base Offset: 0x248
- Size: 0x4

<p>MR6 image for init. Reset 0x0400, bit by bit:
A5:A0 = 0 VrefDQ training value and A6 = 0 range 1 (a board
value: the PHY or software trains it); A7 = 0 VrefDQ training
mode off; A12:A10 = 001 tCCD_L 5 nCK / tDLLK 597 nCK, the
DDR4-1600 pair (000 is tCCD_L 4, below the DDR4-1600 minimum of
5; memory-controllers BUG-029).</p>

| Bits|Identifier|Access|Reset|Name|
|-----|----------|------|-----|----|
| 15:0|    VAL   |  rw  |0x400|  — |
|31:16|   RSVD   |   r  | 0x0 |  — |

#### VAL field

<p>MR6 value (tCCD_L 5 / tDLLK 597, VrefDQ untrained)</p>

#### RSVD field

<p>Reserved</p>

### TIMINGS_BG_LS register

- Absolute Address: 0x24C
- Base Offset: 0x24C
- Size: 0x4

<p>Same (_L) and different (_S) bank-group column and activate
spacing, MC cycles. mc_scheduler_plane's BANK_PICK bank-group
stand-in spaces EVERY pair at the larger of the plain value and
_L, so _S is carried to the scheduler plane and not used for a
shorter spacing (MC-066).</p>

| Bits|Identifier|Access|Reset|Name|
|-----|----------|------|-----|----|
| 7:0 |  tCCD_L  |  rw  | 0x2 |  — |
| 15:8|  tCCD_S  |  rw  | 0x1 |  — |
|23:16|  tRRD_L  |  rw  | 0x2 |  — |
|31:24|  tRRD_S  |  rw  | 0x1 |  — |

#### tCCD_L field

<p>tCCD_L -- same bank group</p>

#### tCCD_S field

<p>tCCD_S -- different bank group</p>

#### tRRD_L field

<p>tRRD_L -- same bank group</p>

#### tRRD_S field

<p>tRRD_S -- different bank group</p>

### REF_FGR_CFG register

- Absolute Address: 0x250
- Base Offset: 0x250
- Size: 0x4

<p>DDR4 fine-granularity refresh mode (mc_xddr4_refresh_ctrl
fgr_factor): 0 = 1x (tRFC), 1 = 2x (tRFC_2x), 2 = 4x (tRFC_4x).
Program MR3's FGR field to the same mode.</p>

|Bits|Identifier|Access|Reset|Name|
|----|----------|------|-----|----|
| 1:0|fgr_factor|  rw  | 0x0 |  — |
|31:2|   RSVD   |   r  | 0x0 |  — |

#### fgr_factor field

<p>FGR mode: 0=1x, 1=2x, 2=4x</p>

#### RSVD field

<p>Reserved</p>

### TIMINGS_RFC_FGR register

- Absolute Address: 0x254
- Base Offset: 0x254
- Size: 0x4

<p>Fine-granularity refresh recovery, MC cycles (tRFC2 / tRFC4).</p>

| Bits|Identifier|Access|Reset|Name|
|-----|----------|------|-----|----|
| 15:0|  tRFC_2x |  rw  | 0x20|  — |
|31:16|  tRFC_4x |  rw  | 0x16|  — |

#### tRFC_2x field

<p>tRFC_2x</p>

#### tRFC_4x field

<p>tRFC_4x</p>

### INIT_TIMING3 register

- Absolute Address: 0x258
- Base Offset: 0x258
- Size: 0x4

<p>The DDR4 init waits scoria's map has no field for, MC cycles:
CKE high to the first MRS (tINIT4 / tXPR), and MRS to non-MRS (tMOD).</p>

| Bits|Identifier|Access|Reset|Name|
|-----|----------|------|-----|----|
| 15:0|t_cke_wait|  rw  | 0x36|  — |
|31:16|t_mod_wait|  rw  | 0x6 |  — |

#### t_cke_wait field

<p>tINIT4 / tXPR: CKE high to the first MRS</p>

#### t_mod_wait field

<p>tMOD: MRS to the next non-MRS command</p>

### ZQ_LP4_CFG register

- Absolute Address: 0x25C
- Base Offset: 0x25C
- Size: 0x4

<p>LPDDR4 ZQ calibration through MPC: the latch wait and the MPC opcode.</p>

| Bits|  Identifier |Access|Reset|Name|
|-----|-------------|------|-----|----|
| 15:0|     t_zq    |  rw  | 0x10|  — |
|21:16|zq_mpc_opcode|  rw  | 0x0 |  — |
|31:22|     RSVD    |   r  | 0x0 |  — |

#### t_zq field

<p>tZQ (MPC ZQ latch) -- MC cycles</p>

#### zq_mpc_opcode field

<p>MPC opcode for ZQ calibration</p>

#### RSVD field

<p>Reserved</p>

### MR_DECODE register

- Absolute Address: 0x2A0
- Base Offset: 0x2A0
- Size: 0x4

<p>Read-only decode of the MR images the init sequence wrote
(mc_xddr4_mode_register): ODT, DBI and CA parity enables. DBI is
not supported: the init sequence sends MR5 with A12 and A11
forced to 0, so rd_dbi_en and wr_dbi_en read 0 whatever MR5.VAL
holds, and the DFI plane's DBI enables are tied to 0
(memory-controllers BUG-028).</p>

|Bits|  Identifier |Access|Reset|Name|
|----|-------------|------|-----|----|
| 2:0|   rtt_nom   |   r  | 0x0 |  — |
| 6:4|    rtt_wr   |   r  | 0x0 |  — |
|10:8|   rtt_park  |   r  | 0x0 |  — |
| 12 |  rd_dbi_en  |   r  | 0x0 |  — |
| 13 |  wr_dbi_en  |   r  | 0x0 |  — |
| 14 |parity_enable|   r  | 0x0 |  — |

#### rtt_nom field

<p>RTT_NOM (MR1)</p>

#### rtt_wr field

<p>RTT_WR (MR2)</p>

#### rtt_park field

<p>RTT_PARK (MR5)</p>

#### rd_dbi_en field

<p>read DBI enable as sent (MR5 A12): always 0, DBI is not supported and the bit is ignored</p>

#### wr_dbi_en field

<p>write DBI enable as sent (MR5 A11): always 0, DBI is not supported and the bit is ignored</p>

#### parity_enable field

<p>CA parity enable</p>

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
|23:16| n_phases |   r  | 0x4 |  — |
|31:24| module_id|   r  | 0xD6|  — |

#### version field

<p>Build version</p>

#### memtype field

<p>0 = DDR4 (andesite encoding; the build's default memtype)</p>

#### n_phases field

<p>DFI phases of the default build (gear ratio 1:4)</p>

#### module_id field

<p>Fixed 0xD6 (diorite; pumice and granite 0xD2, gabbro 0xD3, scoria 0xD4, andesite 0xD5)</p>

### BUILD register

- Absolute Address: 0xFF4
- Base Offset: 0xFF4
- Size: 0x4

|Bits|Identifier|Access|Reset|Name|
|----|----------|------|-----|----|
|31:0|    VAL   |   r  | 0x0 |  — |

#### VAL field

<p>Build hash word</p>
