<!---
Markdown description for SystemRDL register map.

Don't override. Generated from: $root
-->

## andesite_csr address map

- Absolute Address: 0x0
- Base Offset: 0x0
- Size: 0xFF8

<p>Configuration and observation registers for the andesite DDR4/LPDDR4 controller</p>

|Offset|       Identifier      |                     Name                     |
|------|-----------------------|----------------------------------------------|
| 0x000|          CTRL         |               Control Register               |
| 0x004|         STATUS        |                Status Register               |
| 0x010| TIMINGS_RC_RCD_RP_RAS |       Timings: tRC / tRCD / tRP / tRAS       |
| 0x014|    TIMINGS_RFC_REFI   |             Timings: tRFC / tREFI            |
| 0x018|TIMINGS_RRD_FAW_WTR_CCD|      Timings: tRRD / tFAW / tWTR / tCCD      |
| 0x01C|   TIMINGS_CL_CWL_WR   |                 Timings: tWR                 |
| 0x020|          MR0          |                Mode Register 0               |
| 0x024|          MR1          |                Mode Register 1               |
| 0x028|          MR2          |                Mode Register 2               |
| 0x02C|          MR3          |                Mode Register 3               |
| 0x048|     REFRESH_TUNING    |                Refresh Tuning                |
| 0x04C|        ADDR_MAP       |                  Address Map                 |
| 0x054|    TIMINGS_RTP_RTW    |             Timings: tRTP / tRTW             |
| 0x058|      INIT_TIMING0     |         Init Timing 0: tINIT / tDLLK         |
| 0x05C|      INIT_TIMING1     |       Init Timing 1: tMRD / tRFC (init)      |
| 0x060|       DFI_PHASE       |          DFI Command Phase Placement         |
| 0x064|       PHY_TIMING      |     PHY / DFI data timing + memory config    |
| 0x068|      SCHED_POLICY     |               Scheduler Policy               |
| 0x06C|      SCHED_WR_WM      |          Scheduler Write Watermarks          |
| 0x070|    PAGE_POLICY_CFG    |              Page Policy Config              |
| 0x074|    PAGE_TIMEOUT_CFG   |              Page Timeout Config             |
| 0x078|     TIMINGS_RP_AP     |  Timings: auto-precharge tRP per column path |
| 0x080|     OBS_ROW_HIT[0]    | Per-Bank Row Hit Observation, flat banks 0..7|
| 0x084|     OBS_ROW_HIT[1]    | Per-Bank Row Hit Observation, flat banks 0..7|
| 0x088|     OBS_ROW_HIT[2]    | Per-Bank Row Hit Observation, flat banks 0..7|
| 0x08C|     OBS_ROW_HIT[3]    | Per-Bank Row Hit Observation, flat banks 0..7|
| 0x090|     OBS_ROW_HIT[4]    | Per-Bank Row Hit Observation, flat banks 0..7|
| 0x094|     OBS_ROW_HIT[5]    | Per-Bank Row Hit Observation, flat banks 0..7|
| 0x098|     OBS_ROW_HIT[6]    | Per-Bank Row Hit Observation, flat banks 0..7|
| 0x09C|     OBS_ROW_HIT[7]    | Per-Bank Row Hit Observation, flat banks 0..7|
| 0x0C0|      INIT_TIMING2     |                Init Timings 2                |
| 0x0C4|         ZQ_CFG        |             ZQ Calibration Config            |
| 0x0C8|      ZQ_INTERVAL      |            ZQ Calibration Interval           |
| 0x0CC|       ZQ_STATUS       |             ZQ Calibration Status            |
| 0x0D0|       WRLVL_CFG       |             Write Leveling Config            |
| 0x0D4|     WRLVL_TIMING0     |           Write Leveling Timings 0           |
| 0x0D8|     WRLVL_TIMING1     |           Write Leveling Timings 1           |
| 0x0DC|     WRLVL_TIMING2     |           Write Leveling Timings 2           |
| 0x0F4|     WRLVL_STATUS0     |             Write Leveling Status            |
| 0x0F8|     WRLVL_STATUS1     |            Write Leveling Status 1           |
| 0x0FC|    ZQ_OBS_INTERVAL    |      ZQ Calibration Interval Observation     |
| 0x100|   OBS_ROW_HIT_HI[0]   |Per-Bank Row Hit Observation, flat banks 8..15|
| 0x104|   OBS_ROW_HIT_HI[1]   |Per-Bank Row Hit Observation, flat banks 8..15|
| 0x108|   OBS_ROW_HIT_HI[2]   |Per-Bank Row Hit Observation, flat banks 8..15|
| 0x10C|   OBS_ROW_HIT_HI[3]   |Per-Bank Row Hit Observation, flat banks 8..15|
| 0x110|   OBS_ROW_HIT_HI[4]   |Per-Bank Row Hit Observation, flat banks 8..15|
| 0x114|   OBS_ROW_HIT_HI[5]   |Per-Bank Row Hit Observation, flat banks 8..15|
| 0x118|   OBS_ROW_HIT_HI[6]   |Per-Bank Row Hit Observation, flat banks 8..15|
| 0x11C|   OBS_ROW_HIT_HI[7]   |Per-Bank Row Hit Observation, flat banks 8..15|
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
| 0x194|      SCHED_DIR_RP     |  Scheduler Read-Priority Direction Register  |
| 0x1A0|      SCHED_KNOBS      |                Scheduler Knobs               |
| 0x1A4|      SCHED_FR_DIR     |          Scheduler FR-FCFS Direction         |
| 0x1AC|     SCHED_FAIR_CFG    |          Scheduler Fairness (MC-037)         |
| 0x1D0|    SCHED_DIR_ADAPT    |     Scheduler: Adaptive Direction Switch     |
| 0x1D4|    SCHED_DIR_STARVE   |Scheduler: Adaptive Direction Starvation Bound|
| 0x1D8|   REF_STATS_POSTPONE  |        Refresh Stats: Postpone Events        |
| 0x1DC|    REF_STATS_PULLIN   |         Refresh Stats: Pull-In Events        |
| 0x1E0|        STALL_ZQ       |             Stall: ZQ calibration            |
| 0x240|          MR4          |                Mode Register 4               |
| 0x244|          MR5          |                Mode Register 5               |
| 0x248|          MR6          |                Mode Register 6               |
| 0x24C|     TIMINGS_BG_LS     |        Timings: DDR4 bank-group L / S        |
| 0x250|      REF_FGR_CFG      |        Fine-Granularity Refresh Config       |
| 0x254|    TIMINGS_RFC_FGR    |             Timings: tRFC 2x / 4x            |
| 0x258|      INIT_TIMING3     |        Init Timing 3: DDR4 CKE / tMOD        |
| 0x25C|       ZQ_LP4_CFG      |          ZQ Calibration: LPDDR4 MPC          |
| 0x260|       RDLVL_CFG       |             Read Leveling Config             |
| 0x264|       RDLVL_MR3       |           Read Leveling MR3 Images           |
| 0x268|     RDLVL_TIMING0     |            Read Leveling Timings 0           |
| 0x26C|     RDLVL_TIMING1     |            Read Leveling Timings 1           |
| 0x270|     RDLVL_TIMING2     |            Read Leveling Timings 2           |
| 0x274|     RDLVL_STATUS0     |            Read Leveling Status 0            |
| 0x278|     RDLVL_STATUS1     |            Read Leveling Status 1            |
| 0x280|       CATRN_CFG       |           CA / WDQ Training Config           |
| 0x284|      CATRN_MPC_CA     |            CA Training MPC Images            |
| 0x288|     CATRN_MPC_WDQ     |          WDQ Calibration MPC Images          |
| 0x28C|     CATRN_TIMING0     |          CA / WDQ Training Timings 0         |
| 0x290|     CATRN_TIMING1     |          CA / WDQ Training Timings 1         |
| 0x294|     CATRN_STATUS0     |          CA / WDQ Training Status 0          |
| 0x298|     CATRN_STATUS1     |          CA / WDQ Training Status 1          |
| 0x2A0|       MR_DECODE       |          Mode-Register Policy Decode         |
| 0xFF0|           ID          |                   Module ID                  |
| 0xFF4|         BUILD         |                  Build Hash                  |

### CTRL register

- Absolute Address: 0x0
- Base Offset: 0x0
- Size: 0x4

<p>Init restart. scoria's layout; the init_start, power-state
request, soft-reset and restart-quiesce bits are holes
(andesite builds none of them).</p>

|Bits|    Identifier    |Access|Reset|Name|
|----|------------------|------|-----|----|
|  0 |      RSVD_0      |   r  | 0x0 |  — |
|  1 |init_force_restart|  rw  | 0x0 |  — |
|31:2|     RSVD_31_2    |   r  | 0x0 |  — |

#### RSVD_0 field

<p>Reserved (init_start in the DDR2 / DDR3 research maps: andesite's init starts out of reset)</p>

#### init_force_restart field

<p>Write 1 to re-run the DDR4 init sequence (mc_xddr4_init_sequencer
csr_init_trigger). Taken when the sequencer is idle (READY)
or in ERROR; it re-triggers for as long as the bit is held,
so write 1, then 0. Program INIT_* and MRx first.</p>

#### RSVD_31_2 field

<p>Reserved</p>

### STATUS register

- Absolute Address: 0x4
- Base Offset: 0x4
- Size: 0x4

<p>Init status. scoria's layout; power_state, pasr_active,
init_step_dbg and version_match are holes.</p>

|Bits|Identifier|Access|Reset|Name|
|----|----------|------|-----|----|
|  0 | init_done|   r  |  —  |  — |
|  1 |init_error|   r  |  —  |  — |
|31:2| RSVD_31_2|   r  | 0x0 |  — |

#### init_done field

<p>Init complete</p>

#### init_error field

<p>Init error: a memory type the sequencer does not build (P1 is the DDR4 branch)</p>

#### RSVD_31_2 field

<p>Reserved</p>

### TIMINGS_RC_RCD_RP_RAS register

- Absolute Address: 0x10
- Base Offset: 0x10
- Size: 0x4

<p>Packed per-bank JEDEC windows, in MC (controller) cycles. EVERY
JEDEC timing field in this map is a count of MC cycles of
COMMAND SPACING: a window programmed to N is enforced as exactly
N cycles between the two commands (MC-003, BUG-004). Program the
JEDEC minimum between the two commands; do not add or subtract
a cycle. tWTR and tWR count from the WRITE command, so they
carry the write latency and the burst: CWL + BL/2 + the JEDEC
value, in CK, rounded up to MC cycles (BUG-038).
Resets: the DDR4-1600J design point at 5.0 ns, 1:4; tWTR is the
same-bank-group value (tWTR_L: 19 CK), tWR 25 CK.</p>

| Bits|Identifier|Access|Reset|Name|
|-----|----------|------|-----|----|
| 7:0 |    tRC   |  rw  | 0xA |  — |
| 15:8|   tRCD   |  rw  | 0x3 |  — |
|23:16|    tRP   |  rw  | 0x3 |  — |
|31:24|   tRAS   |  rw  | 0x7 |  — |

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

<p>All-bank refresh recovery and interval, MC cycles. tRFC is the
1x (normal) recovery; the 2x / 4x fine-granularity values are
TIMINGS_RFC_FGR.</p>

| Bits|Identifier|Access|Reset|Name|
|-----|----------|------|-----|----|
| 15:0|   tRFC   |  rw  | 0x34|  — |
|31:16|   tREFI  |  rw  |0x618|  — |

#### tRFC field

<p>tRFC (1x, tRFC1) -- MC cycles</p>

#### tREFI field

<p>tREFI -- MC cycles (a deadline)</p>

### TIMINGS_RRD_FAW_WTR_CCD register

- Absolute Address: 0x18
- Base Offset: 0x18
- Size: 0x4

<p>Inter-bank + bus turn-around. tRRD and tCCD here are the plain
values; the DDR4 same / different bank-group values are
TIMINGS_BG_LS. The record-contract pick core uses the larger of
the plain and the _L value for every pair (andesite_scheduler_plane).</p>

| Bits|Identifier|Access|Reset|Name|
|-----|----------|------|-----|----|
| 7:0 |   tRRD   |  rw  | 0x1 |  — |
| 15:8|   tFAW   |  rw  | 0x6 |  — |
|23:16|   tWTR   |  rw  | 0x5 |  — |
|31:24|   tCCD   |  rw  | 0x1 |  — |

#### tRRD field

<p>tRRD -- MC cycles of command spacing, enforced as exactly N</p>

#### tFAW field

<p>tFAW -- MC cycles; at most 4 ACTs per rank in the window</p>

#### tWTR field

<p>WRITE to READ (CWL + BL/2 + tWTR) -- command to command, MC cycles, enforced as exactly N</p>

#### tCCD field

<p>tCCD -- MC cycles of command spacing, enforced as exactly N (floored at the burst's DFI words)</p>

### TIMINGS_CL_CWL_WR register

- Absolute Address: 0x1C
- Base Offset: 0x1C
- Size: 0x4

<p>Write recovery. scoria's register; CL, CWL and bl_dec are holes
here (the DDR4 mode register exports no CL / CWL decode).</p>

| Bits|Identifier|Access|Reset|Name|
|-----|----------|------|-----|----|
| 15:0| RSVD_15_0|   r  | 0x0 |  — |
|23:16|    tWR   |  rw  | 0x7 |  — |
|31:24|RSVD_31_24|   r  | 0x0 |  — |

#### RSVD_15_0 field

<p>Reserved (CL decode in the DDR3 maps)</p>

#### tWR field

<p>WRITE to PRECHARGE (CWL + BL/2 + tWR) -- command to command, MC cycles, enforced as exactly N</p>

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
init MR0 and which is self-clearing in the device (andesite_scheduler_plane; the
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

<p>Page-policy override (scoria's register; the retired refresh fields are reserved).</p>

|Bits|  Identifier  |Access|Reset|Name|
|----|--------------|------|-----|----|
| 1:0|   RSVD_1_0   |   r  | 0x0 |  — |
| 3:2|page_policy_or|  rw  | 0x0 |  — |
|31:4|   RSVD_31_4  |   r  | 0x0 |  — |

#### RSVD_1_0 field

<p>Reserved</p>

#### page_policy_or field

<p>00=build-time (OPEN), 01=OPEN, 10=CLOSE, 11=reserved (maps to build default)</p>

#### RSVD_31_4 field

<p>Reserved</p>

### ADDR_MAP register

- Absolute Address: 0x4C
- Base Offset: 0x4C
- Size: 0x4

<p>AXI-address -&gt; {rank,row,bank,col} mapping (mc_axi4_plane's
mapper). The bank field is the 4-bit flat bank {BG, BA}: the bank
group is its upper two bits, there is no separate bank-group
field. bank_lsb is where the bank field sits in the
device-word address; = COL_WIDTH is ROW_MAJOR. Constraint:
log2(DRAM_BL) &lt;= bank_lsb &lt;= COL_WIDTH (the RTL clamps).</p>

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

<p>XOR-hash seed</p>

#### RSVD_31_24 field

<p>Reserved</p>

### TIMINGS_RTP_RTW register

- Absolute Address: 0x54
- Base Offset: 0x54
- Size: 0x4

<p>Read-to-precharge and read-to-write turn-around, MC cycles.
andesite_top floors tRTW at the PHY read window
(t_rddata_en + the read's DFI cycles - t_phy_wrlat, pumice
BUG-014), so a smaller value here is raised to that floor.</p>

| Bits|Identifier|Access|Reset|Name|
|-----|----------|------|-----|----|
| 7:0 |   tRTP   |  rw  | 0x2 |  — |
| 15:8|   tRTW   |  rw  | 0x8 |  — |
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

<p>DDR4 init waits, MC cycles: the RESET# low time (tINIT1) and DLL lock.
t_init_wait is RESET# low (tINIT1, &gt;= 200 us), and TWICE it is
RESET# high to CKE (tINIT3, &gt;= 500 us): a 16-bit field cannot
hold 500 us at 200 MHz (100000), so andesite_scheduler_plane
feeds the sequencer 2 x t_init_wait, as diorite. Reset 50000 =
250 us, so tINIT3 = 500 us (memory-controllers BUG-032).</p>

| Bits| Identifier|Access| Reset|Name|
|-----|-----------|------|------|----|
| 15:0|t_init_wait|  rw  |0xC350|  — |
|31:16| t_dll_wait|  rw  | 0x96 |  — |

#### t_init_wait field

<p>RESET# low (tINIT1); 2x = RESET# high to CKE (tINIT3) (250 us -&gt; 50000)</p>

#### t_dll_wait field

<p>DLL lock (tDLLK)</p>

### INIT_TIMING1 register

- Absolute Address: 0x5C
- Base Offset: 0x5C
- Size: 0x4

<p>DDR4 init waits, MC cycles. [15:8] is a hole (t_rp_wait in the
other maps): it was the sequencer's tINIT3 here, which an 8-bit
field cannot make 500 us; tINIT3 is 2 x INIT_TIMING0.t_init_wait,
as diorite (memory-controllers BUG-032).</p>

| Bits|Identifier|Access|Reset|Name|
|-----|----------|------|-----|----|
| 7:0 |t_mrd_wait|  rw  | 0x4 |  — |
| 15:8| RSVD_15_8|   r  | 0x0 |  — |
|23:16|t_rfc_wait|  rw  | 0x10|  — |
|31:24|   RSVD   |   r  | 0x0 |  — |

#### t_mrd_wait field

<p>tMRD (post mode-reg)</p>

#### RSVD_15_8 field

<p>Reserved (t_rp_wait in the other maps)</p>

#### t_rfc_wait field

<p>tRFC (post refresh, init)</p>

#### RSVD field

<p>Reserved</p>

### DFI_PHASE register

- Absolute Address: 0x60
- Base Offset: 0x60
- Size: 0x4

<p>Which DFI sub-phase carries the READ vs WRITE command, the
build's gear, and the JEDEC burst length. scoria's layout; the
row_phase field [15:13] is a hole (mc_dfi_4p0_plane has no row
lane and takes no row phase, memory-controllers MC-066).
Phase fields are clamped to the build's last phase downstream.</p>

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

<p>gear_ratio = log2(DFI_RATE), read-only: the build's DFI gear (andesite_top DFI_RATE), which the DFI plane runs at. Must equal the PHY's nphases. Writes are ignored.</p>

#### bl field

<p>JEDEC burst length (MR0 device beats). NO EFFECT on DDR4 until memory-controllers MC-066 step 2: the DFI 4.0 plane frames at the build's DRAM_BL (8) and nothing reads this field. Kept so the offset and layout match the other maps</p>

#### RSVD_31_13 field

<p>Reserved (row_phase in the other maps: no row lane on mc_dfi_4p0_plane, MC-066)</p>

### PHY_TIMING register

- Absolute Address: 0x64
- Base Offset: 0x64
- Size: 0x4

<p>t_phy_wrlat: WRITE command -&gt; dfi_wrdata_en. t_rddata_en: READ
command -&gt; dfi_rddata_en, in DFI cycles. memtype: 0 = DDR4,
1 = LPDDR4 (the sequencer builds the DDR4 branch only; LPDDR4
latches STATUS.init_error). refresh_burst: REFs drained per
request. No board point: the resets are the values the
andesite_core suite runs against the DFI slave model.
t_phy_wrdata [25:24] is a hole (the DFI 4.0 plane has no
write-data offset). odt_static: drive DFI ODT high on every
rank once init is done (the static ODT window in
mc_dfi_4p0_plane; memory-controllers BUG-031).</p>

| Bits|  Identifier |Access|Reset|Name|
|-----|-------------|------|-----|----|
| 7:0 | t_phy_wrlat |  rw  | 0x0 |  — |
| 15:8| t_rddata_en |  rw  | 0x0 |  — |
|  16 |   memtype   |  rw  | 0x0 |  — |
|19:17|    RSVD0    |   r  | 0x0 |  — |
|23:20|refresh_burst|  rw  | 0x1 |  — |
|27:24|    RSVD1    |   r  | 0x0 |  — |
|  28 |  odt_static |  rw  | 0x1 |  — |
|31:29|    RSVD2    |   r  | 0x0 |  — |

#### t_phy_wrlat field

<p>t_phy_wrlat (WR cmd -&gt; wrdata_en)</p>

#### t_rddata_en field

<p>t_rddata_en (RD cmd -&gt; rddata_en)</p>

#### memtype field

<p>0=DDR4, 1=LPDDR4</p>

#### RSVD0 field

<p>Reserved</p>

#### refresh_burst field

<p>REFs drained per request (1..8)</p>

#### RSVD1 field

<p>Reserved (t_phy_wrdata [25:24] in the DDR3 / diorite maps)</p>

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
|23:16|   age_thresh  |  rw  | 0x0 |  — |
|  24 |    dir_mode   |  rw  | 0x1 |  — |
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
|23:16|wr_batch_max|  rw  | 0x10|  — |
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
| 2:0|policy_mode|  rw  | 0x3 |  — |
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
| 7:0|  tr_init |  rw  | 0x0 |  — |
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

## OBS_ROW_HIT register file

- Absolute Address: 0x80
- Base Offset: 0x80
- Size: 0x4
- Array Dimensions: [8]
- Array Stride: 0x4
- Total Size: 0x20

<p>Free-running row-hit count per bank (column ops to a bank whose
row was already open), from andesite_page_policy. Read two and
subtract; cleared only by reset. Entry b is flat bank b = {BG, BA}:
bank groups 0 and 1. Flat banks 8..15 are OBS_ROW_HIT_HI.</p>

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

<p>Free-running row-hit count per bank (column ops to a bank whose
row was already open), from andesite_page_policy. Read two and
subtract; cleared only by reset. Entry b is flat bank b = {BG, BA}:
bank groups 0 and 1. Flat banks 8..15 are OBS_ROW_HIT_HI.</p>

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

<p>Free-running row-hit count per bank (column ops to a bank whose
row was already open), from andesite_page_policy. Read two and
subtract; cleared only by reset. Entry b is flat bank b = {BG, BA}:
bank groups 0 and 1. Flat banks 8..15 are OBS_ROW_HIT_HI.</p>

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

<p>Free-running row-hit count per bank (column ops to a bank whose
row was already open), from andesite_page_policy. Read two and
subtract; cleared only by reset. Entry b is flat bank b = {BG, BA}:
bank groups 0 and 1. Flat banks 8..15 are OBS_ROW_HIT_HI.</p>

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

<p>Free-running row-hit count per bank (column ops to a bank whose
row was already open), from andesite_page_policy. Read two and
subtract; cleared only by reset. Entry b is flat bank b = {BG, BA}:
bank groups 0 and 1. Flat banks 8..15 are OBS_ROW_HIT_HI.</p>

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

<p>Free-running row-hit count per bank (column ops to a bank whose
row was already open), from andesite_page_policy. Read two and
subtract; cleared only by reset. Entry b is flat bank b = {BG, BA}:
bank groups 0 and 1. Flat banks 8..15 are OBS_ROW_HIT_HI.</p>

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

<p>Free-running row-hit count per bank (column ops to a bank whose
row was already open), from andesite_page_policy. Read two and
subtract; cleared only by reset. Entry b is flat bank b = {BG, BA}:
bank groups 0 and 1. Flat banks 8..15 are OBS_ROW_HIT_HI.</p>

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

<p>Free-running row-hit count per bank (column ops to a bank whose
row was already open), from andesite_page_policy. Read two and
subtract; cleared only by reset. Entry b is flat bank b = {BG, BA}:
bank groups 0 and 1. Flat banks 8..15 are OBS_ROW_HIT_HI.</p>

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

### INIT_TIMING2 register

- Absolute Address: 0xC0
- Base Offset: 0xC0
- Size: 0x4

<p>tZQinit, scoria's field position. [15:0] is a hole (t_xpr_wait
in the DDR3 maps; the DDR4 CKE wait is INIT_TIMING3.t_cke_wait).</p>

| Bits|  Identifier |Access|Reset|Name|
|-----|-------------|------|-----|----|
| 15:0|  RSVD_15_0  |   r  | 0x0 |  — |
|31:16|t_zqinit_wait|  rw  |0x100|  — |

#### RSVD_15_0 field

<p>Reserved</p>

#### t_zqinit_wait field

<p>tZQinit, waited after ZQCL</p>

### ZQ_CFG register

- Absolute Address: 0xC4
- Base Offset: 0xC4
- Size: 0x4

<p>Periodic ZQCS (DDR4) / MPC ZQ (LPDDR4, ZQ_LP4_CFG). Maintenance traffic: a request holds off new demand and closes the open rows, as a refresh does; it never cuts into a command in flight.</p>

| Bits| Identifier|Access|Reset|Name|
|-----|-----------|------|-----|----|
|  0  | zq_enable |  rw  | 0x0 |  — |
| 2:1 | placement |  rw  | 0x0 |  — |
| 15:3|overdue_max|  rw  | 0x0 |  — |
|31:16|   t_zqcs  |  rw  | 0x20|  — |

#### zq_enable field

<p>1 = issue periodic ZQ calibration</p>

#### placement field

<p>0 = request on expiry (baseline); 1 = defer under demand</p>

#### overdue_max field

<p>deferral cap in MC cycles; 0 = uncapped</p>

#### t_zqcs field

<p>tZQCS, held after a grant</p>

### ZQ_INTERVAL register

- Absolute Address: 0xC8
- Base Offset: 0xC8
- Size: 0x4

<p>MC cycles between calibrations. 0 = disabled.</p>

|Bits| Identifier|Access|Reset|Name|
|----|-----------|------|-----|----|
|31:0|zq_interval|  rw  | 0x0 |  — |

#### zq_interval field

<p>ZQ interval</p>

### ZQ_STATUS register

- Absolute Address: 0xCC
- Base Offset: 0xCC
- Size: 0x4

|Bits|Identifier|Access|Reset|Name|
|----|----------|------|-----|----|
|15:0|zqcs_total|   r  | 0x0 |  — |
| 16 |  zq_busy |   r  | 0x0 |  — |
| 17 |zq_overdue|   r  | 0x0 |  — |

#### zqcs_total field

<p>calibrations issued since reset</p>

#### zq_busy field

<p>in the post-grant tZQCS window</p>

#### zq_overdue field

<p>interval expired, still no grant</p>

### WRLVL_CFG register

- Absolute Address: 0xD0
- Base Offset: 0xD0
- Size: 0x4

<p>Enable-plus-strobe; the search runs in firmware. wrlvl_strobe is
a single pulse: one DQS edge per write.</p>

|Bits| Identifier |Access|Reset|Name|
|----|------------|------|-----|----|
|  0 |wrlvl_strobe|   w  | 0x0 |  — |
| 7:4|wrlvl_cs_sel|  rw  | 0x0 |  — |

#### wrlvl_strobe field

<p>pulse: emit ONE DQS edge</p>

#### wrlvl_cs_sel field

<p>chip select under leveling</p>

### WRLVL_TIMING0 register

- Absolute Address: 0xD4
- Base Offset: 0xD4
- Size: 0x4

| Bits|Identifier|Access|Reset|Name|
|-----|----------|------|-----|----|
| 15:0| t_wldqsen|  rw  | 0x7 |  — |
|31:16|  t_wlmrd |  rw  | 0xB |  — |

#### t_wldqsen field

<p>tWLDQSEN</p>

#### t_wlmrd field

<p>tWLMRD</p>

### WRLVL_TIMING1 register

- Absolute Address: 0xD8
- Base Offset: 0xD8
- Size: 0x4

<p>t_wlmrd_max is a controller timeout; 0 disables it.</p>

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

|Bits|Identifier|Access|Reset|Name|
|----|----------|------|-----|----|
|15:0|  t_wloe  |  rw  | 0x1 |  — |

#### t_wloe field

<p>tWLOE</p>

### WRLVL_STATUS0 register

- Absolute Address: 0xF4
- Base Offset: 0xF4
- Size: 0x4

| Bits|  Identifier  |Access|Reset|Name|
|-----|--------------|------|-----|----|
| 15:0|wrlvl_attempts|   r  | 0x0 |  — |
|31:16|  wrlvl_flips |   r  | 0x0 |  — |

#### wrlvl_attempts field

<p>strobes emitted</p>

#### wrlvl_flips field

<p>result transitions seen</p>

### WRLVL_STATUS1 register

- Absolute Address: 0xF8
- Base Offset: 0xF8
- Size: 0x4

<p>Sampled result and the outcome bits. mr_wr [12:8] is a hole here.</p>

|Bits|    Identifier    |Access|Reset|Name|
|----|------------------|------|-----|----|
|  0 |   wrlvl_result   |   r  | 0x0 |  — |
|  1 |wrlvl_result_valid|   r  | 0x0 |  — |
|  2 |   wrlvl_timeout  |   r  | 0x0 |  — |
|  3 |  wrlvl_ever_done |   r  | 0x0 |  — |
| 6:4|    wrlvl_state   |   r  | 0x0 |  — |
| 16 |     wrlvl_en     |   r  | 0x0 |  — |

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

#### wrlvl_en field

<p>MR1[7]: in leveling mode</p>

### ZQ_OBS_INTERVAL register

- Absolute Address: 0xFC
- Base Offset: 0xFC
- Size: 0x4

<p>Live countdown to the next ZQ calibration, MC cycles.</p>

|Bits|   Identifier  |Access|Reset|Name|
|----|---------------|------|-----|----|
|31:0|zq_interval_cnt|   r  | 0x0 |  — |

#### zq_interval_cnt field

<p>cycles to the next calibration</p>

## OBS_ROW_HIT_HI register file

- Absolute Address: 0x100
- Base Offset: 0x100
- Size: 0x4
- Array Dimensions: [8]
- Array Stride: 0x4
- Total Size: 0x20

<p>As OBS_ROW_HIT. Entry b is flat bank 8 + b = {BG, BA}: bank
groups 2 and 3.</p>

|Offset|Identifier|Name|
|------|----------|----|
|  0x0 |  ROW_HIT |  — |

### ROW_HIT register

- Absolute Address: 0x100
- Base Offset: 0x0
- Size: 0x4

|Bits|Identifier|Access|Reset|Name|
|----|----------|------|-----|----|
|31:0|    VAL   |   r  |  —  |  — |

#### VAL field

<p>Row-hit count</p>

## OBS_ROW_HIT_HI register file

- Absolute Address: 0x104
- Base Offset: 0x100
- Size: 0x4
- Array Dimensions: [8]
- Array Stride: 0x4
- Total Size: 0x20

<p>As OBS_ROW_HIT. Entry b is flat bank 8 + b = {BG, BA}: bank
groups 2 and 3.</p>

|Offset|Identifier|Name|
|------|----------|----|
|  0x0 |  ROW_HIT |  — |

### ROW_HIT register

- Absolute Address: 0x104
- Base Offset: 0x0
- Size: 0x4

|Bits|Identifier|Access|Reset|Name|
|----|----------|------|-----|----|
|31:0|    VAL   |   r  |  —  |  — |

#### VAL field

<p>Row-hit count</p>

## OBS_ROW_HIT_HI register file

- Absolute Address: 0x108
- Base Offset: 0x100
- Size: 0x4
- Array Dimensions: [8]
- Array Stride: 0x4
- Total Size: 0x20

<p>As OBS_ROW_HIT. Entry b is flat bank 8 + b = {BG, BA}: bank
groups 2 and 3.</p>

|Offset|Identifier|Name|
|------|----------|----|
|  0x0 |  ROW_HIT |  — |

### ROW_HIT register

- Absolute Address: 0x108
- Base Offset: 0x0
- Size: 0x4

|Bits|Identifier|Access|Reset|Name|
|----|----------|------|-----|----|
|31:0|    VAL   |   r  |  —  |  — |

#### VAL field

<p>Row-hit count</p>

## OBS_ROW_HIT_HI register file

- Absolute Address: 0x10C
- Base Offset: 0x100
- Size: 0x4
- Array Dimensions: [8]
- Array Stride: 0x4
- Total Size: 0x20

<p>As OBS_ROW_HIT. Entry b is flat bank 8 + b = {BG, BA}: bank
groups 2 and 3.</p>

|Offset|Identifier|Name|
|------|----------|----|
|  0x0 |  ROW_HIT |  — |

### ROW_HIT register

- Absolute Address: 0x10C
- Base Offset: 0x0
- Size: 0x4

|Bits|Identifier|Access|Reset|Name|
|----|----------|------|-----|----|
|31:0|    VAL   |   r  |  —  |  — |

#### VAL field

<p>Row-hit count</p>

## OBS_ROW_HIT_HI register file

- Absolute Address: 0x110
- Base Offset: 0x100
- Size: 0x4
- Array Dimensions: [8]
- Array Stride: 0x4
- Total Size: 0x20

<p>As OBS_ROW_HIT. Entry b is flat bank 8 + b = {BG, BA}: bank
groups 2 and 3.</p>

|Offset|Identifier|Name|
|------|----------|----|
|  0x0 |  ROW_HIT |  — |

### ROW_HIT register

- Absolute Address: 0x110
- Base Offset: 0x0
- Size: 0x4

|Bits|Identifier|Access|Reset|Name|
|----|----------|------|-----|----|
|31:0|    VAL   |   r  |  —  |  — |

#### VAL field

<p>Row-hit count</p>

## OBS_ROW_HIT_HI register file

- Absolute Address: 0x114
- Base Offset: 0x100
- Size: 0x4
- Array Dimensions: [8]
- Array Stride: 0x4
- Total Size: 0x20

<p>As OBS_ROW_HIT. Entry b is flat bank 8 + b = {BG, BA}: bank
groups 2 and 3.</p>

|Offset|Identifier|Name|
|------|----------|----|
|  0x0 |  ROW_HIT |  — |

### ROW_HIT register

- Absolute Address: 0x114
- Base Offset: 0x0
- Size: 0x4

|Bits|Identifier|Access|Reset|Name|
|----|----------|------|-----|----|
|31:0|    VAL   |   r  |  —  |  — |

#### VAL field

<p>Row-hit count</p>

## OBS_ROW_HIT_HI register file

- Absolute Address: 0x118
- Base Offset: 0x100
- Size: 0x4
- Array Dimensions: [8]
- Array Stride: 0x4
- Total Size: 0x20

<p>As OBS_ROW_HIT. Entry b is flat bank 8 + b = {BG, BA}: bank
groups 2 and 3.</p>

|Offset|Identifier|Name|
|------|----------|----|
|  0x0 |  ROW_HIT |  — |

### ROW_HIT register

- Absolute Address: 0x118
- Base Offset: 0x0
- Size: 0x4

|Bits|Identifier|Access|Reset|Name|
|----|----------|------|-----|----|
|31:0|    VAL   |   r  |  —  |  — |

#### VAL field

<p>Row-hit count</p>

## OBS_ROW_HIT_HI register file

- Absolute Address: 0x11C
- Base Offset: 0x100
- Size: 0x4
- Array Dimensions: [8]
- Array Stride: 0x4
- Total Size: 0x20

<p>As OBS_ROW_HIT. Entry b is flat bank 8 + b = {BG, BA}: bank
groups 2 and 3.</p>

|Offset|Identifier|Name|
|------|----------|----|
|  0x0 |  ROW_HIT |  — |

### ROW_HIT register

- Absolute Address: 0x11C
- Base Offset: 0x0
- Size: 0x4

|Bits|Identifier|Access|Reset|Name|
|----|----------|------|-----|----|
|31:0|    VAL   |   r  |  —  |  — |

#### VAL field

<p>Row-hit count</p>

### REF_CTRL register

- Absolute Address: 0x140
- Base Offset: 0x140
- Size: 0x4

<p>Refresh mode, JEDEC +-8 credit limits and the elastic / TCR /
pull-in / postpone selects (mc_xddr4_refresh_ctrl). Per-bank
refresh exists on LPDDR4 only; perbank_supported reports it.</p>

| Bits|      Identifier      |Access|Reset|Name|
|-----|----------------------|------|-----|----|
| 1:0 |         mode         |  rw  | 0x0 |  — |
| 3:2 |       RSVD_3_2       |   r  | 0x0 |  — |
| 7:4 |    postpone_limit    |  rw  | 0x0 |  — |
| 11:8|     pullin_limit     |  rw  | 0x0 |  — |
|  12 |   perbank_supported  |   r  |  —  |  — |
|  13 |      elastic_en      |  rw  | 0x0 |  — |
|  14 |        tcr_en        |  rw  | 0x0 |  — |
|16:15|     trefi_derate     |  rw  | 0x0 |  — |
|24:17|  pullin_idle_streak  |  rw  | 0x10|  — |
|31:25|postpone_demand_streak|  rw  | 0x1 |  — |

#### mode field

<p>0=build default (REFab), 1=REFab, 2=REFpb round-robin (LPDDR)</p>

#### RSVD_3_2 field

<p>Reserved</p>

#### postpone_limit field

<p>Max refreshes postponed under demand (0..8; 0 = strict)</p>

#### pullin_limit field

<p>Max refreshes pulled in on idle (0..8; 0 = strict)</p>

#### perbank_supported field

<p>Capability strap: 1 = the memory type supports per-bank refresh (LPDDR4)</p>

#### elastic_en field

<p>1 = demand-aware elastic refresh</p>

#### tcr_en field

<p>1 = temperature-compensated refresh</p>

#### trefi_derate field

<p>refresh-rate derate: 0=1x, 1=2x, 2=4x (3 clamps to 4x)</p>

#### pullin_idle_streak field

<p>idle streak (MC cycles) before pull-in</p>

#### postpone_demand_streak field

<p>demand streak before postpone engages</p>

### REF_TIMING_PB register

- Absolute Address: 0x144
- Base Offset: 0x144
- Size: 0x4

<p>REFpb intervals (MC cycles). All-bank tREFI/tRFC stay in TIMINGS_RFC_REFI.</p>

| Bits|Identifier|Access|Reset|Name|
|-----|----------|------|-----|----|
| 15:0| trefi_pb |  rw  | 0x0 |  — |
|23:16|  trfc_pb |  rw  | 0x0 |  — |
|31:24|   RSVD   |   r  | 0x0 |  — |

#### trefi_pb field

<p>tREFIpb (0 = derive from tREFI)</p>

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

<p>EVERY column op issued (READ/WRITE, with or without AP). For row hits read OBS_ROW_HIT.</p>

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

<p>REFab + REFpb commands issued (free-running)</p>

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

|Bits|Identifier|Access|Reset|Name|
|----|----------|------|-----|----|
|31:0|    VAL   |   r  |  —  |  — |

#### VAL field

<p>REF commands issued with work pending</p>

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

### SCHED_KNOBS register

- Absolute Address: 0x1A0
- Base Offset: 0x1A0
- Size: 0x4

<p>Pick-core policy bits (scoria TASK-012; Micro Architect
2026-12-06: config bits wherever a setting is safe at run time).
The behavioural build parameters of the two pick cores
(mc_cmd_arb_frfcfs, mc_cmd_arb_bank) and of mc_page_policy. fr_<em>
fields act on the per-entry (FR-FCFS) core, bank_</em> fields on
BANK_PICK; close_on_drain and pp_open_drain_arm on both. Reset =
the controller's settings (CFG_*), so a reset-value controller
behaves as its build. mc_scheduler_plane's knob latch
(RUNTIME_POLICY_KNOBS) takes a write only at a QUIESCENT point --
no queued demand and no command for 512 consecutive controller
cycles -- so no command picked under one setting fires under the
other: program them, then let the controller idle about 512
cycles before traffic. The BANK_PICK read priority enable is
SCHED_POLICY.dir_mode (bit 20 here, scoria's bank_rd_prio, was
removed by MC-063) with its bounds in SCHED_DIR_RP; both go
through the same latch.</p>

| Bits|     Identifier     |Access|Reset|Name|
|-----|--------------------|------|-----|----|
|  0  |   close_on_drain   |  rw  | 0x1 |  — |
|  1  | fr_prepick_ap_last |  rw  | 0x0 |  — |
|  2  |fr_ap_next_row_early|  rw  | 0x1 |  — |
|  3  |fr_ap_guard_same_row|  rw  | 0x1 |  — |
|  4  |    fr_pre_early    |  rw  | 0x1 |  — |
|  5  |  fr_ap_on_conflict |  rw  | 0x1 |  — |
|  6  |  fr_ap_drain_open  |  rw  | 0x0 |  — |
|  7  |    fr_anre_lane    |  rw  | 0x1 |  — |
|  8  |    fr_ref_early    |  rw  | 0x1 |  — |
|  9  |   fr_pre_hold_hit  |  rw  | 0x1 |  — |
|  10 |     fr_rd_prio     |  rw  | 0x1 |  — |
|  11 |  pp_open_drain_arm |  rw  | 0x1 |  — |
|15:12|     RSVD_15_12     |   r  | 0x0 |  — |
|  16 | bank_ap_drain_armed|  rw  | 0x1 |  — |
|  17 |bank_ap_sibling_hold|  rw  | 0x1 |  — |
|  18 | bank_row_fire_stale|  rw  | 0x1 |  — |
|  19 | bank_dir_owns_rows |  rw  | 0x0 |  — |
|23:20|     RSVD_23_20     |   r  | 0x0 |  — |
|31:24| bank_dir_hold_idle |  rw  | 0x0 |  — |

#### close_on_drain field

<p>CLOSE_ON_DRAIN: the last column of a row in the window auto-precharges (both cores)</p>

#### fr_prepick_ap_last field

<p>FR-FCFS PREPICK_AP_LAST: the pre-pick close-on-drain hint (MC-031)</p>

#### fr_ap_next_row_early field

<p>FR-FCFS AP_NEXT_ROW_EARLY: the read row turn behind an auto-precharge one cycle shorter (MC-032)</p>

#### fr_ap_guard_same_row field

<p>FR-FCFS AP_GUARD_SAME_ROW: the AP column guard only against a different row (BUG-007)</p>

#### fr_pre_early field

<p>FR-FCFS PRE_EARLY: the demand PRE classifies with the bank's last column in the pipe (BUG-007 gap 1)</p>

#### fr_ap_on_conflict field

<p>FR-FCFS AP_ON_CONFLICT: a column with no same-row sibling auto-precharges when another row waits on its bank (gap 2)</p>

#### fr_ap_drain_open field

<p>FR-FCFS AP_DRAIN_OPEN: close on drain under legacy open page (gap 2; measured, not taken)</p>

#### fr_anre_lane field

<p>FR-FCFS ANRE_LANE: AP_NEXT_ROW_EARLY's ACT on the row lane (gap 3)</p>

#### fr_ref_early field

<p>FR-FCFS REF_EARLY: the refresh drain PRE and the ACT behind a REF classify early, held at the fire stage</p>

#### fr_pre_hold_hit field

<p>FR-FCFS PRE_HOLD_HIT: no demand PRE while the open row has live demand (ISSUE-012)</p>

#### fr_rd_prio field

<p>FR-FCFS RD_PRIO: read-priority direction register in place of the write watermarks (gap 4); thresholds in SCHED_FR_DIR</p>

#### pp_open_drain_arm field

<p>mc_page_policy OPEN_DRAIN_ARM: the drain-close predictor also arms in page mode 0 (MC-035)</p>

#### RSVD_15_12 field

<p>Reserved</p>

#### bank_ap_drain_armed field

<p>BANK_PICK AP_DRAIN_ARMED (MC-034)</p>

#### bank_ap_sibling_hold field

<p>BANK_PICK AP_SIBLING_HOLD (MC-034)</p>

#### bank_row_fire_stale field

<p>BANK_PICK ROW_FIRE_STALE (MC-034)</p>

#### bank_dir_owns_rows field

<p>BANK_PICK DIR_OWNS_ROWS: the bus direction may close the other direction's row</p>

#### RSVD_23_20 field

<p>Reserved (bit 20 was scoria's bank_rd_prio: the BANK_PICK read priority enable is SCHED_POLICY.dir_mode since MC-063)</p>

#### bank_dir_hold_idle field

<p>BANK_PICK DIR_HOLD_IDLE: hold the direction on a queued head this many idle cycles (0 = off)</p>

### SCHED_FR_DIR register

- Absolute Address: 0x1A4
- Base Offset: 0x1A4
- Size: 0x4

<p>The per-entry (FR-FCFS) core's RD_PRIO thresholds
(SCHED_KNOBS.fr_rd_prio). Applied at the next quiescent point.
Inert on a BANK_PICK build, whose read priority is
SCHED_POLICY.dir_mode / SCHED_DIR_RP.</p>

| Bits|Identifier|Access|Reset|Name|
|-----|----------|------|-----|----|
| 11:0| wr_starve|  rw  |0x200|  — |
|15:12|RSVD_15_12|   r  | 0x0 |  — |
|23:16| wr_burst |  rw  | 0x80|  — |
|31:24| dir_idle |  rw  | 0x20|  — |

#### wr_starve field

<p>cycles a live write may wait with no write column before the writes take the bus (0 = never)</p>

#### RSVD_15_12 field

<p>Reserved</p>

#### wr_burst field

<p>write columns per write hold with reads queued (0 = no cap)</p>

#### dir_idle field

<p>cycles without an owner column before the other side takes the bus (0 = never)</p>

### SCHED_FAIR_CFG register

- Absolute Address: 0x1AC
- Base Offset: 0x1AC
- Size: 0x4

<p>Row-hit streak cap + batch fairness by AXI id
(memory-controllers MC-037; always built on the record store,
MC-043 ruled Q6: with no burst cap a record streams to the end
of its page chunk, and this cap is the only bound inside a
page). Once one (bank, row) has taken streak_cap consecutive
column commands while records of other AXI ids wait, the waiting
records are served as a batch before the stream's next column
(the batch also ends the record lock). Reset values are the
Micro Architect's rulings (on, cap 32, NQ3). Takes effect
immediately. bc4_otf exists on DDR3 only. Since MC-063 the
layout is pumice's on every controller: streak_en bit 0, bc4_otf
bit 1 (scoria had bc4_otf at bit 0 and streak_en at bit 1).</p>

| Bits|Identifier|Access|Reset|Name|
|-----|----------|------|-----|----|
|  0  | streak_en|  rw  | 0x1 |  — |
| 7:2 | RSVD_7_2 |   r  | 0x0 |  — |
| 15:8|streak_cap|  rw  | 0x20|  — |
|31:16|RSVD_31_16|   r  | 0x0 |  — |

#### streak_en field

<p>streak cap enable</p>

#### RSVD_7_2 field

<p>Reserved</p>

#### streak_cap field

<p>row-hit streak cap, consecutive column commands to one (bank, row) (0 = off)</p>

#### RSVD_31_16 field

<p>Reserved</p>

### SCHED_DIR_ADAPT register

- Absolute Address: 0x1D0
- Base Offset: 0x1D0
- Size: 0x4

<p>mc_cmd_arb_bank DIR_ADAPT (pumice TASK-063). The bus leaves the
current direction only when the other side has work and the
current one is dry, has fired no column of its own for max(idle,
the turnaround the switch costs: tRTW leaving reads, tWTR leaving
writes) cycles, the other side starves (SCHED_DIR_STARVE), or the
write queue depth (schedulable head + head2 records over all
banks, 0..2 x NUM_BANKS) reaches wr_hi (0 = off) -- the writes
then keep the bus until it falls to wr_lo. Resets are the
recommended values (the controller's settings). Read directly by
the pick core (not through the knob latch): change only while
the controller is idle. A register on scoria since MC-063 (tied
to the settings before).</p>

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

<p>write depth that forces the writes (0 = no watermark, the reset: the research class runs read priority, where a watermark drain turned the bus every ~100 cycles on concurrent col_major_interleaved)</p>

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

### REF_STATS_POSTPONE register

- Absolute Address: 0x1D8
- Base Offset: 0x1D8
- Size: 0x4

|Bits|Identifier|Access|Reset|Name|
|----|----------|------|-----|----|
|31:0|    VAL   |   r  |  —  |  — |

#### VAL field

<p>refi-expiry events withheld by sustained-demand postpone</p>

### REF_STATS_PULLIN register

- Absolute Address: 0x1DC
- Base Offset: 0x1DC
- Size: 0x4

|Bits|Identifier|Access|Reset|Name|
|----|----------|------|-----|----|
|31:0|    VAL   |   r  |  —  |  — |

#### VAL field

<p>early grants taken under pull-in credit</p>

### STALL_ZQ register

- Absolute Address: 0x1E0
- Base Offset: 0x1E0
- Size: 0x4

|Bits|Identifier|Access|Reset|Name|
|----|----------|------|-----|----|
|31:0|    VAL   |   r  |  —  |  — |

#### VAL field

<p>ZQ wait or the post-grant tZQCS window</p>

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
enables are tied off, whatever is written here (andesite_scheduler_plane and andesite_core;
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
spacing, MC cycles. The record-contract pick core has no
bank-group view (memory-controllers ISSUE-030): it spaces every
pair at the larger of the plain value and _L, so _S is carried
to the scheduler plane and not used for a shorter spacing.</p>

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

### RDLVL_CFG register

- Absolute Address: 0x260
- Base Offset: 0x260
- Size: 0x4

<p>MPR-based read leveling (mc_xddr4_training_plane).</p>

|Bits| Identifier |Access|Reset|Name|
|----|------------|------|-----|----|
|  0 |  rdlvl_en  |  rw  | 0x0 |  — |
| 3:1|  RSVD_3_1  |   r  | 0x0 |  — |
| 7:4|rdlvl_cs_sel|  rw  | 0x0 |  — |
|31:8|  RSVD_31_8 |   r  | 0x0 |  — |

#### rdlvl_en field

<p>1 = run read leveling</p>

#### RSVD_3_1 field

<p>Reserved</p>

#### rdlvl_cs_sel field

<p>chip select under leveling</p>

#### RSVD_31_8 field

<p>Reserved</p>

### RDLVL_MR3 register

- Absolute Address: 0x264
- Base Offset: 0x264
- Size: 0x4

<p>The MR3 values that enter and exit MPR mode.</p>

| Bits|  Identifier |Access|Reset|Name|
|-----|-------------|------|-----|----|
| 15:0|mr3_mpr_enter|  rw  | 0x4 |  — |
|31:16| mr3_mpr_exit|  rw  | 0x0 |  — |

#### mr3_mpr_enter field

<p>MR3 image: MPR enter</p>

#### mr3_mpr_exit field

<p>MR3 image: MPR exit</p>

### RDLVL_TIMING0 register

- Absolute Address: 0x268
- Base Offset: 0x268
- Size: 0x4

| Bits| Identifier|Access|Reset|Name|
|-----|-----------|------|-----|----|
| 15:0|t_mpr_enter|  rw  | 0x18|  — |
|31:16| t_mpr_exit|  rw  | 0x18|  — |

#### t_mpr_enter field

<p>MPR enter wait</p>

#### t_mpr_exit field

<p>MPR exit wait</p>

### RDLVL_TIMING1 register

- Absolute Address: 0x26C
- Base Offset: 0x26C
- Size: 0x4

| Bits|  Identifier |Access|Reset|Name|
|-----|-------------|------|-----|----|
| 15:0|t_mpr_readout|  rw  | 0x10|  — |
|31:16|     tmod    |  rw  | 0x6 |  — |

#### t_mpr_readout field

<p>MPR readout wait</p>

#### tmod field

<p>tMOD for the leveling MRS</p>

### RDLVL_TIMING2 register

- Absolute Address: 0x270
- Base Offset: 0x270
- Size: 0x4

| Bits|   Identifier  |Access| Reset|Name|
|-----|---------------|------|------|----|
| 15:0|t_rdlvl_timeout|  rw  |0x1000|  — |
|31:16|      RSVD     |   r  |  0x0 |  — |

#### t_rdlvl_timeout field

<p>read-leveling timeout; 0 disables it</p>

#### RSVD field

<p>Reserved</p>

### RDLVL_STATUS0 register

- Absolute Address: 0x274
- Base Offset: 0x274
- Size: 0x4

| Bits|  Identifier  |Access|Reset|Name|
|-----|--------------|------|-----|----|
| 15:0|rdlvl_attempts|   r  | 0x0 |  — |
|31:16| rdlvl_results|   r  | 0x0 |  — |

#### rdlvl_attempts field

<p>leveling attempts</p>

#### rdlvl_results field

<p>results seen</p>

### RDLVL_STATUS1 register

- Absolute Address: 0x278
- Base Offset: 0x278
- Size: 0x4

| Bits|    Identifier    |Access|Reset|Name|
|-----|------------------|------|-----|----|
|  0  |rdlvl_result_valid|   r  | 0x0 |  — |
| 7:4 |   rdlvl_result   |   r  | 0x0 |  — |
| 9:8 |   rdlvl_status   |   r  | 0x0 |  — |
|14:12|    rdlvl_state   |   r  | 0x0 |  — |
|31:16|  rdlvl_timeouts  |   r  | 0x0 |  — |

#### rdlvl_result_valid field

<p>result is valid</p>

#### rdlvl_result field

<p>per-CS result (CS 0..3)</p>

#### rdlvl_status field

<p>status code</p>

#### rdlvl_state field

<p>interface state</p>

#### rdlvl_timeouts field

<p>timeouts</p>

### CATRN_CFG register

- Absolute Address: 0x280
- Base Offset: 0x280
- Size: 0x4

<p>LPDDR4 CA training and write-DQ calibration through MPC.</p>

|Bits| Identifier|Access|Reset|Name|
|----|-----------|------|-----|----|
|  0 |ca_train_en|  rw  | 0x0 |  — |
|  1 | wdq_cal_en|  rw  | 0x0 |  — |
|  2 |  chan_sel |  rw  | 0x0 |  — |
|31:3|    RSVD   |   r  | 0x0 |  — |

#### ca_train_en field

<p>1 = run CA training</p>

#### wdq_cal_en field

<p>1 = run WDQ calibration</p>

#### chan_sel field

<p>LPDDR4 channel select</p>

#### RSVD field

<p>Reserved</p>

### CATRN_MPC_CA register

- Absolute Address: 0x284
- Base Offset: 0x284
- Size: 0x4

| Bits| Identifier |Access|Reset|Name|
|-----|------------|------|-----|----|
| 15:0|mpc_ca_enter|  rw  | 0x0 |  — |
|31:16| mpc_ca_exit|  rw  | 0x0 |  — |

#### mpc_ca_enter field

<p>MPC image: CA training enter</p>

#### mpc_ca_exit field

<p>MPC image: CA training exit</p>

### CATRN_MPC_WDQ register

- Absolute Address: 0x288
- Base Offset: 0x288
- Size: 0x4

| Bits|  Identifier |Access|Reset|Name|
|-----|-------------|------|-----|----|
| 15:0|mpc_wdq_enter|  rw  | 0x0 |  — |
|31:16| mpc_wdq_exit|  rw  | 0x0 |  — |

#### mpc_wdq_enter field

<p>MPC image: WDQ calibration enter</p>

#### mpc_wdq_exit field

<p>MPC image: WDQ calibration exit</p>

### CATRN_TIMING0 register

- Absolute Address: 0x28C
- Base Offset: 0x28C
- Size: 0x4

| Bits|Identifier|Access|Reset|Name|
|-----|----------|------|-----|----|
| 15:0|t_ca_train|  rw  | 0x10|  — |
|31:16| t_wdq_cal|  rw  | 0x10|  — |

#### t_ca_train field

<p>CA training wait</p>

#### t_wdq_cal field

<p>WDQ calibration wait</p>

### CATRN_TIMING1 register

- Absolute Address: 0x290
- Base Offset: 0x290
- Size: 0x4

| Bits| Identifier |Access| Reset|Name|
|-----|------------|------|------|----|
| 15:0|t_ca_timeout|  rw  |0x1000|  — |
|31:16|    RSVD    |   r  |  0x0 |  — |

#### t_ca_timeout field

<p>training timeout; 0 disables it</p>

#### RSVD field

<p>Reserved</p>

### CATRN_STATUS0 register

- Absolute Address: 0x294
- Base Offset: 0x294
- Size: 0x4

| Bits|    Identifier   |Access|Reset|Name|
|-----|-----------------|------|-----|----|
| 15:0|ca_train_attempts|   r  | 0x0 |  — |
|31:16| ca_train_results|   r  | 0x0 |  — |

#### ca_train_attempts field

<p>training attempts</p>

#### ca_train_results field

<p>results seen</p>

### CATRN_STATUS1 register

- Absolute Address: 0x298
- Base Offset: 0x298
- Size: 0x4

| Bits|      Identifier     |Access|Reset|Name|
|-----|---------------------|------|-----|----|
|  0  |ca_train_result_valid|   r  | 0x0 |  — |
| 5:4 |   ca_train_result   |   r  | 0x0 |  — |
| 9:8 |   ca_train_status   |   r  | 0x0 |  — |
|14:12|    ca_train_state   |   r  | 0x0 |  — |
|31:16|  ca_train_timeouts  |   r  | 0x0 |  — |

#### ca_train_result_valid field

<p>result is valid</p>

#### ca_train_result field

<p>result</p>

#### ca_train_status field

<p>status code</p>

#### ca_train_state field

<p>interface state</p>

#### ca_train_timeouts field

<p>timeouts</p>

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

### ID register

- Absolute Address: 0xFF0
- Base Offset: 0xFF0
- Size: 0x4

| Bits|Identifier|Access|Reset|Name|
|-----|----------|------|-----|----|
| 7:0 |  version |   r  | 0x1 |  — |
| 15:8|  memtype |   r  | 0x0 |  — |
|23:16| n_phases |   r  | 0x2 |  — |
|31:24| module_id|   r  | 0xD5|  — |

#### version field

<p>Build version</p>

#### memtype field

<p>0=DDR4, 1=LPDDR4 (the default build)</p>

#### n_phases field

<p>DFI phases of the default build (2); DFI_PHASE.gear_ratio is the build's own</p>

#### module_id field

<p>Fixed 0xD5 (andesite; pumice and granite 0xD2, gabbro 0xD3, scoria 0xD4)</p>

### BUILD register

- Absolute Address: 0xFF4
- Base Offset: 0xFF4
- Size: 0x4

|Bits|Identifier|Access|Reset|Name|
|----|----------|------|-----|----|
|31:0|    VAL   |   r  | 0x0 |  — |

#### VAL field

<p>Build hash word</p>
