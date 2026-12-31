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

# DDR4 and LPDDR4: diorite

## Status first

**diorite has RTL since 2026-12-29 and runs in simulation only.** The
member's directory (`perf-efficient-ip/diorite-ddr4-lpddr4/`) holds a
composition core (`rtl/top/diorite_core.sv`, short name DC), a host-facing
top (`rtl/top/diorite_top_geared.sv`), a package
(`rtl/includes/diorite_pkg.sv`), the scheduler settings file
(`rtl/includes/diorite_sched_cfg.svh`), a register description
(`regs/diorite_csr.rdl`) and a macro and a top test suite
(`dv/tests/macro/`, `dv/tests/top/`). All of it is in the working tree of
2026-12-29 and is not committed.

What does not exist: a board, a PHY, a constraint file, a synthesized build,
a timing result and an area number. No rig under `projects/fpga-systems/`
names diorite. The geometry and the clock plan are a simulation design
point, "chosen to be one a board could have ... not a measured one"
(`diorite_pkg.sv:17-21`). The FULL test level and formal were not run. LPDDR4
is carried as a memory-type code and is not implemented: the init sequencer
latches an error on any type but DDR4 (`diorite_pkg.sv:88-91`), and LPDDR4
additionally waits for an LPDDR board, as every LPDDR technology does.

History. The ruling of the Micro Architect of 2026-12-27 was that DDR4 is
not built in this class or in the research class and each controller is
worked one at a time; until 2026-12-29 this chapter described a plan. The
Micro Architect asked for diorite's RTL on 2026-12-29 (memory-controllers
MC-066), and it was written on that date.

### Figure 11.1: diorite (DDR4): the shared DDR4 blocks placed around the class core (simulation only, no board)

![diorite: the shared DDR4 blocks placed around the class core](../assets/graphviz/09_ddr4_member.png)

**Source:** [09_ddr4_member.dot](../assets/graphviz/09_ddr4_member.dot)

The centre column is the class as granite and gabbro build it. The blocks on
the left and right are the DDR4 technology blocks, which live in
`common-ip/rtl/` under the names `mc_xddr4_*` since 2026-12-29 (they were
written for the research DDR4 controller, andesite, and moved; MC-066 step
1). diorite instantiates them in its core, outside the scheduler plane, the
way gabbro places its DDR3 blocks (Figure 10.1).

## What diorite builds

diorite is "gabbro_core's composition (granite's, on the per-bank FIFO
store) on the DDR4 stack" (DC:9-11). Every block is a shared one; the
member's own RTL is the core, the top, the package and the register block.

| Block | Module, instance | What diorite sets | Where |
|---|---|---|---|
| axi4-plane | `mc_axi4_plane`, `u_axi_plane` | `HAS_BG` 0 (the bank group is folded into the bank index), `RD_RETURN_RING` 1, `AGG_DEPTH` 0, `NARROW_EN` 0 | DC:553-574 |
| Storage-plane | `mc_store_bank_fifo`, `g_fifo_store.u_fifo_store` | 16 banks, a pool of 16 per direction (`CFG_NUM_ENTRIES`), bank queues 8 deep (`BANK_FIFO_DEPTH`), two head records per bank, pool age on | DC:678-698, DC:110, `diorite_sched_cfg.svh:18` |
| Init sequencer | `mc_xddr4_init_sequencer`, `u_init` | 17-bit init waits (`TINIT_W`) | DC:398, DC:804-808 |
| Mode-register shadow | `mc_xddr4_mode_register`, `u_mode_reg` | one rank | DC:867-870 |
| Refresh controller | `mc_xddr4_refresh_ctrl`, `u_refresh` | 16 banks; per-bank refresh off (it is not a DDR4 feature) | DC:906-912 |
| Periodic ZQCS | `mc_xddr4_zq_ctrl`, `u_zq` | runs once init is done | DC:949-952 |
| Scheduler | `mc_scheduler_plane`, `u_sched_plane` | BANK_PICK, `NUM_BG` 4, `HAS_ZQ` 1, init and refresh external, no row lane (`CFG_DUAL_ISSUE` 0) | DC:978-1056, `diorite_sched_cfg.svh:19`, `:25` |
| Training plane | `mc_xddr4_training_plane`, `u_train_plane` | write leveling connected; read leveling and command / write-data training built and tied off | DC:1255-1257, DC:1268, DC:1277-1278 |
| DFI plane | `mc_dfi_4p0_plane`, `u_dfi_plane` | gear 1:4, data-bus inversion enables tied 0 | DC:1346-1363, DC:1386-1387 |
| Static ODT window | inside `mc_dfi_4p0_plane` (moved from the core, 2026-12-30), on `dfi_clk` | ODT from a register field once init is done; the core wires `odt_static_i` and `dfi_odt_o` | DC:1383, DC:1408, `mc_dfi_4p0_plane.sv:389-415` |
| Write-data offset | logic in the core, on `dfi_clk` | the write data delayed 0 to 3 DFI cycles | DC:1429-1449 |
| Performance counters | `mc_perf_counters`, `mc_age_perf_counters`, in `g_perf` | built or not (`DIORITE_PERF_CNT`, default 0) | DC:129, DC:1456-1502 |
| Monitor plane | `mc_ocelus_plane`, `u_ocelus_plane` | built or not (`HAS_MON`, default 0) | DC:131, DC:1521-1531 |
| Register block and host width | `diorite_csr`, the AXI width converters, one reset synchronizer per clock | in `diorite_top_geared` | `diorite_top_geared.sv:325`, `:338`, `:594`, `:668` |

: Table 11.1: What diorite builds, working tree of 2026-12-29

No RAS plane and no CAM store are built (DC:28). Combining and snarf are
not built, as in the rest of the class.

## The design point

| Item | Value | Where |
|---|---|---|
| Device | a 32-bit bus of four x8 4 Gb devices, DDR4-1600, burst 8 | `diorite_pkg.sv:28-31` |
| Banks | 16, the flat index {BG[1:0], BA[1:0]}; 4 bank groups | `diorite_pkg.sv:40-41`, DC:31-32 |
| Rows, columns | 15 row bits, 10 column bits | `diorite_pkg.sv:42-43` |
| DFI | 1:4; 64 data bits per phase, a 256-bit DFI word, one burst per word | `diorite_pkg.sv:45-50` |
| Clocks | 200 MHz controller clock, 800 MHz DRAM clock | `diorite_pkg.sv:57-58` |
| Host AXI | default 128 bits, geared to the 256-bit DFI word | `diorite_top_geared.sv:52` |

: Table 11.2: diorite's simulation design point

The core refuses any other bank geometry at elaboration: the generate block
`g_bad_geo` raises an error unless there are 16 banks in 4 groups (DC:400-402).

## The bank group

DDR4 addresses a bank with two bank-group bits and two bank bits. diorite
folds the group into the bank index: bank[3:2] is the group and bank[1:0]
the bank in it (DC:31-41). The reason is in the axi4-plane. Its own
bank-group field (`HAS_BG` 1) is dropped by the record intakes, so two
addresses that differ only in the group would land on one bank, row and
column; with 4 bank bits and `HAS_BG` 0 every address stays distinct
(DC:33-38). The store, the pick and the bank timers then see 16 ordinary
banks.

The scheduler plane supplies the DFI plane's bank group from the upper bits
of the command's bank (SP:2010), and for a BANK_PICK build with more than
one group it spaces every column pair and every activate pair at the larger
of the plain and the same-group value (SP:1023-1029). **This is a stand-in
(memory-controllers MC-063).** The pick itself has no bank-group view, so
the shorter different-group spacings of DDR4 are not used. Every pair is
legal; some wait longer than the device requires. The cost is not measured.

## Where diorite differs from granite and gabbro

- **No row lane.** `CFG_DUAL_ISSUE` is 0, a marked drift from granite's 1:
  "mc_dfi_4p0_plane has no row-lane port and takes one command per DFI
  cycle, so a second command per cycle has nowhere to go"
  (`diorite_sched_cfg.svh:25`). granite and gabbro issue an ACT or PRE
  beside a column command in the same cycle (Chapter 6); diorite cannot.
  Bringing the DFI 4.0 plane to the level of the 3.1 plane is MC-066, of
  which only step 1 is done.
- **Sixteen bank queues per direction on a pool of 16.** The pool is
  gabbro's 16, a marked drift from granite's 8, with gabbro's 8-deep queues
  (`diorite_sched_cfg.svh:18`, DC:108-110). A 16-bank device has twice
  gabbro's queues on the same pool. Not measured on DDR4; the settings file
  says a 16-bank device may need 32 and that it is to be priced in the model
  first (MC-065).
- **Every other scheduler setting is granite's.** The settings file carries
  granite's values but the two lines above (`diorite_sched_cfg.svh:14-15`).
- **The store and axi4-plane knobs are carried from gabbro** and were
  measured on DDR2 and DDR3, not on DDR4 (`diorite_pkg.sv:17-19`).
- **Read leveling and command / write-data training are built and held
  off.** No register drives them yet (DC:1268, DC:1277-1278,
  `diorite_pkg.sv:95-96`). Write leveling is connected.

## Settings and drift

The class rule (Chapter 4) is that a controller's scheduler settings start at
the class reference's value (granite) and a value that differs carries a
DRIFT comment with a reason. The Micro Architect's ruling of 2026-12-29 on
this (memory-controllers MC-065): "my view on the settings is a moving target ... Now we know some
settings will need to be updated for different technologies." A drift is
therefore normal and is not a defect; it is a starting value, recorded with
the reason, to be changed when the model or a measurement says so (settings
are tuned per technology). Against granite's file, `diorite_sched_cfg.svh` differs in exactly
two lines:

| Setting | granite | diorite | Reason given in the file | Where |
|---|---|---|---|---|
| `CFG_NUM_ENTRIES` | 8 | 16 | DDR4 revisits a bank no faster than DDR3 in controller cycles; gabbro's pool of 16 (the Micro Architect's ruling of 2026-12-29). A 16-bank device may need 32. Not measured, to be priced in the model first | `diorite_sched_cfg.svh:18` |
| `CFG_DUAL_ISSUE` | 1 | 0 | `mc_dfi_4p0_plane` has no row-lane port (MC-066) | `diorite_sched_cfg.svh:25` |

: Table 11.2a: diorite's scheduler-setting drift from granite (checked by diff, 2026-12-30)

## Register map

`diorite_csr` is a 4 KB, 32-bit map generated from `regs/diorite_csr.rdl`
(its description: gabbro's map with the DDR4 treatment of the shared
registers, plus the DDR4 registers carried from andesite). The generated
address map has 99 registers in
`regs/generated/docs/diorite_csr.md`; the groups are: control and status
(`CTRL` 0x000, `STATUS` 0x004); timings (`TIMINGS_*`, 0x010 to 0x01C, 0x054,
0x078, `TIMINGS_BG_LS` 0x24C, `TIMINGS_RFC_FGR` 0x254); mode registers `MR0`
to `MR3` (0x020 to 0x02C) and `MR4` to `MR6` (0x240 to 0x248); init timing
(`INIT_TIMING0` to `INIT_TIMING3`); `DFI_PHASE` 0x060 and `PHY_TIMING` 0x064;
`SCHED_POLICY` 0x068, `SCHED_WR_WM` 0x06C, `PAGE_POLICY_CFG` 0x070,
`PAGE_TIMEOUT_CFG` 0x074; ZQ (`ZQ_CFG` 0x0C4 to `ZQ_OBS_INTERVAL` 0x0FC);
write leveling (`WRLVL_*`, 0x0D0 to 0x0F8); refresh (`REF_CTRL` 0x140,
`REF_FGR_CFG` 0x250 and the `REF_STATS_*`); the Ocelus monitor (`MON_*`,
0x200 to 0x230); and the performance counters (`PERF_*`, 0x300 up). The
registers are listed by name in the generated document; offsets are not
restated here. Three fields are stored and read back but change nothing on
DDR4 yet: `DFI_PHASE` rd_phase / wr_phase / bl, and `SCHED_POLICY.dual_issue`
(`diorite_csr.rdl:511`; MC-066). The register-map test is
`dv/tests/macro/test_diorite_csr_map.py`.

## Mode registers and data-bus inversion

The mode-register images reset to one set, the same on diorite and on
andesite (memory-controllers BUG-027, BUG-029):

| Register | Offset | Reset | Meaning | Where |
|---|---|---|---|---|
| `MR0` | 0x020 | 0x0210 | burst 8, CAS latency 11, write recovery 12. The controller ORs the DLL-reset bit A8 in on the wire, so the device sees 0x0310 | `diorite_csr.rdl:267`, DC:798-801 |
| `MR1` | 0x024 | 0x0001 | DLL enabled | `diorite_csr.rdl:282` |
| `MR2` | 0x028 | 0 | | `diorite_csr.rdl:294` |
| `MR3` | 0x02C | 0 | | `diorite_csr.rdl:309` |
| `MR4` | 0x240 | 0 | | `diorite_csr.rdl:930` |
| `MR5` | 0x244 | 0x0400 | data mask on (A10) | `diorite_csr.rdl:952` |
| `MR6` | 0x248 | 0x0400 | tCCD_L 5 | `diorite_csr.rdl:964` |

: Table 11.3: Mode-register images out of reset (`diorite_csr.rdl`)

Data-bus inversion is not supported. No write inversion is computed and
read data is never re-inverted, so the core clears MR5 bits 12 and 11
before the image goes to the device, whatever the register holds, and ties
the DFI plane's two inversion enables to 0 (DC:799, DC:802, DC:1385-1386;
memory-controllers BUG-028).

## Verification

Simulation, func level, from a clean build, 2026-12-29:

| Suite | Result |
|---|---|
| diorite macro (`dv/tests/macro/`: the register map, the mode-register reset set, the scheduler binding, the store and scheduler planes) | 5 passed |
| diorite top (`dv/tests/top/`: `diorite_core` and `diorite_top_geared`) | 11 passed |
| Lint, `diorite_core` and `diorite_top_geared` | 0 errors |

: Table 11.4: diorite simulation and lint results, 2026-12-29

The top suite re-decodes the DFI command wire by the JEDEC truth table.
That check found two defects in the shared DDR4 command formatter, both
fixed the same day: mode-register set and refresh went out with the
activate pin low, which a device decodes as an activate
(memory-controllers BUG-024), and an activate did not carry row bits A16
to A14 (BUG-025).

Not run: the FULL level, formal, synthesis, timing, any board.

## Open items that concern diorite

| Item | What |
|---|---|
| memory-controllers MC-066 | The DFI 4.0 plane has no row lane and takes one command per DFI cycle; it discards the PHY's init-complete, has no lost-beat event and no read-busy output; its read and write phase inputs are unused. The init sequencer starts out of reset without waiting for the PHY and has no restart quiesce (DC:65-70) |
| memory-controllers ISSUE-035 | Signals cross from the controller clock to the DFI clock without a synchronizer or a constraint, the clock-enable among them on one flop. Matters where the two clocks differ |
| memory-controllers ISSUE-036 | The DDR4 training plane feeds a combinational multiplexer into a synchronizer |
| memory-controllers ISSUE-038 | The periodic ZQCS is starved under open-page paging: 2 ZQCS in 2,553 cycles of traffic where the interval asked for about 17 (diorite top suite) |
| LPDDR4 | Does not initialise: only the DDR4 branch is built |
| memory-controllers MC-065 | The pool of 16 and the 8-deep queues are gabbro's values, not measured on a 16-bank device |

: Table 11.5: Open items that concern diorite

They are listed with the class's other open questions in Chapter 14.

## The member's README predates the class rule

diorite's `README.md` (a scaffold of 2026-10-11) describes its configuration
intent as a full storage plane with a RAS plane. That is the research
class's store, not this class's, and it predates the class rule that
requests are held in per-bank FIFO queues and never in a CAM store or a
search of any kind (Chapter 4). The class rule is binding and the core
follows it (DC:28); the README is stale and is listed in Table 14.3.

## Status

| Technology | Status | Evidence |
|---|---|---|
| DDR4 | Simulated only | Table 11.4; no rig under `projects/fpga-systems/` |
| LPDDR4 | Planned | the memory-type code is carried; no LPDDR4 branch is built |

: Table 11.6: diorite status, working tree of 2026-12-29

There are no measured results for this member: no throughput, area or
timing number exists.
