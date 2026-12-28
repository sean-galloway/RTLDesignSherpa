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

# Sizing Ranges and Configuration

This chapter lists the knobs of the class in two groups: build parameters,
which size hardware, and runtime register fields, which set behaviour.
Build parameters are given as the range the RTL supports with the value
each member's board build uses. They are ranges on purpose: the Micro
Architect's rule is that a sizing knob stays a range until the
micro-architecture is solid, and the value lives in the build
(memory-controllers MC-044, ruled 2026-12-14: "PRD range 2-8 starting
at 4"). Paths are relative to `projects/components/mem-ctrl-ip/`.

## Which knob is which kind

The family test is: "would a lab ever want to flip this without a
re-synthesis?" If yes, it is a register field. Build parameters are for
what cannot move: geometry, bus widths, the things that cost area
(`common-ip/docs/02_family_doctrine.md:35-43`, doctrine 1).

## Build parameters

| Knob | What it sizes | Supported range | pumice core / board | scoria core / board | andesite core |
|---|---|---|---|---|---|
| `NUM_ENTRIES` | Store entries per direction: records, on all three members | up to 256 (slot handle is 8 bits) | 16 / 16 | 8 / 16 | 8 |
| `NUM_BANKS` | Banks; pairs for the pick are twice this | up to 16 (bank field is 4 bits) | 8 / 8 | 8 / 8 | 8, in 4 bank groups |
| `REC_MAX_BURSTS` | Longest record, in DRAM bursts; sizes counters only | up to 256 (`left` is 9 bits) | 255 / 255 | 255 / 255 (the top does not expose it) | 255 |
| `N_SRAM_SLOTS` | Write data pool, in burst slots | at least 1; default `NUM_ENTRIES` | 16 / 16 | 8 / 16 | 8 |
| `RD_RET_DEPTH` | Read bursts in flight from issue to R | a power of 2 | 32 / 64 | 32 / 32 | 32 |
| `AGG_DEPTH` | Aggregation CAM entries per direction | 0 (not built), or 2 to 8 | 0 / 0 | no core parameter; the plane default 0 applies (`scoria_core.sv:753-754`) | 0 (`andesite_core.sv:484`) |
| `RD_RETURN_RING` (axi4-plane) | The read return: 0 builds the issue-order FIFO, 1 the ring of tickets | follows the store, not a free knob | 0 / 0 (`pumice_core.sv:866`) | 0 / 0 (`scoria_core.sv:718`) | 0 (`andesite_core.sv:483`) |
| `DRAM_BL` | DRAM burst length, device beats | 4 or 8 | 8 / 4 | 8 / 8 | 8 |
| `DFI_RATE` | DRAM clock phases per controller cycle | equal to the PHY's phase count | 2 / 2 | 2 / 4 | 2 |
| `ROW_WIDTH`, `COL_WIDTH` | Device geometry | row up to 18 bits in a record | 14, 10 / board device | 14, 10 / 15, 10 | 14, 10 |
| `DUAL_ISSUE` | Builds the row lane | 0 or 1 | 1 / 1 | 1 / 1 | not enabled (`andesite_scheduler_plane.sv:605`) |
| `DFI_CDC_EN` | Builds the clock crossing in the DFI plane | 0 or 1 | 1 / 0 | 1 / 0 | no core parameter; the DFI 4.0 plane's default, 1, applies |
| `HAS_LPDDR2` (pumice) | Builds the LPDDR2 training clients | 0 or 1 | 1 / 0 | n/a | n/a |
| Performance counters | `mc_perf_counters` | 0 or 1 | 0 / 0 | not built (no parameter) | not built |
| `HAS_MON` | The Ocelus plane | 0 or 1 | 0 / 0 | 0 / 0 | not built |
| `STREAK_COL_N` | Column backstop of the streak cap | a power of 2 | 2048 | the plane default, 2048 (not set by the core) | the plane default, 2048 (not set by the wrapper) |
| `REC_FAIR_AGE` | Age a waiting record needs before the cap triggers | a power of 2 | 2048 | 2048 (the top does not expose it; to rule, MC-060) | 2048 |

: Table 11.1: Build parameters of the class (`research-ip/pumice-ddr2-lpddr2/rtl/top/pumice_core.sv:41-104`, `:195`, `:303`; `research-ip/scoria-ddr3-lpddr3/rtl/top/scoria_core.sv:106-167`; `research-ip/andesite-ddr4-lpddr4/rtl/top/andesite_core.sv:49-67`; `common-ip/rtl/macro/mc_dfi_4p0_plane.sv:60`; `common-ip/rtl/includes/mc_common_pkg.sv:139-140`, `:205`; `common-ip/rtl/includes/mc_rec_pkg.sv:31-37`; `common-ip/rtl/macro/mc_scheduler_plane.sv:166-172`; board values from Tables 8.4 and 9.6)

Three of these carry a measurement:

- **`NUM_ENTRIES` 16 on pumice.** The store went from 8 to 16 entries per
  direction with the pick restructured to hold 75 MHz (memory-controllers
  MC-031).
- **`RD_RET_DEPTH` 64 on the pumice board.** 470.9 MB/s at 32 against
  571.3 MB/s at 64 on row-major BL8 reads (Chapter 6).
- **`STREAK_COL_N` and `REC_FAIR_AGE` 2048.** Each is sized above the
  longest value the performance suite produced (1,540 columns and 1,303
  cycles, 2026-12-12), so that no suite cell triggers it
  (`mc_scheduler_plane.sv:166-172`; `pumice_core.sv:66-69`).

## How much a record holds

The value of the record store depends on how many DRAM bursts one record
can carry, and that follows from the geometry. On the row-major map a
page chunk is one DRAM page:

- pumice board: 1,024 columns per row, x16 device, BL4. One burst covers
  4 columns, so a page is 256 bursts, and `REC_MAX_BURSTS` 255 cuts the
  one record that would fill a whole page into two.
- An AXI burst is at most 256 beats and cannot cross 4 KB, so on this map
  an AR or AW becomes at most three records
  (`common-ip/docs/mc_record_store.md` section 1).

With 16 records per direction the store therefore holds at least five
whole AXI transfers per direction and usually 16, where the per-burst
store of the same depth held about two.

## Runtime settings

Every field below is a register field of pumice's block, read by name.
The reset value is the recommended setting. scoria carries the same
groups with its own reset values where the technology differs, and its
own where they are still to be ruled: four BANK_PICK knobs that pumice
resets to 1 reset to 0 on scoria, the streak cap resets to 16 against
pumice's 32, and the adaptive direction switch has no scoria register
(Chapter 9; memory-controllers MC-060). andesite takes its settings on
ports, and has none for the streak cap.

| Field | What it sets | Reset (pumice) | Source (`pumice_csr.rdl`) |
|---|---|---|---|
| `ADDR_MAP.bank_lsb` | Where the bank field sits: row-major to bank-interleaved | 10 (row-major) | `:473` |
| `ADDR_MAP.hash_en`, `hash_seed` | Bank hash | off, 0 | `:480-487` |
| `SCHED_POLICY.age_thresh` | Age above which a record is boosted | 0 | `:740-741` |
| `SCHED_POLICY.dual_issue` | Row lane enable | on | `:722-725` |
| `SCHED_POLICY.fast_rd_release`, `fast_rearm_span` | Commands skip the release delay when no write is queued; the re-arm rule | on, on | `:727-735` |
| `SCHED_DIR_ADAPT.en` | Adaptive direction switch | on | `:1074` |
| `SCHED_DIR_ADAPT.idle` | Own-column drought before a switch, cycles | 32 | `:1082` |
| `SCHED_DIR_ADAPT.wr_hi`, `wr_lo` | Write watermark that forces and releases a write drain | 0 (off), 4 | `:1078-1080` |
| `SCHED_DIR_STARVE.starve` | Starvation bound for the waiting direction, cycles | 128 | `:1089` |
| `SCHED_FAIR_CFG.streak_en`, `streak_cap` | Streak cap | on, 32 | `:1108-1110` |
| `PAGE_POLICY_CFG.policy_mode` | Page mode | 3 (open with idle timeout) | `:799-806` |
| `AGG.enable`, `age`, `bypass_thresh` | Aggregation, read only when built | on, 16, 0 | `:1385-1387` |
| `TIMINGS_*` | Every JEDEC spacing, in controller cycles | programmed by the host from the clock | `:161-248` |
| `MR0` to `MR3` | Mode register values | per device | `:326-365` |
| `REFRESH_TUNING`, `REF_CTRL` | Refresh placement and mode | per technology | `:434`, `:881` |

: Table 11.2: The runtime settings that carry the class ideas (pumice register block in the documented tree)

Three rules govern these fields:

- **Reset is the generic setting.** A field resets to the value that is
  right without knowledge of the traffic ("power up should be the most
  generic setting", memory-controllers MC-024, 2026-11-24). A host that
  knows its traffic may program better: the bank hash is the worked
  example, off at reset and enabled by the host for bank-boundary strides
  (memory-controllers MC-054, ruled 2026-12-21).
- **Timings follow the clock.** Every timing field is a count of
  controller clock cycles, so one bitstream at another clock needs the
  whole set reprogrammed. The host derives the set from the build's clock.
- **Policy cannot disable safety.** No field above can make the pick
  violate a JEDEC spacing; the timers gate the fire whatever the policy
  says (Chapter 5).
