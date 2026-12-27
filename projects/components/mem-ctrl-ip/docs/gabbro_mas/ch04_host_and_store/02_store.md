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

# The store: `mc_bank_fifo_store` and the alternative backend

The store sits between the AXI4 plane and the scheduler. It holds every write descriptor and its data from AW admission until the data has gone to the DFI plane, and every read descriptor from AR admission until its column issues. It presents the scheduler with one registered head record per (direction, bank) and the second record behind it. This chapter names everything inside gabbro's store and the value gabbro gives each setting. Paths follow the conventions of the AXI4 plane chapter; `gabbro_core.sv` is `perf-efficient-ip/gabbro-ddr3-lpddr3/rtl/top/gabbro_core.sv`; every file is read at commit 2d1b29b3e with the uncommitted gabbro pool-age port applied (the documented tree, [Document information](../ch00_front_matter/00_document_info.md)).

The store is the same RTL granite builds, with the same settings (`gabbro_pkg.sv:15-17`: the store knobs are carried from granite and have not been re-measured on DDR3). The pool age, built into granite on 2026-12-25 and 2026-12-26 (memory-controllers MC-058), was ported to gabbro on 2026-12-26 at the Micro Architect's request (`gabbro_core.sv:102-105`); it has no gabbro measurement yet. The common MAS owns the store internals: [ch03, section "`mc_bank_fifo_store`"](../../../common-ip/docs/common_mas/ch03_storage_plane/01_mc_storage_plane.md) and its subsection "`mc_bank_queue`", the sections "`mc_xddr2_entry_store`" and "`mc_bank_head_records`" of the same chapter, and [ch01, section 1.3.1 `mc_head_rec_t`](../../../common-ip/docs/common_mas/ch01_package/01_mc_common_pkg.md).

## Which store gabbro builds

`gabbro_core` selects the store with `STORE_BACKEND` in one generate block (`gabbro_core.sv:716-978`).

| `STORE_BACKEND` | Generate branch | Instances | Pick core it needs | Use |
|---|---|---|---|---|
| 1 (default), or any non-zero value | `g_fifo_store` | `u_fifo_store` (`mc_bank_fifo_store`) | `BANK_PICK` (`$error` otherwise, `g_bad_core`) | The product build: every gabbro build unless overridden (`gabbro_core.sv:88`, `:716-833`) |
| 0 | `g_entry_store` | `u_entry_store` (`mc_xddr2_entry_store`), `u_wr_heads` and `u_rd_heads` (`mc_bank_head_records`) | not checked | The flat pool with the N x N age matrix, kept for comparison (`gabbro_core.sv:85-87`, `:834-977`) |

: Table 7.1: Store backends gabbro_core can build

The branch condition is `STORE_BACKEND != 0` (`gabbro_core.sv:716`). `gabbro_top_geared` passes `STORE_BACKEND` through with default 1 (`gabbro_top_geared.sv:67`, `:673`), and the Genesys2 rig does not override it (`projects/fpga-systems/Genesys2/mem-ctrl-ip/gabbro/rtl/gabbro_char_macro.sv:668-687`). The Micro Architect ruled on 2026-12-20 that gabbro stays on the per-bank FIFO store (`perf-efficient-ip/gabbro-ddr3-lpddr3/config/product_config.md`, plane-selection table). gabbro_core has no third backend.

## `u_fifo_store`: instance parameters

`mc_bank_fifo_store` is instantiated at `gabbro_core.sv:721-740`.

| Parameter | gabbro value | Source | Meaning |
|---|---|---|---|
| `NUM_ENTRIES` | `GABBRO_SEAM_N` = 16 | `gabbro_core.sv:722`, `:70`; `gabbro_pkg.sv:59` | Descriptor slots per direction; also the write-data buffer in bursts |
| `BANK_FIFO_DEPTH` | 0, so each queue is `NUM_ENTRIES` = 16 deep | `gabbro_core.sv:723`, `:90` | Per (direction, bank) queue depth; 0 = pool-only admission (`mc_bank_fifo_store.sv:321-322`) |
| `HEAD2_EN` | 1 | `gabbro_core.sv:724`, `:91` | Second record per bank is built |
| `BANK_CAP_MIXED` | 6 | `gabbro_core.sv:725`, `:101` | Per-bank cap while the other direction holds entries |
| `HAS_AGE` | 1 | `gabbro_core.sv:726`, `:105` | Pool age: oldest first across the 16 bank queues, read by the pick as its tie-break (ported from granite 2026-12-26) |
| `MERGE_EN` | `STORE_MERGE_EN` = 0 | `gabbro_core.sv:727`, `:117` | Write and read combining: not built |
| `AXI_ID_WIDTH` / `AXI_DATA_WIDTH` | `IW` = 8 / `DW` = 256 | `gabbro_core.sv:728-729` | ID and data widths |
| `NUM_RANKS` / `NUM_BANKS` / `ROW_WIDTH` / `COL_WIDTH` | 1 / 8 / 15 / 10 | `gabbro_core.sv:730-733` | Geometry |
| `AXI_BEATS_PER_BURST` | `BURST_WORDS` = 1 | `gabbro_core.sv:734` | Beats per write slot |
| `RD_RET_DEPTH` | 32 | `gabbro_core.sv:735` | Ticket width `RTW = $clog2(RD_RET_DEPTH)` |
| `WR_DATA_BUF_WORDS` | `GABBRO_WR_DATA_BUF_WORDS` = 16 | `gabbro_core.sv:736`; `gabbro_pkg.sv:65` | Port compatibility only; unused (`mc_bank_fifo_store.sv:157`) |
| `HEAD_BYPASS` | `GABBRO_STORE_HEAD_BYPASS` = 1 | `gabbro_core.sv:737`; `gabbro_pkg.sv:86` | A read entering an empty bank queue is the head record a cycle sooner |
| `AR_DIRECT` | `GABBRO_STORE_AR_DIRECT` = 1 | `gabbro_core.sv:738`; `gabbro_pkg.sv:89` | An AR that can be placed at once skips the AR hold |
| `POP_REG` | `GABBRO_STORE_POP_REG` = 0 | `gabbro_core.sv:739`; `gabbro_pkg.sv:93` | Pops are live, not one cycle late from a register |
| `CAM_LOOKUP` | `'0` (default, not passed) | `mc_bank_fifo_store.sv:188` | Must be 0 (`g_bad_cam_lookup`, `:315-317`) |

: Table 7.2: `u_fifo_store` parameters as gabbro sets them

`gabbro_top_geared` passes `BANK_FIFO_DEPTH`, `HEAD2_EN`, `BANK_CAP_MIXED`, `HAS_AGE` and `STORE_MERGE_EN` through with the same defaults (`gabbro_top_geared.sv:72-73`, `:81-82`, `:86`, `:675-676`, `:683-684`, `:688`); the Genesys2 rig overrides none of them.

The localparams that follow from those values (`mc_bank_fifo_store.sv:191-196`, `:319-339`, `:420-422`):

| Localparam | Expression | gabbro value |
|---|---|---|
| `PTRW` | `$clog2(NUM_ENTRIES)` | 4 |
| `RTW` | `$clog2(RD_RET_DEPTH)` | 5 |
| `BCW` | `$clog2(AXI_BEATS_PER_BURST)`, at least 1 | 1 |
| `DQ_DEPTH` | `NUM_ENTRIES` | 16 |
| `QD` | `NUM_ENTRIES` when `BANK_FIFO_DEPTH` is 0 | 16 |
| `QCW` | `$clog2(QD + 1)` (per-queue occupancy) | 5 |
| `FO_DEPTH` | `MERGE_EN ? 2 * NUM_ENTRIES : NUM_ENTRIES` | 16 |
| `QDW` | `PTRW + 1` (`{same-row-as-previous, slot}`) | 5 |
| `QPK` | `POP_REG ? 3 : 2` | 2 |
| `QDF` | physical queue depth | 16 |
| `BQ_DEPTH` | `4 * NUM_ENTRIES` | 64 |
| `AGEW` | `$clog2(2 * NUM_ENTRIES)` | 5 (ages 0..31) |

: Table 7.3: `u_fifo_store` derived sizes in gabbro

## Child hierarchy

`mc_bank_fifo_store` has two module types as children; the rest is logic in the module body. Paths are under `g_fifo_store.u_fifo_store`.

| Instance or block | Module / kind | Condition | Built by gabbro | Lines |
|---|---|---|---|---|
| `u_wr_drain_q` | `gaxi_fifo_sync` (`DATA_WIDTH = PTRW` = 4, `DEPTH = 16`) | always | Yes | `mc_bank_fifo_store.sv:632-642` |
| `g_q_age.g_q[0..7].u_wq`, `.u_rq` | `gaxi_age_fifo_sync` (`DATA_WIDTH = 5`, `AGE_WIDTH = 5`, `DEPTH = 16`, `PEEK = 2`): the write and read queue of each bank, each entry with its age | `HAS_AGE` | Yes, 16 FIFOs | `mc_bank_fifo_store.sv:1143-1193` |
| `g_q_fifo.g_q[0..7].u_wq`, `.u_rq` | `mc_bank_queue` | `!HAS_AGE` | No | `:1194-1239` |
| Pool age: the youngest register `r_young`, the pushed age `w_new_age`, the retirement strobe register `r_age_dec` | registers and logic | always (inert at `HAS_AGE` 0) | Yes | `:1084-1132` |
| `g_pop_live` / `g_pop_reg` | logic: the logical queue view | `POP_REG` | `g_pop_live` | `:1255-1319` |
| Wait counters `r_wq_wait`, `r_rq_wait`; `g_aged[0..7]` | registers and logic: aged-head compares against `age_thresh` | always generated | Yes | `:1331-1354` |
| Event registers: pool age `r_ev_wpop`, `r_ev_rpop`, `r_ev_wthr`, `r_ev_rthr`, `r_ev_wh2`, `r_ev_rh2`; queue depth `r_ev_wqd`, `r_ev_rqd`, `r_ev_wpd`, `r_ev_rpd`, `r_ev_wpush`, `r_ev_rpush` | streaming registers (reload every cycle) and the decode of `age_evt_o` | always written; kept only where `age_evt_o` is read | Only with `GABBRO_PERF_CNT` = 1 (`gabbro_core.sv:1631-1639`); at the default 0 nothing reads `w_age_evt` (`gabbro_core.sv:1643-1644`), so synthesis can remove them | `:1356-1433` |
| `g_bad_cam_lookup` | elaboration check | `CAM_LOOKUP != 0` | No (cannot fire) | `:315-317` |
| AW and AR admission holds | registers | always | Yes | `:480-592`, `:934-1025` |
| Write slots, read slots | register arrays | always | Yes | `:370-389`, `:909-920` |
| Fill-order FIFO | circular register array | always | Yes | `:447-466` |
| Write-beat BRAM `r_mem`, strobes `r_strb` | memory | always | Yes | `:391-397`, `:894-907` |
| Drain fetch engine and 2-deep skid | registers | always | Yes | `:644-679`, `:731-754` |
| B release queue | register array | always | Yes | `:408-432`, `:872-892`, `:1601-1612` |
| Write and read merge search | logic | `MERGE_EN` | Folds to 0 | `:491-553`, `:963-989` |
| Merge counters `stat_wr_merge_o`, `stat_rd_merge_o` | registers | always | Built, never increment | `:991-1000` |
| Head-record formation and output registers | logic and registers | always | Yes | `:1435-1582` |
| Pick-candidate resolution | logic | always | Feeds only the merge search, so inert | `:1552-1591` |

: Table 7.4: Everything inside gabbro's `mc_bank_fifo_store`

### `gaxi_age_fifo_sync` (16 instances)

`gaxi_age_fifo_sync` (`rtl/amba/gaxi/gaxi_age_fifo_sync.sv`) is one (direction, bank) FIFO of `{same-row-as-previous, slot}` entries, each with an age beside it (`gaxi_age_fifo_sync.sv:24-70`). The store gives the age at the push (`wr_data_age`); every valid entry's age steps toward 0 on `age_dec` and stops at 0, and each entry carries an age-0 flag flop set from the next age value (`:290-320`). An entry written at the same edge as `age_dec` is stored as given: the writer holds the same-edge term (`:305-310`). The read side is a mux on the entry arrays: the head's record and its age-0 flag `rd_age_thresh`, and the `PEEK` = 2 entries behind it with their flags `pk_age_thresh[k]` (`:287`, `:322-323`, `:326-349`). gabbro's store connects `rd_age_thresh` and `pk_age_thresh` as its head and peek age-0 flags (`mc_bank_fifo_store.sv:1164-1167`, `:1188-1191`) and leaves `count`, `youngest` and `rd_data_age` unconnected (`:1159-1160`, `:1163`, `:1183-1184`, `:1187`). The FIFO's `youngest` output is the age of the last entry pushed, read through one mux off a last-pushed-slot register `r_young_id` (`gaxi_age_fifo_sync.sv:351-363`); unconnected here, it is pruned by synthesis. The FIFO is a leaf.

## How the store works in gabbro

### Admission holds

Each direction takes its push into a one-entry hold register first and admits it from there a cycle later. That keeps the intake's meta-FIFO read pointer out of the cone that reaches every bank queue's flags (`mc_bank_fifo_store.sv:97-109`).

- **AW hold** `r_awh_*` (bank, row, column, id, last; `:482-488`, `:565-583`). `aw_push_ready_o` is high when the hold is empty or leaves this cycle (`:559`).
- **AR hold** `r_arh_*` (bank, row, column, ticket, id; `:937-942`, `:1007-1025`). With `AR_DIRECT = 1` an AR that arrives with the hold empty and can be placed at once goes into its bank queue in the push cycle; only an AR that cannot be placed waits in the hold (`:944-959`, `:1015`).

### Write slots, fill order and the write-beat RAM

A write is placed in the lowest free write slot (`:434-445`). Its tags (bank, row, column, id, last, B-queue position) are written once into reset-free arrays so they can map to RAM; valid, fill-done and beat count are reset flops (`:711-729`, `:788-800`).

Write data arrives in AW order, so the **fill-order FIFO** `r_fo` (16 entries, circular) names the slot the next W beat belongs to. `wd_ready_o` is high whenever that FIFO is non-empty (`:447-466`, `:563`, `:810-820`). Each beat goes into **`r_mem`**, one `DW`-bit word per (slot, beat), `ram_style = "block"`: 16 words of 256 bits in gabbro (one beat per slot). The strobes are a separate array `r_strb` beside the data RAM, 16 words of 32 bits (`:391-397`, `:894-907`). The slot's fill-done bit is set by its last beat, which in gabbro is its only beat (`:830-839`).

### Commit, drain and the write-data stream

A commit names the head of its bank queue; the store pops the queue whose live head equals the committed slot (`:682-699`). The slot goes into **`u_wr_drain_q`** in commit order. `wr_commit_ready_o` is that FIFO's ready AND a registered room flag `r_dq_room`, which keeps a compare out of the commit-to-pop path (`:600-642`). `wr_commit_ready_now_o` is the same signal (`:613-614`).

A fetch engine reads the drain queue's head slot from `r_mem` one beat ahead of the output; a 2-deep skid with a credit count holds the beats and their tags, so the stream runs at one beat per cycle across slot boundaries (`:644-679`, `:731-754`, `:847-862`). The slot is freed at its last fetch, not at its last drain beat (`:864-871`). The DFI plane takes the stream on `wr_cm_rd_*` (`gabbro_core.sv:807-811`, `:1457-1459`).

### B release queue

Every write that owes a B takes one entry in a 64-entry release queue at admission: only the last sub-command of a host burst takes one (`:1603-1609`). The drain's host-burst-last beat marks the entry done, and Bs leave from the head, one per cycle, only while the head is done and the intake's B FIFO takes it (`:872-892`, `:1601`, `:1610-1612`). All Bs therefore leave in AW order, whatever order the pick commits in (`:408-419`). The drain never waits for the B side (`:656-657`).

### Read slots and issue

A read is placed in the lowest free read slot, with its ring ticket (`:922-932`, `:1038-1049`). An issue pops the bank queue whose live head is the issued slot, frees the slot, and forwards the slot's ticket to the ring: `rd_iss_valid_o = rd_issue_valid_i && rd_iss_ready_i`, `rd_iss_ticket_o = r_rd_ticket[rd_issue_slot_i]` (`:1002-1005`, `:1027-1035`, `:1064`). `rd_issue_ready_o` is the ring's issue-queue room, passed straight through (`:1003`).

### Per-bank queue bookkeeping and the same-row bit

Beside each queue the store keeps a registered occupancy and the row of the last pushed entry (`:468-475`, `:918-920`). A pushed entry's same-row-as-previous bit is "the queue is not empty and the new row equals the tail row" (`:706`, `:1036`). That stored bit is the record's `behind_same_row` when read one position behind the head, so there is no row-compare matrix anywhere (`:27-34`). The only 15-bit row compares per cycle are the two tail-row compares at the pushes and the head-against-open-row compare of each head record.

### The pool age (`HAS_AGE = 1`): held in, and read from, the bank FIFOs

**The rule.** An entry is pushed at the pool's youngest age, across ALL 16 bank queues, both directions, plus one; at the youngest age itself when a retirement (a write commit or a read issue) is seen at the same edge; at 0 into an empty pool. Every age steps toward 0 on each retirement and saturates there, so age 0 marks the pool's oldest entries, and several can sit at 0 together (`mc_bank_fifo_store.sv:1084-1110`; the `SCHED_POLICY.age_thresh` description at `perf-efficient-ip/gabbro-ddr3-lpddr3/regs/gabbro_csr.rdl:513`).

**Where the age lives.** In the bank FIFOs. Each of the 16 `gaxi_age_fifo_sync` queues keeps an age beside every entry: the store gives it at the push (`wr_data_age`), the FIFO steps every valid entry's age toward 0 on `age_dec` and stops it at 0, and the FIFO reports whether its head (`rd_age_thresh`) and each of the two entries behind it (`pk_age_thresh[k]`) are at age 0 (`:1143-1193`; section "`gaxi_age_fifo_sync` (16 instances)" above). The store keeps no copy of the ages.

**The pushed age: one youngest register** (`:1112-1132`). `r_young`, 5 bits, once per store, holds the pool's youngest age. A push loads it with the pushed age, since the pushed entry is the youngest; otherwise each retirement steps it toward 0, saturating, as every entry steps (`:1128-1132`). The pushed age `w_new_age` is 0 into an empty pool, `r_young` when a retirement is seen at the same edge, `r_young` held at the 31 clamp, else `r_young` + 1 (`:1122-1127`). There is no compare tree: an AW and an AR accepted in the same cycle both take the same age and tie.

**The retirement strobe comes off a register** (`:1114-1121`). `age_dec` is one strobe per commit or issue, to all 16 FIFOs, and it is the flop `r_age_dec`: the commit or issue of cycle N raises `age_dec` in cycle N + 1. The pop is not delayed; the queue whose head retires pops on the fire of cycle N (`:695-696`, `:1031-1032`, `:1253-1254`). So the retirement and the pop are two signals: the pop takes the head at once, and every valid age, `r_young` and the pushed-age choice see the retirement one cycle later. The store's comment gives the reason as a timing miss measured on granite's 100 MHz board build with the strobe taken in the same cycle (`:1096-1101`); that number is granite's and has not been reproduced on gabbro.

**Where `r_young` and the youngest live age differ.** When the youngest entry retires while older entries remain, `r_young` stays above the youngest live age until retirements bring it down or the pool empties. An entry pushed in that window lands higher than youngest + 1. The order is kept: a new entry is still younger than every live one, so age 0 still means the oldest, and ties at 0 still round-robin (`:1103-1109`).

**The aged head** (`:1331-1354`). A per-queue 8-bit saturating counter counts the cycles the head has sat at age 0, and clears on a pop or when the head is not at 0 (`:1344-1347`). With `SCHED_POLICY.age_thresh` non-zero, the head is aged once the count reaches `age_thresh` - 1; 0 turns the aged flag off (`w_aged_en`, `:1335`, `:1352-1353`). At gabbro's reset value 4 a head is aged after three cycles at age 0. The record carries `age_exceed` = aged AND at age 0 (Table 7.6).

**What the pick does with it.** BANK_PICK keeps the aged members of the selected class set when it has any and round-robins among them: the age is the tie-break inside a class, nothing more. gabbro builds the pick with `LANE_AGED = 0` and `PRE_COURTESY_AGED = 0` (`gabbro_core.sv:106-111`, `:1175-1176`), so the row lane and the precharge courtesy ignore it ([Chapter 8](../ch05_scheduler/01_scheduler_plane.md)). `gabbro_top_geared` does not expose those two parameters; they stay at gabbro_core's defaults in every build through the top.

### Figure 7.1: The gabbro store's pool age as built

![The gabbro store's pool age as built](../assets/graphviz/02_gabbro_store_age.png)

**Source:** [02_gabbro_store_age.dot](../assets/graphviz/02_gabbro_store_age.dot)

The figure reads in three columns. The left column is the write side and the right column is the read side; each is built once per bank, eight times: the `gaxi_age_fifo_sync` FIFO holding each entry's age, the age-0 flags that come out of it for the head and the second record, and the aged-head counter. The middle column is built once per store and is shared by all sixteen queues: the retirement strobe register, the youngest register and the pushed age. The two sides meet at the head-record registers, which carry the write and read records to the scheduler.

**Measured.** Not yet measured on gabbro. The pool age was ported to gabbro on 2026-12-26 and the documented tree has no gabbro simulation result, board result, area figure or timing figure for it. Three things follow from that and are stated here so they are not assumed:

- The reset value `SCHED_POLICY.age_thresh` = 4 is the value granite's suite chose. The numbers quoted in the field's description (`gabbro_csr.rdl:513`) were measured on granite's DDR2 suite, not on gabbro.
- The registered retirement strobe was chosen for granite's 100 MHz timing on the Nexys A7 board. Whether the same-cycle form would close on gabbro's Genesys2 build is not known; gabbro builds the registered form because the shared store has only that form.
- How often the age rule decides (retirements at age 0, with no head flagged, or passed over) can be read from gabbro's own registers once a `GABBRO_PERF_CNT` build is run: the store exports the events on `age_evt_o` (`mc_bank_fifo_store.sv:1356-1433`; `gabbro_core.sv:817`) and `mc_age_perf_counters` counts them into the `PERF_AGE_*` and `PERF_QDEPTH_*` registers ([Chapter 13](../ch07_observability/01_perf_counters.md)). No such run exists yet.

### The age and queue-depth events (`age_evt_o`)

The store registers, every cycle, what the performance counters need and decodes one `mc_age_evt_t` from those registers (`mc_bank_fifo_store.sv:1356-1433`; type at `common-ip/rtl/includes/mc_common_pkg.sv:400-414`). Nothing inside the store reads them.

| Field | Width | Meaning | Source in the store |
|---|---|---|---|
| `ret` | 1 | A retirement: some bank queue popped last cycle | `:1420` |
| `ret_at0` | 1 | The popped head's age-0 flag was up | `:1421` |
| `heads0` | 6 | Queue heads at age 0, both directions (0..16 in gabbro) | `:1430-1432` |
| `h2_any0` | 1 | At least one second record at age 0 | `:1386-1387`, `:1422` |
| `ret_h2_at0` | 1 | The popped queue's second record was at age 0 too | `:1423` |
| `wq_depth`, `rq_depth` | 6 each | Entries in the deepest write / read bank queue | `:1376-1383`, `:1424-1425` |
| `wq_push`, `rq_push` | 1 each | A write / read record entered a bank queue | `:1409-1410`, `:1426`, `:1428` |
| `wq_push_depth`, `rq_push_depth` | 6 each | How many entries that queue already held | `:1407-1408`, `:1427`, `:1429` |

: Table 7.5: `mc_age_evt_t` as `mc_bank_fifo_store` drives it

Every field is one register behind the store's own cycle. The pool-age fields are forced to 0 at `HAS_AGE` 0; the queue-depth fields come from the occupancy counts `r_wq_cnt` / `r_rq_cnt` and are live with or without the age column (`:1370-1374`, `:1405-1416`). Chapter 13 describes the counters.

### Built but inert in gabbro

- **Combining.** With `MERGE_EN = 0` every merge match term is 0 (`:516-517`, `:976`), so no write merges, `ar_merge_o` is 0, and the merge counters hold 0 (`:988-1000`). The pick-candidate inputs `wr_commit_cand_i`, `rd_issue_cand_i`, `cand_bank_i`, `cand_second_i` feed only the merge searches (`:553`, `:977`), so in gabbro they change nothing. The two counters still reach the CSR block as `STORE_STATS_MERGE` and `STORE_STATS_RD_MERGE`, which therefore read 0 (`gabbro_core.sv:815-816`; `gabbro_top_geared.sv:540-541`, `:823-824`).
- **Snarf.** `snarf_hit_o` and `snarf_rd_*` are tied to 0, and the snarf probe inputs are unused (`:1596-1599`, `:1621-1624`).

## The head-record contract

The store presents four registered arrays of `mc_head_rec_t`, one element per bank: `wr_head_o`, `wr_head2_o`, `rd_head_o`, `rd_head2_o` (`mc_bank_fifo_store.sv:278-282`, `:1567-1582`). The type is defined in `common-ip/rtl/includes/mc_common_pkg.sv:142-184` and is 17 bits wide (`MC_HEAD_SLOT_W = 8`, `:140`). The record's index is its bank; it carries no bank, row, column or id (`mc_common_pkg.sv:131-133`, `:144-147`).

| Field | Width | Meaning (`mc_common_pkg.sv`) | How gabbro's store sets it |
|---|---|---|---|
| `vld` | 1 | A schedulable entry exists (`:143`) | Write head: the queue has a head and its data has landed (`r_wr_fdone`). Read head: the queue has a head (`mc_bank_fifo_store.sv:1491`, `:1525`). Write head2 / read head2: the same for the entry one behind (`:1498`, `:1532`) |
| `slot` | 8 | Commit / issue handle (`:148`) | The queue entry's slot number, 0..15 (`:1492`, `:1499`, `:1526`, `:1533`) |
| `behind_empty` | 1 | No younger schedulable entry of this bank behind this one (`:149`) | Head: the next position is absent or, for writes, not yet filled (`:1493`, `:1527`); head2: the same one position further (`:1500`, `:1534`) |
| `behind_same_row` | 1 | A younger entry of this bank with the same row exists, schedulable or pending (`:150-156`) | The stored same-row bit of the next position, filled or not (`:1494`, `:1501`, `:1528`, `:1535`) |
| `age_exceed` | 1 | The backend's aging flag (`:157`) | The head (head2: the first peek) is at age 0 AND the queue's head is aged: `r_*q_wait >= age_thresh - 1` with `age_thresh` non-zero (`:1495`, `:1502`, `:1529`, `:1536`; section "The pool age") |
| `hit` | 1 | Row hit against the scheduler's registered row image when the record was formed (`:158-166`) | Head: `bank_row_active_i[b]` and the head's row equals `bank_open_row_i[b]` (`:1496`, `:1530`). Head2: the stored same-row bit, because head2 is read only in the cycle after the head fired a column to that row (`:1503`, `:1537`, `:36-48`) |
| `gated`, `more`, `more2`, `gsoon` | 4 | Extension bits of other storage backends (`:167-183`) | Always 0 in this store (records start at `'0` and these are never set, `:1490-1504`, `:1524-1546`) |

: Table 7.6: `mc_head_rec_t` fields and how `mc_bank_fifo_store` fills them

The row image `bank_row_active_i` / `bank_open_row_i` comes from the scheduler's bank timers, rank 0 (`gabbro_core.sv:797-798`). Three details matter to the pick:

- A write record is masked in the very cycle a merge into it is admitted (`mc_bank_fifo_store.sv:1473-1491`). Inert with `MERGE_EN = 0`.
- With `HEAD_BYPASS = 1`, a read placed into an empty bank queue becomes that bank's read head in the same cycle, registered at the edge the queue takes it: `vld = 1`, `behind_empty = 1`, `hit` from the incoming row (`:1539-1546`). That bypassed record has `age_exceed = 0` for its first cycle whatever its age: the record is rebuilt from `'0` (`:1541`).
- Head2's `age_exceed` uses the queue's one wait counter, which counts the head's time at age 0 (`:1502`, `:1536`): a second record is flagged aged only while the head in front of it is aged too.

The records carry no row or column. The pick reads the command payload by slot from `wr_sch_row_o`, `wr_sch_col_o`, `rd_sch_row_o`, `rd_sch_col_o`, which are the slot tag arrays laid out flat, no mux (`:283-288`, `:1448-1456`): 16 x 15 row bits and 16 x 10 column bits per direction.

## Admission and backpressure rules

| Event | Condition (all must hold) | Lines |
|---|---|---|
| AW taken into the hold (`aw_push_ready_o`) | hold empty, or the held AW is admitted (or merged) this cycle | `mc_bank_fifo_store.sv:559-560` |
| Held AW admitted | a free write slot; its bank queue holds fewer than `QD` = 16; the queue is ready; the mixed cap passes; the B queue is not full; no merge applies | `:556-558` |
| Mixed cap, writes | `BANK_CAP_MIXED` = 6: while any read slot is live, the write's bank queue holds fewer than 6 | `:1072-1081` |
| W beat accepted (`wd_ready_o`) | the fill-order FIFO is non-empty (an admitted write still owes beats) | `:563` |
| AR accepted (`ar_push_ready_o`) | the AR hold is empty or placed this cycle, AND the return ring can allocate (`rt_alloc_ready_i`) | `:960-962` |
| AR placed | a free read slot; its bank queue holds fewer than 16; the queue is ready; the mixed cap passes | `:950-959` |
| Mixed cap, reads | while any write slot is live, the read's bank queue holds fewer than 6 | `:1082` |
| Commit accepted (`wr_commit_ready_o`) | `u_wr_drain_q` ready and `r_dq_room` | `:610-614` |
| Issue accepted (`rd_issue_ready_o`) | the ring's issue queue has room | `:1003` |
| B released (`wr_done_valid_o`) | the B queue head is done; leaves when the intake is ready | `:1610-1612` |

: Table 7.7: When `u_fifo_store` accepts and releases

A write blocked at admission holds the AW hold, so `aw_push_ready_o` drops and back-pressure reaches the host through the AW meta FIFO and skid. W is not accepted ahead of its AW's admission, so W waits in the 2-deep W skid. A read blocked at placement holds the AR hold the same way. There is no cap per bank below the pool depth: `BANK_FIFO_DEPTH = 0`.

The pool is 16 slots per direction, and with `BANK_FIFO_DEPTH = 0` one bank queue may hold all 16. Whether 16 is the depth gabbro's traffic needs, per direction, is the question the queue-depth counters exist to answer (`PERF_QDEPTH_WR_MAX`, `PERF_QDEPTH_RD_MAX` and the over-threshold counters, chapter 13); it has not been measured on gabbro.

## A write through the store

1. The write intake presents a sub-command on `aw_push_*`; the store takes it into the AW hold (`:573-579`).
2. Next cycle (at the earliest) the hold is admitted: the lowest free slot takes its tags, the slot is pushed with its same-row bit and the pool's pushed age onto its bank's write queue, appended to the fill-order FIFO, and, if it is a host burst's last sub-command, given a B-queue entry (`:719-727`, `:790-800`, `:816-820`, `:876-879`, `:890-892`, `:1154-1157`).
3. The W beat lands in `r_mem` at the slot; it sets fill-done and pops the fill-order FIFO (`:815`, `:830-839`, `:894-907`).
4. Once the slot is the head of its queue and filled, the next edge registers a valid write record for its bank (`:1491`, `:1575`).
5. The pick commits the slot: the queue pops, the slot enters the drain queue, and one cycle later `age_dec` steps every age in the pool (`:610-642`, `:695-696`, `:1117-1121`).
6. The fetch engine reads the slot's beat into the skid and frees the slot at its last fetch; the DFI plane drains it (`:668-679`, `:864-871`).
7. The host-burst-last beat marks the B entry done; the B leaves in AW order (`:880-883`, `:1610-1612`).

## A read through the store

1. The read intake presents `ar_push_*`; the store accepts it in the same handshake as the ring's ticket allocation (`:960-962`; `common-ip/rtl/macro/mc_axi4_plane.sv:666`).
2. With `AR_DIRECT`, if the AR hold is empty and the read can be placed, it takes the lowest free read slot and its bank queue, with the pool's pushed age, in that cycle; otherwise it waits in the hold (`:958`, `:1015-1023`, `:1041-1049`, `:1178-1181`).
3. With `HEAD_BYPASS`, into an empty bank queue it is that bank's read record at the next edge; otherwise the record appears when it reaches the head (`:1524-1546`).
4. The pick issues the slot: the queue pops, the slot frees, the ticket goes to the ring's issue queue, and one cycle later `age_dec` steps every age (`:1002-1005`, `:1031-1032`, `:1064`, `:1117-1121`).
5. The DFI data returns to the ring, which drains it in AR order through the read intake to R (chapter 6, `u_rd_ring`).

## Registered and combinational outputs

| Output | Registered or combinational | Lines |
|---|---|---|
| `wr_head_o`, `wr_head2_o`, `rd_head_o`, `rd_head2_o` | Registered | `:1567-1582` |
| `wr_sch_row_o`, `wr_sch_col_o`, `rd_sch_row_o`, `rd_sch_col_o` | Register arrays, wired out | `:1448-1456` |
| `aw_push_ready_o` | Combinational from registers only (no `aw_push_valid_i` term) | `:556-559` |
| `wd_ready_o` | From a register (fill-order count) | `:463`, `:563` |
| `ar_push_ready_o`, `rd_cam_ins_ready_o` | Combinational from registers, ANDed with `rt_alloc_ready_i` for `ar_push_ready_o` | `:950-961` |
| `wr_commit_ready_o`, `wr_commit_ready_now_o` | FIFO flag AND a register | `:610-614` |
| `rd_issue_ready_o` | Combinational pass of `rd_iss_ready_i` | `:1003` |
| `rd_iss_valid_o`, `rd_iss_ticket_o` | Combinational from the scheduler's issue and a slot-indexed read | `:1004-1005` |
| `wr_cm_rd_valid_o`, `_data_o`, `_strb_o`, `_last_o` | From the skid registers | `:651-665` |
| `wr_done_valid_o`, `wr_done_id_o` | From the B queue registers | `:1610-1611` |
| `ar_merge_o`, `ar_merge_ticket_o` | Combinational from `ar_push_*`; 0 in gabbro | `:988-989` |
| `stat_wr_merge_o`, `stat_rd_merge_o` | Registered counters; 0 in gabbro | `:992-1000` |
| `age_evt_o` | Decoded from the event registers (Table 7.5), one cycle late; feeds only `mc_age_perf_counters` | `:307-312`, `:1419-1433`; `gabbro_core.sv:817` |
| `snarf_hit_o`, `snarf_rd_*` | Constant 0 | `:1596-1599` |
| `busy_o` | Combinational OR of state; left open by gabbro | `:1614-1619`; `gabbro_core.sv:812` |

: Table 7.8: `u_fifo_store` outputs

## Ports between the store and the scheduler

| Group | Direction | Signals (`gabbro_core.sv:785-806`) | Notes |
|---|---|---|---|
| Head records | store to scheduler | `wr_head_o`, `wr_head2_o`, `rd_head_o`, `rd_head2_o` | Table 7.6 |
| Slot payload | store to scheduler | `wr_sch_row_o`, `wr_sch_col_o`, `rd_sch_row_o`, `rd_sch_col_o` | Row and column by slot |
| Write commit | scheduler to store | `wr_commit_valid_i`, `wr_commit_slot_i`; back `wr_commit_ready_o`, `wr_commit_ready_now_o` | Names a bank queue head |
| Read issue | scheduler to store | `rd_issue_valid_i`, `rd_issue_slot_i`; back `rd_issue_ready_o` | Names a bank queue head |
| Column candidate | scheduler to store | `wr_commit_cand_i`, `rd_issue_cand_i`, `cand_bank_i`, `cand_second_i` | Merge exclusion only; inert in gabbro |
| Row image | scheduler to store | `bank_row_active_i`, `bank_open_row_i` | Rank 0 of the bank timers |
| Age CSR | CSR to store | `sched_age_thresh_i` (`SCHED_POLICY.age_thresh`, `gabbro_top_geared.sv:726`) | Aged-head threshold, reset 4; 0 turns the aged flag off |

: Table 7.9: Signal groups between `u_fifo_store` and `u_sched_plane`

The per-entry N-wide vectors of the other pick core (`w_wr_sch_v`, `w_wr_sch_older` and the rest) do not exist on this backend; gabbro_core drives them to 0 and the scheduler's `BANK_PICK` branch sinks them (`gabbro_core.sv:819-833`). The write-data stream to the DFI plane is in Table 7.8 (`wr_cm_rd_*`).

The store's head records have two more readers in gabbro_core, outside the scheduler: the refresh controller's demand term ORs every bank's `wr_head.vld` and `rd_head.vld` (`gabbro_core.sv:1096-1101`; chapter 10), and the commit and issue handshakes feed the restart quiesce counters `r_wr_infl` and `r_rd_infl` (`gabbro_core.sv:1007-1010`; chapter 5).

## CSR fields that reach the store

| CSR field | Offset | Reset | Reaches | Effect |
|---|---|---|---|---|
| `SCHED_POLICY.age_thresh[23:16]` | 0x068 | 4 | `sched_age_thresh_i` (`gabbro_top_geared.sv:726`; `gabbro_core.sv:785`) | Enable (non-zero) and bound of the aged head: aged after `age_thresh` - 1 cycles at age 0 (`mc_bank_fifo_store.sv:1335`, `:1352-1353`). Inert at `HAS_AGE` 0 |
| `STORE_STATS_MERGE`, `STORE_STATS_RD_MERGE` | 0x18C, 0x190 | 0 | from `stat_wr_merge_o`, `stat_rd_merge_o` (`gabbro_top_geared.sv:540-541`) | Read-only combine counters; constant 0 at `STORE_MERGE_EN` 0 |
| `PERF_QDEPTH_CFG.wr_thresh`, `.rd_thresh` | 0x374 | 8, 8 | `mc_age_perf_counters`, not the store (`gabbro_top_geared.sv:819-820`; `gabbro_core.sv:1635-1636`) | The queue depths under test; the store only exports the events |

: Table 7.10: CSR fields and the store

Reset values and positions are from `gabbro_csr.rdl:513` and `:517` (`age_thresh`, `SCHED_POLICY`), `:603`, `:610` (the merge counters) and `:914-916` (`PERF_QDEPTH_CFG`). Chapter 15 owns the registers.

## Alternative: `STORE_BACKEND = 0`

The flat pool. `u_entry_store` (`mc_xddr2_entry_store`) allocates descriptors in FIFO order and presents N-wide schedulable vectors and an N x N insert-age matrix; `u_wr_heads` and `u_rd_heads` (`mc_bank_head_records`) find each bank's oldest and second-oldest entry from them and register the same `mc_head_rec_t` records (`gabbro_core.sv:834-977`; `common-ip/rtl/fub/mc_xddr2_entry_store.sv:7-35`; `common-ip/rtl/fub/mc_bank_head_records.sv:8-26`). The "xddr2" in the entry store's name is historical; nothing in it is DDR2-specific (`gabbro_core.sv:86-87`).

- **`u_entry_store` parameters:** `NUM_ENTRIES` = 16, `AXI_ID_WIDTH = IW`, `AXI_DATA_WIDTH = DW`, `NUM_RANKS` = 1, `NUM_BANKS` = 8, `ROW_WIDTH` = 15, `COL_WIDTH` = 10, `AXI_BEATS_PER_BURST = BURST_WORDS` = 1, `RD_RET_DEPTH` = 32, `WR_DATA_BUF_WORDS` = 16 (`gabbro_core.sv:845-856`). Children: `u_wr_drain_q` (`gaxi_fifo_sync`, `mc_xddr2_entry_store.sv:353`) and a block-RAM beat array (`:211`). It has no AW/AR hold, no per-bank queues and no B release queue: it releases a B at the drain's host-burst-last beat, in commit order, and holds that beat until the intake takes the B (`mc_xddr2_entry_store.sv:383`, `:718-731`).
- **Age on this backend is a different mechanism.** The entry store stamps each entry from a 16-bit counter and raises `age_exceed` when an entry's relative age reaches `age_thresh` x 16 (`mc_xddr2_entry_store.sv:178`, `:185`, `:640-643`). The pool age of this chapter, `HAS_AGE`, the `PERF_AGE_*` counters and the queue-depth counters belong to the FIFO store only: on backend 0 gabbro_core ties `w_age_evt` to 0 (`gabbro_core.sv:835`).
- **`u_wr_heads`, `u_rd_heads` parameters:** `NUM_ENTRIES` = 16, `NUM_BANKS` = 8, `ROW_WIDTH` = 15; every other parameter at its default, so each builds the `g_flat` form (`gabbro_core.sv:935-977`; `mc_bank_head_records.sv:128-188`, `:1110`). The read side ties `sch_pend_i` to 0 (`gabbro_core.sv:967`). The `lu_o`, `cnt_o`, `iss_oh_o` outputs are left open (`gabbro_core.sv:952-954`, `:974-976`).
- **Tie-offs:** no combiner, so `rt_alloc_merge`, `rt_alloc_src` and both merge counters are 0 (`gabbro_core.sv:836-841`). The candidate coordinates from the scheduler are not connected.
- **Checks:** gabbro_core has no `SCHED_CORE` check on this branch. `mc_bank_head_records` has elaboration checks for its optional forms; none can fire at the defaults gabbro uses (`mc_bank_head_records.sv:324-349`).

No gabbro test, rig or build selects backend 0: neither the Genesys2 rig nor the two DV testbench tops under `perf-efficient-ip/gabbro-ddr3-lpddr3/dv/tb/` set `STORE_BACKEND`.

## Open questions and stale comments

1. **`mc_bank_fifo_store` header describes an older age form.** `common-ip/rtl/fub/mc_bank_fifo_store.sv:57-72` says the pushed age is "one above the largest `youngest` across the queues" and that `SCHED_POLICY.age_thresh` "is the enable (non-zero) and its magnitude is not read". The body uses the single register `r_young`, not the FIFOs' `youngest` outputs (`:1112-1132`; `youngest` is unconnected at `:1160`, `:1184`), and the magnitude is read as the aged-head bound (`:1320-1354`). The body's own comment block (`:1084-1110`) is correct; the header is stale.
2. **`age_evt_o` port comment.** `mc_bank_fifo_store.sv:308-312` says the events are "'0 at HAS_AGE 0". The pool-age fields are, but the queue-depth fields added on 2026-12-26 are driven from `r_wq_cnt` / `r_rq_cnt` with no `HAS_AGE` term (`:1370-1374`, `:1405-1410`, `:1424-1429`). The comment predates the queue-depth fields.
3. **`gaxi_age_fifo_sync` header disagrees with itself on `youngest`.** `rtl/amba/gaxi/gaxi_age_fifo_sync.sv:30-31` calls it "the largest age_cnt among the valid entries"; the feature list and the code make it the age of the last entry pushed (`:67-71`, `:351-363`). No effect in gabbro, where the output is unconnected.
4. **`mc_head_rec_t` comment says the record has no hit flag.** `common-ip/rtl/includes/mc_common_pkg.sv:131-134` lists "any hit/miss flag" among what is deliberately not in the record; the struct carries `hit` (`:158-166`) and the pick reads it.
5. **The `age_thresh` description in gabbro's RDL quotes granite's measurements as if they were gabbro's.** `perf-efficient-ip/gabbro-ddr3-lpddr3/regs/gabbro_csr.rdl:513` gives "against 0 on the 285-cell char suite, bandwidth 0.999x and read latency mean 0.955x" and the 1 / 16 / 64 comparisons without saying they were taken on granite (DDR2). The same text says an entry is pushed at "the largest live age across ALL bank queues", which is the rule the single `r_young` register approximates, not what the RTL computes when the youngest entry has retired (`mc_bank_fifo_store.sv:1103-1109`).
6. **`r_young` under a push and a retirement on most edges is unmeasured on gabbro.** `r_young` is loaded on any push and stepped down only on a retirement with no push in the same cycle (`:1128-1132`: the push branch wins); on a retirement edge the pushed age is `r_young` itself (`:1124`), so the register then holds. It can only rise to the 31 clamp (`:1125`) if pushes outnumber the retirements they coincide with. This was reasoned from the code, not simulated on gabbro; how far `r_young` drifts above the youngest live age under gabbro's DDR3 traffic has no measurement.
7. **`age_dec` under `HAS_AGE` and the same-edge push.** The pushed-age mux reads the registered strobe `w_age_dec` (`:1124`), and the FIFO does not decrement an entry written at the same edge as `age_dec` (`gaxi_age_fifo_sync.sv:305-310`). Because the strobe is one cycle late, the "retirement at the same edge" an incoming entry sees is the retirement of the previous cycle. The store's comment states this (`:1096-1099`); it is recorded here because the CSR description (`gabbro_csr.rdl:513`, "unless a retirement lands at the same edge") reads as the same cycle.
8. **Head2 aged flag depends on the head's wait counter.** `:1502` and `:1536` AND the first peek's age-0 flag with the queue's one counter, which counts the head's cycles at age 0. After a pop the counter clears (`:1344`, `:1346`), so the new head, which may already have been at age 0 as head2, waits `age_thresh` - 1 cycles again before it is aged. Whether that restart is intended is not stated in the RTL.
9. **`WR_DATA_BUF_WORDS` and `GABBRO_ENTRY_STORE_DEPTH`.** `GABBRO_WR_DATA_BUF_WORDS` = 16 is passed and unused (`gabbro_core.sv:736`; `mc_bank_fifo_store.sv:157`), although `gabbro_pkg.sv:62-65` describes it as write-data staging to "re-derive at gabbro board bring-up". `GABBRO_ENTRY_STORE_DEPTH` = 8 (`gabbro_pkg.sv:60`) is read by nothing in gabbro_core or `gabbro_top_geared`.
10. **Store depth is carried, not derived.** `GABBRO_SEAM_N` = 16 is granite's value, measured on DDR2 (`gabbro_pkg.sv:55-59`). No gabbro measurement of the queue depth actually used exists; the queue-depth counters were added to obtain one.
11. **Citations into the unchanged middle of the store.** Lines `:700-900` of `mc_bank_fifo_store.sv` (slot bookkeeping, fill order, drain, B queue) were read for this chapter in part; the line ranges cited there are the granite book's, which was written against the same file contents.
