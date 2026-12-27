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

# The store: `mc_bank_fifo_store` and the alternative backends

The store sits between the AXI4 plane and the scheduler. It holds every write descriptor and its data from AW admission until the data has gone to the DFI plane, and every read descriptor from AR admission until its column issues. It presents the scheduler with one registered head record per (direction, bank) and the second record behind it. This section names everything inside granite's store and the value granite gives each setting. Paths follow the conventions of the AXI4 plane section; `granite_core.sv` is `perf-efficient-ip/granite-ddr2-lpddr2/rtl/top/granite_core.sv`; every file is read at commit acdf31cdd with the memory-controllers MC-058 change set applied (the documented tree, [Document information](../ch00_front_matter/00_document_info.md)).

The common MAS owns the store internals: [ch03, section "`mc_bank_fifo_store`"](../../../common-ip/docs/common_mas/ch03_storage_plane/01_mc_storage_plane.md) and its subsection "`mc_bank_queue`", the sections "`mc_xddr2_entry_store`" and "`mc_bank_head_records`" of the same chapter, and [ch01, section 1.3.1 `mc_head_rec_t`](../../../common-ip/docs/common_mas/ch01_package/01_mc_common_pkg.md).

## Which store granite builds

`granite_core` selects the store with `STORE_BACKEND` in one generate block (`granite_core.sv:634-1011`).

| `STORE_BACKEND` | Generate branch | Instances | Pick core it needs | Use |
|---|---|---|---|---|
| 1 (default) | `g_fifo_store` | `u_fifo_store` (`mc_bank_fifo_store`) | `BANK_PICK` (`$error` otherwise) | The product build: every granite build unless overridden (`granite_core.sv:61`, `:750-866`) |
| 0 | `g_entry_store` | `u_entry_store` (`mc_xddr2_entry_store`), `u_wr_heads` and `u_rd_heads` (`mc_bank_head_records`) | not checked | A/B comparison against the flat pool with the N x N age matrix (`granite_core.sv:56-57`, `:867-1010`) |
| 2 | `g_dir_store` | `u_dir_store` (`mc_dir_fifo_store`) | `BANK_PICK` with `GATED_ROW` | aplite budget-store experiments, memory-controllers MC-051 (`granite_core.sv:58-60`, `:634-749`) |

: Table 7.1: Store backends granite_core can build

Any value other than 0 and 2 builds the FIFO store: the branch condition is `STORE_BACKEND != 0` (`granite_core.sv:750`). `granite_top_geared` passes `STORE_BACKEND` through with default 1 (`granite_top_geared.sv:75`, `:543`), and the Nexys A7 rig overrides it only when `GRANITE_STORE_BACKEND` is defined (`granite_char_top.sv:546-547`).

## `u_fifo_store`: instance parameters

`mc_bank_fifo_store` is instantiated at `granite_core.sv:754-773`.

| Parameter | granite value | Source | Meaning |
|---|---|---|---|
| `NUM_ENTRIES` | `GRANITE_SEAM_N` = 16 | `granite_core.sv:755`, `:39`; `granite_pkg.sv:33` | Descriptor slots per direction; also the write-data buffer in bursts |
| `BANK_FIFO_DEPTH` | 0, so each queue is `NUM_ENTRIES` = 16 deep | `granite_core.sv:756`, `:81` | Per (direction, bank) queue depth; 0 = pool-only admission (`mc_bank_fifo_store.sv:321-322`) |
| `HEAD2_EN` | 1 | `granite_core.sv:757`, `:82` | Second record per bank is built |
| `BANK_CAP_MIXED` | 6 | `granite_core.sv:758`, `:96` | Per-bank cap while the other direction holds entries |
| `HAS_AGE` | 1 | `granite_core.sv:759`, `:97` | Pool age: oldest first across the 16 bank queues, read by the pick as its tie-break (memory-controllers MC-058, the Micro Architect 2026-12-25) |
| `MERGE_EN` | `STORE_MERGE_EN` = 0 (FPGA SKU); 1 under `GRANITE_RESEARCH_CFG` | `granite_core.sv:760`, `:111`; `granite_char_top.sv:591-593` | Write and read combining |
| `AXI_ID_WIDTH` / `AXI_DATA_WIDTH` | `IW` = 8 / `DW` | `granite_core.sv:761-762` | ID and data widths (`DW` in the AXI4 plane section, Table 6.1) |
| `NUM_RANKS` / `NUM_BANKS` / `ROW_WIDTH` / `COL_WIDTH` | 1 / 8 / 14 / 10 | `granite_core.sv:763-766` | Geometry |
| `AXI_BEATS_PER_BURST` | `BURST_WORDS` (4 default, 1 on the rig) | `granite_core.sv:767` | Beats per write slot |
| `RD_RET_DEPTH` | 32 (64 on the rig) | `granite_core.sv:768` | Ticket width `RTW = $clog2(RD_RET_DEPTH)` |
| `WR_DATA_BUF_WORDS` | `GRANITE_WR_DATA_BUF_WORDS` = 16 | `granite_core.sv:769`; `granite_pkg.sv:41` | Port compatibility only; unused (`mc_bank_fifo_store.sv:157`) |
| `HEAD_BYPASS` | `GRANITE_STORE_HEAD_BYPASS` = 1 | `granite_core.sv:770`; `granite_pkg.sv:88` | A read entering an empty bank queue is the head record a cycle sooner |
| `AR_DIRECT` | `GRANITE_STORE_AR_DIRECT` = 1 | `granite_core.sv:771`; `granite_pkg.sv:95` | An AR that can be placed at once skips the AR hold |
| `POP_REG` | `GRANITE_STORE_POP_REG` = 0 | `granite_core.sv:772`; `granite_pkg.sv:109` | Pops are live, not one cycle late from a register (1 measured at 100 MHz on the pool-age build, MC-058: same results, worse timing) |
| `CAM_LOOKUP` | `'0` (default, not passed) | `mc_bank_fifo_store.sv:188` | Must be 0 (`g_bad_cam_lookup`, `:315-317`) |

: Table 7.2: `u_fifo_store` parameters as granite sets them

The localparams that follow from those values (`mc_bank_fifo_store.sv:191-196`, `:319-339`, `:420-422`):

| Localparam | Expression | granite value |
|---|---|---|
| `PTRW` | `$clog2(NUM_ENTRIES)` | 4 |
| `RTW` | `$clog2(RD_RET_DEPTH)` | 5 (6 on the rig) |
| `BCW` | `$clog2(AXI_BEATS_PER_BURST)`, at least 1 | 2 (1 on the rig) |
| `DQ_DEPTH` | `NUM_ENTRIES` | 16 |
| `QD` | `NUM_ENTRIES` when `BANK_FIFO_DEPTH` is 0 | 16 |
| `FO_DEPTH` | `MERGE_EN ? 2 * NUM_ENTRIES : NUM_ENTRIES` | 16 |
| `QDW` | `PTRW + 1` (`{same-row-as-previous, slot}`) | 5 |
| `QPK` | `POP_REG ? 3 : 2` | 2 |
| `QDF` | physical queue depth | 16 |
| `BQ_DEPTH` | `4 * NUM_ENTRIES` | 64 |
| `AGEW` | `$clog2(2 * NUM_ENTRIES)` | 5 (ages 0..31) |

: Table 7.3: `u_fifo_store` derived sizes in granite

## Child hierarchy

`mc_bank_fifo_store` has two module types as children; the rest is logic in the module body. Paths are under `u_fifo_store`.

| Instance or block | Module / kind | Condition | Built by granite | Lines |
|---|---|---|---|---|
| `u_wr_drain_q` | `gaxi_fifo_sync` (`DATA_WIDTH = PTRW` = 4, `DEPTH = 16`) | always | Yes | `mc_bank_fifo_store.sv:632-642` |
| `g_q_age.g_q[0..7].u_wq`, `.u_rq` | `gaxi_age_fifo_sync` (`DATA_WIDTH = 5`, `AGE_WIDTH = 5`, `DEPTH = 16`, `PEEK = 2`): the write and read queue of each bank, each entry with its age | `HAS_AGE` | Yes, 16 FIFOs | `mc_bank_fifo_store.sv:1143-1193` |
| `g_q_fifo.g_q[0..7].u_wq`, `.u_rq` | `mc_bank_queue` | `!HAS_AGE` | No | `:1194-1239` |
| Pool age: the youngest register `r_young`, the pushed age `w_new_age`, the retirement strobe register `r_age_dec` | registers and logic | always (inert at `HAS_AGE` 0) | Yes | `:1084-1132` |
| `g_pop_live` / `g_pop_reg` | logic: the logical queue view | `POP_REG` | `g_pop_live` | `:1255-1319` |
| Wait counters `r_wq_wait`, `r_rq_wait`; `g_aged[0..7]` | registers and logic: aged-head compares against `age_thresh` | always generated | Yes | `:1331-1354` |
| Age-event registers `r_ev_wpop`, `r_ev_rpop`, `r_ev_wthr`, `r_ev_rthr`, `r_ev_wh2`, `r_ev_rh2` | streaming registers (reload every cycle) and the decode of `age_evt_o` | always written; kept only where `age_evt_o` is read | Only with `GRANITE_PERF_CNT` = 1 (the board build reads nothing from them, so they are removed) | `:1356-1433` |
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

: Table 7.4: Everything inside granite's `mc_bank_fifo_store`

### `gaxi_age_fifo_sync` (16 instances)

`gaxi_age_fifo_sync` (`rtl/amba/gaxi/gaxi_age_fifo_sync.sv`) is one
(direction, bank) FIFO of `{same-row-as-previous, slot}` entries, each with
an age beside it (`gaxi_age_fifo_sync.sv:8-60`). The store gives the age at
the push (`wr_data_age`); every valid entry's age steps toward 0 on
`age_dec` and stops at 0 (`:288-327`). The read side is a mux on the entry
arrays: the head's record and its age-0 flag `rd_age_thresh`, and the
`PEEK` = 2 entries behind it with their flags `pk_age_thresh[k]`
(`:190-210`, `:328-329`). granite connects `rd_age_thresh` and
`pk_age_thresh` as the store's head and peek age-0 flags
(`mc_bank_fifo_store.sv:1164-1167`, `:1188-1191`) and leaves `youngest` and
`rd_data_age` unconnected. The FIFO's `youngest` output is the age of the
last entry pushed, read through one mux off a last-pushed-slot register
`r_young_id` (`gaxi_age_fifo_sync.sv:350-363`; the Micro Architect,
2026-12-26, in place of a compare tree over the entries). Unconnected in
granite, it is pruned by synthesis. It is a leaf.

## How the store works in granite

### Admission holds

Each direction takes its push into a one-entry hold register first and admits it from there a cycle later. That keeps the intake's meta-FIFO read pointer out of the cone that reaches every bank queue's flags (granite TASK-003, `mc_bank_fifo_store.sv:97-109`).

- **AW hold** `r_awh_*` (bank, row, column, id, last; `:482-488`, `:565-583`). `aw_push_ready_o` is high when the hold is empty or leaves this cycle (`:559`).
- **AR hold** `r_arh_*` (bank, row, column, ticket, id; `:937-942`, `:1007-1025`). With `AR_DIRECT = 1` an AR that arrives with the hold empty and can be placed at once goes into its bank queue in the push cycle; only an AR that cannot be placed waits in the hold (`:944-959`, `:1015`).

### Write slots, fill order and the write-beat RAM

A write is placed in the lowest free write slot (`:434-445`). Its tags (bank, row, column, id, last, B-queue position) are written once into reset-free arrays so they can map to RAM; valid, fill-done and beat count are reset flops (`:711-729`, `:788-800`).

Write data arrives in AW order, so the **fill-order FIFO** `r_fo` (16 entries, circular) names the slot the next W beat belongs to. `wd_ready_o` is high whenever that FIFO is non-empty (`:447-466`, `:563`, `:810-820`). Each beat goes into **`r_mem`**, one `DW`-bit word per (slot, beat), `ram_style = "block"`: 64 words at the granite_core default and 16 on the rig. The strobes are a separate array `r_strb` beside the data RAM (`:391-397`, `:894-907`). The slot's fill-done bit is set by its last beat (`:830-839`).

### Commit, drain and the write-data stream

A commit names the head of its bank queue; the store pops the queue whose live head equals the committed slot (`:682-699`). The slot goes into **`u_wr_drain_q`** in commit order. `wr_commit_ready_o` is that FIFO's ready AND a registered room flag `r_dq_room`, which keeps a compare out of the commit-to-pop path (memory-controllers MC-011, `:600-642`). `wr_commit_ready_now_o` is the same signal (`:613-614`).

A fetch engine reads the drain queue's head slot from `r_mem` one beat ahead of the output; a 2-deep skid with a credit count holds the beats and their tags, so the stream runs at one beat per cycle across slot boundaries (`:644-679`, `:731-754`, `:847-862`). The slot is freed at its last fetch, not at its last drain beat (`:864-871`). The DFI plane takes the stream on `wr_cm_rd_*` (`granite_core.sv:840-844`, `:1378-1380`).

### B release queue

Every write that owes a B takes one entry in a 64-entry release queue at admission: only the last sub-command of a host burst takes one (`:1603-1609`). The drain's host-burst-last beat marks the entry done, and Bs leave from the head, one per cycle, only while the head is done and the intake's B FIFO takes it (`:872-892`, `:1601`, `:1610-1612`). All Bs therefore leave in AW order, whatever order the pick commits in (granite BUG-001, `:408-419`). The drain never waits for the B side (`:656-657`).

### Read slots and issue

A read is placed in the lowest free read slot, with its ring ticket (`:922-932`, `:1038-1049`). An issue pops the bank queue whose live head is the issued slot, frees the slot, and forwards the slot's ticket to the ring: `rd_iss_valid_o = rd_issue_valid_i && rd_iss_ready_i`, `rd_iss_ticket_o = r_rd_ticket[rd_issue_slot_i]` (`:1002-1005`, `:1027-1035`, `:1064`). `rd_issue_ready_o` is the ring's issue-queue room, passed straight through (`:1003`).

### Per-bank queue bookkeeping and the same-row bit

Beside each queue the store keeps a registered occupancy and the row of the last pushed entry (`:468-475`, `:918-920`). A pushed entry's same-row-as-previous bit is "the queue is not empty and the new row equals the tail row" (`:706`, `:1036`). That stored bit is the record's `behind_same_row` when read one position behind the head, so there is no row-compare matrix anywhere (`:27-34`).

### The pool age (`HAS_AGE = 1`): held in, and read from, the bank FIFOs

**The rule** (the Micro Architect, memory-controllers MC-058, 2026-12-25). An
entry is pushed at the pool's youngest age, across ALL 16 bank queues, both
directions, plus one; at the youngest age itself when a retirement (a write
commit or a read issue) lands at the same edge; at 0 into an empty pool.
Every age steps toward 0 on each retirement and saturates there, so age 0
marks the pool's oldest entries, and several can sit at 0 together
(`mc_bank_fifo_store.sv:1084-1110`; the `SCHED_POLICY.age_thresh`
description at `perf-efficient-ip/granite-ddr2-lpddr2/regs/granite_csr.rdl:678`).

**Where the age lives.** In the bank FIFOs. Each of the 16
`gaxi_age_fifo_sync` queues keeps an age beside every entry: the store gives
it at the push (`wr_data_age`), the FIFO steps every valid entry's age
toward 0 on `age_dec` and stops it at 0, and the FIFO reports whether its
head (`rd_age_thresh`) and each of the two entries behind it
(`pk_age_thresh[k]`) are at age 0 (`:1143-1193`; section
"`gaxi_age_fifo_sync` (16 instances)" above). The store keeps no copy of
the ages.

**The pushed age: one youngest register** (`:1112-1132`). `r_young`, 5 bits,
once per store, holds the pool's youngest age. A push loads it with the
pushed age, since the pushed entry is the youngest; otherwise each
retirement steps it toward 0, saturating, as every entry steps. The pushed
age `w_new_age` is 0 into an empty pool, `r_young` when a retirement lands at
the same edge, else `r_young` + 1 (`:1122-1127`). There is no tree: an AW
and an AR accepted in the same cycle both take the same age and tie.

**The retirement strobe comes off a register** (`:1117-1121`). `age_dec` is
one strobe per commit or issue, to all 16 FIFOs, and it is the flop
`r_age_dec`: the commit or issue of cycle N raises `age_dec` in cycle N + 1
(the Micro Architect, 2026-12-26). The pop is not delayed; the queue whose
head retires pops on the fire of cycle N. So the retirement and the pop are
two signals: the pop takes the head at once, and every valid age, `r_young`
and the pushed-age choice see the retirement one cycle later. The fire is
six logic levels into the pick and `age_dec` reaches every entry of every
queue; taken in the same cycle it missed 100 MHz.

**Where `r_young` and the youngest live age differ.** When the youngest
entry retires while older entries remain, `r_young` stays above the
youngest live age until retirements bring it down or the pool empties. An
entry pushed in that window lands higher than youngest + 1. The order is
kept: a new entry is still younger than every live one, so age 0 still
means the oldest, and ties at 0 still round-robin. This is the accepted
cost of having no tree (the Micro Architect, 2026-12-25).

**The aged head** (`:1331-1354`). A per-queue counter counts the cycles the
head has sat at age 0, and clears on a pop or when the head is not at 0.
With `SCHED_POLICY.age_thresh` non-zero, the head is aged once the count
reaches `age_thresh` - 1; 0 turns the aged flag off (`w_aged_en`, `:1335`).
The record carries `age_exceed` = aged AND at age 0 (Table 7.8).

**What the pick does with it.** BANK_PICK keeps the aged members of the
selected class set when it has any and round-robins among them: the age is
the tie-break inside a class, nothing more. granite builds the pick with
`LANE_AGED = 0` and `PRE_COURTESY_AGED = 0`, so the row lane and the
precharge courtesy ignore it ([Chapter 8](../ch05_scheduler/01_scheduler_plane.md),
"Order across bank queues").

### Figure 7.1: The granite store's pool age as built

![The granite store's pool age as built](../assets/graphviz/02_granite_store_age.png)

**Source:** [02_granite_store_age.dot](../assets/graphviz/02_granite_store_age.dot)

The figure reads in three columns. The left column is the write side and the
right column is the read side; each is built once per bank, eight times: the
`gaxi_age_fifo_sync` FIFO holding each entry's age, the age-0 flags that come
out of it for the head and the second record, and the aged-head counter. The
middle column is built once per store and is shared by all sixteen queues:
the retirement strobe register, the youngest register and the pushed age.
The two sides meet at the head-record registers, which carry the write and
read records to the scheduler.

**Measured** (memory-controllers MC-058, 2026-12-26). On the 285-cell
characterization suite every cell is 0 mismatched; against ages off,
bandwidth 0.999x, mean read latency 0.959x, worst read latency 0.941x
(`granite_char_perf_mc058_ret.csv`). With the retirement taken in the cycle
of the fire the figures were 0.999x / 0.956x / 0.927x
(`granite_char_perf_mc058_fifo.csv`); the registered strobe costs 0.3 % of
mean and 1.5 % of worst read latency, 147 cells identical. Of that
same-cycle run, 221 cells are bit-identical to an
exact youngest age (a max over the queues' youngest entries), which gave
0.999x / 0.955x / 0.925x, so the register's overstatement costs nothing
measurable. Routed on the board top as built: 75 MHz +0.327 ns, 100 MHz
+0.005 ns (Chapter 16).

### 100 MHz on the age path: what was measured (MC-058)

The registered retirement strobe above is option (c) of four forms measured
on 2026-12-25 and built on the Micro Architect's ruling of 2026-12-26. The
other three are recorded here; none is in the tree. "The same-cycle form"
below is the tree before the ruling, with `age_dec` taken straight from the
fire.

**The same-cycle form.** One strobe, `age_dec`, reached all 16 FIFOs at the
same edge as the pop of the queue whose head retires. At 100 MHz it failed by
0.231 ns on 62 endpoints, 47 inside the bank FIFOs (`board_fifo/reports100`).
The worst path, cell by cell: the pick's winner register `r_win_pair`, six
levels of pick logic, the fire strobe, `age_dec`, then the pushed age
`w_new_age` (fanout 259), then the written entry's age and age-0 flag. The
FIFO does not decrement an entry written at the same edge as `age_dec`; its
header leaves that to the writer (`gaxi_age_fifo_sync.sv:304-307`). So the
store picks the pushed age, `r_young` when a retirement lands at that edge
and `r_young` + 1 otherwise, and that choice waits on the late fire strobe
and then fans out to every queue's write.

**(a) Always push `r_young` + 1** (0 into an empty pool, clamped at 31).
The same-edge term leaves the pushed age, which then comes off registers
only; `age_dec` still reaches every entry with the pop and still steps
`r_young` when nothing is pushed. An entry pushed at a retirement edge sits
one higher than the strict rule. That is the same kind of overstatement as
`r_young` above: the new entry is still younger than every live one, so
the order is kept and age 0 still means the oldest. Store only, one line.
**Measured and rejected** (2026-12-25, `granite_char_perf_mc058_pushp1.csv`,
`board_pushp1`): 100 MHz +0.005 ns with 0 failing endpoints, but 255 of the
285 cells are identical to ages off and mean read latency is 0.999x of
ages off (the same-cycle form 0.956x). Under load a push and a retirement share
most edges, so `r_young` rises by one per push and never takes the
retirement off; it climbs to 31 and clamps, new entries need about 31
retirements to reach age 0, and heads are almost never aged. The overstate
is not bounded, unlike `r_young`'s.

**(b) The FIFO decrements the entry being written.** The writer always
gives `r_young` + 1; an entry written at the same edge as `age_dec` is
stored one lower, saturating, so the age stays exact and `r_young` cannot
drift. `age_dec` then arrives at each entry's last LUT, as it already does
for the decrement, and `w_new_age` comes off registers only.
This is the Micro Architect's direction of 2026-12-25: the pushed age comes
from the youngest flops, and the retirement only decrements every valid age,
the entry being written included. The change to `gaxi_age_fifo_sync` is one
parameter, `WR_AGE_DEC` (default 0: the entry is stored as given, so every
other user of the FIFO and `formal/mc_common/mc_bank_queue` are unchanged);
the store sets it to 1. `r_young` takes the same value the FIFO stores.
**Measured, not taken** (2026-12-25, `granite_char_perf_mc058_wragedec.csv`,
`board_wragedec`; worktree only). Suites clean; all 285 cells identical to
the same-cycle form, so the age is exact. 100 MHz routed -0.417 ns on 641
endpoints (409 on the FIFOs' age registers), worse than the same-cycle form. The
worst path is now the retirement itself: `r_win_pair`, six levels of pick
logic to the fire strobe, `age_dec`, then two LUTs into the entry
(8 levels, 9.5 ns, 84 % route). The retirement is the pick's fire of that
cycle, not a signal off a register, and it has to reach 16 x 16 entries; the
pushed-age mux was hiding that, not causing it. Only a retirement strobe
that is separate from the pop, (c), makes the decrement a shallow path.

**(c) The retirement strobe from a register** (built). One flop,
`r_age_dec`, feeding the FIFOs and `r_young`, so every reader sees a
retirement one cycle late. Suites clean; 285 cells, 0 mismatched, 149
identical to the same-cycle form; bandwidth 1.000x, mean read latency 1.003x,
worst read latency 1.015x (`granite_char_perf_mc058_agedecreg.csv`; the
`every` group 1.007x, worst cell `bank_interleave/col_major_interleaved_bl4`
at 0.991x bandwidth). 100 MHz routed +0.005 ns, 0 failing endpoints (44,352
LUT, `board_agedecreg`): met, but inside the 0.2 ns placement spread, so not
a predictable closure under the Micro Architect's timing rule (2026-11-08).

**What none of them fixes.** The pick's own class select (`r_win_pair` to
`r_win_cls`, -0.230 ns in the same-cycle form) and the test generator's read
engine (-0.050 ns) are not age logic; 100 MHz needs a structural fix there
as well.

### How often the age rule decides: measured (MC-058, 2026-12-26)

Asked by the Micro Architect: the age rule was designed for orderly flow,
where every age is distinct and one head sits at age 0. How often does the
pool leave that case? The pool-age counters
([chapter 7.1](../ch07_observability/01_perf_counters.md)) answer it from
the controller's own registers. The perf proxy snaps them around each of the
285 char cells (`granite_char_perf_mc058_agecnt.csv`, columns `age_*`).

Each retirement is one of three cases, by the flags the pick reads in that
cycle:

- **At age 0.** The retired head carried the age-0 flag: in age order.
- **No head flagged.** No head was at age 0. The retirement strobe is a
  register (`r_age_dec`), so after a pop the next-oldest entry shows age 1
  for one more cycle. A column in that cycle finds nothing flagged.
- **Passed over.** Another head was at age 0 and the pick retired a different
  one. The pick is first-ready-first-served and age only breaks ties inside a
  class, so a head that is not ready (row closed, timing not met, other
  direction) is passed.

| Profile | Cells | Retirements | At age 0 | No head flagged | Passed over | Ties at age 0 | Cycles with 2+ heads at 0 | Most heads at 0 |
|---|---|---|---|---|---|---|---|---|
| `half_gap` | 48 | 98,304 | 59.4 % | 40.6 % | 0.0 % | 0.0 % | 0.0 % | 1 |
| `half_burst` | 24 | 1,536,000 | 30.1 % | 69.5 % | 0.5 % | 0.0 % | 0.0 % | 1 |
| `half_burst8` | 24 | 6,144,000 | 37.8 % | 38.2 % | 24.0 % | 6.2 % | 11.5 % | 4 |
| `half_threads` | 96 | 19,968,000 | 39.3 % | 32.7 % | 27.9 % | 8.5 % | 16.0 % | 4 |
| `every` | 68 | 2,998,264 | 32.9 % | 40.8 % | 26.4 % | 16.4 % | 43.5 % | 5 |
| `concurrent` | 8 | 49,152 | 38.0 % | 25.8 % | 36.2 % | 11.0 % | 19.3 % | 3 |
| `multigen` | 8 | 81,920 | 30.8 % | 31.0 % | 38.1 % | 14.4 % | 29.2 % | 3 |
| `windows` | 9 | 172,032 | 43.0 % | 15.7 % | 41.3 % | 20.8 % | 30.2 % | 3 |
| All | 285 | 31,047,672 | 38.0 % | 36.3 % | 25.7 % | 8.4 % | 15.6 % | 5 |

: Table 7.5: Retirements by age case, per char profile (percent of retirements; the cycle column is a percent of the cycles with any head at age 0)

"Ties at age 0" is the part of the at-age-0 retirements that had a second
head at age 0 beside them, so the pick's rotation chose.

| Most heads at age 0 in the cell | 1 | 2 | 3 | 4 | 5 |
|---|---|---|---|---|---|
| Cells (of 285) | 115 | 44 | 87 | 28 | 11 |

: Table 7.6: Cells by the most queue heads ever at age 0 together

**The second record (head2).** The FIFO exposes each queue's head and the
record behind it, and the pick reads both. Inside one queue the ages rise
from head to tail, so a second record at age 0 means two entries of the same
queue are aged.

| Profile | Cells with a second record at age 0 | Retirements whose queue's second record was at age 0 | Cycles with a second record at age 0 (of the cycles with any head at 0) |
|---|---|---|---|
| `half_gap` | 0 of 48 | 0.0 % | 0.0 % |
| `half_burst` | 12 of 24 | 0.4 % | 0.4 % |
| `half_burst8` | 24 of 24 | 1.2 % | 2.9 % |
| `half_threads` | 96 of 96 | 3.8 % | 9.1 % |
| `every` | 49 of 68 | 10.5 % | 34.8 % |
| `multigen` | 8 of 8 | 21.0 % | 88.1 % |
| `windows` | 9 of 9 | 30.7 % | 80.4 % |
| `concurrent` | 8 of 8 | 31.7 % | 89.6 % |
| All | 206 of 285 | 4.0 % | 9.9 % |

: Table 7.7: The second record at age 0, per char profile

In the three profiles closest to mixed traffic (`concurrent`, `multigen`,
`windows`) a second record is aged in 80 to 90 % of the cycles that have any
aged head. The overall 9.9 % is low only because the single-stream profiles
carry most of the retirements.

What the numbers say:

1. **Several heads at age 0 is common, not an edge.** 170 of 285 cells reach
   two or more, up to five. A second head reaches age 0 only through a
   passed-over retirement (the store rule above), and one retirement in four
   is passed over. The rotation among aged heads is therefore doing real
   work: 8.4 % of all retirements are decided by it.
2. **Orderly flow holds where it should.** 75 cells have no passed-over
   retirement at all, and the single-stream profiles (`half_gap`,
   `half_burst`) never show two heads at age 0.
3. **The registered strobe blinds the rule on a third of the columns.** 36 %
   of retirements see no flagged head, and in a single back-to-back stream
   (`half_burst`) it is 70 %. In those cycles the class pick falls back to
   plain rotation. This is the cost of option (c) above, the price paid for
   the shallow decrement path; it was known as "one cycle late" but had not
   been counted until now.
4. **Under mixed traffic the aged entries pile up inside one queue.** The
   second record is aged most of the time there, so the age flag on head2
   is live information for the pick's cost function, not a rare case.
5. **The passed-over share peaks at half.** The worst cells are the
   interleaved column streams (`col_major_interleaved_*`) at 50 %: two
   streams alternating, where the ready head is the younger one every other
   column.

Caution on reading this, per the Micro Architect's standing note: these are
the generators' patterns, not real traffic. The cells with one stream say
little about a cache's mixed traffic; the `concurrent`, `multigen` and
`windows` rows (36 to 41 % passed over) are the closest to it.

The counters do not move the suite: against `mc058_ret` every bandwidth,
cycle-count and latency column is identical in all 285 cells with 0
mismatches. Only the write back-pressure percentage differs (179 cells, at
most 0.26 points, mean 0.015), because the snap and readback accesses between
cells shift where the meter window starts.

The same check at the top level (`test_granite_top_perf`, three windows; the
stimulus is seeded per run, so the counts move a few percent between runs):
one read at a time retires 512 of 512 at age 0; a 96-read storm on 16 ids
passes over 298 of 768; mixed reads and writes pass over 667 of 1,024, with
up to three heads at age 0.

### Built but inert in granite

- **Combining.** With `MERGE_EN = 0` every merge match term is 0 (`:516-517`, `:976`), so no write merges, `ar_merge_o` is 0, and the merge counters hold 0 (`:988-1000`). The pick-candidate inputs `wr_commit_cand_i`, `rd_issue_cand_i`, `cand_bank_i`, `cand_second_i` feed only the merge searches (`:553`, `:977`), so in the FPGA SKU they change nothing.
- **Snarf.** `snarf_hit_o` and `snarf_rd_*` are tied to 0, and the snarf probe inputs are unused (`:1596-1599`, `:1621-1624`).

## The head-record contract

The store presents four registered arrays of `mc_head_rec_t`, one element per bank: `wr_head_o`, `wr_head2_o`, `rd_head_o`, `rd_head2_o` (`mc_bank_fifo_store.sv:278-282`, `:1567-1582`). The type is defined in `common-ip/rtl/includes/mc_common_pkg.sv:142-184` and is 17 bits wide (`MC_HEAD_SLOT_W = 8`, `:140`). The record's index is its bank; it carries no bank, row, column or id (`mc_common_pkg.sv:131-133`, `:144-147`).

| Field | Width | Meaning (`mc_common_pkg.sv`) | How granite's store sets it |
|---|---|---|---|
| `vld` | 1 | A schedulable entry exists (`:143`) | Write head: the queue has a head and its data has landed (`r_wr_fdone`). Read head: the queue has a head (`mc_bank_fifo_store.sv:1491`, `:1525`). Write head2 / read head2: the same for the entry one behind (`:1498`, `:1532`) |
| `slot` | 8 | Commit / issue handle (`:148`) | The queue entry's slot number (`:1492`, `:1499`, `:1526`, `:1533`) |
| `behind_empty` | 1 | No younger schedulable entry of this bank behind this one (`:149`) | Head: the next position is absent or, for writes, not yet filled (`:1493`, `:1527`); head2: the same one position further (`:1500`, `:1534`) |
| `behind_same_row` | 1 | A younger entry of this bank with the same row exists, schedulable or pending (`:150-156`) | The stored same-row-as-previous bit of the next position, filled or not (`:1494`, `:1501`, `:1528`, `:1535`) |
| `age_exceed` | 1 | The backend's aging flag (`:157`) | The head (head2: the first peek) is at age 0 AND the head is aged: `r_*q_wait >= age_thresh - 1` with `age_thresh` non-zero (`:1495`, `:1502`, `:1529`, `:1536`; section "The pool age") |
| `hit` | 1 | Row hit against the scheduler's registered row image when the record was formed (`:158-166`) | Head: `bank_row_active_i[b]` and the head's row equals `bank_open_row_i[b]` (`:1496`, `:1530`). Head2: the stored same-row bit, because head2 is read only in the cycle after the head fired a column to that row (`:1503`, `:1537`, `:36-48`) |
| `gated`, `more`, `more2`, `gsoon` | 4 | Record-store and aplite extension bits (`:167-183`) | Always 0 in this store (records start at `'0` and these are never set, `:1490-1504`, `:1524-1546`) |

: Table 7.8: `mc_head_rec_t` fields and how `mc_bank_fifo_store` fills them

The row image `bank_row_active_i` / `bank_open_row_i` comes from the scheduler's bank timers, rank 0 (`granite_core.sv:830-831`). Two details matter to the pick:

- A write record is masked in the very cycle a merge into it is admitted, so a commit can never take a write whose merged beats have not landed (`mc_bank_fifo_store.sv:1473-1491`). Inert with `MERGE_EN = 0`.
- With `HEAD_BYPASS = 1`, a read placed into an empty bank queue becomes that bank's read head in the same cycle, registered at the edge the queue takes it: `vld = 1`, `behind_empty = 1`, `hit` from the incoming row (`:1539-1546`).

The records carry no row or column. The pick reads the command payload by slot from `wr_sch_row_o`, `wr_sch_col_o`, `rd_sch_row_o`, `rd_sch_col_o`, which are the slot tag arrays laid out flat, no mux (`:283-288`, `:1448-1456`).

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

: Table 7.9: When `u_fifo_store` accepts and releases

A write blocked at admission holds the AW hold, so `aw_push_ready_o` drops and back-pressure reaches the host through the AW meta FIFO and skid. W is not accepted ahead of its AW's admission, so W waits in the 2-deep W skid. A read blocked at placement holds the AR hold the same way. There is no cap per bank below the pool depth: `BANK_FIFO_DEPTH = 0` (a cap of 4 was measured at -23 percent on eight threads, `:90-95`).

## A write through the store

1. The write intake presents a sub-command on `aw_push_*`; the store takes it into the AW hold (`:573-579`).
2. Next cycle (at the earliest) the hold is admitted: the lowest free slot takes its tags, the slot is pushed with its same-row bit onto its bank's write queue, appended to the fill-order FIFO, and, if it is a host burst's last sub-command, given a B-queue entry (`:719-727`, `:790-800`, `:816-820`, `:876-879`, `:890-892`, `:1203-1205`).
3. W beats land in `r_mem` at (slot, beat); the last beat sets fill-done and pops the fill-order FIFO (`:815`, `:830-839`, `:894-907`).
4. Once the slot is the head of its queue and filled, the next edge registers a valid write record for its bank (`:1491`, `:1575`).
5. The pick commits the slot: the queue pops, the slot enters the drain queue (`:610-642`, `:695-696`).
6. The fetch engine reads the slot's beats into the skid and frees the slot at its last fetch; the DFI plane drains them (`:668-679`, `:864-871`).
7. The host-burst-last beat marks the B entry done; the B leaves in AW order (`:880-883`, `:1610-1612`).

## A read through the store

1. The read intake presents `ar_push_*`; the store accepts it in the same handshake as the ring's ticket allocation (`:960-962`; `mc_axi4_plane.sv:666`).
2. With `AR_DIRECT`, if the AR hold is empty and the read can be placed, it takes the lowest free read slot and its bank queue in that cycle; otherwise it waits in the hold (`:958`, `:1015-1023`, `:1041-1049`).
3. With `HEAD_BYPASS`, into an empty bank queue it is that bank's read record at the next edge; otherwise the record appears when it reaches the head (`:1524-1546`).
4. The pick issues the slot: the queue pops, the slot frees, the ticket goes to the ring's issue queue (`:1002-1005`, `:1031-1032`, `:1064`).
5. The DFI data returns to the ring, which drains it in AR order through the read intake to R (AXI4 plane section, `u_rd_ring`).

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
| `ar_merge_o`, `ar_merge_ticket_o` | Combinational from `ar_push_*`; 0 in granite | `:988-989` |
| `stat_wr_merge_o`, `stat_rd_merge_o` | Registered counters; 0 in granite | `:992-1000` |
| `age_evt_o` | Decoded from the age-event registers: a retirement, whether its head was at age 0, and how many heads are at age 0, each one cycle late; feeds only the pool-age counters | `:307-312`, `:1419-1433`; `granite_core.sv:850` |
| `snarf_hit_o`, `snarf_rd_*` | Constant 0 | `:1596-1599` |
| `busy_o` | Combinational OR of state; left open by granite | `:1614-1619`; `granite_core.sv:845` |

: Table 7.10: `u_fifo_store` outputs

## Ports between the store and the scheduler

| Group | Direction | Signals (`granite_core.sv:818-839`) | Notes |
|---|---|---|---|
| Head records | store to scheduler | `wr_head_o`, `wr_head2_o`, `rd_head_o`, `rd_head2_o` | Table 7.8 |
| Slot payload | store to scheduler | `wr_sch_row_o`, `wr_sch_col_o`, `rd_sch_row_o`, `rd_sch_col_o` | Row and column by slot |
| Write commit | scheduler to store | `wr_commit_valid_i`, `wr_commit_slot_i`; back `wr_commit_ready_o`, `wr_commit_ready_now_o` | Names a bank queue head |
| Read issue | scheduler to store | `rd_issue_valid_i`, `rd_issue_slot_i`; back `rd_issue_ready_o` | Names a bank queue head |
| Column candidate | scheduler to store | `wr_commit_cand_i`, `rd_issue_cand_i`, `cand_bank_i`, `cand_second_i` | Merge exclusion only; inert in the FPGA SKU |
| Row image | scheduler to store | `bank_row_active_i`, `bank_open_row_i` | Rank 0 of the bank timers |
| Age CSR | CSR to store | `sched_age_thresh_i` (`SCHED_POLICY.age_thresh`) | Aged-head threshold, reset 4; 0 turns the aged flag off |

: Table 7.11: Signal groups between `u_fifo_store` and `u_sched_plane`

The FR-FCFS core's N-wide vectors (`w_wr_sch_v`, `w_wr_sch_older` and the rest) do not exist on this backend; granite_core drives them to 0 and the scheduler's `BANK_PICK` branch sinks them (`granite_core.sv:852-866`). The write-data stream to the DFI plane is in Table 7.10 (`wr_cm_rd_*`).

## Alternative: `STORE_BACKEND = 0`

The flat pool. `u_entry_store` (`mc_xddr2_entry_store`) allocates descriptors in FIFO order and presents N-wide schedulable vectors and an N x N insert-age matrix; `u_wr_heads` and `u_rd_heads` (`mc_bank_head_records`) find each bank's oldest and second-oldest entry from them and register the same `mc_head_rec_t` records (`granite_core.sv:867-1010`; `common-ip/rtl/fub/mc_xddr2_entry_store.sv:7-35`; `common-ip/rtl/fub/mc_bank_head_records.sv:8-26`). granite_core prices the matrix at 4 785 LUT at N = 8 (`granite_core.sv:56-57`).

- **`u_entry_store` parameters:** `NUM_ENTRIES` = 16, `AXI_ID_WIDTH = IW`, `AXI_DATA_WIDTH = DW`, `NUM_RANKS` = 1, `NUM_BANKS` = 8, `ROW_WIDTH` = 14, `COL_WIDTH` = 10, `AXI_BEATS_PER_BURST = BURST_WORDS`, `RD_RET_DEPTH`, `WR_DATA_BUF_WORDS` = 16 (`granite_core.sv:878-888`). Children: `u_wr_drain_q` (`gaxi_fifo_sync`, `mc_xddr2_entry_store.sv:353`) and a block-RAM beat array (`:211`). It has no AW/AR hold, no per-bank queues and no B release queue: it releases a B at the drain's host-burst-last beat, in commit order, and holds that beat until the intake takes the B (`mc_xddr2_entry_store.sv:383`, `:718-731`).
- **`u_wr_heads`, `u_rd_heads` parameters:** `NUM_ENTRIES` = 16, `NUM_BANKS` = 8, `ROW_WIDTH` = 14; every other parameter at its default, so each builds the `g_flat` form (age-matrix search plus an `N x (N-1)` same-row compare per entry) (`granite_core.sv:968-1010`; `mc_bank_head_records.sv:128-188`, `:1110-1128`). The read side ties `sch_pend_i` to 0 (`granite_core.sv:1000`). The `lu_o`, `cnt_o`, `iss_oh_o` outputs are left open.
- **Tie-offs:** no combiner, so `rt_alloc_merge`, `rt_alloc_src` and both merge counters are 0 (`granite_core.sv:869-874`). The candidate coordinates from the scheduler are not connected.
- **Checks:** granite_core has no `SCHED_CORE` check on this branch. `mc_bank_head_records` has elaboration checks for its optional forms (`HEAD_EXACT`, `RECORD`, `ISS_OH_REG`, `GS_HIT_REG`, field widths); none can fire at the defaults granite uses (`mc_bank_head_records.sv:324-349`).

## Alternative: `STORE_BACKEND = 2` (aplite)

The aplite budget store of memory-controllers MC-051. `u_dir_store` (`mc_dir_fifo_store`) keeps one in-order ring of `NUM_ENTRIES` positions per direction; a position is the slot the pick names, and everything leaves in ring order, so there is no free-slot search, fill-order FIFO, drain queue or B release queue (`common-ip/rtl/fub/mc_dir_fifo_store.sv:8-31`). Its records are exact, formed from the post-edge ring: the head, the entry behind it in the same bank, and a bank-prepare record shown at another bank with `gated` set (a row candidate only) and `gsoon` when it is the very next entry (`mc_dir_fifo_store.sv:33-59`). It has no combining, no pool age and no CAM lookups (`:65-67`).

- **Parameters granite passes:** `NUM_ENTRIES` = 16, `HEAD2_EN` = 1, `PREP_WIN_MAX` = 4, `AXI_ID_WIDTH`, `AXI_DATA_WIDTH`, `NUM_RANKS`, `NUM_BANKS`, `ROW_WIDTH`, `COL_WIDTH`, `AXI_BEATS_PER_BURST`, `RD_RET_DEPTH` (`granite_core.sv:646-657`). `B_FIFO_DEPTH` stays at its default 0, so the B FIFO is `NUM_ENTRIES` deep (`mc_dir_fifo_store.sv:87`, `:236`). The prepare window input `prep_win_i` is the constant `PREP_WIN` = 4 (`granite_core.sv:644-645`, `:65`); in aplite's own build it is a CSR field (`granite_core.sv:62-64`).
- **Children:** `u_b_fifo` (`gaxi_fifo_sync`, `DATA_WIDTH = IW`, `DEPTH = BQD`) for Bs in drain order, reserved at AW admission (`mc_dir_fifo_store.sv:373-391`), and a block-RAM beat array with a 2-deep skid (`:274-282`).
- **What changes around it:** the scheduler is built with `GATED_ROW = 1` (`granite_core.sv:1089`), and the AXI4 plane is built with `RD_RET_FIFO = 1`, which replaces the ring logic with `u_rd_ring.g_ret_fifo.u_fifo` (`mc_rd_return_fifo`) and forces `RD_MERGE_MARK_REG`, `RD_RET_BYPASS`, `RD_RET_FALLTHRU` to 0 (`granite_core.sv:73`, `:514-517`; `mc_rd_return_ring.sv:462-486`). That FIFO reserves a burst of room per admitted read so DFI never waits on RREADY (`mc_rd_return_fifo.sv:18-24`, `:103-128`). The FR-FCFS vectors are tied to 0 as on backend 1 (`granite_core.sv:737-749`).
- **Elaboration checks:** granite_core requires `SCHED_CORE == BANK_PICK` (`g_bad_core`) and `STORE_MERGE_EN == 0` (`g_bad_merge`) (`granite_core.sv:638-643`). `mc_dir_fifo_store` requires `CAM_LOOKUP == 0`, `NUM_ENTRIES` a power of two of at least 2, and `PREP_WIN_MAX` in 1..min(`NUM_ENTRIES` - 1, 7) (`mc_dir_fifo_store.sv:202-212`). `mc_rd_return_fifo` rejects a merge mark, bypass, fall-through or per-ID release and a `DEPTH` that is not a power of two of at least 2 (`mc_rd_return_fifo.sv:95-101`).

The common MAS has no section for `mc_dir_fifo_store` or `mc_rd_return_fifo` at this commit; their file headers are the reference.
