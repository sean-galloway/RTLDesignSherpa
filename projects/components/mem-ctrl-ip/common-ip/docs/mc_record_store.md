# The record store (MC-043): one CAM record per page chunk of an AR or AW

> Design for memory-controllers MC-043
> (`vault/tracking/projects/components/mem-ctrl-ip/memory-controllers/task/closed/MC-043.md`).
>
> - Revision 2, 2026-12-09: rewritten on the Micro Architect's
>   "Design rulings". Records split only on a page boundary, nothing hops,
>   allocation is per burst, `mc_cmd_arb_frfcfs` retires, and half-burst
>   transfers keep working.
> - Status at revision 2: design, not built. Ruled decisions are marked
>   *(ruled)*. Section 12 lists only the questions the rulings leave open.
> - **Status 2026-12-27: split into the single axi4-plane and
>   `mc_store_cam`** (memory-controllers MC-062, MC-060). The plane this
>   document calls `mc_axi4_rec_plane` no longer exists as one module: its
>   AXI4 half (record intakes, page split, write padder, the issue-order
>   return FIFO) is `common-ip/rtl/macro/mc_axi4_plane.sv`, the one
>   axi4-plane every controller builds, and its store half (record CAMs,
>   exact head records) is `common-ip/rtl/macro/mc_store_cam.sv`, cut out
>   unchanged. pumice, scoria and andesite build that pair with
>   `RD_RETURN_RING = 0`; granite and gabbro build the same axi4-plane with
>   the return ring and `mc_store_bank_fifo`. `mc_axi4_rec_plane`,
>   `mc_storage_plane`, the per-burst CAMs (`mc_rd_cmd_cam`,
>   `mc_wr_data_cam`) and `mc_xddr2_entry_store` are archived under
>   `common-ip/rtl/*/archive/`; the `file:line` references to them below
>   are against the commit named at the end of this list. The formal
>   directory `formal/mc_common/mc_axi4_rec_plane/` still targets the
>   archived module.
> - **Status 2026-12-20: built, and pumice-only.** The record store
>   (`mc_axi4_rec_plane`) landed in pumice and granite on 2026-12-15
>   (MC-045, closed; MC-049 stages, closed). On 2026-12-18 the Micro
>   Architect reverted it on granite (959490acf): granite is back on
>   `mc_axi4_plane` + `mc_bank_fifo_store` (the per-bank FIFO store,
>   `STORE_BACKEND=1`) + `mc_bank_head_records` + `mc_xddr2_entry_store`,
>   and the ruling is that granite never takes a record store or CAM.
>   gabbro stays on the per-bank FIFO store (ruled 2026-12-20, MC-046 not
>   taken). Read the migration plan (section 11) and every granite
>   measurement below as history. Current granite area and board figures
>   are in
>   `projects/fpga-systems/NexysA7/mem-ctrl-ip-ddr2/ddr2-characterization/char_results/compare_three_way_2026-12-22.md`
>   (7,982 LUT / 5,715 FF at 75 MHz; 0.995x pumice's board geomean).
> - Line numbers are against `main` at c0fdebda4. Paths are under
>   `projects/components/mem-ctrl-ip/` unless they start with `formal/` or
>   `vault/`.

Abbreviations: AR / AW / W / R / B = AXI read address / write address /
write data / read data / write response; AP = auto-precharge; ACT / PRE =
activate / precharge; BANK_PICK = the pick core `mc_cmd_arb_bank`; pair =
(bank, direction); burst = one DRAM column command (`DRAM_BL` device beats,
`DRAM_BURST_BYTES` bytes); page chunk = the address span that maps to one
(bank, row); record = one CAM entry holding the part of one AR or AW that
falls in one page chunk; SKU = the FPGA configuration; CSR = control/status
register; FF = flip-flop; LUT = lookup table; WNS = worst negative slack.

## 0. What the design has to fix

Round 10 (MC-043 table) found that a deeper per-burst pool gives BANK_PICK
+5..+10%, but leaves it at 0.955-0.971 of the per-entry arbiter at 16
entries. The cause is that BANK_PICK hands out columns one at a time,
alternating pairs: about 6,500 single-column runs against pe's 1,240+
8-column runs. The record store has to:

1. **Hold whole ARs and AWs** (16 per direction, against about 2 today).
2. **Stream a record's bursts back to back** (section 5).

## 1. The record

**Split rule** *(ruled, Q1)*. An AR / AW becomes one record per page chunk
it touches: the span over which the map's (bank, row) is constant.
- Row-major map (`bank_lsb == COL_WIDTH`): the chunk is the page.
- Interleaved map: the chunk is one `bank_lsb` chunk.
- There is no burst cap: a record holds up to a whole page chunk.
- A record never changes bank or row, so **nothing hops**: no hop rule, no
  run counter, no `MOVE` event.

**Longest record** = min(the AXI burst's bursts, bursts per page). Burst
size is `DRAM_BURST_BYTES` (`common-ip/rtl/macro/mc_axi4_plane.sv:90`),
which follows `DRAM_BL` and the data width per build. The figures below
are to be confirmed per build:

| controller | page | burst bytes | bursts per page |
|---|---|---|---|
| pumice (DDR2 x16, `COL_WIDTH` 10, `pumice_core.sv:48`, `DRAM_BL` 8 `:56`) | 2 KB | 16 B | 128 |
| pumice board geometry (BL4) | 2 KB | 8 B | 256 |
| gabbro (2 x16 DDR3, BL8) | 4 KB | 32 B | 128 |
| granite (DDR2 x16) | 2 KB | 16 B at BL8 | 128 |
| scoria (DDR3 x16) | 2 KB | 16 B | 128 |

An AXI burst is at most 256 beats and cannot cross 4 KB, so an AR / AW is
at most 2 records on gabbro and at most 3 on pumice's 2 KB page. On an
interleaved map it can be many (section 7).

**Today's entry**:
- read: `{valid, bank, row, col, id, qos, ticket, age}`
  (`common-ip/rtl/fub/mc_rd_cmd_cam.sv:173-180`), plus the age-matrix row
  `r_older` (`:186`);
- write: adds `{ptr, pv, fdone, sched, agg, last, mgv, mgid, mgfill}`
  (`common-ip/rtl/fub/mc_wr_data_cam.sv:206-230`).

**A record** keeps `{valid, bank, row, id, qos, age, r_older}`. `col` is
the **next** burst's column and steps by `SUB_COL_STRIDE`
(`pumice_core.sv:325`) at each issue. It adds:

| field | dir | pumice width | meaning |
|---|---|---|---|
| `left` | rd, wr | 8 (up to 256) | bursts not yet issued; a read record retires at its last issue, a write record when its last burst has drained |
| `skip` / `keep` | rd, wr | log2(AXI_BEATS_PER_BURST) each | partial first burst (leading beats outside the request) and partial last burst (trailing beats); section 2 |
| `rlast` | rd | 1 | this record holds the AR's last beat (RLAST rides its last burst) |
| `widx` | wr | SPTRW + 8 | the record's first burst's position in the W slot stream (section 3) |
| `bseq` | wr | RQW | the B release-queue entry of its AW (section 3) |
| `sid` | rd | 1 | an older live read record has the same AXI id (the same-id gate, section 6), registered at insert |

Removed:
- the per-entry `ticket` (tickets are taken at issue, section 6);
- `ptr` / `pv` / `fdone` (replaced by the W stream position);
- `agg` / `last` (`mc_wr_data_cam.sv:226-227`; the read side's in the
  ring metadata, `common-ip/rtl/fub/mc_rd_return_ring_id.sv:11-16`);
- `ins_agg_i` (`mc_wr_data_cam.sv:90`);
- the merge fields `mgv` / `mgid` / `mgfill` (section 8).

**Age.** The age matrix (`r_older`) and `r_age` stay per record and are
set at insert. A record's age is its AR / AW arrival; the records of one
AR take consecutive ages in address order.

## 2. Intake: the page split, half bursts, and the AXI plane without the chopper

**Removed from `common-ip/rtl/macro/mc_axi4_plane.sv`** *(ruled)*:
- `u_wr_split` (`mc_wr_splitter`, `:327-376`);
- `u_rd_split` (`mc_axi_burst_chopper`, `:379-416`);
- the agg/last sideband (`:232-236`, `:471-472`, `:557-558`).

The narrow pack (`:261-268`, `common-ip/rtl/fub/mc_axi4_narrow_pack.sv`)
stays ahead of the intakes, unchanged (section 2.3).

### 2.1 What "agg" is today, and what remains of it

Today `agg` / `last` mark the sub-commands of a host burst that the
chopper split into per-DRAM-burst pieces. The chopper comment says so:
"the return path can collapse the per-sub B/RLAST into one host response
using stored bits" (`common-ip/rtl/fub/mc_axi_burst_chopper.sv:31-38`).
**`agg` is a response collapse: N per-burst B / RLAST become one host B /
RLAST. It is not a merge of two half bursts.** Merging is a different
feature, `WR_MERGE_EN` / `RD_MERGE_EN`, and stays out of the first cut
(section 8).

Under records the per-burst collapse disappears. A record is one host
burst, or one page chunk of it, so it owes at most one B and carries
RLAST itself. One remnant is left: an AW / AR that the page split cuts
into k records still owes **one** B and **one** RLAST.
- RLAST rides the last record's last burst (its `rlast` bit).
- The B waits until all k records have drained: a k-count in the AW's
  B release-queue entry (section 3).

Row-major: k is at most 2 on gabbro and 3 on pumice.

### 2.2 Half bursts: what today supports (verified)

- **Short or ragged write.** The splitter pads the W stream out to a whole
  DRAM burst with zero-strobe filler beats (`mc_wr_splitter.sv:133-181`;
  the chopper declares a full-length sub through `PAD_TO_CHUNK = 1`,
  `mc_axi_burst_chopper.sv:59`, `:140`, set at `mc_wr_splitter.sv:99`).
  Strobe 0 becomes DM = 1 in `mc_dfi_wr_serializer`, so the device clocks
  the beat and writes nothing.
  - The splitter comment (`mc_wr_splitter.sv:134-142`) is explicit:
    "EVERY legal AxLEN works, including AxLEN=0". Before the padding, such
    a write was answered SLVERR and lost.
  - The intake's ragged check (`common-ip/rtl/fub/mc_wr_intake.sv:289`,
    `awlen+1 != AXI_BEATS_PER_BURST`) therefore never fires behind the
    splitter. It guards the intake's contract, not the host.
- **Short read.** The chopper emits a short final sub
  (`w_this = min(rem, AXI_BEATS_PER_BURST)`, `mc_axi_burst_chopper.sv:135`;
  reads leave `PAD_TO_CHUNK = 0`, comment at `:50-58`). The DRAM returns
  the whole burst; the intake forwards only the requested beats, drops
  the rest, and puts RLAST on the last requested beat
  (`common-ip/rtl/fub/mc_rd_intake.sv:574-592`).
- **Unaligned start inside a beat.** The intake aligns the mapped address
  down to the AXI beat and lets WSTRB carry the bytes
  (`mc_rd_intake.sv:258-273`; the write intake does the same at
  `mc_wr_intake.sv:327`).
- **Start that is beat-aligned but not burst-aligned.** The chopper steps
  `r_addr += AXI_BURST_BYTES` from the start address
  (`mc_axi_burst_chopper.sv:183`) and does not realign, so every sub of
  such a burst straddles two DRAM bursts. No test exercises this; I found
  none in common-ip or pumice dv. Whether today's path returns correct
  data for it is **unverified** (section 12, NQ1).
- **Narrow pack** (`mc_axi4_narrow_pack.sv:9-26`). It rewrites a narrow
  INCR burst into the full-width INCR burst covering the same words, and
  converts W / R beats. B passes through. Narrow FIXED / WRAP pass through
  unsupported, as at full width.

### 2.3 The record intake keeps exactly that

The draft's "length a multiple of the burst, start aligned" legality check
is **withdrawn**: it would have answered SLVERR to transfers that work
today. The intake instead derives, per record:
- `skip` = the beats of the record's first burst that lie before the
  record's start (0 when the start is burst-aligned);
- `keep` = the beats of its last burst that lie inside the request;
- `left` = the bursts covered.

Then:
- **Writes.** The W fill path pads `skip` leading beats and the trailing
  beats past WLAST with zero-strobe filler, which is the splitter's
  behaviour moved into the fill (section 3). Every legal AxLEN keeps
  working.
- **Reads.** The R path drops `skip` leading beats of the first burst and
  the beats after `keep` in the last burst. That is the existing drop at
  `mc_rd_intake.sv:574-592`, generalised to a leading drop.
- **Burst-unaligned starts** are then handled correctly by construction,
  because the record's column is the burst-aligned column and `skip`
  covers the offset. Supported *(ruled, NQ1)*; whether today's path handles them is the NQ1 test.
- **SLVERR** stays only for what is unsupported today: FIXED / WRAP
  *(ruled, Q9)*, and an AR SLVERR path for them *(ruled, Q10)*.

### 2.4 Where the page split lives, and what it costs

The split is a small stage at the head of each intake, after the skid
(`mc_rd_intake.sv:354-423`, `r_s_*`) and before the CAM push. It is the
chopper's loop at page grain:
- the first record of an AR / AW is presented from the skid;
- a latched remainder `{addr, beats_left}` presents the next record the
  next cycle, holding arready / awready low until the last record is
  pushed.

Per record it computes `bursts_to_chunk_end` from the column bits below
the chunk boundary (`bank_lsb`, a CSR, sets the boundary;
`common-ip/rtl/fub/mc_addr_mapper.sv:9-26`), takes
`left = min(bursts remaining, bursts_to_chunk_end)`, and maps the record's
address through the mapper.

Cost per intake: a 9-bit beat counter, the remainder address register, a
variable-boundary subtract (a shift on `bank_lsb`), and the mapper call
per record, which the shared mapper (`SHARED_ADDR_MAP`, `mc_axi4_plane.sv:620-629`)
already arbitrates. About 100-150 LUT and 50 FF, against the chopper's
similar cost per side. Throughput: row-major takes 1 cycle per record,
2-3 cycles per AR at worst. The chopper took 1 cycle per DRAM burst
(8 per AR in windows mixed).

## 3. Write data pool

*(ruled, Q2: circular pool, in-order reclaim; per-burst allocation, Q1.
Revised 2026-12-12, Micro Architect ruling on MC-043: slots are reclaimed
out of order from a free list at 16 slots; W positions still order the
stream. The text below is the c22+ design.)*

- **Slots.** The data SRAM keeps `N_SRAM_SLOTS` burst-sized slots, filled
  in **W-stream order** into slots taken from a **free list**:
  - W beats arrive in AW order (AXI4 has no W interleave);
  - each burst is written into the reserved slot (`r_fslot`: the lowest
    free slot, re-reserved from flops the cycle the previous burst lands);
  - the W path back-pressures W (wready low) only while no slot is
    reserved, i.e. every slot holds a filled, undrained burst. Admission
    never waits for slots.
- **A record's data.** At insert the record takes
  `widx = the running burst count of all earlier admitted AWs`, an adder
  at the intake. Burst k of the record is W-stream position `widx + k`.
  Positions no longer name the slot: the entry keeps `r_nslot`, the slot
  of its next burst, loaded by the fill when that burst lands (the fill
  queue carries the entry) or, at a commit that keeps the record
  schedulable, from `r_link[r_nslot]` (per slot: the slot of the record's
  following burst, written by the fill). The commit reads
  `r_nslot[commit_slot]`, the same select width the position bits had.
- **Per-burst W eligibility** *(ruled)*. Burst k is eligible when the W
  stream's filled count has passed position `widx + k`. `sch_pend` stays:
  a record whose next burst has not filled is pending, so
  `behind_same_row` still counts it and the BUG-027 rule carries over
  (`common-ip/rtl/fub/mc_bank_head_records.sv:29-37`).
- **Reclaim (out of order).** A slot returns to the free list when its
  burst's last beat is fetched for the DFI, whatever is still pending
  ahead of it in the stream.
  - The in-order head of earlier builds held each drained slot until every
    older burst drained (windows close_page random_bl8: 731 of 1,145 W
    stall cycles had drained holes; -1.08 % vs i29). Out-of-order reclaim
    removes that capacity head-of-line blocking.
  - No deadlock: with every slot held, each holds a filled burst whose
    record's earlier bursts have issued (the stream fills in order, a
    record issues in order), so the oldest record holding a slot is
    schedulable.
  - The write intake's record buffer is two deep, and both records count
    in the write head records' `behind_same_row` as demand for their row:
    with W no longer throttled, the 16 record entries bind, and the next
    same-row record otherwise waited at the intake while its row's last
    column took the AP (every bank_interleave col_major_bl16, 4,105
    reopens).
- **Padding.** The fill writes zero strobes for a record's `skip` leading
  beats and for the beats after WLAST in its last burst (section 2.3).
- **B.** One B per AW *(ruled)*. The `B_AW_ORDER` release queue
  (`mc_wr_data_cam.sv:55`, `:380-384`, `:895-899`) takes one entry per AW
  at admission, as today.
  - The entry gains a record count k from the page split.
  - Each record's completion (`left == 0` and its last burst drained)
    decrements it; the B leaves from the queue head when the count is 0
    *(ruled, Q11: after the drain)*.
  - The queue depth (`B_Q_DEPTH`) is 2 x NUM_ENTRIES, not NUM_ENTRIES. "At
    most one entry per live AW" was wrong: an entry lives from the AW's first
    insert until the host takes its B, past the record's free by the DFI
    write latency and the B channel. At NUM_ENTRIES the queue filled on a
    back-to-back single-burst write stream at board geometry and refused
    inserts (pumice BUG-036: 105 W-stall cycles on 256 bursts). The
    per-burst CAM's `DONE_Q_DEPTH` is 4 x NUM_ENTRIES (`mc_wr_data_cam.sv:382`).

## 4. Head records on records

The store-to-scheduler contract stays `mc_head_rec_t`
(`common-ip/rtl/includes/mc_common_pkg.sv:142-167`): head, head2 and the
lookup lanes per bank, built by `mc_bank_head_records`
(`mc_bank_head_records.sv:7-110`; instances at
`common-ip/rtl/macro/mc_storage_plane.sv:381`, `:411`).
- **Exact store only** *(ruled, Q13)*. `HEAD_REC_EXACT = 0`, the lagged
  form, retires. The exact store's event rules (`:49-75`) gain one event,
  `STEP`: a burst issued, the record stays, no pop, and head / head2 do
  not move. A record pops only on its last burst.
- **Candidates and age.** A record is a candidate of its fixed bank at its
  insert age.
- **`hit`** compares the record's row against the registered open row, as
  today. It never changes during the record's life.
- **`behind_same_row`** (the AP-suppress term) = the record's own
  `left > 1`, OR a younger candidate or pending record in the same bank and
  row (today's term). Close-on-drain (`pumice_core.sv:184`) therefore puts
  AP on the record's last burst, and only when no other record in that
  bank and row is queued. `DRAIN_CLOSE_ARMED` / `AP_SIBLING_HOLD`
  (`common-ip/rtl/fub/mc_cmd_arb_bank.sv:163`, `:171`) read it unchanged.
- **Row-hit lane** (`MC_LU_ROW_HIT`, `mc_common_pkg.sv:208-209`): the
  oldest record of the bank whose row is open. A streaming record stays
  on it to its end.
- **Stage-1 decode** (`mc_cmd_arb_bank.sv:727-800`) classifies a record's
  next burst as it classifies an entry today: hit -> column, open other
  row -> PRE (same courtesy), closed -> ACT.
- **Payload by slot** (`mc_common_pkg.sv:144-147`). The fire reads the
  CAM's `col`, which the previous fire stepped, so a back-to-back second
  burst of one record needs no extra latency.

## 5. The pick: a record streams to its end

Today the search after a column fire on pair p starts at p+1
(`w_rotor_eff`, `mc_cmd_arb_bank.sv:934`; round-robin `rr_onehot` `:630`;
the column set `:1156`). That alternation is the round-10 gap. With
records:

1. **Record lock.** When the winner is a column of a record with
   `left > 1`, registered with the winner like `w_win_bsr` (`:1252`), the
   next search starts at p.
   - One 2:1 mux in the rotor cone, from registered terms only.
   - Round 9's v1 bubble (re-picking a pair whose row had closed) cannot
     recur: the record does not pop until its last burst, so its request
     is never self-stale mid-record (`r_self_stale`, `:988-1009`; for a
     record, `w_stale_if` is true only on its last burst).
2. **Speculation.** The COL -> COL short hop (`:1287-1300`) today needs no
   other requester. Under a lock with `left > 1` it fires regardless, so
   one record issues one column per cycle.
3. **The row lane works ahead.** While a record streams on bank A, the
   lane (`:1304`, `mc_row_lane`) opens the next record's row on another
   bank. With 16 ARs visible there is almost always one to open. This is
   how the per-entry arbiter got its 9-cycle read row turn, against 13-14
   for round-9 v2.

**The lock ends at:**
- the record's last burst;
- the direction batch cap (`r_dir_batch`, `:2003`, `:2079`;
  `w_dir_batch_done`, `:998`) *(ruled, Q8: the cap wins)*;
- an aged record elsewhere winning the age tie-break;
- refresh / maintenance;
- the MC-037 streak cap (`HAS_STREAK_CAP`,
  `common-ip/rtl/macro/mc_scheduler_plane.sv:150-164`). On by default
  under records *(ruled, Q6)*. With no burst cap, `fair_cap` is the only
  bound inside a page, so its default needs a number (NQ3).

**Starvation bound.** Another bank of the current direction waits at most
`min(fair_cap, batch cap)` columns plus one row turn. The formal property
in section 10 states it.

## 6. Read return: a plain FIFO, tickets at issue, and same-id order

*(per-burst allocation, Q1; FIFO ruling 2026-12-10: "fifo only please.
this is the proper uarch.")*

**The return is a plain FIFO** (`mc_rec_rd_return`, three
`gaxi_fifo_sync`: issue-time metadata, burst data in block RAM, a 4-entry
credited R skid). Tickets are taken at issue and the DRAM returns in issue
order, so release order always equals allocation order: the per-id ring
(`mc_rd_return_ring_id`) never reorders and is not used in the record
uarch. No per-id release, no shadow-merge path. So:
- FIFO DEPTH (`RD_RET_DEPTH`) bounds the bursts in flight, not the record
  length;
- a record's next burst is column-eligible only while the metadata FIFO
  has room (`alloc_ready` = its `wr_ready`), re-checked at fire;
- the per-burst metadata (`id`, `last` = the record's `rlast` with
  `left == 1`, the `skip` / `keep` beat window) is pushed at issue and
  popped when the burst's last DFI beat leaves.

**Same-id order.** The FIFO returns in issue order, so **same-id reads must
issue in AR order.** Two ways were considered:

- **(A) Same-id issue gate (chosen).** A read record may issue only when
  no older live read record has the same id.
  - It is the `sid` bit, registered at insert (an id compare of the new
    record against the live ones, ANDed with the age matrix; the same
    insert-time pattern as `r_older`, `mc_rd_cmd_cam.sv:401-415`).
  - It is re-evaluated when a record retires, and a read record retires
    exactly when it takes its last ticket.
  - So the gate is "the older same-id record has taken its last ticket",
    the rule the Micro Architect named.
  - It is CAM-local and off the pick cone (one registered bit per record
    in the column request). The FIFO then returns same-id bursts in AR
    order by construction.
- **(B) Chunked reservation in AR order.** Reserve C tickets per record at
  admission and refill per chunk. Rejected: a record's second chunk is
  allocated after a younger same-id record's first, so the ring's
  allocation-order predecessor links release the younger record first,
  which is a same-id order violation. Avoiding that needs a gate like (A)
  on every chunk refill, or per-record sequence numbers in the ring (a
  16-way per-slot compare). Strictly more logic than (A), for the same
  ordering.

**Perf cost of (A).** It serialises the **columns** of same-id records;
row commands are not gated, so the lane can open the younger record's row
while the older streams.
- Since a record streams to its end anyway (section 5), the cost appears
  only when the older same-id record stalls (row conflict, refresh,
  direction turn) while a younger same-id record could issue from an open
  row on another bank.
- That pattern is a single-id master spreading ARs across banks (a DMA
  with one id). The per-entry arbiter handled it without a gate, but paid
  for it with the in-order ring.
- **Flagged: measure on windows random, concurrent and multigen with few
  ids (NQ2).**
- **Gate-soon (MC-043 builds c13..c27, measured).** A gated read may ask for
  its column a little early, so it fires the cycle its gate opens: the read
  CAM's gate-soon hint (one or two bursts ahead), extended by the head
  records while every older same-id record it waits on is a row hit, or its
  row's ACT has FIRED within the last two cycles (`rd_opening`). It must be
  "fired", not "requested": with "requested", two gated successors kept
  winning the select and failing the gate at the fire while the ACT they
  waited on never won (the row lane only rides column fires), and the chain
  stalled until a refresh broke it (550-cycle gaps; the sid_chain liveness
  cell gates it). The row-change hop is still one cycle longer than i29's on
  the bank-interleaved column-major chain (i29 1.39 % slow hops, the record
  store 3.35 %), an open item.

**The R contract** (unchanged from round 6):
- one burst's beats stay contiguous;
- reads of different ids may interleave per burst;
- a record's bursts, the records of one AR, and all same-id reads keep AR
  order.

RLAST rides the AR's last record's last requested beat.

## 7. Page chunks and the interleaved map

The map is one knob, `bank_lsb`, with layout
`[col_lo(bank_lsb) | bank | col_hi | row | rank]` (`mc_addr_mapper.sv:9-26`).
A record is one `col_lo` span, so it never changes bank or row.

- **Row-major** (`bank_lsb == COL_WIDTH`, the default): a record is a page
  chunk; the split happens only at a page crossing.
  - gabbro (4 KB page) never splits a legal AXI burst.
  - pumice (2 KB page) splits at most once per 2 KB, and the second record
    is a fresh access on the next bank, which the lane can open while the
    first record streams.
- **Interleaved** (`bank_lsb < COL_WIDTH`): a record is
  `2^bank_lsb` bytes of column. At the minimum `bank_lsb` (one burst per
  bank) every record is one burst. That is today's per-burst store, with
  records instead of entries and the split in the intake instead of the
  chopper.
  - The 16-record window then holds 16 bursts, the round-10 bp16 window,
    so the record store's visibility gain vanishes on that map. The record
    count stays 16 *(ruled, Q3)*; NQ4 asks whether the interleaved map
    matters enough to size for.
- **Bank groups** (DDR4, `mc_addr_mapper.sv:26`) are out of scope.

## 8. Not in the first cut

- **`WR_MERGE_EN`** (`pumice_core.sv:154`; merge fields
  `mc_wr_data_cam.sv:228-230`, eligibility `:422`) and **`RD_MERGE_EN`**
  (`pumice_core.sv:170`; shadow tickets `mc_rd_return_ring.sv:31-39`).
  Both match one burst's `{bank,row,col}` against another live entry. On
  records that becomes a range overlap between multi-burst records with
  two cursors (and, for writes, two B owners). It is a new design, not a
  port. Research configuration only; off in the SKU. *(ruled)*
- **Snarf** (`HAS_SNARF`, research). It needs a span compare of a read
  record against every write record's unissued span. *(ruled, Q7)*
  The SKU does not build it: `RD_PER_ID` requires `!HAS_SNARF`
  (`pumice_core.sv:163`).
- **Head / head2 promotion out of the CAM.** A later option. *(ruled, Q14)*

## 9. Area and timing (estimates; to be measured)

Reference: `ddr2_char_pumice_sku75_bpdef_2026-12-08.bit`, the full char
bitstream, 51,922 LUT / 39,726 FF, WNS +0.291 ns. fr38r7c is 47,432 /
39,388; i29 had WNS +0.068 ns (TASK-063). Deltas are per controller, 16
records per direction, with per-burst allocation.

| change | LUT | FF | basis |
|---|---|---|---|
| splitter + chopper + agg/last removed | -300..-500 | -150..-250 | both per-burst chop paths and the CAM sideband |
| page-split stage, both intakes | +200..+300 | +100 | section 2.4; replaces the chop loop at page grain |
| record fields (rd `left` 8 + `skip` / `keep` + `rlast` + `sid` = about +12 b, less `ticket` -5; wr `left` 8 + `skip` / `keep` + `widx` 12 + `bseq` 4 = about +28 b, less `ptr` / `pv` / `fdone` / `agg` / `last` -9) | +50 | +410 | flops, x16 each side |
| shared stepper (fired slot: `col += stride`, `left -= 1`); no bank carry, since nothing hops | +100..+150 | 0 | one adder writing the registered winner's slot |
| head records: `STEP` event, `left`-based `behind_same_row` | +100..+200 | +20 | |
| W stream: fill / free list / per-entry next slot + per-slot link, padding in the fill | measured +827 (c24 vs c16r, Vivado OOC) | measured +124 | out-of-order reclaim (2026-12-12); the estimate +80..+120 was for the in-order head |
| read same-id gate (`sid`, insert-time id compare x15, retire re-evaluation) | +150..+250 | +16 | |
| read return: plain FIFO (metadata + block-RAM data + 4-entry R skid) replacing the per-id ring | measured -5,146 | measured -2,087 | Yosys, pumice board geometry: ring 5,343 LUT / 2,148 FF, FIFO 197 / 61 (2026-12-10) |
| B queue: record count per entry; depth 64 to 16 | +20 | -80 | `mc_wr_data_cam.sv:382` |
| pick: record lock mux, speculation term | +30..+60 | +2 | |
| lagged head-record mode removed | -50..-150 | -50..-150 | `HEAD_REC_EXACT = 0` path |
| **net** | **about +100..+600** | **about +250..+400** | |

`mc_cmd_arb_frfcfs` retiring removes its LUT from every build that
compiled it. The pumice SKU compiles only the selected core, so the SKU
figure does not move with it.

**Timing at 75 MHz:**
1. **The record lock's mux at the root of the rotor cone (`:934`).** The
   highest risk: i29 sits at +0.068 ns. Fallback: decide the lock a cycle
   ahead from the registered winner's `left`, which is known before the
   fire.
2. **The shared stepper** must take its slot from the registered winner,
   not the live fire. The fire cone is the 75 MHz limit (TASK-063 rounds
   7-8).
3. **The same-id gate** is a registered bit: low risk.
4. **The page-split boundary subtract** sits in the intake, off the
   scheduler: low risk.

## 10. Verification plan

**Unit and block tests that change:**
- `mc_rec_rd_return` fub test: issue-order FIFO return with the beat
  window (the per-id ring's tests stay for the other controllers).
- `common-ip/dv/tests/fub/test_mc_bank_head_records.py` and
  `common-ip/dv/tests/macro/test_mc_head_rec_store.py`: the `STEP` event,
  `left`-based `behind_same_row`, the lagged mode removed.
- `common-ip/dv/tests/macro/test_mc_store_arbiter_contract.py`: a record
  never pops mid-record.
- The pumice top tests (`research-ip/pumice-ddr2-lpddr2/dv/tests/top/`):
  - `test_pumice_core_b_order.py`: one B per AW across a page split;
  - `test_pumice_close_drain.py`: AP on a record's last burst only;
  - `test_pumice_core_streak_lane.py`: the streak cap against the record
    lock;
  - `test_pumice_core.py`, `test_pumice_top.py`, `test_pumice_top_geared.py`
    and `test_pumice_config_sweep.py`: whole regressions.
- Half-burst cases, all must pass with no SLVERR:
  - AxLEN = 0 write and read;
  - writes and reads shorter than a burst;
  - a burst-aligned start with a ragged end;
  - a burst-unaligned start (gated on NQ1);
  - an AW / AR that crosses pumice's 2 KB page;
  - a narrow burst through the pack.
- Removed with their RTL: splitter and chopper unit tests, filelists, and
  `bin/filelists.toml` entries.
- Retired with `mc_cmd_arb_frfcfs`: every `TEST_SCHED_CORE=0` cell and the
  `PERF_ARB_TRACE` probe in the char perf test.

**Formal** (`formal/mc_common/`). Re-proved: `mc_rd_cmd_cam`,
`mc_wr_data_cam`, `mc_head_rec_store`, `mc_cmd_arb_bank`,
`mc_rd_return_ring_id`, `mc_rd_return_ring` (the research configuration),
`mc_addr_mapper`, `mc_row_lane`. Retired: `formal/mc_common/mc_cmd_arb_frfcfs`.
New properties, each with a mutant that must fail it:
1. **Conservation.** A record issues exactly its `left` bursts at
   `col0 + k x stride`, never twice and never skipped, within one
   (bank, row). (Mutant: step by 2.)
2. **Split.** The records of one AR / AW tile its span exactly, each
   inside one page chunk. (Mutant: the boundary one burst late.)
3. **W eligibility.** No write column issues before its stream position
   has filled. (Mutant: `>=`.)
4. **W reclaim.** A slot is never re-reserved before its burst's last
   beat is fetched. (Mutant: free at issue.)
5. **One B per AW, AW order**, across page-split records. (Mutant: B at
   the first record's drain.)
6. **Same-id order.** No read record issues while an older same-id record
   is live; the FIFO returns them in issue (= AR) order. (Mutant: drop the
   gate.)
7. **Beat window.** R carries exactly len+1 beats per AR, RLAST once, with
   the `skip` / `keep` beats dropped. W pads exactly the uncovered beats
   with zero strobes. (Mutant: off-by-one `keep`.)
8. **Lock bound.** Any other valid column candidate of the current
   direction issues within `min(fair_cap, batch cap)` + row-turn cycles.
   (Mutant: ignore `fair_cap`.)
9. **No AP mid-record.** AP never rides a burst with `left > 1`. (Mutant:
   drop the term.)

**Integration.** Clean-all, then pumice gate / func / full; common-ip fub
and macro; ddr2-char gate / full.

**Perf gate** (round-10 harness: windows mixed, 75 MHz, txn-scale 32):
- union MB/s at or above **pe16** in all three page modes
  (718.4 / 717.5 / 718.7);
- read row turn at 9 cycles or better;
- wasted ACTs at or below 39;
- every other proxy profile no worse than today's pumice default, with
  windows random, concurrent and multigen checked specifically for the
  same-id gate (NQ2);
- then the board A/B (8 profiles, same txn-scale and level cache).

## 11. One unified uarch, and migration

*(ruled, Q5 / Q12)* One microarchitecture for every controller:
- the record store on the **pooled exact head-record CAM store**;
- BANK_PICK as the only pick core;
- the row lane;
- per-id read return.

**What retires** (with pumice, once the perf gate passes):
- `common-ip/rtl/fub/mc_cmd_arb_frfcfs.sv` and its formal
  (`formal/mc_common/mc_cmd_arb_frfcfs`).
- The `SCHED_CORE` parameter and its selects: `pumice_core.sv:558`;
  `research-ip/scoria-ddr3-lpddr3/rtl/top/scoria_core.sv:122`;
  `perf-efficient-ip/granite-ddr2-lpddr2/rtl/top/granite_core.sv:48`;
  `perf-efficient-ip/gabbro-ddr3-lpddr3/rtl/top/gabbro_core.sv:74`;
  and the `g_arbiter` branch of the scheduler plane.
- The per-entry-only modes: `SCHED_POLICY.order_mode` in_order /
  age_threshold (the ORDER_MODE overlay, `mc_cmd_arb_frfcfs.sv:1480-1500`;
  the CSR field at `research-ip/pumice-ddr2-lpddr2/rtl/macro/pumice_csr.rdl:689-692`).
  - The field becomes reserved, regenerated through `bin/peakrdl_generate.py`.
  - The host `order_mode` knob (`pumice_char.py:309`) and
    `TEST_ACCESS_PREF` (`SCHED_POLICY.access_pref`, "FR-FCFS core") are
    removed.
  - `prio_sub` (`pumice_csr.rdl:694-697`) must be checked for per-entry-only
    use before it is kept.
- `mc_wr_splitter.sv`, `mc_axi_burst_chopper.sv`, and the agg/last
  sideband.
- The lagged head-record mode (`HEAD_REC_EXACT = 0`).
- The banked CAM store (`BANK_CAM_DEPTH > 0`, `pumice_core.sv:90`, the
  MC-034 1b store) *(ruled, Q5)*.
- The per-bank FIFO store (`mc_bank_fifo_store`) only if granite and
  gabbro's A/B (below) lose to the pooled store. If either wins, that is
  a finding to bring back before retiring it.

**Migration:**
1. **pumice** (the proof): everything above.
2. **gabbro** (DDR3, Genesys2) *(not taken: gabbro stays on the
   per-bank FIFO store, ruled 2026-12-20)*: then the per-bank FIFO store
   (`STORE_BACKEND = 1`, `gabbro_core.sv:84`, `:702-705`).
   - **A/B at migration:** the current store on today's per-burst path
     against the pooled exact CAM store on records, same board profiles.
   - The 4 KB page means no page split of a legal burst on the default
     map. The DDR3 path (`mc_xddr3_*`) is untouched.
3. **granite** (DDR2): per-bank FIFO store (`granite_core.sv:51`,
   `:604-606`; `HEAD2_EN` `:67`). *(Migrated 2026-12-15 in MC-045,
   reverted 2026-12-18: granite is on the per-bank FIFO store again and
   stays there.)*
   - **The same A/B at migration.**
   - Pages are 2 KB, as on pumice.
4. **scoria** (DDR3 research): already on the pooled head-record CAM store
   (`scoria_core.sv:132`), NUM_ENTRIES 8 (`:110`).
   - It drops its per-entry core (`:122`) and moves to 16 records
     *(ruled, Q3)*.
   - Its MC-037..040 modes run on BANK_PICK only. Each is re-checked under
     records, with the streak cap against the record lock first.
5. diorite / andesite: out of scope.

One task per controller, filed when pumice closes.

## 12. Rulings on the revision-2 questions (settled)

All five were ruled as recommended (Micro Architect, 2026-12-09; MC-043
"Design rulings"). No questions remain open.

- **NQ1 (ruled).** Beat-aligned, burst-unaligned starts are supported. The
  record's `skip` window covers them. A new pumice top test (reads and
  writes at such starts, AxLENs that cross a burst and a page, data
  scoreboard) is the gate, first run against today's RTL.
- **NQ2 (ruled).** The same-id issue gate (A) goes first, measured on the
  few-id profiles (windows random, concurrent, multigen). The ring-sequence
  alternative only if a profile loses.
- **NQ3 (ruled).** `fair_cap` defaults to 32, tuned in the perf gate.
- **NQ4 (ruled).** The small-`bank_lsb` interleaved case (a record of one
  burst, the bp16 window) is a known limit, not sized for.
- **NQ5 (ruled).** `N_SRAM_SLOTS` stays 16, and the perf gate adds a
  32-slot cell.

## 13. The registered read issue (MC-048, `RD_ISS_PIPE`)

*(Micro Architect ruling 2026-12-15: build one pipeline stage on the read
head-record lookup behind a switch, measure it on the 285 perf cells and the
routed SKU before ruling on adoption.)*

**Why.** On the exact store the read issue closes a one-cycle loop: the pick
core reads the registered head / lane records, fires a column, and that same
fire must reach every flop the next cycle's state lives in. On the BL8 + AGG
depth-4 routes every failing endpoint ran either `u_rd_heads` lookup -> pick
fire -> `u_rd_cam` `r_tot` / `r_ahead` enables (13 levels: after the fire, a
decode of the late issue slot, the 16-wide same-id AND-OR and a fan-out of
about 115), or `u_rd_cam` flops -> the head records' rank -> `head_o` D.

**What the switch builds** (`mc_store_cam RD_ISS_PIPE`, on
`mc_axi4_rec_plane` when it was built, ->
`mc_rec_rd_cam ISS_REG`; through `pumice_core` / `pumice_top` /
`pumice_top_geared` / the ddr2_char harness; `PUMICE_RD_ISS_PIPE=1` on the
board build, `make perf RD_ISS_PIPE=1` in sim). A build parameter, not a CSR:
a runtime select would leave the combinational path in the netlist, which is
the thing being removed. 0 is the c31 CAM and plane, wire for wire.

1. **The same-id counters take the issue a cycle late.** At the fire the CAM
   loads two per-entry bits, `r_dd` (an older same-id burst issued: the
   plane's precomputed `w_dec_iss`, ANDed with the fire) and `r_do` (the
   entry's own burst). `r_ahead` and `r_tot` apply them at the next edge,
   from those flops; their adders and enables leave the fire cone.
2. **The gate's compares are registers.** `r_ae[i]` holds "ahead == 0 / 1 /
   2 / 3" for the ahead the scheduler must see (the counters less the
   registered decrement), loaded at the fire with one select: shifted by one
   if the fire decrements the entry, else as is; an insert loads it from its
   sum. The gate, the gate-soon hint and the issue-version terms read these
   flops instead of compares on `r_ahead`.
3. **Every other load takes the issuing entry from the plane's one-hot.**
   `w_rd_iss_oh` (the winner bank's candidate record from the registered head
   records, `ISS_FROM_BANK`, equal to the fired slot whenever the fire is up)
   ANDed with the fire drives the stepper, `r_valid`, the `r_sm` column
   clears and the insert's same-cycle terms, in place of a decode of the late
   issue slot.
4. **The insert** sums the youngest same-id record's `r_tot` with the
   registered issue applied (from flops, beside the id compare), and the
   cycle's own same-id burst reaches the new record a cycle later through its
   `r_dd` bit -- the c31 late select is gone from the insert path.

The CAM's outputs are those of c31 at every cycle, so the head records, the
pick core, the scheduler plane and the return path are untouched and the
controller is cycle-identical with the switch on.

**Hazards.** None is new, because no consumer sees the late state:
- an insert and an issue of an older same-id record in the same cycle: the
  insert takes the post-registered-issue sum and loads `r_dd` = "this
  cycle's fire is a burst of my id", so `r_ahead` / `r_tot` come off at the
  next edge and `r_ae` is loaded already shifted -- the c31 total;
- the stepper, `r_valid` and `r_sm` still update at the fire edge (only
  their enable term changed), so payload, the free-slot pick and the
  head-record ranks are untouched;
- `w_rd_iss_oh` equals the fired slot on every fire (the plane's existing
  check, and the ISS_REG fub cells, which drive the slot alone, decode it).

**What it does not cut.** The head records still take the fire as their late
version select (one mux after the fire, as on c31), the CAM -> head records
rank is unchanged, and the insert's id compare -> sum -> adder into `r_tot`
keeps its depth (only its late fire select left). The routes (MC-048) put
the critical set in the head records' own formation after this stage.

**Two variants, measured and dropped.**
- *Records one issue behind, patched in front of the pick core.* The plane
  registered the issue, the whole store (CAM and head records) ran one issue
  behind, and the plane patched the head / head2 / lane records for the
  issue in flight (the issued record stepped or removed by a slot compare, a
  popped head replaced by head2, a successor the pop opens ungated, the
  gate-soon window one burst wider; without the widening every single-id
  bank_interleave read cell lost 30-32 %). Correct (285 cells, 0 mismatches,
  0 DRAM-model violations) and nearly free in sim (226 of 285 cells
  cycle-identical to c31, mean -0.08 %, worst -10.1 % on the two multigen
  incremental_bl8 cells, 9 cells below -0.1 %), but the slot compares sat at
  the ROOT of every pick-core cone: the BL4 SKU routed at WNS -0.259 ns
  (AltSpreadLogic_high; 80 failing endpoints, `r_ri_slot` -> `r_win_lock` /
  `r_win_vld` / the page policy's idle counters, 14-16 levels) at 57,893 LUT
  (+4,053).
- *The whole CAM one issue late, every output an "effective view".* The CAM
  applied every update from a registered one-hot and presented valid, left,
  the gate terms and `r_sm` with that issue applied, combinationally.
  Cycle-identical (285 / 285), but the effective view put a 16-wide AND-OR
  and a compare select in front of the head records' rank: BL4 WNS -0.525
  ns, 166 failing endpoints, all `r_ri_oh` / `r_sm` -> `u_rd_heads` `lu_o` /
  `head_o`.
Both are [[resolve-the-select-at-the-load]]: a correction in front of the
consumer costs every consumer. The built form resolves every fire-dependent
term at a register's D input, one gate after the fire.

Measurements and the adoption ruling: memory-controllers MC-048.

## 14. Stages inside head-record formation (MC-049)

*(Micro Architect, 2026-12-15: a stage inside the head records' formation so
pumice and granite both hold 75 MHz with the 0.2 ns XDC uncertainty on all
three placement directives; prefer no cycle cost.)*

**Path evidence (routed, before the change).** After MC-048 every failing
or top-20 setup path of both controllers ends in the read or write head
records (`u_rd_heads` / `u_wr_heads` `head_o` / `lu_o` D) or in the read
CAM's insert. Four classes:
1. *Row image -> gate-soon guard.* bank timer `r_open_row` -> the entry's
   row compare (`w_hit`, an 8:1 row mux by the entry's bank and a 14-bit
   compare) -> the predecessor guard (`w_hok1` / `w_hok2`, a 16-wide AND)
   -> `gsoon` -> the record select -> `head_o` / `lu_o` `.gsoon`.
2. *Records -> issuing entry -> records.* `head_o` / `lu_o` (flops) -> the
   lane select per bank -> per entry an 8:1 RECORD mux by the entry's bank
   and a slot compare (`w_iss1`, and its copy `w_rd_iss_oh` in the plane
   that feeds the read CAM's `*_iss` precomputes) -> the issue version's
   rank / behind_same_row / gate bits -> the late select -> `head_o` /
   `lu_o` D. The same entry derivation is behind the CAM `r_bank` ->
   `lu_o.gated` paths (the entry's bank selects the record).
3. *CAM rank -> records* (`r_bank` / `r_valid` -> rank -> select).
4. *Read CAM insert.* `r_valid` / `r_id` -> id compare -> youngest-record
   select -> `+ left` adder -> `r_tot` D.

**What is built** (three build parameters of `mc_store_cam`, on
`mc_axi4_rec_plane` when they were built, default ON; each 0 is the MC-048
plane wire for wire):

- **`HR_ISS_OH` -> `mc_bank_head_records ISS_OH_REG`.** Two per-entry
  registers loaded with the records: `r_hoh[i]` = "entry i is its bank's
  head record", `r_loh[i]` = "... its bank's row-hit lane record". Their D
  inputs are formed per entry from the same terms the record selects use
  (rank 0 / the lane's oldest held hit of the version the entry's bank
  takes, the bank not resynced; or the insert into a bank left empty),
  without the 16-wide field select. The issuing entry is then
  `w_iss1[i] = (bank(i) == iss_bank) && (lsel[iss_bank] ? r_loh[i] :
  r_hoh[i])`: the lane select once, by the core's winner-bank flop, and one
  LUT per entry. It replaces the per-entry record mux and slot compare, and
  the plane's read-CAM one-hot (`w_rd_iss_oh`) is this same vector
  (`iss_oh_o`) instead of a second copy of the decode. Exact: `r_hoh[i] ==
  (head_o[bank(i)].vld && head_o[bank(i)].slot == i)` at every cycle (a
  slot that is a record after an edge is live, so its bank is the one the
  record was formed in), and the existing ISS_FROM_BANK check (the derived
  entry equals the core's fired slot on every fire) runs in every asserted
  simulation.
- **`HR_GS_REG` -> `mc_bank_head_records GS_HIT_REG`.** The gate-soon
  guard's "every older same-id record is a row hit" reads each
  predecessor's hit REGISTERED (`r_hitd`, the compare a cycle earlier) OR
  its row being opened (`sch_opening_i`: an ACT of that slot fired in the
  last two cycles), for both guards. The row image leaves the gsoon cone.
  An ACT the slot itself fires is covered with no lag: `sch_opening_i` is up
  the two cycles until `r_hitd` has the row. What can differ: a row opened by
  another record's ACT shows in the guard a cycle later, and a row just
  closed holds the hint a cycle longer. `gsoon` is a request hint only: the
  pick core's column request may stand on it, but the fire re-checks the
  gate (`w_cok`, COLOK), so a late or early hint can move a cycle, never a
  command (no column through a closed gate, no JEDEC timing touched: the
  bank timers' ready bits are unchanged).
- **`HR_INS_TOT` -> `mc_rec_rd_cam TOT_SPLIT`.** A record's same-id total
  (its bursts ahead plus its own) is `r_ahead + r_left`, formed per entry
  from flops, instead of the stored `r_tot` the insert loaded as "the
  youngest same-id record's total + the new record's left". The insert now
  selects a total and loads `r_ahead` only: the add sits beside the id
  compare, not after the select. Exact because every update moves `r_tot`
  and `r_ahead + r_left` by the same burst (an older same-id burst: ahead;
  the record's own: left; under `RD_ISS_PIPE` the registered lag applies to
  `r_ahead` alone, `r_left` already stepped at the fire). With
  `TOT_SPLIT` on, no `r_tot` register is built at all; the stored form
  lives only in the `TOT_SPLIT 0` branch. The formal unit `mc_rec_rd_cam`
  proves TOT_EXACT on the total the insert reads (`w_tot_e == ahead +
  left`), in both forms (`prove`, `prove_ts`), unbounded.

**Evidence (the MC-049 gate, 2026-12-15).** Built in ce4d6f1c4.

- *Timing.* Routed at 75 MHz on the Nexys A7 with the 0.2 ns clock
  uncertainty. WNS for AltSpreadLogic_high / ExtraTimingOpt /
  ExtraNetDelay_high:

  | design | before (MC-048 plane) | with the three stages |
  |---|---|---|
  | pumice BL4 SKU | n/a / -0.072 / -0.261 | +0.047 / +0.365 / +0.330 |
  | granite (record store, reverted 12-18) | +0.117 / +0.007 / 0.000 | +0.076 / +0.107 / +0.085 |

  Every directive closes on both controllers. Slice LUT on ExtraTimingOpt:
  pumice 54,137 -> 54,094, granite 59,343 -> 58,523.
- *Cycles.* The pumice and granite char-perf suites (285 cells each) are
  cycle-identical on 284 cells, with 0 mismatches; the one that differs
  is +0.009% (faster) on each controller, and no cell is slower.
- *Sim.* All regressions pass from clean builds with 0 reruns:
  - common-ip fub: 335.
  - common-ip macro: 55, plus 6 standing xfails.
  - pumice at both geometries: fub 32, macro 117, top 602 / 601, phy 48.
  - granite top: 44, plus 1 standing xfail.
  - gabbro top: 21.
  - ddr2_char harness, granite and pumice UART: 32, plus 2 strict
    negative-model xfails.
- *Board.* Nexys A7 at 75 MHz, txn-scale 4000, eight profiles, from the
  ExtraTimingOpt bitstreams. pumice: 289 rows, 0 mismatches. Against the
  bug017 board run (d8aaff867), every cell is within -0.82..+0.99% (per
  profile mean -0.01..+0.02%). granite: 289 rows, 0 mismatches. Against the MC-045 board run
  (`sku75mc045`), 287 cells are within -0.98..+0.83%. The other two are
  `windows` mixed_bl8 in defaults and close_page. Their write side is the
  same (251.1 MB/s). Their reads are 251 MB/s where MC-045's board read
  them at 578 / 579. That is MC-045's recorded "reads finish early" state of
  this bimodal cell (an ISSUE-009-class cell). The sim reads 251 / 250 in
  both builds, cycle for cycle, so this run is the balanced state the sim
  shows. Two more programmings of the same bitstream
  (`sku75mc049r2` / `r3`, `windows` only) read defaults mixed_bl8 at wr
  270.8 / rd 578.0 and wr 270.9 / rd 578.9: the cell changes level from one
  programming to the next on an unchanged design (ISSUE-019), and its three
  states span MC-045's values. close_page stays at 251 / 251 in all three,
  and every other `windows` cell repeats within 0.1%.
- *Formal.*
  - `mc_rec_rd_cam` `prove_ts` (TOT_SPLIT) and `prove` (the stored form)
    pass unbounded (abc pdr).
  - Mutant: drop `+ r_left` from the split total. `bmc_ts` fails AHEAD_EXACT
    and TOT_EXACT at once.
  - `mc_rec_pick` with the stages on (`*_hr`): `lock_hr` passes BMC to
    depth 20, and `cover_hr` reaches every cover, including a fire of a lane
    (non-head) record.
  - `exact_hr` and `noap_hr` reach steps 17 and 13 in the time box with no
    failure. The stage-free `exact` and `noap` reach 16 and 12. This is the
    standing depth ceiling, ISSUE-016.
  - ISS_OH (on every core fire the derived one-hot is the fired slot). Two
    mutants fail ISS_OH itself at step 7: the lane term dropped from the
    derivation, and the insert-heads-an-empty-bank term dropped from
    `r_hoh`. A third mutant drops the "still a hit now" term from `r_loh`
    and survives the box (step 15). That term is masked by the winner
    bank's lane select: the core picks the lane only when the lane record is
    valid, and the record's own `hr.vld && hr.hit` carries the same term.
    So the flag may differ from the lane record's membership while the
    issuing one-hot does not.
  - The whole plane (`mc_axi4_rec_plane` rd / wr / cover_rd / cover_wr, the
    three stages at their defaults) passes.
  - `mc_head_rec_store` and `mc_row_hit_track`, the stage-off consumers of
    `mc_bank_head_records`, pass.
