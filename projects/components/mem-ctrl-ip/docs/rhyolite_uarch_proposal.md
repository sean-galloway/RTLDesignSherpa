# rhyolite: a PARE / MS-PARE storage plane for the DDR2 record-store uarch (proposal)

memory-controllers MC-052, step 0. A proposal for the Micro Architect to rule
on before any RTL. Date: 2026-12-18.

> **Status 2026-12-20.** Later on 2026-12-18 the Micro Architect reverted
> MC-045 on granite (959490acf): granite is back on the per-bank FIFO store
> (`mc_axi4_plane` + `mc_bank_fifo_store`, `STORE_BACKEND=1`), and the ruling
> is that granite never takes a record store or CAM. Throughout this proposal
> "granite" and "granite's record CAM" mean the record-store granite of
> 2026-12-15..18 (26.1k LUT), which is history; the record plane it describes
> is now pumice's alone. Current granite (routed, Nexys A7, 75 MHz) is
> 7,982 LUT / 5,715 FF, and on the board it runs at 0.995x pumice's geomean
> (`compare_three_way_2026-12-20.md`). The rhyolite comparison point for the
> record CAM is therefore pumice's record plane, not granite's.

rhyolite is the research build that puts granite's lineage on the axes of
the PARE paper (MICRO 2026, `references/PARE_Micro2026_Final.pdf`). The
comparison that motivates it is `docs/granite_vs_pare_uarch.md`, sections 4
and 8.

## Abbreviations

| Abbreviation | Meaning |
|---|---|
| ACT / PRE | DRAM activate (open a row) / precharge (close it) |
| AR / AW | AXI read-address / write-address channel |
| AXI | ARM AMBA Advanced eXtensible Interface |
| BANK_PICK | The shared command scheduler (`mc_cmd_arb_bank`): picks among per-bank head records |
| CAM | Content-addressable memory |
| FF / LUT / LUTRAM | FPGA flip-flop / lookup table / LUT used as memory |
| FIFO | First in, first out queue |
| FR-FCFS | First-ready, first-come first-served scheduling |
| ID | AXI transaction identifier |
| MS-PARE | PARE plus the miss-entry guard (paper section VI) |
| PARE | The paper's controller with a unified, bank-ID-only transaction queue (section V) |
| RAW | Read-after-write (address hazard) |
| RR | Round robin |
| SMC | The paper's baseline FR-FCFS controller |
| TXS | The paper's transaction scheduler (stage 1) |

## 1. What rhyolite is for

The MC-045 record store moved granite from the per-bank FIFO store to a
16-record CAM per direction with an age matrix and exact hit-first head
records. Simulation showed +40.5 % geomean, at 3.4x the controller LUTs.
That change brought in two things at once:

- **granularity**: one record per AXI transaction (page chunk) instead of
  one entry per DRAM burst;
- **search**: the CAM's row-hit lookup and age order inside a bank.

PARE's paper says that, with large requests, search buys almost nothing
(SMC over MS-PARE: +0.03 % for 3.75x the area). rhyolite keeps the records
and drops the search, to measure the same split on an FPGA DDR2 controller.

## 2. The structure proposed

One copy per direction. Everything above and below the storage plane is
the record-store granite's (now pumice's record plane), unchanged:

- **Kept:** the record intakes (`mc_rec_rd_intake`, `mc_rec_wr_intake`,
  page split, `REC_LOCK`), the read return (`mc_rec_rd_return`, tickets at
  issue), the write-data slots, the head-record seam to the scheduler,
  BANK_PICK, the bank timers, page policy, refresh, the DFI and init planes,
  the CSR block, the char harness.
- **Replaced:** `mc_rec_rd_cam` / `mc_rec_wr_cam` (the record CAMs, 8.6k and
  8.3k LUT on the record-store granite) and the hit-first head records behind them.

The replacement is two stages: the paper's TXS and command-queue split.

**Stage 1, the transaction queue (PARE's TXS).**
- A pool of N records (N = 16, as granite), the payload in LUTRAM: bank,
  row, column, bursts left, AXI ID, the record's flags.
- A valid bitmap and a per-record bank ID (3 bits) in flip-flops: the only
  state searched. No row field is searched (PARE), and there is no age matrix.
- Each cycle a round-robin scan from a pointer picks one record whose bank's
  stage-2 pair has room, and moves it (its slot number) into that pair. The
  pointer advances on a grant.

**Stage 2, the per-bank head pair (PARE's 2-deep command queues).**
- Per bank, two slot numbers in arrival-to-pair order: head and second.
  These feed the existing head-record seam (head / head2), so BANK_PICK sees
  exactly what it sees today.
- The stored same-row bit (head and second on the same row) is set when the
  second enters, which keeps granite's exact close-on-drain.

**The MS-PARE guard (a build parameter).**
- A record whose row differs from its bank pair's tail row may enter only an
  empty pair. A same-row record may take the second entry.
- The scan then prefers, from the pointer, records that may enter: those of
  a bank with an empty pair, or a hit on that bank's tail row.

## 3. Correctness duties the CAM carries today

Any reordering inside the record pool must keep these, which the record
CAMs implement now:

- **Same-ID order.** Reads and writes of one AXI ID issue in AR / AW order
  (the CAM's `r_ahead` / `r_sid` same-id gate). The RR scan and the guard
  can let a younger record overtake an older one, so the gate moves into
  stage 1: a record with an older live same-ID record may not enter its pair.
- **Address hazards.** The read / write ordering rules the record store
  applies today (common-ip `docs/mc_record_store.md`) apply unchanged.
  Rhyolite does not relax them.
- **Write data.** A write record's data lives in its slots; stage 1 moves
  slot numbers only, never data.

## 4. Choices for the Micro Architect

1. **How the guard finds hits.**
   - (a) Parallel: each record compares its row against its bank pair's tail
     row every cycle. 16 comparators of 13 bits plus a bank-indexed row
     select per record: about 400-500 LUT per direction. It is a small CAM
     on one field.
   - (b) Sequential: one comparator. The scan tests one record per cycle
     from the pointer, with a starvation bound, as the paper describes
     ("a lightweight row comparator"). About 60 LUT, but a hit can wait up
     to N cycles to be found.
   - **Recommended: (b) first**, because it is the paper's design point and
     the cheapest. (a) stays as a measured alternative if (b) loses cells.
2. **Order within a bank before the pair.** PARE's RR scan is not
   age-ordered, so two records of one bank can enter their pair out of
   arrival order. The alternative is per-bank arrival order, as granite's per-bank
   FIFO store does (and does again since 2026-12-18), which leaves the guard no decision to make.
   **Recommended:** RR, as the paper, with the same-ID gate above.
3. **Depth.** N = 16 per direction, like the record-store granite, so the A/B differs only in
   the store. A smaller N belongs to aplite (MC-051), not here.

## 5. Area estimate (per direction, to be checked by synthesis)

| block | record-store granite (record CAM, 12-15..18) | rhyolite (estimate) |
|---|---|---|
| record storage and search | about 8,300-8,600 LUT | 300-500 LUT (LUTRAM payload, bank-ID bitmap) |
| admission scan (RR + guard) | (in the CAM) | 150-250 LUT |
| head records / pairs | 880-1,170 LUT | 300-500 LUT plus about 400 FF |
| same-ID gate | (in the CAM) | 100-200 LUT |

The controller would land near 8-10k LUT against the record-store granite's 26.1k, if the
estimate holds (the current FIFO-store granite is 7,982 LUT). The
write-data slots and everything outside the storage plane stay as the
record plane's.

## 6. Plan

0. **Probe, no RTL committed.** The record-store granite (now: pumice's record plane) in a scratch
   tree with the record CAM's row-hit lookup off (`CAM_LOOKUP` 0, `HEAD_EXACT` 0): records with
   no search inside a bank, through the perf proxy's 285 cells. This gives
   the PARE point's performance before any area work, and tells whether
   rhyolite is worth building.
1. **Record FIFO (PARE):** the two stages above, guard off. RTL, unit
   tests, the perf suite, area.
2. **+ guard (MS-PARE).**
3. **The four-build A/B** (FIFO store, PARE, MS-PARE, the record CAM)
   with LUT / FF / WNS, and bytes per activate per profile.
4. **Board:** Nexys A7, 75 MHz, both rhyolite builds.

Location: `research-ip/rhyolite-ddr2-lpddr2/`, a core top beside pumice's,
built from common-ip. The two new blocks (stage 1, stage 2) go in common-ip
`fub/`, so aplite (MC-051) can use the same stages at a smaller N.
