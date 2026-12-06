# TASK-051: gaxi_age_fifo_sync: pop head-1 (the entry behind the head), not only peek it

**Priority:** P3
**Status:** dropped 2026-12-05 (Micro Architect: below the cost-benefit line)
**Owner:** sean galloway

Micro Architect 2026-12-04, for granite: "would like to be able to pop Head-1 as well
as peek like we currently have."

## Today

`rtl/amba/gaxi/gaxi_age_fifo_sync.sv` pops only the head (`rd_ready`). With
`PEEK > 0` it shows the entries behind the head (`pk_valid`, `pk_data`,
`pk_age_thresh`), but they are read-only. Granite's per-bank FIFO store
(`mc_bank_fifo_store`, one queue per direction and bank, `PEEK = 2`) can
therefore only issue a bank's head. A row hit sitting one place behind a
row-miss head has to wait for the head.

## Scope

- **gaxi_age_fifo_sync:**
  - Add a second pop port for position 1, for example `pk_pop` / `rd_ready_h1`,
    behind a parameter that defaults off so existing users stay bit-identical.
  - The head stays and the entries behind position 1 close up the gap.
  - Define what happens when both pops arrive in one cycle: allow it (count
    minus 2) or make it illegal and assert.
- **Ages:**
  - The age rule ("exactly one `age_dec` per retirement") still holds, since a
    head-1 pop is one retirement.
  - The `youngest` tree and `age_thresh` must stay correct over the shifted
    entries.
  - Prove the header's rank invariant again: every age_cnt is at most its
    rank, and the oldest entry in the pool sits at age 0 at a head. A popped
    head-1 can be older in the pool than its own head only if the writer's age
    rule allows it, so check that.
- **Docs and tests:**
  - Update `docs/markdown/rtl-amba/gaxi/gaxi_age_fifo_sync.md`.
  - Add val/amba tests at GATE, FUNC and FULL levels, with a mutation check on
    the shift.
  - Extend the formal checks if a gaxi formal directory covers this module.

## Consumers (separate follow-ups, not this task; the granite side is memory-controllers MC-036)

- **`mc_bank_queue` (common-ip)** is granite's board drop-in when `HAS_AGE = 0`.
  It needs the same port, and `formal/mc_common/mc_bank_queue` must still show
  it agrees with the gaxi FIFO.
- **`mc_bank_fifo_store`'s stored bits** "same-row-as-previous" and the
  "behind" bits describe each entry relative to its neighbour. Popping head-1
  joins the head to the old head-2, so those bits have to be recomputed at
  that join.
- **The BANK_PICK pick (`mc_cmd_arb_bank`)** would need a head-1 request class
  (row hit behind a miss) and a pop shadow on position 1.
- Measure the result against granite's 75 MHz board run,
  `char_granite_sku75head_*_2026-11-29`.

Related: memory-controllers MC-034 (pumice's per-bank CAM store, built but
not taken: deeper windows did not move the row-switch-bound cells), and the
handbook note `design/mem-ctrl-store-names.md`.

## Dropped 2026-12-05

Dropped by the Micro Architect, 2026-12-05: below the cost-benefit line.
Granite's per-bank FIFO store already delivers about 95% of the per-bank CAM
store's benefit in a fraction of the area, and is within ~2% of pumice fr38 on
most board cells at 75 MHz. A head-1 pop could only help the two multigen
1-writer / 2-reader cells (granite 143 / 286 and 140 / 281 MB/s against pumice
173 / 347 and 162 / 323), and pumice's full per-bank view (MC-034) did not move
the row-switch-bound cells, so the one-deep version would recover a fraction of
that gap. The concurrent and mixed-window gaps look like granite's read/write
turnaround policy, which head-1 does not touch. Against that: same-ID order, a
starvation guard, write-data ownership, neighbour-bit recompute, formal and a
board run, all in the store whose point is being small. Revisit only if gabbro
(DDR3, several masters) shows same-bank head blocking on the board.
Dropped together with memory-controllers MC-036.
