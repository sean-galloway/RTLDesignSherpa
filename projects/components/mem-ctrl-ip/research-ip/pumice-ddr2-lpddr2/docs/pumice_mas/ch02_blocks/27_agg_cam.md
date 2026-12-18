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

> **Status (2026-12-17): built only when `AGG_DEPTH > 0`.** `pumice_top` / `pumice_core` default `AGG_DEPTH = 0`, which builds no aggregation (`g_noagg` passes the host AXI ports straight to the record intakes). The BL4 board SKU does not build it. Board builds set it with the `PUMICE_AGG_DEPTH` environment variable, which the Nexys A7 `build-perf` flow turns into a define (`fpga/tcl/create_project.tcl:288-297`, `rtl/ddr2_char_top.sv:325-326` under `projects/fpga-systems/NexysA7/mem-ctrl-ip-ddr2/build-perf/`).

# Aggregation CAM (`mc_agg_wr`, `mc_agg_rd`, `mc_agg_cam`)

**Modules:** `mc_agg_wr.sv`, `mc_agg_rd.sv` (wrappers), `mc_agg_cam.sv` (slot core)
**Location:** `common-ip/rtl/fub/`
**Category:** FUB
**Parent:** `mc_axi4_rec_plane` (`g_agg.u_agg_wr`, `g_agg.u_agg_rd`, `common-ip/rtl/macro/mc_axi4_rec_plane.sv:307-385`)
**Status:** Implemented (memory-controllers MC-044); optional

---

## Purpose

The aggregation CAM sits on the host AXI port in front of the record
intakes and gathers **consecutive same-id sub-burst transactions** to one
DRAM burst into a single transaction, so a stream of short AXI bursts costs
one DRAM burst rather than one each. It does not reorder anything within an
AXI id and never combines across ids.

- **Write side (`mc_agg_wr`, on AW / W / B).** Members' W beats merge into
  the entry by byte (strobes ORed, the later member's bytes win; members are
  consecutive same-id writes, so that is AXI order). The entry leaves as one
  AW plus one W burst over the beats its members touched. The B of that
  write is repeated once per member, back to back, so every host AW gets its
  own B in AW order (`mc_agg_wr.sv:7-17`).
- **Read side (`mc_agg_rd`, on AR).** Members whose beats continue one burst
  (ascending, contiguous) gather into one AR covering their beats. That AR
  carries `m_ar_mlast_o`, a bit per beat of the burst set at each member's
  last beat. The record store carries the mask to the return
  (`mc_rec_rd_return` `HAS_MLAST`), which puts RLAST on every marked beat, so
  each member AR gets exactly its own beats and its own RLAST, in AR order.
  R does not pass through `mc_agg_rd` (`mc_agg_rd.sv:7-17`).

## What waits, what passes

A transaction **waits** for members when it is INCR, full width or
single-beat, inside one burst and not a whole burst (on the read side also
ending before the burst's last beat), while `AGG.enable` is set,
`AGG.age != 0`, and the direction's record store holds older work
(backlog). Everything else **passes through in the same cycle**, except that
it never passes an unemitted entry of its own id: that entry is closed and
leaves first. On the read side an eligible entry has priority over a
pass-through at the downstream AR port, and an entry being offered takes no
new member.

With `AXI_BEATS_PER_BURST == 1` (`BURST_WORDS = 1`, the board's BL4 geometry)
nothing is aggregable on the read side: a second member would read the same
beat, so every AR passes through (`mc_agg_rd.sv` notes).

## Slot core (`mc_agg_cam`)

`NUM_ENTRIES` slots, each one DRAM burst of one AXI id. The insert and age
structure is the record CAMs': a registered lowest free slot, an age matrix
`r_older[i][j]` set at allocate, eviction decided from flops only
(`mc_agg_cam.sv:15-18`).

| Event | Rule |
|-------|------|
| query | `q_hit_o`: a live entry the transaction may join (same id, same burst, open, member room; reads: starts at the entry's next beat). `q_sid_o`: a live, unemitted entry of the same id it may not join; that entry closes. `q_free_o`: a free slot |
| allocate | `age = cfg_age_i`, `nmem = 1` |
| join | `nmem += 1` (consecutive same-id members only) |
| eligible | open, and (closed, or age reached 0, or full, or `nmem` at max, or `!enable`, or `!backlog`, or idle), and no older open entry of the same id |
| leave | the downstream took the merged command (`ev_take_i`); the slot stays busy until `slot_free_i` (the write side drains its W first) |

: Table 2.27.1: Aggregation entry life (`mc_agg_cam.sv:20-45`, eligibility at `:173`)

The oldest eligible entry is offered. Only the youngest open entry of an id
is joinable, same-id entries leave oldest first, and a pass-through waits
until no entry of its id is open: the core never reorders same-id
transactions.

## Write-side order (`mc_agg_wr`)

Host W follows host AW order, and the intake's W must follow the AW order it
sees. Two small FIFOs (depth `WQ_DEPTH` = 8) keep both: `u_wdst`, one entry
per host AW (absorb into slot s from beat b, or pass through), routes each
host W beat; `u_dsrc`, one entry per downstream AW (pass-through or slot s),
sources the downstream W. An entry is eligible only once every member's W
has landed. `u_bq` (depth `BQ_DEPTH` = 64) holds members - 1 per downstream
AW, in the order B returns, for the B repeat.

## Parameters

| Parameter | Default | Bound in `mc_axi4_rec_plane` | Purpose |
|-----------|---------|------------------------------|---------|
| `NUM_ENTRIES` | 4 | `AGG_DEPTH` | slots per direction (design range 2..8) |
| `AXI_ID/ADDR/DATA/USER_WIDTH` | 8 / 32 / 64 / 1 | `IW` / `AW` / `DW` / `UW` | port widths |
| `AXI_BEATS_PER_BURST` | 2 | `AXI_BEATS_PER_BURST` (= `BURST_WORDS`) | beats per DRAM burst |
| `AGEW` | 6 | default | `AGG.age` width |
| `MW` | 3 | default | member count width |
| `BQ_DEPTH` / `WQ_DEPTH` | 64 / 8 | defaults | write side only |

: Table 2.27.2: Aggregation parameters (`mc_agg_wr.sv:50-59`, `mc_agg_rd.sv:43-50`)

## Control: the `AGG` CSR (0x07C)

| Field | Bits | Reset | Meaning |
|-------|------|-------|---------|
| `enable` | [0] | 1 | gather sub-burst transactions |
| `age` | [6:1] | 16 | cycles an entry may wait for members from its allocation (fixed reload; 0 = never wait) |
| `bypass_thresh` | [11:7] | 0 | an entry waits only while more than this many records of its direction are queued |
| `idle` | [15:12] | 2 | idle evict: an entry leaves once its direction's host channel has carried no request for this many cycles (0 = off) |

: Table 2.27.3: `AGG` register (`rtl/macro/pumice_csr.rdl`, `AGG @ 0x07C`; wired at `rtl/top/pumice_top.sv:511-514`)

**Backlog.** The plane counts its live records per direction each cycle,
registered (writes: schedulable or pending; reads: schedulable), and
compares the count with `bypass_thresh`, registered again
(`mc_axi4_rec_plane.sv:311-328`). The compare is done at the wider of the
count width and the 5-bit field (`BLW`): an earlier 6-bit cast truncated a
64-record count to 0, so a full pool read as no backlog (pumice ISSUE-030
follow-up, 2026-12-16).

## Counters

`agg_wr_merge_o` / `agg_rd_merge_o` (each wrapper's `dbg_merge_o`, one per
joining member) are counted in `pumice_core` into `stat_merge_o` /
`stat_rd_merge_o` when `AGG_DEPTH > 0` (`rtl/top/pumice_core.sv:814-830`),
read as `STORE_STATS_MERGE` (0x18C) and `STORE_STATS_RD_MERGE` (0x190).

## Verification

`common-ip/dv/tests/fub/test_mc_agg_cam.py`; formal
`formal/mc_common/mc_agg_wr` and `formal/mc_common/mc_agg_rd`.
