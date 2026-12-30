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

# Host Side and Store: `mc_axi4_plane` and `mc_store_bank_fifo` as diorite builds them

## Purpose

This chapter says what diorite sets on the two blocks that face the host: the
axi4-plane (`mc_axi4_plane`, shared chapter
[The axi4-plane](../../shared_mas/ch_axi4_plane/01_axi4_plane.md)) and the
storage-plane (`mc_store_bank_fifo`, shared chapter
[The storage-plane](../../shared_mas/ch_store_bank_fifo/01_store.md)). Their
internals (how the plane turns AXI bursts into records, how the return ring
orders reads, how the bank queues keep their slots and ages) are the shared
chapters'. diorite builds exactly one axi4-plane and exactly one store: the
per-bank FIFO store, with its pool age on.

## The axi4-plane and the store in the core

### Figure 6.1: mc_axi4_plane and mc_store_bank_fifo in diorite_core: record interface down, read data back into the return ring

![mc_axi4_plane and mc_store_bank_fifo in diorite_core](../assets/graphviz/46_diorite_axi4_plane_context.png)

**Source:** [46_diorite_axi4_plane_context.dot](../assets/graphviz/46_diorite_axi4_plane_context.dot)

Read the centre column top to bottom: the core's 256-bit AXI channels enter the
axi4-plane, which writes one record per DRAM burst into the store and gets back
the write completion and the read-issue ticket; the store hands head and head2
records to the scheduler, which hands the DDR command word on. The green path
on the right is the read return: the DFI plane's read words enter the plane's
return ring and leave as AXI R beats. The address-map register and the event
outputs are sideband.

## What diorite sets on `mc_axi4_plane`

The instance is `u_axi_plane` (`diorite_core.sv:553-574`).

| Parameter | Value in diorite | Note |
|---|---|---|
| `AXI_ID_WIDTH`, `AXI_ADDR_WIDTH`, `AXI_DATA_WIDTH`, `AXI_USER_WIDTH` | 8, 32, `DW` 256, `UW` 1 | the core-side width; the host user width of the top is not carried |
| `NUM_RANKS`, `NUM_BANKS`, `ROW_WIDTH`, `COL_WIDTH` | 1, 16, 15, 10 | the geometry |
| `BYTE_OFFSET_WIDTH` | 2 | `$clog2(DRAM_DEVICE_WIDTH / 8)` |
| `HAS_BG` | 0 | the bank group is folded into the 4-bit bank index (Chapter 5); the plane's own BG field would be dropped by the intake and alias addresses (MC-066) |
| `AXI_BEATS_PER_BURST` | `BURST_WORDS` = 1 | one 256-bit AXI beat is one DRAM burst, so a record is one beat |
| `NUM_ENTRIES` | 16 | pool entries per direction |
| `RD_RET_DEPTH` | 32 | return-ring depth |
| `RD_RETURN_RING` | 1 | the single return ring |
| `RD_RET_BYPASS`, `RD_RET_FALLTHRU` | 1, 1 | `DIORITE_RD_RET_BYPASS`, `DIORITE_RD_RET_FALLTHRU` (carried from gabbro) |
| `AGG_DEPTH` | 0 | the aggregation buffer is not built: no combining |
| `NARROW_EN` | 0 | no narrow-burst support (`NARROW_EN` parameter, default 0) |
| `SKID_DEPTH_R`, `SKID_DEPTH_W` | 2, 2 | `AXI_SKID_DEPTH` |

: Table 6.1: `mc_axi4_plane` parameters as diorite sets them

The aggregation ports are tied off (`agg_enable_i` 1'b0, the age, bypass and
idle inputs 0, the merge outputs open; `:566-573`), so the store merge
statistics read 0 and `STORE_STATS_MERGE` / `STORE_STATS_RD_MERGE` are
constants on diorite. The plane's event outputs (`ev_aw_stall`, `ev_ar_stall`,
ring full, return orphan) go to the Ocelus plane, which is not built by
default.

## What diorite sets on `mc_store_bank_fifo`

The instance is `g_fifo_store.u_fifo_store` (`diorite_core.sv:673-678`). The
generate branch raises an `$error` if the scheduler core is not BANK_PICK, and
the other store backend (`STORE_BACKEND` 0, `mc_xddr2_entry_store`) is
archived: `g_no_store` raises an `$error`.

### Figure 6.2: mc_store_bank_fifo at diorite's parameters: pool 16 per direction, 16 bank queues per direction 8 deep, head and head2 records out

![mc_store_bank_fifo at diorite's parameters](../assets/graphviz/51_diorite_store_instance.png)

**Source:** [51_diorite_store_instance.dot](../assets/graphviz/51_diorite_store_instance.dot)

Read the right column top to bottom: the write and read records enter the
pool's slot tables, the bank queues hold a slot index per bank (each entry
with its age), and the front two entries of each queue are the head and head2
records the scheduler sees. The left column is the write data: a 16-word
buffer that releases data to the DFI plane when the scheduler commits the
write.

| Parameter | Value in diorite | Note |
|---|---|---|
| `NUM_ENTRIES` | 16 | pool: 16 write slots and 16 read slots, one slot per DRAM burst |
| `BANK_FIFO_DEPTH` | 8 | each queue is 8 deep |
| `NUM_QUEUES` | 0 (`STORE_QUEUES`) | 0 means one queue per bank: 16 write and 16 read queues |
| `HEAD2_EN` | 1 | the second head record per bank is exposed |
| `BANK_CAP_MIXED` | 6 | mixed-direction cap per bank |
| `HAS_AGE` | 1 | the pool age (`SCHED_POLICY.age_thresh` reset 4) |
| `WR_DATA_BUF_WORDS` | 16 | `DIORITE_WR_DATA_BUF_WORDS`: one 256-bit word per burst |
| `HEAD_BYPASS`, `AR_DIRECT`, `POP_REG` | 1, 1, 0 | `DIORITE_STORE_HEAD_BYPASS`, `_AR_DIRECT`, `_POP_REG` |
| `AXI_BEATS_PER_BURST` | 1 | `BURST_WORDS` |
| `RD_RET_DEPTH` | 32 | |

: Table 6.2: `mc_store_bank_fifo` parameters as diorite sets them (`diorite_core.sv:678-698`)

The store's per-entry vectors that belong to the FR-FCFS core
(`w_wr_sch_v`, `_bank`, `_older`, ...) are tied to 0; the scheduler's BANK_PICK
branch sinks them (`:757-773`). The store feeds the scheduler 16 times
{`wr_head`, `wr_head2`, `rd_head`, `rd_head2`} and the write-data commit path
to the DFI plane (`wr_cm_rd_*`, `:749-753`); `age_evt_o` feeds the pool-age
counters when they are built.

### Pool size and queue depth

The pool is 16 entries per direction against granite's 8
(`CFG_NUM_ENTRIES` 16, a DRIFT line in `diorite_sched_cfg.svh`), and each of
the 16 queues is 8 deep. The pool is 16 and not larger because DDR4 revisits a
bank no faster than DDR3 in controller cycles, so diorite starts from gabbro's
pool and queue depth; a 16-bank device has twice gabbro's queues on the same
pool, and the settings-file comment records that it may need 32. This has not
been measured on DDR4 and is to be priced in the model first (memory-controllers
MC-065). No bandwidth, latency or area number exists for diorite.

## Open questions and stale comments

- Pool 16 against queues 8 deep on 16 banks (MC-065): not measured on DDR4.
- `NARROW_EN` 0: a narrow AXI burst is not supported by this build. Whether the
  host in a first diorite board build needs it is not decided.
