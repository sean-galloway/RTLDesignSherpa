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

> **Status (2026-10-10): this block lives in common-ip now.** The RTL is `mc_axi4_plane`; its microarchitecture is owned by [common_mas mc_axi4_plane — AXI4 host interface and read-return ring](../../../../../common-ip/docs/common_mas/ch02_axi4_plane/01_mc_axi4_plane.md). This chapter keeps the pumice provenance and measured history; for current interfaces and parameters, read the common chapter.

# Read Data Path (`mc_dfi_rd_aligner` + `mc_rd_return_ring`)

**Modules:** `mc_dfi_rd_aligner.sv`, `mc_dfi_cdc.sv`, `mc_rd_return_ring.sv`, `mc_rd_intake.sv`, with `mc_rd_cmd_cam.sv` as the scheduling window
**Location:** `common-ip/rtl/fub/`
**Category:** FUB
**Parents:** `mc_dfi_2p1_plane` (aligner, CDC), `mc_axi4_plane` (ring, intake), `mc_storage_plane` (CAM)
**Status:** implemented

> The old single-block `rd_cl_aligner` / `rd_data_path_fub` no longer
> exists. The read data path is split across two clock domains:
>
> - `mc_dfi_rd_aligner` (`dfi_clk`, `u_rd` in `mc_dfi_2p1_plane`,
>   `mc_dfi_2p1_plane.sv:364-393`) drives `dfi_rddata_en` for each issued
>   READ and captures `dfi_rddata` words into the read CDC FIFO.
> - `mc_dfi_cdc` (`u_cdc`, `mc_dfi_2p1_plane.sv:240-281`) carries the words to
>   `aclk` in `u_rd_fifo`, a `gaxi_fifo_async` (synchronous FIFO when
>   `DFI_CDC_EN = 0`).
> - `mc_rd_return_ring` (`aclk`, `u_rd_ring` in `mc_axi4_plane`,
>   `mc_axi4_plane.sv:633-664`) is the outstanding-read buffer. Returns arrive
>   in *issue* order into the slot named by the read's ticket, and the ring
>   drains from its head in *AR* order. Detail in
>   [ch02/22](22_rd_return_ring.md).
> - `mc_rd_intake` (`u_rd_intake`, `mc_axi4_plane.sv:502-523`) merges the
>   ring's stream with snarf data by its AR-order FIFO and drives the AXI R
>   channel.
> - `mc_rd_cmd_cam` (`mc_storage_plane`) is the scheduling window only; its
>   entry frees the cycle the column issues ([ch02/04](04_rd_cmd_cam.md)).
>
> None of these has a datapath FSM: the aligner is a delay line plus
> counters, the ring is pointers plus per-slot ready bits.

---

## Purpose

The read data path is the miss path: reads that cannot be satisfied by a
snarf from the write CAM (see §17) go to DRAM. A read is admitted with a CAM
entry and a ring ticket in the same cycle, scheduled from the CAM, issued as a
column command, and from then on followed only by its ticket. The aligner
turns the PHY's `dfi_rddata` into a framed stream of DFI words, the CDC brings
it to `aclk`, the ring parks each burst in its ticket's slot, and the ring's
head releases bursts in AR order to the intake.

In `pumice_core` the DFI plane's read return lands on `w_ret_*`
(`{w_ret_last, w_ret_resp, w_ret_data}`, `pumice_core.sv:1230-1232`) and enters
`mc_axi4_plane` as `rd_dfi_ret_*` (`pumice_core.sv:750-754`). There is no read
data in `mc_storage_plane`.

**History.** Until 2026-09-08 `mc_rd_cmd_cam` was the reorder buffer: it held
each read's data in an SRAM (issue-order return fill, oldest-valid drain gated
on `r_ready`), so a CAM entry lived for the whole DRAM round trip and the CAM
depth was the in-flight limit. That capped board reads by Little's law at
roughly 180 MB/s; the ticketed return ring took them to ~572 MB/s. The DFI
aligner of that time was a single-window `S_IDLE` / `S_WAIT` / `S_EN` pacing
FSM with a pending-fire counter; it has since become the multi-outstanding
delay line described below.

---

## `mc_rd_return_ring` — ticketed return buffer (AR-order release; per-ID with `RD_PER_ID`)

FSM-free: a head / tail pointer pair, a per-slot ready bit and resp, an
issue-order ticket FIFO, a fetch pointer, and one BRAM
(`mc_rd_return_ring.sv:7-40`).

| Stage           | Mechanism | RTL |
|-----------------|-----------|-----|
| **allocate**    | the ticket is the tail slot, taken with the CAM insert in AR order; `alloc_ready_o = !full && !tail_pinned` | `mc_rd_return_ring.sv:144-154` |
| **issue**       | the CAM forwards the issued read's ticket into `u_issue_q` (`gaxi_fifo_sync`, depth `DEPTH`) | `:156-174` |
| **return fill** | each returned beat is written to `r_mem[ticket x beats + beat]` of the `u_issue_q` head; the last beat sets `r_ready` / `r_resp` and pops the FIFO. `dfi_ret_ready_o` = a ticket is waiting; the slot was allocated at admit, so the fill never waits on storage | `:176-187`, `:300-311`, `:381-384` |
| **fetch**       | a fetch pointer walks allocated slots in ring order and reads each complete slot's beats into a 2-deep prefetch skid (BRAM read latency exactly 1 cycle), so the next slot prefetches while the current one drains | `:189-259`, `:330-356` |
| **drain / free** | the skid head is the drain port (`drain_*`: data, resp, last); the head slot frees when its last beat is consumed | `:261-263`, `:358-361` |

Read combining (`RD_MERGE_EN`, 0 on the FPGA SKU) allocates a ticket as a
*shadow* of an unissued source: it is never issued or filled, becomes ready
when its source is, fetches the source's beats, and pins the source slot until
it has been fetched. `RET_BYPASS` / `RET_FALLTHRU` / `MERGE_MARK_REG` are
granite options; `mc_axi4_plane` defaults them to 0 and pumice does not set
them. `err_orphan_o` (a return with no ticket in flight, or an issue into an
empty ring) feeds `mc_ocelus_plane` as `dbg_ret_orphan_o` (`:386`).

### Ordering guarantee

AR order **is** ring order: tickets are allocated from the tail in AR order,
the fetch pointer and the head both advance in ring order, and a slot is
fetched only once `r_ready` (or its source's, for a shadow) is set. DRAM returns
arrive in issue order, which is why the fill is indexed by the issue-order
ticket FIFO rather than by position. The intake's order FIFO
(`ORDER_FIFO_DEPTH = RD_RET_DEPTH + 8`, `mc_axi4_plane.sv:517`) holds
`{source, AxLEN, id}` per admitted read, so it pairs each drained burst with
its R id and frames each read's AxLEN.

### Sizing

`RD_RET_DEPTH` (32 in pumice) is the in-flight read limit: 32 x 8 B per cycle
covers the ~27-cycle board round trip. The DFI plane is sized from it in
`pumice_core` (`pumice_core.sv:1204-1209`):
`RD_MAX_OUTSTANDING = RD_RET_DEPTH` for the aligner and
`RD_FIFO_DEPTH = RD_RET_DEPTH * BURST_WORDS` for the read CDC FIFO, because
the PHY return cannot be stalled.

---

## `mc_dfi_rd_aligner` — the DFI-domain endpoint

This FUB mirrors `mc_dfi_wr_serializer`. Its unit is the DFI word; it captures
`BL_WORDS` words per read and drives an `EN_CYC`-cycle enable window (both
`BURST_WORDS` in pumice). It has three concerns:

**1. Admission (multi-outstanding).** A read is admitted on
`op_valid_i && op_ready_o`, where `op_valid_i` is the command path's read fire
and `op_ready_o = r_outstanding < MAX_OUTSTANDING`
(`mc_dfi_rd_aligner.sv:97-107`). `mc_dfi_cmd_path` holds a READ while
`op_ready_o` is low (`rd_op_ready_i`), so the aligner never loses track of a
read; at `MAX_OUTSTANDING = RD_RET_DEPTH` it never deasserts in steady state.
`r_outstanding` counts up on admit and down on each read's last captured word
(`:213-226`).

**2. `dfi_rddata_en` window (stateless delay line).** Each admit is shifted
through `r_age` (`MAX_RDDATA_EN + EN_CYC` deep); the enable is high whenever any
admitted read is inside its own window
`[t_rddata_en, t_rddata_en + EN_CYC - 1]` cycles after admit
(`mc_dfi_rd_aligner.sv:109-132`). Any read cadence, contiguous or
tCCD-bubbled, is handled by construction; there is no FSM and no pending-fire
counter.

**3. Capture (credit-gated).** A `dfi_rddata_valid` word is captured only while
a read is outstanding **and** the enable-window credit is non-zero
(`:140-168`). The credit accrues one per enable cycle and is spent one per
captured word; it includes the current cycle's enable (combinational), because
under the a7 gated-read model data and enable arrive in the same cycle. Its job
is to reject the a7ddrphy preamble valid that arrives one cycle before the
window. The word goes out as `rd_data_o = dfi_rddata_i`,
`rd_resp_o = OKAY`, and `rd_last_o` on word `BL_WORDS - 1` (`:169-176`).
`rd_ret_busy_o` is "a read outstanding"; the scheduler plane synchronizes it to
`aclk`, and only the BANK_PICK core uses it (pumice's FR-FCFS build does not).

The PHY return has no backpressure: a word presented while the CDC FIFO is
full is lost. The sizing above makes that unreachable; a simulation assertion
and the `err_beat_lost_o` pulse (to `mc_ocelus_plane` as `rd_beat_lost_o`)
catch a sizing break (`:312-320`). A calibration sideband (`HAS_CAL_CAPTURE`,
armed by `cal_expect_i`) captures one word for the training plane's DQ
calibration (`:178-211`).

---

## Block Pipeline View

### Figure 2.4: Read data path: DFI aligner, CDC, ticketed return ring, R per AXI ID or in AR order

![Read Data Path — DFI en-window aligner, CDC, ticketed return ring, R per AXI ID or in AR order](../assets/graphviz/16_rd_data_path.png)

**Source:** [16_rd_data_path.dot](../assets/graphviz/16_rd_data_path.dot)

---

## `mc_rd_return_ring` interface

| Signal group | Dir | Description |
|--------------|-----|-------------|
| `alloc_valid_i` / `alloc_ready_o` / `alloc_ticket_o` | in / out | Ticket = tail slot, with the CAM insert (`ar_push_valid && rd_cam_ins_ready`) |
| `alloc_merge_i` / `alloc_src_i` | in | Allocate as a shadow of `alloc_src_i` (read combining; 0 without it) |
| `issue_valid_i` / `issue_ready_o` / `issue_ticket_i` | in / out | Issued read's ticket from the CAM (`rd_iss_*`) into `u_issue_q` |
| `dfi_ret_valid_i` / `dfi_ret_ready_o` + `{data, resp, last}` | in / out | Return beats, issue order; ready while a ticket is waiting |
| `drain_valid_o` / `drain_ready_i` + `{data, resp, last}` | out / in | AR-order stream to `mc_rd_intake` |
| `occ_o`, `busy_o`, `err_orphan_o` | out | Occupancy (unused), busy, contract-break pulse |

`mc_rd_return_ring.sv:77-123`. The ring carries no AXI id: the intake's order
FIFO does.

---

## `mc_dfi_rd_aligner` interface

| Signal              | Dir | Description                                       |
|---------------------|-----|---------------------------------------------------|
| `t_rddata_en_i`     | in  | RD command to `dfi_rddata_en` delay (`PHY_TIMING` CSR) |
| `op_valid_i` / `op_ready_o` | in / out | Read admission from `mc_dfi_cmd_path` / outstanding limit |
| `dfi_rddata_en_o`   | out | Enable window, all phases                         |
| `dfi_rddata_i` / `dfi_rddata_valid_i` | in | PHY read data                         |
| `rd_valid_o` / `rd_ready_i` + `rd_{data,resp,last}_o` | out / in | Captured words into the read CDC FIFO |
| `cal_expect_i` / `cal_data_o` / `cal_valid_o` | in / out | Calibration capture sideband      |
| `rd_ret_busy_o`     | out | A read is outstanding                             |
| `err_beat_lost_o`   | out | A word was presented while the FIFO was full      |

`mc_dfi_rd_aligner.sv:52-93`. The DBI ports are tied off in the 2.1 plane.

---

## `mc_dfi_rd_aligner` parameters

| Parameter         | Default | Effect                                     |
|-------------------|---------|--------------------------------------------|
| `DFI_DATA_WIDTH`  | 128     | DFI-word width                             |
| `DFI_RATE`        | 2       | Phases per DFI word (`= DFI_EN_WIDTH`, `DFI_VALID_WIDTH`) |
| `BL_WORDS`        | 4       | DFI words captured per read; pumice `BURST_WORDS` |
| `EN_CYC`          | `BL_WORDS` | Enable-window width (DQ occupancy of one read); the plane's `RD_EN_CYC` defaults to `BL_WORDS` |
| `MAX_OUTSTANDING` | 8       | Outstanding-read tracking depth; pumice `RD_RET_DEPTH` (32) |
| `RDEN_W`          | 8       | Width of `t_rddata_en_i`                   |
| `HAS_CAL_CAPTURE` | 1       | Calibration sideband (2.1 plane)           |
| `HAS_DBI`         | 0       | Read DBI (DFI 4.0 only)                    |

`mc_dfi_rd_aligner.sv:38-51`.

---

## Out-of-Order Completion (across AXI IDs)

AXI requires reads of one id to complete in order and lets different ids
complete out of order. The scheduler may issue reads in any order (row hits
first). What the R channel sees depends on `RD_PER_ID`:

- **`RD_PER_ID = 1`, the pumice default (`!HAS_SNARF`, TASK-063 round 7).**
  The ring (`mc_rd_return_ring_id`) releases a read as soon as its data is
  complete and every older read of its id has left; the intake frames R from
  the metadata drained with each beat. Same-id order and each burst's
  sub-read order are exact, and the sub-reads of different ids may interleave
  on R, one sub-read's beats contiguous. AXI4 allows it, and the Micro
  Architect ruled it the pumice contract. See [ch02/22](22_rd_return_ring.md).
- **`RD_PER_ID = 0` (and the snarf research configuration).** The ring
  releases in AR order across all ids, and the intake echoes each burst's id
  from its order FIFO; cross-id reordering is not used on R.

The sections above describe the AR-order ring; the per-ID ring keeps its
allocation, fill, BRAM and skid and changes only the release.

---

## Verification Notes (cocotb test plan)

| Scenario                                                                 | What it proves                              |
|--------------------------------------------------------------------------|---------------------------------------------|
| Insert AR, issue, DFI return, drain: BL burst round-trips                | Full miss-path smoke                        |
| Returns in issue order land in their tickets' slots                      | Ticket-indexed return fill                  |
| Out-of-AR-order issue, AR-order R release (`RD_PER_ID = 0`)              | Ring ordering guarantee                     |
| Out-of-AR-order issue, per-ID release (`test_pumice_top_rd_per_id`, 4 types x 4 cores incl. `ar_order`) | Same-id order, sub-read interleave across ids |
| Head slot not yet returned stalls the drain while later slots are ready  | Ready-gated fetch                           |
| `RD_RET_DEPTH` reads in flight: allocation backpressures the AR channel  | In-flight limit at the ring, not the CAM    |
| DFI aligner `t_rddata_en` sweep (0, 1, N); enable at admit+`t_rddata_en` | Read-latency window alignment               |
| Back-to-back and tCCD-bubbled read fires                                 | Delay-line enable windows, no lost window   |
| PHY preamble valid one cycle before the window                           | Credit gate rejects it, framing intact      |
| `rd_last_o` on DFI word `BL_WORDS-1`                                      | Word counter / burst boundary               |
| Read combining: two same-id reads of one unissued burst                  | Shadow ticket, one burst returned twice     |

---

## Open Questions / Future Work

- **DFI rddata error propagation.** `rd_resp_o` is fixed OKAY; the PHY has no
  rddata-error input wired, so AXI `rresp` from DRAM is always OKAY.
