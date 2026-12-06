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

# AXI4 Front End and the CAM Store

The host side is two common planes on `aclk`: `mc_axi4_plane` terminates the
AXI4 channels and maps addresses, and `mc_storage_plane` holds the pooled CAM
store the FR-FCFS core schedules from. Both are built and wired in scoria
(`scoria_core.sv:571`, `:699`); nothing about DDR3 reaches them except
geometry parameters. The descriptor seam between them is specified in the
common HAS (chapter 2) and their internals in the common MAS (chapters 2 and
3). This chapter records what scoria configures.

## `mc_axi4_plane`

- **Split and chop.** `mc_wr_splitter` and `mc_axi_burst_chopper` cut host
  bursts at DRAM-burst boundaries, so every descriptor is one BL8 column
  access: 8 device beats of 32 bits, 32 bytes, which at `DFI_RATE = 4` and a
  64-bit DFI phase is one DFI word.
- **Intakes.** `mc_wr_intake` and `mc_rd_intake` decode each descriptor with
  `mc_addr_mapper` and push it across the seam.
- **Return ring.** `mc_rd_return_ring` hands each read a ticket in AR order at
  insert; returned beats land in the ticket's slot in issue order and drain in
  AR order. The ring decouples reads in flight (`RD_RET_DEPTH`, 32) from CAM
  depth.
- **Snarf.** A read that hits an unscheduled same-ID write is served from the
  write CAM. The match includes the AXI ID: the family never combines across
  IDs.

### Address mapping

One runtime knob, `ADDR_MAP.bank_lsb`, places the bank field in the
byte-stripped word address; the column splits around it and the row and rank
stay put. `ADDR_MAP.hash_en` / `hash_seed` add an XOR fold of row bits into
the bank. Software keeps `log2(DRAM_BL) <= bank_lsb <= COL_WIDTH` (3 to 10 on
the Genesys 2) so a burst stays in one bank. The function and its classic
settings are in the pumice HAS (Chapter 3.1) and unchanged here.

## `mc_storage_plane`

The pooled CAM store: `mc_wr_data_cam` (commands plus write data) and
`mc_rd_cmd_cam` (read commands), `NUM_ENTRIES` per direction. It presents the
per-entry schedulable vectors (valid, bank, row, column, age, QoS) the FR-FCFS
core reads every cycle, and retires entries on the fire handshakes.

| Knob | pumice | Scoria | Note |
|------------------------|------------------------|-------------------------------|-----------------------|
| `NUM_ENTRIES` | 16 (MC-031, `pumice_core.sv:57`) | 16 on the board build (`SCORIA_G2_NUM_ENTRIES`, `scoria_pkg.sv:50`); simulation default 8 (`scoria_core.sv:95`) | per direction |
| `WR_MERGE_EN` / `RD_MERGE_EN` | pumice SKU choice | 0 / 0 (`scoria_core.sv:138-139`) | combining off; when on, the merge matches the AXI ID |
| `HAS_SNARF`, `NARROW_EN` | 1, 1 | 1, 1 (`scoria_core.sv:136-137`) | the old scoria build's research defaults |
| `WR_B_AW_ORDER` | 1 | 1 (`scoria_core.sv:140`) | B responses in AW order (pumice BUG-034: FR-FCFS commits across banks) |
| head records for BANK_PICK | emitted by the storage plane | emitted by the storage plane (`scoria_core.sv:798-801`), read only when `SCHED_CORE = BANK_PICK` | Chapter 2.5 |

: Storage knobs

**Store naming.** This is the pooled CAM store. Gabbro's per-bank FIFO store
(`mc_bank_fifo_store`) is a different structure and is not used by scoria.

## The host width wrapper

`scoria_top_geared` lets the host AXI data width differ from the DFI word by
inserting the repository's formally verified AXI width converters; at equal
widths it is bit-identical to `scoria_top`. Built.

## Status visible to software

`STATUS.init_done`, the `ADDR_MAP` fields, and (from the storage plane)
`STORE_STATS_MERGE` / `STORE_STATS_RD_MERGE` at `0x18C` / `0x190`, as pumice
has them (`scoria_top.sv:329-330`). Both read 0 while combining is off.
