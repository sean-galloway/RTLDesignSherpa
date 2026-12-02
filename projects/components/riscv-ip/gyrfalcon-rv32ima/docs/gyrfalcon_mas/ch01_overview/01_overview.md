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

# Overview

## The machine

![The gyrfalcon machine](../assets/graphviz/gyrfalcon_machine.png)

**Source:** [gyrfalcon_machine.dot](../assets/graphviz/gyrfalcon_machine.dot). Every box is built (stages 1-6); the head A unit exists only with `A_EXT = 1`, and the I\$ and amber stand behind the two ports in the cached build (`gyrfalcon_top`).

An instruction flows down the center column in program order (fetch, the two-slot fetch buffer, decode / rename / dispatch two a cycle, the ROB), waits in a reservation station, executes out of order in ALU0, ALU1 or the LSU, broadcasts its result on a CDB into the PRF, and climbs back to the ROB as a completion. The head of the ROB commits in program order; a committed store drains to the data port from the store buffer.

## Blocks

| Block | File | Role | Status |
|-------|------|------|--------|
| `gyrfalcon_core` | `rtl/top/gyrfalcon_core.sv` | Fetch pair and buffer, two-wide decode / rename / dispatch, the two ALU execute stages, the M unit, the CDB and completion muxes, the head CSR unit, dual commit, RVFI; the predictor's fetch, the checkpoint ring and the restore | Built (1-4) |
| `gyrfalcon_rename` | `rtl/fub/gyrfalcon_rename.sv` | Speculative and committed maps, the free list, busy bits; two renames with the intra-pair bypass; branch checkpoints | Built (1, 3, 4) |
| `gyrfalcon_rob` | `rtl/fub/gyrfalcon_rob.sv` | Reorder buffer; two allocations, two head views; prediction fields, tail restore | Built (1, 3, 4) |
| `gyrfalcon_rs` | `rtl/fub/gyrfalcon_rs.sv` | Reservation station (three instances); two insert ports; younger-entry kill | Built (1, 3, 4) |
| `gyrfalcon_lsu` | `rtl/fub/gyrfalcon_lsu.sv` | Store buffer, address stage, load writeback, drain; restore kill; the data-port handshake and the uncached window | Built (1, 4, 5) |
| `gyrfalcon_prf` | `rtl/fub/gyrfalcon_prf.sv` | Physical register file | Built (1) |
| `gyrfalcon_pkg` | `rtl/includes/gyrfalcon_pkg.sv` | Exception codes, recovery modes, serializing kinds | Built (1) |
| `rv32i_decode`, `rv32i_imm_gen`, `rv32i_alu`, `rv32_csr` | common-rv32i | Shared | Built (1) |
| `rv32_mdu` | common-rv32i | M unit (divider) | Built (2) |
| `rv32_bpred` | common-rv32i | Branch predictor, `FETCH_W = 2` | Built (4) |
| `gyrfalcon_top` | `rtl/top/gyrfalcon_top.sv` | The cached build: the core, the caches, the CLINT, the uncached port and the fabric | Built (5) |
| `rv32_icache` (`PC_FREE = 1`), amber, `rv32_clint`, `rv32_uc_axi`, `rv32_axi4_arb` | common-rv32i / cache-ip | Caches and fabric | Built (5) |

: Blocks

## Sizes

| Structure | Size | Parameter | Row |
|-----------|------|-----------|-----|
| Dispatch / commit width | 2 (stage 3; 1 builds the scalar A/B) | `DISPATCH_W`, `COMMIT_W` | G10 |
| Physical registers | 64 = 32 + `ROB_ENTRIES` | `NUM_PREGS` | G3 |
| ROB | 32 | `ROB_ENTRIES` | G4 |
| ALU0, ALU1 stations | 4 each | `RS_ALU_ENTRIES` | G11 |
| LS station | 6 | `RS_LS_ENTRIES` | G11 |
| Store buffer | 8 | `SB_ENTRIES` | G14 |
| CDBs | 2 | fixed | G5 |
| Checkpoints | 4 | `NUM_CKPT` | G13 |
| BTB / BHT | 32 / 256 | `BTB_ENTRIES`, `BHT_ENTRIES` | G12, P5 |

: Structure sizes

**Sizing invariant** (PRD §4.1): `NUM_PREGS = 32 + ROB_ENTRIES`. x0 maps permanently to p0 and the other 31 architectural registers hold 31 physical registers, so `ROB_ENTRIES` registers are free in the committed state; each ROB entry allocates at most one. The free list therefore cannot run out before the ROB does, and the free-list-empty stall in dispatch is a backstop that the invariant makes coincide with ROB-full (the stage-1 rename suite reaches exactly that state). `gyrfalcon_rename` fails elaboration if the invariant is broken.

## Stage-1 timing at a glance

| Cycle | Fetch | Dispatch | Station | Execute | CDB | ROB |
|-------|-------|----------|---------|---------|-----|-----|
| t | PC -> word | | | | | |
| t+1 | | decode, rename, allocate | entry written at the edge | | | entry allocated |
| t+2 | | | select (operands from the PRF or a CDB) | | | |
| t+3 | | | | ALU | result, tag | completion |
| t+4 | | | | | | commit (if at the head) |

: An independent ALU op, cycle by cycle

A load spends two cycles in the LSU (address stage A, writeback stage B) where an ALU op spends one in execute. A dependent ALU op issues one cycle after its producer.
