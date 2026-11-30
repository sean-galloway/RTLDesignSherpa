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


# merlin_hazard

## Responsibility

`merlin_hazard` (`rtl/fub/merlin_hazard.sv`) is the forwarding and load-use unit. It is purely combinational, has no parameters and no clock. It computes:

- `fwd_a` / `fwd_b`: which producer each operand takes (EX/MEM wins over MEM/WB; x0 never);
- `stall_ifid`: the load-use stall, which `merlin_core` names `stall_lu`;
- `flush_ifid` / `flush_idex`: the EX redirect broadcast to the two youngest registers.

The load-to-branch stall, the select register and the composition of the effective flushes are in `merlin_core`, not here (Figure 4.4).

## Ports and merlin_core Connections

| Port | Dir | Width | Description | Driven by (`merlin_core.sv:355-374`) |
|------|-----|-------|-------------|--------------------------------------|
| `id_rs1_addr`, `id_rs2_addr` | in | 5 | Sources for the load-use compare | `id_ex_d.rs1_addr`, `.rs2_addr` (the ID instruction's fields) |
| `id_rs1_used`, `id_rs2_used` | in | 1 | The ID format reads the field as a register | `f_reads_rs1(id_opcode)`, `f_reads_rs2(id_opcode)` |
| `fwd_rs1_addr`, `fwd_rs2_addr` | in | 5 | Sources for the forwarding compare | `id_ex_d.rs1_addr`, `.rs2_addr` |
| `idex_rd_addr` | in | 5 | Destination of the instruction in EX | `id_ex_q.rd_addr` |
| `idex_is_load` | in | 1 | A valid load is in EX | `id_ex_q.dmem_req & ~dmem_we & valid` |
| `exmem_rd_addr` | in | 5 | "EX/MEM" producer | `id_ex_q.rd_addr` (the instruction now in EX) |
| `exmem_rd_wen` | in | 1 | Its write enable | `id_ex_q.rd_wen & id_ex_q.valid` |
| `memwb_rd_addr` | in | 5 | "MEM/WB" producer | `ex_mem_q.rd_addr` (the instruction now in MEM) |
| `memwb_rd_wen` | in | 1 | Its write enable | `ex_mem_q.rd_wen & ex_mem_q.valid` |
| `ex_flush` | in | 1 | Taken redirect in EX | `ex_flush` |
| `fwd_a`, `fwd_b` | out | 2 | `FWD_IDEX` 00, `FWD_EXMEM` 01, `FWD_MEMWB` 10 | -> `id_fwd_a`, `id_fwd_b` |
| `stall_ifid` | out | 1 | Load-use stall | -> `stall_lu` |
| `flush_ifid`, `flush_idex` | out | 1 | `= ex_flush` | -> effective flushes |

: merlin_hazard ports

The port names describe the unit as if it compared EX-stage sources with the current EX/MEM and MEM/WB producers. merlin drives it one stage early instead: the sources of the instruction in ID against the instructions now in ID/EX and EX/MEM, which are the ones that will be in EX/MEM and MEM/WB when the consumer reaches EX. Every pipeline register advances together (only `mem_wait` holds them, and it holds the select register too), so the registered select equals the one an EX-stage compare would have made. When the consumer is held in ID by an interlock, ID/EX takes a bubble and the select is recomputed the next cycle against the advanced pipeline.

## Behavior

```systemverilog
// merlin_hazard.sv:89-104 (fwd_b is the same on rs2)
if      ((exmem_rd_addr != 0) && exmem_rd_wen && (exmem_rd_addr == fwd_rs1_addr)) fwd_a = FWD_EXMEM;
else if ((memwb_rd_addr != 0) && memwb_rd_wen && (memwb_rd_addr == fwd_rs1_addr)) fwd_a = FWD_MEMWB;
else                                                                                fwd_a = FWD_IDEX;

// merlin_hazard.sv:109-112
stall_ifid = idex_is_load && (idex_rd_addr != 0) &&
             ((id_rs1_used && (idex_rd_addr == id_rs1_addr)) ||
              (id_rs2_used && (idex_rd_addr == id_rs2_addr)));
```

The forwarding selects are not qualified by `id_rs*_used`: a select on an operand the instruction does not read steers a value nowhere. The load-use stall is qualified, so the immediate bits in the rs1 / rs2 fields of LUI, AUIPC and JAL, and in the rs2 field of an I-type, never stall (merlin ISSUE-001, closed 2026-11-28). The stall takes no `rd_wen`: every RV32I load writes rd, and `idex_is_load` already carries `valid` (the port was removed in merlin TASK-002).

The decision tables for `fwd_a` and `stall_lu`, with their invariants and the derived minimal cover, are sheets `D fwd select` and `D load-use` of `docs/merlin_signal_contracts.xlsx`. The `stall_lu` cover equals the RTL.

---

**Last Updated:** 2026-11-29
