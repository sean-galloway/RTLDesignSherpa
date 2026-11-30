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


# System Overview and Context

## Place in the Falcon Suite

| Rung | Core | Organization | What it adds |
|------|------|--------------|--------------|
| 1 | kestrel | Single cycle | RV32I, the halt contract, RVFI |
| 2 | **merlin** | **Five-stage pipeline** | **Pipeline registers, forwarding, interlocks, flushes** |
| 3 | peregrine | merlin's pipeline extended | Branch predictor, machine-mode traps and CSRs, M unit, caches |
| 4 | gyrfalcon | Out of order | Rename, reorder buffer, reservation stations |

: The falcon ladder (garuda, planned, sits above gyrfalcon; gatling is not a ladder rung)

## System Context

### Figure 2.1: merlin_core in a system

![System context](../assets/graphviz/merlin_system_context.png)

**Source:** [merlin_system_context.dot](../assets/graphviz/merlin_system_context.dot)

The core has one clock, one active-low reset, an instruction port that reads every cycle, a data port with a request and byte strobes, a single hold input (`mem_wait`) for both ports, a halt output with a cause, and the RVFI retire channel. There is no bus protocol: an integrator who needs one wraps the ports, as peregrine's top does.

## Pipeline at a Glance

### Figure 2.2: merlin_core pipeline

![merlin_core pipeline](../assets/graphviz/merlin_pipeline.png)

**Source:** [merlin_pipeline.dot](../assets/graphviz/merlin_pipeline.dot)

| Stage | Work |
|-------|------|
| IF | The PC addresses the instruction memory |
| ID | Decode, immediate, register read; hazard detection |
| EX | ALU, branch compare and redirect, forwarding |
| MEM | Data memory request; store byte lanes |
| WB | Load data aligned; register written; halt decided; RVFI retire |

: The five stages

Boundary-visible consequences of the pipeline:

- One instruction retires per cycle when nothing stalls.
- A taken branch, JAL or JALR costs two cycles; a load whose result is used by the next instruction costs one; a load feeding a branch or JALR costs up to two (Performance).
- An instruction is fetched (`imem_addr`) four cycles before it retires, and the data access of a load or store is issued one cycle before it retires.
- Halt is decided in WB, so the halting instruction is the last to retire and nothing behind it writes a register or memory.

---

**Last Updated:** 2026-11-29
