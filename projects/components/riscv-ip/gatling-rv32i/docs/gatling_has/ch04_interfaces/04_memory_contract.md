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

# Memory Contract

## One stage of latency, no wait

Every memory the barrel touches answers exactly one stage after it is asked, and nothing can make it wait:

| Memory | Request | Data | Provided by (board) |
|---|---|---|---|
| Instruction | F: `imem_ctx`, `imem_addr` | D: `imem_rdata` | `gatling_mem_bram` port A |
| Register file | D | X | `gatling_regfile` (inside the core) |
| Data | X: `dmem_req`, `dmem_ctx`, `dmem_addr`, `dmem_wstrb`, `dmem_wdata` | W: `dmem_rdata` | `gatling_mem_bram` port B |
| Xcell return | X: `xc_req` and the `xc_*` fields | W: `xc_rdata` (`xc_ok` in X) | `gatling_xcell` |

: Table 4.11: Request and data stages

A memory for gatling must keep this contract on both ports: a registered read whose output is the word for the previous clock's request, with no stall. `gatling_mem_bram` does it by registering both reads and by giving the core port B unconditionally. kestrel, single-cycle, has to stall a cycle on a block-RAM load; the barrel's stage boundaries are exactly the block RAM's latency, so nothing waits.

## Addressing

The context index travels with every request (`imem_ctx`, `dmem_ctx`). A memory system that gives each context its own image uses it as the bank index; one that shares a single image across contexts may ignore it. `dmem_addr` is word-aligned; the byte lanes are in `dmem_wstrb` (stores) and in the load's own offset, which the core applies to `dmem_rdata` in W. A load reads the whole word.

## Ordering

Within a context every access completes before the context's next instruction is fetched, so a context always sees its own stores, including on its next fetch (self-modifying code needs no FENCE.I). Between contexts there is no shared memory in the board build; an integrator that shares memory between contexts gets the rotation's order: one access per clock, in context order.
