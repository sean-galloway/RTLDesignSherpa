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

# gatling_mem_bram Port Specification

**Module:** `rtl/fub/gatling_mem_bram.sv`

`gatling_mem_bram` is the board's memory system: one program/data bank per context in one true-dual-port block RAM, an AXI4-Lite loader, per-context run control and per-context status registers (address map: Table 3.7). It is derived from `kestrel_mem_bram`, widened to `NUM_HARTS` contexts. All ports are synchronous to `aclk`.

## Parameters

| Parameter | Type | Default | Description |
|---|---|---|---|
| `NUM_HARTS` | `int` | `4` | Contexts: one bank, one run bit, one status block each. 4..16 (the per-context register block holds 16), checked at elaboration |
| `AXIL_ADDR_WIDTH` | `int` | `18` | The top bit selects registers; the bank field must fit below it (checked at elaboration) |
| `AXIL_DATA_WIDTH` | `int` | `32` | Data width |
| `MEM_WORDS` | `int` | `4096` | Words per context (16 KB) |
| `SKID_DEPTH_AW`, `_W`, `_B`, `_AR`, `_R` | `int` | 2, 2, 2, 2, 4 | Skid depths of the AXI4-Lite leaves |

: Table 4.9: gatling_mem_bram parameters

## Ports

| Group | Ports | Dir | Contract |
|---|---|---|---|
| Clock, reset | `aclk`, `aresetn` | in | `aresetn` is used as given (synchronize it upstream) |
| AXI4-Lite slave | `s_axil_aw*`, `s_axil_w*`, `s_axil_b*`, `s_axil_ar*`, `s_axil_r*` | in / out | Loader and registers. Every response is OKAY. A write to a running context's bank is acknowledged and dropped |
| Fetch | `imem_ctx`, `imem_addr` -> `imem_rdata` | in / out | Port A: the word at {ctx, addr[IDX_W+1:2]} the next clock, every clock |
| Data | `dmem_req`, `dmem_ctx`, `dmem_addr`, `dmem_wstrb`, `dmem_wdata` -> `dmem_rdata` | in / out | Port B, owned by the core whenever `dmem_req` is high; byte-lane writes; the word the next clock |
| Run | `hart_run[NUM_HARTS-1:0]` | out | CTRL's run bits, to the core |
| Core status | `halted`, `halt_cause`, `rvfi_valid`, `rvfi_ctx`, `rvfi_rd_addr`, `rvfi_rd_wdata` | in | From the core: latched into STATUS, counted into INSTRET, x3 writes into GP |
| Status out | `o_run`, `o_halted` | out | `run_q`, and the latched halt bits (for LEDs) |

: Table 4.10: gatling_mem_bram ports

## Port notes

- **The core always wins port B.** A loader write waits (W is held off) and an AXI4-Lite read waits (AR is held off) while the core has a data access. Port A is the core's alone, so the fetch never waits either.
- **A store and a fetch never meet.** They belong to different contexts (X and F), so to different banks.
- **A context's bank is its whole address space**: the bank index is the context, never an address bit.
