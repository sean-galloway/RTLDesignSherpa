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


# Integration Guide

## Filelists

Give a simulator, synthesis or formal flow `rtl/filelists/top/merlin_core.f`. It is the complete compile closure of `merlin_core` and never hand-lists another area's sources:

| Included | From |
|----------|------|
| `reset_defs.svh` | `rtl/amba/filelists/reset_defs.f` |
| `reset_sync` | `rtl/cdc/filelists/reset_sync.f` |
| `rv32i_pkg`, `rv32i_alu`, `rv32i_imm_gen`, `rv32i_decode` | `$RV32I_COMMON_ROOT/rtl/filelists/` |
| `kestrel_regfile` | `$KESTREL_ROOT/rtl/filelists/fub/kestrel_regfile.f` |
| `merlin_pkg`, the four pipeline registers, `merlin_hazard` | `$MERLIN_ROOT/rtl/filelists/fub/merlin_fubs.f` |
| `merlin_core.sv` | |

: merlin_core.f closure

`$REPO_ROOT`, `$MERLIN_ROOT`, `$RV32I_COMMON_ROOT` and `$KESTREL_ROOT` are set by `env_python`. `rtl/filelists/merlin_all.f` adds every common-rv32i block, including the ones only peregrine and gyrfalcon use. No defines are required.

## Instantiation

```systemverilog
merlin_core #(
    .RESET_ADDR     (32'h0000_0000)
) u_merlin (
    .clk            (clk),
    .rst_n          (rst_n),
    .mem_wait       (mem_wait),
    // instruction port: connect imem_addr (combinational memory) or
    // imem_addr_next (registered-read memory)
    .imem_addr      (imem_addr),
    .imem_addr_next (imem_addr_next),
    .imem_rdata     (imem_rdata),
    // data port: registered read, dmem_req as read enable
    .dmem_req       (dmem_req),
    .dmem_addr      (dmem_addr),
    .dmem_rdata     (dmem_rdata),
    .dmem_wstrb     (dmem_wstrb),
    .dmem_wdata     (dmem_wdata),
    .halt           (halt),
    .halt_cause     (halt_cause),
    // RVFI: leave open in a product build, connect to a monitor in DV
    .rvfi_valid     (), .rvfi_order     (), .rvfi_pc_rdata  (),
    .rvfi_pc_wdata  (), .rvfi_insn      (), .rvfi_trap      (),
    .rvfi_rs1_addr  (), .rvfi_rs2_addr  (), .rvfi_rs1_rdata (),
    .rvfi_rs2_rdata (), .rvfi_rd_addr   (), .rvfi_rd_wdata  (),
    .rvfi_mem_addr  (), .rvfi_mem_rmask (), .rvfi_mem_wmask (),
    .rvfi_mem_rdata (), .rvfi_mem_wdata ()
);
```

## Connecting Memories

- **Instruction memory.** Combinational: address it with `imem_addr`. Block RAM with a registered read: address it with `imem_addr_next`, enable it every cycle (or with `~mem_wait`, which leaves the address unchanged anyway).
- **Data memory.** Block RAM with a registered read, read enable `dmem_req`, write enable `dmem_req & dmem_wstrb[i]` per byte lane, address `dmem_addr[N:2]`.
- **One array for both** (von Neumann behind the Harvard ports): a true dual-port RAM, port A for fetch and port B for data, as `merlin_tb_top` does with a behavioral array.
- **Slower memories.** Raise `mem_wait` until both ports can complete. It must be valid early enough in the cycle to reach the PC mux and `imem_addr_next`.

## Reset

`rst_n` may be asynchronous; the core synchronizes its release. Hold it low for at least one clock edge so that x0 is written to 0 (the register file has no reset of its own). The first instruction is fetched from `RESET_ADDR` a few cycles after the release.

## Ending a Run

Watch `halt`. Sample `halt_cause` in the cycle `halt` rises (see the known defect in Halt and Trap Behavior). The riscv-tests convention used by the DV suite reads the test number from `gp` (x3) at the ECALL.

## RVFI Monitor

The RVFI outputs follow riscv-formal's `rvfi.md` with `RISCV_FORMAL_ALIGNED_MEM`. `formal/merlin/riscv-formal/formal_merlin.sv` is a working wrapper: it ties the memories to free inputs, limits `mem_wait` to runs of two cycles, and maps the source fields straight through. In simulation, `MerlinTB` in `dv/tbclasses/merlin/merlin_tb.py` records every beat for the golden-model and spike comparisons.

---

**Last Updated:** 2026-11-29
