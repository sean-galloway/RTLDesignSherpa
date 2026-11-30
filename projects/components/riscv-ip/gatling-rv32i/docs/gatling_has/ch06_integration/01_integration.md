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

# Integration Guide

## Compile closure

Every gatling top is compiled from its filelist; never hand-list the sources. The lists live in `rtl/filelists/` and are registered in `bin/filelists.toml` (`riscv-ip/gatling-rv32i`).

| Top | Filelist | Brings in |
|---|---|---|
| `gatling_core` | `top/gatling_core.f` | `reset_defs`, `reset_sync`, common-rv32i's `rv32i_decode`, `rv32i_imm_gen`, `rv32i_alu` (each with `rv32i_pkg`), `gatling_regfile` |
| `gatling_tetrad` | `top/gatling_tetrad.f` | `gatling_core.f`, `fub/gatling_xcell.f`, compute-eng-ip's `cell_mem_in`, `cell_mem_out` and `alu_infer_top` |
| `gatling_mem_bram` | `fub/gatling_mem_bram.f` | `reset_defs`, `axil4_slave_wr`, `axil4_slave_rd` |
| everything | `gatling_all.f` | all of the above |

: Table 6.1: Filelists

The lists use three root variables, all set by the repo's `env_python`: `REPO_ROOT`, `GATLING_ROOT` (`projects/components/riscv-ip/gatling-rv32i`) and `RV32I_COMMON_ROOT` (`projects/components/riscv-ip/common-rv32i`).

## Checklist

1. **Choose `NUM_HARTS`.** At least 4 (the pipeline depth) in every block. `gatling_xcell` allows up to 32 (the WAIT mask is one register) and `gatling_mem_bram` up to 16 (its per-context register block). All three check at elaboration.
2. **Choose `RESET_ADDR`** to match where your images are linked. Every context starts there; there is no per-context reset address.
3. **Provide registered-read memories** for both ports with exactly one clock of latency and no wait (Chapter 4.4). The instruction port is read every clock; the data port only when `dmem_req` is high. Use `imem_ctx` / `dmem_ctx` as the bank index if each context has its own image.
4. **Drive `hart_run`.** A context runs only while its bit is 1. The board drives it from CTRL; a bare integration can tie it high.
5. **Without Xcell** (`XCELL_EN = 0`, the default), tie `xc_ok` and `xc_rdata` to 0 and leave the other `xc_*` outputs open.
6. **With Xcell**, instantiate `gatling_tetrad`, not the core and unit separately, so the reset synchronizer and the per-cell wiring are as verified. Then wire its seams (Table 4.8): a filler that writes the input memory in ring order, a drainer for the result memory, an acceptor for FLUSH commands, the cell configuration, and a consumer for `line_consumed` and the status ports.
7. **Observe** `halted` / `halt_cause` / `done`, or the RVFI port (`rvfi_ctx` names the context of each beat).
8. **Reset.** `rst_n` may be asynchronous; it is synchronized inside. `gatling_mem_bram` takes `aresetn` as given, so feed it a synchronized reset.

## Programs

- A program is an ordinary RV32I image linked at `RESET_ADDR`. It must initialize every register it reads (the register file has no reset).
- It ends with ECALL (the riscv-tests convention: gp = 1 for a pass) or, in the tetrad, with ECTX.
- It must not read CSRs for information: every CSR reads 0.
- An Xcell program must keep the program contract (Chapter 3.3): never a `PUSH x0` with nothing issued, at most `PIPE_DEPTH + 1` `POP x0` outstanding, and no WAIT on a context that never kicks or finishes. The tetrad program, `dv/tbclasses/gatling/tetrad_program.py`, is the worked example; the DV test and the board host both run it.

## Board builds

`projects/fpga-systems/NexysA7/riscv-ip/gatling`: `build-bram` (the barrel and `gatling_mem_bram` behind a UART-to-AXI4-Lite bridge) and `build-tetrad` (`gatling_tetrad` with a cell harness for configuration, fill, drain and FLUSH capture). Its README has the make targets and the host drivers.
