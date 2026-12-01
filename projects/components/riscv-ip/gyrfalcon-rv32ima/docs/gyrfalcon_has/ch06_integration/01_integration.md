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

## Files

| Item | Path |
|------|------|
| Core filelist | `rtl/filelists/top/gyrfalcon_core.f` (pulls the shared blocks from common-rv32i through `$RV32I_COMMON_ROOT`) |
| Area filelist | `rtl/filelists/gyrfalcon_all.f` |
| DV top | `dv/tb/gyrfalcon_tb_top.sv` with `dv/filelists/gyrfalcon_tb.f` |
| Package | `rtl/includes/gyrfalcon_pkg.sv` (exception codes, `RECOVERY_MODE`, serializing kinds) |

: Integration files

The area is registered in `bin/filelists.toml` as `riscv-ip/gyrfalcon-rv32ima`; filelists use `$GYRFALCON_ROOT`.

## Clock and reset

One clock, `clk`. `rst_n` is active low; the core synchronizes it internally (`reset_sync`, three stages), like peregrine.

## Embedding the cacheless core (stage 1)

Provide a combinational-read instruction memory and a registered-read data memory with byte strobes (Chapter 4.2), tie `mem_wait` low or drive it from the memories, and drive the three interrupt levels. `gyrfalcon_tb_top` is the reference.

## Embedding gyrfalcon_top (stage 5)

peregrine_top's interface (Chapter 4.5): the system glue built for peregrine (hive) serves gyrfalcon unchanged. Connect the AXI4 master to memory and I/O that answer bus errors with SLVERR or DECERR, drive `irq_external`, and tie `tb_irq_software`, `tb_irq_timer` and `dc_clean_req` to 0. The CLINT is inside, at `0x0200_0000`; the uncached window is a parameter (`UC_BASE` / `UC_MASK`). `gyrfalcon_sys_tb_top` is the reference.

## gyrfalcon-A (stage 6)

`A_EXT = 1` on `gyrfalcon_core` or `gyrfalcon_top` builds gyrfalcon-A; no port changes. LR, SC and the AMOs reach memory as ordinary word reads and writes on the same data port (an AMO a read then a write, nothing between them from this hart), so the memory system needs no atomic support for one hart: on the cached build they go through amber like any load and store, and to the uncached window as two `rv32_uc_axi` accesses. A coherent rig would add the reservation's snoop clear (onyx N2), not built.
