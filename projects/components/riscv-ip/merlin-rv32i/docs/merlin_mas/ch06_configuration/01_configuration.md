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


# Parameters, Defines and Filelists

## Core Parameters

| Parameter | Default | Description |
|-----------|---------|-------------|
| `RESET_ADDR` | `32'h0000_0000` | PC out of reset |

: merlin_core parameters

merlin has no other configuration. The shared blocks are instantiated with their defaults (`rv32i_decode`: `M_EXT = 0`, `ZICSR = 0`), and the boundary `reset_sync` with `N = 3`, `KEEP_ATTRS = 1`, `IN_ACTIVE_LOW = 1`, `OUT_ACTIVE_LOW = 1`, `ASYNC_ASSERT = 1` (`merlin_core.sv:129-139`).

## Defines and Includes

| Item | Required by | Source |
|------|-------------|--------|
| `reset_defs.svh` (`ALWAYS_FF_RST`, `RST_ASSERTED`) | `merlin_core`, the four pipeline registers | `rtl/amba/filelists/reset_defs.f` |
| `rv32i_pkg` | `merlin_pkg`, `merlin_core`, the shared blocks | `$RV32I_COMMON_ROOT/rtl/filelists/rv32i_pkg.f` |
| `merlin_pkg` | the pipeline registers, `merlin_hazard`, `merlin_core` | `$MERLIN_ROOT/rtl/filelists/merlin_pkg.f` |

: Includes and packages

No `define` is required for simulation or synthesis. The formal flow defines `RISCV_FORMAL_ALIGNED_MEM` in its own configuration (`formal/merlin/riscv-formal/checks.cfg`).

## Filelists

| Filelist | Contents |
|----------|----------|
| `rtl/filelists/merlin_all.f` | Master: the common-rv32i closure (`rv32i_common_all.f`), `merlin_pkg.f`, `fub/merlin_fubs.f`, `top/merlin_core.f` |
| `rtl/filelists/merlin_pkg.f` | `merlin_pkg.sv` and its `rv32i_pkg` dependency |
| `rtl/filelists/fub/merlin_fubs.f` | `reset_defs`, `merlin_pkg`, the four pipeline registers, `merlin_hazard` |
| `rtl/filelists/top/merlin_core.f` | The complete closure of `merlin_core`: `reset_defs`, `reset_sync`, `rv32i_pkg`, `rv32i_alu`, `rv32i_imm_gen`, `rv32i_decode`, `kestrel_regfile`, the merlin FUBs, `merlin_core.sv` |
| `dv/filelists/merlin_tb.f` | `merlin_all.f` plus the three TB tops |

: Filelists

The roots `$REPO_ROOT`, `$MERLIN_ROOT`, `$RV32I_COMMON_ROOT` and `$KESTREL_ROOT` come from `env_python`. `merlin_core.f` is the one to give a synthesis or formal flow (the riscv-formal Makefile flattens exactly it); `merlin_all.f` also pulls in every common-rv32i block, including peregrine's.

---

**Last Updated:** 2026-11-29
