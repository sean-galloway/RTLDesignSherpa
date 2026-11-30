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

# Parameters, Defines, and Filelists

## Parameters

### kestrel_core

| Parameter | Type | Default | Verified values | Description |
|-----------|------|---------|-----------------|-------------|
| `RESET_ADDR` | `logic [31:0]` | `32'h0000_0000` | `0x0`, `0x100`, `0x8000_0000` | Reset fetch address; the first retired beat's `pc_rdata` equals it (testplan scenario CORE-03) |

: kestrel_core parameters

### kestrel_mem_loader

| Parameter | Type | Default | Description |
|-----------|------|---------|-------------|
| `AXIL_ADDR_WIDTH` | int | 18 | AXIL slave address width; bits [17:0] of the map |
| `AXIL_DATA_WIDTH` | int | 32 | One 32-bit word per beat |
| `MEM_WORDS` | int | 16384 | Words per array (64 KB imem + 64 KB dmem) |
| `SKID_DEPTH_AW` / `SKID_DEPTH_W` / `SKID_DEPTH_B` | int | 2 / 2 / 2 | `axil4_slave_wr` skid depths |
| `SKID_DEPTH_AR` / `SKID_DEPTH_R` | int | 2 / 4 | `axil4_slave_rd` skid depths |

: kestrel_mem_loader parameters

### kestrel_mem_bram

| Parameter | Type | Default | Description |
|-----------|------|---------|-------------|
| `AXIL_ADDR_WIDTH` | int | 18 | AXIL slave address width; `addr[17]` selects the registers |
| `AXIL_DATA_WIDTH` | int | 32 | One 32-bit word per beat |
| `MEM_WORDS` | int | 4096 | Words in the one unified array (16 KB) |
| `SKID_DEPTH_AW` / `SKID_DEPTH_W` / `SKID_DEPTH_B` | int | 2 / 2 / 2 | `axil4_slave_wr` skid depths |
| `SKID_DEPTH_AR` / `SKID_DEPTH_R` | int | 2 / 4 | `axil4_slave_rd` skid depths |

: kestrel_mem_bram parameters

### Shared blocks

kestrel instantiates `rv32i_decode` at its defaults, `M_EXT = 0` and `ZICSR = 0` (rv32i_decode section, Ch. 2.2); `rv32i_imm_gen`, `rv32i_alu` and `kestrel_regfile` have no parameters. `u_reset_sync` is `reset_sync` with `N = 3`, `KEEP_ATTRS = 1`, `IN_ACTIVE_LOW = 1`, `OUT_ACTIVE_LOW = 1`, `ASYNC_ASSERT = 1`.

Only the default loader and block-RAM parameterizations are exercised by the tests (single build config; recorded as verified, no sweep claimed). `RESET_ADDR` coverage is recorded per value in the core testplan.

## Defines and Includes

| Include | Used by | Purpose |
|---------|---------|---------|
| `reset_defs.svh` (via `-f $REPO_ROOT/rtl/amba/filelists/reset_defs.f`) | `kestrel_core`, `kestrel_mem_loader`, `kestrel_mem_bram` (`kestrel_regfile.f` still pulls it, but the file no longer uses it) | `ALWAYS_FF_RST` / `RST_ASSERTED` macros: asynchronous assert, synchronous deassert, active-low |

: Shared defines

No `define` configuration surface exists beyond this; there are no feature ifdefs in the kestrel RTL.

## Filelists

| Filelist | Contents | Needs |
|----------|----------|-------|
| `common-rv32i/rtl/filelists/rv32i_pkg.f` | `rv32i_pkg` alone | `$RV32I_COMMON_ROOT` |
| `common-rv32i/rtl/filelists/fub/rv32i_alu.f` | ALU + package | `$RV32I_COMMON_ROOT` |
| `common-rv32i/rtl/filelists/fub/rv32i_decode.f` | Decode + package | `$RV32I_COMMON_ROOT` |
| `common-rv32i/rtl/filelists/fub/rv32i_imm_gen.f` | Immediate generator + package | `$RV32I_COMMON_ROOT` |
| `rtl/filelists/fub/kestrel_regfile.f` | Register file + `reset_defs` + package (the file itself no longer uses the reset macros) | `$KESTREL_ROOT`, `$REPO_ROOT` |
| `rtl/filelists/fub/kestrel_mem_loader.f` | Loader + `reset_defs` + package + `axil4_slave_wr`/`axil4_slave_rd` closures | `$KESTREL_ROOT`, `$REPO_ROOT`, `$RV32I_COMMON_ROOT` |
| `rtl/filelists/fub/kestrel_mem_bram.f` | Block-RAM memory system + `reset_defs` + `axil4_slave_wr`/`axil4_slave_rd` closures | `$KESTREL_ROOT`, `$REPO_ROOT` |
| `rtl/filelists/top/kestrel_core.f` | Core top + `reset_defs` + `reset_sync` (`rtl/cdc`) + package + the three common FUBs + regfile | `$KESTREL_ROOT`, `$REPO_ROOT`, `$RV32I_COMMON_ROOT` |
| `rtl/filelists/kestrel_all.f` | Master closure: `common-rv32i/rtl/filelists/rv32i_common_all.f` (every common-rv32i block, including the CSR, M-unit, predictor, cache, CLINT and AXI blocks kestrel does not use) + regfile + loader + block-RAM system + core | `$KESTREL_ROOT`, `$REPO_ROOT`, `$RV32I_COMMON_ROOT` |
| `dv/filelists/kestrel_tb.f` | `kestrel_tb_top` + `kestrel_loader_tb_top` + `kestrel_bram_tb_top` on `kestrel_all.f` | `$KESTREL_ROOT` |

: Filelists (`KESTREL_ROOT` = `projects/components/riscv-ip/kestrel-rv32i`; `REPO_ROOT` = RTLDesignSherpa checkout root)

Compile-order and closure discipline: each list is complete for its module (package, includes, leaf dependencies); `kestrel_all.f` includes everything with `-f` and never hand-lists sources. The filelists are the supported compile interface.

## Regenerating This Document

```bash
# from projects/components/riscv-ip/kestrel-rv32i/docs
./generate_mas_pdf.sh --rev 0.1     # KESTREL_MAS_v0.1.docx / .pdf
./generate_has_pdf.sh --rev 0.1     # KESTREL_HAS_v0.1.docx / .pdf
python3 gen_kestrel_figures.py      # regenerate figures + waveform PNGs
python3 gen_kestrel_contracts_kmaps.py   # kestrel_signal_contracts.xlsx
```

The block and composition figures are graphviz sources in `kestrel_{has,mas}/assets/graphviz/`, rendered by each directory's `regenerate_all_graphviz.sh`. `gen_kestrel_figures.py` (this directory) copies the falcon-ladder figure and writes the wavedrom sources in `kestrel_mas/assets/wavedrom/*.json` from its own dictionaries and renders them via `wavedrom-cli` + `rsvg-convert`, and copies the MAS datapath figure into the study book as its Figure 3.1; both build scripts only consume the committed PNGs.

---

**Last Updated:** 2026-11-29
