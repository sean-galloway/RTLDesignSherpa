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


# kestrel_regfile

`kestrel_regfile` (`projects/components/riscv-ip/kestrel-rv32i/rtl/fub/kestrel_regfile.sv`) is kestrel's register file, used unchanged; it is specified in the kestrel MAS. merlin brings it in through `$KESTREL_ROOT/rtl/filelists/fub/kestrel_regfile.f`.

## Block

| Item | Value |
|------|-------|
| Array | 32 x 32, `ram_style = "distributed"` |
| Reads | Two, combinational: `rs1_data = regs[rs1_addr]`, `rs2_data = regs[rs2_addr]` |
| Write | One, on the rising edge of `clk` when `rd_wen` |
| Reset | None; x0 is not hard-wired in the array |
| Parameters | None |

: kestrel_regfile

## Ports

| Port | Dir | Width | merlin connection |
|------|-----|-------|-------------------|
| `clk` | in | 1 | `clk` |
| `rs1_addr` | in | 5 | `id_insn[19:15]` |
| `rs1_data` | out | 32 | `id_rs1_data` |
| `rs2_addr` | in | 5 | `id_insn[24:20]` |
| `rs2_data` | out | 32 | `id_rs2_data` |
| `rd_addr` | in | 5 | `wb_rd_addr` (`mem_wb_q.rd_addr`, 0 in reset) |
| `rd_data` | in | 32 | `wb_rd_wdata` |
| `rd_wen` | in | 1 | `wb_rd_wen_eff` |

: kestrel_regfile ports in merlin

## x0 and the Bypass

merlin keeps x0 at zero from the outside. While `w_aresetn` is low, `wb_rd_addr` is 0 and `wb_rd_wen_eff` is 1, so every reset cycle writes 0 to x0 (`merlin_core.sv:696-699`); after reset, `wb_rd_wdata` is forced to 0 whenever `wb_rd_addr == 0` (`:670`). x1..x31 are undefined until written.

The array is read before the synchronous write updates it, so an instruction in ID whose producer is in WB in the same cycle would read the old value. The WB-to-ID bypass in `merlin_core` covers it: if `wb_rd_addr` equals the source field, the field is not x0 and `wb_rd_wen_eff` is set, ID takes `wb_rd_wdata` instead (`:262-268`). This is PRD M7's "write first, read second" split, built as a bypass mux rather than a half-cycle write.

---

**Last Updated:** 2026-11-29
