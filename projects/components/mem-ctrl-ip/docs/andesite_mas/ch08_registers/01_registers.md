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


# Registers

andesite has no CSR block.

- `research-ip/andesite-ddr4-lpddr4/regs/generated/` holds no generated
  file, and the component has no register description source that a build
  reads.
- The header of `andesite_core` says the CSR block is a follow-up
  (`research-ip/andesite-ddr4-lpddr4/rtl/top/andesite_core.sv:37-38`), and
  the port list is headed "config (ports; CSR rebuild is a follow-up)"
  (`:109`).
- Every value that a register would hold is an input port of
  `andesite_core`, and every status value is an output port. The port
  groups are Table 4.3 of the core chapter.

Many port names still carry a `csr_` prefix (for example
`csr_mr3_mpr_enter_i`, `csr_mpc_ca_enter_i`). The prefix records where the
value is meant to come from; it does not mean a register exists.

Until a CSR block exists, whatever instantiates `andesite_core` (today,
only the testbench) drives these ports directly. The top testbench drives
them from its Python class
(`research-ip/andesite-ddr4-lpddr4/dv/tbclasses/andesite_core_tb.py`).

Status outputs that have no path out of the core at all, because the core
leaves them open, are listed in the last chapter: the training results and
counters, the axi4-plane's and the store's event and busy outputs, and
several mode-register outputs.
