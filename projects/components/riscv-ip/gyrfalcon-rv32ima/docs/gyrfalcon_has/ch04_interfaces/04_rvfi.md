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

# RVFI and Out-of-Order Observation

RVFI reports at commit, in program order (PRD §4.8). Field semantics follow riscv-formal's `rvfi.md` and peregrine's extras.

**Built (stage 1)**: one retire beat per cycle at most (`NRET = 1`), the peregrine fields (`rvfi_trap_cause`; `rvfi_bp_*`, which read not-taken until stage 4), and `rvfi_rob_idx`, the ROB index of the retiring instruction.

**Planned (stage 3, G19)**: `NRET = COMMIT_W = 2`, two beats a cycle compared in order; per slot, the ROB index, the **issue order** (the cycle order in which instructions left their stations) and the **dispatch-to-commit latency**. Those let the TB and core_drills mode 4 show the out-of-order execution under the in-order retirement the golden model checks.

What RVFI reports for each kind of beat:

| Beat | `rvfi_rd_*` | `rvfi_mem_*` | `rvfi_pc_wdata` |
|------|-------------|--------------|-----------------|
| ALU op, branch, jump | rd and the value written (read from the PRF at commit) | 0 | the resolved next PC |
| Load | rd and the loaded value | word address, read mask, the word read (from memory or forwarded) | PC + 4 |
| Store | 0 | word address, write mask, lane-aligned data | PC + 4 |
| CSR op | rd and the CSR's old value | 0 | PC + 4 |
| `mret` | 0 | 0 | `mepc` |
| Trap beat | 0 | 0 | `mtvec` |

: RVFI per beat kind
