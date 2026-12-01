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

**Built (stage 1)**: the peregrine fields (`rvfi_trap_cause`; `rvfi_bp_*`), and `rvfi_rob_idx`, the ROB index of the retiring instruction.

**Built (stage 3, G19)**: `NRET = COMMIT_W = 2`. Every `rvfi_*` port is packed per slot, slot 0 in the low bits; slot 0 is the older, slot 1 retires only with slot 0, and its `rvfi_order` is slot 0's + 1. A trap is reported only in slot 0; a mispredict only in slot 0 until stage 4, in either slot under `CKPT_RESTORE`. Per slot, the ROB index, the **issue order** (`rvfi_iss_seq`: each station select takes the next number, ALU0 / ALU1 / LS within a cycle) and the **dispatch-to-commit latency** (`rvfi_dsp_lat`, cycles). Those let the TB and core_drills mode 4 show the out-of-order execution under the in-order retirement the golden model checks. `COMMIT_W = 1` gives one slot.

**Built (stage 4)**: `rvfi_bp_pred_taken` and `rvfi_bp_pred_target` are the guess fetch made for the instruction (the target only when taken). `rvfi_bp_mispredict` is the ALU's verdict on a branch or JALR: its next PC differed from the one fetch followed. A JAL, or a non-control instruction fetched on a stale guess, is repaired at decode and never flags, which differs from peregrine, where those mispredict in EX.

What RVFI reports for each kind of beat:

| Beat | `rvfi_rd_*` | `rvfi_mem_*` | `rvfi_pc_wdata` |
|------|-------------|--------------|-----------------|
| ALU op, branch, jump | rd and the value written (read from the PRF at commit) | 0 | the resolved next PC |
| Load | rd and the loaded value | word address, read mask, the word read (from memory or forwarded) | PC + 4 |
| Store | 0 | word address, write mask, lane-aligned data | PC + 4 |
| CSR op | rd and the CSR's old value | 0 | PC + 4 |
| LR (stage 6) | rd and the word read | word address, read mask `1111`, the word read | PC + 4 |
| SC (stage 6) | rd: 0 if it wrote, 1 if not | when it wrote: word address, write mask `1111`, rs2; else 0 | PC + 4 |
| AMO (stage 6) | rd and the word read (the old value) | word address, read and write mask `1111`, the word read and the word written | PC + 4 |
| `mret` | 0 | 0 | `mepc` |
| Trap beat | 0 | 0 | `mtvec` |

: RVFI per beat kind
