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

# gyrfalcon_pkg

**Built (stage 1).** `rtl/includes/gyrfalcon_pkg.sv`.

| Item | Values |
|------|--------|
| `EXC_*` | `EXC_NONE`, `EXC_ECALL`, `EXC_EBREAK`, `EXC_IALIGN`, `EXC_LALIGN`, `EXC_SALIGN`, `EXC_ILL`: the codes of `rv32i_pkg`'s `HALT_*`, carried in a ROB entry |
| `FLUSH_RESTART`, `CKPT_RESTORE` | 0, 1: `RECOVERY_MODE` |
| `ser_e` | `SER_NONE`, `SER_CSR`, `SER_MRET`, `SER_FENCEI`: what the head executes |

: gyrfalcon_pkg

The mcause codes and CSR addresses are `rv32_csr_pkg`'s, the ISA vocabulary `rv32i_pkg`'s (both common-rv32i).
