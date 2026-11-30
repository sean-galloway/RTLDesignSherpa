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

# rv32_csr_pkg

**File:** `rtl/includes/rv32_csr_pkg.sv` (filelist `rtl/filelists/rv32_csr_pkg.f`)

## Purpose

The machine-mode vocabulary `rv32_csr` and the cores that trap share: the mcause exception and interrupt codes, and the addresses of the CSRs `rv32_csr` implements. It was split out of `peregrine_pkg` when the CSR file moved to common-rv32i (TASK-004), so a core with different pipeline structs (gyrfalcon) uses the same codes.

## Parameters and Ports

None: a package. Every constant is a `localparam`.

## mcause Codes

The codes are 31 bits; the core or the CSR file supplies mcause[31] (0 for an exception, 1 for an interrupt).

| Constant | Code | mcause[31] | Meaning (priv §3) |
|----------|------|------------|-------------------|
| `MCAUSE_IALIGN` | 0 | 0 | Instruction address misaligned |
| `MCAUSE_IFAULT` | 1 | 0 | Instruction access fault (an I\$ refill answered SLVERR / DECERR) |
| `MCAUSE_ILL` | 2 | 0 | Illegal instruction |
| `MCAUSE_EBREAK` | 3 | 0 | Breakpoint |
| `MCAUSE_LALIGN` | 4 | 0 | Load address misaligned |
| `MCAUSE_LFAULT` | 5 | 0 | Load access fault |
| `MCAUSE_SALIGN` | 6 | 0 | Store / AMO address misaligned |
| `MCAUSE_SFAULT` | 7 | 0 | Store / AMO access fault |
| `MCAUSE_ECALL_M` | 11 | 0 | Environment call from M-mode |
| `MCAUSE_MSI` | 3 | 1 | Machine software interrupt |
| `MCAUSE_MTI` | 7 | 1 | Machine timer interrupt |
| `MCAUSE_MEI` | 11 | 1 | Machine external interrupt |
| `MCAUSE_BUSERR` | 16 | 1 | Platform interrupt 16: a failed D\$ dirty write-back (peregrine TASK-005; codes >= 16 are the platform's) |

: rv32_csr_pkg mcause codes

## CSR Addresses

| Constant | Address | Implemented by `rv32_csr` as |
|----------|---------|------------------------------|
| `CSR_MSTATUS` | 0x300 | MIE, MPIE; MPP reads 11 |
| `CSR_MISA` | 0x301 | Read-only constant (writes ignored) |
| `CSR_MIE` | 0x304 | MSIE, MTIE, MEIE (and bit 16 at `BUSERR_EN=1`) |
| `CSR_MTVEC` | 0x305 | Direct mode only |
| `CSR_MSTATUSH` | 0x310 | Reads 0 |
| `CSR_MSCRATCH` | 0x340 | 32 bits |
| `CSR_MEPC` | 0x341 | Bits 31:2 |
| `CSR_MCAUSE` | 0x342 | 32 bits |
| `CSR_MTVAL` | 0x343 | 32 bits |
| `CSR_MIP` | 0x344 | From the interrupt pins; writes ignored |
| `CSR_MBUSERR` | 0x7C0 | Custom (M-mode custom range 0x7C0-0x7FF): exists only at `BUSERR_EN=1` |
| `CSR_MVENDORID` .. `CSR_MCONFIGPTR` | 0xF11-0xF15 | Read-only 0 |

: rv32_csr_pkg CSR addresses

The PMP range (0x3A0-0x3EF) is not in the package; `rv32_csr` declares its bounds locally (the rv32_csr chapter).

## Consumers

Imported by `rv32_csr`, `peregrine_core` and `gyrfalcon_core`. Through its filelist, `rv32_csr.f` pulls it in for every consumer of the CSR file.

---

**Last Updated:** 2026-11-29
