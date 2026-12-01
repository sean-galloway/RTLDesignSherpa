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

# Shared Blocks

gyrfalcon instantiates these common-rv32i blocks; each is specified once, in the common-rv32i MAS. This chapter says only how gyrfalcon uses them.

| Block | Instance | gyrfalcon parameters | Connection | Stage | Specification |
|-------|----------|----------------------|------------|-------|---------------|
| `rv32i_decode` | `g_dec[0..1].u_decode` | `ZICSR = 1`; `M_EXT` = core (1 from stage 2); `A_EXT` = core (stage 6: `a_op`) | one per fetch-buffer slot (two from stage 3); outputs drive dispatch | 1 | [rv32i_decode](../../../../common-rv32i/docs/common_rv32i_mas/ch02_blocks/02_rv32i_decode.md) |
| `rv32i_imm_gen` | `g_dec[0..1].u_imm_gen` | - | one per fetch-buffer slot | 1 | [rv32i_imm_gen](../../../../common-rv32i/docs/common_rv32i_mas/ch02_blocks/03_rv32i_imm_gen.md) |
| `rv32i_alu` | `g_alu[0..1].u_alu` | - | the ALU execute stages; its compare outputs are unused (branch compare is on rs1 / rs2 in the core) | 1 | [rv32i_alu](../../../../common-rv32i/docs/common_rv32i_mas/ch02_blocks/04_rv32i_alu.md) |
| `rv32_csr` | `u_csr` | `M_EXT` = core, `A_EXT` = core (`misa.A`, stage 6), `BUSERR_EN = CACHE_EN` | read and written by the head CSR unit; trap / mret from commit; `irq_block` is the mret progress rule; cached, `irq_buserr` / `buserr_info` / `buserr_clear` from `gyrfalcon_top` | 1 | [rv32_csr](../../../../common-rv32i/docs/common_rv32i_mas/ch02_blocks/06_rv32_csr.md) |
| `rv32_mdu` | `u_mdu` | `MUL_DSP = 0` (divides; also multiplies when the core's `MUL_DSP = 0`) | started from ALU1's execute register; result on CDB0; `cancel` on a flush | 2 | [rv32_mdu](../../../../common-rv32i/docs/common_rv32i_mas/ch02_blocks/07_rv32_mdu.md) |
| `rv32_bpred` | `u_bpred` | `FETCH_W = 2`, `BP_EN` = core | looked up for the fetch pair, trained at commit | 4 | [rv32_bpred](../../../../common-rv32i/docs/common_rv32i_mas/ch02_blocks/08_rv32_bpred.md) |
| `rv32_icache` | `gyrfalcon_top.u_icache` | `FETCH_W = 2`, `AXI_DW = 64`, `PC_FREE = 1`, `hold` tied low | the fetch pair; reads at `imem_addr_next` every cycle (the core's PC moves while it stalls); arbiter port 0 | 5 | [rv32_icache](../../../../common-rv32i/docs/common_rv32i_mas/ch02_blocks/09_rv32_icache.md) |
| `rv32_clint`, `rv32_uc_axi`, `rv32_axi4_arb` | `gyrfalcon_top.u_clint`, `u_uc`, `u_arb` | peregrine_top's | the D side's CLINT and uncached targets; the arbiter's three masters (I\$, amber, uncached) | 5 | [rv32_clint](../../../../common-rv32i/docs/common_rv32i_mas/ch02_blocks/10_rv32_clint.md), [rv32_uc_axi](../../../../common-rv32i/docs/common_rv32i_mas/ch02_blocks/11_rv32_uc_axi.md), [rv32_axi4_arb](../../../../common-rv32i/docs/common_rv32i_mas/ch02_blocks/12_rv32_axi4_arb.md) |

: Shared blocks in gyrfalcon

Package use: `rv32i_pkg` ([spec](../../../../common-rv32i/docs/common_rv32i_mas/ch02_blocks/01_rv32i_pkg.md)) and `rv32_csr_pkg` ([spec](../../../../common-rv32i/docs/common_rv32i_mas/ch02_blocks/05_rv32_csr_pkg.md)).

How the CSR file's single-commit assumptions hold in gyrfalcon: `rv32_csr` expects trap entry, `mret` and a CSR write never to coincide; in gyrfalcon all three come from the one instruction at the ROB head in a cycle, so they cannot. Stage 3's dual commit keeps that: a CSR op, an `mret` or a trap commits only from the first commit slot, and the second slot commits only behind a normal first-slot commit.

`rv32_icache`'s `PC_FREE` (stage 5) exists for gyrfalcon. peregrine holds its whole core while the I\$ stalls, so its PC never moves during a refill and the replay cycle can re-read the PC unconditionally. gyrfalcon's per-port stalls let a redirect move the PC while the I\$ stalls; with `PC_FREE = 1` the I\$ reads where the PC goes in every cycle, the replay included. `PC_FREE = 0` (the default) is peregrine's logic unchanged.
