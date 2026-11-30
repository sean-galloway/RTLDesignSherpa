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

# The Shared Blocks and Their Consumers

## What This Area Holds

common-rv32i keeps one copy of every RV32 block that more than one core of the suite instantiates. There are two families:

- **The RV32I ISA blocks** (`rv32i_*`): the package, the decoder, the immediate generator and the ALU. They are combinational, and every core in the suite uses them: kestrel, merlin, gatling, peregrine and gyrfalcon. They were pulled out of kestrel on 2026-10-22 when gatling became the second consumer.
- **The machine-mode and memory-side blocks** (`rv32_*`): the CSR package and CSR file, the M unit, the branch predictor, the instruction cache, the CLINT, the uncached AXI4 data port and the AXI4 arbiter. peregrine built them; they moved here in common-rv32i TASK-004 (2026-11-29) so gyrfalcon can reuse them. Two parameters were added in that move, each defaulting to peregrine's logic: `FETCH_W` on the predictor and the I\$ (a prediction or a word per slot of an 8-byte fetch pair), and `A_EXT` on the CSR file (`misa.A`).

A fix to a block here is a fix to every consumer at once, and a change of behavior here is a change to every consumer at once. The consumer table below is the list to check before changing one.

| Block | File | Kind | Chapter |
|-------|------|------|---------|
| `rv32i_pkg` | `rtl/includes/rv32i_pkg.sv` | Package | 2.1 |
| `rv32i_decode` | `rtl/fub/rv32i_decode.sv` | Combinational | 2.2 |
| `rv32i_imm_gen` | `rtl/fub/rv32i_imm_gen.sv` | Combinational | 2.3 |
| `rv32i_alu` | `rtl/fub/rv32i_alu.sv` | Combinational | 2.4 |
| `rv32_csr_pkg` | `rtl/includes/rv32_csr_pkg.sv` | Package | 2.5 |
| `rv32_csr` | `rtl/fub/rv32_csr.sv` | Registered, one combinational read port | 2.6 |
| `rv32_mdu` | `rtl/fub/rv32_mdu.sv` | Registered, three control registers | 2.7 |
| `rv32_bpred` | `rtl/fub/rv32_bpred.sv` | LUTRAM tables, combinational lookup | 2.8 |
| `rv32_icache` | `rtl/fub/rv32_icache.sv` | FSM (5 states), block RAM, AXI4 read master | 2.9 |
| `rv32_clint` | `rtl/fub/rv32_clint.sv` | Registered, one-cycle register port | 2.10 |
| `rv32_uc_axi` | `rtl/fub/rv32_uc_axi.sv` | FSM (3 states), AXI4 master | 2.11 |
| `rv32_axi4_arb` | `rtl/fub/rv32_axi4_arb.sv` | Two `arbiter_round_robin` instances, W ownership register | 2.12 |

: The shared blocks

## Who Instantiates What

Measured from the instantiations in each core's RTL on 2026-11-29. A dash means the core does not instantiate the block. Parameter values are those the instantiation passes; "core param" means the core forwards its own parameter of that name, whose default is given.

| Block | kestrel | merlin | gatling | peregrine | gyrfalcon (stage 1) |
|-------|---------|--------|---------|-----------|---------------------|
| `rv32i_decode` | defaults (`M_EXT=0`, `ZICSR=0`) | defaults | defaults | `M_EXT=1`, `ZICSR=1` (`peregrine_core`) | `M_EXT` = core param (0; 1 is an elaboration error until stage 2), `ZICSR=1` |
| `rv32i_imm_gen` | one | one | one | one | one |
| `rv32i_alu` | one | one | one | one (EX) | two (`g_alu[0]`, `g_alu[1]`) |
| `rv32_csr` | - | - | - | `M_EXT=1`, `A_EXT=0` (default), `BUSERR_EN = CACHE_EN` (0 in `peregrine_core`'s default, 1 inside `peregrine_top`) | `M_EXT` = core param (0), `A_EXT=0`, `BUSERR_EN=0` |
| `rv32_mdu` | - | - | - | `MUL_DSP` = core param (0) | - |
| `rv32_bpred` | - | - | - | `FETCH_W=1` (default), `BP_EN`, `BTB_ENTRIES`, `BHT_ENTRIES` = core params (1, 32, 256) | - |
| `rv32_icache` | - | - | - | `peregrine_top`: `FETCH_W=1`, `SIZE_BYTES=ICACHE_BYTES` (4096), `LINE_BYTES=ICACHE_LINE` (64), `AXI_DW` (64), `AXI_IW` (4) | - |
| `rv32_clint` | - | - | - | `peregrine_top`: `MTIME_DIV` = top param (1) | - |
| `rv32_uc_axi` | - | - | - | `peregrine_top`: `AXI_DW` (64), `AXI_IW` (4); arbiter port 2 | - |
| `rv32_axi4_arb` | - | - | - | `peregrine_top`: `NM=3` (0 I\$ refill, 1 D\$ amber, 2 uncached), `AXI_DW`, `AXI_IW` | - |

: Consumers and the parameter values they pass

Two facts follow from the table and are worth stating before anyone relies on the opposite:

- **No core instantiates `FETCH_W = 2` yet.** gyrfalcon's stage-1 front end fetches one word; the pair builds of `rv32_bpred` and `rv32_icache` are exercised only by their unit tests (the verification chapter). The same holds for `A_EXT = 1`, which no instantiation passes today.
- **`rv32_mdu`, `rv32_bpred`, `rv32_icache`, `rv32_clint`, `rv32_uc_axi` and `rv32_axi4_arb` have one consumer, peregrine.** gyrfalcon's PRD (G16) brings them in at later stages; gyrfalcon_core raises an elaboration error for `M_EXT`, `BP_EN` or `CACHE_EN` set to 1 in stage 1.

## Outputs the Consumers Leave Unconnected

Every consumer leaves some outputs open. Synthesis removes the logic behind them; it is listed so a reader does not assume a signal is in use because it is in the port list.

| Block | Output | Left open by |
|-------|--------|--------------|
| `rv32i_decode` | `imm_sel` | kestrel, merlin, gatling, peregrine (the immediate generator selects by opcode on its own); gyrfalcon connects it |
| `rv32i_decode` | `dmem_size` | kestrel, merlin, gatling, peregrine (funct3[1:0] is the size); gyrfalcon connects it |
| `rv32i_decode` | `m_op`, `csr_op`, `mret` | kestrel, merlin, gatling (constant 0 at the defaults); gyrfalcon leaves `m_op` open (M arrives in stage 2) |
| `rv32i_decode` | `csr_stub` | peregrine, gyrfalcon (constant 0 at `ZICSR=1`) |
| `rv32i_alu` | `eq`, `lt`, `ltu` | every consumer: each core compares branch operands on its own comparator |
| `rv32_csr` | `buserr_clear` | gyrfalcon (`BUSERR_EN=0`, constant 0) |

: Outputs no consumer reads, per consumer

## Conventions Common to Every Block

- **Clock and reset.** The registered blocks take `clk` and `rst_n` (the `rtl/common` convention, not `aclk` / `aresetn`), asynchronous and active low, through the `ALWAYS_FF_RST` macro of `reset_defs.svh`. The consumer synchronizes the reset before it reaches them.
- **Memories have no reset.** The BTB payload, the BHT, the I\$ data and tag arrays and the M unit's datapath are payload: they reset nothing and are read only under a control bit that does reset (a valid bit, `r_done`). Each chapter states which bit that is.
- **No assertions in the RTL.** Parameter checks are `initial` blocks with `$error`, evaluated at elaboration; properties live in external formal harnesses (the verification chapter).
- **Filelists.** Each block has a complete-closure filelist under `rtl/filelists/` (the packages at its top, the modules under `fub/`), and `rv32i_common_all.f` includes them all. Consumers `-f` them through `$RV32I_COMMON_ROOT` and never hand-list a source.

## Diagrams

The block diagrams in the block chapters follow the repository house style: request flow top-down, return flow climbing in green, sideband dashed, the block's ports at the boundary bar, and a generated key under each drawing.

---

**Last Updated:** 2026-11-29
