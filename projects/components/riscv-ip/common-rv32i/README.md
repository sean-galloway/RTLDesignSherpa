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

# common-rv32i

The RV32I pieces that are identical in every core built on the kestrel
ISA contract, kept once. kestrel (single-cycle) and gatling (barrel)
instantiate these blocks unchanged; a fix here is a fix to both.

Since 2026-11-29 (common-rv32i TASK-004, gyrfalcon PRD G16) the area also
holds the `rv32_*` blocks peregrine built and gyrfalcon reuses: the CSR file,
the M unit, the predictor, the I$, the CLINT, the uncached port and the AXI4
arbiter.

| Block | File | What it is |
|---|---|---|
| `rv32i_pkg` | `rtl/includes/rv32i_pkg.sv` | XLEN, `alu_op_e`, `imm_sel_e`, the HALT_* cause encoding (single source of truth) |
| `rv32i_decode` | `rtl/fub/rv32i_decode.sv` | The `{opcode, funct3, funct7}` truth table to the control bundle; ecall/ebreak/illegal causes |
| `rv32i_imm_gen` | `rtl/fub/rv32i_imm_gen.sv` | The five immediate formats, selected by the major opcode alone |
| `rv32i_alu` | `rtl/fub/rv32i_alu.sv` | Ten operations, OR-combined zero-gated rows, one adder, one 33-bit compare; eq/lt/ltu flags |

| `rv32_csr_pkg` | `rtl/includes/rv32_csr_pkg.sv` | mcause exception and interrupt codes, the CSR addresses `rv32_csr` implements |
| `rv32_csr` | `rtl/fub/rv32_csr.sv` | Machine-mode CSR file and trap state; `M_EXT` / `A_EXT` set misa, `BUSERR_EN` the bus-error report |
| `rv32_mdu` | `rtl/fub/rv32_mdu.sv` | Iterative multiply / divide (M extension); `MUL_DSP` selects the one-cycle DSP multiply |
| `rv32_bpred` | `rtl/fub/rv32_bpred.sv` | BTB + 2-bit BHT; `FETCH_W` 1 (peregrine) or 2 (a prediction per slot of an 8-byte fetch pair) |
| `rv32_icache` | `rtl/fub/rv32_icache.sv` | Direct-mapped, read-only, blocking I$ with one AXI4 read master; `FETCH_W` 1 or 2 (the pair, `AXI_DW` 64) |
| `rv32_clint` | `rtl/fub/rv32_clint.sv` | Core-local interruptor: msip, mtime, mtimecmp |
| `rv32_uc_axi` | `rtl/fub/rv32_uc_axi.sv` | Uncached data port: one 32-bit load or store at a time over AXI4 |
| `rv32_axi4_arb` | `rtl/fub/rv32_axi4_arb.sv` | NM-master AXI4 arbiter with id-routed responses |

The first three blocks (decode, imm_gen, ALU) are combinational; their
package has no state. The halt
causes a core raises itself (misaligned control-flow target, misaligned
load/store) are encoded here too, so one table covers decode and core.

## Consuming

Each block has its own complete-closure filelist under `rtl/filelists/`
(`rv32i_pkg.f`, `fub/rv32i_{alu,imm_gen,decode}.f`); `rv32i_common_all.f`
is the master. Consumers `-f` these through `$RV32I_COMMON_ROOT`
(registered in `env_python`, `bin/filelist_registry.py`,
`bin/TBClasses/shared/filelist_utils.py`, `make/formal_flat.mk`) and never
hand-list the sources -- see kestrel's `top/kestrel_core.f` and gatling's
`top/gatling_core.f`.

The `rv32_*` blocks each have a filelist under `rtl/filelists/fub/`
(`rv32_csr.f` brings `rv32_csr_pkg.f`); peregrine's `peregrine_fubs.f` and
`peregrine_top.f` pull them in the same way.

## Verification

The `rv32_*` blocks' unit tests stay in peregrine's `dv/tests/`
(`test_rv32_{mdu,bpred,icache,clint,axi4_arb}`; the CSR file is tested in
the core),
where the TB classes and the predictor and M-extension programs that share
their models live; the `FETCH_W = 2` cells of `test_rv32_bpred` and
`test_rv32_icache` are there too. peregrine's riscv-formal suite,
`formal/peregrine/mdu_ref` and the core / top property sets prove them in
context.

`dv/tests/test_rv32i_decode.py` is the unit test of all three blocks
(exhaustive ALU golden model, immediate vectors plus a seeded sweep, the
48-encoding decode truth table with the reserved encodings); the three
testplans are under `dv/testplans/`. Run it the standard way:

```bash
cd projects/components/riscv-ip/common-rv32i/dv/tests
make clean-all && make run-all-func-parallel
```

The blocks are also proved in context by both cores' riscv-formal suites
(`formal/kestrel`, `formal/gatling`) and exercised by their rv32ui
batteries.

## Documentation

Every block here has its chapter in the common-rv32i MAS:
[`docs/common_rv32i_mas/common_rv32i_mas_index.md`](docs/common_rv32i_mas/common_rv32i_mas_index.md).

Each core's own MAS says how it instantiates these blocks (instance,
parameters, connections) and links here rather than restating them
(Micro Architect, 2026-11-29). The signal contracts and decision tables are
[`docs/common_rv32i_signal_contracts.xlsx`](docs/common_rv32i_signal_contracts.xlsx),
generated by `docs/gen_common_rv32i_contracts_kmaps.py`. The *Simplified
RV32I* study book (kestrel) teaches the same decode table and ALU.

## History

Pulled out of `kestrel-rv32i` on 2026-10-22 when gatling became the second
consumer (it had been reaching into kestrel's filelists). The modules were
`kestrel_pkg`, `kestrel_decode`, `kestrel_imm_gen`, `kestrel_alu`; nothing
but the names and the paths changed.

On 2026-11-29 (common-rv32i TASK-004) peregrine's `peregrine_csr`, `_mdu`,
`_bpred`, `_icache`, `_clint`, `_uc_axi` and `_axi4_arb` moved here as
`rv32_*`, ahead of gyrfalcon. The CSR file's mcause codes and CSR addresses
left `peregrine_pkg` for `rv32_csr_pkg`, and it gained `A_EXT`; the predictor
and the I$ gained `FETCH_W` (default 1, peregrine's logic). peregrine's
FULL, riscv-formal, property and 75 MHz OOC results were unchanged by it.
