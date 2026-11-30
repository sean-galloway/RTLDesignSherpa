# Datapath Overview

## The machine in one picture

kestrel's core is five SystemVerilog modules and one package (two more
modules, `kestrel_mem_loader` and `kestrel_mem_bram`, are optional board
memory systems around it). Fetch is a wire:
`imem_addr` is driven directly by the PC register and `imem_rdata` is
the instruction. Everything else — decode, immediate generation,
register read, execute, memory access, writeback, next-PC selection,
retirement reporting — is combinational logic wrapped around a handful
of state elements.

### Figure 3.1: kestrel block diagram

![kestrel datapath block diagram](../assets/images/fig_3_1_datapath.png)

The diagram is drawn to match the RTL: the blocks are the module
instances in `kestrel_core.sv`, and every named wire is a real signal in
the source.

## The module list

| Module | Role | State |
| --- | --- | --- |
| `rv32i_pkg` | Shared enums (`alu_op_e`, `imm_sel_e`) and the halt-cause encodings | none |
| `kestrel_regfile` | 32 x 32-bit registers, two combinational read ports, one synchronous write; no x0 logic (the core writes zero to entry 0) | 32 words |
| `rv32i_imm_gen` | Builds the 32-bit immediate for the five formats | none |
| `rv32i_alu` | Ten operations: ADD SUB AND OR XOR SLL SRL SRA SLT SLTU | none |
| `rv32i_decode` | Combinational truth table from `{opcode, funct3, funct7}` to a control bundle (sixteen outputs, eleven used by kestrel) | none |
| `kestrel_core` | Wires the leaves together: reset synchronizer, source muxes, branch comparator, next-PC mux, writeback mux, load/store rotation, halt, RVFI | `pc`, `halt_q`, `retire_count`, 3 reset-sync flops |

: The package and kestrel's five core modules

The package, decode, immediate generator and ALU live in `riscv-ip/common-rv32i`, shared with the
other falcon-suite cores; their reference specification is the
common-rv32i MAS ([rv32i_pkg](../../../../common-rv32i/docs/common_rv32i_mas/ch02_blocks/01_rv32i_pkg.md),
[rv32i_decode](../../../../common-rv32i/docs/common_rv32i_mas/ch02_blocks/02_rv32i_decode.md),
[rv32i_imm_gen](../../../../common-rv32i/docs/common_rv32i_mas/ch02_blocks/03_rv32i_imm_gen.md),
[rv32i_alu](../../../../common-rv32i/docs/common_rv32i_mas/ch02_blocks/04_rv32i_alu.md)).

## The state inventory

Everything kestrel remembers, outside the register file:

| Element | Width | Purpose |
| --- | --- | --- |
| `pc` | 32 | Program counter; resets to `RESET_ADDR` (default 0) |
| `retire_count` | 64 | RVFI retirement order: 0, 1, 2, ... |
| `halt_q` | 1 | Halt holding register; latches any halt cause |

: The complete kestrel state inventory, register file aside

That is the whole machine. Three state elements (plus the three-flop reset synchronizer that turns the
`rst_n` port into the core's internal reset) and a 32-word register file are
the entire sequential content of a core that passes the rv32ui battery
and the riscv-formal ISA proofs — the single-cycle discipline buys its
simplicity honestly, and this table is the receipt. There is no FSM
anywhere: the halt bit is a plain holding flop, and
Chapter 4 shows why no more control state exists.

The register file itself has no reset (2026-10-20): it is plain storage,
so it fits in distributed RAM rather than 1,024 flops. A register is
undefined until a program writes it, and keeps an earlier program's value
across a reload, so every program initializes each register it reads. The
riscv-tests p-env does exactly that at its reset vector; the golden
interpreter fails any test program that does not (Chapter 6). x0 is the one
exception, and the core handles it by writing: entry 0 gets zero while the
core is in reset and on every instruction that names x0 as its
destination, so nothing on the read side has to special-case it.

## Reading the chapters that follow

Chapter 3's remaining sections trace one cycle end to end (section 2),
catalog the state and its gating (section 3), and specify the RVFI
retire interface (section 4). Chapter 4 opens the decode truth table
itself.

**Source:** `rtl/top/kestrel_core.sv`, `rtl/fub/kestrel_regfile.sv`,
`common-rv32i/rtl/fub/rv32i_decode.sv`, `common-rv32i/rtl/fub/rv32i_alu.sv`, `common-rv32i/rtl/fub/rv32i_imm_gen.sv`,
`common-rv32i/rtl/includes/rv32i_pkg.sv`
