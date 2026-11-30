# One Cycle, End to End

## The clock in one sentence

On every rising edge, kestrel writes one register-file entry (maybe),
updates the PC (unless held), and moves its bookkeeping flops — while a
combinational cloud standing between `pc` and the next edge computes
everything the next cycle needs: the fetched instruction, its decode,
the operands, the result, the memory access, the next PC, and the RVFI
record for whatever retires this cycle.

The sections below follow the data in dependency order, not file order.

## Fetch and decode

`imem_addr = pc` and `insn = imem_rdata` — the instruction memory is
expected combinationally: address in at the cycle, word out in the same
cycle (the contract is Chapter 5). Decode is the truth table of Chapter
4, keyed on `{opcode, funct3, funct7}`, producing the control
bundle kestrel uses (`alu_op`, `alu_src_a_pc`, `alu_src_b_imm`, `rd_wen`,
`dmem_req`, `dmem_we`, `branch`, `jump`, `jalr`, `halt_cause`,
`csr_stub`) plus defaults of "no operation, no halt." Decode also drives
`imm_sel`, `dmem_size`, `m_op`, `csr_op` and `mret`, which kestrel leaves
unconnected (Chapter 4).

## Operands and immediates

The register file reads `rs1 = insn[19:15]` and `rs2 = insn[24:20]`
combinationally; x0 reads zero because the core only ever writes zero
there. The immediate
generator builds all five format immediates and picks one by the opcode
alone, in parallel with the register read (decode's `imm_sel` is unused). Two
muxes select the ALU inputs: `alu_src_a` is the PC (for AUIPC and
branch targets) or `rs1_data`; `alu_src_b` is the immediate or
`rs2_data`.

## Execute

The ALU computes one of ten operations. Its internal `eq/lt/ltu` flags
are deliberately left unconnected at the instance: with `src_a = PC` for
branches those flags would compare pc against imm, not rs1 against rs2.
Branch conditions come from a dedicated comparator in the core —
`cmp_eq` and `cmp_lt` on the register data, where `cmp_lt` is one 33-bit
signed compare whose operands are sign-extended for BLT/BGE and
zero-extended for BLTU/BGEU (`funct3[1]`) —
with funct3 selecting the condition in a `unique case`. In a
single-cycle machine this parallel evaluation is free: the branch
decision and the next-PC mux's own pc+imm add are both ready when the
next PC is chosen, so taken and not-taken branches cost the same cycle.

## Next-PC selection

The next-PC mux has exactly four rows:

1. JAL: `pc + imm` (J-immediate).
2. JALR: `(rs1_data + imm) & JALR_ALIGN_MASK` with
   `JALR_ALIGN_MASK = 32'hFFFF_FFFE` — bit 0 cleared, per spec Volume I,
   section 2.1.5.1.
3. Taken branch: `pc + imm` (B-immediate).
4. Fallthrough: `pc + 4`.

When taken control flow resolves to an address whose low two bits are
not `00`, the core raises HALT_IALIGN instead of updating the PC —
Chapter 5 covers the rule and why it lives in the core rather than
decode.

## Memory access

For loads and stores, `dmem_addr` is the word-aligned ALU result,
`dmem_wdata`/`dmem_wstrb` are the store data and byte enables rotated
into position, and read data is rotated back before size/sign selection
implements LB/LBU/LH/LHU/LW. A naturally aligned access completes in the
one cycle; a misaligned one halts and performs nothing. The full story —
rotation math, the halt, RVFI encoding — is Chapter 5's.

## Writeback

`rd_wdata` is selected by a five-row priority mux:

1. `csr_stub`, or a write to x0 — hard zero (the CSR stub, Chapter 2;
   and the zero that keeps x0 zero).
2. LUI — the U-immediate, straight from the generator, never through
   the ALU.
3. Load — the assembled, sign-extended read data.
4. JAL/JALR — `pc + 4`, the link value.
5. Everything else — `alu_y`.

The write enable is `rd_wen_eff = rd_wen & ~halt_q & ~mem_wait &
~misalign_link & ~ls_misalign` — equivalent to gating with `halt`: decode's
`rd_wen` qualified by halt (the misaligned-control-flow halt retires
JAL/JALR encodings, and the misaligned-load halt retires loads, whose
decode `rd_wen` is set, so the gate is halt itself, not decode) and by the
memory wait of a block-RAM load. A write that targets x0 is not
suppressed: it writes zero through row 1.

## Two worked examples

`add x3, x1, x2`: decode selects ADD with both source muxes on registers;
the ALU's `alu_y` passes the priority mux (row 5); x3's entry is written
on the next rising edge; `next_pc = pc + 4`.

`bne x5, x6, -8` (a backward taken edge): the comparator's `~cmp_eq` is
selected by funct3; the next-PC mux's own adder forms `pc + imm` at
the same time; row 3 wins; the PC register loads the target on the next
edge and rvfi reports a beat with `pc_wdata` equal to that target.

**Source:** `rtl/top/kestrel_core.sv` (fetch, source muxes, ALU instance,
comparator, next-PC mux, writeback mux); `common-rv32i/rtl/fub/rv32i_decode.sv`
