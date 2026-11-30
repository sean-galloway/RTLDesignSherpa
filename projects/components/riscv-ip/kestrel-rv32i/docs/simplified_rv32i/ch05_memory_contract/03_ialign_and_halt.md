# IALIGN and the Misaligned-Target Halt

## The rule

With IALIGN=32 — no compressed instructions — every instruction fetch
must be 4-byte aligned. The spec (Volume I, section 2.1.5) therefore
requires an *instruction-address-misaligned* exception when taken
control flow — a taken branch, JAL, or JALR — targets an address whose
low two bits are not `00`. RISC-V's permission to handle *data*
misalignment in hardware does not extend here (kestrel halts on misaligned
data anyway, section 2): executing at a misaligned instruction address is
never an option.

## Why decode cannot catch it

The condition needs the *resolved* next PC: for JALR it depends on a
register value, and for every branch it depends on the taken decision.
Decode sees neither — it produces the control bundle, not the data.
kestrel's `rv32i_pkg` comments state the ownership directly: causes 1,
2, and `F` belong to decode; causes 3-5 belong to the core. In
`kestrel_core.sv`:

```
tgt_lo_pc       = pc[1:0] + imm[1:0];
tgt_lo_jalr     = (rs1_data[1:0] + imm[1:0]) & 2'b10;
misalign_link   = (jump & (tgt_lo_pc != 2'b00)) | (jalr & (tgt_lo_jalr != 2'b00));
misalign_branch = branch_taken & (tgt_lo_pc != 2'b00);
misalign_target = misalign_link | misalign_branch;
```

That is `(jump | jalr | branch_taken) & (next_pc[1:0] != 2'b00)`, computed
from two-bit adds so the test does not wait for the 32-bit target adders

— OR-ed into the halt path as `HALT_IALIGN` (`4'h3`), through the same
holding register as every other halt: trap beat, writeback suppressed,
PC frozen, cause on the port.

## The writeback subtlety

JAL and JALR set decode's `rd_wen` — they are link instructions, and a
taken JAL/JALR that *does* align must write `pc+4`. The misaligned case
must not. Rather than teaching decode about alignment, the core gates
the register write with the halts an rd-writing instruction can raise and
the RVFI report with `halt` itself:
`rd_wen_eff = rd_wen & ~halt_q & ~mem_wait & ~misalign_link & ~ls_misalign`
(the halts an rd-writing JAL/JALR or load can raise; equal to gating with
`halt`, without the branch comparator on the path) and
`rd_wb = rd_wen & (insn[11:7] != 0) & ~halt`. The trap beat reports the
misaligned target on `rvfi_pc_wdata` (it is `next_pc`, and `next_pc` is
the misaligned address), which is exactly what a real trap's state would
record as the faulting target — a detail the formal model checks
explicitly.

## The six halt causes, in context

| Cause | Encoding | Raised in | Spec's name for the event |
| --- | --- | --- | --- |
| ECALL | `4'h1` | decode | environment-call exception |
| EBREAK | `4'h2` | decode | breakpoint exception |
| misaligned control-flow target | `4'h3` | core | instruction-address-misaligned exception |
| misaligned load | `4'h4` | core | load-address-misaligned exception |
| misaligned store | `4'h5` | core | store/AMO-address-misaligned exception |
| illegal encoding | `4'hF` | decode | illegal-instruction exception |

: Halt causes and their spec counterparts

Every row is a case where RV32I mandates a trap and kestrel — having no
trap machinery — substitutes a halt with the cause on a port. The RVFI
trap beat keeps the event architecturally visible: riscv-formal's checks
require exactly this reporting, and the suite's later rungs replace the
halt with real trap delivery. This table is the seam.

## The fence_i connection

rv32ui-p-fence_i is the one battery test whose program modifies its own
instruction stream between fetches. The core's Harvard contract says
nothing about store-to-fetch visibility, so the *testbench* provides it:
one unified memory array serves `imem_rdata` and `dmem_rdata`, and
FENCE.I's NOP retirement is sufficient because there is no cache to
invalidate and no prefetch to refetch. The test passing is evidence of
the testbench's coherence choice, not of a core feature — and the book
says so because the distinction matters the moment a real cache enters
at rung 3.

**Source:** RISC-V Instruction Set Manual, Volume I, sections 1.5,
2.1.5; `common-rv32i/rtl/includes/rv32i_pkg.sv` (cause encoding and ownership comment),
`rtl/top/kestrel_core.sv` (misalign_target, writeback gating),
`common-rv32i/rtl/fub/rv32i_decode.sv`; task-9 report (the formal CEX that pinned this)
