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

# Xcell: Talking to the Cell

## Encoding

Each context drives one cell of its tetrad -- its input memory, its alu-infer ALU and its result memory -- through seven instructions in the custom-0 opcode space (`0001011`, PRD 3.1). Xcell is built only in `gatling_tetrad` (`gatling_core` parameter `XCELL_EN = 1`); without it the whole opcode is an illegal instruction.

| insn[31:20] | insn[19:15] | funct3 [14:12] | insn[11:7] | Instruction |
|---|---|---|---|---|
| zeros, acc = [21:20] | 00000 | 000 | rd | POP |
| zeros | 00000 | 001 | rs1 | PUSH |
| zeros | 00000 | 010 | 00000 | ECTX |
| zeros | 00000 | 011 | rs1 | FLUSH |
| zeros | 00000 | 100 | rs1 | KICK |
| zeros | 00000 | 101 | rs1 | WAIT |
| idx[11:0] | 00000 | 110 | rd | CFG |
| - | - | 111 | - | reserved: illegal instruction |

: Table 3.5: Xcell encoding (PRD 3.1)

Every Xcell instruction names its one register in bits [11:7]: POP and CFG write it, the others read it. The hardware decodes only the opcode, funct3 and bits [11:7], plus bits [21:20] of POP and bits [31:20] of CFG; the fields shown as zeros are not checked. For POP and PUSH, register x0 means the cell's ALU (Micro Architect, 2026-11-26).

## The instructions

| Instruction | funct3 | Effect | Waits while |
|---|---|---|---|
| `POP x0, acc` | 000 | Issue the cell's configured function (`cfg_func_sel`, `cfg_threshold`) on its next input line, or the next two when `cfg_op_lines` is 2; `acc` (bits [21:20]) is alu-infer's accumulator control: 0 hold, 1 accumulate, 2 clear, 3 drain | the previous issue has not yet been taken by the ALU, or the input memory holds fewer lines than the function takes |
| `POP rd` | 000 | rd <- the next input line | the input memory is empty |
| `PUSH x0` | 001 | Move the ALU's next result into the result memory: the result line, or the compare function's lane mask | no result is ready, or the result memory is full |
| `PUSH rs1` | 001 | rs1 -> the result memory | the result memory is full |
| `ECTX` | 010 | The context is done: it halts with cause 8 and `done[c]` rises | never |
| `FLUSH rs1` | 011 | Hand the cell a drain command: tag = rs1[18:15], destination = rs1[14:0] | the previous FLUSH has not been taken yet |
| `KICK rs1` | 100 | Raise this context's event and post the value rs1 | never |
| `WAIT rs1` | 101 | Continue once every context in the mask rs1[NUM_HARTS-1:0] has kicked or is done | some context in the mask has done neither |
| `CFG rd, idx` | 110 | rd <- cell setting `idx` (bits [31:20]): 0 the element format (`cfg_func_sel[8:7]`), 1 the credit batch (`cfg_credit_batch`); any other index reads 0 | never |

: Table 3.6: Xcell instructions

Each input line read is one consumed line, which the cell's credit block returns to the line's sender as credit (PRD 5); the tetrad reports it on `line_consumed[c]`. Index 2 of CFG, the context ID in the PRD's table, reads 0 like every other unassigned index: contexts are implicit.

## Waiting

A waiting instruction does not retire, writes nothing and leaves the PC, so the context fetches it again in its next slot and it is tried again `NUM_HARTS` clocks later. Nothing is lost and the other contexts never wait for it. This is the interlock the PRD asks for -- "a context that would wait simply isn't scheduled" -- built without letting a context issue sooner than one window after its last instruction.

## KICK and WAIT: a one-shot barrier

Each context has one event bit. KICK sets it; it clears only while the context is held. WAIT completes when every context in its mask has either kicked or finished with ECTX. That is a one-shot barrier per run, which is what a tetrad's group-done needs (Micro Architect, 2026-11-26). A context halted for any other cause never satisfies a WAIT: a locked context is a fault to surface, not a member that finished.

## The program contract

Every wait is for something outside the context -- a line arriving, a result-memory slot draining, the drain controller taking a FLUSH, the ALU taking or returning an invocation -- except in three cases, which only the program can rule out because the thing waited for is the waiting context's own later instruction:

- `PUSH x0` with no invocation outstanding waits for a result that was never issued.
- More than `PIPE_DEPTH + 1` `POP x0` outstanding (issued, not yet retired by a `PUSH x0`), where `PIPE_DEPTH` is alu-infer's in-flight bound (8 in the tetrad): the ALU holds `PIPE_DEPTH`, the issue stager one more, and the next `POP x0` waits for a `PUSH x0` the stalled context can never reach.
- `WAIT` on a context that never kicks or finishes.

Outside those, no Xcell wait can last forever: a bounded-liveness proof on the real core and Xcell unit shows every context retiring at least once every 72 cycles against a fair cell (Chapter 7).

## What a hold does not reset

Holding a context (`hart_run[c] = 0`) clears its event and stall-status bits, nothing else of the cell's. The input and result memories keep their lines and their pointers, an operand pair the ALU has not taken stays offered, a result the ALU has produced stays waiting for a `PUSH x0`, and a FLUSH command not yet taken stays pending. A program restarted on the same cell therefore inherits them. The tetrad program relies on none of this; a loader that restarts a cell mid-stream must drain or reset the cell itself.

## Element data

A line is one 32-bit register (`LINE_W = 32`). With bf16 data a line holds two lanes; packing and unpacking are the program's business (PRD 3.1).
