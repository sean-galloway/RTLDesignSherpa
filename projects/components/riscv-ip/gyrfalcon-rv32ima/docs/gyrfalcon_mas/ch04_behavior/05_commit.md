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

# Commit, Traps, Interrupts and Serialization

**Built (stage 1; two slots from stage 3, the predictor's training from stage 4, the head A unit from stage 6).** The commit decision is combinational on the ROB head. Under `CKPT_RESTORE` a mispredicted branch commits as a normal instruction: its checkpoint restore already repaired the machine (Chapter 4.9).

## The decision

| Term | Definition |
|------|------------|
| `c_irq` | head valid and `rv32_csr`'s registered interrupt decision pending; not while an uncached load is in the LSU (`lsu_uc_busy`) or `fence.i`'s cache sequence is up (`w_fi_req`, cached build, stage 5), nor once the head A unit has started (`am_busy`, stage 6) |
| `c_exc` | head valid, no interrupt, and (head done with an exception, or `hc_ill`: the head is a CSR op on a missing CSR or writing a read-only one, or `am_exc_v`: the head A unit finished with a fault, stage 6) |
| `c_ser_go` | head valid, no interrupt or exception, head serializing, and for `fence.i` the committed stores drained and, cached, `fencei_done` (the D\$ clean and I\$ invalidate, stage 5) |
| `c_fence_go` | head done, a `fence`, no interrupt or exception, committed stores drained |
| `c_normal` | head done, not a fence, not serializing, no interrupt or exception |
| `c_trap` | `c_irq` or `c_exc` |
| `c_amo_go` | the head A unit is done without a fault (stage 6); `c_amo_wb` when rd is not x0 |
| `c_commit` | `c_ser_go` or `c_fence_go` or `c_normal` or `c_amo_go` |
| `c_retire` | `c_trap` or `c_commit`: the head leaves |
| `w_flush` | `c_trap`, or an `mret` / `fence.i` commit, or (`FLUSH_RESTART` only) a normal commit with the mispredict bit |
| `w_redirect_pc` | trap: `mtvec`; `mret`: `mepc`; `fence.i`: PC + 4; mispredict: the resolved next PC |
| `c_trains[k]` | slot k is a branch, JAL or JALR, or was predicted taken (stage 4): its commit writes the predictor |
| `c1_commit` | slot 1 commits with slot 0 (stage 3); stage 4 adds: not when both slots train; under `CKPT_RESTORE` a slot-1 mispredict may commit |

: Commit terms

An interrupt wins over everything (the head does not execute); an exception wins over the head's own execution. The workbook's decision table for the commit outcome enumerates these rows and the invariants that make the rest unreachable.

## mtval and mcause

| Exception | mcause | mtval |
|-----------|--------|-------|
| ECALL | 11 | 0 |
| EBREAK | 3 | the PC |
| IALIGN | 0 | the resolved target (the entry's next PC) |
| LALIGN / SALIGN | 4 / 6 | the access address (an LR's is LALIGN, an SC's or AMO's SALIGN, stage 6) |
| IFAULT (stage 5) | 1 | the PC |
| LFAULT (stage 5) | 5 | the access address (a load's, or an LR's from stage 6) |
| SFAULT (stage 6) | 7 | the AMO's address (its read failed) |
| ILL (decode or head CSR unit) | 2 | the instruction word |
| interrupt | the CSR file's cause | 0 |

: Trap cause and value

## The head CSR unit

A CSR op dispatches only into an empty ROB, so when it reaches the head everything older has committed and nothing else is in flight. At the head, in one cycle: `rv32_csr` is read at the instruction's address; the source is the zero-extended immediate or the PRF value of its rs1 (`h_ps1`, read port 7); `csrrw` always writes, `csrrs` / `csrrc` write only with a nonzero source field; a CSR that does not exist, or a write to the read-only range (address bits 11:10 = 11), is `EXC_ILL`. Otherwise the CSR file is written at the edge, the old value goes to rd on CDB0, and the instruction commits.

## Serialization (G17)

CSR ops, `mret`, `ecall`, `ebreak` and `fence.i` dispatch only into an empty ROB; `r_ser_busy` then blocks dispatch until the instruction leaves the head (commit or trap) or a flush. `ecall` and `ebreak` complete at dispatch with their exception and trap at the head; serializing them changes nothing observable and keeps G17 literal.

## The head A unit (stage 6)

An A op is not serializing: it dispatches into the ROB (no station), one in flight at a time, and younger work dispatches behind it. It reaches the head not done; the head A unit (Chapter 2.1) performs it once the committed stores have drained and the port is idle, claims CDB1 for a cycle, and commit then writes its rd there (`c_amo_wb`) or traps with its fault. The reservation clears on `c_trap` and `c_mret`.

## Interrupts

Taken on the head instruction instead of it committing.  Not taken while the head A unit is busy: once it has issued an access the A op must commit (an interrupted AMO re-executed would apply twice); before it starts, an interrupt is taken on the A op like any other and it re-executes after the handler. The mret progress rule: `w_irq_block` holds the CSR file's decision low from an `mret`'s commit until the next instruction leaves the head.
