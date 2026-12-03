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

# Halt, IALIGN, and the System Layer

## The Halt Holding Register

### Figure 4.2: Halt resolution and what it gates

![kestrel_core halt: the three cause sources, halt resolve, the holding register, and the PC, register-write and retire gates](../assets/graphviz/kestrel_halt.png)

Three cause sources enter at the top (decode's causes, the target-alignment test, the access-alignment test from Figure 4.1); the resolve block ORs them, masks the result with `mem_wait` (before the halt only), and feeds the one-bit holding register whose output climbs back into it. Below are the three things a halt gates: the PC load, the register-file write enable and the retire beat. The register-write gate is drawn with its own inputs on purpose: it names the two halts an rd-writing instruction can raise and leaves the branch comparator off that path.

`halt_q` is a one-bit flop that latches any nonzero `halt_cause_eff`:

```
halt_cause_eff = dec_halt_cause
               | (misalign_target ? HALT_IALIGN : HALT_NONE)
               | (ls_misalign ? (dmem_we ? HALT_SALIGN : HALT_LALIGN) : HALT_NONE)
halt_now       = |halt_cause_eff & ~mem_wait
halt_q         <= halt_q | halt_now
halt           = halt_q | halt_now        // visible on the first halting cycle
```

Decode raises `HALT_ECALL (1)`, `HALT_EBREAK (2)`, and `HALT_ILL (F)`; the core raises `HALT_IALIGN (3)`, `HALT_LALIGN (4)` and `HALT_SALIGN (5)` (the misaligned data access, Ch. 4.2). Once latched:

- The PC freezes (`pc <= (halt || mem_wait) ? pc : next_pc`).
- Writeback is suppressed (`rd_wen_eff` gates on `halt_q` and the two halts an rd-writing instruction can raise; the RVFI `rd_wb` gate uses `halt`).
- Retirement stops: `rvfi_valid = w_aresetn & ~halt_q & ~mem_wait`, and since `halt_q` latches on the halting cycle, the halting instruction itself is the last beat — a trap beat with `rvfi_trap = halt_now`.

**What stays on the ports after the halt.** The PC and the register file are frozen, so the halting instruction stays at `imem_rdata` and its decode, target and comparator terms re-evaluate to the same values every cycle. That keeps `halt_now` high and `halt_cause` holding the cause for every cause, 1, 2, 3, 4, 5 and `F`, and `rvfi_trap` stays high (with `rvfi_valid` low, which makes `rvfi_trap` meaningless to an RVFI consumer). Two details make causes 4 and 5 hold: `ls_misalign` is computed from decode's request qualified by the internal reset only (`dec_dmem_req & w_aresetn`), not from `dmem_req`, which `halt_q` forces low; and the port is `halt_cause = (mem_wait & ~halt_q) ? 0 : halt_cause_eff`, so a memory system that keeps `mem_wait` high after a halt on a load (as `kestrel_mem_bram` does) cannot mask it. Before kestrel BUG-001 was fixed (2026-12-02) both terms read the gated request, and causes 4 and 5 fell to 0 the cycle after detection.

A holding register rather than a pulse matters for verification: an external observer sampling any time after the halt sees a stable, unambiguous stopped state with the cause still on the port. The testbench samples four post-halt cycles pinning `halt` raised, `rvfi_valid` low, `rvfi_pc_rdata` frozen and `halt_cause` unchanged.

## The IALIGN Halt (Cause 3)

With IALIGN=32 — no compressed instructions — every fetch must be 4-byte aligned, and unpriv §2.1.5 requires an *instruction-address-misaligned* exception when taken control flow targets an address whose low two bits are not `00`. RISC-V's permission to handle *data* misalignment in hardware does not extend here (kestrel no longer uses that permission either: misaligned data accesses halt with causes 4/5, Ch. 4.2).

The condition, visible only in the core:

```
tgt_lo_pc       = pc[1:0] + imm[1:0]
tgt_lo_jalr     = (rs1_data[1:0] + imm[1:0]) & 2'b10
misalign_link   = (jump & (tgt_lo_pc != 2'b00)) | (jalr & (tgt_lo_jalr != 2'b00))
misalign_branch = branch_taken & (tgt_lo_pc != 2'b00)
misalign_target = misalign_link | misalign_branch
```

This equals `(jump | jalr | branch_taken) & (next_pc[1:0] != 2'b00)`, computed from two-bit adds instead of the 32-bit next-PC adders.

**Why decode cannot catch it:** for JALR the target depends on a register value; for every branch it depends on the taken decision. Decode sees neither — it produces the control bundle, not the data. `rv32i_pkg` states the ownership directly: cause 3 belongs to the core.

**The writeback subtlety.** JAL/JALR set decode's `rd_wen` — they are link instructions, and a taken JAL/JALR that *does* align must write `pc+4`. The misaligned case must not. Rather than teaching decode about alignment, the core gates the register write with the halts that can coincide with an rd write — `rd_wen_eff = rd_wen & ~halt_q & ~mem_wait & ~misalign_link & ~ls_misalign`, where `misalign_link` is the JAL/JALR half of `misalign_target` — and the RVFI report with `halt` itself: `rd_wb = rd_wen & (insn[11:7] != 0) & ~halt`. The two agree because no other halt source sets `rd_wen`; leaving the taken-branch term out keeps the branch comparator off the register-write path (2026-10-20). The trap beat reports the misaligned target on `rvfi_pc_wdata` (it is `next_pc`), exactly what a real trap would record as the faulting address — a detail riscv-formal's checks verify explicitly.

## The System Layer: Stubs, NOPs, and Halts

The thirty-seven base instructions sit inside two opcode classes that belong to the wider system: MISC-MEM (FENCE and friends, unpriv §2.1.7; FENCE.I is Zifencei, §4.1) and SYSTEM (ECALL, EBREAK, and the Zicsr CSR instructions, §4.2; MRET is defined in the privileged Volume II). kestrel has no memory-ordering hardware, no CSR file, and no trap handler, so these classes retire through documented stubs and NOPs. Exactly what that means — including what it does *not* mean:

### FENCE and FENCE.I retire as NOPs

kestrel's imem and dmem are separate ports on a single-cycle core: there is no write buffer to drain, no cache to invalidate, no instruction prefetch to refetch. (`kestrel_mem_bram` fetches one word ahead at `imem_addr_next`; a store to that very word on the same edge may or may not be seen, which RISC-V allows without a FENCE.I between them, Ch. 2.7.) Fence semantics are vacuous at this rung, and decode retires FENCE (MISC-MEM funct3 000) and FENCE.I (funct3 001) as NOPs — one cycle each, no architectural effect. MISC-MEM funct3 2-7 are reserved and halt as illegal. (The one battery test whose program modifies its own instruction stream, `rv32ui-p-fence_i`, works because the *testbench memory* is a single unified array serving both ports — a testbench coherence choice, not a core feature.)

### MRET falls through

MRET (SYSTEM funct3 000, imm12 `0x302`) returns from a machine trap. It is meaningful only when traps exist — trap state, `mepc`, privilege transfers, all rung-3 machinery. kestrel retires MRET as a documented NOP-with-fall-through: the PC advances to pc+4. That choice is not arbitrary: the riscv-tests p-environment points `mepc` at the instruction following its trap stub in the configurations kestrel runs, so pc+4 is exactly what the test expects. This is stated plainly so nobody mistakes it for trap support.

### The CSR class retires as a bounded stub

The six Zicsr forms (SYSTEM funct3 001/010/011/101/110/111) retire through `csr_stub`: decode raises `csr_stub` and `rd_wen`, and the writeback mux substitutes a hard zero. Reads return zero; writes drop on the floor. SYSTEM funct3 100 is reserved and halts as illegal.

Say it plainly: **this is not CSR support.** There is no CSR file, no `mstatus`, no `mtvec`, no counters, and nothing the instructions do has architectural effect beyond a zero written to rd. The stub exists for one bounded reason: the riscv-tests p-environment preamble executes about a dozen CSR instructions plus an MRET before every test body, and without the stub the battery cannot run at all. On the battery programs the only CSR read with rd != x0 is `mhartid` (value 0), which the stub matches. Anything needing real CSR state — trap handlers, counters, feature probing — is out of contract at this rung and fails loudly either as a zero where a nonzero was expected or as a program that halts where it should have trapped. The honesty matters for the ladder: merlin inherits the same stub, and peregrine replaces it with a real machine-mode CSR file. The seam is deliberately visible in the decode table.

## Halt Timing Summary

### Waveform 4.3: Halt on the pins

![Waveform 4.3: the ECALL retires as the trap beat on the detection cycle; from the next cycle the machine is frozen](../assets/wavedrom/wvf_4_3_halt.png)

The ADDI at P retires normally in cycle n-1. The ECALL at P+4 raises `halt_now` in cycle n: `halt` and `halt_cause` are visible that same cycle, the instruction retires as the trap beat (`rvfi_valid` and `rvfi_trap` both high, `rvfi_rd_addr` zero), and the PC does not advance. From n+1 `halt_q` holds and `rvfi_valid` is low; the frozen ECALL keeps `halt_now`, `rvfi_trap` and the cause up until reset.

| Cycle | `halt` | `rvfi_valid` | `rvfi_trap` | PC | Notes |
|-------|--------|--------------|-------------|----|-------|
| Last running cycle | 0 | 1 | 0 | advances | normal retirement |
| Halting cycle | 1 (immediate) | 1 | 1 | frozen from this edge | trap beat; cause on `halt_cause`; no rd/mem fields |
| All later cycles | 1 | 0 | follows `halt_now`: 1 | frozen | `halt_q` holds; cause held |

: Halt timing at the boundary

---

**Last Updated:** 2026-11-29
