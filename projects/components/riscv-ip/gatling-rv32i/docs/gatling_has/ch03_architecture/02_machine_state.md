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

# Programmer-Visible Machine State

## Contexts

Each context is a complete RV32I hart: a PC, registers x0-x31 and its own program/data memory. A program cannot see another context's registers or memory, and cannot tell which context it runs on (context visibility is implicit, PRD 7 item 2). Every context starts at the same `RESET_ADDR`.

### Figure 3.1: What a program sees

![Four harts, one shared datapath, one 16 KB bank each](../assets/graphviz/gatling_programmer_view.png)

Each hart's state is its own; the datapath exists once and serves the harts in strict rotation, so a hart's timing depends on nothing the other harts do. The bank a hart sees is selected by the hart, never by an address bit, which is why four images linked at the same base run side by side. In the tetrad build each hart also reaches its own cell through Xcell, and never another hart's.

| State | Per context | Reset / hold value | Notes |
|---|---|---|---|
| PC | yes | `RESET_ADDR` | Advances at the end of X; not advanced by a halt, an Xcell stall or ECTX |
| x1-x31 | yes | none (no reset) | The register file is block RAM; a program initializes what it reads, as the riscv-tests p-env does |
| x0 | yes | reads 0 | Writes to x0 are discarded |
| Halt state (halted, cause) | yes | 0 | Visible on the `halted` / `halt_cause` ports and, on the board, in STATUS |
| Run bit | yes | 0 on the board (held) | `hart_run[c]`, from the integrator or CTRL |
| CSRs | none | - | Every CSR reads 0 |
| Xcell event bit | yes (tetrad) | 0 | Set by KICK; cleared only while the context is held |

: Table 3.3: Per-context state

## CSRs

There is no CSR state. Every CSR instruction (Zicsr, unpriv §4.2) reads zero and discards its write without trapping. That includes the Zicntr counters (`rdcycle`, `rdtime`, `rdinstret`; unpriv §4.3) and `mhartid` (priv §3.1.5), so a program cannot tell which context it is (by design, PRD 7). There is no trap vector: `mtvec` (priv §3.1.7) is accepted and ignored. A program that needs a time base reads one from its memory map.

## Halts (context-lock)

There are no traps. The exceptions the ISA defines stop the context that raises them, and only that context (context-lock, PRD 7 item 4): instruction-address-misaligned (unpriv §2.1.5), load- and store-address-misaligned (unpriv §2.1.6), ECALL and EBREAK (unpriv §2.1.8) and illegal instruction (priv §3.1.15). ECTX stops its context too, as the normal end of a program.

| Cause | Event |
|---|---|
| 1 | ECALL |
| 2 | EBREAK |
| 3 | Taken branch, JAL or JALR to an address that is not 4-byte aligned |
| 4 | Misaligned load (LH/LHU off a halfword, LW off a word) |
| 5 | Misaligned store |
| 8 | ECTX: the program is done (not an exception; `done[c]` rises with it) |
| 0xF | Illegal instruction (Table 3.1) |

: Table 3.4: Halt causes (rv32i_pkg's encoding, plus gatling's 8)

The halting instruction writes no register and no memory, and its PC is not advanced, so the halted PC names the halting instruction. It still retires: an RVFI beat with `rvfi_trap = 1` for an exception, or with `rvfi_trap = 0` for ECTX. A halted context fetches nothing until it is held and released; the other contexts keep running. The riscv-tests verdict on a context is its last write to gp (x3) before its ECALL halt: 1 is a pass.

## Run control

A held context (`hart_run[c] = 0`) is reset in place: its PC reads `RESET_ADDR`, its halt state clears, its retirement count restarts at 0, and any instruction of it still in the pipeline is discarded in whichever stage holds it. Released, it fetches `RESET_ADDR` in its next F slot. Its registers and memory are not touched; a host reloads the memory while the context is held. In the tetrad build a hold also clears the context's Xcell event and stall-status bits. It does not clear the context's cell: lines in the input and result memories, an ALU invocation in flight and a FLUSH command not yet taken all survive a hold (Chapter 3.3).

## Timing a program can rely on

Every instruction -- ALU, load, store, taken or not-taken branch, and every Xcell instruction that does not wait -- takes exactly `NUM_HARTS` clocks of its context (four in the default build), whatever the other contexts are doing. An Xcell instruction that waits costs `NUM_HARTS` more clocks per turn it waits, and only its own context's.
