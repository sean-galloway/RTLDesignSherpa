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

# Halt and Run Behavior

## A halt, cycle by cycle

A halt is resolved in X for the context X holds. At the end of that X cycle the context's `halted[c]` rises with its cause, and its PC is not written. The next cycle the instruction retires in W: the RVFI beat carries `rvfi_trap = 1` (an exception) or `rvfi_trap = 0` (ECTX), with no register write and, for a misaligned access, no memory fields. The context's next F slot sees `halted[c]` and fetches nothing; its slot in the rotation stays empty. The other contexts are unaffected.

The cause stays on `halt_cause[c]` until the context is held. On the board `gatling_mem_bram` latches `halted` and the cause into the context's STATUS register on the next edge and freezes its CYCLES count, and keeps them after the host holds the context, so the verdict can be read at leisure.

## Holding and releasing a context

`hart_run[c] = 0` takes effect on the next edge for every part of context c:

- the instruction of c in F is not fetched, and an instruction of c in D, X or W is discarded in that stage: no PC write, no register write, no memory write, no RVFI beat;
- `halted[c]`, `halt_cause[c]` and the retirement order clear;
- the PC reads `RESET_ADDR` from then on.

When `hart_run[c]` rises the context fetches `RESET_ADDR` in its next F slot, with its retirement order at 0, and its first instruction retires three clocks later, in W, as any other. In the tetrad build a hold also clears the context's Xcell event bit and stall status; the cell itself is not reset (Chapter 3.3).

## Reloading one context on the board

1. Write CTRL with the context's run bit cleared and the others' unchanged.
2. Write the new image into the context's bank (writes to a running context's bank are dropped, so this order matters).
3. Write CTRL with the context's run bit set. STATUS, CYCLES, INSTRET and GP of that context clear on the rising bit.
4. Poll STATUS until `halted`; read GP for the verdict and CYCLES / INSTRET for the CPI.

The other contexts run throughout.

### Figure 4.1: The run/halt life of one context

The states below are per context; the other contexts are in states of their own.

```mermaid
stateDiagram-v2
    [*] --> Held: reset (run = 0)
    Held --> Running: hart_run rises (fetch RESET_ADDR next slot)
    Running --> Halted: exception or ECTX resolved in X
    Running --> Held: hart_run falls (in-flight instruction discarded)
    Halted --> Held: hart_run falls (halt and cause clear)
    Running --> Running: Xcell wait (same instruction next slot)
```

A halted context leaves the Halted state only through Held; there is no way for a program to resume it.
