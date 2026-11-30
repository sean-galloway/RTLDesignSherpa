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

# Plan: gyrfalcon-A (Stage 6)

**Planned (reviewed 2026-11-29).** PRD §4.9, G20, G21. The review raised no open questions here.

- `A_EXT = 1`: decode accepts LR/SC and the nine word AMOs; `misa.A` reads 1 (`rv32_csr`'s `A_EXT`); spike runs `rv32ima`.
- **Non-speculative at the head** (G20): an A instruction dispatches to the LS station and is eligible only when it is the ROB head and every committed store has drained. The LSU then performs it as a read-modify-write through the data port: read the word; for an AMO, compute the new value (the ALU operation named by funct5 on the old value and rs2) and write it; rd gets the old value.
- **Reservation register**: one aligned-word address and a valid bit (G20). `lr.w` sets it; `sc.w` succeeds (writes memory, rd = 0) only while it is valid and matches, else rd = 1 and no write; any `sc.w`, trap, interrupt or `mret` clears it. Generate-gated, absent from the baseline.
- **Hook for the coherent rig**: a snoop touching the reserved line must clear the reservation (onyx N2); the port exists but is tied off until that rig is designed.
- **`aq` / `rl`** (G21): satisfied by construction (the A op runs alone at the head after the buffer drains); decoded, carried and reported on RVFI.
- **Traps**: a misaligned or faulting LR/SC/AMO uses the store causes (6, 7).

## Gate

rv32ua and arch-test A in spike lockstep; the A directed suite (LR/SC success, SC failure across a trap and an interrupt, every AMO, `aq`/`rl` on RVFI); the baseline (`A_EXT = 0`) retire trace unchanged on every stage-1 to stage-5 battery.
