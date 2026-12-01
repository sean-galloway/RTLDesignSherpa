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

# ISA Scope and Flavors

Two flavors, one core, one directory (PRD §3, G2):

| Flavor | `A_EXT` | ISA | Golden model | Stage |
|--------|---------|-----|--------------|-------|
| gyrfalcon (baseline) | 0 | RV32IM + Zicsr + Zifencei, machine mode: peregrine's ISA exactly | spike `rv32im_zicsr_zifencei` | 1 (RV32I), 2 (M) |
| gyrfalcon-A | 1 | baseline + Zalrsc (`lr.w`, `sc.w`) + Zaamo (the nine word AMOs) | spike `rv32ima_zicsr_zifencei` | 6 (built) |

: Flavors

- `A_EXT = 0` is behavior-identical to the baseline for every non-A program, and the A machinery is generate-gated: absent from the baseline build, not idle.
- **`M_EXT = 1` from stage 2** (the default): the M unit is built, `misa.M` reads 1 and every battery runs spike as `rv32im_zicsr_zifencei`. `M_EXT = 0` leaves the M encodings illegal (the stage-1 build).
- `fence` orders memory by draining the committed stores before it commits (Chapter 4). `fence.i` is a serializing instruction: it commits once the committed stores have drained, and fetch restarts at the next instruction (stage 5 adds the D\$ clean and I\$ invalidate, peregrine's P10 sequence).
- `wfi` retires as a no-op (the shared decoder's behavior, as in peregrine).
- Misaligned loads, stores, LR/SC and AMOs trap; none is emulated or split.
- **gyrfalcon-A's encodings** (stage 6): funct3 010 (word) only; an LR with a nonzero rs2 field, a doubleword AMO (funct3 011), Zacas (`amocas.w`) and the reserved funct5 values are illegal instructions. `aq` and `rl` are accepted on every A op and change nothing (Chapter 3.3).
