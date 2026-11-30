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

# Verification Hooks and Coverage

The plan is the HAS, Chapter 7; this chapter is how the DV reaches into the machine.

## Built (stage 1)

| Item | Path |
|------|------|
| DV top | `dv/tb/gyrfalcon_tb_top.sv`: peregrine_tb_top's memory (combinational fetch, registered data read, byte strobes, backdoor loader) |
| TB class | `dv/tbclasses/gyrfalcon/gyrfalcon_tb.py`: `GyrfalconTB`, peregrine's `PeregrineTB` loaded by path, with the out-of-order memory check and `rob_idx` in each beat |
| Batteries | `dv/tests/test_gyrfalcon_battery.py`: peregrine's `battery.py` loaded by path; rv32ui and rv32mi |
| Directed | `dv/tests/test_gyrfalcon_directed.py` with `programs/rename_basic.s`, `programs/mem_basic.s` |
| Waves | `dv/tests/GTKW/gyrfalcon_tb_top/gyrfalcon_tb_top.gtkw`: fetch / dispatch, rename and the map table, the ROB, both CDBs, the stations, the LSU, commit |

: Stage-1 DV

### Internal signals the directed suite counts

| Event | Signal(s) |
|-------|-----------|
| ROB full with the free list empty | `u_rob.full && u_rename.free_empty` |
| Store-to-load forward | `u_lsu.w_ld_fwd` |
| Partial-overlap replay | `u_lsu.w_ld_replay` |
| Load held by an unknown store address | `u_lsu.w_addr_wait != 0` |
| Store buffer full | `u_lsu.sq_full` |
| Mispredict | `rvfi_valid && rvfi_bp_mispredict` |
| Out-of-order completion | a completion port names an entry other than the head while the head is not done |

: Coverage events

`w_addr_wait` exists for this count (it is not used by the logic). Each directed program must reach its events at every `mem_wait` rate, or the run fails.

### Mutation (stage 1)

| Mutant | Caught by |
|--------|-----------|
| Forward from the oldest overlapping store | `mem_basic` test 2; rv32ui `ld_st` |
| No speculative-map restore on flush | rv32mi `lw-misaligned` |
| Loads ignore the older-store-address rule | `mem_basic` test 4 (after it was strengthened to a two-load pointer chase) |

: Stage-1 mutants

## Planned

- **Random streams** (stage 3, G18): a house generator in `dv/`, building on kestrel's and merlin's fuzz generators and `rv32i_interpreter.py`, with a full-field golden diff at retire in addition to spike's (pc, insn) stream.
- **Targeted formal** (after stage 6): properties in an external `formal/gyrfalcon/` harness (no assertions in the RTL), each mutation-checked: in-order commit, precision, recovery correctness in both modes, free-list conservation (every physical register in exactly one of the free list, the committed map, or an in-flight old mapping), bounded liveness of the head, SC failure and reservation granularity.
