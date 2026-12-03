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


# Verification Summary

## What Is Run

| Check | Scope | Result recorded |
|-------|-------|-----------------|
| rv32ui battery | All 42 `rv32ui-p-*` images, pass / fail plus spike lockstep | merlin TASK-001 |
| riscv-arch-test 3.10.0 | `rv32i_m/I`, 39 tests, signatures against spike and Sail | common-rv32i TASK-002 |
| Constrained-random fuzz | Generated RV32I streams vs the golden interpreter (every RVFI field) and spike; 5 / 25 / 200 streams at gate / func / full | |
| Directed hazard suite | Forwarding matrix, load-use distances 0-2, branch after ALU, store-data forwarding, flush during an interlock, JALR forwarding, back-to-back taken branches, load to branch, unread aliasing fields | merlin TASK-001, TASK-004, ISSUE-001 |
| Core regressions | Load behind ALU, load-use retire cycles, `mem_wait` with a load in WB, CSR stub forwarding, `mem_wait` mid-load | |
| Unit tests | The four pipeline registers; the hazard unit matrix | |
| core_drills fixture | Every browser-app pack program, beats and probes against the app's fixture | common-rv32i TASK-003 |
| riscv-formal | 37 instruction checks plus reg, pc_fwd, pc_bwd, liveness, unique (42), with `mem_wait` | merlin TASK-004: 42/42 |

: Verification at a glance

The suite runs through the area Makefile at three levels (`make clean-all && make run-all-{gate,func,full}-parallel` in `dv/tests/`); the MAS Verification chapter lists every test.

## Known Gaps

- `halt_cause` is checked to hold, and `rvfi_trap` to stay low, for several cycles after the halt; two directed programs put a halt cause directly behind the `ecall` (merlin-rv32i BUG-001).
- No bench uses a registered-read instruction memory on `imem_addr_next`; every bench reads `imem_addr` combinationally.
- `dmem_wstrb` while `dmem_req` is low is not checked; the bench memory gates writes on `dmem_req`.

---

**Last Updated:** 2026-11-29
