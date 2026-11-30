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

# Verification Summary

The detail -- every test, its levels, the mutation runs and the proof setups -- is the GATLING MAS chapter 5. This chapter states what the evidence covers.

| Claim | Evidence |
|---|---|
| Each context executes RV32I correctly | riscv-tests rv32ui-p on all four contexts at once, four different images per round, rotated so every context runs all 42 (168 runs), against kestrel's golden interpreter with spike in lockstep; riscv-arch-test 3.10.0 rv32i_m/I signatures against the RISCOF reference (spike and Sail agree); constrained-random streams on four contexts at once, each against the golden and spike |
| Contexts cannot disturb each other | riscv-formal on context 0 with contexts 1-3 unconstrained every cycle (their instructions, load data and run bits): all 42 checks pass, including `reg`, `pc_fwd` and `pc_bwd` |
| One instruction per context per `NUM_HARTS` clocks, exactly | Every DV test checks each context's beats are whole windows apart; board CYCLES/INSTRET 4.004-4.005 |
| `NUM_HARTS` is a real parameter | The interleave, context-lock and CSR-stub tests rerun on an eight-context build |
| Halts and run control are per context | Every halt kind on its own context while the others run; stops at all four rotation phases; restart; reload one context over AXI4-Lite while another runs |
| Xcell instructions do what Table 3.6 says, on the real cell blocks | `test_gatling_xcell` on `gatling_tetrad`: every instruction, every wait condition, four ALU row families against alu-infer's golden, a MAC chain driven by acc_ctrl, one context stalled for hundreds of cycles while three finish |
| No Xcell wait lasts forever outside the program contract | Bounded liveness on the real core and Xcell unit against a fair abstract cell: every context retires at least every 72 cycles (BMC depth 100); context 0 starving forever does not stop contexts 1-3 |
| The tetrad program runs | DV with random gaps on fill, drain and FLUSH acceptance; the board at N = 96 and N = 384, every result line golden-identical |
| The board build runs | rv32ui 168/168 on the Nexys A7 at 100 MHz, four images at once |

: Table 7.1: What is verified

Every planted RTL mutation listed in the MAS turns a green suite red, and two of them first exposed weak checks, which were tightened before the RTL was trusted.

The signal-contracts workbook `docs/gatling_signal_contracts.xlsx` (generator `docs/gen_gatling_contracts_kmaps.py`) records every gatling-owned decision as a term list, its invariants and a computed decision table, each term quoted from the RTL with its file and line.
