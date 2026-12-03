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

# Verification Strategy

PRD D10 and success criteria 1 to 4.

## Simulation

Pattern-B cocotb at gate / func / full under `projects/components/cache-ip/basalt-wb-l2/dv/`. Masters and memory are RDS-DV AXI4 BFMs. The oracle is a shadow memory updated at each `BRESP` and checked on every read beat; it is exact because basalt's contract is memory's. The grid crosses geometry x `REPL_POLICY` x `MSHR_COUNT` x `VICTIM_DEPTH` x a traffic mix (line and partial reads and writes, non-modifiable accesses, reused and fresh IDs, memory-side ready and latency randomization).

**Parity.** For a single request stream, basalt's hit and miss counts equal the cache simulator's for LRU, FIFO and RANDOM on the family trace suite.

**In the system.** onyx's pair-rig grid runs unchanged with basalt on onyx's memory port; its lockstep model and scoreboards are the check.

## Formal

SymbiYosys at the tiny geometry (16 sets, 2 ways) under `formal/basalt/`, with properties outside the RTL (house rule: no assertions in RTL):

- **Safety** with one symbolic tracked byte and shadows of it in memory and upstream: T1, T2, T3, T5 and T7, by BMC to a stated depth (MAS Chapter 5.2).
- **Bounded waits:** the read table's overtake bound (`(T + 1)(RD_INFLIGHT - 1)` passes) and memory R's (a fill beat waits only on the write slot's array write, at most 8 cycles). The MSHR, victim and write-response time bounds need fairness on memory and upstream W and lie past the depth BMC reaches; they are open (cache-ip/basalt-wb-l2 ISSUE-001).
- **Mutants** for each property, failing at the reported step.
- Every run states its time budget at launch and is stopped when its depth stalls; when several changes land together, the full suite runs once, at the end.
