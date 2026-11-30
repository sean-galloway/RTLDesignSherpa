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

# Performance Characteristics

gyrfalcon has no performance target (PRD §2): CPI and clock are reported, not chased, and the book is expected to say, with numbers, that it is slower per clock than a well-tuned in-order core on many kernels.

## Latencies (built, stage 1)

| Path | Cycles | Note |
|------|--------|------|
| Fetch to dispatch | 1 | The fetch register; dispatch the next cycle |
| Dispatch to issue | 1 at the earliest | Station entries are written at the dispatch edge |
| ALU op | 1 execute cycle | A dependent ALU op issues the cycle after its producer (wakeup on the producer's CDB broadcast, value bypassed) |
| Load | 2 after issue | Address stage, then the writeback stage (forwarded or from memory) |
| Store | 1 after issue | Address and data into the buffer; drains after commit |
| Commit | 1 per cycle | The head must be complete the cycle before |
| Mispredict (`FLUSH_RESTART`) | the branch's wait to reach the head, plus 2 | Flush at commit, refetch, dispatch |
| JAL | 1 bubble | Redirected at dispatch: the fall-through word fetched behind it is dropped (no wait for execute) |
| Serializing instruction | ROB drain plus 1 | Dispatch waits for an empty ROB |

: Stage-1 latencies

Measured on the stage-1 directed programs (no memory stalls): `rename_basic` retires 134 instructions in 182 cycles, `mem_basic` 204 in 293. These are directed tests, not benchmarks; benchmark CPI is a stage-3 and stage-5 measurement.

## Clock (planned)

G22: measured out of context on the Nexys A7 (xc7a100t-1) with the 0.2 ns uncertainty budget, against the 75 MHz floor set for peregrine (P14). Wakeup / select and the rename bypass are the expected critical paths. Measured after stage 6.
