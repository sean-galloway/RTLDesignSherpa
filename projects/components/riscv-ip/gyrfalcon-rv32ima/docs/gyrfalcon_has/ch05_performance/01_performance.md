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

## Latencies (built, stages 1-3)

| Path | Cycles | Note |
|------|--------|------|
| Fetch to dispatch | 1 | The fetch buffer; dispatch the next cycle, up to two a cycle (stage 3) |
| Dispatch to issue | 1 at the earliest | Station entries are written at the dispatch edge |
| ALU op | 1 execute cycle | A dependent ALU op issues the cycle after its producer (wakeup on the producer's CDB broadcast, value bypassed) |
| Load | 2 after issue | Address stage, then the writeback stage (forwarded or from memory) |
| Store | 1 after issue | Address and data into the buffer; drains after commit |
| Commit | up to 2 a cycle | The head must be complete the cycle before; the second only behind a normal first (stage 3) |
| Mispredict (`FLUSH_RESTART`) | the branch's wait to reach the head, plus 2 | Flush at commit, refetch, dispatch |
| JAL | 1 bubble | Redirected at dispatch: the fall-through word fetched behind it is dropped (no wait for execute) |
| Serializing instruction | ROB drain plus 1 | Dispatch waits for an empty ROB |

: Latencies

Measured on the stage-1 directed programs (no memory stalls): `rename_basic` retires 134 instructions in 182 cycles, `mem_basic` 204 in 293. These are directed tests, not benchmarks.

### Dual issue (stage 3)

The G18 random streams, the same 40 seeds (2026000-2026039, 600 shapes each) on both builds, retire 109,658 instructions up to each tohost store:

| Build | Cycles | IPC |
|-------|--------|-----|
| `DISPATCH_W = COMMIT_W = 1` | 256,437 | 0.428 |
| `DISPATCH_W = COMMIT_W = 2` | 217,618 | 0.504 |

: Width A/B on the random streams

Dual issue takes 15.1% of the cycles off. The streams are written to stress the machine, not to model a workload. Every taken branch and JALR mispredicts and pays `FLUSH_RESTART` at commit until the stage-4 predictor. Traps, fences, `fence.i` and divides are frequent. So the absolute IPC is low, and the gain is the floor of what width buys. On the two-wide build, 77,197 cycles dispatched a pair and 39,956 committed one; 8,202 pairs split because both slots were memory operations.

## Clock (planned)

G22: measured out of context on the Nexys A7 (xc7a100t-1) with the 0.2 ns uncertainty budget, against the 75 MHz floor set for peregrine (P14). Wakeup / select and the rename bypass are the expected critical paths. Measured after stage 6.
