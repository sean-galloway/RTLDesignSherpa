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

# Build Plan and Status

gyrfalcon is built in six stages, each gated before the next (PRD §7, riscv-ip/gyrfalcon-rv32ima TASK-001). The table is the status of every structure in the machine on 2026-12-01.

| Stage | What it adds | Gate | Status |
|-------|--------------|------|--------|
| 1 (built) | Scalar out-of-order core: `DISPATCH_W = COMMIT_W = 1`, cacheless, predict-not-taken, `FLUSH_RESTART`; rename, ROB, ALU0 / ALU1 / LS stations, LSU and store buffer, traps, CSRs | rv32ui + rv32mi in spike lockstep; rename and memory directed suites | **Built** (2026-11-29, cef3e8593): FULL 12/12, rv32ui 42/42, rv32mi 12/12, both directed suites at 0/10/25% mem_wait, three planted bugs caught |
| 2 (built) | The M unit issued from ALU1's station: a pipelined two-cycle multiplier (`MUL_DSP = 1`) and `rv32_mdu` as a non-pipelined divider with a busy bit, results on CDB0; independent work passes a busy divide | rv32um, riscv-arch-test M, the "work passes a busy divide" directed test | **Built** (2026-11-29, cd53f2b11): FULL 45/45, rv32um and arch-test M 8/8 on both multiply builds, four planted bugs caught |
| 3 (built) | Dual issue and dual commit: `DISPATCH_W = COMMIT_W = 2`, the fetch pair, intra-pair rename bypass, a second insert port on the ALU stations, two commits a cycle (two stores), RVFI `NRET = 2` | Everything again at width 2, plus the house random-stream generator (G18) | **Built** (2026-11-30): FULL 51/51; random streams locked to spike on both widths (40 seeds at full); ten planted bugs caught; IPC 0.428 to 0.504 on the same streams |
| 4 (built) | The predictor (`rv32_bpred`, `FETCH_W = 2`, trained at commit) and `CKPT_RESTORE` recovery (4 checkpoints, restored in the resolution cycle) | peregrine's predictor streams, recovery suites in both modes, retire-trace equivalence across modes | **Built** (2026-11-30): FULL 108/108; fourteen planted bugs caught; the same-cycle restore chosen over the registered one by OOC measurement (G22); IPC 0.447 to 0.525 on the same streams |
| 5 (built) | `CACHE_EN = 1` in `gyrfalcon_top`: the I\$ (`rv32_icache`, `FETCH_W = 2`, `PC_FREE = 1`), amber as the D\$, the AXI fabric, the CLINT, the uncached window at the ROB head, `fence.i` through the caches; per-port stalls | Everything at `CACHE_EN = 1`, `fence.i`, the interrupt suite | **Built** (2026-12-01): FULL 264/264; every suite on both builds, the cached traces equal to the cacheless ones; fourteen of sixteen planted bugs caught on the first run, one survivor exposing an interrupt bug on uncached loads (fixed); `gyrfalcon_top` routes at 31 MHz (G22) |
| 6 (built) | gyrfalcon-A (`A_EXT = 1`): LR/SC and the AMOs at the ROB head, by a head A unit; the A op dispatches normally and younger work runs behind it | rv32ua, arch-test A, the A directed suite; the baseline trace unchanged | **Built** (2026-12-01): FULL 369/369; rv32ua 10/10, arch-test A 9/9; the baseline's cycle counts unchanged and its decoder proven equal; 25 planted bugs caught; 10.5% fewer cycles than a serializing build on A-heavy streams |

: TASK-001 stages and their status

After stage 6, as their own items (PRD §7): targeted formal (§5; built 2026-12-01, TASK-003), the FPGA measurement on the Nexys A7 (G22; first taken at stage 4 to pick the restore point, 38 to 40 MHz; the finished design 31 to 32 MHz, measured 2026-12-02, TASK-004), these books at their next revision, the book *Simplified RV32IMA: gyrfalcon - out-of-order execution* (written 2026-12-02, TASK-005), and core_drills mode 4 (the rename / ROB viewer; built 2026-12-02, TASK-006, replaying the RTL from a fixture this regression keeps).

## Structure by structure

| Structure | PRD row | Stage |
|-----------|---------|-------|
| Fetch, fetch register (a two-slot buffer from stage 3), JAL redirect at dispatch | §4.2, G13 | 1, 3 |
| Fetch pair, predictor lookup for both slots | G12 | 3 (pair), 4 (predictor) |
| Decode (`rv32i_decode`, `ZICSR = 1`, `M_EXT`, `A_EXT`) | G2 | 1 (`M_EXT = 0`), 2 (M), 6 (A) |
| Rename: map tables, free list, busy bits | G3 | 1 (one a cycle), 3 (two a cycle, intra-pair bypass) |
| ROB (32) | G4 | 1 (one commit a cycle), 3 (two) |
| ALU0, ALU1, LS stations (4, 4, 6) and two CDBs | G5, G11 | 1 |
| M unit on ALU1's station | G11 | 2 |
| Store buffer (8), forwarding, conservative disambiguation | G7, G14 | 1 |
| `FLUSH_RESTART` | G8 | 1 |
| `CKPT_RESTORE` (4 checkpoints) | G8, G13 | 4 |
| Serializing CSR / `mret` / `ecall` / `ebreak` / `fence.i` at the head | G17 | 1 |
| CSR file (`rv32_csr`) | G16 | 1 |
| I\$, amber D\$, AXI fabric, CLINT, uncached window | G15, G16 | 5 |
| A extension | G20, G21 | 6 |
| RVFI with ROB index | G19 | 1 (ROB index), 3 (issue order, dispatch-to-commit latency, `NRET = 2`) |

: Where each structure is built
