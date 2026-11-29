---
title: Board results vs the RTL
summary: A board perf delta is a design delta only after a from-reset run matches the RTL cosim; sweeps carry leftover state and marginal builds misbehave with correct data.
---

# Board results vs the RTL
## A perf-sweep delta is not a design delta until the board matches the RTL from reset (2026-11-07)

The amber FPGA rework (cache-ip items 1/4/6) came back from the pair-rig
perf sweep with ~8% fewer misses on every thrash config while the
resident configs matched the baseline exactly. Two things were wrong with
reading that as a behaviour change. First, the sweep runs its configs
back to back without flushing the caches, so every config after the first
starts from leftover state shaped by the racy shared-region configs
before it; the per-config numbers are not from-reset numbers. Second, the
baseline bitstream was not implementing its RTL: the same baseline RTL
rebuilt with today's flow failed timing (WNS -0.116 ns) and, run from
reset on one config, produced 22,308 misses where the cosim of that RTL
produces 20,442 -- with bit-identical injector CRCs, because a false miss
only refetches. The reworked bitstream matched the cosim exactly (same
CRCs, same run-cycle counts, 20,442) and reproduced its own sweep
run-to-run to the miss, which the old design never did (10-miss jitter
between two baseline runs). The method that settled it, in order of cost:
cosim old vs new RTL on the same config and seeds (bit-identical => not
an RTL change); a from-reset board run of ONE config compared to the
cosim's injector CRCs and fill count; only then an A/B rebuild of the
baseline RTL. The injector CRC alone proves data, not hits: compare the
fill-end count too.

## A proxy A/B settles a rule only in the configs it ran (2026-11-28)

memory-controllers MC-028 settled every rule the two DDR2 row lanes had done
differently by A/B on both perf proxies, in the proxy's default config
(address map and page policy at reset). The hold rule measured neutral on
both cores there and became common. On the board, granite's `every` lost
10-17 % on every `bank_interleave` close-page cell, which the default config
never builds. The cells' levels are refresh-phase draws (ISSUE-007), but they
had never shown this level. Two cells that do not move with the phase fell too,
so it was not a draw. What settled it, cheapest test first:
1. Rerun the old bitstream on the same rig, same day. It reproduced its old
   numbers, so the rig was ruled out.
2. Run the proxy in the board's config (`TEST_ADDR_SCHEME`,
   `TEST_PAGE_POLICY`, the board's `TEST_TREFI`, a fixed `TEST_REF_ALIGN`).
   It matched the board to 1 MB/s.
3. Re-apply the changed rules one at a time on the old tree. That named the
   hold.

The rule: before calling a rule neutral, run the A/B in every board config
the change can reach, not only the proxy's default. Board `windows` alone
would have passed this change too; `every` caught it.
