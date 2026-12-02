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

# basalt_counters

Exact 32-bit counters, kept whether or not the observer is built (the `onyx_counters` precedent), so the D9 claim is a count, not an estimate.

| Counter | Counts |
|---|---|
| `cnt_rd_hit`, `cnt_rd_miss` | read pieces by verdict |
| `cnt_wr_alloc`, `cnt_wr_hit`, `cnt_wr_merge` | write pieces by verdict |
| `cnt_pass_rd`, `cnt_pass_wr` | pass-through pieces |
| `cnt_evict_dev` | Device accesses that evicted a held line |
| `cnt_mem_rd`, `cnt_mem_wr` | master-port read and write bursts (the DRAM-traffic number) |
| `cnt_mshr_full`, `cnt_vict_full` | resource parks |
| `cnt_fwd_miss` | fills not forwarded because the forward buffer was busy |
| `cnt_repl_fallback` | victim choices diverted from `l1_repl`'s (Chapter 2.2) |
| `cnt_vict_err` | victim drains answered with an error |
| `cnt_mshr_occ_sum`, `cnt_mshr_occ_max` | MSHR occupancy, summed per cycle and its maximum |

: Table 4.2: Counters

The no-L2 baseline's memory traffic is onyx's own `onyx_counters` (memory reads, write-backs, absorptions), so the reduction is two counted numbers from one rig.
