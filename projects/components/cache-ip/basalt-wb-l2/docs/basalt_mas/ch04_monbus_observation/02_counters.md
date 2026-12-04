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

Exact 32-bit counters, kept whether or not the observer is built (the `onyx_counters` precedent), so the D9 claim is a count, not an estimate. `cnt_clear` zeroes them in one cycle. The event strobes are registered before they count (ISSUE-004), so a count lands one cycle after its event.

| Counter | Counts |
|---|---|
| `cnt_rd_hit`, `cnt_rd_miss` | read verdicts `HIT` and `ALLOC` |
| `cnt_wr_alloc`, `cnt_wr_hit`, `cnt_wr_merge` | write verdicts `ALLOC`, `HIT` on a `LINE` write, `HIT` on a `PART` write |
| `cnt_pass_rd`, `cnt_pass_wr` | `PASS` and `TAKE` verdicts (pass-through and end-point accesses) |
| `cnt_evict_dev` | lines the end-point walk invalidated |
| `cnt_mem_rd`, `cnt_mem_wr` | master-port AR and AW handshakes (the DRAM-traffic number) |
| `cnt_mshr_full`, `cnt_vict_full` | resource waits |
| `cnt_repl_fallback` | victim choices diverted from `l1_repl`'s (Chapter 2.2) |
| `cnt_vict_err` | victim drains answered with an error |
| `cnt_mshr_occ_sum`, `cnt_mshr_occ_max` | MSHRs busy, summed per cycle, and the maximum |

: Table 4.2: Counters

Every read takes exactly one of `HIT`, `ALLOC`, `PASS` / `TAKE`, and every write one of `HIT`, `ALLOC`, `PASS` / `TAKE`, so `cnt_rd_hit + cnt_rd_miss + cnt_pass_rd` equals the reads accepted and the write sum the writes accepted; the standalone test checks both. The MAS 0.1 `cnt_fwd_miss` is gone: every fill is forwarded.

The no-L2 baseline's memory traffic is onyx's own `onyx_counters` (memory reads, write-backs, absorptions), so the reduction is two counted numbers from one rig.
