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

# Formal Properties

`formal/basalt/basalt_top/`, SymbiYosys through the house sv2v flatten, at `SETS` 16, `WAYS` 2, `MSHR_COUNT` 2, `VICTIM_DEPTH` 1. Properties live in the harness, never in the RTL. The environment: a symbolic tracked address `A` with a shadow of its line; masters and memory constrained to legal AXI4; memory's response delay bounded by `E`; `s_axi_rready` unconstrained (it may stay low for any time).

| Property | States |
|---|---|
| `ap_t1_read` | a read beat of `A` equals the shadow (the shadow updates at each `BRESP` of a write to `A`) |
| `ap_t2_dirty` | when `A`'s line leaves the array dirty, a victim entry holds it until a memory write of it gets `BRESP` (`OKAY`, or counted as `VICT_ERR`) |
| `ap_t3_order` | two reads with one ID return in order |
| `ap_t4_bresp` | after `BRESP` of a write to `A`, the array or an owner holds the written bytes |
| `ap_t5_owner` | at most one of {MSHR, victim entry, write-hit owner, pass-through register} holds `A`'s line |
| `ap_dev_endpoint` | a Device access to `A` reaches memory only when basalt holds no copy of `A`'s line |
| `ap_fence` | no array write to a `{set, way}` while a hit job naming it has not finished its array read |
| `ap_fill_after_vic` | a fill AR is never issued before its victim job is done |
| `ap_mem_r_free` | `m_axi_rready` low only while a write piece holds the data array's write port, at most `FILL_BEATS` cycles |
| `ap_mshr_bound` | an MSHR retires within its derived bound |
| `ap_vict_bound` | a victim entry releases within its derived bound |
| `ap_wr_bound` | a write's `BRESP` follows its last W beat within a derived bound, with `s_axi_rready` unconstrained |
| `ap_park_ovt` | a ready parked piece is passed at most `(T + 1)(PARK_DEPTH - 1)` times |
| `ap_no_exokay` | no response is `EXOKAY` |

: Table 5.2: Formal properties

Covers for every verdict, both forwarding outcomes, an errored fill with and without forwarding, a drain error, a set conflict, a full park list, a fallback victim choice, and a Device burst over a held dirty line. Each property gets a mutant that must fail. Every run states its time budget at launch and is stopped if its depth stops growing; the full suite runs once at the end of a set of changes, and the `.sby` header records each task's depth, time and exit code.
