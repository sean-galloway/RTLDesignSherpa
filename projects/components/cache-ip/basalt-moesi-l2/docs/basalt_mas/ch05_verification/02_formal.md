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

`formal/basalt/basalt_top/`, SymbiYosys through the house sv2v flatten, at `SETS` 16, `WAYS` 2, `MSHR_COUNT` 2, `VICTIM_DEPTH` 1. Properties live in the harness, never in the RTL. The environment: a symbolic tracked address `A` with a shadow of its line; masters and memory constrained to legal AXI4; memory's response delay bounded by `E`.

| Property | States |
|---|---|
| `ap_t1_read` | a read beat of `A` equals the shadow (the shadow updates at each `BRESP` of a write to `A`) |
| `ap_t2_dirty` | when `A`'s line leaves the array dirty, a victim entry holds it until a memory write of it gets `BRESP` |
| `ap_t3_order` | two reads with one ID return in order |
| `ap_t4_bresp` | after `BRESP` of a write to `A`, the array or an owner holds the written bytes |
| `ap_t5_owner` | at most one of {MSHR, victim entry, pass-through} holds `A`'s line |
| `ap_fence` | no array write to a `{set, way}` while a hit job names it |
| `ap_mshr_bound` | an MSHR retires within its derived bound |
| `ap_vict_bound` | a victim entry releases within its derived bound |
| `ap_park_ovt` | a ready parked piece is passed at most `(T + 1)(PARK_DEPTH - 1)` times |

: Table 5.2: Formal properties

Covers for every verdict, both forwarding outcomes, a set conflict, a full park list, and a fallback victim choice. Each property gets a mutant that must fail. Every run states its time budget at launch and is stopped if its depth stops growing; the full suite runs once at the end of a set of changes, and the `.sby` header records each task's depth, time and exit code.
