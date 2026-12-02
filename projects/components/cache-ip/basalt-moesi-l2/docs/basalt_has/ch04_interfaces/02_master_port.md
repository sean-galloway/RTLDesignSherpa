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

# Master Port (to memory)

A full AXI4 master, `m_axi_*`, on `axi4_master_rd` / `axi4_master_wr` (amber D3), the same widths as the slave port.

## Read IDs

| ARID | Use |
|---|---|
| `0 .. MSHR_COUNT-1` | the fill of MSHR `i`: a whole line, INCR, `ARLEN` 7, full width |
| `MSHR_COUNT` | the one pass-through read in flight (as requested upstream) |

: Table 4.1: Master-port read IDs

Fills complete in any order and are routed by `RID`; up to `MSHR_COUNT + 1` reads are outstanding.

## Write IDs

One write burst at a time, so one ID suffices for correctness; the IDs still distinguish the writer for observation: `0x80 | entry` for a victim drain, `0xC0` for a pass-through write.

## Attributes

Fills and victim drains carry `AxCACHE` = Normal, write-back, read- and write-allocate (`4'b1111`), `AxPROT` from the request that caused them, `AxQOS` / `AxREGION` / `AxUSER` zero. Pass-throughs carry the upstream request's attributes unchanged.
