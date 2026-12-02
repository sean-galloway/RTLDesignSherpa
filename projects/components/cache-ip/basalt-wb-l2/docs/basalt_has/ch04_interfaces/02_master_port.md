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
| `0 .. MSHR_COUNT-1` | the fill of MSHR `i`: a whole line from its base, INCR, `ARLEN` 7, full width |
| `MSHR_COUNT` | the one pass-through read in flight (as requested upstream) |

: Table 4.1: Master-port read IDs

Fills complete in any order and are routed by `RID`; up to `MSHR_COUNT + 1` reads are outstanding. `RREADY` is held low only while a write holds the data array's write port, at most one line (MAS 3.2).

## Writes

Bursts issue one at a time; up to `VICTIM_DEPTH` victim drains (`AWID` = the entry index) and one pass-through write (`AWID = VICTIM_DEPTH`) are outstanding, their W beats in AW order, their responses in any order. `BREADY` is always high.

## Attributes

| Transaction | `AxCACHE` | `AxPROT` | `AxLOCK` | QOS / REGION / USER |
|---|---|---|---|---|
| Fill, victim drain | `4'b1111` | `3'b000` | 0 | 0 |
| Pass-through | upstream's | upstream's | 0 | upstream's |

: Table 4.2: Master-port attributes

Memory behind basalt must not filter on `AxPROT` for fills and drains: they carry no requester's protection (Chinnakonda §14.38).
