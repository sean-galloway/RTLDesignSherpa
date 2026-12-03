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

# Request Classes and Flows

## Line pieces

The front end splits every burst into **line pieces**: the beats of the burst that fall in one 64-byte line. A cache's read, write-back or absorption is exactly one piece; an IO burst that crosses lines becomes several; a FIXED burst becomes one piece per beat. Each piece is looked up and handled on its own, and the responses are recombined: R beats leave in the burst's order, and one `BRESP` returns after the last piece completes, carrying the worst response of its pieces.

A write's beats for one piece are collected in the front end's W buffer (one line deep) before the piece is looked up, so whether every strobe is set is known when the piece is classified.

A **Device** burst (non-modifiable) is looked up piece by piece only to evict lines basalt holds; it then goes to memory whole, because AXI4 forbids splitting a non-modifiable transaction.

## Classes

The outer attributes govern a last-level cache (Chinnakonda §14.2): only write-back-allocate traffic allocates.

| Class | `AxCACHE` | Hit | Miss |
|---|---|---|---|
| `RD_LINE` / `WR_LINE` | write-back with an allocate bit, whole line (a write: all strobes) | served / overwritten | allocate |
| `RD_PART` / `WR_PART` | write-back with an allocate bit, any other shape | served / merged | pass through |
| `RD_NA` / `WR_NA` | Normal Non-cacheable, write-through, write-back no-allocate | served / merged | pass through |
| `RD_DEV` / `WR_DEV` | Device (non-modifiable) | evict the line, then pass through | pass through |

: Table 3.1: Request classes

The caches' fills and write-backs are `RD_LINE` / `WR_LINE`. onyx's absorptions are `WR_LINE` as well since onyx BUG-009 (they were `WR_DEV` before it).

A modifiable non-allocating hit is served from, or merged into, the line basalt holds: the line is cacheable data aliased by a weaker attribute, and serving it keeps T1 (Chinnakonda §9.10.12 allows either result with mismatched attributes, provided nothing hangs). A Device access never completes in the array: device loads come from the end point and a device write completes only with the end point's response (Chinnakonda §9.10.7, §7.14), so the held line is evicted first and memory is current when the Device access reaches it.

## Flows

| Class | Hit | Miss |
|---|---|---|
| `RD_LINE` | Burst from the array into a hit buffer | Allocate an MSHR and a way; read out a dirty victim; issue the fill; forward the fill's beats; install at the last beat |
| `RD_PART`, `RD_NA` | Beats from the array | Pass through |
| `WR_LINE` | Overwrite the line, set Dirty | Allocate a way (capturing a dirty victim); write the beats; install Valid + Dirty |
| `WR_PART`, `WR_NA` | Merge under strobes, set Dirty | Pass through |
| `RD_DEV`, `WR_DEV` | Evict (a dirty line drains), then pass through | Pass through |

: Table 3.2: Flows by class and lookup result

A write burst's `BRESP` returns when its last piece is done: in the array for a hit or an allocation, at memory's `BRESP` for a pass-through or a Device write. A piece whose line has an owner waits and is looked up again when that owner retires (Chapter 3.2).
