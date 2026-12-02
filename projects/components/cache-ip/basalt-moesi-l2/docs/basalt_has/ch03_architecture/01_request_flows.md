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

## Classes

| Class | Condition (per piece) | Allocates |
|---|---|---|
| `RD_LINE` | read of the whole line, Modifiable | yes |
| `RD_PART` | any other read piece, or a non-modifiable read | no |
| `WR_LINE` | write of the whole line with every strobe set, Modifiable | yes, without a fetch |
| `WR_PART` | any other write piece, or a non-modifiable write | no |

: Table 3.1: Request classes

onyx's line reads, write-backs and absorptions are always single `RD_LINE` / `WR_LINE` pieces. The other classes exist for the IO port and for standalone masters.

## Flows

| Class | Hit | Miss |
|---|---|---|
| `RD_LINE` | Burst from the array (8 beats) | Allocate an MSHR and a way; issue the fill; forward the fill's beats as they land; install the tag at the last beat |
| `RD_PART` | Beats from the array, at the piece's addresses | Pass through: the piece read from memory, beats forwarded |
| `WR_LINE` | Overwrite the line, set Dirty | Allocate a way (capturing a dirty victim); write the beats; install Valid + Dirty |
| `WR_PART` | Merge under strobes, set Dirty | Pass through: the piece written to memory |

: Table 3.2: Flows by class and lookup result

A write burst's `BRESP` returns when its last piece is done: in the array for a hit or an allocation, at memory's `BRESP` for a pass-through. A piece whose line is owned by an MSHR, a victim-buffer entry or a pass-through waits and is looked up again when that owner retires (Chapter 3.2).
