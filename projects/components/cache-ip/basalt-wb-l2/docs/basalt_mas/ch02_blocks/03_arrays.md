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

# Arrays, Buffers and Their Ports

## Tag array

`basalt_tag_array`: `SETS` entries of `{valid, dirty, tag}` per way, one block RAM per way, registered read, one write port with a per-way enable. No reset (house SRAM rule); the controller's reset sweep writes Valid = 0 into every set before the first lookup. At the default, 256 x 8 x (2 + 18) bits.

## Data array

`l1_data_array` reused with `SYNC_READ = 1` (the block-RAM shape; the way select rides the cycle after the address):

| Port | Use |
|---|---|
| A (read) | the hit engine: hit jobs into each read's hit buffer |
| B (read) | the victim copy engine: dirty victims into the victim buffer |
| W (write, byte enables) | fill beats (full enables); write-slot beats (the write's strobes) |

: Table 2.4: Data array ports

**Write port.** Fill beats take it first (Chinnakonda §9.10.2), but a write waiting for it takes it after 8 consecutive fill grants and keeps it for its burst (at most 8 beats), so a write waits at most one fill burst and memory's `RREADY` is held low at most 8 cycles at a time (Chinnakonda §8.3).

## Read line buffers

Every read-table entry owns two 8-beat buffers, in two distributed RAMs with one writer each:

| Buffer | Written by | Order |
|---|---|---|
| hit buffer | the hit engine (port A), one beat per cycle | beat order |
| memory buffer | memory R beats for this entry: a fill (always forwarded) or the pass-through read | a fill in line order (read out in the burst's beat order, each beat once its word is in); a pass-through read in beat order, as an 8-beat ring |

: Table 2.5: Read line buffers

So port A never waits on `s_axi_rready`, and memory's R channel waits on it only for a pass-through read longer than 8 beats whose ring has filled (Device and odd-shape bursts only; a recorded v1 limit).

## The fence

A hit job decided before an array write to the same `{set, way}` must read the old bytes. The array write waits while a read-table entry's hit job naming that `{set, way}` has not finished reading port A: a write hit checks before its first beat, and an allocation (a fill or a write) before its `vic_done`. Hit jobs read unconditionally into their own buffers, so the fence clears within the hit engine's backlog, independent of upstream R. A hit decided after the write's verdict finds the line owned and waits, so it never needs the old bytes.
