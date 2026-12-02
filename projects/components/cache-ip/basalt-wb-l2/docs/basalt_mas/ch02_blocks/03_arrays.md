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

`basalt_tag_array`: `SETS` x `WAYS` entries of `{valid, dirty, tag}` on `sdpram_core` with a registered read: one read port (the lookup's L0) and one write port (Chapter 2.2). At the default, 256 x 8 x (2 + 18) bits.

## Data array

`l1_data_array` reused with `SYNC_READ = 1` (the block-RAM shape):

| Port | Use |
|---|---|
| A (read) | hit jobs into a hit buffer |
| B (read) | victim jobs into the victim buffer |
| W (write, byte enables) | fill beats (full enables), allocating write beats, write-hit merges (the piece's strobes) |

: Table 2.3: Data array ports

**Write port.** Fill beats take it first (Chinnakonda §9.10.2: fills have the highest priority for the array), but a write piece waiting for it takes it after at most `FILL_BEATS` consecutive fill beats, so a write waits at most one fill burst at a time (Chinnakonda §8.3: no fixed priority without a bound).

## R line buffers

Every source of upstream R data lands in a line-deep buffer first, so the array and memory's R channel never wait on `s_axi_rready`:

| Buffer | Count | Filled from | Freed when |
|---|---|---|---|
| Hit buffer | 2 | port A, one beat per cycle after its registered read | its piece's last beat leaves on R |
| Forward buffer | 1 | a forwarded fill's beats, as memory delivers them | its piece's last beat leaves on R |
| Pass-through buffer | 1 | the pass-through read's beats | its piece's last beat leaves on R |

: Table 2.4: R line buffers

A hit job reads all its beats into its hit buffer in `nbeats + 1` cycles, whatever upstream R is doing.

## The fence

A hit job decided before an array write to the same `{set, way}` must read the old bytes. The **hit job queue** (`HJQ_DEPTH` = 2, one per hit buffer) is a small CAM: an array write to `{set, way}` waits while a hit job naming it has not finished reading port A. Because hit jobs read into their buffers unconditionally, the fence clears within `2 x (FILL_BEATS + 1)` cycles, independent of upstream R. A hit job decided after the write's verdict finds the line owned (an MSHR, a victim entry or the write-hit owner) and parks, so it never needs the old bytes.

A victim job (port B) starts at the act stage of its allocation or eviction, behind the fence, and reads the victim before any write to its way.
