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

# Arrays and Their Ports

## Tag array

`basalt_tag_array`: `SETS` x `WAYS` entries of `{valid, dirty, tag}` on `sdpram_core` with a registered read: one read port (the lookup's L0) and one write port (Chapter 2.2). At the default, 256 x 8 x (2 + 18) bits.

## Data array

`l1_data_array` reused with `SYNC_READ = 1` (the block-RAM shape):

| Port | Use |
|---|---|
| A (read) | hit jobs: 8 beats per line piece, or the piece's beats |
| B (read) | victim jobs: 8 beats of the dirty victim into the victim buffer |
| W (write, byte enables) | fill beats (full enables), allocating write beats, write-hit merges (the piece's strobes) |

: Table 2.2: Data array ports

**Write port priority:** fill beats first, then write beats (jet J2: fills must retire). A write piece's beats wait in the W line buffer while a fill uses the port.

## The fence

A hit job decided before an array write to the same `{set, way}` must read the old bytes. The **hit job queue** (`HJQ_DEPTH` = 2: one active on port A, one pending) is a small CAM: an array write to `{set, way}` waits while any queued or active hit job names that `{set, way}`. A hit job decided after the write's verdict sees the line as owned (MSHR) or already written, so it never needs the old bytes.

A victim job is ordered the same way: an allocation's fill beats and write beats wait for its victim job, and the victim job (on port B) starts at the act stage, so it reads the victim's bytes before any write to the way.
