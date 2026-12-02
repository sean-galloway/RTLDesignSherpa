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

# Fills, Forwarding and the Upstream R Pick

## Sources on upstream R

| Source | Beats from |
|---|---|
| Hit job | data array port A |
| Fill forward | the master port's R, as it is written into the array |
| Pass-through read | the master port's R, unchanged |

: Table 2.4: Upstream R sources

The **upstream R pick** grants one source for a whole piece (8 beats for a line), so pieces never interleave on R; round-robin among sources ready to start. `s_axi_rvalid` leaves a registered skid.

## Forwarding a fill

A fill's waiting read is forwarded from memory's beats rather than replayed from the array after the install, saving the replay's lookup and array read. The rule that keeps this deadlock-free (Chapter 2.8): **the pick grants a fill only when its victim job is done**, and once granted the fill holds the pick until its last beat. A fill whose first beat arrives while the pick is busy with a long upstream stall is **not** held for it: the fill is written into the array without forwarding (`fwd` = 0), and its read replays as a hit after the install. Memory's R channel is therefore never back-pressured by upstream R except during a forward that has already started.

## Pass-through reads

The pass-through register owns the piece's line from the act stage until its last beat; its beats go to upstream R through the pick, which holds the pass-through for the piece, back-pressuring memory's R for that piece only.

## onyx's held beats

onyx holds a memory beat for a slot whose gather is incomplete (`DEFER_AR = 0`, onyx MAS 2.4: `mem_rready` low). Behind basalt this holds basalt's upstream R, so a hit job or a forward stalls behind it, as memory's R stalls today. It cannot deadlock: onyx's gather depends on its peers' snoop responses, never on basalt.
