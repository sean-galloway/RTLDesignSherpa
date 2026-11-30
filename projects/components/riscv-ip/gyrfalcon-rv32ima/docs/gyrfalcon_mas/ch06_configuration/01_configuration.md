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

# Configuration

| Parameter | Default | Legal now (stage 1) | Planned |
|-----------|---------|---------------------|---------|
| `RESET_ADDR` | 0 | any word-aligned address | |
| `DISPATCH_W` | 1 | 1 | 2 at stage 3 (the default then) |
| `COMMIT_W` | 1 | 1 | 2 at stage 3 |
| `NUM_PREGS` | 64 | `32 + ROB_ENTRIES` | |
| `ROB_ENTRIES` | 32 | a power of two | |
| `RS_ALU_ENTRIES` | 4 | >= 1 | |
| `RS_LS_ENTRIES` | 6 | >= 1 | |
| `SB_ENTRIES` | 8 | a power of two | |
| `RECOVERY_MODE` | `FLUSH_RESTART` (0) | 0 | `CKPT_RESTORE` (1) at stage 4, the default then |
| `M_EXT` | 0 | 0 | 1 at stage 2 (the default then) |
| `BP_EN` | 0 | 0 | 1 at stage 4 |
| `CACHE_EN` | 0 | 0 | 1 at stage 5 (inside `gyrfalcon_top`) |
| `A_EXT` | - | - | added at stage 6 |
| `NUM_CKPT` | - | - | 4, added at stage 4 |
| `MUL_DSP` | - | - | added at stage 2 |

: Parameters by stage

A value outside the stage's legal set fails elaboration with an `$error` naming the stage that brings it (and `gyrfalcon_rename` checks the sizing invariant).

The DV top `gyrfalcon_tb_top` exposes `ROB_ENTRIES` and `SB_ENTRIES` (with `NUM_PREGS` derived) so directed tests can shrink the structures.
