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

| Parameter | Default | Legal now (stage 6) | Planned |
|-----------|---------|---------------------|---------|
| `RESET_ADDR` | 0 | any word-aligned address | |
| `DISPATCH_W` | 2 (stage 3) | 1 or 2 | |
| `COMMIT_W` | 2 (stage 3) | 1 or 2 | |
| `NUM_PREGS` | 64 | `32 + ROB_ENTRIES` | |
| `ROB_ENTRIES` | 32 | a power of two | |
| `RS_ALU_ENTRIES` | 4 | >= 1 | |
| `RS_LS_ENTRIES` | 6 | >= 1 | |
| `SB_ENTRIES` | 8 | a power of two | |
| `RECOVERY_MODE` | `CKPT_RESTORE` (1, stage 4) | 0 or 1 | |
| `RESTORE_REG` | 0 (stage 4, G22) | 0 or 1 | 1 builds the registered-restore variant |
| `M_EXT` | 1 (stage 2) | 0 or 1 | |
| `BP_EN` | 1 (stage 4) | 0 or 1 | |
| `BTB_ENTRIES`, `BHT_ENTRIES` | 32, 256 (stage 4) | powers of two, BHT >= BTB | |
| `CACHE_EN` | 0 (the core); 1 inside `gyrfalcon_top` (stage 5) | 0 or 1 | |
| `UC_BASE`, `UC_MASK` | `0x1000_0000`, `0xF000_0000` (stage 5) | any; the CLINT decode wins | |
| `A_EXT` | 0 (the baseline); 1 builds gyrfalcon-A (stage 6) | 0 or 1 | also on `gyrfalcon_top` |
| `NUM_CKPT` | 4 (stage 4) | a power of two >= 2 | |
| `MUL_DSP` | 1 (stage 2) | 0 or 1 | |

: Parameters by stage

A value outside the stage's legal set fails elaboration with an `$error` naming the stage that brings it (and `gyrfalcon_rename` checks the sizing invariant).

The DV top `gyrfalcon_tb_top` exposes `ROB_ENTRIES` and `SB_ENTRIES` (with `NUM_PREGS` derived) so directed tests can shrink the structures. `gyrfalcon_sys_tb_top` exposes the same, plus `MTIME_DIV` and `RSP_SCRAMBLE` (peregrine's amber response scrambler).

`gyrfalcon_top` adds the cached build's parameters (stage 5): `ICACHE_BYTES` 4096 and `ICACHE_LINE` 64 (peregrine P9), `AXI_DW` 64 (required: the fetch pair is one I\$ beat), `AXI_IW` 4, `MTIME_DIV` 1, amber's `DC_SETS` / `DC_WAYS` / `DC_LINE` 128 / 4 / 64 (32 KiB), and `UC_BASE` / `UC_MASK`, passed to the core.
