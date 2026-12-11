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

# Miss File

**Unit:** `basalt_ctrl`. `MSHR_COUNT` entries, used by read allocations only; a write allocation is owned by the write slot.

| Field | Meaning |
|---|---|
| `busy` | the entry owns its line (from the verdict to the last fill beat, or to an errored fill's invalidation) |
| `line`, `set`, `way` | the line (CAM key) and its way |
| `ent` | the waiting read's read-table entry |
| `vh`, `vi` | a dirty victim, and its victim entry |
| `vd` | `vic_done`: no victim, or its copy-out has started (or starts the next cycle: an idle copy engine at the verdict), and no hit job on the way is unfinished |
| `ar` | the fill AR is loaded |
| `beat`, `err` | fill beats written; an error response seen |

: Table 2.6: MSHR entry

## Fill

The fill AR (`ARID` = entry index, the line base, `ARLEN` 7, full width, INCR, `ARCACHE` `1111`, `ARPROT` `000`) is offered **once `vd` is set**, round robin with the pass-through read. When the victim is clean (or the way invalid) and no hit job is reading the way, `vd` is set at allocation and the fill is an AR candidate in its own verdict cycle, so its AR is in the AR register the cycle after the verdict (TASK-005, 2026-12-08; it was two cycles later: `busy`, then `vd`, then the AR register). A dirty victim's fill waits only for its copy-out to **start** (TASK-007, 2026-12-10; it waited for the copy to finish, 11 cycles a dirty miss). The copy engine never stalls once it starts: it presents beat k of the head entry on port B k cycles after beat 0. So when the copy engine is idle at the verdict (`vic_cp_idle`), `vd` is set at allocation, as for a clean victim: the victim is reserved in the verdict cycle t, its beat k is read at t+1+k, and the fill's beat k cannot reach the write port before t+2+k. When the engine is busy with an earlier victim, `vd` is set once it has presented this victim's beat 0 (`vic_rd_e`, `vic_rd_n`). Either way the copy-out reads every beat of the old line at least a cycle before the fill can write it. Memory R waits on nothing new, and `ap_mem_r_free` is unchanged. An adopted speculative read whose victim needed a job cannot keep its burst: its AR left at the pick, ahead of the copy. The burst is skipped, and the fill AR is reissued once its last beat is in and the copy-out has started (below). Each beat is routed by `RID`, written into the way (taking the write port, Chapter 2.3) and into the read's memory buffer in the same cycle: every fill is forwarded, so memory's R channel and the MSHR never wait for upstream R.

## The speculative AR (SPEC_EN, TASK-006)

With `SPEC_EN` 1 (the default build), a read-table pick of a whole-line (`LINE`) read may reserve a free MSHR and send its AR the next cycle, two cycles before the verdict. Two conditions must hold:

- **The stale-data gate is open:** no victim entry is busy (an entry stays busy to its memory `BRESP`), and no write slot has a write bound for memory. Every write that reaches memory after this AR is then decided after this lookup's verdict, so it is younger than the read.
- **The `cfg_spec_mode` input allows it:**
  - 0 off;
  - 1 predicted: a miss among the last four read verdicts, and none of those a miss whose victim needed a job;
  - 2 always;
  - 3 predicted on misses alone.

  basalt_top has the input and no register for it. On the rigs, the client's `CTRL` register drives it; the Genesys2 client resets it to 1.

The verdict then decides what happens to the read:

- **A miss that allocates adopts it.** If its victim needed a job (dirty, or the way fenced by a hit job, `!w_m_vd0`), the burst cannot be kept, because its beats could reach the way before the victim is copied out. The burst is skipped (`r_m_skip`: its beats are taken and written nowhere), and the fill AR is offered again only once both the skipped burst's last beat is in and `vd` is set (the copy-out has started, above).
- **Any other verdict drops it**, and its beats are discarded.

A reserved MSHR's beats wait for the verdict, at most a cycle.

## Retire

After the eighth beat the entry is free; its line's data is in and its tag was written at the verdict. **An errored fill** (any beat not `OKAY`) has already sent its error upstream with the beats; the entry stays busy and takes a pick cycle to invalidate its way, then frees. The read is answered once and never re-fetches (Chinnakonda §8.1).

## Why second requests wait

onyx never has two reads of one line in flight, so a second access to an MSHR's line is an IO access or a write. It waits on the MSHR and is looked up again after it frees. No merge logic, no secondary-miss list.
