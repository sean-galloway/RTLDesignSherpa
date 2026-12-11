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

# Slave Port Timing

| Signal | Source | Combinational path from an input? |
|---|---|---|
| `s_axi_arready` | AR skid | no |
| `s_axi_awready` | the next AW's write slot is idle and the reset sweep done (flops) | no |
| `s_axi_wready` | W line buffer not full, and the current write's `WLAST` not yet taken (flops) | no |
| `s_axi_rvalid`, `s_axi_r*` | R skid | no |
| `s_axi_bvalid`, `s_axi_b*` | the oldest write slot's `BRESP` state | no |

: Table 3.1: Slave port output sources

**Read hit.** The AR is in the skid at cycle 0; it enters the read table at 1 and is picked at 2 at the earliest; its tags are compared at 3 and the verdict is at 4; the hit engine presents beat 0 at 5 and captures it at 6; the R pick names it at 7 and the read stage writes it into the R skid at 8, which presents it at 8 or 9. Beats follow one per cycle while `s_axi_rready` is high.

**Write hit (ISSUE-002).** The AW is taken at cycle 0; the write is picked at 1 at the earliest, compared at 2 and decided (hit) at 3, while its W beats arrive from 1 to 8; each beat is written into the way the cycle after it is in; the hit's event goes out after `WLAST`, and `BRESP` follows the last array beat.

**Read miss (TASK-005).** As a hit to the verdict at 4. With a clean victim and no hit job on the way, the MSHR is allocated and the fill AR is loaded at the verdict, so it is in basalt's AR register at 5 and at the memory pin at 6 (the house AR skid). Memory's first R beat at the pin crosses the R skid, the memory buffer, the R pick and the read stage, and leaves the R skid 4 cycles later. At memory's response delay 1 (first R 2 cycles after its AR) the first R upstream is at 12 and the last at 19.

**Allocating write.** The AW is taken at cycle 0; with W beats back to back the eighth is in at 8; the write is picked at 9, compared at 10 and decided at 11; with no dirty victim and no fence the copy may start at the verdict, so the beats are written from 12 to 19 (later only if a fill holds the write port), and `BRESP` presents the cycle after the last. A dirty victim or a fence holds the copy until it clears.

**Read miss with a dirty victim (TASK-007).** The same cycles as a clean victim when the copy engine is idle and no speculative AR was adopted: the fill AR is in the AR register the cycle after the verdict and the victim's copy-out runs beside the fill (MAS 2.4). Before TASK-007 the AR waited for the copy-out, 11 cycles later.

Every figure here is a handshake latency at basalt's slave port, from the request's handshake to the response's. It is not the load-to-use latency Chinnakonda §9.10.3 asks a CPU designer to quote: Load-to-use runs from an L1's access, and basalt's rigs have no L1; these L2-only figures are for comparing basalt configurations, the use the book allows (HAS 6.4).

These are the RTL's paths at the default parameters, read from the design. `test_basalt_latency` measures them one transaction at a time with every BFM delay at 0 and memory's response delay at 1, and holds each to its count:

| Transaction | Handshakes | Cycles |
|---|---|---|
| whole-line write hit | AW to B / last W to B | 12 / 4 (13 / 5 before the copy started at the verdict; 21 / 13 before ISSUE-002) |
| one-beat partial write hit | AW to B / last W to B | 5 / 4 (6 / 5 before; 7 / 6 before ISSUE-002) |
| whole-line write that allocates | AW to B / last W to B | 20 / 12 (21 / 13 before) |
| Device write (walked, then passed through) | AW to B; memory's own AW to B | 21; 10 |
| whole-line read hit | AR to the last R | 16 |
| whole-line read hit | AR to the first R; AR to the verdict; verdict to the first R | 9; 4; 5 |
| whole-line read miss | AR to the last R | 19 (21 before TASK-005) |
| whole-line read miss | AR to the first R; AR to the verdict; verdict to the fill AR; that AR to the pin; memory's AR to first R; memory's first R to the first R upstream | 12; 4; 1; 1; 2; 4 (14; 4; 3; 1; 2; 4 before) |

: Table 3.2: Measured latency, one transaction at a time

**Writes back to back (ISSUE-005).** The same test then sends 16 whole-line writes to cold lines from four writers at once. From the first AW to the last `BRESP` takes 175 cycles, about 10.9 a line (183 before the copy started at the verdict, 2026-12-06; 140, 8.75 a line, with `WR_SLOTS` 3 or 4: TASK-003), of which 8 a line are the W beats themselves. With one write slot it took 351 (about 22 a line), since each allocating write ran to its `BRESP` before the next AW was taken. With two (Chapter 2.6), the next write's beats come in and its lookup runs while the previous one is copied.

**Writes that evict dirty lines (TASK-004).** `test_basalt_latency_dirty` fills four sets with dirty lines, then sends 64 whole-line writes to new lines in those sets from five writers, so every write evicts a dirty line; a clean stream of the same shape is the control. Steady rate over the last 47 writes, cycles a line:

| Build | Memory delay 1 | Memory delay 16 |
|---|---|---|
| clean control, 3 slots | 8.00 | 8.00 |
| before TASK-004: 3 slots, victim 4 | 10.36 | 10.36 |
| before TASK-004: 4 slots, victim 8 | 9.19 | 9.51 |
| TASK-004: 3 slots, victim 4 | 8.00 | 10.11 |
| TASK-004: 3 slots, victim 8 | 8.00 | 8.00 |

: Table 3.3: Dirty-eviction write stream (simulation)

Three serial costs set the old rate: the write waited for its whole victim copy (about 11 cycles; it now follows the copy-out beat by beat, Chapter 2.6), the copy engine idled a cycle between lines, and the drain sequencer spent 10 cycles a burst (an idle and an AW cycle around the 8 W beats; it now queues the next AW under the current W, Chapter 2.7). At a DRAM-like write response the 4-entry victim buffer then bounds the rate; 8 entries do not.

The measured numbers on the rigs are PRD criterion 5's.
