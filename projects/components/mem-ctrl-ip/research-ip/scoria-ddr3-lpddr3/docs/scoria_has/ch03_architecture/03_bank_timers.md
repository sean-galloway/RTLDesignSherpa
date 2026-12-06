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

# Bank and Global Timers

Per-bank JEDEC timing is tracked by an FSM-free `mc_bank_timer` per (rank,
bank), stamped by `mc_bank_timers`; cross-bank and bus-turnaround timing by
`mc_global_timers`. Both are common-ip, inside `mc_scheduler_plane`, built and
unchanged for DDR3. Their mechanism is in the pumice HAS (Chapter 3.3) and the
common MAS (chapter 4); this page records what DDR3 changes, which is values,
not structure.

## Per-bank timers

| Timer | JEDEC | Loaded on | Gates | DDR3-800 value (Ch 2.4) |
|------------|----------------|------------------|------------|----------------------------------|
| tRCD | ACT to column | ACT | RD / WR | 13.1 ns |
| tRAS | ACT to PRE | ACT | PRE | 37.5 ns |
| tRC | ACT to ACT, same bank | ACT | ACT | tRAS + tRP |
| tRP | PRE to ACT | PRE or auto-precharge | ACT | 13.1 ns |
| tRTP / tWR | column to PRE | RD / WR | PRE | max(4 nCK, 7.5 ns) / 13.1 ns (LiteDRAM part value) |

: Per-bank timers

The DDR3 write-to-precharge spacing is counted from the write **command**:
WL + BL/2 + tWR, the form gabbro's `T_WR` derivation uses
(`gabbro_core.sv:120-131`). An auto-precharge fires inside the timer when both
the RAS and the precharge-block counts reach zero, so RDA and WRA need no
scheduler PRE.

## Global timers

| Constraint | Scope | DDR3 note |
|-----------------|------------|------------------------------------------------------------------|
| tFAW | per rank | four ACTs per window; 50 ns for the 2 KB page of this part |
| tRRD | per rank | see the DDR3-800 timing table in Chapter 2.4 |
| tWTR | global | from the end of write data: CWL + 4 + tWTR from the WR command |
| tRTW | global | read to write: RL + tCCD + 2 - WL; on this board floored by the PHY read window |
| tCCD | global | 4 nCK, which at 1:4 gearing is one controller cycle (`T_CCD = 1`) |

: Global timers

The global timers publish their readiness from the **next** state of each
counter, so the pick may AND them in directly (pumice ISSUE-018 was the
current-state version letting tCCD and tRTW through one cycle late; proved in
`formal/mc_common/mc_global_timers`).

## BC4 does not change these timers

Under MR0 on-the-fly mode the turnaround and recovery terms keep their BL8
values (Chapter 2.6), so a planned BC4 column command (MC-037) loads the same
timers as a BL8 one. Only fixed BC4 would shorten them, and scoria does not
plan fixed BC4.

## Refresh and ZQ windows

tRFC (and tRFCpb on LPDDR3) and tZQCS are not bank timers; they are down
counters in the pick core, loaded when the REF or ZQCS fires and blocking ACT
(and further maintenance) until they expire.
