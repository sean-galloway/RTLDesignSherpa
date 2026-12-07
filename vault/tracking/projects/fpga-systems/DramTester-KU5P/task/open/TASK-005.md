# TASK-005: PCB layout for the XCKU5P carrier

**Priority:** P2
**Status:** open
**Owner:** TBD

Filed 2026-12-06 at the Micro Architect's request (area created the same day; see the area INDEX for the decisions settled at creation).

Re-route Antmicro's rev 2.x layout for the TASK-004 schematic, keeping its stackup and placement wherever the schematic did not change.

Scope:

- stackup and impedance: keep Antmicro's unless TASK-002 power changes force a plane change; record the fab house's stackup and impedance table;
- memory interface routing rules per AMD UG583 (UltraScale PCB design): length matching within byte lanes and for command/address/clock, per the fastest memory type targeted;
- power distribution: decoupling per UG583 for the XCKU5P, plane sizing for the TASK-002 budget;
- DRC clean in KiCad, with every waived DRC message listed and justified.

Done when: DRC is clean, the length-match report meets the UG583 rules, and the layout is reviewed.
