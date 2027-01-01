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

# aplite: DDR2 budget controller

granite's RTL built for the least area (memory-controllers MC-051). It is for one
or two threads at a time; more threads than that lose bandwidth, by design.

| Option | granite | aplite |
|---|---|---|
| Queues | one per bank and direction | two read, two write |
| Pool | 8 entries per direction | 8 |
| Read-return ring | 64 on the board build | 32 |
| Row lane (second command per cycle) | yes | no |
| Run-time page policy, page modes 1, 3, 4 | yes | no, a bank closes on drain |
| Pool age | yes | no |
| DRAM timings | constants on the board build | constants |

The values are set in one place, `rtl/top/aplite_top_geared.sv`.

On the Nexys A7 at 75 MHz the controller is 3,927 LUT / 3,209 FF, against granite's
7,318 / 5,322. Realistic traffic with one or two threads runs within 0.4 % of granite on
average, 7.6 % slower at worst.

- **Registers:** granite's map, `granite_csr_regmap.py`. The `TIMINGS_*` fields read
  back the constants and drop writes; `tREFI` stays writable.
- **Another clock or DRAM part:** pass the `T_*` set for it. The board build derives
  the set from its clock.
- **Board target:** `projects/fpga-systems/NexysA7/mem-ctrl-ip-ddr2/targets/aplite/`.
- **How granite works, and so aplite:** `../../docs/granite_mas/`.
- **Results and history:**
  `vault/tracking/projects/components/mem-ctrl-ip/memory-controllers/task/active/MC-051.md`.
