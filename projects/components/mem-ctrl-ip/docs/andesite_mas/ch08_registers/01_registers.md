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


# Registers

andesite has no CSR block.

- `research-ip/andesite-ddr4-lpddr4/regs/generated/` holds no generated
  file, and the component has no register description source that a build
  reads.
- The header of `andesite_core` says the CSR block is a follow-up
  (`research-ip/andesite-ddr4-lpddr4/rtl/top/andesite_core.sv:37-38`), and
  the port list is headed "config (ports; CSR rebuild is a follow-up)"
  (`:111`).
- Every value that a register would hold is an input port of
  `andesite_core`, and every status value is an output port. The port
  groups are Table 4.3 of the core chapter.

Many port names still carry a `csr_` prefix (for example
`csr_mr3_mpr_enter_i`, `csr_mpc_ca_enter_i`). The prefix records where the
value is meant to come from; it does not mean a register exists.

Until a CSR block exists, whatever instantiates `andesite_core` (today,
only the testbench) drives these ports directly. The top testbench drives
them from its Python class
(`research-ip/andesite-ddr4-lpddr4/dv/tbclasses/andesite_core_tb.py`).

## The scheduler register block andesite will take

The family has one scheduler register block, the same registers at the same
offsets in every controller that has a map. It is described in the shared
chapter
[The scheduler register block](../../shared_mas/ch_sched_registers/01_sched_registers.md).
That block is the one andesite takes when it gets a register map; this
book does not give an andesite register table, because there is no
andesite register.

Today every scheduler input that a register of that block would drive is
tied to andesite's settings file, `andesite_sched_cfg.svh`, inside
`andesite_scheduler_plane`:

- the policy knob latch is built (`CFG_RUNTIME_POLICY_KNOBS` 1) and its
  input `knobs_i` is `w_knobs`, every field a `CFG_*` setting
  (`research-ip/andesite-ddr4-lpddr4/rtl/macro/andesite_scheduler_plane.sv:346-369`,
  `:676`);
- the read-priority enable, the write starvation bound and the write hold
  cap are `CFG_RD_PRIO_EN`, `CFG_WR_STARVE` and `CFG_WR_BURST` (`:687-689`);
- the adaptive switch's enable and four thresholds are `CFG_DIR_ADAPT`,
  `CFG_DIR_WR_HI`, `CFG_DIR_WR_LO`, `CFG_DIR_IDLE` and `CFG_DIR_STARVE`
  (`:690-694`);
- the streak cap is `CFG_FAIR_CAP` (`:677`), and the row-lane and
  fast-release enables are `CFG_DUAL_ISSUE`, `CFG_FAST_RD_RELEASE` and
  `CFG_FAST_REARM_SPAN` (`:673-675`).

The scheduler inputs that are ports of `andesite_core` (the order, row and
column selects, the write watermarks, the page mode and its timeout) stay
ports, as the rest of this chapter says.

The macro test `test_andesite_csr_map.py` is the family's check of the
scheduler register block in a generated map. For andesite it is skipped,
for this reason: there is no register map to read
(`research-ip/andesite-ddr4-lpddr4/dv/tests/macro/test_andesite_csr_map.py:11-14`).
It starts checking when the map exists.

Status outputs that have no path out of the core at all, because the core
leaves them open, are listed in the last chapter: the training results and
counters, the axi4-plane's and the store's event and busy outputs, and
several mode-register outputs.
