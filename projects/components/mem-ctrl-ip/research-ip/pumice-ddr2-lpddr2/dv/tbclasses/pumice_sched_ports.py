# SPDX-License-Identifier: MIT
# SPDX-FileCopyrightText: 2026 sean galloway
"""pumice_core's scheduler-block ports and the register field each one carries.

memory-controllers MC-063 made SCHED_POLICY.dir_mode, SCHED_DIR_RP, SCHED_KNOBS
and SCHED_FR_DIR pumice registers; pumice_top wires each field to the
pumice_core port named here. The ports default to the build's settings
(pumice_sched_cfg.svh), but a simulation whose toplevel IS pumice_core does not
get a port default under Verilator's --public-flat-rw (the input reads 0), so a
core-level test drives them: drive_sched_block_resets() puts every port at its
register's reset, by name, from the generated regmap.
"""
from tbclasses.pumice_regmap import top_block as _REGMAP

# pumice_core port -> (register, field)
SCHED_BLOCK_PORTS = {
    "sched_rd_prio_en_i":     ("SCHED_POLICY", "dir_mode"),
    "sched_wr_starve_i":      ("SCHED_DIR_RP", "wr_starve"),
    "sched_wr_burst_i":       ("SCHED_DIR_RP", "wr_burst"),
    "close_on_drain_i":       ("SCHED_KNOBS", "close_on_drain"),
    "fr_prepick_ap_last_i":   ("SCHED_KNOBS", "fr_prepick_ap_last"),
    "fr_ap_next_row_early_i": ("SCHED_KNOBS", "fr_ap_next_row_early"),
    "fr_ap_guard_same_row_i": ("SCHED_KNOBS", "fr_ap_guard_same_row"),
    "fr_pre_early_i":         ("SCHED_KNOBS", "fr_pre_early"),
    "fr_ap_on_conflict_i":    ("SCHED_KNOBS", "fr_ap_on_conflict"),
    "fr_ap_drain_open_i":     ("SCHED_KNOBS", "fr_ap_drain_open"),
    "fr_anre_lane_i":         ("SCHED_KNOBS", "fr_anre_lane"),
    "fr_ref_early_i":         ("SCHED_KNOBS", "fr_ref_early"),
    "fr_pre_hold_hit_i":      ("SCHED_KNOBS", "fr_pre_hold_hit"),
    "fr_rd_prio_i":           ("SCHED_KNOBS", "fr_rd_prio"),
    "pp_open_drain_arm_i":    ("SCHED_KNOBS", "pp_open_drain_arm"),
    "bank_ap_drain_armed_i":  ("SCHED_KNOBS", "bank_ap_drain_armed"),
    "bank_ap_sibling_hold_i": ("SCHED_KNOBS", "bank_ap_sibling_hold"),
    "bank_row_fire_stale_i":  ("SCHED_KNOBS", "bank_row_fire_stale"),
    "bank_dir_owns_rows_i":   ("SCHED_KNOBS", "bank_dir_owns_rows"),
    "bank_dir_hold_idle_i":   ("SCHED_KNOBS", "bank_dir_hold_idle"),
    "fr_wr_starve_i":         ("SCHED_FR_DIR", "wr_starve"),
    "fr_wr_burst_i":          ("SCHED_FR_DIR", "wr_burst"),
    "fr_dir_idle_i":          ("SCHED_FR_DIR", "dir_idle"),
}


def field_reset(reg: str, field: str) -> int:
    """A field's reset, from the generated regmap."""
    return int(str(_REGMAP[reg][field]["default"]), 0)


def drive_sched_block_resets(dut) -> None:
    """Drive pumice_core's MC-063 scheduler-block ports at their registers' resets."""
    for port, (reg, field) in SCHED_BLOCK_PORTS.items():
        getattr(dut, port).value = field_reset(reg, field)
