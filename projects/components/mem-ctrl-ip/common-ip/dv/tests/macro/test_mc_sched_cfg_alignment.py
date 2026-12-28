"""The per-controller scheduler settings files stay comparable.

Every controller carries <rock>_sched_cfg.svh (included at the head of its
core's parameter list). The files hold the same names in the same order, so a
diff against the class reference (pumice for the research class, granite for
the perf-efficient class) shows the drift and nothing else. This test holds:

  1. every file declares the same settings, same types, same order;
  2. a value that differs from the reference carries a DRIFT comment with a
     reason, and a value that equals it carries none;
  3. where a setting is a register reset, the generated register map agrees.

Pure Python: no simulation.
"""
import importlib.util
import os
import re

import pytest

REPO = os.path.abspath(os.path.join(os.path.dirname(__file__), *[".."] * 7))
MC = os.path.join(REPO, "projects", "components", "mem-ctrl-ip")
ROCKS = {
    "pumice":   ("research-ip/pumice-ddr2-lpddr2", "pumice"),
    "scoria":   ("research-ip/scoria-ddr3-lpddr3", "pumice"),
    "andesite": ("research-ip/andesite-ddr4-lpddr4", "pumice"),
    "granite":  ("perf-efficient-ip/granite-ddr2-lpddr2", "granite"),
    "gabbro":   ("perf-efficient-ip/gabbro-ddr3-lpddr3", "granite"),
    "diorite":  ("perf-efficient-ip/diorite-ddr4-lpddr4", "granite"),
}
LINE = re.compile(r"^\s*localparam\s+(\w+)\s+(CFG_\w+)\s*=\s*([^,]+),\s*//\s*(.*)$")


def load(rock):
    path = os.path.join(MC, ROCKS[rock][0], "rtl", "includes", f"{rock}_sched_cfg.svh")
    rows = []
    with open(path) as fh:
        for line in fh:
            m = LINE.match(line)
            if m:
                rows.append((m.group(1), m.group(2), m.group(3).strip(), m.group(4)))
            else:
                assert "localparam" not in line, f"{path}: unparsed line: {line!r}"
    assert rows, f"{path}: no settings found"
    return rows


def as_int(value):
    m = re.fullmatch(r"(\d+)'[bdh]([0-9a-fA-F]+)", value)
    if m:
        base = {"b": 2, "d": 10, "h": 16}[value[len(m.group(1)) + 1]]
        return int(m.group(2), base)
    return int(value, 0)


@pytest.mark.parametrize("rock", sorted(ROCKS))
def test_mc_sched_cfg_same_settings(rock):
    ref = load(ROCKS[rock][1])
    got = load(rock)
    assert [(t, n) for t, n, _, _ in got] == [(t, n) for t, n, _, _ in ref], \
        f"{rock}: the settings, their types or their order differ from {ROCKS[rock][1]}"


@pytest.mark.parametrize("rock", sorted(ROCKS))
def test_mc_sched_cfg_drift_is_declared(rock):
    ref_name = ROCKS[rock][1]
    ref = {n: v for _, n, v, _ in load(ref_name)}
    bad = []
    for _, name, value, comment in load(rock):
        m = re.search(r"DRIFT \(([^)]*)\):\s*(.*)$", comment)
        if as_int(value) != as_int(ref[name]):
            if not m or len(m.group(2).strip()) < 8:
                bad.append(f"{name} = {value} differs from {ref_name} ({ref[name]}) with no DRIFT reason")
            elif ref[name] not in m.group(1):
                bad.append(f"{name}: the DRIFT comment does not quote {ref_name}'s value {ref[name]}")
        elif m:
            bad.append(f"{name} = {value} equals {ref_name} but still carries a DRIFT comment")
    assert not bad, f"{rock}:\n  " + "\n  ".join(bad)


def _field_reset(tree, reg, field):
    """Find reg.field's 'default' in a generated *_regmap.py top_block."""
    if isinstance(tree, dict):
        if reg in tree and isinstance(tree[reg], dict):
            hit = _find(tree[reg], field)
            if hit is not None:
                return hit
        for v in tree.values():
            r = _field_reset(v, reg, field)
            if r is not None:
                return r
    return None


def _find(tree, field):
    if isinstance(tree, dict):
        if field in tree and isinstance(tree[field], dict) and "default" in tree[field]:
            return int(str(tree[field]["default"]), 0)
        for v in tree.values():
            r = _find(v, field)
            if r is not None:
                return r
    return None


CSR_RESETS = [
    ("pumice",  "regs/generated/pumice_csr_regmap.py",  "SCHED_FAIR_CFG", "streak_cap",          "CFG_FAIR_CAP"),
    ("pumice",  "regs/generated/pumice_csr_regmap.py",  "SCHED_DIR_ADAPT", "en", "CFG_DIR_ADAPT"),
    ("pumice",  "regs/generated/pumice_csr_regmap.py",  "SCHED_DIR_ADAPT", "wr_hi", "CFG_DIR_WR_HI"),
    ("pumice",  "regs/generated/pumice_csr_regmap.py",  "SCHED_DIR_ADAPT", "wr_lo", "CFG_DIR_WR_LO"),
    ("pumice",  "regs/generated/pumice_csr_regmap.py",  "SCHED_DIR_ADAPT", "idle", "CFG_DIR_IDLE"),
    ("pumice",  "regs/generated/pumice_csr_regmap.py",  "SCHED_DIR_STARVE", "starve", "CFG_DIR_STARVE"),
    ("pumice",  "regs/generated/pumice_csr_regmap.py",  "SCHED_POLICY", "fast_rd_release", "CFG_FAST_RD_RELEASE"),
    ("pumice",  "regs/generated/pumice_csr_regmap.py",  "SCHED_POLICY", "fast_rearm_span", "CFG_FAST_REARM_SPAN"),
    ("scoria",  "regs/generated/scoria_csr_regmap.py",  "SCHED_FAIR_CFG", "streak_cap",          "CFG_FAIR_CAP"),
    ("scoria",  "regs/generated/scoria_csr_regmap.py",  "SCHED_KNOBS",    "close_on_drain",      "CFG_CLOSE_ON_DRAIN"),
    ("scoria",  "regs/generated/scoria_csr_regmap.py",  "SCHED_KNOBS",    "pp_open_drain_arm",   "CFG_PP_OPEN_DRAIN_ARM"),
    ("scoria",  "regs/generated/scoria_csr_regmap.py",  "SCHED_KNOBS",    "bank_ap_drain_armed", "CFG_BANK_AP_DRAIN_ARMED"),
    ("scoria",  "regs/generated/scoria_csr_regmap.py",  "SCHED_KNOBS",    "bank_ap_sibling_hold", "CFG_BANK_AP_SIBLING_HOLD"),
    ("scoria",  "regs/generated/scoria_csr_regmap.py",  "SCHED_KNOBS",    "bank_row_fire_stale", "CFG_BANK_ROW_FIRE_STALE"),
    ("scoria",  "regs/generated/scoria_csr_regmap.py",  "SCHED_KNOBS",    "bank_dir_owns_rows",  "CFG_DIR_OWNS_ROWS"),
    ("scoria",  "regs/generated/scoria_csr_regmap.py",  "SCHED_KNOBS",    "bank_dir_hold_idle",  "CFG_DIR_HOLD_IDLE"),
    ("scoria",  "regs/generated/scoria_csr_regmap.py",  "SCHED_KNOBS",    "bank_rd_prio",        "CFG_RD_PRIO_EN"),
    ("scoria",  "regs/generated/scoria_csr_regmap.py",  "SCHED_BANK_DIR", "wr_starve",           "CFG_WR_STARVE"),
    ("scoria",  "regs/generated/scoria_csr_regmap.py",  "SCHED_BANK_DIR", "wr_burst",            "CFG_WR_BURST"),
    ("granite", "regs/generated/granite_csr_regmap.py", "SCHED_POLICY",   "dir_mode",            "CFG_RD_PRIO_EN"),
    ("granite", "regs/generated/granite_csr_regmap.py", "SCHED_DIR_RP",   "wr_starve",           "CFG_WR_STARVE"),
    ("granite", "regs/generated/granite_csr_regmap.py", "SCHED_DIR_RP",   "wr_burst",            "CFG_WR_BURST"),
    ("gabbro",  "regs/generated/gabbro_csr_regmap.py",  "SCHED_POLICY",   "dir_mode",            "CFG_RD_PRIO_EN"),
    ("gabbro",  "regs/generated/gabbro_csr_regmap.py",  "SCHED_DIR_RP",   "wr_starve",           "CFG_WR_STARVE"),
    ("gabbro",  "regs/generated/gabbro_csr_regmap.py",  "SCHED_DIR_RP",   "wr_burst",            "CFG_WR_BURST"),
]


@pytest.mark.parametrize("rock,regmap,reg,field,cfg", CSR_RESETS,
                         ids=[f"{c[0]}-{c[2]}.{c[3]}" for c in CSR_RESETS])
def test_mc_sched_cfg_matches_register_reset(rock, regmap, reg, field, cfg):
    path = os.path.join(MC, ROCKS[rock][0], regmap)
    spec = importlib.util.spec_from_file_location(f"{rock}_regmap", path)
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    reset = _field_reset(mod.top_block, reg, field)
    assert reset is not None, f"{rock}: {reg}.{field} not found in {regmap}"
    value = {n: v for _, n, v, _ in load(rock)}[cfg]
    assert reset == as_int(value), \
        f"{rock}: {reg}.{field} resets to {reset}, {rock}_sched_cfg.svh {cfg} is {value}"
