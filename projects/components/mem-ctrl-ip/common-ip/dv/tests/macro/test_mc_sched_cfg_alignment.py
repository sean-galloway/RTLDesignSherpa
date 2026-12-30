"""The per-controller scheduler settings files stay comparable.

Every controller carries <rock>_sched_cfg.svh (included at the head of its
core's parameter list). The files hold the same names in the same order, so a
diff against the class reference (pumice for the research class, granite for
the perf-efficient class) shows the drift and nothing else. This test holds:

  1. every file declares the same settings, same types, same order;
  2. a value that differs from the reference carries a DRIFT comment with a
     reason, and a value that equals it carries none;
  3. where a setting is a register reset, the generated register map agrees;
  4. every policy parameter of mc_scheduler_plane has a setting, and every
     setting is a policy parameter or a declared run-time tie (MC-063);
  5. every controller's mc_scheduler_plane instance binds each policy
     parameter X as .X(CFG_X), or as .X(X) where the same file declares
     parameter X with the default CFG_X (the form a test or a top overrides
     through), or as one of the listed exceptions (MC-063);
  6. the scheduler register block (common-ip/regs/mc_sched_csr.rdl) resets,
     in every generated map, to the controller's settings; a field with no
     setting resets as pumice's does unless RESET_DRIFT says why not;
  7. a register name two maps share sits at one offset with one field
     layout (LAYOUT_DIFF lists the fields that differ, each with a reason),
     and no offset holds two different registers (MC-063, the holes rule).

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


# The controllers that carry a generated register map.
MAPS = {
    "pumice":   "regs/generated/pumice_csr_regmap.py",
    "scoria":   "regs/generated/scoria_csr_regmap.py",
    "andesite": "regs/generated/andesite_csr_regmap.py",
    "granite":  "regs/generated/granite_csr_regmap.py",
    "gabbro":   "regs/generated/gabbro_csr_regmap.py",
    "diorite":  "regs/generated/diorite_csr_regmap.py",
}

# The scheduler register block (common-ip/regs/mc_sched_csr.rdl): every field,
# and the setting its reset must equal. None = the field has no setting; its
# reset is then pumice's (the family reference) or a RESET_DRIFT entry.
SCHED_BLOCK = {
    "SCHED_POLICY": {
        "order_mode": None, "prio_sub": None, "row_sel": None, "col_sel": None,
        "access_pref": None, "qos_en": None, "age_thresh": None,
        "dual_issue": "CFG_DUAL_ISSUE",
        "fast_rd_release": "CFG_FAST_RD_RELEASE",
        "fast_rearm_span": "CFG_FAST_REARM_SPAN",
        "dir_mode": "CFG_RD_PRIO_EN",
    },
    "SCHED_WR_WM": {"wr_high_wm": None, "wr_low_wm": None, "wr_batch_max": None},
    "PAGE_POLICY_CFG": {"policy_mode": None},
    "PAGE_TIMEOUT_CFG": {"tr_init": None},
    "TIMINGS_RP_AP": {"tRP_AP_RD": None, "tRP_AP_WR": None},
    "SCHED_DIR_RP": {"wr_starve": "CFG_WR_STARVE", "wr_burst": "CFG_WR_BURST"},
    "SCHED_KNOBS": {
        "close_on_drain": "CFG_CLOSE_ON_DRAIN",
        "fr_prepick_ap_last": "CFG_PREPICK_AP_LAST",
        "fr_ap_next_row_early": "CFG_AP_NEXT_ROW_EARLY",
        "fr_ap_guard_same_row": "CFG_AP_GUARD_SAME_ROW",
        "fr_pre_early": "CFG_PRE_EARLY",
        "fr_ap_on_conflict": "CFG_AP_ON_CONFLICT",
        "fr_ap_drain_open": "CFG_FR_AP_DRAIN_OPEN",
        "fr_anre_lane": "CFG_FR_ANRE_LANE",
        "fr_ref_early": "CFG_FR_REF_EARLY",
        "fr_pre_hold_hit": "CFG_FR_PRE_HOLD_HIT",
        "fr_rd_prio": "CFG_FR_RD_PRIO",
        "pp_open_drain_arm": "CFG_PP_OPEN_DRAIN_ARM",
        "bank_ap_drain_armed": "CFG_BANK_AP_DRAIN_ARMED",
        "bank_ap_sibling_hold": "CFG_BANK_AP_SIBLING_HOLD",
        "bank_row_fire_stale": "CFG_BANK_ROW_FIRE_STALE",
        "bank_dir_owns_rows": "CFG_DIR_OWNS_ROWS",
        "bank_dir_hold_idle": "CFG_DIR_HOLD_IDLE",
    },
    "SCHED_FR_DIR": {"wr_starve": "CFG_FR_WR_STARVE", "wr_burst": "CFG_FR_WR_BURST",
                     "dir_idle": "CFG_FR_DIR_IDLE"},
    "SCHED_FAIR_CFG": {"streak_en": "CFG_HAS_STREAK_CAP", "streak_cap": "CFG_FAIR_CAP",
                       "bc4_otf": None},
    "SCHED_DIR_ADAPT": {"en": "CFG_DIR_ADAPT", "wr_hi": "CFG_DIR_WR_HI", "wr_lo": "CFG_DIR_WR_LO",
                        "idle": "CFG_DIR_IDLE", "close": None, "close_excl": None},
    "SCHED_DIR_STARVE": {"starve": "CFG_DIR_STARVE"},
}

# A reset that is allowed to differ: (rock, register, field) -> (the reset, the
# reason). For a field with a setting this is a reset that is not the setting;
# for a field with none, a reset that is not pumice's. An entry that no longer
# describes a difference fails the test.
_PERF_AGE = "class: the perf-efficient class resets the age threshold to 4; the research class to 0"
_PERF_BATCH = ("class: the perf-efficient class has no write-hold cap register, the field is a "
               "read-only 255; the research class resets its cap to 16")
_PERF_PAGE = "class: the perf-efficient class resets to the hybrid page policy (4); the research class to fixed_open (3)"
_PERF_TR = ("class: the hybrid page policy's idle timeout (2); the research class resets to 0, "
            "its armed close-on-drain replaced the timer")
_DDR3_TRP = "technology: the field resets to the map's own tRP reset, 3 on DDR3 and 15 on DDR2"
_DDR4_TRP = ("technology: the field resets to the map's own tRP reset, 3 on the DDR4 maps "
             "(DDR4-1600 tRP 13.75 ns at a 5 ns controller cycle) and 15 on DDR2")
RESET_DRIFT = {
    ("granite", "SCHED_POLICY", "age_thresh"): (4, _PERF_AGE),
    ("gabbro",  "SCHED_POLICY", "age_thresh"): (4, _PERF_AGE),
    ("diorite", "SCHED_POLICY", "age_thresh"): (4, _PERF_AGE),
    ("granite", "SCHED_WR_WM", "wr_batch_max"): (255, _PERF_BATCH),
    ("gabbro",  "SCHED_WR_WM", "wr_batch_max"): (255, _PERF_BATCH),
    ("diorite", "SCHED_WR_WM", "wr_batch_max"): (255, _PERF_BATCH),
    ("granite", "PAGE_POLICY_CFG", "policy_mode"): (4, _PERF_PAGE),
    ("gabbro",  "PAGE_POLICY_CFG", "policy_mode"): (4, _PERF_PAGE),
    ("diorite", "PAGE_POLICY_CFG", "policy_mode"): (4, _PERF_PAGE),
    ("granite", "PAGE_TIMEOUT_CFG", "tr_init"): (2, _PERF_TR),
    ("gabbro",  "PAGE_TIMEOUT_CFG", "tr_init"): (2, _PERF_TR),
    ("diorite", "PAGE_TIMEOUT_CFG", "tr_init"): (2, _PERF_TR),
    ("scoria",  "TIMINGS_RP_AP", "tRP_AP_RD"): (3, _DDR3_TRP),
    ("scoria",  "TIMINGS_RP_AP", "tRP_AP_WR"): (3, _DDR3_TRP),
    ("gabbro",  "TIMINGS_RP_AP", "tRP_AP_RD"): (3, _DDR3_TRP),
    ("gabbro",  "TIMINGS_RP_AP", "tRP_AP_WR"): (3, _DDR3_TRP),
    ("andesite", "TIMINGS_RP_AP", "tRP_AP_RD"): (3, _DDR4_TRP),
    ("andesite", "TIMINGS_RP_AP", "tRP_AP_WR"): (3, _DDR4_TRP),
    ("diorite",  "TIMINGS_RP_AP", "tRP_AP_RD"): (3, _DDR4_TRP),
    ("diorite",  "TIMINGS_RP_AP", "tRP_AP_WR"): (3, _DDR4_TRP),
}


def regmap_registers(rock):
    """{register: its dict} of a controller's generated register map."""
    path = os.path.join(MC, ROCKS[rock][0], MAPS[rock])
    spec = importlib.util.spec_from_file_location(f"{rock}_regmap", path)
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    regs = {}

    def walk(tree):
        for name, node in tree.items():
            if isinstance(node, dict):
                if node.get("type") == "reg":
                    assert name not in regs, f"{path}: register {name} appears twice"
                    regs[name] = node
                else:
                    walk(node)
    walk(mod.top_block)
    assert regs, f"{path}: no registers found"
    return regs


def reg_fields(reg):
    """{field: (bits, sw)} of one register, less the reserved fields."""
    return {name: (node["offset"], node["sw"]) for name, node in reg.items()
            if isinstance(node, dict) and node.get("type") == "field" and not name.startswith("RSVD")}


def _sched_block_cells():
    cells = []
    for rock in MAPS:
        regs = regmap_registers(rock)
        for reg, fields in SCHED_BLOCK.items():
            for field, cfg in fields.items():
                if reg in regs and field in regs[reg]:
                    cells.append((rock, MAPS[rock], reg, field, cfg))
    return cells


CSR_RESETS = _sched_block_cells()


@pytest.mark.parametrize("rock,regmap,reg,field,cfg", CSR_RESETS,
                         ids=[f"{c[0]}-{c[2]}.{c[3]}" for c in CSR_RESETS])
def test_mc_sched_cfg_matches_register_reset(rock, regmap, reg, field, cfg):
    path = os.path.join(MC, ROCKS[rock][0], regmap)
    spec = importlib.util.spec_from_file_location(f"{rock}_regmap", path)
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    reset = _field_reset(mod.top_block, reg, field)
    assert reset is not None, f"{rock}: {reg}.{field} not found in {regmap}"
    if cfg is not None:
        value = {n: v for _, n, v, _ in load(rock)}[cfg]
        want, what = as_int(value), f"{rock}_sched_cfg.svh {cfg} is {value}"
    else:
        want = int(str(regmap_registers("pumice")[reg][field]["default"]), 0) \
            if field in regmap_registers("pumice").get(reg, {}) else reset
        what = f"pumice's resets to {want} and the field has no setting"
    drift = RESET_DRIFT.get((rock, reg, field))
    if drift is None:
        assert reset == want, f"{rock}: {reg}.{field} resets to {reset}, {what}"
    else:
        assert len(drift[1]) >= 8, f"{rock}: {reg}.{field}: the RESET_DRIFT entry needs a reason"
        assert reset == drift[0], f"{rock}: {reg}.{field} resets to {reset}, RESET_DRIFT says {drift[0]}"
        assert reset != want, f"{rock}: {reg}.{field} has a RESET_DRIFT entry but no drift ({what})"


def test_mc_sched_block_is_fully_listed():
    """Every field of a scheduler-block register in any map is in SCHED_BLOCK,
    every SCHED_BLOCK field is in some map, and RESET_DRIFT names real fields."""
    seen, bad = set(), []
    for rock in MAPS:
        regs = regmap_registers(rock)
        for reg in SCHED_BLOCK:
            for field in reg_fields(regs.get(reg, {})):
                seen.add((reg, field))
                if field not in SCHED_BLOCK[reg]:
                    bad.append(f"{rock}: {reg}.{field} is not in SCHED_BLOCK")
    bad += [f"SCHED_BLOCK {r}.{f} is in no map" for r, fs in SCHED_BLOCK.items() for f in fs if (r, f) not in seen]
    cells = {(c[0], c[2], c[3]) for c in CSR_RESETS}
    bad += [f"RESET_DRIFT {k} names no field of that map" for k in RESET_DRIFT if k not in cells]
    assert not bad, "\n  ".join(bad)


# ---------------------------------------------------------------------------
# MC-063: one binding of mc_scheduler_plane
# ---------------------------------------------------------------------------
PLANE = os.path.join(MC, "common-ip", "rtl", "macro", "mc_scheduler_plane.sv")

# Geometry and wiring parameters of the plane: bound by the core, not settings.
GEOMETRY = re.compile(
    r"NUM_RANKS|NUM_BANKS|NUM_BG|ROW_WIDTH|COL_WIDTH|AXI_ID_WIDTH|AGE_WIDTH|CMD_DELAY|"
    r"CMD_FIFO_DEPTH|MAINT_EXTRA_WIDTH|HIST_\w+|CMD_HISTORY_EN|HAS_CMD_HISTORY|HAS_ZQ|"
    r"HAS_REFRESH_CTRL|HAS_INIT_SEQUENCER|HAS_MODE_REGISTER|REF_HAS_\w+")

# Settings that are not plane parameters: run-time ties and register resets.
RUNTIME_TIES = {
    "CFG_DIR_WR_HI":    "adaptive switch threshold: a port tie or the SCHED_DIR_ADAPT reset",
    "CFG_DIR_WR_LO":    "adaptive switch threshold: a port tie or the SCHED_DIR_ADAPT reset",
    "CFG_DIR_IDLE":     "adaptive switch threshold: a port tie or the SCHED_DIR_ADAPT reset",
    "CFG_DIR_STARVE":   "adaptive switch bound: a port tie or the SCHED_DIR_STARVE reset",
    "CFG_FAIR_CAP":     "streak cap: a port tie or the SCHED_FAIR_CFG reset",
    "CFG_REC_FAIR_AGE": "the record store's age gate (mc_store_cam), not a plane parameter",
}

# The file that instantiates mc_scheduler_plane, per controller with RTL.
INSTANCES = {
    "pumice":   "rtl/top/pumice_core.sv",
    "scoria":   "rtl/top/scoria_core.sv",
    "andesite": "rtl/macro/andesite_scheduler_plane.sv",
    "granite":  "rtl/top/granite_core.sv",
    "gabbro":   "rtl/top/gabbro_core.sv",
    "diorite":  "rtl/top/diorite_core.sv",
}

# The documented exceptions to the binding form: (rock, parameter) -> (the
# exact expression, the reason). None: andesite's REC_STORE terms went with
# its per-entry branch (MC-063), and every instance binds .X(CFG_X) or the
# test form.
EXCEPTIONS = {}


def _strip_comments(text):
    return re.sub(r"//[^\n]*", "", text)


def _balanced(text, start):
    """text[start] is '('; return the index one past its matching ')'."""
    depth, i = 0, start
    while True:
        if text[i] == "(":
            depth += 1
        elif text[i] == ")":
            depth -= 1
            if depth == 0:
                return i + 1
        i += 1


def plane_policy_params():
    """The plane's policy parameters, in declaration order: every parameter
    before the blank line that starts the derived ones, less the geometry."""
    with open(PLANE) as fh:
        text = fh.read()
    head = text[text.index("module mc_scheduler_plane"):]
    head = head[:head.index("\n) (")]
    head = head[:head.index("\n\n")]          # the derived parameters follow a blank line
    names = re.findall(r"^\s*parameter\s+[^=\n]*?(\w+)\s*=", _strip_comments(head), re.M)
    assert "NUM_ENTRIES" in names and "N_LU" not in names, "the plane's parameter list moved: fix this parser"
    return [n for n in names if not GEOMETRY.fullmatch(n)]


def instance_bindings(rock):
    """{parameter: expression} of the rock's mc_scheduler_plane #( ... ), and
    the file's own text without comments."""
    path = os.path.join(MC, ROCKS[rock][0], INSTANCES[rock])
    with open(path) as fh:
        text = _strip_comments(fh.read())
    hits = [m for m in re.finditer(r"\bmc_scheduler_plane\s*#\s*\(", text)]
    assert len(hits) == 1, f"{path}: expected one mc_scheduler_plane instance, found {len(hits)}"
    start = hits[0].end() - 1
    body = text[start + 1:_balanced(text, start) - 1]
    binds, i = {}, 0
    for m in re.finditer(r"\.(\w+)\s*\(", body):
        if m.start() < i:
            continue                              # inside an earlier expression
        end = _balanced(body, m.end() - 1)
        assert m.group(1) not in binds, f"{path}: {m.group(1)} is bound twice"
        binds[m.group(1)] = " ".join(body[m.end():end - 1].split())
        i = end
    return binds, text


def test_mc_sched_cfg_covers_the_plane():
    policy = plane_policy_params()
    names = [n for _, n, _, _ in load("pumice")]
    missing = [p for p in policy if f"CFG_{p}" not in names]
    extra = [n for n in names if n[4:] not in policy and n not in RUNTIME_TIES]
    stale = [n for n in RUNTIME_TIES if n not in names or n[4:] in policy]
    assert not missing, f"plane policy parameters with no setting: {missing}"
    assert not extra, f"settings that are neither a plane policy parameter nor a declared run-time tie: {extra}"
    assert not stale, f"RUNTIME_TIES entries that are not settings, or are plane parameters now: {stale}"


@pytest.mark.parametrize("rock", sorted(INSTANCES))
def test_mc_sched_plane_binds_the_settings(rock):
    binds, text = instance_bindings(rock)
    bad, used = [], set()
    for x in plane_policy_params():
        got = binds.get(x)
        if got is None:
            bad.append(f"{x}: not bound (the plane's default would apply)")
        elif got == f"CFG_{x}":
            continue
        elif got == x:
            # the test form: a parameter of this file whose default is the setting
            # (a size cast of the setting counts: CAM_LOOKUP is a sized mask)
            decl = re.search(rf"^\s*parameter\s+[^=\n]*\b{x}\s*=\s*([^,\n]+),", text, re.M)
            if not decl:
                bad.append(f"{x}: bound .{x}({x}) but {x} is not a parameter of the file")
            elif not re.fullmatch(rf"(?:[\w:]+'\()?CFG_{x}\)?", decl.group(1).strip()):
                bad.append(f"{x}: parameter {x} defaults to {decl.group(1).strip()!r}, not CFG_{x}")
        elif (rock, x) in EXCEPTIONS and got == EXCEPTIONS[(rock, x)][0]:
            used.add((rock, x))
        else:
            bad.append(f"{x}: bound to {got!r}, not CFG_{x}")
    unused = [k[1] for k in EXCEPTIONS if k[0] == rock and k not in used]
    assert not bad, f"{rock} ({INSTANCES[rock]}):\n  " + "\n  ".join(bad)
    assert not unused, f"{rock}: EXCEPTIONS entries the instance no longer needs: {unused}"


# ---------------------------------------------------------------------------
# MC-063: one register map with holes
# ---------------------------------------------------------------------------
# A register exists only where its feature does, and its offset is a hole in
# every map without it. So: one name, one offset, one field layout; and one
# offset, one name. LAYOUT_DIFF lists the fields of a shared register that are
# absent from a map, or differ in bits or software access: (register, field)
# -> the reason. An entry that no longer describes a difference fails.
# gabbro, and the DDR4 controllers andesite and diorite, start init out of
# reset and build no power-state FSM: the same holes in all three maps.
_G_CTRL = ("feature: gabbro, andesite and diorite have no CSR-started init (it starts out of reset), "
           "no power-state requests and no soft reset; the bits are holes there")
_G_STATUS = ("feature: gabbro, andesite and diorite report no power state, PASR, init step or version "
             "match; the bits are holes there")
_G_INIT_ERR = ("feature: gabbro reports no init error (DDR3 only, nothing can refuse); the bit is a hole "
               "there. The DDR4 maps keep it: the DDR4 sequencer latches it on a memory type it does not build")
_G_INIT = ("feature: the init of gabbro and of diorite (gabbro's composition on DDR4) takes no tRP / "
           "tRFC wait; the bits are holes there. andesite's DDR4 init has no tRP wait either: its "
           "t_rp_wait is a hole too (tINIT3 is 2 x INIT_TIMING0.t_init_wait, memory-controllers BUG-032)")
_DDR3_PHY = ("technology / feature: the tphy_wrdata delay and static ODT are stages of the DDR3 cores, and "
             "of diorite_core (gabbro's write path on DDR4); a hole in the DDR2 maps. andesite_core builds "
             "the static ODT stage (memory-controllers BUG-031) but no tphy_wrdata delay "
             "(mc_dfi_4p0_plane has no port for it), so only t_phy_wrdata is a hole in andesite's map")
_DDR3_REF = "technology: a DDR3 / DDR4 refresh-controller field; a hole in pumice's map"
_G_REF = ("feature: gabbro and diorite (the perf-efficient DDR3 / DDR4 controllers) build no per-bank "
          "refresh mode; the bits are holes there")
_DDR3_CL = ("technology: DDR3 decodes CL / CWL from the mode registers (read-only); DDR2 programs them; "
            "a hole in the DDR4 maps (mc_xddr4_mode_register exports no CL / CWL decode)")
_CL_OVERLAP = ("technology, left as found: DDR3's bl_dec [27:24] and DDR2's tRFCpb [31:24] share bits "
               "of TIMINGS_CL_CWL_WR; both are holes in the DDR4 maps")
_DDR4_ROW = ("technology: mc_dfi_4p0_plane has no row lane (CFG_DUAL_ISSUE 0 on andesite and diorite, "
             "memory-controllers MC-066), so the row-lane phase is a hole in the DDR4 maps")
_DDR4_XPR = ("technology: the DDR4 init sequencer's CKE wait is INIT_TIMING3.t_cke_wait; the DDR3 tXPR "
             "wait is a hole in the DDR4 maps")
_DDR4_MRWR = ("technology: mc_xddr4_mode_register has no MR0 write-recovery decode; the DDR3 mr_wr "
              "read-back is a hole in the DDR4 maps")
LAYOUT_DIFF = {
    ("CTRL", "init_start"): _G_CTRL,
    ("CTRL", "pwr_req_active"): _G_CTRL,
    ("CTRL", "pwr_req_dpd"): _G_CTRL,
    ("CTRL", "pwr_req_low_power"): _G_CTRL,
    ("CTRL", "pwr_req_self_refresh"): _G_CTRL,
    ("CTRL", "soft_reset"): _G_CTRL,
    ("CTRL", "restart_quiesce_en"): ("class: the restart quiesce is a research-class feature; a hole in the "
                                     "perf-efficient maps, and in andesite's (CFG_RESTART_QUIESCE 0 there: "
                                     "no quiesce built)"),
    ("DFI_PHASE", "row_phase"): _DDR4_ROW,
    ("INIT_TIMING1", "t_rfc_wait"): _G_INIT,
    ("INIT_TIMING1", "t_rp_wait"): _G_INIT,
    ("INIT_TIMING2", "t_xpr_wait"): _DDR4_XPR,
    ("PHY_TIMING", "memtype"): ("feature: gabbro is DDR3 only (gabbro_core has no memory-type input and no "
                               "LPDDR3 path), so the bit is a read-only 0 there; writable on the others"),
    ("PHY_TIMING", "odt_static"): _DDR3_PHY,
    ("PHY_TIMING", "t_phy_wrdata"): _DDR3_PHY,
    ("REF_CTRL", "elastic_en"): _DDR3_REF,
    ("REF_CTRL", "postpone_demand_streak"): _DDR3_REF,
    ("REF_CTRL", "pullin_idle_streak"): _DDR3_REF,
    ("REF_CTRL", "tcr_en"): _DDR3_REF,
    ("REF_CTRL", "trefi_derate"): _DDR3_REF,
    ("REF_CTRL", "mode"): _G_REF,
    ("REF_CTRL", "perbank_supported"): _G_REF,
    ("SCHED_FAIR_CFG", "bc4_otf"): "technology: BC4 on-the-fly is DDR3 only; a hole in pumice's and andesite's maps",
    ("SCHED_WR_WM", "wr_batch_max"): _PERF_BATCH,
    ("STATUS", "init_error"): _G_INIT_ERR,
    ("STATUS", "init_step_dbg"): _G_STATUS,
    ("STATUS", "pasr_active"): _G_STATUS,
    ("STATUS", "power_state"): _G_STATUS,
    ("STATUS", "version_match"): _G_STATUS,
    ("TIMINGS_CL_CWL_WR", "CL"): _DDR3_CL,
    ("TIMINGS_CL_CWL_WR", "CWL"): _DDR3_CL,
    ("TIMINGS_CL_CWL_WR", "bl_dec"): _CL_OVERLAP,
    ("TIMINGS_CL_CWL_WR", "tRFCpb"): _CL_OVERLAP,
    ("WRLVL_STATUS1", "mr_wr"): _DDR4_MRWR,
}


def test_mc_csr_shared_register_one_offset():
    """A register name carried by two maps sits at the same offset in both."""
    where = {}
    for rock in MAPS:
        for name, reg in regmap_registers(rock).items():
            where.setdefault(name, {})[rock] = int(str(reg["address"]), 0)
    bad = [f"{name}: " + ", ".join(f"{r} 0x{a:03X}" for r, a in sorted(at.items()))
           for name, at in sorted(where.items()) if len(set(at.values())) > 1]
    assert not bad, "one register name at different offsets:\n  " + "\n  ".join(bad)


def test_mc_csr_one_offset_one_register():
    """No offset holds different registers in two maps: where a map lacks the
    register, the offset is a hole."""
    what = {}
    for rock in MAPS:
        for name, reg in regmap_registers(rock).items():
            what.setdefault(int(str(reg["address"]), 0), {})[rock] = name
    bad = [f"0x{addr:03X}: " + ", ".join(f"{r} {n}" for r, n in sorted(names.items()))
           for addr, names in sorted(what.items()) if len(set(names.values())) > 1]
    assert not bad, "one offset holding different registers:\n  " + "\n  ".join(bad)


def test_mc_csr_shared_register_one_layout():
    """A register name carried by two maps has the same fields at the same
    bits with the same software access, except the LAYOUT_DIFF entries."""
    layouts = {}
    for rock in MAPS:
        for name, reg in regmap_registers(rock).items():
            layouts.setdefault(name, {})[rock] = reg_fields(reg)
    diff = {}
    for name, per in layouts.items():
        if len(per) < 2:
            continue
        for field in sorted(set().union(*per.values())):
            got = {rock: fields.get(field) for rock, fields in per.items()}
            if len(set(got.values())) > 1:
                diff[(name, field)] = ", ".join(
                    f"{r} " + ("absent" if v is None else f"[{v[0]}] {v[1]}") for r, v in sorted(got.items()))
    unlisted = [f"{r}.{f}: {d}" for (r, f), d in sorted(diff.items()) if (r, f) not in LAYOUT_DIFF]
    stale = [f"{r}.{f}" for (r, f) in LAYOUT_DIFF if (r, f) not in diff]
    short = [f"{r}.{f}" for (r, f), why in LAYOUT_DIFF.items() if len(why) < 8]
    assert not unlisted, "field layouts that differ with no LAYOUT_DIFF reason:\n  " + "\n  ".join(unlisted)
    assert not stale, f"LAYOUT_DIFF entries that no longer differ: {stale}"
    assert not short, f"LAYOUT_DIFF entries with no reason: {short}"
