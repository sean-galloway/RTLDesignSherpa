# SPDX-License-Identifier: MIT
# SPDX-FileCopyrightText: 2026 sean galloway
"""
The two pure-Python checks of every controller's macro suite (memory-
controllers MC-063 Part 3): test_<controller>_sched_binding and
test_<controller>_csr_map call into here. No simulator.

BINDING (binding_errors). Reads the RTL:
  * the controller's mc_scheduler_plane instance binds every policy parameter
    X of the plane as `.X(CFG_X)`, or in the test form `.X(X)` with
    `parameter ... X = CFG_X` in the same file. No exception list;
  * the file holding the instance includes the controller's settings file;
  * the shared bench (common-ip/dv/rtl/mc_store_sched_planes_tb_top.sv) binds
    every policy parameter `.X(CFG_X)`, and selects this controller's
    settings file under the define the bench builds it with;
  * the bench builds the controller's store with the values the core gives
    it: each store parameter that is not geometry is evaluated on both sides
    (core parameter defaults, the core's localparams, the packages, the
    settings file; the bench's own defaults under the controller's overrides)
    and must be equal.
The parsing helpers (plane_policy_params, instance_bindings, load) are the
ones of common-ip/dv/tests/macro/test_mc_sched_cfg_alignment.py, loaded from
that file.

CSR MAP (csr_map_errors). Reads the controller's generated *_regmap.py and
checks the scheduler block against SCHED_BLOCK below, which is Table CV.2 of
docs/shared_mas/ch_scheduler_plane/02_convergence_proposed.md written out
again on purpose (a second copy of the table is the cross-check): each
register the controller builds is at its offset with exactly its fields at
their bits; a register it does not build is absent and its offset is empty;
no other register sits at a scheduler-block offset; reserved fields reset to
0; each field resets to the controller's setting, or to its class value where
the table names one, or is a technology value that is not checked (said per
field below).
"""
import importlib.util
import os
import re

_HERE = os.path.dirname(os.path.abspath(__file__))
MC = os.path.abspath(os.path.join(_HERE, "..", "..", ".."))
ALIGN = os.path.join(MC, "common-ip", "dv", "tests", "macro", "test_mc_sched_cfg_alignment.py")
BENCH_TOP = os.path.join(MC, "common-ip", "dv", "rtl", "mc_store_sched_planes_tb_top.sv")
COMMON_PKG = os.path.join(MC, "common-ip", "rtl", "includes", "mc_common_pkg.sv")

CLASS = {"pumice": "research", "scoria": "research", "andesite": "research",
         "granite": "perf", "gabbro": "perf", "diorite": "perf"}
# The controllers that build the DDR3-only fields (DDR3_ONLY below: BC4
# on-the-fly). The DDR4 controllers (andesite, diorite) are deliberately NOT
# here and get no tuple of their own: Table CV.2 has no DDR4-only field in the
# scheduler block, so a DDR4 map is checked as a DDR2 one is (bc4_otf absent).
DDR3 = ("scoria", "gabbro")


def _align():
    spec = importlib.util.spec_from_file_location("mc_sched_cfg_alignment", ALIGN)
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod


def _bindings(text, module, strip, balanced):
    """[{parameter: expression}] of every `module #( ... )` in text."""
    text = strip(text)
    out = []
    for hit in re.finditer(rf"\b{module}\s*#\s*\(", text):
        start = hit.end() - 1
        body = text[start + 1:balanced(text, start) - 1]
        binds, i = {}, 0
        for m in re.finditer(r"\.(\w+)\s*\(", body):
            if m.start() < i:
                continue
            end = balanced(body, m.end() - 1)
            binds[m.group(1)] = " ".join(body[m.end():end - 1].split())
            i = end
        out.append(binds)
    return out


_DECL = re.compile(r"^\s*(?:parameter|localparam)\b[^=\n]*?\b(\w+)\s*=\s*([^,;\n]+?)\s*[,;]?\s*$", re.M)


def _decls(path, strip):
    with open(path) as fh:
        return dict(_DECL.findall(strip(fh.read())))


def _value(expr, scope, depth=0):
    """A parameter expression as an int, or None when it does not reduce to
    one (geometry, a function call). Sized literals, size casts, + - * << >>
    and names found in `scope`."""
    if depth > 12:
        return None
    e = expr.strip()
    e = re.sub(r"\b\d+'[bB]([01_]+)", lambda m: str(int(m.group(1).replace("_", ""), 2)), e)
    e = re.sub(r"\b\d+'[hH]([0-9a-fA-F_]+)", lambda m: str(int(m.group(1).replace("_", ""), 16)), e)
    e = re.sub(r"\b\d+'[dD](\d+)", r"\1", e)
    e = re.sub(r"'([01])\b", r"\1", e)
    e = re.sub(r"[\w:]+'\(", "(", e)                 # a size or type cast
    e = re.sub(r"\b\w+::", "", e)                     # package scope

    def name(m):
        n = m.group(0)
        if n not in scope:
            raise KeyError(n)
        v = _value(scope[n], scope, depth + 1)
        if v is None:
            raise KeyError(n)
        return str(v)
    try:
        e = re.sub(r"\b[A-Za-z_]\w*\b", name, e)
    except KeyError:
        return None
    if not re.fullmatch(r"[\d\s()+\-*<>]+", e):
        return None
    try:
        return int(eval(e, {"__builtins__": {}}))    # digits and operators only (checked above)
    except Exception:
        return None


# store parameters that are the controller's geometry: the bench takes them
# from the controller's point (POINTS), not from the core's defaults
_STORE_GEOMETRY = {"AXI_ID_WIDTH", "AXI_DATA_WIDTH", "NUM_RANKS", "NUM_BANKS", "ROW_WIDTH",
                   "COL_WIDTH", "AXI_BEATS_PER_BURST", "COL_STRIDE"}


def binding_errors(rock, points):
    """Every way the controller's binding, or the bench's copy of it, departs
    from the rule. `points` is mc_store_sched_planes_tb.POINTS."""
    a = _align()
    strip, balanced = a._strip_comments, a._balanced
    policy = a.plane_policy_params()
    bad = []
    counts = {"policy": len(policy), "bench": 0, "store": 0}

    # ---- the controller's instance ----
    binds, text = a.instance_bindings(rock)
    if not re.search(rf'`include\s+"{rock}_sched_cfg\.svh"', text):
        bad.append(f"{a.INSTANCES[rock]} does not include {rock}_sched_cfg.svh")
    for x in policy:
        got = binds.get(x)
        if got == f"CFG_{x}":
            continue
        if got is None:
            bad.append(f"{x}: not bound (the plane's default would apply)")
        elif got == x:
            decl = re.search(rf"^\s*parameter\s+[^=\n]*\b{x}\s*=\s*([^,\n]+),", text, re.M)
            if not decl:
                bad.append(f"{x}: bound .{x}({x}) but {x} is not a parameter of the file")
            elif not re.fullmatch(rf"(?:[\w:]+'\()?CFG_{x}\)?", decl.group(1).strip()):
                bad.append(f"{x}: parameter {x} defaults to {decl.group(1).strip()!r}, not CFG_{x}")
        else:
            bad.append(f"{x}: bound to {got!r}, not CFG_{x}")
    names = [n for _, n, _, _ in a.load(rock)]
    for x in policy:
        if f"CFG_{x}" not in names:
            bad.append(f"{x}: {rock}_sched_cfg.svh has no CFG_{x}")

    # ---- the bench ----
    with open(BENCH_TOP) as fh:
        btext = fh.read()
    pt = points[rock]
    if not re.search(rf'`(?:ifdef|elsif)\s+{pt["define"]}\s*\n\s*`include\s+"{rock}_sched_cfg\.svh"',
                     btext):
        bad.append(f"bench: {pt['define']} does not select {rock}_sched_cfg.svh")
    bplane = _bindings(btext, "mc_scheduler_plane", strip, balanced)
    if len(bplane) != 1:
        bad.append(f"bench: {len(bplane)} mc_scheduler_plane instances")
    else:
        for x in policy:
            counts["bench"] += 1
            if bplane[0].get(x) != f"CFG_{x}":
                bad.append(f"bench: {x} bound to {bplane[0].get(x)!r}, not CFG_{x}")

    # ---- the store, core against bench ----
    store = {"cam": "mc_store_cam", "fifo": "mc_store_bank_fifo"}[pt["store"]]
    core = os.path.join(MC, a.ROCKS[rock][0], "rtl", "top", f"{rock}_core.sv")
    with open(core) as fh:
        ctext = fh.read()
    cstore = _bindings(ctext, store, strip, balanced)
    bstore = _bindings(btext, store, strip, balanced)
    if len(cstore) != 1 or len(bstore) != 1:
        bad.append(f"store: {len(cstore)} {store} instances in {rock}_core.sv, {len(bstore)} in the bench")
        return bad, counts
    settings = {n: v for _, n, v, _ in a.load(rock)}
    cscope = dict(_decls(COMMON_PKG, strip))
    pkg = os.path.join(MC, a.ROCKS[rock][0], "rtl", "includes", f"{rock}_pkg.sv")
    if os.path.exists(pkg):
        cscope.update(_decls(pkg, strip))
    cscope.update(settings)
    cscope.update(_decls(core, strip))
    bscope = dict(_decls(COMMON_PKG, strip))
    bscope.update(settings)
    bscope.update(_decls(BENCH_TOP, strip))
    bscope.update({k: str(v) for k, v in pt["params"].items()})
    with open(os.path.join(MC, "common-ip", "rtl", "macro", f"{store}.sv")) as fh:
        sdef = _decls_text(strip(fh.read()))
    for p in sorted(set(cstore[0]) | set(bstore[0])):
        if p in _STORE_GEOMETRY:
            continue
        counts["store"] += 1
        cv = _value(cstore[0][p], cscope) if p in cstore[0] else _value(sdef.get(p, "?"), {**sdef})
        bv = _value(bstore[0][p], bscope) if p in bstore[0] else _value(sdef.get(p, "?"), {**sdef})
        if cv is None or bv is None:
            bad.append(f"store: {store}.{p} does not reduce to a value: core "
                       f"{cstore[0].get(p, '(module default)')!r} = {cv}, bench "
                       f"{bstore[0].get(p, '(module default)')!r} = {bv}")
        elif cv != bv:
            bad.append(f"store: {store}.{p} is {cv} in {rock}_core.sv "
                       f"({cstore[0].get(p, 'module default')}) and {bv} in the bench "
                       f"({bstore[0].get(p, 'module default')})")
    return bad, counts


def _decls_text(text):
    return dict(_DECL.findall(text))


# ==========================================================================
# Table CV.2, written out. Per register: offset, the classes that build it,
# and per field (msb, lsb, reset rule). A reset rule is
#   "CFG_X"          the controller's setting
#   ("class", r, p)  the class value: research r, perf-efficient p
#   int              that value in every map
#   None             not checked: a technology value (said beside the field)
# ==========================================================================
BOTH = ("research", "perf")
RESEARCH = ("research",)
SCHED_BLOCK = {
    "SCHED_POLICY": (0x068, BOTH, {
        "order_mode": (1, 0, 0), "prio_sub": (3, 2, 0), "row_sel": (5, 4, 0),
        "col_sel": (7, 6, 0), "access_pref": (9, 8, 0), "qos_en": (11, 11, 0),
        "dual_issue": (12, 12, "CFG_DUAL_ISSUE"),
        "fast_rd_release": (13, 13, "CFG_FAST_RD_RELEASE"),
        "fast_rearm_span": (14, 14, "CFG_FAST_REARM_SPAN"),
        "age_thresh": (23, 16, ("class", 0, 4)),
        "dir_mode": (24, 24, "CFG_RD_PRIO_EN")}),
    "SCHED_WR_WM": (0x06C, BOTH, {
        "wr_high_wm": (7, 0, 2), "wr_low_wm": (15, 8, 1),
        "wr_batch_max": (23, 16, ("class", 16, 255))}),
    "PAGE_POLICY_CFG": (0x070, BOTH, {"policy_mode": (2, 0, ("class", 3, 4))}),
    "PAGE_TIMEOUT_CFG": (0x074, BOTH, {"tr_init": (7, 0, ("class", 0, 2))}),
    # the reset is the map's own tRP reset: 15 on DDR2, 3 on DDR3 and on the
    # DDR4 maps (technology)
    "TIMINGS_RP_AP": (0x078, BOTH, {"tRP_AP_RD": (7, 0, None), "tRP_AP_WR": (15, 8, None)}),
    "SCHED_DIR_RP": (0x194, BOTH, {
        "wr_starve": (11, 0, "CFG_WR_STARVE"), "wr_burst": (23, 16, "CFG_WR_BURST")}),
    "SCHED_KNOBS": (0x1A0, RESEARCH, {
        "close_on_drain": (0, 0, "CFG_CLOSE_ON_DRAIN"),
        "fr_prepick_ap_last": (1, 1, "CFG_PREPICK_AP_LAST"),
        "fr_ap_next_row_early": (2, 2, "CFG_AP_NEXT_ROW_EARLY"),
        "fr_ap_guard_same_row": (3, 3, "CFG_AP_GUARD_SAME_ROW"),
        "fr_pre_early": (4, 4, "CFG_PRE_EARLY"),
        "fr_ap_on_conflict": (5, 5, "CFG_AP_ON_CONFLICT"),
        "fr_ap_drain_open": (6, 6, "CFG_FR_AP_DRAIN_OPEN"),
        "fr_anre_lane": (7, 7, "CFG_FR_ANRE_LANE"),
        "fr_ref_early": (8, 8, "CFG_FR_REF_EARLY"),
        "fr_pre_hold_hit": (9, 9, "CFG_FR_PRE_HOLD_HIT"),
        "fr_rd_prio": (10, 10, "CFG_FR_RD_PRIO"),
        "pp_open_drain_arm": (11, 11, "CFG_PP_OPEN_DRAIN_ARM"),
        "bank_ap_drain_armed": (16, 16, "CFG_BANK_AP_DRAIN_ARMED"),
        "bank_ap_sibling_hold": (17, 17, "CFG_BANK_AP_SIBLING_HOLD"),
        "bank_row_fire_stale": (18, 18, "CFG_BANK_ROW_FIRE_STALE"),
        "bank_dir_owns_rows": (19, 19, "CFG_DIR_OWNS_ROWS"),
        "bank_dir_hold_idle": (31, 24, "CFG_DIR_HOLD_IDLE")}),
    "SCHED_FR_DIR": (0x1A4, RESEARCH, {
        "wr_starve": (11, 0, "CFG_FR_WR_STARVE"), "wr_burst": (23, 16, "CFG_FR_WR_BURST"),
        "dir_idle": (31, 24, "CFG_FR_DIR_IDLE")}),
    # bc4_otf [1] is DDR3 only (DDR3_ONLY below); it reads 0 elsewhere
    "SCHED_FAIR_CFG": (0x1AC, RESEARCH, {
        "streak_en": (0, 0, "CFG_HAS_STREAK_CAP"), "bc4_otf": (1, 1, 0),
        "streak_cap": (15, 8, "CFG_FAIR_CAP")}),
    "SCHED_DIR_ADAPT": (0x1D0, RESEARCH, {
        "en": (0, 0, "CFG_DIR_ADAPT"), "close_excl": (1, 1, 0), "close": (7, 4, 0),
        "wr_hi": (13, 8, "CFG_DIR_WR_HI"), "wr_lo": (21, 16, "CFG_DIR_WR_LO"),
        "idle": (31, 24, "CFG_DIR_IDLE")}),
    "SCHED_DIR_STARVE": (0x1D4, RESEARCH, {"starve": (11, 0, "CFG_DIR_STARVE")}),
}
DDR3_ONLY = {("SCHED_FAIR_CFG", "bc4_otf")}
# names the table retires: in no map
RETIRED = ("SCHED_BANK_DIR",)
RETIRED_FIELDS = {("SCHED_KNOBS", "bank_rd_prio")}


def _registers(tree, out):
    if isinstance(tree, dict):
        if tree.get("type") == "reg":
            out.setdefault(tree["name"], []).append(tree)
            return out
        for v in tree.values():
            _registers(v, out)
    return out


def _bits(field):
    hi, _, lo = str(field["offset"]).partition(":")
    return int(hi), int(lo or hi)


def csr_map_errors(rock, regmap_path):
    """Every way the controller's generated map departs from Table CV.2."""
    a = _align()
    spec = importlib.util.spec_from_file_location(f"{rock}_csr_regmap", regmap_path)
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    regs = _registers(mod.top_block, {})
    settings = {n: a.as_int(v) for _, n, v, _ in a.load(rock)}
    cls = CLASS[rock]
    by_addr = {}
    for name, hits in regs.items():
        for r in hits:
            by_addr.setdefault(int(str(r["address"]), 0), []).append(name)
    bad = []
    counts = {"registers": 0, "holes": 0, "fields": 0, "resets": 0, "reserved": 0}
    for reg, (addr, classes, fields) in SCHED_BLOCK.items():
        here = by_addr.get(addr, [])
        if cls not in classes:
            counts["holes"] += 1
            if reg in regs:
                bad.append(f"{reg}: the {cls} class does not build it, the map has it")
            if here:
                bad.append(f"{addr:#05x}: the hole left for {reg} holds {here}")
            continue
        counts["registers"] += 1
        if reg not in regs:
            bad.append(f"{reg}: missing (Table CV.2: at {addr:#05x})" +
                       (f"; {addr:#05x} holds {here}" if here else ""))
            continue
        if len(regs[reg]) != 1:
            bad.append(f"{reg}: {len(regs[reg])} registers of that name")
        r = regs[reg][0]
        got = int(str(r["address"]), 0)
        if got != addr:
            bad.append(f"{reg}: at {got:#05x}, Table CV.2 places it at {addr:#05x}")
        if here != [reg]:
            bad.append(f"{addr:#05x}: holds {here}, Table CV.2 places only {reg} there")
        have = {k: v for k, v in r.items() if isinstance(v, dict) and v.get("type") == "field"}
        want = {f: s for f, s in fields.items() if (reg, f) not in DDR3_ONLY or rock in DDR3}
        for f, v in have.items():
            if f in want:
                continue
            hi, lo = _bits(v)
            if f.upper().startswith("RSVD"):
                counts["reserved"] += 1
                if int(str(v["default"]), 0) != 0:
                    bad.append(f"{reg}.{f} [{hi}:{lo}]: a reserved field that resets to {v['default']}")
                clash = [n for n, (h, b, _) in want.items() if not (hi < b or lo > h)]
                if clash:
                    bad.append(f"{reg}.{f} [{hi}:{lo}]: reserved bits over {clash}")
            else:
                bad.append(f"{reg}.{f} [{hi}:{lo}]: a field Table CV.2 does not list for {rock}")
        for f, (hi, lo, rule) in want.items():
            counts["fields"] += 1
            if f not in have:
                bad.append(f"{reg}.{f}: missing (Table CV.2: [{hi}:{lo}])")
                continue
            if _bits(have[f]) != (hi, lo):
                bad.append(f"{reg}.{f}: at {list(_bits(have[f]))}, Table CV.2 places it at [{hi}:{lo}]")
            reset = int(str(have[f]["default"]), 0)
            if rule is None:
                continue
            counts["resets"] += 1
            if isinstance(rule, str):
                if rule not in settings:
                    bad.append(f"{reg}.{f}: {rock}_sched_cfg.svh has no {rule}")
                elif reset != settings[rule]:
                    bad.append(f"{reg}.{f}: resets to {reset}, {rule} is {settings[rule]}")
            else:
                exp = rule if isinstance(rule, int) else rule[1 if cls == "research" else 2]
                if reset != exp:
                    bad.append(f"{reg}.{f}: resets to {reset}, the {cls} class value is {exp}")
    for name in RETIRED:
        if name in regs:
            bad.append(f"{name}: Table CV.2 retires the name, the map still has it")
    for reg, f in RETIRED_FIELDS:
        if reg in regs and f in regs[reg][0]:
            bad.append(f"{reg}.{f}: Table CV.2 removes the field, the map still has it")
    return bad, counts
