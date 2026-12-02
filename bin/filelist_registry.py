#!/usr/bin/env python3
# SPDX-License-Identifier: MIT
# SPDX-FileCopyrightText: 2024-2026 sean galloway
#
# RTL Design Sherpa - Industry-Standard RTL Design and Verification
# https://github.com/sean-galloway/RTLDesignSherpa
#
# Module: filelist_registry
# Purpose: Single entry point for discovering and auditing RTL filelists.
# Subsystem: tooling
"""Discover, resolve and audit every RTL filelist in the repository.

Reads bin/filelists.toml (the registry of filelist areas) and answers the
questions that previously required hand-rolling a parser:

    --list              where all the filelists live, per area
    --check             every module in a library area is reachable from some .f
    --find MODULE       which filelist(s) provide a module
    --audit             consumers that hand-list rtl/common or rtl/amba sources
    --blindspots        what the above CANNOT see: unregistered filelists,
                        tests building their own source array, .sby dead paths
    --resolve FILELIST  the fully expanded source list for one .f
    --placement         every tracked .f sits in a filelists/ dir (ratcheted)

Path/variable handling matches the cocotb consumer
(bin/TBClasses/shared/filelist_utils.get_sources_from_filelist): $REPO_ROOT and
the per-component $*_ROOT variables are substituted, `-f` includes are resolved
recursively with cycle protection, and a bare relative path is resolved against
the including filelist's directory, falling back to the repo root.

Exit status is 0 when the requested audit passes, 1 when it fails, so --check
and --audit are usable as CI gates.
"""

from __future__ import annotations

import argparse
import ast
import json
import os
import re
import subprocess
import sys
from pathlib import Path

try:
    import tomllib
except ModuleNotFoundError:  # Python < 3.11
    import tomli as tomllib  # type: ignore

REPO_ROOT = Path(__file__).resolve().parent.parent
REGISTRY = REPO_ROOT / "bin" / "filelists.toml"
BASELINE = REPO_ROOT / "bin" / "blindspots_baseline.json"
TESTPLAN_BASELINE = REPO_ROOT / "bin" / "testplan_refs_baseline.json"

MODULE_RE = re.compile(r"^\s*module\s+([A-Za-z_]\w*)", re.M)

# A testplan's top-level refs, in both accepted spellings:
#   rtl_file: <path>     scalar; a plan may repeat the key to name several
#   rtl_files:           plural; a YAML list of '- <path>' items (or [])
# The schema is flat and these keys sit at column 0, so line walking is
# enough -- no yaml dependency for a gate that must run anywhere the
# filelists gate runs.
#
# Ref-or-annotation convention (tooling TASK-028): a ref is checked only
# when it is a single whitespace-free token. Free text on the value line
# or on a list item ('test_file: none (TESTING GAP)',
# '- "INTEGRATION TESTED ONLY - No direct FUB tests"') records an
# intentional gap and is exempt. Prose means "known gap"; a bare path
# means "must resolve".
TESTPLAN_REF_RE = re.compile(r"^(rtl_file|test_file):\s*(\S*)\s*$")
TESTPLAN_REFLIST_RE = re.compile(r"^(rtl_files|test_files):\s*(\[[^\]]*\])?\s*$")
TESTPLAN_REFITEM_RE = re.compile(r"^\s*-\s*(\S+)\s*$")


def testplan_refs(text: str):
    """Yield (key, ref) for every checkable ref; convention above."""
    lines = text.splitlines()
    i = 0
    while i < len(lines):
        m = TESTPLAN_REF_RE.match(lines[i])
        if m:
            yield m.group(1), m.group(2)
            i += 1
            continue
        m = TESTPLAN_REFLIST_RE.match(lines[i])
        if m:
            key = m.group(1)
            inline = (m.group(2) or "").strip("[] ")
            if inline:
                for ref in inline.split(","):
                    ref = ref.strip().strip("'\"")
                    if ref:
                        yield key, ref
            i += 1
            while i < len(lines):
                item = TESTPLAN_REFITEM_RE.match(lines[i])
                if item:
                    yield key, item.group(1)
                    i += 1
                    continue
                if re.match(r"^\s*-\s*\S", lines[i]):
                    i += 1            # prose item: intentional-gap annotation
                    continue
                break
            continue
        i += 1

# A $VAR / ${VAR} that survived expansion. FRAMEWORK_ROOT and STREAM_CHAR_ROOT
# are exported by the per-flow Makefiles rather than by filelist_utils, and
# FRAMEWORK_ROOT's value depends on which flow is driving (stream vs ddr2), so
# they cannot be resolved statically. Lines using them are resolvable under
# `make` but not standalone; treat them as flow-scoped, not broken, or every
# board filelist reads as failing.
UNRESOLVED_VAR = re.compile(r"\$\{?[A-Z_][A-Z0-9_]*\}?")

# Root variables, mirroring env_python and filelist_utils. All three lists must
# agree: a variable used in a .f but missing from any one of them makes that
# filelist resolvable in some contexts and broken in others.
#
# STREAM_CHAR_ROOT is deliberately NOT here, though env_python and
# filelist_utils both define it. It is per-FLOW -- flows-stream-bridge,
# flows-stream-monitor and Genesys2/dma-ip/stream each export it as their own
# directory -- so any single value is wrong for the others. It used to be
# pinned to flows-stream-bridge, which mis-resolved every monitor-flow filelist
# and reported seven perfectly good references as broken. Flow variables are
# handled by _scan_flow_roots(), which tries every real value.
ROOT_VARS = {
    "REPO_ROOT": "",
    "APB_XBAR_ROOT": "projects/components/fabric-gen-ip/lattice-apbx-xbar",
    "BCH_ROOT": "projects/components/bch",
    "BRIDGE_ROOT": "projects/components/fabric-gen-ip/bridge",
    "CONVERTERS_ROOT": "projects/components/utility-ip/converters",
    "DELTA_ROOT": "projects/components/fabric-gen-ip/delta",
    "AMBER_ROOT": "projects/components/cache-ip/amber-mesi-l1",
    "JET_ROOT": "projects/components/cache-ip/jet-mesi-l1",
    "JET_PRIME_ROOT": "projects/components/cache-ip/jet-prime-mesi-l1",
    "ONYX_ROOT": "projects/components/cache-ip/onyx-ace-ccu",
    "BASALT_ROOT": "projects/components/cache-ip/basalt-wb-l2",
    "CACHE_COMMON_ROOT": "projects/components/cache-ip/common-ip",
    "GATLING_ROOT": "projects/components/riscv-ip/gatling-rv32i",
    "RV32I_COMMON_ROOT": "projects/components/riscv-ip/common-rv32i",
    "KESTREL_ROOT": "projects/components/riscv-ip/kestrel-rv32i",
    "MERLIN_ROOT": "projects/components/riscv-ip/merlin-rv32i",
    "PEREGRINE_ROOT": "projects/components/riscv-ip/peregrine-rv32im",
    "GYRFALCON_ROOT": "projects/components/riscv-ip/gyrfalcon-rv32ima",
    "MISC_ROOT": "projects/components/utility-ip/misc",
    "RAPIDS_ROOT": "projects/components/dma-ip/rapids",
    "RETRO_ROOT": "projects/components/legacy-ip/retro_legacy_blocks",
    "STREAM_ROOT": "projects/components/dma-ip/stream",
    # The Nexys stream_characterization area was deleted 2026-08-30 and its
    # collateral consolidated into the Genesys 2 flow, which is where every
    # consumer of this variable now lives.
    "STREAM_CHAR_FRAMEWORK_ROOT": "projects/fpga-systems/Genesys2/dma-ip/stream",
    "DDR2_CHAR_FRAMEWORK_ROOT": "projects/fpga-systems/NexysA7/mem-ctrl-ip-ddr2/ddr2_char_framework",
    "TIMING_CHAR_ROOT": "projects/asic-trials/timing_characterization",
}


def _expand(token: str) -> str:
    # Filelists use both $VAR and ${VAR}; substitute the braced form first so
    # the bare form does not leave a dangling "{...}" behind.
    for var, rel in ROOT_VARS.items():
        target = str(REPO_ROOT / rel) if rel else str(REPO_ROOT)
        token = token.replace(f"${{{var}}}", target).replace(f"${var}", target)
    return token


_IGNORED_CACHE: dict[str, bool] = {}


def _git_ignored(path: Path) -> bool:
    """True if git ignores this path -- i.e. something outside the repo puts it
    there. flows-idma-bridge/external/ is gitignored and populated by `bender`
    from third-party checkouts, so its include dirs are legitimately absent on a
    clean tree. Reporting them as broken would make the gate permanently red for
    a condition no commit can fix.
    """
    key = str(path)
    if key not in _IGNORED_CACHE:
        r = subprocess.run(["git", "check-ignore", "-q", key],
                           cwd=REPO_ROOT, capture_output=True)
        _IGNORED_CACHE[key] = (r.returncode == 0)
    return _IGNORED_CACHE[key]


# Variables whose value depends on WHICH FLOW is driving. Each flow Makefile
# exports its own (`export STREAM_CHAR_ROOT := $(SELF_DIR)`), so there is no
# single correct substitution -- flows-stream-bridge and flows-stream-monitor
# both set STREAM_CHAR_ROOT to themselves. ROOT_VARS used to pin
# STREAM_CHAR_ROOT to the bridge flow, which silently mis-resolved every
# monitor-flow filelist and reported seven of its perfectly good references as
# broken. Enumerate the real candidates instead and accept a reference that
# resolves under ANY of them: that keeps a genuinely dangling path detectable
# without inventing a value the build never uses.
_FLOW_ROOT_CACHE: dict[str, list[Path]] | None = None


def _scan_flow_roots() -> dict[str, list[Path]]:
    """Harvest per-flow variable values from the Makefiles that export them.

    Derived, not hardcoded, so adding a flow cannot silently un-cover it -- the
    failure mode this whole gate exists to prevent. Handles the only forms the
    flow Makefiles actually use:

        SELF_DIR   := $(patsubst %/,%,$(dir $(abspath $(lastword ...))))
        CHAR_ROOT  := $(REPO_ROOT)/projects/...
        export FRAMEWORK_ROOT := $(CHAR_ROOT)/stream_char_framework
        export FRAMEWORK_ROOT := $(SELF_DIR)/..

    FRAMEWORK_ROOT alone has three distinct values across the tree (two NexysA7
    framework dirs and Genesys2's own), which is exactly why pinning one value
    in ROOT_VARS mis-resolved whole areas.
    """
    global _FLOW_ROOT_CACHE
    if _FLOW_ROOT_CACHE is not None:
        return _FLOW_ROOT_CACHE
    out: dict[str, set[Path]] = {}
    assign = re.compile(r"^\s*(?:export\s+)?([A-Z_][A-Z0-9_]*)\s*:?=\s*(.+?)\s*$")
    for mk in REPO_ROOT.glob("projects/**/Makefile"):
        local = {"SELF_DIR": str(mk.parent), "REPO_ROOT": str(REPO_ROOT)}
        for raw in mk.read_text(errors="ignore").splitlines():
            if raw.startswith("\t"):
                continue                      # recipe line, not an assignment
            m = assign.match(raw)
            if not m:
                continue
            var, val = m.group(1), m.group(2).split("#")[0].strip()
            if " " in val or len(val) > 200:
                continue                      # a command, not a path
            if "$(patsubst" in val or "$(dir" in val:
                continue                      # SELF_DIR idiom, already seeded
            for k, v in local.items():
                val = val.replace(f"$({k})", v).replace(f"${{{k}}}", v)
            if "$(" in val or not val:
                continue                      # depends on something unknown
            local[var] = val
            path = Path(val)
            if not path.is_absolute():
                path = REPO_ROOT / val
            path = path.resolve()
            if path.is_dir():
                out.setdefault(var, set()).add(path)
    _FLOW_ROOT_CACHE = {k: sorted(v) for k, v in out.items()}
    return _FLOW_ROOT_CACHE


def _flow_roots(var: str) -> list[Path]:
    return _scan_flow_roots().get(var, [])


def _flow_candidates(token: str) -> list[str]:
    """Expand a token under every plausible value of the flow vars it uses.

    Returns [] when the token uses a flow var we cannot enumerate, so the
    caller falls back to treating it as flow-scoped rather than guessing.
    """
    vars_used = {m.strip("${}") for m in UNRESOLVED_VAR.findall(token)}
    if not vars_used:
        return [token]
    out = [token]
    for var in vars_used:
        roots = _flow_roots(var)
        if not roots:
            return []
        out = [t.replace(f"${{{var}}}", str(r)).replace(f"${var}", str(r))
               for t in out for r in roots]
    return out


def _locate(token: str, here: Path, want_dir: bool = False) -> Path:
    """Resolve a filelist token to a path, trying every base the build tools do.

    A relative entry may be repo-relative, relative to the filelist's own
    directory, or relative to its PARENT -- the last is common and was
    previously unhandled: timing_characterization keeps char_top.f in
    rtl/filelists/ and lists `common/foo.sv`, meaning rtl/common/foo.sv. Return
    the first candidate that exists, else the repo-relative one so the caller
    reports a sensible path.
    """
    p = Path(token)
    if p.is_absolute():
        return p
    ok = Path.is_dir if want_dir else Path.is_file
    candidates = [(here / token).resolve(),
                  (here.parent / token).resolve(),
                  (REPO_ROOT / token).resolve()]
    for c in candidates:
        if ok(c):
            return c
    return candidates[-1]


def resolve(filelist: Path, _seen: set[Path] | None = None) -> tuple[list[Path], list[str]]:
    """Return (sources, problems) for a filelist, following -f includes."""
    seen = _seen if _seen is not None else set()
    sources: list[Path] = []
    problems: list[str] = []
    # Lines that only resolve under a flow Makefile. Collected so they are
    # visibly skipped rather than silently dropped or wrongly reported broken.
    flow_scoped: list[str] = []

    filelist = filelist.resolve()
    if filelist in seen:
        return sources, problems
    seen.add(filelist)

    if not filelist.is_file():
        return sources, [f"missing filelist: {rel(filelist)}"]

    here = filelist.parent
    for raw in filelist.read_text(errors="ignore").splitlines():
        line = raw.strip()
        if not line or line.startswith("#") or line.startswith("//"):
            continue
        line = _expand(line)
        if line.startswith("+incdir+"):
            # Verify the search path exists. This used to be skipped with the
            # rest of the "+" switches, so an include directory could rot
            # indefinitely: ten filelists searched rtl/common/includes, a
            # directory that never existed and never held a single .svh, and
            # nothing noticed because --check only validated listed SOURCES.
            target = line[len("+incdir+"):].strip()
            if not target:
                continue
            cands = _flow_candidates(target)
            if not cands:
                continue                      # unenumerable flow var
            if any(_locate(c, here, want_dir=True).is_dir() for c in cands):
                continue
            path = _locate(cands[0], here, want_dir=True)
            if not _git_ignored(path):
                problems.append(f"{rel(filelist)}: +incdir+ target not a directory: {rel(path)}")
            continue
        if line.startswith("+"):  # +define+ and friends
            continue

        if line.startswith("-f"):
            target = line[2:].strip()
            if not target:
                problems.append(f"{rel(filelist)}: empty -f directive")
                continue
            cands = _flow_candidates(target)
            if not cands:
                # A flow variable we cannot enumerate: resolvable under `make`,
                # not standalone. Flow-scoped, not broken.
                flow_scoped.append(f"{rel(filelist)}: flow-scoped -f: {target}")
                continue
            hit = next((q for q in (_locate(c, here) for c in cands) if q.is_file()), None)
            if hit is None:
                path = _locate(cands[0], here)
                if not _git_ignored(path):
                    problems.append(f"{rel(filelist)}: -f target not found: {rel(path)}")
                continue
            path = hit
            sub_sources, sub_problems = resolve(path, seen)
            sources.extend(sub_sources)
            problems.extend(sub_problems)
            continue

        if line.startswith("-"):  # other tool switches
            continue

        cands = _flow_candidates(line)
        if not cands:
            # A flow variable with no enumerable value: resolvable under `make`
            # but not standalone -- flow-scoped rather than a broken reference,
            # or every board filelist reads as failing.
            flow_scoped.append(f"{rel(filelist)}: flow-scoped variable: {line}")
            continue
        hit = next((q for q in (_locate(c, here) for c in cands) if q.is_file()), None)
        if hit is None:
            path = _locate(cands[0], here)
            if not _git_ignored(path):
                problems.append(f"{rel(filelist)}: source not found: {rel(path)}")
            continue
        sources.append(hit)

    # de-duplicate, preserving order
    return list(dict.fromkeys(sources)), problems


def rel(path: Path) -> str:
    try:
        return str(Path(path).resolve().relative_to(REPO_ROOT))
    except ValueError:
        return str(path)


def modules_in(path: Path) -> set[str]:
    try:
        return set(MODULE_RE.findall(path.read_text(errors="ignore")))
    except OSError:
        return set()


def _config_text(path: Path) -> str | None:
    """The bytes of a configuration file from the SAME tree as the file set.

    Inside a git hook `GIT_INDEX_FILE` names the index being committed -- for a
    pathspec commit, HEAD plus the named paths. The tracked `.f` set is read
    from that index (git ls-files honours it), but until 2026-09-28 the toml
    and the baselines came from the WORKTREE. A peer with a filelist move
    staged and the toml edited unstaged therefore made every other session's
    commit fail: the hook saw the .f files at their HEAD paths against a toml
    that had already dropped those directories ("unregistered_filelists
    0 -> 6", tooling TASK-017 -- twice in one day). In hook context read the
    config from the index; a path absent from the index (a brand-new file)
    falls back to disk. Standalone runs read disk as before.
    """
    if os.environ.get("GIT_INDEX_FILE"):
        r = subprocess.run(["git", "show", f":{path.relative_to(REPO_ROOT).as_posix()}"],
                           cwd=REPO_ROOT, capture_output=True, text=True)
        if r.returncode == 0:
            return r.stdout
    return path.read_text() if path.is_file() else None


def load_registry() -> dict:
    text = _config_text(REGISTRY)
    if text is None:
        sys.exit(f"registry not found: {rel(REGISTRY)}")
    return tomllib.loads(text)


def area_filelists(area: dict) -> list[Path]:
    # Tracked files only, for the same reason --blindspots uses `git ls-files`:
    # if git does not track it, it is not ours to register. rtl/make/area.mk
    # writes a FLATTENED filelist to <area>/rtl/lint_reports/verilator/ on every
    # lint run, and an area whose filelist_dirs names the whole rtl/ tree (e.g.
    # retro_legacy_blocks) would otherwise pick that generated file up. A
    # flattened list hand-lists every source by definition, so --audit reported
    # 29 cross-area sources and the pre-commit hook blocked every commit until
    # the untracked artifact was deleted -- a gate no commit could fix.
    out: list[Path] = []
    for d in area.get("filelist_dirs", []):
        out.extend(p for p in sorted((REPO_ROOT / d).rglob("*.f"))
                   if not _git_ignored(p))
    return out


# --------------------------------------------------------------------------- #
# Commands
# --------------------------------------------------------------------------- #

def cmd_list(reg: dict) -> int:
    print(f"{'AREA':<32} {'KIND':<11} {'LISTS':>5}  LOCATION")
    print("-" * 96)
    total = 0
    for area in reg.get("area", []):
        lists = area_filelists(area)
        total += len(lists)
        tag = area["kind"] + ("*" if area.get("generated") else "")
        first = area.get("filelist_dirs", ["-"])[0]
        print(f"{area['name']:<32} {tag:<11} {len(lists):>5}  {first}")
        for extra in area.get("filelist_dirs", [])[1:]:
            print(f"{'':<32} {'':<11} {'':>5}  {extra}")
    print("-" * 96)
    print(f"{'TOTAL':<32} {'':<11} {total:>5}")
    print("\n* = generated area: never hand-edit, re-run its regen command:")
    for area in reg.get("area", []):
        if area.get("generated"):
            print(f"    {area['name']:<30} {area.get('regen', '(no regen command recorded!)')}")
    return 0


EXEMPT_BASELINE = REPO_ROOT / "bin" / "filelist_exempt_baseline.json"


def _exempt_ratchet(seen: dict) -> int:
    """Fail when the [exempt] ledger GROWS.

    --check subtracts exempt modules before deciding PASS, so adding an
    exemption makes a gap disappear and every gate stays green. --blindspots
    --ratchet does not cover this: it ratchets unregistered .f, hand-listed
    tests and dead .sby paths, a different class. Validating TASK-026 on
    2026-09-16 meant reading the ledger by hand for exactly this reason.

    Ratcheted rather than hard-gated, like the repo's other baselines: an
    area may carry the exemptions it has, it may not add one unnoticed.
    """
    import json
    text = _config_text(EXEMPT_BASELINE)
    if text is None:
        return 0
    base = json.loads(text)
    grew = [(a, base.get(a, 0), n) for a, n in sorted(seen.items())
            if n > base.get(a, 0)]
    if not grew:
        print(f"[exempt] ratchet OK: {sum(seen.values())} exempt across "
              f"{len([n for n in seen.values() if n])} area(s), none grew")
        return 0
    print()
    for a, was, now in grew:
        print(f"[exempt] FAIL {a}: {was} -> {now}. A new exemption hides a "
              f"module from --check. Justify it in bin/filelists.toml and "
              f"re-baseline with --update-exempt-baseline, or write the .f.")
    return 1


def cmd_check(reg: dict, update_exempt_baseline: bool = False,
              update_testplan_baseline: bool = False) -> int:
    exempt = reg.get("exempt", {})
    exempt_seen: dict[str, int] = {}
    failures = 0

    for area in reg.get("area", []):
        roots = area.get("rtl_roots", [])
        if not roots:
            # No rtl_roots means module COVERAGE is meaningless here -- there is
            # no library to be exhaustive about. Reference INTEGRITY still is,
            # and skipping these areas entirely is what let a rename half-land:
            # 35036222 renamed the monbus group filelists, eight consumers
            # under NexysA7 and Genesys2 kept pointing at the old names, and
            # --check walked straight past them because they declare no roots.
            # Green CI meant the gate could not see them, not that they were
            # right. Resolve them for broken refs; say plainly that coverage is
            # not being judged.
            problems = []
            for fl in area_filelists(area):
                _, probs = resolve(fl)
                problems.extend(probs)
            status = "OK  " if not problems else "FAIL"
            if problems:
                failures += 1
            print(f"[{status}] {area['name']:<28} refs only (no rtl_roots), "
                  f"{len(problems):>3} broken refs")
            for p in dict.fromkeys(problems):
                print(f"         {p}")
            continue

        # An area whose rtl_roots no longer exist reports "0 modules, 0
        # uncovered" and PASSES -- rglob on a missing directory yields nothing,
        # so a deleted area stays registered indefinitely and nothing notices.
        # That is how integ_amba and integ_common survived the deletion of the
        # RTL they described (their code went in 01d1c3e6; the areas, the two
        # doc books and the index links did not). Same blind-spot class the
        # registry was built to close, one level up: a module can hide by
        # having too little, and an AREA can hide by not existing.
        missing_roots = [r for r in roots if not (REPO_ROOT / r).is_dir()]

        covered: set[str] = set()
        problems: list[str] = []
        for r in missing_roots:
            problems.append(f"rtl_root does not exist: {r} "
                            f"(delete the area from filelists.toml, or restore the directory)")
        for fl in area_filelists(area):
            srcs, probs = resolve(fl)
            problems.extend(probs)
            for s in srcs:
                covered |= modules_in(s)

        declared: set[str] = set()
        for root in roots:
            for sv in (REPO_ROOT / root).rglob("*.sv"):
                if "/filelists/" in str(sv):
                    continue
                declared |= modules_in(sv)

        # An exempt module is subtracted here and therefore CANNOT fail this
        # gate -- which is exactly why a new exemption must be visible. The
        # count is reported unconditionally below and ratcheted against
        # bin/filelist_exempt_baseline.json, because "PASS" computed over a
        # ledger nobody reads is the silence this gate exists to break.
        area_exempt = sorted(m for m in declared - covered if m in exempt)
        missing = sorted(m for m in declared - covered if m not in exempt)
        status = "OK  " if not missing and not problems else "FAIL"
        if missing or problems:
            failures += 1
        print(f"[{status}] {area['name']:<28} {len(declared):>4} modules, "
              f"{len(declared & covered):>4} covered, {len(missing):>3} uncovered, "
              f"{len(area_exempt):>3} exempt, "
              f"{len(problems):>3} broken refs")
        exempt_seen[area["name"]] = len(area_exempt)
        for m in missing:
            # Name the directory the .f belongs in, not just the module. The
            # fix is "write a filelist HERE"; without the destination the
            # reader has to go find where this area keeps them (tooling TASK-008, was TOOL-003).
            dests = area.get("filelist_dirs") or [f"{r}/filelists" for r in roots]
            print(f"         uncovered module: {m}  -> add a .f under {dests[0]}")
        for p in dict.fromkeys(problems):
            print(f"         {p}")

    # Testplan refs are not .f filelists -- they ride this gate because the
    # failure class is identical (a rename rots references nothing parses)
    # and so is the remedy (resolve them for broken refs). Ratcheted: the
    # pre-existing repo-wide debt fails nobody while a NEW broken ref does.
    if _testplan_ratchet(testplan_broken_refs(), update_testplan_baseline):
        failures += 1

    print()
    if update_exempt_baseline:
        import json
        EXEMPT_BASELINE.write_text(
            json.dumps(exempt_seen, indent=2, sort_keys=True) + "\n")
        print(f"[exempt] baseline written: {sum(exempt_seen.values())} exempt "
              f"across {len(exempt_seen)} area(s)")
        return 0
    ratchet = _exempt_ratchet(exempt_seen)
    print("PASS" if not failures and not ratchet
          else f"FAIL ({failures} area(s) with gaps)"
          if failures else "FAIL (exempt ledger grew)")
    return 1 if (failures or ratchet) else 0


def cmd_find(reg: dict, module: str) -> int:
    hits = []
    for area in reg.get("area", []):
        for fl in area_filelists(area):
            srcs, _ = resolve(fl)
            for s in srcs:
                if module in modules_in(s):
                    hits.append((area["name"], rel(fl), rel(s)))
                    break
    if not hits:
        print(f"no filelist provides module '{module}'")
        return 1
    for area_name, fl, src in hits:
        print(f"{area_name:<24} {fl}\n{'':<24}   -> {src}")
    return 0


def _owner_of(reg: dict, path: Path) -> str | None:
    """Which area owns this source file, by rtl_roots. None if unowned."""
    try:
        rp = str(Path(path).resolve().relative_to(REPO_ROOT))
    except ValueError:
        return None
    best, best_len = None, -1
    for area in reg.get("area", []):
        for root in area.get("rtl_roots", []):
            # longest matching root wins, so dma-ip/stream beats a broader prefix
            if (rp == root or rp.startswith(root.rstrip("/") + "/")) and len(root) > best_len:
                best, best_len = area["name"], len(root)
    return best


def cmd_audit(reg: dict) -> int:
    """Flag any filelist that directly lists a .sv owned by a DIFFERENT area.

    The rule is general: a component owns its own compile closure, so a consumer
    -f includes that component's filelist and never names its sources. An earlier
    version of this check hardcoded `rtl/(common|amba)` and therefore could not
    see cross-COMPONENT violations at all -- the bridge generator was hand-listing
    six converters sources and the audit reported zero. Ownership now comes from
    each area's rtl_roots in filelists.toml, so any new area is covered for free.
    """
    bad = 0
    for area in reg.get("area", []):
        owner_self = area["name"]
        for fl in area_filelists(area):
            offenders: list[tuple[str, str]] = []
            for raw in fl.read_text(errors="ignore").splitlines():
                line = raw.strip()
                if not line or line.startswith("#") or line.startswith("//"):
                    continue
                if line.startswith("-") or line.startswith("+"):
                    continue
                expanded = _expand(line)
                if not expanded.endswith(".sv"):
                    continue
                if UNRESOLVED_VAR.search(expanded):
                    continue  # flow-scoped; resolved only under a Makefile
                owner = _owner_of(reg, Path(expanded))
                if owner is not None and owner != owner_self:
                    offenders.append((line, owner))
            if offenders:
                bad += len(offenders)
                gen = "  [GENERATED - fix the generator, not this file]" if area.get("generated") else ""
                print(f"{rel(fl)}: {len(offenders)} source(s) owned by another area{gen}")
                for o, own in offenders[:4]:
                    print(f"    [{own}] {o}")
                if len(offenders) > 4:
                    print(f"    ... +{len(offenders) - 4} more")
    print()
    if bad:
        print(f"FAIL: {bad} cross-area hand-listed source(s); -f the owning area's filelist")
        return 1
    print("PASS: no filelist hand-lists another area's sources")
    return 0


def direct_sources(filelist: Path) -> tuple[set[Path], set[Path]]:
    """Return (sources listed directly in this file, filelists it -f includes).

    Deliberately NOT recursive: this is about what the file itself spells out,
    which is what distinguishes "unrolled" from "included".
    """
    srcs: set[Path] = set()
    incs: set[Path] = set()
    if not filelist.is_file():
        return srcs, incs
    here = filelist.parent
    for raw in filelist.read_text(errors="ignore").splitlines():
        line = raw.strip()
        if not line or line.startswith("#") or line.startswith("//") or line.startswith("+"):
            continue
        line = _expand(line)
        if UNRESOLVED_VAR.search(line):
            continue
        if line.startswith("-f"):
            t = line[2:].strip()
            p = Path(t) if Path(t).is_absolute() else (here / t)
            p = p if p.exists() else (REPO_ROOT / t)
            if p.is_file():
                incs.add(p.resolve())
            continue
        if line.startswith("-"):
            continue
        p = Path(line) if Path(line).is_absolute() else (here / line)
        p = p if p.exists() else (REPO_ROOT / line)
        if p.is_file():
            srcs.add(p.resolve())
    return srcs, incs


def cmd_unrolled(reg: dict, min_sources: int = 2) -> int:
    """Find filelists that INLINE another filelist's contents instead of -f'ing it.

    Ownership-based auditing (--audit) only catches a consumer naming a foreign
    *path*. It cannot see the subtler and more common failure: copying the body
    of another filelist verbatim. Those copies look self-contained and pass every
    build, then silently rot the moment the copied component gains a dependency
    -- which is exactly how the axi4_to_apb4_shim's gaxi_fifo_async CDC dependency
    went missing.

    A filelist B is "unrolled" into A when B's full resolved source set is a
    subset of what A lists directly, and A does not -f B. Single-source filelists
    are ignored by default (min_sources): one shared line is coincidence, not a
    copied body.
    """
    # Resolve every known filelist once.
    catalog: dict[Path, set[Path]] = {}
    for area in reg.get("area", []):
        for fl in area_filelists(area):
            s, _ = resolve(fl)
            if s:
                catalog[fl.resolve()] = set(s)

    findings: list[tuple[Path, Path, int]] = []
    for area in reg.get("area", []):
        for fl in area_filelists(area):
            fl = fl.resolve()
            direct, includes = direct_sources(fl)
            if not direct:
                continue
            for other, other_srcs in catalog.items():
                if other == fl or other in includes:
                    continue
                if len(other_srcs) < min_sources:
                    continue
                if other_srcs <= direct:
                    findings.append((fl, other, len(other_srcs)))

    # Drop a finding when a broader filelist already covers it, so one inlined
    # body is not reported once per sub-filelist it happens to contain.
    by_consumer: dict[Path, list[tuple[Path, int]]] = {}
    for consumer, other, n in findings:
        by_consumer.setdefault(consumer, []).append((other, n))

    total = 0
    for consumer in sorted(by_consumer):
        hits = sorted(by_consumer[consumer], key=lambda x: -x[1])
        kept = []
        for other, n in hits:
            if any(catalog[other] < catalog[k] for k, _ in kept):
                continue
            kept.append((other, n))
        total += len(kept)
        print(f"{rel(consumer)}")
        for other, n in kept:
            print(f"    unrolled: {rel(other)}  ({n} sources inlined)")
            print(f"      -> replace those lines with: -f $REPO_ROOT/{rel(other)}")
    print()
    if total:
        print(f"FAIL: {total} unrolled filelist body/bodies; -f the filelist instead")
        return 1
    print("PASS: no filelist inlines another filelist's body")
    return 0


def cmd_blindspots(reg: dict, ratchet: bool = False,
                   update_baseline: bool = False) -> int:
    """Find the things --check and --audit structurally CANNOT see.

    Both of those walk the filelist graph, so anything outside it is invisible:
    a filelist nobody registered, a test that builds its own source array, a
    formal harness that hand-lists. Each of those hid a real defect in the week
    of 2026-07-25:

      * rtl/cdc and flows-stream-monitor were unregistered, so their modules
        were exempt from coverage without anyone deciding they should be
      * three wavedrom tests hand-listed rtl/common paths and stayed broken for
        a day behind a green --check
      * four apb*_slave_cdc .sby harnesses were missing gaxi_fifo_async and its
        whole dependency tree

    This is the check for that class. Exit 1 if anything is found.
    """
    findings = 0
    detail = not ratchet   # ratchet mode reports deltas, not the whole backlog

    # 1. Filelists that no registered area covers.
    # BOTH halves of this subtraction must read the SAME tree. area_filelists()
    # resolves filelist_dirs with rglob on DISK while the tracked set below comes
    # from the INDEX, so a filelist that is tracked AND sits inside a registered
    # dir but is merely missing from the worktree was reported "unregistered" --
    # advising you to register a directory that already is registered (tooling
    # BUG-002). The split also made the verdict depend on WHICH index git was
    # reading: inside a pre-commit hook GIT_INDEX_FILE names the temporary index
    # `git commit -- <paths>` builds, so a failure there could not be reproduced
    # standalone afterwards. Classify by registered-directory PREFIX instead, so
    # both sides read the index and neither touches the filesystem.
    #
    # Prefix matching is equivalent to the old rglob: rglob("*.f") recursed, and
    # `d in p.parents` accepts a filelist nested at any depth under a registered
    # dir.
    reg_dirs = [REPO_ROOT / d
                for area in reg.get("area", [])
                for d in area.get("filelist_dirs", [])]

    def _registered(p: Path) -> bool:
        return any(d == p.parent or d in p.parents for d in reg_dirs)

    # Tracked files only. rglob("*.f") also finds Fortran under venv/, which is
    # noise: if git does not track it, it is not ours to register.
    tracked = subprocess.run(["git", "ls-files", "*.f"], cwd=REPO_ROOT,
                             capture_output=True, text=True).stdout.split()
    orphans = sorted(p for p in (REPO_ROOT / t for t in tracked)
                     if not _registered(p))
    if orphans:
        findings += len(orphans)
        if detail:
            print(f"UNREGISTERED FILELISTS ({len(orphans)}) -- invisible to --check/--find:")
            for o in orphans:
                print(f"    {rel(o)}")
            print("    fix: add the containing dir to an area's filelist_dirs in filelists.toml")
            print()
    # 2. Tests that build their own source array instead of taking a filelist.
    #
    # The question is whether the test sources RTL from OUTSIDE a filelist --
    # not whether the string "verilog_sources = [" appears. Matching on that
    # flagged three tests that do the right thing: they call
    # get_sources_from_filelist for each DUT, merge the results, and append
    # their own tb_*.sv harness (or a wrapper generated into sim_build). That
    # harness lives with the test and has no business in an RTL filelist, and
    # `verilog_sources = []` as a merge accumulator is not a hand-list.
    #
    # Parsed with ast rather than matched with a regex, because proximity
    # cannot tell `verilog_sources=verilog_sources` from the NEXT line's
    # `includes=includes + [rtl_dict['rtl_common']]`. A line-based rule called
    # 42 tests hand-listed when 9 were; adding an include directory is fine,
    # picking library RTL out of the source tree is not. Only expressions that
    # actually flow into verilog_sources are judged.
    hand: list[tuple[str, str]] = []
    # `dv/tests/**/test_*.py`, not `dv/tests/test_*.py`. Project tests live one
    # level down in fub/ macro/ top/ (the Pattern B layout that
    # /GLOBAL_REQUIREMENTS.md mandates), so the shallow glob saw 96 of 172
    # tests and was blind to 76 -- including test_dma_address_gen.py, which
    # hand-listed its source with includes=[] and therefore failed to BUILD,
    # all 16 parametrisations, the day dma_address_gen.sv went on
    # `ALWAYS_FF_RST and needed reset_defs.svh on the include path.
    for t in (sorted(REPO_ROOT.glob("val/*/test_*.py"))
              + sorted(REPO_ROOT.glob("projects/**/dv/tests/**/test_*.py"))):
        body = t.read_text(errors="ignore")
        if "verilog_sources" not in body:
            continue
        try:
            tree = ast.parse(body)
        except SyntaxError:
            continue

        # Both filelist_utils entry points count: get_sources_from_multiple_filelists
        # is the same resolver over several .f, merged and deduped.
        uses_filelist = any(
            isinstance(n, ast.Call) and
            getattr(n.func, "id", getattr(n.func, "attr", None)) in (
                "get_sources_from_filelist", "get_sources_from_multiple_filelists")
            for n in ast.walk(tree))

        # Every expression that flows into verilog_sources: the assignment RHS
        # (including tuple-unpack targets) and any .append/.extend argument.
        feeds: list[ast.AST] = []
        for n in ast.walk(tree):
            if isinstance(n, ast.Assign):
                names = [x for tgt in n.targets for x in ast.walk(tgt)
                         if isinstance(x, ast.Name)]
                if any(x.id == "verilog_sources" for x in names):
                    feeds.append(n.value)
            elif (isinstance(n, ast.Call) and isinstance(n.func, ast.Attribute)
                  and n.func.attr in ("append", "extend")
                  and getattr(n.func.value, "id", None) == "verilog_sources"):
                feeds.extend(n.args)

        # rtl_dict is get_paths()'s map of raw source directories; reaching into
        # it to build the source list is hand-picking RTL, filelist or not.
        picks_raw_rtl = any(
            isinstance(x, ast.Name) and x.id == "rtl_dict"
            for f in feeds for x in ast.walk(f))

        if not uses_filelist:
            hand.append((rel(t), "hand-listed verilog_sources"))
        elif picks_raw_rtl:
            hand.append((rel(t), "mixes a filelist with hand-picked RTL"))
    if hand:
        findings += len(hand)
        if detail:
            print(f"TESTS NOT TAKING A FILELIST ({len(hand)}) -- a stale path here passes --check:")
            for f, why in hand:
                print(f"    {f}  ({why})")
            print("    fix: get_sources_from_filelist(repo_root=..., filelist_path=...)")
            print()
    # 3. Formal harnesses whose [files] entries do not resolve.
    #
    # TRACKED .sby only, for the same reason the .f scan is tracked-only, and
    # it matters more here: SymbiYosys GENERATES a config.sby inside every
    # <task>_prove/ and <task>_cover/ build directory. Walking those counted
    # build output as source and made the number depend on whether you had run
    # formal lately -- 1564 refs on a machine that had, 2 on a clean checkout,
    # against a baseline of 387. So the ratchet reported a REGRESSION locally
    # and a PASS in CI for identical commits, which is worse than not checking:
    # it points away from whatever actually broke.
    dangling: list[tuple[str, str]] = []
    tracked_sby = subprocess.run(["git", "ls-files", "*.sby"], cwd=REPO_ROOT,
                                 capture_output=True, text=True).stdout.split()
    for sby in sorted(REPO_ROOT / t for t in tracked_sby):
        # Tracked but gone from the worktree = a deletion or rename in flight
        # (possibly another session's, in this shared tree). It has no
        # [files] left to dangle; reading it crashed the pre-commit hook and
        # blocked every commit in the repo until that session committed.
        if not sby.exists():
            continue
        base = sby.parent
        for raw in sby.read_text(errors="ignore").splitlines():
            for tok in re.findall(r"(\.\./[\w./-]+\.svh?)", raw):
                if not (base / tok).resolve().exists():
                    dangling.append((rel(sby), tok))
    if dangling:
        findings += len(dangling)
        by_file: dict[str, int] = {}
        for f, _ in dangling:
            by_file[f] = by_file.get(f, 0) + 1
        if detail:
            print(f"FORMAL HARNESSES WITH DEAD SOURCE PATHS ({len(dangling)} refs in {len(by_file)} files):")
            for f, n in sorted(by_file.items(), key=lambda kv: -kv[1])[:12]:
                print(f"    {n:4d}  {f}")
            if len(by_file) > 12:
                print(f"    ... and {len(by_file) - 12} more")
            print("    fix: generate [script]/[files] from the area's filelist")
            print()
    counts = {
        "unregistered_filelists": len(orphans),
        "hand_listed_tests": len(hand),
        "dead_harness_paths": len(dangling),
    }

    if update_baseline:
        BASELINE.write_text(json.dumps(counts, indent=2, sort_keys=True) + "\n")
        print(f"baseline written to {rel(BASELINE)}:")
        for k, v in sorted(counts.items()):
            print(f"    {k:<24} {v}")
        return 0

    if not ratchet:
        if findings:
            print(f"FAIL: {findings} blind-spot finding(s)")
            return 1
        print("PASS: no unregistered filelists, hand-listed tests, or dead harness paths")
        return 0

    # Ratchet: a number may fall, never rise. Lets a gate go in TODAY against a
    # real backlog -- a NEW violation fails immediately while the existing ones
    # block nobody. Gating on zero when the count is in the hundreds just
    # teaches people to pass --no-verify.
    base_text = _config_text(BASELINE)
    if base_text is None:
        print(f"no baseline at {rel(BASELINE)}; write one with --update-baseline")
        return 1
    base = json.loads(base_text)
    worse, better = [], []
    for k, now in sorted(counts.items()):
        was = base.get(k, 0)
        if now > was:
            worse.append(f"    {k:<24} {was} -> {now}   (+{now - was})")
        elif now < was:
            better.append(f"    {k:<24} {was} -> {now}   ({now - was})")
    if better:
        print("IMPROVED since the baseline:")
        print("\n".join(better))
        print(f"    lower it: python3 {rel(Path(__file__))} --blindspots --update-baseline")
        print()
    if worse:
        print("REGRESSED -- a new blind spot was introduced:")
        print("\n".join(worse))
        print()
        print("FAIL: the fix is to use a filelist, not to raise the baseline.")
        return 1
    print(f"PASS (ratchet): no class grew. {findings} known finding(s) outstanding; see tooling TASK-011 (was TOOL-012).")
    return 0


def cmd_dupes(reg: dict, top: int = 10) -> int:
    """Report filelists whose resolved source list contains the SAME file twice.

    Filelists compose with `-f`, and the same component is reached down several
    paths, so a resolved list carries duplicates. Every consumer that goes
    through `get_sources_from_filelist()` or `bin/flatten_filelist.py` dedupes,
    so the real build never sees them -- which is exactly why this rots
    unnoticed.

    It stops being invisible the moment someone hands a raw `-f` to a tool.
    Verilator does not dedupe: compile a package twice and it mints two distinct
    C++ types for one typedef, and struct assignments across a module boundary
    then fail with `__struct__0` vs `__struct__1`. Add `-Wno-fatal` and it
    marches past that and emits a degraded one-bit struct port instead. Both
    look exactly like RTL defects, and a standalone verilator invocation is the
    first thing a debugging session reaches for. That cost two sessions most of
    a day on 2026-08-31; see [[generated-rtl-discipline]].

    This is a REPORT, not a gate. Redundancy is harmless where dedupe happens,
    so the number is a hygiene signal and a pointer at the worst offenders --
    not something to fail CI over.
    """
    # NOTE: this deliberately does NOT use resolve(). resolve() carries a
    # `_seen` set, so it expands each filelist at most once -- that models the
    # HELPER, which dedupes, and reports zero by construction. Verilator has no
    # such set: it expands every `-f` every time it meets one. To measure the
    # raw-`-f` exposure the expansion has to mirror the tool being warned about.
    # A per-path stack still guards genuine cycles (verilator would error).
    def expand(fl: Path, stack: tuple[Path, ...] = ()) -> list[Path]:
        fl = fl.resolve()
        if fl in stack or len(stack) > 40 or not fl.is_file():
            return []
        out: list[Path] = []
        for raw in fl.read_text(errors="replace").splitlines():
            line = raw.split("#")[0].split("//")[0].strip()
            if not line:
                continue
            if line.startswith("-f "):
                nxt = _locate(_expand(line[3:].strip()), fl.parent)
                if nxt and Path(nxt).is_file():
                    out += expand(Path(nxt), stack + (fl,))
            elif line.endswith((".sv", ".v")):
                tgt = _locate(_expand(line), fl.parent)
                if tgt and Path(tgt).is_file():
                    out.append(Path(tgt).resolve())
        return out

    rows: list[tuple[int, int, Path]] = []
    scanned = 0
    for area in reg.get("area", []):
        for fl in area_filelists(area):
            srcs = expand(fl)
            if not srcs:
                continue
            scanned += 1
            counts: dict[Path, int] = {}
            for x in srcs:
                counts[x] = counts.get(x, 0) + 1
            dup = sum(v - 1 for v in counts.values() if v > 1)
            if dup:
                rows.append((dup, len(srcs), fl))

    rows.sort(reverse=True, key=lambda r: r[0])
    total = sum(r[0] for r in rows)
    print(f"filelists resolved: {scanned}   carrying duplicates: {len(rows)}   "
          f"redundant entries: {total}")
    if rows:
        print(f"\nworst {min(top, len(rows))}:")
        for dup, n, fl in rows[:top]:
            print(f"  {dup:5} redundant of {n:5}   {rel(fl)}")
        print("\nHarmless through get_sources_from_filelist() or "
              "bin/flatten_filelist.py, which dedupe.")
        print("NEVER hand one of these to verilator as a raw -f past --lint-only.")
    return 0


PLACEMENT_BASELINE = REPO_ROOT / "bin" / "filelist_placement_baseline.json"


def cmd_placement(reg: dict, update_baseline: bool = False) -> int:
    """Every tracked .f lives in a `filelists/` dir; ratcheted against a baseline.

    The rule ([[filelists]]): a list sits in the owning dir's `filelists/`
    subdir -- rtl/<block>/filelists/, dv/filelists/ for a TB wrapper, never
    loose beside the RTL or the TB. --check cannot see a placement miss (a
    loose .f still resolves) and --blindspots only asks whether SOME area
    registers the directory, so until tooling TASK-004 (2026-09-28) the rule
    was kept by whoever remembered. rtl/rlb_top/rlb_top.f sat loose for a
    year and the consumer check had to grow a recursive glob to find it.

    An area may justify a differently-named dir with `placement_ok` in the
    registry (bridge's filelists_static/, kept apart from the generated
    filelists/ so `make regen` cannot delete it). Everything else outside a
    filelists/ dir is a straggler. Ratcheted like the exempt ledger: the
    stragglers already filed against their units may stay, a NEW one fails.
    """
    import json
    ok_dirs = [REPO_ROOT / d
               for area in reg.get("area", [])
               for d in area.get("placement_ok", [])]

    def _placed(p: Path) -> bool:
        parts = p.relative_to(REPO_ROOT).parts[:-1]
        if "filelists" in parts:
            return True
        return any(d == p.parent or d in p.parents for d in ok_dirs)

    tracked = subprocess.run(["git", "ls-files", "*.f"], cwd=REPO_ROOT,
                             capture_output=True, text=True).stdout.split()
    loose = sorted(rel(p) for p in (REPO_ROOT / t for t in tracked)
                   if not _placed(p))

    if update_baseline:
        PLACEMENT_BASELINE.write_text(json.dumps(loose, indent=2) + "\n")
        print(f"[placement] baseline rewritten: {len(loose)} straggler(s)")
        return 0

    base_text = _config_text(PLACEMENT_BASELINE)
    base = set(json.loads(base_text)) if base_text is not None else set()
    new = [p for p in loose if p not in base]
    gone = sorted(base - set(loose))
    for p in loose:
        tag = "NEW " if p in new else "    "
        print(f"[placement] {tag}{p}")
    if gone:
        print(f"[placement] {len(gone)} baseline entry(ies) no longer loose; "
              f"re-baseline with --update-placement-baseline")
    if new:
        print()
        print(f"[placement] FAIL: {len(new)} NEW filelist(s) outside a filelists/ dir. "
              f"Move it into the owning dir's filelists/ (see vault/handbook/design/filelists.md), "
              f"or justify the directory with placement_ok in bin/filelists.toml.")
        return 1
    print(f"[placement] ratchet OK: {len(loose)} known straggler(s) (filed against their units), none new")
    return 0


def cmd_resolve(path: str) -> int:
    fl = Path(path)
    if not fl.is_absolute():
        fl = REPO_ROOT / path
    srcs, problems = resolve(fl)
    for s in srcs:
        print(rel(s))
    for p in problems:
        print(f"PROBLEM: {p}", file=sys.stderr)
    return 1 if problems else 0


def testplan_broken_refs() -> list[str]:
    """Every *_testplan.yaml rtl_file/test_file must resolve to a real file.

    Testplans name the RTL module and the cocotb test that exercises it,
    but nothing in any gate parsed them, so a rearchitecture that renames
    or dissolves a module rotted every reference invisibly: pumice
    TASK-037 found 29 of 50 refs broken at HEAD, some three module-names
    out of date, and the README right beside them cataloguing the same
    stale names as current. A testplan nobody parses is a document that
    cannot be wrong. Walk is repo-wide (pumice, stream, rapids,
    converters, bridge, apbx-xbar, retro_legacy_blocks, val/ ship the same
    convention). A $VAR reference is flow-scoped, not broken -- the same
    rule the .f resolution uses.
    """
    problems = []
    for plan in sorted(REPO_ROOT.rglob("*_testplan.yaml")):
        if ".git" in plan.parts:
            continue
        if "sim_build" in plan.parts:
            continue            # gitignored scratch snapshot (same rule as
                                # check_discarded_verdicts SKIP)
        rel_plan = rel(plan)
        try:
            text = plan.read_text()
        except OSError as e:
            problems.append(f"{rel_plan}: unreadable ({e})")
            continue
        for key, ref in testplan_refs(text):
            if not ref:
                problems.append(f"{rel_plan}: {key} is empty")
                continue
            if UNRESOLVED_VAR.search(ref):
                continue            # flow-scoped: resolvable only under make
            if not (REPO_ROOT / ref).is_file():
                problems.append(f"{rel_plan}: {key} {ref}")
    return problems


def _testplan_ratchet(problems: list[str], update_baseline: bool) -> int:
    """Ratchet over the broken-ref set: a NEW broken pair fails; a fixed
    one drops off (lower the baseline). Same discipline as --blindspots:
    gating on zero with real outstanding debt just teaches --no-verify."""
    if update_baseline:
        TESTPLAN_BASELINE.write_text(
            json.dumps(sorted(problems), indent=2) + "\n")
        print(f"[testplans] baseline written: {len(problems)} known broken "
              f"ref(s) -> {rel(TESTPLAN_BASELINE)}")
        return 0
    base_text = _config_text(TESTPLAN_BASELINE)
    if base_text is None:
        print(f"[testplans] no baseline at {rel(TESTPLAN_BASELINE)}; write one "
              f"with --testplans --update-baseline")
        return 1
    base = set(json.loads(base_text))
    now = set(problems)
    new = sorted(now - base)
    fixed = sorted(base - now)
    if fixed:
        print(f"[testplans] IMPROVED since the baseline "
              f"({len(fixed)} ref(s) now resolve):")
        for f_ in fixed:
            print(f"         {f_}")
        print(f"         lower it: python3 {rel(Path(__file__))} "
              f"--testplans --update-baseline")
    if new:
        print(f"[testplans] REGRESSED -- {len(new)} NEW broken ref(s):")
        for n_ in new:
            print(f"         {n_}")
        return 1
    print(f"[testplans] PASS (ratchet): {len(now)} known broken ref(s) "
          f"outstanding, no new ones")
    return 0


def cmd_testplans(update_baseline: bool) -> int:
    return _testplan_ratchet(testplan_broken_refs(), update_baseline)


def main() -> int:
    ap = argparse.ArgumentParser(description=__doc__,
                                 formatter_class=argparse.RawDescriptionHelpFormatter)
    g = ap.add_mutually_exclusive_group(required=True)
    g.add_argument("--list", action="store_true", help="show every filelist area and where it lives")
    g.add_argument("--check", action="store_true", help="verify module coverage in library areas")
    g.add_argument("--audit", action="store_true", help="find consumers hand-listing another area's sources")
    g.add_argument("--unrolled", action="store_true",
                   help="find filelists that inline another filelist's body instead of -f'ing it")
    g.add_argument("--blindspots", action="store_true",
                   help="find what --check/--audit cannot see: unregistered filelists, "
                        "hand-listed tests, dead formal-harness paths")
    g.add_argument("--check-dup", action="store_true", dest="check_dup",
                   help="report filelists whose resolved list repeats a source "
                        "(harmless where the consumer dedupes; fatal on a raw -f)")
    g.add_argument("--find", metavar="MODULE", help="show which filelist provides a module")
    g.add_argument("--resolve", metavar="FILELIST", help="expand a filelist to its source list")
    g.add_argument("--placement", action="store_true",
                   help="verify every tracked .f sits in a filelists/ dir "
                        "(ratcheted against bin/filelist_placement_baseline.json)")
    g.add_argument("--testplans", action="store_true",
                   help="verify every *_testplan.yaml rtl_file/test_file resolves "
                        "(ratcheted against bin/testplan_refs_baseline.json)")
    ap.add_argument("--ratchet", action="store_true",
                    help="with --blindspots: fail only if a class GREW vs the baseline")
    ap.add_argument("--update-baseline", action="store_true",
                    help="with --blindspots: rewrite the baseline from the current counts")
    ap.add_argument("--update-testplan-baseline", action="store_true",
                    dest="update_testplan_baseline",
                    help="with --testplans or --check: rewrite "
                         "bin/testplan_refs_baseline.json from the current broken refs")
    ap.add_argument("--update-placement-baseline", action="store_true",
                    dest="update_placement_baseline",
                    help="with --placement: rewrite bin/filelist_placement_baseline.json "
                         "from the current straggler list")
    ap.add_argument("--update-exempt-baseline", action="store_true",
                    dest="update_exempt_baseline",
                    help="with --check: rewrite bin/filelist_exempt_baseline.json "
                         "from the current per-area [exempt] counts")
    args = ap.parse_args()

    if args.resolve:
        return cmd_resolve(args.resolve)

    reg = load_registry()
    if args.list:
        return cmd_list(reg)
    if args.check:
        return cmd_check(reg, args.update_exempt_baseline,
                         args.update_testplan_baseline)
    if args.audit:
        return cmd_audit(reg)
    if args.unrolled:
        return cmd_unrolled(reg)
    if args.blindspots:
        return cmd_blindspots(reg, args.ratchet, args.update_baseline)
    if args.check_dup:
        return cmd_dupes(reg)
    if args.placement:
        return cmd_placement(reg, args.update_placement_baseline)
    if args.testplans:
        return cmd_testplans(args.update_testplan_baseline)
    if args.find:
        return cmd_find(reg, args.find)
    return 0


if __name__ == "__main__":
    sys.exit(main())
