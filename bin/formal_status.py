#!/usr/bin/env python3
# SPDX-License-Identifier: MIT
# SPDX-FileCopyrightText: 2026 sean galloway
"""Measure the formal suite and report what actually runs.

FORMAL_PRIORITY.md's Status column was hand-maintained and was wrong in both
directions: modules listed PASSING whose task directory held no proof at all,
and modules listed PASSING whose proof had never once elaborated. A status
that is typed rather than measured drifts silently, because a stale row looks
exactly like a current one.

    python3 bin/formal_status.py                    # every area, discovered
    python3 bin/formal_status.py --areas pumice cdc  # just these
    python3 bin/formal_status.py --inventory        # no runs: what EXISTS
    python3 bin/formal_status.py --check-flats      # no runs: is each
                                                    # committed *_flat.v still
                                                    # what its sources flatten to?
    python3 bin/formal_status.py --markdown         # table for the tracker

Exit status is non-zero if any task fails, so this can gate CI.
"""
from __future__ import annotations

import argparse
import json
import os
import pathlib
import re
import shutil
import signal
import subprocess
import sys
import tempfile
import time

ROOT = pathlib.Path(__file__).resolve().parent.parent


def default_areas() -> list[str]:
    """Every formal area that actually holds a proof -- DISCOVERED, not listed.

    This was a hand-kept list, ["amba", "cdc", "common", "integ_common"], and it
    had drifted exactly the way this file's docstring warns a typed status does:
    `integ_common` did not exist at all (discover() skipped it silently), and
    seven areas that DID exist were missing -- apbx_xbar, bridge, converters,
    pumice, rapids, retro_legacy_blocks and stream, 58 proofs between them. The
    suite reported ~297 task directories because that is all it was looking at.
    A tool whose job is to measure the suite must not be told where the suite is.
    """
    base = ROOT / "formal"
    if not base.is_dir():
        return []
    return sorted(d.name for d in base.iterdir()
                  if d.is_dir() and any(d.glob("*/*.sby")))


def _sby_section(sby: pathlib.Path, name: str) -> list[str]:
    """Non-blank, non-comment lines of one .sby section (all copies of it)."""
    out, inside = [], False
    for ln in sby.read_text(errors="replace").splitlines():
        t = ln.strip()
        if t.startswith("["):
            inside = t == f"[{name}]"
        elif inside and t and not t.startswith("#"):
            out.append(t)
    return out


def sby_tasks(sby: pathlib.Path) -> list[str]:
    """The [tasks] section, or a single unnamed run.

    A task line may carry inline tags (`p_proto: warm ind`), so the colon is
    not part of the name.
    """
    names = [ln.split()[0].rstrip(":") for ln in _sby_section(sby, "tasks")]
    return names or [""]


def discover(areas):
    """Every task directory, its (.sby, task) runs, and how it reads its RTL."""
    out = []
    for area in areas:
        adir = ROOT / "formal" / area
        if not adir.is_dir():
            continue
        for d in sorted(p for p in adir.iterdir() if p.is_dir()):
            # EVERY .sby is inventory (a *_live.sby holds real proofs). The one
            # named after the directory is primary: it owns the bare make targets.
            sbys = sorted(d.glob("*.sby"), key=lambda s: (s.stem != d.name, s.name))
            out.append({
                "area": area,
                "name": d.name,
                "dir": d,
                "sby": sbys[0] if sbys else None,
                # A task with its own Makefile runs sv2v first (flatten flow).
                "flow": "flatten" if (d / "Makefile").exists() else "direct",
                "tasks": [(s, t) for s in sbys for t in sby_tasks(s)],
            })
    return out


def _dry_run(d: pathlib.Path, target: str) -> str | None:
    """`make -n -B target`, or None when make has no rule for it."""
    r = subprocess.run(["make", "-C", str(d), "-n", "-B", target],
                       capture_output=True, text=True, timeout=60)
    return r.stdout if r.returncode == 0 else None


def _sby_calls(recipe: str, sby_name: str) -> list[list[str]]:
    """The task lists of every `sby ... <sby_name> [tasks]` in a dry run."""
    pat = r"\bsby\s(?:[^\n;|&]*?\s)?" + re.escape(sby_name) + r"([^\n;|&<>]*)"
    return [m.group(1).split() for m in re.finditer(pat, recipe)]


def plan_task(entry, sby: pathlib.Path, task: str) -> list[list[str]]:
    """The commands that run one (.sby, task), in order.

    Contract, first match wins:
      1. a make target named like the task (or with '-' for '_') whose recipe
         runs this .sby with this task -- it may carry setup or post-checks;
      2. otherwise build what the .sby's [files] section names, then run sby
         directly.
    A target name is never trusted alone: in a unit with two .sby files,
    `make prove` belongs to the primary one, not to *_live.sby.
    """
    d = entry["dir"]
    direct = ["sby", "-f", sby.name] + ([task] if task else [])
    if entry["flow"] != "flatten":
        return [direct]
    primary = sby == entry["sby"]
    if not task and primary:
        return [["make", "-C", str(d), "all"]]
    if task:
        for target in dict.fromkeys((task, task.replace("_", "-"))):
            recipe = _dry_run(d, target)
            if recipe is None:
                continue
            calls = _sby_calls(recipe, sby.name)
            exact = [task] in calls
            grouped = target == task and any(task in c for c in calls)
            # a same-named target that hides its sby call (script wrapper)
            opaque = target == task and primary and not re.search(r"\bsby\s", recipe)
            if exact or grouped or opaque:
                return [["make", "-C", str(d), target]]
    needed = [ln.split()[-1] for ln in _sby_section(sby, "files")]
    needed = [n for n in dict.fromkeys(needed) if "/" not in n]
    build = [["make", "-C", str(d), *needed]] if needed else []
    return build + [direct]


def _run_group(cmd, cwd, timeout):
    """(returncode, output), or (None, "") on timeout."""
    # Own a process GROUP, not just a child. sby spawns solver processes that
    # outlive it; killing only the direct child leaves them running, and they
    # then compete with every task after this one -- so one slow proof skews
    # the timings of the whole sweep and can starve it outright.
    proc = subprocess.Popen(cmd, cwd=cwd, stdout=subprocess.PIPE,
                            stderr=subprocess.STDOUT, text=True,
                            start_new_session=True)
    try:
        blob = proc.communicate(timeout=timeout)[0]
    except subprocess.TimeoutExpired:
        try:
            os.killpg(os.getpgid(proc.pid), signal.SIGKILL)
        except (ProcessLookupError, PermissionError):
            proc.kill()
        proc.communicate()
        return None, ""
    return proc.returncode, blob


def expects_fail(entry, sby: pathlib.Path, task: str) -> bool:
    """A mutant task: the Makefile asserts that this sby run FAILS."""
    mk = entry["dir"] / "Makefile"
    if not task or not mk.exists():
        return False
    call = (r"\bsby\b[^\n;]*?" + re.escape(sby.name) + r"\s+" + re.escape(task)
            + r"(?![\w-])")
    return bool(re.search(r"!\s*" + call + "|" + call + r"\s*;\s*test \$\$\? -eq 2",
                          mk.read_text(errors="replace")))


def run_task(entry, sby, task, timeout):
    """(status, seconds). INFRA = the proof was never started (no rule, or the
    flatten failed) -- distinct from NORESULT, where it ran without a verdict."""
    d = entry["dir"]
    plan = plan_task(entry, sby, task)
    t0 = time.time()
    for i, cmd in enumerate(plan):
        left = max(1, timeout - (time.time() - t0))
        rc, blob = _run_group(cmd, str(d), left)
        if rc is None:
            return "TIMEOUT", timeout
        if rc != 0 and (i < len(plan) - 1 or "No rule to make target" in blob):
            print(f"  INFRA {' '.join(cmd)}: {' '.join(blob.split())[-300:]}",
                  file=sys.stderr)
            return "INFRA", time.time() - t0
    m = re.findall(r"DONE \((PASS|FAIL|ERROR|UNKNOWN)", blob)
    if not m:
        print(f"  NORESULT {' '.join(plan[-1])}: {' '.join(blob.split())[-300:]}",
              file=sys.stderr)
        return "NORESULT", time.time() - t0
    if "ERROR" in m:
        return "ERROR", time.time() - t0
    # A recipe that succeeds despite a FAIL expected it (a mutant task, or a
    # deliberately open cover finished by a post-check): make's verdict wins.
    if plan[-1][0] == "make" and rc == 0:
        return "PASS", time.time() - t0
    if plan[-1][0] == "sby" and expects_fail(entry, sby, task):
        m = [{"FAIL": "PASS", "PASS": "FAIL"}.get(v, v) for v in m]
    # a flatten `make all` runs several sby tasks; worst result wins
    for bad in ("FAIL", "UNKNOWN"):
        if bad in m:
            return bad, time.time() - t0
    return "PASS", time.time() - t0


# ---------------------------------------------------------------------------
# --check-flats: is the committed sv2v snapshot still what the sources say?
#
# A committed *_flat.v is only trustworthy while it matches the RTL. Two
# mechanisms, cheapest first:
#   (a) the proof's Makefile declares the house `check-flat` target
#       (formal/common/counter_freq_invariant is the reference) -- delegate;
#   (b) replay the flatten recipe captured by `make -nB <flat>` with the
#       flat's output redirect retargeted to a temp file, then compare
#       whitespace-normalized. Recipes that write anywhere in-tree besides
#       that one redirect are UNHANDLED rather than replayed -- silently
#       corrupting the tree is worse than asking for a check-flat target.
# ---------------------------------------------------------------------------

def find_sv2v() -> str | None:
    """sv2v on PATH, else the repo-dev-machine location. None if absent."""
    found = shutil.which("sv2v")
    if found:
        return found
    for cand in ("/mnt/data/tools/sv2v",):
        if pathlib.Path(cand).exists():
            return cand
    return None


def _recipe_lines(d: pathlib.Path, flat: pathlib.Path,
                  env: dict) -> list[str] | None:
    """The expanded flatten recipe from make -nB, or None if it cannot run."""
    dry = subprocess.run(
        ["make", "-C", str(d), "-nB", flat.name],
        capture_output=True, text=True, env=env, timeout=60)
    if dry.returncode != 0:
        return None
    lines = []
    for ln in dry.stdout.splitlines():
        s = ln.strip()
        if not s or s.startswith(("make:", "make[", "#")):
            continue
        lines.append(s)
    return lines


def _writes_in_tree(line: str, allowed: str) -> bool:
    """True if a recipe line writes anywhere but the allowed redirect target.

    This is an allowlist, not a sandbox: it names the writers seen in this
    repo's recipes (redirects, cp/mv/touch/mkdir/rm, -o). A recipe using an
    unlisted writer such as `sed -i`, `install`, or `dd` would slip through.
    That is a deliberate posture -- the proofs whose recipes write in-tree
    all delegate to their own check-flat target, so the replay path only
    reaches simple single-redirect recipes -- but extend the list if a new
    writer ever shows up in a formal Makefile.
    """
    for m in re.finditer(r"(?:^|[\s;|])(?:\d*)>(?!&)\s*(\S+)", line):
        if m.group(1).strip('"\'') != allowed:
            return True
    if re.search(r"(?:^|[\s;|])(?:cp|mv|touch|mkdir|rm)\s", line):
        return True
    m = re.search(r"(?:^|\s)-o\s+(\S+)", line)
    if m and not m.group(1).startswith("/tmp"):
        # -o output we cannot prove is outside the tree; a $(TMPDIR) make
        # variable may expand to a relative prep dir inside the proof.
        return True
    return False


def _norm_tokens(path: pathlib.Path) -> list[str]:
    text = path.read_text(errors="replace")
    # Formal Makefiles export REPO_ROOT (git rev-parse --show-toplevel) and
    # pass absolute source/include paths, so sv2v bakes the GENERATING
    # clone's checkout path into assertion source-location strings. The
    # committed flat may carry the dev machine's root while the runner's
    # regeneration carries the CI root -- same design, different prefix.
    # Mask any absolute prefix that enters the repo tree so the check
    # compares design content, not where the clone lives.
    text = re.sub(r"(?:/[^\s'\"]*)+/(?=(?:rtl|projects|formal|bin|docs|"
                  r"vault|\.github)(?:/|\b))", "$REPO_ROOT/", text)
    return text.split()


def _canonical_root() -> str:
    """A stable symlink name for the repo root, identical on every machine.

    Formal Makefiles bake source locations (elaboration-$error strings)
    into the flats they generate via $(REPO_ROOT) paths. A machine-specific
    root -- dev checkout, CI workdir -- lands in committed bytes, and the
    byte comparison of --check-flats then fails on every OTHER machine
    (CI reported ~47 areas stale for this alone). Pointing REPO_ROOT at the
    SAME literal path on every machine -- a symlink in the temp dir -- makes
    the generated bytes identical everywhere. The check passes REPO_ROOT on
    the make command line, which overrides both `REPO_ROOT := ...` and
    `export REPO_ROOT := ...` Makefile assignments.
    """
    link = pathlib.Path(tempfile.gettempdir()) / "rds-canonical-repo-root"
    target = str(ROOT.resolve())
    try:
        if not (link.is_symlink() and os.readlink(link) == target):
            link.unlink(missing_ok=True)
            link.symlink_to(target)
        return str(link)
    except OSError:
        # Unwritable temp dir: fall back to the real root. The check then
        # only holds on this machine, same as before the canonical scheme.
        return target


def _first_diff(a: list[str], b: list[str]) -> str:
    for i, (x, y) in enumerate(zip(a, b)):
        if x != y:
            return f"first difference near token {i}: flat={x!r} regenerated={y!r}"
    return f"length differs ({len(a)} vs {len(b)} tokens)"


def find_flat(d: pathlib.Path, name: str) -> pathlib.Path | None:
    """The proof's committed flat: convention name, else a sole *_flat.v."""
    flat = d / f"{name}_flat.v"
    if flat.exists():
        return flat
    flats = sorted(p for p in d.glob("*_flat.v") if p.is_file())
    return flats[0] if len(flats) == 1 else None


def _gitignored(path: pathlib.Path) -> bool:
    """True if git ignores this path (an area that deliberately does not
    commit flats -- formal/mc_common/.gitignore documents the pattern)."""
    try:
        rel = path.resolve().relative_to(ROOT.resolve())
    except ValueError:
        return False
    r = subprocess.run(["git", "check-ignore", "-q", rel.as_posix()],
                       cwd=str(ROOT), capture_output=True)
    return r.returncode == 0


def check_flat(entry, env) -> tuple[str, str]:
    """One flatten-flow proof: (CURRENT|STALE|UNHANDLED|ERROR, detail)."""
    d: pathlib.Path = entry["dir"]
    flat = find_flat(d, entry["name"])
    if flat is None:
        n = len(list(d.glob("*_flat.v")))
        if n == 0 and _gitignored(d / f"{entry['name']}_flat.v"):
            return ("SKIPPED",
                    "this area gitignores *_flat.v -- flats are built, not "
                    "committed (formal/mc_common pattern); nothing to go stale")
        return "UNHANDLED", ("no committed *_flat.v" if n == 0
                             else "multiple committed *_flat.v; ambiguous")

    # (a) house check-flat target -- with REPO_ROOT pointed at the canonical
    # symlink (when the harness provides one) so the regenerated bytes are
    # machine-independent.
    canon = env.get("REPO_ROOT")
    mk = ["make", "-C", str(d)]
    if canon:
        mk.append(f"REPO_ROOT={canon}")
    probe = subprocess.run(mk + ["-n", "check-flat"],
                           capture_output=True, env=env, timeout=60)
    if probe.returncode == 0:
        r = subprocess.run(mk + ["check-flat"],
                           capture_output=True, text=True, env=env, timeout=600)
        if r.returncode == 0:
            return "CURRENT", "check-flat target reports current"
        tail = " ".join((r.stdout + r.stderr).split())[:200]
        return "STALE", f"check-flat target failed: {tail}"

    # (b) recipe replay
    lines = _recipe_lines(d, flat, env)
    if not lines:
        return "UNHANDLED", "make -nB <flat> failed; needs a check-flat target"
    redirect_hits = [i for i, ln in enumerate(lines)
                     if re.search(r">\s*\"?" + re.escape(flat.name) + r"\s*$", ln)]
    if len(redirect_hits) != 1:
        return ("UNHANDLED",
                "recipe does not have exactly one '<sv2v ...> > <flat>' "
                "redirect; needs a check-flat target")
    for ln in lines:
        if _writes_in_tree(ln, flat.name):
            return ("UNHANDLED",
                    "recipe writes in-tree besides the flat; refusing to "
                    "replay -- add a check-flat target")
    fd, tmpname = tempfile.mkstemp(suffix=".flat.v")
    os.close(fd)
    tmp = pathlib.Path(tmpname)
    try:
        replay = [ln if i != redirect_hits[0]
                  else re.sub(r">\s*\"?" + re.escape(flat.name) + r"\s*$",
                              f"> {tmp}", ln)
                  for i, ln in enumerate(lines)]
        r = subprocess.run(["/bin/bash", "-c", " && ".join(replay)],
                           cwd=str(d), capture_output=True, text=True,
                           env=env, timeout=600)
        if r.returncode != 0:
            tail = " ".join((r.stdout + r.stderr).split())[:200]
            return "ERROR", f"replay failed: {tail}"
        if _norm_tokens(flat) == _norm_tokens(tmp):
            return "CURRENT", "regenerated output matches committed flat"
        return "STALE", _first_diff(_norm_tokens(flat), _norm_tokens(tmp))
    finally:
        tmp.unlink(missing_ok=True)


def _staged_paths() -> set[str]:
    r = subprocess.run(["git", "diff", "--cached", "--name-only"],
                       cwd=str(ROOT), capture_output=True, text=True)
    if r.returncode != 0:
        return set()
    return {ln.strip() for ln in r.stdout.splitlines() if ln.strip()}


def _recipe_source_tokens(entry, env) -> set[str]:
    """Repo-relative source paths the flatten recipe references (for --staged)."""
    d: pathlib.Path = entry["dir"]
    flat = find_flat(d, entry["name"])
    if flat is None:
        return set()
    lines = _recipe_lines(d, flat, env) or []
    out = set()
    for tok in " ".join(lines).split():
        tok = tok.strip(";|")
        if not (tok.endswith((".sv", ".svh", ".v", ".f", ".rdl")) or "/" in tok):
            continue
        if tok.startswith(("/tmp", "$")):
            continue
        p = (d / tok).resolve()
        try:
            out.add(p.relative_to(ROOT.resolve()).as_posix())
        except ValueError:
            pass
    return out


def check_flats(entries, args) -> int:
    """The --check-flats mode. Returns the exit status."""
    flatten = []
    for e in entries:
        if e["flow"] != "flatten":
            continue
        # Some task Makefiles are pure sby drivers despite existing -- see
        # formal/converters/uart_rx ("No sv2v needed"). Only a Makefile that
        # names a *_flat.v actually flattens; the rest are not this mode's.
        if "_flat.v" not in (e["dir"] / "Makefile").read_text(errors="replace"):
            continue
        flatten.append(e)
    env = dict(os.environ)
    sv2v = find_sv2v()
    if sv2v:
        env["PATH"] = str(pathlib.Path(sv2v).parent) + os.pathsep + env.get("PATH", "")
    # Machine-independent source paths in generated flats (see _canonical_root).
    env["REPO_ROOT"] = _canonical_root()

    if args.staged:
        staged = _staged_paths()
        root = ROOT.resolve()
        kept = []
        for e in flatten:
            flat = find_flat(e["dir"], e["name"])
            flat_rel = (flat.resolve().relative_to(root).as_posix()
                        if flat is not None else None)
            # any staged flat of the unit, variants included (FLAT_VARIANTS)
            d_rel = e["dir"].resolve().relative_to(root).as_posix()
            variant = any(re.fullmatch(re.escape(d_rel) + r"/[^/]*_flat[^/]*\.v", p)
                          for p in staged)
            if (variant or (flat_rel is not None and flat_rel in staged)
                    or (_recipe_source_tokens(e, env) & staged)):
                kept.append(e)
        flatten = kept

    if flatten and not sv2v:
        print("ERROR: sv2v not found (looked on PATH and /mnt/data/tools); "
              f"cannot check {len(flatten)} flatten proofs", file=sys.stderr)
        return 1

    rows = []
    for e in flatten:
        st, detail = check_flat(e, env)
        rows.append({"area": e["area"], "name": e["name"],
                     "status": st, "detail": detail})

    tally = {}
    for r in rows:
        if r["status"] == "SKIPPED":
            continue
        tally[r["status"]] = tally.get(r["status"], 0) + 1
        if r["status"] != "CURRENT":
            print(f"  {r['status']:10s} {r['area']}/{r['name']}: {r['detail']}")
    n_skip = sum(1 for r in rows if r["status"] == "SKIPPED")
    print("  ".join([f"checked={len(rows) - n_skip}"] +
                    ([f"skipped={n_skip}"] if n_skip else []) +
                    [f"{k}={v}" for k, v in sorted(tally.items())]))
    if any(r["status"] == "CURRENT" for r in rows):
        names = ", ".join(f"{r['area']}/{r['name']}" for r in rows
                          if r["status"] == "CURRENT")
        print(f"  CURRENT {len([r for r in rows if r['status'] == 'CURRENT'])}: "
              f"{names[:400]}{' ...' if len(names) > 400 else ''}")
    if args.json:
        pathlib.Path(args.json).write_text(json.dumps(rows, indent=1))
    return 1 if any(r["status"] in ("STALE", "UNHANDLED", "ERROR")
                    for r in rows) else 0


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--areas", nargs="+", default=None,
                    help="areas to measure (default: every formal/<area> holding a proof)")
    ap.add_argument("--inventory", action="store_true",
                    help="do not run anything; report what exists")
    ap.add_argument("--check-flats", action="store_true",
                    help="do not run proofs; re-flatten and diff each committed "
                         "*_flat.v against its sources (exit 1 on drift)")
    ap.add_argument("--staged", action="store_true",
                    help="with --check-flats: only proofs whose flat or sources "
                         "are staged in git")
    ap.add_argument("--markdown", action="store_true")
    ap.add_argument("--json", metavar="PATH")
    ap.add_argument("--timeout", type=int, default=1500)
    ap.add_argument("--only", nargs="*", default=None)
    # Skip named tasks -- e.g. one already running in its own directory from a
    # separate long-budget job. Two sby runs writing the same <task>_prove/ dir
    # corrupt each other, and nothing in sby prevents it.
    ap.add_argument("--exclude", nargs="*", default=None)
    args = ap.parse_args()

    args.areas = args.areas or default_areas()
    entries = discover(args.areas)
    if args.only:
        entries = [e for e in entries if e["name"] in args.only]
    if args.exclude:
        entries = [e for e in entries if e["name"] not in args.exclude]

    if args.inventory:
        print(f"{len(entries)} task directories under formal/{{{','.join(args.areas)}}}")
        for flow in ("flatten", "direct"):
            n = [e for e in entries if e["flow"] == flow and e["sby"]]
            print(f"  {flow:8s} {len(n)}")
        empty = [e for e in entries if not e["sby"]]
        if empty:
            print(f"  NO .sby  {len(empty)}: " + ", ".join(e["name"] for e in empty))
        return 0

    if args.check_flats:
        return check_flats(entries, args)

    rows, bad = [], 0
    for i, e in enumerate(entries, 1):
        if not e["sby"]:
            rows.append({**{k: e[k] for k in ("area", "name", "flow")},
                         "task": "-", "status": "NOSBY", "secs": 0.0})
            bad += 1
            print(f"[{i}/{len(entries)}] {e['area']}/{e['name']}: NOSBY", file=sys.stderr)
            continue
        for sby, task in e["tasks"]:
            st, secs = run_task(e, sby, task, args.timeout)
            if sby != e["sby"]:
                label = f"{sby.stem}:{task or '(default)'}"
            else:
                label = task or "(default)"
            rows.append({**{k: e[k] for k in ("area", "name", "flow")},
                         "task": label, "status": st, "secs": round(secs, 1)})
            if st != "PASS":
                bad += 1
            print(f"[{i}/{len(entries)}] {e['area']}/{e['name']} {label}: {st} "
                  f"({secs:.0f}s)", file=sys.stderr)

    if args.json:
        pathlib.Path(args.json).write_text(json.dumps(rows, indent=1))

    tally = {}
    for r in rows:
        tally[r["status"]] = tally.get(r["status"], 0) + 1
    if args.markdown:
        print(f"<!-- generated by bin/formal_status.py on "
              f"{time.strftime('%Y-%m-%d')} -- do not hand-edit the Status column -->")
        print()
        print("| Area | Task | Flow | Result |")
        print("|---|---|---|---|")
        seen = {}
        for r in rows:
            k = (r["area"], r["name"])
            seen.setdefault(k, []).append(r["status"])
        for (area, name), sts in sorted(seen.items()):
            worst = next((s for s in ("NOSBY", "INFRA", "ERROR", "FAIL", "TIMEOUT",
                                      "NORESULT", "UNKNOWN") if s in sts), "PASS")
            flow = next(r["flow"] for r in rows if (r["area"], r["name"]) == (area, name))
            print(f"| {area} | {name} | {flow} | {worst} |")
        print()
    print("  ".join(f"{k}={v}" for k, v in sorted(tally.items())), file=sys.stderr)
    return 1 if bad else 0


if __name__ == "__main__":
    sys.exit(main())
