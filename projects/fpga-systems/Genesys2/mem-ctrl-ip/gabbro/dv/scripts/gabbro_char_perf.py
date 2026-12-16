#!/usr/bin/env python3
# SPDX-License-Identifier: MIT
# SPDX-FileCopyrightText: 2026 sean galloway
"""Run the gabbro char perf suite (dv/tests/perf/test_gabbro_char_perf.py) in
parallel and write one CSV (memory-controllers MC-046).

pumice's runner (pumice dv/scripts/pumice_char_perf.py) applied to gabbro's
harness: its job split, board-scale rules, merge and compare are imported from
it unchanged; only the test it launches, the model / CSV names and the
elaboration are gabbro's.

  1. compile the model ONCE (Verilator) for the chosen RTL tree;
  2. one job per (profile, config, family), N at a time, longest first;
  3. merge into <out-dir>/gabbro_char_perf[_<tag>].csv (profile, cell, wr_mbs,
     rd_mbs, union_mbs, mismatches, ok, wr_cycles, rd_cycles, job). Exit 1 if
     any job failed or any cell mismatched.

A/B: --rtl-root <other worktree> compiles that tree's RTL behind this tree's
host program and TB; --compare <csv> prints per-cell deltas (union MB/s).
Must run under `source env_python`.
"""
from __future__ import annotations

import argparse
import csv
import hashlib
import os
import shutil
import subprocess
import sys
import time
from concurrent.futures import ThreadPoolExecutor
from typing import Dict

_REPO = os.environ.get("REPO_ROOT") or sys.exit("REPO_ROOT not set: source env_python first")
sys.path.insert(0, os.path.join(_REPO, "bin"))
sys.path.insert(0, os.path.join(_REPO, "projects/components/mem-ctrl-ip/research-ip/"
                                       "pumice-ddr2-lpddr2/dv/scripts"))
from TBClasses.shared.utilities import sim_build_is_busy  # noqa: E402
import pumice_char_perf as pcp  # noqa: E402  (job split / merge / compare, unchanged)

HERE = os.path.dirname(os.path.abspath(__file__))
TESTS = os.path.join(os.path.dirname(HERE), "tests", "perf")
TEST_FILE = "test_gabbro_char_perf.py"
# granite's eight board profiles (host/gabbro_char_profiles.GRANITE_PROFILES)
DEFAULT_PROFILES = ("concurrent", "multigen", "every", "half_burst", "half_burst8",
                    "half_gap", "half_threads", "windows")


def _pytest(env: Dict[str, str], log: str) -> int:
    cmd = [sys.executable, "-m", "pytest", "-q", "-s", "-p", "no:randomly",
           "-p", "no:cacheprovider", f"{TEST_FILE}::test_gabbro_char_perf"]
    with open(log, "w") as fh:
        return subprocess.call(cmd, cwd=TESTS, env=env, stdout=fh, stderr=subprocess.STDOUT)


def _gabbro_jobs(profiles, split, configs, families):
    """pumice's job split, except that a profile which does not pin its
    families (every, concurrent, multigen: RUN_PROFILES families None) is split
    by config only -- gabbro_run_profile, like pumice_char, applies
    CHAR_FAMILIES only to a profile that pins them, so a per-family job of such
    a profile would run every family again."""
    pc = pcp._host()
    out = []
    for j in pcp._jobs(profiles, split, configs, families):
        name, prof, cfgs, fams = j
        if split == "family" and pc.RUN_PROFILES[prof]["families"] is None:
            j = (f"{prof}.{cfgs}", prof, cfgs, "")
            if j in out:
                continue
        out.append(j)
    return out


def _dedupe(rows):
    """One row per (profile, cell), the first job's (a guard: no job should
    run a cell twice)."""
    seen, out = set(), []
    for r in rows:
        k = (r["profile"], r["cell"])
        if k not in seen:
            seen.add(k)
            out.append(r)
    return out


def main() -> int:
    ap = argparse.ArgumentParser(description=__doc__.split("\n")[0])
    ap.add_argument("--profiles", default=",".join(DEFAULT_PROFILES))
    ap.add_argument("--configs", default="")
    ap.add_argument("--families", default="")
    ap.add_argument("--threads", default="")
    ap.add_argument("--cells", default="", help="regex on '<config>/<scenario>'")
    ap.add_argument("--split", choices=("family", "config", "profile"), default="family")
    ap.add_argument("--ref-align", default="16")
    ap.add_argument("--no-cell-reset", action="store_true")
    ap.add_argument("--jobs", type=int, default=0)
    ap.add_argument("--rtl-root", default=os.environ.get("PERF_RTL_ROOT", ""))
    ap.add_argument("--tag", default="")
    ap.add_argument("--out-dir", default=os.path.join(TESTS, "csv"))
    ap.add_argument("--txn-scale", default=None,
                    help="default 32, the board-scale profiles / cells at 4000 (pumice's rule)")
    ap.add_argument("--params", default="", help="PERF_PARAMS: extra TB-top parameters")
    ap.add_argument("--compare", default="")
    ap.add_argument("--status-s", type=float, default=60.0)
    ap.add_argument("--rm-build", action="store_true")
    a = ap.parse_args()

    rtl_root = os.path.abspath(a.rtl_root or _REPO)
    tag = a.tag or ("" if rtl_root == os.path.abspath(_REPO)
                    else "ab_" + hashlib.sha1(rtl_root.encode()).hexdigest()[:8])
    sfx = f"_{tag}" if tag else ""
    build = os.path.join(TESTS, "local_sim_build", f"gabbro_char_perf{sfx}")
    run_dir = os.path.join(TESTS, "local_sim_build", f"gabbro_perf_run{sfx}")
    for d in (build, run_dir):
        owner = sim_build_is_busy(d)
        if owner:
            sys.exit(f"{d} is in use by a live run ({owner}); pick another --tag")
    shutil.rmtree(run_dir, ignore_errors=True)
    os.makedirs(run_dir)
    os.makedirs(build, exist_ok=True)
    for d in (build, run_dir):
        pcp._mark_busy(d)
    os.makedirs(a.out_dir, exist_ok=True)
    progress = os.path.join(run_dir, "progress.txt")

    profiles = [p.strip() for p in a.profiles.split(",") if p.strip()]
    configs = [c.strip() for c in a.configs.split(",") if c.strip()] or None
    families = [f.strip() for f in a.families.split(",") if f.strip()] or None
    jobs = pcp._scale_jobs(_gabbro_jobs(profiles, a.split, configs, families),
                           a.txn_scale, "32", a.cells)
    n_cells = {j[0]: len(pcp._job_cells(j[1], j[2], j[3], j[4], a.threads, int(j[5], 0)))
               for j in jobs}
    jobs = [j for j in jobs if n_cells[j[0]]]
    if not jobs:
        sys.exit("no jobs: the filter selected nothing")
    jobs.sort(key=lambda j: (j[5] != "4000", j[1] != "every", j[2] != "bank_interleave"))
    n_par = a.jobs or min(len(jobs), max(1, (os.cpu_count() or 2) * 3 // 4))

    base = dict(os.environ, PERF_SIM_BUILD=build, PERF_RTL_ROOT=rtl_root,
                PERF_TXN_SCALE=a.txn_scale or "32", PERF_PROGRESS=progress,
                TEST_LEVEL="FUNC", PERF_REF_ALIGN=a.ref_align,
                PERF_CELL_RESET="0" if a.no_cell_reset else "1",
                CHAR_THREADS=a.threads, CHAR_CELLS=a.cells, PERF_PARAMS=a.params)
    t0 = time.monotonic()
    print(f"==== gabbro char perf: {len(jobs)} jobs, {n_par} parallel, RTL {rtl_root}", flush=True)
    print(f"==== [1/3] compiling the model -> {build}", flush=True)
    rc = _pytest(dict(base, PERF_BUILD_ONLY="1", PERF_JOB="build"), os.path.join(run_dir, "build.log"))
    if rc:
        print(f"BUILD FAILED (rc {rc}); see {run_dir}/build.log", flush=True)
        return 1
    print(f"     built in {time.monotonic() - t0:.0f}s", flush=True)

    print(f"==== [2/3] running {len(jobs)} jobs", flush=True)
    dumps = {j[0]: os.path.join(run_dir, f"{j[0]}.json") for j in jobs}
    results: Dict[str, int] = {}

    def run_job(job):
        name, prof, cfgs, fams, cells, scale = job
        env = dict(base, PERF_PREBUILT="1", PERF_JOB=name, PERF_PROFILE=prof,
                   CHAR_CONFIGS=cfgs, CHAR_FAMILIES=fams, PERF_DUMP=dumps[name],
                   CHAR_CELLS=cells, PERF_TXN_SCALE=scale)
        t = time.monotonic()
        rc = _pytest(env, os.path.join(run_dir, f"{name}.log"))
        results[name] = rc
        print(f"   job {name}: {'PASS' if rc == 0 else f'FAIL rc={rc}'} "
              f"in {time.monotonic() - t:.0f}s", flush=True)

    pos = 0
    with ThreadPoolExecutor(max_workers=n_par) as ex:
        futs = [ex.submit(run_job, j) for j in jobs]
        last = 0.0
        while not all(f.done() for f in futs):
            time.sleep(2)
            pos = pcp._tail_progress(progress, pos)
            if time.monotonic() - last >= a.status_s:
                last = time.monotonic()
                print(f"   ... {len(results)}/{len(jobs)} jobs done, "
                      f"+{time.monotonic() - t0:.0f}s", flush=True)
        for f in futs:
            f.result()
    pcp._tail_progress(progress, pos)

    print("==== [3/3] merging", flush=True)
    rows = _dedupe(pcp._rows(dumps, a.cells or None))
    out = os.path.join(a.out_dir, f"gabbro_char_perf{sfx}.csv")
    cols = ["profile", "cell", "wr_mbs", "rd_mbs", "union_mbs", "mismatches", "ok",
            "wr_cycles", "rd_cycles", "job"]
    with open(out, "w", newline="") as fh:
        w = csv.DictWriter(fh, fieldnames=cols)
        w.writeheader()
        w.writerows(rows)
    failed = sorted(j for j, rc in results.items() if rc)
    bad = [r for r in rows if r["mismatches"] or not r["ok"]]
    print(f"wrote {out}: {len(rows)} cells, {len(failed)} failed jobs, "
          f"{len(bad)} bad cells, total {time.monotonic() - t0:.0f}s")
    for j in failed:
        print(f"   FAILED job {j}: {run_dir}/{j}.log")
    for r in bad:
        print(f"   BAD cell {r['profile']} {r['cell']}: mismatches {r['mismatches']} ok {r['ok']}")
    if a.compare:
        pcp._compare(rows, a.compare)
    for d in (build, run_dir):
        pcp._unmark_busy(d)
    if a.rm_build:
        shutil.rmtree(build, ignore_errors=True)
    return 1 if failed or bad else 0


if __name__ == "__main__":
    sys.exit(main())
