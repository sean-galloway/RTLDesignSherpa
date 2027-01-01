#!/usr/bin/env python3
# SPDX-License-Identifier: MIT
# SPDX-FileCopyrightText: 2026 sean galloway
"""Run the pumice char perf suite (dv/tests/perf/test_pumice_char_perf.py) in
parallel and write one CSV. Entry point of `make perf` in dv/tests.

  1. compile the model ONCE (Verilator) for the chosen RTL tree;
  2. run one job per (profile, config, family) -- --split config / profile
     for coarser; the numbers do not depend on it, every cell starts from the
     same controller state -- each a separate cocotb sim of the prebuilt
     model, N at a time, longest first;
  3. merge the per-job JSON into <out-dir>/pumice_char_perf_<tag>.csv:
     profile, cell, wr_mbs, rd_mbs, union_mbs, mismatches, ok, wr_cycles,
     rd_cycles, job. Exit 1 if any job failed or any cell mismatched.

Progress: one status line every --status-s seconds (cells done / jobs running)
plus every job's own per-cell lines from the shared progress file.

A/B: --rtl-root <other worktree> compiles that tree's RTL (the harness, the
injectors and pumice) behind this tree's host program and TB; give each side
its own --tag and compare the two CSVs (--compare a.csv prints per-cell deltas).
Determinism: the same RTL gives the same CSV on every run, from any tree path
and any --split (fixed BFM timing and seeds, every launch aligned to the
controller's refresh, every cell from a soft reset; see the test's docstring).

Busy guard: the model and run directories carry the repo's .sim_busy marker
(this process's pid) for the whole run, so `make perf-clean` /
bin/clean_sim_builds.py skip them, and a second run on the same --tag refuses
to start instead of deleting a live build.
Must run under `source env_python`.
"""
from __future__ import annotations

import argparse
import csv
import hashlib
import json
import os
import re
import shutil
import subprocess
import sys
import time
from concurrent.futures import ThreadPoolExecutor
from typing import Dict, List, Optional, Tuple

sys.path.insert(0, os.path.join(os.environ.get("REPO_ROOT", ""), "bin"))
from TBClasses.shared.utilities import SIM_BUSY_MARKER, sim_build_is_busy  # noqa: E402

HERE = os.path.dirname(os.path.abspath(__file__))
TESTS = os.path.join(os.path.dirname(HERE), "tests", "perf")
TEST_FILE = "test_pumice_char_perf.py"

# the eight profiles the round-15 proxy sweep ran (full_rec_vs_bp16_pe16.csv)
DEFAULT_PROFILES = ("concurrent", "multigen", "every", "half_burst", "half_burst8",
                    "half_gap", "half_threads", "windows")


def _repo_root() -> str:
    root = os.environ.get("REPO_ROOT")
    if not root:
        sys.exit("REPO_ROOT not set: source env_python first")
    return root


def _host():
    host = os.path.join(_repo_root(), "projects/fpga-systems/NexysA7/mem-ctrl-ip-ddr2/build-perf/host")
    if host not in sys.path:
        sys.path.insert(0, host)
    import pumice_char as pc  # noqa: E402  (board host program)
    return pc


def _profile_axes(profile: str) -> Tuple[List[str], List[str]]:
    """(configs, families) of a RUN_PROFILES entry, as run_profile resolves them."""
    pc = _host()
    if profile not in pc.RUN_PROFILES:
        sys.exit(f"unknown profile {profile!r}; known: {sorted(pc.RUN_PROFILES)}")
    p = pc.RUN_PROFILES[profile]
    cfgs = p["configs"]
    cfgs = [cfgs] if isinstance(cfgs, str) else list(cfgs)   # a spec string: host resolves it
    fams = list(p["families"] if p["families"] is not None else pc.FAMILIES)
    return cfgs, fams


def _job_cells(prof: str, cfgs: str, fams: str, cells_re: str, threads: str,
               txn_scale: int) -> List[str]:
    """The cells one job will run, from the host program itself (no sim)."""
    pc = _host()
    keys = ("CHAR_CONFIGS", "CHAR_FAMILIES", "CHAR_CELLS", "CHAR_THREADS")
    saved = {k: os.environ.get(k) for k in keys}
    try:
        for k, v in zip(keys, (cfgs, fams, cells_re, threads)):
            os.environ[k] = v
        return pc.profile_cells(prof, txn_scale)
    finally:
        for k, v in saved.items():
            if v is None:
                os.environ.pop(k, None)
            else:
                os.environ[k] = v


# Board-scale run length (MC-043, 2026-12-12: "sim must match the FPGA
# exactly"). The board characterizes at --txn-scale 4000 (clamped to the
# engine's 65,535 transactions). At the suite's default the half families run
# ~280-cycle windows that the refresh grid and start-up decide (both designs
# read 542.0 where the board separates 580 from 569), and bank_interleave
# col_major_interleaved_bl4 hides a -2.8 % board gap (-0.6 % at 32). These run
# at the board's scale unless --txn-scale is given explicitly.
BOARD_TXN_SCALE = 4000
_BOARD_SCALE_PROFILES = ("half_burst", "half_threads", "half_burst8")
_BOARD_SCALE_CELLS = (("every", r"^bank_interleave/col_major_interleaved_bl4$"),)


def _scale_jobs(jobs, txn_scale_arg: Optional[str], default_scale: str, user_cells: str):
    """Expand (name, profile, configs, families) into (name, profile, configs,
    families, cells regex, txn scale): board-scale profiles take
    BOARD_TXN_SCALE, board-scale cells run as their own job at it (and are
    removed from the profile job), the rest keep the default. An explicit
    --txn-scale overrides all of it."""
    def both(a, b):
        return f"^(?=.*(?:{a}))(?=.*(?:{b}))" if a and b else (a or b)
    out = []
    for (name, prof, cfgs, fams) in jobs:
        if txn_scale_arg is not None:
            out.append((name, prof, cfgs, fams, user_cells, txn_scale_arg))
            continue
        if prof in _BOARD_SCALE_PROFILES:
            out.append((name, prof, cfgs, fams, user_cells, str(BOARD_TXN_SCALE)))
            continue
        ovr = "|".join(f"(?:{c})" for (pr, c) in _BOARD_SCALE_CELLS if pr == prof)
        if not ovr:
            out.append((name, prof, cfgs, fams, user_cells, default_scale))
            continue
        out.append((name, prof, cfgs, fams, both(f"^(?!(?:{ovr}))", user_cells), default_scale))
        out.append((name + ".board", prof, cfgs, fams, both(ovr, user_cells), str(BOARD_TXN_SCALE)))
    return out


def _jobs(profiles, split: str, configs: Optional[List[str]],
          families: Optional[List[str]]) -> List[Tuple[str, str, str, str]]:
    """(job name, profile, CHAR_CONFIGS, CHAR_FAMILIES). Splitting only
    partitions the profile's own (config x family) grid; every cell keeps its
    name and its scenario parameters."""
    out = []
    for p in profiles:
        cfgs, fams = _profile_axes(p)
        if configs:
            cfgs = [c for c in cfgs if c in configs]
        if families:
            fams = [f for f in fams if f in families]
        if not cfgs or not fams:
            continue
        if split == "profile":
            out.append((p, p, ",".join(cfgs), ",".join(fams)))
        elif split == "config":
            out += [(f"{p}.{c}", p, c, ",".join(fams)) for c in cfgs]
        else:
            out += [(f"{p}.{c}.{f}", p, c, f) for c in cfgs for f in fams]
    return out


def _mark_busy(d: str) -> None:
    """The repo's advisory build marker, naming THIS (long-lived) process."""
    with open(os.path.join(d, SIM_BUSY_MARKER), "w") as fh:
        fh.write(f"session=pumice_char_perf\npid={os.getpid()}\nstarted={time.time():.0f}\n")


def _unmark_busy(d: str) -> None:
    try:
        os.remove(os.path.join(d, SIM_BUSY_MARKER))
    except OSError:
        pass


def _pytest(env: Dict[str, str], log: str) -> int:
    cmd = [sys.executable, "-m", "pytest", "-q", "-s", "-p", "no:randomly",
           "-p", "no:cacheprovider", f"{TEST_FILE}::test_pumice_char_perf"]
    with open(log, "w") as fh:
        return subprocess.call(cmd, cwd=TESTS, env=env, stdout=fh, stderr=subprocess.STDOUT)


def _tail_progress(path: str, pos: int) -> int:
    try:
        with open(path) as fh:
            fh.seek(pos)
            for line in fh:
                print("   " + line.rstrip(), flush=True)
            return fh.tell()
    except FileNotFoundError:
        return pos


# retirements, of a head not at age 0, of a head at age 0 with 2+ heads there;
# cycles with 1+ and 2+ heads at age 0; most heads at age 0 in a cycle
_AGE_COLS = ("ret", "ret_ooo", "ret_none0", "ret_tie", "cyc_any0", "cyc_multi0", "heads0_max",
             "ret_h2_0", "cyc_h2_0",
             # bank-queue depth (PERF_QDEPTH_*): deepest queue per direction, pushes
             # at or over the depth under test, and that depth
             "wq_depth_max", "rq_depth_max", "wq_over", "rq_over", "wq_thresh", "rq_thresh")


def _rows(dumps: Dict[str, str], cell_re: Optional[str]) -> List[dict]:
    rows = []
    rx = re.compile(cell_re) if cell_re else None
    for job, path in dumps.items():
        if not os.path.exists(path):
            continue
        d = json.load(open(path))
        for cell, c in d["cells"].items():
            if rx and not rx.search(cell):
                continue
            rows.append({"profile": d["profile"], "cell": cell,
                         "wr_mbs": c["wr_bw_mb_s"], "rd_mbs": c["rd_bw_mb_s"],
                         "union_mbs": round(c["wr_bw_mb_s"] + c["rd_bw_mb_s"], 1),
                         "mismatches": c["mismatched"], "ok": int(c["ok"]),
                         "wr_cycles": c["wr_cycles"], "rd_cycles": c["rd_cycles"],
                         "job": job,
                         # latency (exact mean / max, log2-bin p99 upper edge) and
                         # the writer's W backpressure share; 0 where a cell has none
                         "rd_lat_mean": c.get("rd_lat_mean", 0), "rd_lat_p99": c.get("rd_lat_p99", 0),
                         "rd_lat_max": c.get("rd_lat_max", 0),
                         "wr_lat_mean": c.get("wr_lat_mean", 0), "wr_lat_p99": c.get("wr_lat_p99", 0),
                         "wr_lat_max": c.get("wr_lat_max_x", 0),
                         "wr_bp_pct": (round(100.0 * c["wr_bp"] / c["wr_meter_total"], 2)
                                       if c.get("wr_meter_total") else 0.0),
                         # the store's pool-age counters over the cell (the PERF_AGE_*
                         # CSRs, memory-controllers MC-058); blank where the build has none
                         **{f"age_{k}": c.get("age", {}).get(k, "") for k in _AGE_COLS}})
    return rows


def _compare(rows: List[dict], ref_csv: str) -> None:
    ref = {(r["profile"], r["cell"]): r for r in csv.DictReader(open(ref_csv))}
    print(f"\n==== per-cell delta vs {ref_csv} (union MB/s) ====")
    for r in rows:
        o = ref.get((r["profile"], r["cell"]))
        if not o:
            continue
        a, b = float(o["union_mbs"]), float(r["union_mbs"])
        pct = (b - a) / a * 100 if a else 0.0
        print(f"{r['profile']:<13} {r['cell']:<44} {a:8.1f} -> {b:8.1f}  {pct:+6.2f}%")


def _seed_spread(by_seed, out, cols) -> None:
    """Every row of every seed with its seed, and the per-cell spread of the
    bandwidth and the mean read latency across the seeds."""
    with open(out, "w", newline="") as fh:
        w = csv.DictWriter(fh, fieldnames=["seed"] + cols)
        w.writeheader()
        for seed, rows in by_seed.items():
            w.writerows(dict(r, seed=seed) for r in rows)
    cells: Dict[tuple, dict] = {}
    for seed, rows in by_seed.items():
        for r in rows:
            cells.setdefault((r["profile"], r["cell"]), {})[seed] = r
    moved = []
    for key, per in cells.items():
        bw = [float(r["union_mbs"] or 0) for r in per.values()]
        lat = [float(r["rd_lat_mean"] or 0) for r in per.values()]
        if max(bw) - min(bw) >= 0.005 * max(max(bw), 1e-9) or max(lat) - min(lat) >= 1.0:
            moved.append((max(bw) - min(bw), key, min(bw), max(bw), min(lat), max(lat)))
    print(f"wrote {out}: {len(by_seed)} seeds x {len(cells)} cells; {len(moved)} cells move with "
          f"the seed (bandwidth by 0.5 % or more, or mean read latency by a cycle or more)")
    for _, key, b0, b1, l0, l1 in sorted(moved, reverse=True)[:20]:
        print(f"   {key[0]} {key[1]}: bandwidth {b0:.1f} .. {b1:.1f} MB/s, "
              f"mean read latency {l0:.1f} .. {l1:.1f} cycles")


def main() -> int:
    ap = argparse.ArgumentParser(description=__doc__.split("\n")[0])
    ap.add_argument("--profiles", default=",".join(DEFAULT_PROFILES),
                    help="comma list of RUN_PROFILES names (default: the 8 of round 15)")
    ap.add_argument("--configs", default="", help="comma list: only these configs")
    ap.add_argument("--families", default="", help="CHAR_FAMILIES (host's own narrowing)")
    ap.add_argument("--threads", default="", help="CHAR_THREADS (threads sweeps)")
    ap.add_argument("--cells", default="",
                    help="regex on '<config>/<scenario>': only matching cells run "
                         "(e.g. '_fid' = the fixed-id cells)")
    ap.add_argument("--split", choices=("family", "config", "profile"), default="family",
                    help="job granularity (one sim per profile/config/family by default); "
                         "speed only, the numbers are the same for any split")
    ap.add_argument("--ref-align", default="16",
                    help="GO lands this many cycles after the controller's REF ('off' = none)")
    ap.add_argument("--no-cell-reset", action="store_true",
                    help="carry controller state across cells like the UART proxy "
                         "(the numbers then depend on --split)")
    ap.add_argument("--jobs", type=int, default=0, help="parallel sims (0 = min(jobs, 3/4 of nproc))")
    ap.add_argument("--rtl-root", default=os.environ.get("PERF_RTL_ROOT", ""),
                    help="tree whose RTL is compiled (A/B); default REPO_ROOT")
    ap.add_argument("--tag", default="", help="CSV / build name suffix (default from the RTL root)")
    ap.add_argument("--out-dir", default=os.path.join(TESTS, "csv"))
    ap.add_argument("--txn-scale", default=None,
                    help="every job's run-length multiplier; default 32, with the "
                         "board-scale profiles / cells at BOARD_TXN_SCALE (4000)")
    ap.add_argument("--host-clks-per-bit", default="0.25",
                    help="host access spacing in UART clocks/bit (4 = the proxy's UART timing)")
    ap.add_argument("--compare", default="", help="a previous CSV of this script: print deltas")
    ap.add_argument("--seeds", default="0",
                    help="comma list of generator seeds (CHAR_SEED). 0 = the suite of record, "
                         "written to the usual CSV; seed N is written beside it as ..._sN.csv, "
                         "and with more than one seed a ..._seeds.csv holds every row with its "
                         "seed plus the per-cell spread")
    ap.add_argument("--status-s", type=float, default=30.0)
    ap.add_argument("--rm-build", action="store_true", help="delete the model when done")
    ap.add_argument("--dram-bl", default="4", choices=("4", "8"),
                    help="DDR2 burst length of the build (4 = the SKU; 8 = the MC-044 gate "
                         "geometry, one DRAM burst = 2 AXI beats)")
    ap.add_argument("--controller", default="pumice", choices=("pumice", "granite", "aplite"),
                    help="which char harness is the DUT (memory-controllers MC-045: granite "
                         "runs the same profiles and cells); names the model and the CSV")
    ap.add_argument("--agg-depth", default="0",
                    help="MC-044 aggregation CAM entries per direction (0 = not built, the SKU)")
    ap.add_argument("--rd-iss-pipe", default="0", choices=("0", "1"),
                    help="MC-048 registered read head-record lookup (0 = the c31 controller)")
    a = ap.parse_args()

    repo = _repo_root()
    rtl_root = os.path.abspath(a.rtl_root or repo)
    tag = a.tag or ("" if rtl_root == os.path.abspath(repo)
                    else "ab_" + hashlib.sha1(rtl_root.encode()).hexdigest()[:8])
    # a non-SKU elaboration is its own model: never reuse another's build dir
    geo = ((f"bl{a.dram_bl}" if a.dram_bl != "4" else "") + (f"agg{a.agg_depth}" if a.agg_depth != "0" else "")
           + ("rip" if a.rd_iss_pipe != "0" else ""))
    if geo and geo not in tag:
        tag = f"{tag}_{geo}" if tag else geo
    sfx = f"_{tag}" if tag else ""
    build = os.path.join(TESTS, "local_sim_build", f"{a.controller}_char_perf{sfx}")
    run_dir = os.path.join(TESTS, "local_sim_build", ("perf_run" if a.controller == "pumice" else f"{a.controller}_perf_run") + sfx)
    for d in (build, run_dir):
        owner = sim_build_is_busy(d)
        if owner:
            sys.exit(f"{d} is in use by a live run ({owner}); pick another --tag / PERF_TAG")
    shutil.rmtree(run_dir, ignore_errors=True)
    os.makedirs(run_dir)
    os.makedirs(build, exist_ok=True)
    for d in (build, run_dir):
        _mark_busy(d)
    os.makedirs(a.out_dir, exist_ok=True)
    progress = os.path.join(run_dir, "progress.txt")

    profiles = [p.strip() for p in a.profiles.split(",") if p.strip()]
    configs = [c.strip() for c in a.configs.split(",") if c.strip()] or None
    families = [f.strip() for f in a.families.split(",") if f.strip()] or None
    jobs = _scale_jobs(_jobs(profiles, a.split, configs, families), a.txn_scale, "32", a.cells)
    # CELLS narrows what RUNS (CHAR_CELLS, the host's own filter), not only the
    # CSV: a job none of whose cells match is not started at all
    n_cells = {j[0]: len(_job_cells(j[1], j[2], j[3], j[4], a.threads, int(j[5], 0)))
               for j in jobs}
    jobs = [j for j in jobs if n_cells[j[0]]]
    if not jobs:
        sys.exit("no jobs: the profile / config / family / cell filter selected nothing")
    print(f"==== {sum(n_cells[j[0]] for j in jobs)} cells to run", flush=True)
    # longest first: the every.* jobs (bank_interleave reads) set the makespan
    jobs.sort(key=lambda j: (j[1] != "every", j[2] != "bank_interleave",
                             j[3] != "col_major"))
    n_par = a.jobs or min(len(jobs), max(1, (os.cpu_count() or 2) * 3 // 4))

    base = dict(os.environ, PERF_SIM_BUILD=build, PERF_RTL_ROOT=rtl_root,
                PERF_TXN_SCALE=a.txn_scale or "32", PERF_HOST_CLKS_PER_BIT=a.host_clks_per_bit,
                PERF_PROGRESS=progress, TEST_LEVEL="FUNC",
                PERF_REF_ALIGN=a.ref_align, PERF_CELL_RESET="0" if a.no_cell_reset else "1",
                CHAR_THREADS=a.threads, CHAR_CELLS=a.cells,
                PERF_DRAM_BL=a.dram_bl, PERF_AGG_DEPTH=a.agg_depth,
                PERF_CONTROLLER=a.controller,
                PERF_RD_ISS_PIPE=a.rd_iss_pipe)
    t0 = time.monotonic()
    print(f"==== {a.controller} char perf: {len(jobs)} jobs, {n_par} parallel, RTL {rtl_root}", flush=True)
    print(f"==== [1/3] compiling the model -> {build}", flush=True)
    rc = _pytest(dict(base, PERF_BUILD_ONLY="1", PERF_JOB="build"), os.path.join(run_dir, "build.log"))
    if rc:
        print(f"BUILD FAILED (rc {rc}); see {run_dir}/build.log", flush=True)
        return 1
    print(f"     built in {time.monotonic() - t0:.0f}s", flush=True)

    seeds = [int(x, 0) for x in a.seeds.split(",") if x.strip()] or [0]
    any_bad = False
    by_seed = {}
    for seed in seeds:
        ssfx = f"_s{seed}" if seed else ""
        seed_dir = os.path.join(run_dir, f"s{seed}") if len(seeds) > 1 or seed else run_dir
        os.makedirs(seed_dir, exist_ok=True)
        if len(seeds) > 1 or seed:
            print(f"==== seed {seed} (CHAR_SEED)", flush=True)
        print(f"==== [2/3] running {len(jobs)} jobs", flush=True)
        dumps = {j[0]: os.path.join(seed_dir, f"{j[0]}.json") for j in jobs}
        results: Dict[str, int] = {}

        def run_job(job):
            name, prof, cfgs, fams, cells, scale = job
            env = dict(base, PERF_PREBUILT="1", PERF_JOB=name, PERF_PROFILE=prof, CHAR_SEED=str(seed),
                       CHAR_CONFIGS=cfgs, CHAR_FAMILIES=fams, PERF_DUMP=dumps[name],
                       CHAR_CELLS=cells, PERF_TXN_SCALE=scale)
            t = time.monotonic()
            rc = _pytest(env, os.path.join(seed_dir, f"{name}.log"))
            results[name] = rc
            print(f"   job {name}: {'PASS' if rc == 0 else f'FAIL rc={rc}'} "
                  f"in {time.monotonic() - t:.0f}s", flush=True)

        pos = 0
        with ThreadPoolExecutor(max_workers=n_par) as ex:
            futs = [ex.submit(run_job, j) for j in jobs]
            last = 0.0
            while not all(f.done() for f in futs):
                time.sleep(2)
                pos = _tail_progress(progress, pos)
                if time.monotonic() - last >= a.status_s:
                    last = time.monotonic()
                    print(f"   ... {len(results)}/{len(jobs)} jobs done, "
                          f"+{time.monotonic() - t0:.0f}s", flush=True)
            for f in futs:
                f.result()
        _tail_progress(progress, pos)

        print("==== [3/3] merging", flush=True)
        rows = _rows(dumps, a.cells or None)
        out = os.path.join(a.out_dir, f"{a.controller}_char_perf{sfx}{ssfx}.csv")
        cols = ["profile", "cell", "wr_mbs", "rd_mbs", "union_mbs", "mismatches", "ok",
                "wr_cycles", "rd_cycles", "job", "rd_lat_mean", "rd_lat_p99", "rd_lat_max",
                "wr_lat_mean", "wr_lat_p99", "wr_lat_max", "wr_bp_pct"] + [f"age_{k}" for k in _AGE_COLS]
        with open(out, "w", newline="") as fh:
            w = csv.DictWriter(fh, fieldnames=cols)
            w.writeheader()
            w.writerows(rows)
        failed = sorted(j for j, rc in results.items() if rc)
        bad = [r for r in rows if r["mismatches"] or not r["ok"]]
        print(f"wrote {out}: {len(rows)} cells, {len(failed)} failed jobs, "
              f"{len(bad)} cells with mismatches / incomplete, total {time.monotonic() - t0:.0f}s")
        for j in failed:
            print(f"   FAILED job {j}: {seed_dir}/{j}.log")
        for r in bad:
            print(f"   BAD cell {r['profile']} {r['cell']}: mismatches {r['mismatches']} ok {r['ok']}")
        if a.compare:
            _compare(rows, a.compare)
        any_bad = any_bad or bool(failed or bad)
        by_seed[seed] = rows
    if len(seeds) > 1:
        _seed_spread(by_seed, os.path.join(a.out_dir, f"{a.controller}_char_perf{sfx}_seeds.csv"), cols)
    for d in (build, run_dir):
        _unmark_busy(d)
    if a.rm_build:
        shutil.rmtree(build, ignore_errors=True)
    return 1 if any_bad else 0


if __name__ == "__main__":
    sys.exit(main())
