#!/usr/bin/env python3
# SPDX-License-Identifier: MIT
# SPDX-FileCopyrightText: 2024-2026 sean galloway
"""granite's board characterization profiles, run on gabbro (Genesys 2).

    python3 gabbro_char_profiles.py --port /dev/ttyUSBn --profile every \\
        --txn-scale 4000 [--profile windows ...] [--csv PATH] [--tag sku100]

THE SAME PROGRAM AS GRANITE'S. Every profile is pumice_char.RUN_PROFILES[name]
executed by pumice_char's run_matrix -- the code granite's
`pumice_master.py --char --char-profile <p> --char-scale 4000` runs, imported
unmodified -- against GabbroCharDriver, whose harness_csr / chargen_regs
methods ARE DDR2CharDriver's (borrowed by reference). The two harnesses carry
the same shared blocks with the same names, so the engine programs, the
timer windows and the bus meters are comparable cell for cell.

pumice_char is written for the 64-bit DDR2 port; the gabbro side adapts,
without touching it:

  * `gabbro_run_profile` resolves a profile exactly as pumice_char.run_profile
    does (CHAR_CONFIGS / CHAR_FAMILIES / CHAR_THREADS / CHAR_SC_OVER included)
    and adds one scenario override, from the beat the bitstream was built
    with (BUILD_DATA_CFG.axi_data_width; 32 B on the 256-bit board build):
    AxSIZE of the full beat, so every scenario moves whole beats at granite's
    burst lengths (bl 4 / 8 / 16). On the 256-bit build one beat is one DFI
    word is one BL8 burst on the 32-bit DQ -- granite's shape, where one
    8-byte beat is one DFI word. The half-burst families move 16-byte halves
    of the 32-byte BL8 burst: one narrow (AxSIZE 4) beat each on the 256-bit
    port (the board build carries mc_axi4_narrow_pack, NARROW_EN = 1), one
    full beat on a 128-bit build. The window families are the exception:
    their program builder (perf_mixed_family) fixes the 8-byte beat, so they
    run at burst_len 8 x (beat / 8) in 8-byte beats, which the driver issues
    as the same bytes in 8 full beats (the CSV's burst_len column reads 32 on
    the 256-bit build for those three cells; the scenario names stay
    granite's `_bl8`).
  * the Geometry passed in is gabbro's (8 banks, row 15, col 10, 4-byte
    device word). Its beat_bytes is set to the 32-byte DRAM burst: pumice_char
    reads that field in one place only, half_burst_family's "one DRAM burst
    per AXI beat" check.
  * the DDR2 PHY tuple and DDR2 JEDEC calls are translated by the driver to
    the k7ddrphy alignment and the DDR3 timings derived from BUILD_CLK_HZ.

One entry point for both targets: `bring_up()` + `run_profiles()` are what
this CLI runs over the board UART and what dv/tests/test_gabbro_char_profiles
runs over the cocotb UART at txn_scale 1 (the only difference, as for the
UART divisor).

Output: one CSV per profile with granite's columns (pumice_char.write_csv),
default results/csv/char_gabbro_<tag>_<profile>_<date>.csv -- the naming
compare_gabbro_granite.py reads.

PERF_* counters (a bitstream built with GABBRO_PERF_CNT = 1; the board build's
default): every timed phase of every cell is a counter window -- snapped and
discarded where pumice_char clears the harness timer, snapped and read where it
reads the timer back (GabbroCharDriver.timer_clear / timer, gabbro_perf). Each
window prints as a `[perf]` line beside the phase's MB/s and lands in a
companion CSV, <profile CSV>_perf.csv: the raw counters plus row-hit / empty /
conflict %, mean AR-to-first-R latency, mean read-queue depth and the command
mix. The profile CSV itself keeps granite's columns exactly. A bitstream
without the counters skips all of it.

Bring-up before the first profile: the saved k7ddrphy leveling is applied
(host_level.py's results/k7_leveling.json; refused if it was levelled at
another clock), the controller is soft-reset and initialised, the DDR3 init
waits / tZQCS are re-derived for BUILD_CLK_HZ (init re-run if any changed),
the alignment is programmed and checked.
"""
from __future__ import annotations

import argparse
import csv as _csv
import datetime
import os
import sys
from typing import Callable, Dict, List, Optional, Sequence

_HERE = os.path.dirname(os.path.abspath(__file__))
if _HERE not in sys.path:
    sys.path.insert(0, _HERE)

from gabbro_char import GabbroCharDriver  # noqa: E402  (sets the scoria / DDR2 host paths)
from gabbro_device import _REPO, Gabbro  # noqa: E402
import gabbro_perf as gp  # noqa: E402

_DDR2_HOST = os.path.join(
    _REPO, "projects/fpga-systems/NexysA7/mem-ctrl-ip-ddr2/build-perf/host")
if _DDR2_HOST not in sys.path:
    sys.path.insert(0, _DDR2_HOST)
import pumice_char as pc  # noqa: E402  (granite's profiles, run unchanged)
import half_burst_family as hbf  # noqa: E402  (pumice_char's, unmodified)

AREA = os.path.dirname(_HERE)
RESULTS = os.path.join(AREA, "results")
DEFAULT_LEVEL_JSON = os.path.join(RESULTS, "k7_leveling.json")

#: granite's eight board profiles (compare_three_way_2026-12-18.md).
GRANITE_PROFILES = ("every", "windows", "half_threads", "half_burst",
                    "half_burst8", "half_gap", "concurrent", "multigen")


def gabbro_geometry(drv: GabbroCharDriver) -> "pc.Geometry":
    """pumice_char's Geometry for the bitstream on the other end (see the
    module doc for why beat_bytes is the DRAM burst)."""
    g = drv.geometry_fields()
    return pc.Geometry(col_width=g["col_width"], bank_width=g["bank_width"],
                       row_width=g["row_width"], byte_offset=g["byte_offset"],
                       beat_bytes=g["dram_burst_bytes"])


def gabbro_sc_over(profile: str, sc_over: Dict[str, int],
                   axi_beat_bytes: int = 32,
                   dram_burst_bytes: int = 32) -> Dict[str, int]:
    """The scenario overrides that put a granite profile on gabbro's port
    (module doc): AxSIZE of the full beat; for the half-burst families AxSIZE
    of half a DRAM burst; for the window families (built on 8-byte beats) the
    burst length in 8-byte beats that is 8 full beats."""
    if axi_beat_bytes < 8 or axi_beat_bytes & (axi_beat_bytes - 1):
        raise ValueError(f"AXI beat {axi_beat_bytes} B is not a power of two >= 8")
    fams = pc.RUN_PROFILES[profile]["families"]
    out = dict(sc_over)
    if fams and all(f in pc.WINDOW_FAMILIES for f in fams):
        # basic level: bl8 at the full beat
        out["burst_len"] = int(out.get("burst_len", 8)) * (axi_beat_bytes // 8)
        return out
    if fams and any(f in pc.WINDOW_FAMILIES for f in fams):
        raise ValueError(f"{profile}: window and stride families in one profile")
    is_half = [hbf.is_half_family(f) for f in fams] if fams else [False]
    if any(is_half) and not all(is_half):
        raise ValueError(f"{profile}: half-burst and full-beat families in one profile")
    if all(is_half):
        half = dram_burst_bytes // 2
        if half > axi_beat_bytes:
            raise ValueError(f"{profile}: half a {dram_burst_bytes}-byte DRAM burst "
                             f"({half} B) is wider than the {axi_beat_bytes}-byte port")
        out.setdefault("axi_size", half.bit_length() - 1)
        return out
    out.setdefault("axi_size", axi_beat_bytes.bit_length() - 1)
    return out


def gabbro_run_profile(drv: GabbroCharDriver, profile: str, *, txn_scale: int = 1,
                       base_addr: int = 0x0, timeout_s: float = 20.0,
                       geom: "Optional[pc.Geometry]" = None,
                       progress: Optional[Callable[[str, int, int], None]] = None
                       ) -> List["pc.CharRecord"]:
    """pumice_char.run_profile for gabbro: the same resolution of the profile
    and of its CHAR_* environment, plus gabbro_sc_over, then run_matrix."""
    if profile not in pc.RUN_PROFILES:
        raise ValueError(f"unknown run profile {profile!r}; available: {sorted(pc.RUN_PROFILES)}")
    p = pc.RUN_PROFILES[profile]
    configs, families, sc_sweep = p["configs"], p["families"], p.get("sc_sweep")
    if os.environ.get("CHAR_CONFIGS"):
        configs = [c.strip() for c in os.environ["CHAR_CONFIGS"].split(",") if c.strip()]
    if os.environ.get("CHAR_FAMILIES") and families is not None:
        families = tuple(f for f in families if f in os.environ["CHAR_FAMILIES"].split(","))
    if os.environ.get("CHAR_THREADS") and sc_sweep and "threads" in sc_sweep:
        want = tuple(int(t) for t in os.environ["CHAR_THREADS"].split(","))
        sc_sweep = dict(sc_sweep, threads=tuple(t for t in sc_sweep["threads"] if t in want))
    sc_over = dict(p.get("sc_over") or {})
    for kv in filter(None, os.environ.get("CHAR_SC_OVER", "").split(",")):
        k, v = kv.split("=", 1)
        sc_over[k.strip()] = int(v, 0)
    g = drv.geometry_fields()
    sc_over = gabbro_sc_over(profile, sc_over, g["axi_beat_bytes"], g["dram_burst_bytes"])
    return pc.run_matrix(drv, configs=configs, level=p["level"], families=families,
                         txn_scale=txn_scale, base_addr=base_addr, timeout_s=timeout_s,
                         geom=geom or gabbro_geometry(drv), progress=progress,
                         concurrent=p.get("concurrent"), gen_mix=p.get("gen_mix"),
                         sc_over=sc_over, do_leveling=False, sc_sweep=sc_sweep,
                         # granite's id axis (the `_fid` twins of the half-burst
                         # cells) and its CHAR_CELLS filter: gabbro runs every
                         # pattern granite runs (the Micro Architect, 2026-12-29)
                         id_axis=bool(p.get("id_axis", False)),
                         cell_filter=(os.environ.get("CHAR_CELLS") or None),
                         same_bank_rows=p.get("same_bank_rows", 8), n_hot=p.get("n_hot"),
                         bank_spread=p.get("bank_spread", 1),
                         cold_blen=p.get("cold_blen", 2))


def bring_up(drv: GabbroCharDriver, *, level_json: Optional[str] = None,
             init_timings: bool = True,
             log: Callable[[str], None] = print) -> Dict[str, object]:
    """Identity, leveling (board only), reset + init, the clock-derived DDR3
    init waits, the k7ddrphy alignment, the generator array. Returns what it
    found, for the log."""
    info: Dict[str, object] = {}
    if level_json:
        from gabbro_leveling import apply_result, load_result
        info["leveling"] = str(apply_result(drv, load_result(level_json)))
        log(f"[level] applied {level_json}")
    drv.check_build_id()
    drv.soft_reset()
    info["ident"] = drv.ctrl.check_identity()
    info["init_polls"] = drv.wait_init()
    info["clk_hz"] = drv.clk_hz()
    if init_timings:
        info["init_timings_changed"] = drv.program_init_timings()
        log(f"[init] DDR3 waits for {info['clk_hz'] / 1e6:.2f} MHz; changed "
            f"{info['init_timings_changed'] or 'none (the RDL resets are this clock)'}")
    a = drv.board_alignment()
    info["alignment"] = drv.program_alignment(a)
    info["mode_decode"] = drv.ctrl.check_mode_decode(a)
    info["gen_config"] = drv.sync_gen_config()
    info["geometry"] = drv.geometry_fields()
    log(f"[align] {Gabbro.describe(a)}")
    log(f"[build] {drv.describe_build()}; generators {info['gen_config']}; "
        f"geometry {info['geometry']}")
    return info


def csv_path(template: str, profile: str) -> str:
    return template.format(profile=profile)


def perf_csv_path(path: str) -> str:
    """The PERF_* companion of a profile CSV: <name>_perf.csv beside it (the
    profile CSV keeps granite's columns exactly)."""
    root, ext = os.path.splitext(path)
    return f"{root}_perf{ext or '.csv'}"


def attach_perf(recs: List["pc.CharRecord"],
                windows: Dict[int, List["gp.PerfWindow"]], first_cell: int
                ) -> List[Dict[str, object]]:
    """One row per (cell, timed phase): the cell's MB/s beside the PERF_*
    window that phase ran in. run_matrix calls progress once per cell, in
    record order, so record k is cell first_cell + k."""
    rows = []
    for k, r in enumerate(recs):
        for w in windows.get(first_cell + k, []):
            bw = {"wr": r.wr_bw_mb_s, "rd": r.rd_bw_mb_s}.get(w.phase)
            # the phase's timed engine span: the queue depth's denominator
            span = {"wr": r.wr_cycles, "rd": r.rd_cycles}.get(w.phase, r.rd_cycles)
            w.derived = gp.derived(w.counters, span)
            rows.append({"config": r.config, "scenario": r.scenario.name,
                         "phase": w.phase, "burst_len": r.scenario.burst_len,
                         "txn_count": r.scenario.txn_count,
                         "bytes_moved": r.bytes_moved,
                         "wr_bw_mb_s": f"{r.wr_bw_mb_s:.2f}",
                         "rd_bw_mb_s": f"{r.rd_bw_mb_s:.2f}",
                         "phase_bw_mb_s": "" if bw is None else f"{bw:.2f}",
                         **w.counters,
                         "engine_span_cyc": span,
                         **{k2: ("" if v is None else f"{v:.3f}")
                            for k2, v in w.derived.items()}})
    return rows


def write_perf_csv(rows: List[Dict[str, object]], path: str) -> None:
    cols = ["config", "scenario", "phase", "burst_len", "txn_count", "bytes_moved",
            "wr_bw_mb_s", "rd_bw_mb_s", "phase_bw_mb_s", "engine_span_cyc",
            *gp.RAW_COLS, *gp.DERIVED_COLS, *gp.AGE_COLS]
    os.makedirs(os.path.dirname(os.path.abspath(path)), exist_ok=True)
    with open(path, "w", newline="") as fh:
        w = _csv.DictWriter(fh, fieldnames=cols)
        w.writeheader()
        w.writerows(rows)


def run_profiles(drv: GabbroCharDriver, profiles: Sequence[str], *,
                 txn_scale: int = 1, csv_template: Optional[str] = None,
                 base_addr: int = 0x0, timeout_s: float = 20.0,
                 progress: Optional[Callable[[str, int, int], None]] = None,
                 report: bool = True) -> Dict[str, List["pc.CharRecord"]]:
    """gabbro_run_profile for each profile on this bitstream's geometry;
    a CSV per profile when `csv_template` (with "{profile}") is given."""
    geom = gabbro_geometry(drv)
    out: Dict[str, List[pc.CharRecord]] = {}
    drv.perf_rows = {}

    # every cell's PERF_* windows: the progress callback numbers the cells
    def _progress(name: str, i: int, n: int) -> None:
        drv.perf.cell = _cell[0] = _cell[0] + 1
        if progress:
            progress(name, i, n)
    _cell = [drv.perf.cell]

    for prof in profiles:
        first = _cell[0] + 1
        recs = gabbro_run_profile(drv, prof, txn_scale=txn_scale, base_addr=base_addr,
                                  timeout_s=timeout_s, geom=geom, progress=_progress)
        out[prof] = recs
        drv.perf_rows[prof] = attach_perf(recs, drv.perf.by_cell(), first)
        for row in drv.perf_rows[prof] if report else ():
            w = gp.PerfWindow(0, str(row["phase"]),
                              {k: int(row[k]) for k in gp.RAW_COLS})
            w.derived = gp.derived(w.counters, int(row["engine_span_cyc"]))
            print(f"[perf] {row['config']}/{row['scenario']} "
                  f"{row['phase_bw_mb_s'] or '-'} MB/s  {gp.describe(w)}", flush=True)
        untimed = [r.scenario.name for r in recs if r.wr_cycles <= 0 or r.rd_cycles <= 0]
        if untimed:
            # A bitstream built before gabbro_char_harness carried the
            # characterization timer reads every window as 0 cycles; its
            # MB/s would be 0 (or, divided by the meters, UART-biased).
            raise RuntimeError(
                f"{prof}: harness timer windows are 0 for {untimed[:4]}... -- this "
                f"bitstream has no characterization timer (gabbro_char_harness "
                f"before 2026-12-03 evening); rebuild it, the numbers are not "
                f"comparable with granite's")
        if report:
            pc.print_report(recs)
        if csv_template:
            path = csv_path(csv_template, prof)
            os.makedirs(os.path.dirname(os.path.abspath(path)), exist_ok=True)
            pc.write_csv(recs, path)
            print(f"[csv] {prof}: {len(recs)} records -> {path}", flush=True)
            if drv.perf_rows[prof]:
                ppath = perf_csv_path(path)
                write_perf_csv(drv.perf_rows[prof], ppath)
                print(f"[csv] {prof}: {len(drv.perf_rows[prof])} PERF windows -> "
                      f"{ppath}", flush=True)
    return out


def _all_clean(results: Dict[str, List["pc.CharRecord"]]) -> bool:
    return all(r.ok and r.mismatched == 0 for recs in results.values() for r in recs)


def main(argv: Optional[Sequence[str]] = None) -> int:
    ap = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    ap.add_argument("--port", required=True)
    ap.add_argument("--baud", type=int, default=115200)
    ap.add_argument("--profile", action="append", default=None,
                    help=f"a pumice_char RUN_PROFILES name; repeat or comma-separate. "
                         f"'granite' = granite's eight: {','.join(GRANITE_PROFILES)}. "
                         f"Default every")
    ap.add_argument("--txn-scale", type=int, default=4000,
                    help="workload multiplier (granite's board passes: 4000)")
    ap.add_argument("--csv", default=None,
                    help="CSV path; must contain {profile} when several profiles run. "
                         "Default results/csv/char_gabbro_<tag>_{profile}_<date>.csv")
    ap.add_argument("--tag", default=None,
                    help="bitstream tag in the default CSV name (default sku<MHz>)")
    ap.add_argument("--level-json", default=DEFAULT_LEVEL_JSON,
                    help="host_level.py result to apply first ('' = none)")
    ap.add_argument("--no-init-timings", action="store_true",
                    help="keep the CSR-reset DDR3 init waits (no clock re-derivation)")
    ap.add_argument("--base", type=lambda x: int(x, 0), default=0)
    args = ap.parse_args(argv)

    profiles: List[str] = []
    for p in args.profile or ["every"]:
        for name in filter(None, (x.strip() for x in p.split(","))):
            profiles.extend(GRANITE_PROFILES if name == "granite" else [name])
    unknown = [p for p in profiles if p not in pc.RUN_PROFILES]
    if unknown:
        ap.error(f"unknown profile(s) {unknown}; have {sorted(pc.RUN_PROFILES)}")
    if args.csv and len(profiles) > 1 and "{profile}" not in args.csv:
        ap.error("--csv must contain {profile} when several profiles run")

    def _progress(name: str, i: int, n: int) -> None:
        print(f"[char {i}/{n}] {name}", file=sys.stderr, flush=True)

    with GabbroCharDriver(port=args.port, baudrate=args.baud) as drv:
        from host_level import low_latency
        low_latency(drv)
        bring_up(drv, level_json=args.level_json or None,
                 init_timings=not args.no_init_timings)
        tag = args.tag or f"sku{round(drv.clk_hz() / 1e6)}"
        template = args.csv or os.path.join(
            RESULTS, "csv",
            f"char_gabbro_{tag}_{{profile}}_{datetime.date.today().isoformat()}.csv")
        results = run_profiles(drv, profiles, txn_scale=args.txn_scale,
                               csv_template=template, base_addr=args.base,
                               progress=_progress)
    ok = _all_clean(results)
    print("ALL CELLS CLEAN" if ok else "INTEGRITY / COMPLETION FAILURE")
    return 0 if ok else 1


if __name__ == "__main__":
    sys.exit(main())
