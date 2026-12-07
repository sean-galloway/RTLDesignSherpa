#!/usr/bin/env python3
# SPDX-License-Identifier: MIT
# SPDX-FileCopyrightText: 2026 sean galloway
"""gabbro's char profiles on scoria (Genesys 2): level, smoke, characterize.

    python3 scoria_char_profiles.py --port /dev/ttyUSBn --level
    python3 scoria_char_profiles.py --port /dev/ttyUSBn --smoke --rows 8
    python3 scoria_char_profiles.py --port /dev/ttyUSBn --profile granite \\
        --txn-scale 4000 [--tag sku100] [--csv PATH]

THE SAME PROGRAM AS GABBRO'S AND LITEDRAM'S: gabbro_char_profiles.bring_up /
run_profiles (imported unmodified, which run pumice_char.run_profile /
run_matrix / ControllerConfig unmodified) against ScoriaCharDriver
(scoria_g2.py: GabbroCharDriver with the controller on scoria's regmap and
ID 0xD4). scoria_csr carries every register gabbro's host touches under
gabbro's names, so each of gabbro's configs is programmed by name on scoria:

  config           ADDR_MAP.bank_lsb   REFRESH_TUNING.page_policy_or
                   PAGE_POLICY_CFG.policy_mode / PAGE_TIMEOUT_CFG.tr_init
  defaults         the RDL resets of EACH controller (page_reset): scoria
                   10 / 0 / mode 3 / tr 2, gabbro 10 / 0 / mode 4 / tr 2
  close_page       ROW_MAJOR (10), CLOSE, mode 0, tr 0
  open_page        ROW_MAJOR (10), OPEN,  mode 0, tr 0
  bank_interleave  BANK_INTERLEAVE (3), CLOSE, mode 0, tr 0
  every config     SCHED_POLICY order_mode 0 + axis-1 fields 0, dual_issue 1
                   (the row lane; GABBRO_DUAL_ISSUE), fast_rd_release 1;
                   SCHED_WR_WM 2 / 1; REF_CTRL postpone / pullin 0; the DDR3
                   JEDEC timings derived for BUILD_CLK_HZ; the k7ddrphy
                   alignment and DFI_PHASE.row_phase 0.

What has no scoria meaning, and what happens instead:

  * set_dir_mode(read_priority=False, 512, 128) -- granite / gabbro's
    SCHED_POLICY.dir_mode + SCHED_DIR_RP (the BANK_PICK direction register).
    scoria_csr has neither: the call is a no-op (pumice_device.set_dir_mode,
    as on pumice). scoria's direction policy is the FR-FCFS core's own,
    SCHED_KNOBS.fr_rd_prio (reset 1) with SCHED_FR_DIR wr_starve 512 /
    wr_burst 128 / dir_idle 32, left at reset. So gabbro runs every config
    with the SYMMETRIC direction register (dir_mode 0, its reset) and scoria
    with FR-FCFS read priority (its reset): each controller's power-on
    direction policy, not the same mode.
  * SCHED_POLICY.fast_rd_release: scoria has the field (reset 1); gabbro has
    none (ties it on in RTL). Written 1 on scoria, skipped on gabbro.
  * order_mode / prio_sub / row_sel / col_sel / access_pref / qos_en /
    age_thresh: written 0 (build default) on both; the FR-FCFS core reads
    order_mode 0 as FR-FCFS, which is what it is.
  * SCHED_KNOBS / SCHED_FR_DIR / SCHED_FAIR_CFG / CTRL.restart_quiesce_en
    (scoria TASK-012): no pumice_char preset names them; never written, so
    every cell runs scoria's RDL resets (MC-037 streak cap 16 with ID
    fairness on). --knob REG.field=value writes one before every profile for
    an A/B; a run that uses it says so in the log and must carry its own tag.

The PHY: k7ddrphy leveling is per bitstream clock and per programming (the
PHY's knobs survive the harness soft reset but not a reprogram). --level runs
gabbro's K7Leveling on ScoriaCharDriver and writes
results/k7_leveling_<MHz>mhz.json; the profile and smoke runs apply it first.

Output: one CSV per profile with granite's / gabbro's columns, default
results/csv/char_scoria_<tag>_<profile>_<date>.csv.

--smoke runs gabbro_char.smoke() at address 0 and, with --rows N, at N start
addresses spread over the whole 1 GiB plus one ending at its last byte.
"""
from __future__ import annotations

import argparse
import datetime
import json
import os
import sys
from dataclasses import asdict
from typing import Dict, List, Optional, Sequence, Tuple

_HERE = os.path.dirname(os.path.abspath(__file__))
if _HERE not in sys.path:
    sys.path.insert(0, _HERE)

from scoria_g2 import ScoriaCharDriver  # noqa: E402  (sets gabbro's host path)
from gabbro_char import result_dict, smoke  # noqa: E402  (gabbro's, unmodified)
from gabbro_char_profiles import (  # noqa: E402  (gabbro's, unmodified)
    GRANITE_PROFILES, _all_clean, bring_up, pc, run_profiles)
from gabbro_leveling import K7Leveling, apply_result, load_result  # noqa: E402
from host_level import default_cdlys, low_latency  # noqa: E402

AREA = os.path.dirname(_HERE)
RESULTS = os.path.join(AREA, "results")
DEVICE_BYTES = 1 << 30       # 2 x MT41J256M16 on a 32-bit bus


def level_json_path(clk_hz: int) -> str:
    return os.path.join(RESULTS, f"k7_leveling_{round(clk_hz / 1e6)}mhz.json")


def parse_knobs(items: Sequence[str]) -> List[Tuple[str, str, int]]:
    out = []
    for kv in items:
        lhs, v = kv.split("=", 1)
        reg, fld = lhs.split(".", 1)
        out.append((reg.strip(), fld.strip(), int(v, 0)))
    return out


def apply_knobs(drv: ScoriaCharDriver, knobs: Sequence[Tuple[str, str, int]]) -> None:
    """Write scoria-only CSR fields by name (an explicit A/B, never a default)."""
    for reg, fld, v in knobs:
        drv.ctrl._wr(reg, **{fld: v})
        rb = drv.ctrl.regs.field(reg, fld)
        if rb != v:
            raise RuntimeError(f"{reg}.{fld} readback {rb} != {v}")
        print(f"[knob] {reg}.{fld} = {v}", flush=True)


def level(drv: ScoriaCharDriver, cdlys: Optional[Sequence[int]], out: Optional[str]) -> int:
    """gabbro's host_level.py loop, on scoria."""
    cdlys = list(cdlys or default_cdlys(drv.clk_hz()))
    print(f"[level] {drv.clk_hz() / 1e6:.2f} MHz build, cdly order {cdlys}", flush=True)
    res = None
    for cdly in cdlys:
        print(f"===== cdly {cdly} =====", flush=True)
        lv = K7Leveling(drv, cdly=cdly, csv_dir=os.path.join(RESULTS, "csv"),
                        log=lambda m: print(m, flush=True))
        try:
            res = lv.run()
        except RuntimeError as e:
            print(f"[level] cdly {cdly}: {e}", flush=True)
            continue
        if res.ok:
            break
    if res is None:
        print("no leveling attempt completed")
        return 1
    path = out or level_json_path(drv.clk_hz())
    os.makedirs(os.path.dirname(path), exist_ok=True)
    res.save(path)
    print(json.dumps(asdict(res), indent=2, default=str))
    print(f"{'PASS' if res.ok else 'FAIL'} -> {path}")
    return 0 if res.ok else 1


def smoke_rows(drv: ScoriaCharDriver, rows: int, rows_txns: int, burst_len: int) -> bool:
    beat = drv.axi_beat_bytes()
    span = rows_txns * burst_len * beat
    runs = [("smoke", smoke(drv, txns=16, burst_len=burst_len))]
    bases = []
    for i in range(rows):
        # odd multiples of DEVICE/2N: spread out, never row-aligned twins
        base = ((2 * i + 1) * DEVICE_BYTES // (2 * rows)) & ~0xFFF
        bases.append(min(base, DEVICE_BYTES - span))
    if rows:
        bases.append(DEVICE_BYTES - span)          # ends at the last byte of 1 GiB
    for i, base in enumerate(bases):
        runs.append(("rows", smoke(drv, txns=rows_txns, burst_len=burst_len,
                                   start_addr=base, seed=0x5EED0000 + i)))
    out = [{"run": k, "start_addr": hex(b), **result_dict(r)}
           for (k, r), b in zip(runs, [0] + bases)]
    print(json.dumps(out, default=str, indent=2))
    ok = all(r.passed for _, r in runs)
    print(f"{'PASS' if ok else 'FAIL'}: " + ", ".join(
        f"{k}@{b:#x} {r.beats - r.beats_mismatched}/{r.beats} beats ok errors {r.errors}"
        for (k, r), b in zip(runs, [0] + bases)))
    return ok


def main(argv: Optional[Sequence[str]] = None) -> int:
    ap = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    ap.add_argument("--port", required=True)
    ap.add_argument("--baud", type=int, default=115200)
    ap.add_argument("--level", action="store_true", help="level the k7ddrphy and save it")
    ap.add_argument("--cdly", type=int, nargs="+", default=None)
    ap.add_argument("--smoke", action="store_true", help="the data smoke only")
    ap.add_argument("--rows", type=int, default=0)
    ap.add_argument("--rows-txns", type=int, default=512)
    ap.add_argument("--burst-len", type=int, default=4)
    ap.add_argument("--level-json", default=None,
                    help="leveling result to apply first (default "
                         "results/k7_leveling_<MHz>mhz.json; '' = none)")
    ap.add_argument("--profile", action="append", default=None,
                    help=f"pumice_char RUN_PROFILES name(s); 'granite' = "
                         f"{','.join(GRANITE_PROFILES)}. Default every")
    ap.add_argument("--txn-scale", type=int, default=4000,
                    help="workload multiplier (gabbro's 2026-12-04 board run: 4000)")
    ap.add_argument("--csv", default=None,
                    help="CSV path with {profile}; default "
                         "results/csv/char_scoria_<tag>_{profile}_<date>.csv")
    ap.add_argument("--tag", default=None, help="CSV tag (default sku<MHz>)")
    ap.add_argument("--knob", action="append", default=[],
                    help="REG.field=value, a scoria-only CSR written after bring-up "
                         "(A/B only; give the run its own --tag)")
    ap.add_argument("--base", type=lambda x: int(x, 0), default=0)
    args = ap.parse_args(argv)

    profiles: List[str] = []
    for p in args.profile or ["every"]:
        for name in filter(None, (x.strip() for x in p.split(","))):
            profiles.extend(GRANITE_PROFILES if name == "granite" else [name])
    unknown = [p for p in profiles if p not in pc.RUN_PROFILES]
    if unknown:
        ap.error(f"unknown profile(s) {unknown}")
    knobs = parse_knobs(args.knob)

    def _progress(name: str, i: int, n: int) -> None:
        print(f"[char {i}/{n}] {name}", file=sys.stderr, flush=True)

    with ScoriaCharDriver(port=args.port, baudrate=args.baud) as drv:
        low_latency(drv)
        if args.level:
            return level(drv, args.cdly, args.level_json or None)
        lj = args.level_json
        if lj is None:
            lj = level_json_path(drv.clk_hz())
        if args.smoke:
            if lj:
                print(f"[level] applied {lj}: {apply_result(drv, load_result(lj))}")
            return 0 if smoke_rows(drv, args.rows, args.rows_txns, args.burst_len) else 1
        bring_up(drv, level_json=lj or None)
        if knobs:
            apply_knobs(drv, knobs)
        tag = args.tag or f"sku{round(drv.clk_hz() / 1e6)}"
        if knobs and args.tag is None:
            ap.error("--knob runs need their own --tag")
        template = args.csv or os.path.join(
            RESULTS, "csv",
            f"char_scoria_{tag}_{{profile}}_{datetime.date.today().isoformat()}.csv")
        results = run_profiles(drv, profiles, txn_scale=args.txn_scale,
                               csv_template=template, base_addr=args.base,
                               progress=_progress)
    ok = _all_clean(results)
    print("ALL CELLS CLEAN" if ok else "INTEGRITY / COMPLETION FAILURE")
    return 0 if ok else 1


if __name__ == "__main__":
    sys.exit(main())
