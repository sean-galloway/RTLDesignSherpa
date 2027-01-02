#!/usr/bin/env python3
"""Merge per-test coverage into a component report.

Replaces the (syntactically broken) inline `python -c` in the dv/tests Makefile
`coverage-report` target. Run from a component's `dv/tests` directory; it
auto-discovers every `<level>/coverage_data/per_test/*_summary.json` (protocol /
functional coverage) and every `<level>/local_sim_build/**/coverage.dat`
(Verilator line coverage), and writes markdown + json into an output dir.

Usage:
    python3 merge_testlevel_coverage.py [OUT_DIR=coverage_reports] [COMPONENT_NAME]
"""
import glob
import json
import os
import re
import subprocess
import sys
import tempfile
from collections import Counter
from datetime import datetime


def merge_protocol():
    merged = {'test_count': 0, 'tests': [], 'groups': {}}
    tp = tl = 0.0
    # Recursive so this works at a leaf area (coverage_data/... directly) AND at
    # a dispatcher level (fub/coverage_data/..., etc.). Level = the dir just
    # above coverage_data, or '.' when the area IS the cwd.
    for summ in sorted(glob.glob('**/coverage_data/per_test/*_summary.json', recursive=True)):
        _p = summ.split('/'); _i = _p.index('coverage_data')
        level = _p[_i - 1] if _i > 0 else '.'
        try:
            data = json.load(open(summ))
        except Exception:
            continue
        o = data.get('overall', {})
        merged['tests'].append({'name': data.get('test_name', os.path.basename(summ)),
                                'level': level,
                                'protocol_pct': o.get('protocol_pct', 0)})
        tp += o.get('protocol_pct', 0)
        merged['test_count'] += 1
        for gn, gd in data.get('protocol_coverage', {}).get('groups', {}).items():
            g = merged['groups'].setdefault(gn, {'points': {}})
            for pn, pd in gd.get('points', {}).items():
                p = g['points'].setdefault(pn, {'hits': 0, 'goal': pd.get('goal', 1)})
                p['hits'] += pd.get('hits', 0)
    if merged['test_count']:
        merged['overall_protocol_pct'] = tp / merged['test_count']
    else:
        merged['overall_protocol_pct'] = 0.0
    for gn, gd in merged['groups'].items():
        cov = sum(1 for p in gd['points'].values() if p['hits'] >= p['goal'])
        gd['covered'], gd['total'] = cov, len(gd['points'])
        gd['coverage_pct'] = (cov / len(gd['points']) * 100) if gd['points'] else 0
    return merged


def _annotate_batch(dats, tmp, tag):
    """Merge one batch of .dat files and return {basename: (covered, total)}."""
    merged = os.path.join(tmp, f'merged_{tag}.dat')
    try:
        subprocess.run(['verilator_coverage', '--write', merged] + dats,
                       capture_output=True, text=True, timeout=600)
    except Exception:
        return {}
    if not os.path.exists(merged):
        return {}
    adir = os.path.join(tmp, f'annot_{tag}')
    subprocess.run(['verilator_coverage', '--annotate', adir, merged],
                   capture_output=True, text=True, timeout=600)
    out = {}
    # Recursive: verilator_coverage mirrors the source tree when the recorded
    # paths have directories, so a flat glob can silently see nothing.
    for sv in glob.glob(os.path.join(adir, '**', '*.sv'), recursive=True):
        flags, tot = [], 0
        for ln in open(sv, errors='replace').read().splitlines():
            m = re.match(r'^([ %])0*(\d+)', ln)
            if m:
                tot += 1
                flags.append(int(m.group(2)) > 0)
        if tot:
            out[os.path.basename(sv)] = flags
    return out


def merge_line_coverage(batch=20):
    """Merge every coverage.dat and compute per-RTL-file line coverage %.

    Merged in BATCHES rather than one call. A single
    ``verilator_coverage --write`` over the whole set silently drops files:
    val/common's 925 .dat files produced 42 annotated sources, while the same
    data in smaller groups produced those PLUS counter_bin, counter, fifo_sync,
    debounce, reverse_vector, dataint_parity and counter_ring -- eight modules
    that have their own passing tests and were reported as having no coverage
    at all. Merging counter_bin's 24 .dat files alone annotates it correctly;
    adding the rest makes it disappear.

    Per file, the batch with the MOST coverage points wins, and ties break on
    the higher covered count. A file's point set is fixed by its
    instrumentation, so the richest batch is the one where the file was
    actually built rather than merely referenced.
    """
    dats = glob.glob('**/local_sim_build/**/coverage.dat', recursive=True)
    if not dats:
        return {}, 0.0, 0
    # Per-file, per-POINT union: a point is covered if ANY batch covered it.
    # Picking a single "best" batch under-reports a module exercised by several
    # tests, since no one batch sees every hit.
    union = {}
    with tempfile.TemporaryDirectory() as tmp:
        for i in range(0, len(dats), batch):
            for name, flags in _annotate_batch(dats[i:i + batch], tmp, i // batch).items():
                prev = union.get(name)
                if prev is None or len(flags) > len(prev):
                    merged_flags = list(flags)
                    if prev:
                        for k, v in enumerate(prev):
                            if v:
                                merged_flags[k] = True
                    union[name] = merged_flags
                else:
                    for k, v in enumerate(flags):
                        if v and k < len(prev):
                            prev[k] = True
    best = {n: (sum(f), len(f)) for n, f in union.items()}
    overall_cov = sum(c for c, _ in best.values())
    overall_tot = sum(t for _, t in best.values())
    pct = (overall_cov / overall_tot * 100) if overall_tot else 0.0
    return best, pct, len(dats)


def finalize(m, per_file, line_pct, n_dat):
    """Add the line results to the protocol merge; the JSON form of the report.

    ``test_count`` counts runs: an area with no protocol coverage writes no
    summary, so its merged .dat files are the only count there is.
    ``code_coverage`` and ``protocol_groups`` are the keys
    unified_coverage_report.py reads.
    """
    data = dict(m)
    data['test_count'] = max(m['test_count'], n_dat)
    data['overall_line_pct'] = line_pct
    data['line_files'] = {k: {'covered': v[0], 'total': v[1],
                              'pct': round(v[0] / v[1] * 100, 1)} for k, v in per_file.items()}
    data['code_coverage'] = {'line': {'covered': sum(v[0] for v in per_file.values()),
                                      'total': sum(v[1] for v in per_file.values())}}
    data['protocol_groups'] = m['groups']
    return data


def render_report(comp, m, n_dat):
    """Markdown for one finalize()d result."""
    line_pct = m['overall_line_pct']
    has_points = any(gd['points'] for gd in m['groups'].values())
    if has_points:
        ps = 'PASS' if m['overall_protocol_pct'] >= 80 else 'FAIL'
        prot = f'| Protocol (functional) | {m["overall_protocol_pct"]:.1f}% | 80% | {ps} |'
    else:
        prot = '| Protocol (functional) | -- | 80% | N/A |'
    ls = 'PASS' if line_pct >= 80 else 'FAIL'
    R = [f'# {comp.upper()} Combined Coverage Report', '',
         f'**Generated:** {datetime.now():%Y-%m-%d %H:%M:%S}',
         f'**Tests:** {m["test_count"]}   **Coverage .dat merged:** {n_dat}', '',
         '## Summary', '', '| Metric | Coverage | Target | Status |', '|---|---|---|---|',
         prot,
         f'| Line (Verilator) | {line_pct:.1f}% | 80% | {ls} |', '']
    if m['tests']:
        R += ['## Protocol Summaries by Level', '', '| Level | Tests |', '|---|---|']
        for lvl, c in sorted(Counter(t['level'] for t in m['tests']).items()):
            R.append(f'| {lvl} | {c} |')
        R.append('')
    R += ['## Line Coverage by RTL File', '', '| File | Covered | Total | % |', '|---|---|---|---|']
    for f, d in sorted(m['line_files'].items(), key=lambda kv: kv[1]['pct']):
        R.append(f'| {f} | {d["covered"]} | {d["total"]} | {d["pct"]}% |')
    if not has_points:
        R += ['', '## Protocol Coverage', '',
              'No protocol coverage points are defined for this area.']
        return '\n'.join(R)
    R += ['', '## Protocol Coverage by Group', '', '| Group | Covered | Total | % |', '|---|---|---|---|']
    for gn, gd in sorted(m['groups'].items()):
        R.append(f'| {gn} | {gd["covered"]} | {gd["total"]} | {gd.get("coverage_pct", 0):.1f}% |')
    gaps = [f'- **{gn}**: {pn}' for gn, gd in m['groups'].items()
            for pn, pd in gd['points'].items() if pd['hits'] < pd['goal']]
    R += ['', '## Uncovered Protocol Points', '']
    R += ([f'{len(gaps)} points not hit:', ''] + gaps[:150]) if gaps else ['All protocol points hit.']
    return '\n'.join(R)


def main():
    out_dir = sys.argv[1] if len(sys.argv) > 1 else 'coverage_reports'
    comp = sys.argv[2] if len(sys.argv) > 2 else os.path.basename(os.getcwd())
    os.makedirs(out_dir, exist_ok=True)

    protocol = merge_protocol()
    per_file, line_pct, n_dat = merge_line_coverage()
    m = finalize(protocol, per_file, line_pct, n_dat)
    ts = datetime.now().strftime('%Y%m%d_%H%M%S')
    json.dump(m, open(f'{out_dir}/latest_merged_coverage.json', 'w'), indent=2)
    json.dump(m, open(f'{out_dir}/merged_coverage_{ts}.json', 'w'), indent=2)

    report = render_report(comp, m, n_dat)
    open(f'{out_dir}/latest_coverage_report.md', 'w').write(report)
    open(f'{out_dir}/coverage_report_{ts}.md', 'w').write(report)
    print(f'Coverage report: {out_dir}/latest_coverage_report.md')
    print(f'  Tests: {m["test_count"]}  Protocol: {m["overall_protocol_pct"]:.1f}%  '
          f'Line: {line_pct:.1f}%  (.dat merged: {n_dat})')
    if n_dat == 0:
        # Ratchet (coverage ISSUE-001, 2026-10-04): a report with no merged
        # .dat means the COVERAGE=1 build never got Verilator's --coverage
        # flags -- historically this printed "0.0%" and looked like a pass.
        # Coverage flags are now injected centrally from
        # cov_utils.conftest_base, so zero data is always a defect, not an
        # empty area. Refuse to publish it silently.
        print('ERROR: 0 coverage .dat files merged -- the COVERAGE=1 runs '
              'produced no data.', file=sys.stderr)
        print('  Did you run with COVERAGE=1? If yes, the area is not '
              'reaching the central injection in cov_utils.conftest_base '
              '(conftest must delegate to it).', file=sys.stderr)
        sys.exit(1)


if __name__ == '__main__':
    main()
