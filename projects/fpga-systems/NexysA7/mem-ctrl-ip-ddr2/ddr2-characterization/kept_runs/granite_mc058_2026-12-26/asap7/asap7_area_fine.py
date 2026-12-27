#!/usr/bin/env python3
"""ASAP7 cell area of one *_top_geared build, split into flops, combinational
cells and SRAM macros, per kept block.

    asap7_area.py --root <tree> --top granite_top_geared \
        --filelist <repo .f> --out <dir> [-G NAME=VAL ...]

Run with the tree's own env_python sourced (filelists resolve through it).

Flow (the 12-18 comparison edition's, rebuilt for memory-controllers
ISSUE-026): yosys-slang, keep_hierarchy on the mc_* / top / width-converter blocks
(leaf helpers flattened into them), async2sync,
synth to the fine stage; every memory with one read and one write port,
>= 1 kbit and a registered read is pulled out and priced as a fakeram7
macro by the fit to the ORFS ASAP7 LEF sizes; the rest maps through
dfflibmap + abc to the merged ASAP7 RVT TT library at a 1 ns target.
Output: <out>/area.json (per module self area by class, macros, tree).
"""
import argparse
import json
import re
import subprocess
import sys
from pathlib import Path

LIB = Path.home() / 'eda/asap7_merged/asap7sc7p5t_RVT_TT_nldm.lib'
DONT_USE = ('DFFASRHQN*', 'DFFHQN*', 'DFFLQN*', 'SDFL*', 'DFFLQ*')
SEQ_RE = re.compile(r'^(DFF|DHL|DLL|SDF|ICG|ASYNC)', re.I)
MIN_BITS = 1024
# the blocks kept as hierarchy (areas reported per block); every leaf helper
# (skid buffers, FIFOs, counters) is flattened into its block, as on 12-18
KEEP_MODS = ('mc_*', 'granite_*', 'pumice_*', 'axi4_dwidth_converter_*', 'gaxi_age_fifo_sync*')
# slang-frontend workaround carried from the 12-16 run (a reset-only
# ALWAYS_FF arm that slang reads as a latch); scratch copy only.
PATCHES = {
    'mc_cmd_arb_bank.sv': [(
        "            if (`RST_ASSERTED(aresetn)) begin\n"
        "                r_zqcs_cnt <= '0;\n"
        "                r_zq_nz    <= 1'b0;\n"
        "            end\n        )\n    end endgenerate",
        "            if (`RST_ASSERTED(aresetn)) begin\n"
        "                r_zqcs_cnt <= '0;\n"
        "                r_zq_nz    <= 1'b0;\n"
        "            end else begin\n"
        "                r_zqcs_cnt <= r_zqcs_cnt;\n"
        "                r_zq_nz    <= r_zq_nz;\n"
        "            end\n        )\n    end endgenerate")],
}


def sram_um2(depth: int, width: int) -> float:
    """fakeram7 area fit (ORFS ASAP7 LEFs), floored at the 64x21 macro."""
    a = 0.02242 * depth * width + 0.7612 * depth + 5.0516 * width - 166.0
    return max(a, 61.7)


def lib_areas() -> dict:
    areas, cur = {}, None
    for line in LIB.read_text().splitlines():
        m = re.match(r'\s*cell\s*\(\s*"?([\w]+)"?\s*\)', line)
        if m:
            cur = m.group(1)
            continue
        m = re.match(r'\s*area\s*:\s*([\d.]+)', line)
        if m and cur and cur not in areas:
            areas[cur] = float(m.group(1))
    return areas


def yosys(script: Path, log: Path) -> None:
    print(f'[asap7] yosys {script.name}', flush=True)
    r = subprocess.run(['yosys', '-ql', str(log), str(script)],
                       capture_output=True, text=True)
    if r.returncode:
        tail = log.read_text()[-3000:] if log.exists() else r.stderr[-3000:]
        sys.exit(f'yosys failed ({script}):\n{tail}')


def num(v: str) -> int:
    v = v.strip()
    if "'" in v:
        b = v.split("'")[1]
        return int(b, 2) if b else 0
    return int(v)


def pass1(a, out: Path) -> list:
    sys.path.insert(0, str(Path(a.root) / 'bin'))
    from TBClasses.shared.filelist_utils import get_sources_from_filelist
    srcs, incs = get_sources_from_filelist(a.root, filelist_path=a.filelist)
    bad = [s for s in srcs if not s.startswith(a.root)]
    if bad:
        sys.exit(f'sources outside the tree: {bad[:3]}')
    sd = out / 'src'
    sd.mkdir(parents=True, exist_ok=True)
    new, applied = [], []
    for i, f in enumerate(srcs):
        t = Path(f).read_text()
        for old, rep in PATCHES.get(Path(f).name, []):
            if old in t:
                t = t.replace(old, rep)
                applied.append(Path(f).name)
        d = sd / f'{i:03d}_{Path(f).name}'
        d.write_text(t)
        new.append(str(d))
    print(f'[asap7] {a.top}: {len(new)} sources, patches {applied}', flush=True)
    g = ' '.join(f'-G {x}' for x in a.G)
    inc = ' '.join(f'-I{i}' for i in incs)
    ys = out / 'pass1.ys'
    KEEP = ' '.join(KEEP_MODS)
    ys.write_text(f"""plugin -i slang
read_slang --allow-use-before-declare --best-effort-hierarchy --unroll-limit=200000 {inc} --top {a.top} {g} {' '.join(new)}
hierarchy -top {a.top}
setattr -mod -set keep_hierarchy 1 {KEEP}
async2sync
synth -top {a.top} -flatten -run begin:fine
write_rtlil {out / 'pre.il'}
select t:$mem_v2
write_rtlil -selected {out / 'mems.il'}
""")
    yosys(ys, out / 'pass1.log')
    mems, cur, mod = [], None, None
    for line in (out / 'mems.il').read_text().splitlines():
        s = line.strip()
        mm = re.match(r'module (\S+)', s)
        if mm:
            mod = mm.group(1)
        m = re.match(r'cell \$mem_v2 (\S+)', s)
        if m:
            cur = {'name': m.group(1), 'module': mod}
            mems.append(cur)
            continue
        m = re.match(r'parameter \\(\w+) (.*)', s)
        if cur is not None and m:
            cur[m.group(1)] = m.group(2)
    rows = []
    for c in mems:
        depth, width = num(c['SIZE']), num(c['WIDTH'])
        nrd, nwr = num(c['RD_PORTS']), num(c['WR_PORTS'])
        en = c['RD_CLK_ENABLE']
        en = en.split("'")[1] if "'" in en else en
        rows.append(dict(module=c['module'], name=c['name'], depth=depth,
                         width=width, bits=depth * width, rd=nrd, wr=nwr,
                         sync_rd=nrd > 0 and set(en) == {'1'}))
    return rows


def pass2(a, out: Path, mems: list) -> dict:
    elig = [m for m in mems if m['rd'] == 1 and m['wr'] == 1
            and m['bits'] >= MIN_BITS and m['sync_rd']]
    lines = [f'read_rtlil {out / "pre.il"}']
    for i, m in enumerate(elig):
        s = f"{m['module'].lstrip(chr(92))}/{m['name'].lstrip(chr(92))}"
        lines += [f'select -set in{i} {s} %ci1 {s} %d',
                  f'select -set ou{i} {s} %co1 {s} %d',
                  f'setattr -set keep 1 @in{i}', f'delete {s}',
                  f'setundef -undriven -expose @ou{i}']
    abc = out / 'abc.script'
    abc.write_text('strash\nmap -p -B 0.2 -A 0.9 -D 1000\ntopo\nbuffer -N 6\n'
                   'topo\nupsize -c\ndnsize -c\nstime -c\nprint_stats -m\n')
    lines += [f'read_liberty -lib {LIB}',
              f'synth -top {a.top} -flatten -run fine:',
              f'dfflibmap -liberty {LIB} '
              + ' '.join(f'-dont_use {c}' for c in DONT_USE),
              f'abc -liberty {LIB} -script {abc}', 'opt_clean -purge',
              f'tee -q -o {out / "stat.json"} stat -json -top {a.top}']
    ys = out / 'pass2.ys'
    ys.write_text('\n'.join(lines) + '\n')
    yosys(ys, out / 'pass2.log')
    st = json.loads((out / 'stat.json').read_text())
    areas = lib_areas()
    mods = {}
    for name, d in st['modules'].items():
        name = name.lstrip('\\')
        seq = comb = 0.0
        nff, subs, unknown = 0, {}, {}
        for typ, n in d.get('num_cells_by_type', {}).items():
            t = typ.lstrip('\\')
            if t in areas:
                if SEQ_RE.match(t):
                    seq += areas[t] * n
                    nff += n if t.upper().startswith(('DFF', 'SDF', 'DHL', 'DLL')) else 0
                else:
                    comb += areas[t] * n
            elif t.startswith('$'):
                unknown[t] = n
            else:
                subs[t] = n
        mods[name] = dict(seq=seq, comb=comb, flops=nff, subs=subs,
                          unknown=unknown, sram=0.0, macros=[])
    for m in elig:
        mod = m['module'].lstrip('\\')
        a_ = sram_um2(m['depth'], m['width'])
        if mod in mods:
            mods[mod]['sram'] += a_
            mods[mod]['macros'].append(f"{m['depth']}x{m['width']}")
    return dict(top=a.top, modules=mods, mems=mems,
                macros=[dict(m, um2=sram_um2(m['depth'], m['width'])) for m in elig])


def main() -> None:
    ap = argparse.ArgumentParser()
    ap.add_argument('--root', required=True)
    ap.add_argument('--top', required=True)
    ap.add_argument('--filelist', required=True)
    ap.add_argument('--out', required=True)
    ap.add_argument('-G', action='append', default=[])
    a = ap.parse_args()
    out = Path(a.out)
    out.mkdir(parents=True, exist_ok=True)
    mems = pass1(a, out)
    res = pass2(a, out, mems)
    (out / 'area.json').write_text(json.dumps(res, indent=1))
    print(f'[asap7] {a.top}: done, {len(res["macros"])} macros', flush=True)


if __name__ == '__main__':
    main()
