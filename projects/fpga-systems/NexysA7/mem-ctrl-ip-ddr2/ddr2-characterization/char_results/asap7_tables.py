#!/usr/bin/env python3
"""Roll the four asap7_area.py runs (area.json per build) into the comparison
page's ASAP7 tables and csv/asap7_area_<date>.csv.

    asap7_tables.py <runs dir holding g_fifo/ g_rec16/ g_rec8/ p16/> <out.csv>

Prints the cell-class split and the per-block table as markdown.
"""
import json, csv, sys
from functools import lru_cache
GE = 0.0583
BUILDS = (("g_fifo", "granite, FIFO store"), ("g_rec16", "granite, record store 16"),
          ("g_rec8", "granite, record store 8"), ("p16", "pumice, record store 16"))
BLOCKS = (("Intakes (AR / AW / W)", ("mc_rd_intake", "mc_wr_intake", "mc_wr_splitter", "mc_rec_rd_intake", "mc_rec_wr_intake")),
          ("Read return", ("mc_rd_return_ring", "mc_rec_rd_return")),
          ("Store", ("mc_bank_fifo_store", "mc_rec_wr_cam", "mc_rec_rd_cam")),
          ("Head records (read + write)", ("mc_bank_head_records",)),
          ("Pick core (BANK_PICK)", ("mc_cmd_arb_bank",)),
          ("Bank timers", ("mc_bank_timers",)),
          ("Page policy", ("mc_page_policy",)),
          ("Command release FIFO", ("mc_cmd_release",)),
          ("DFI plane and clock crossing", ("mc_dfi_2p1_plane",)),
          ("CSR block", ("granite_csr", "pumice_csr")))
def load(b):
    d = json.load(open(f"{sys.argv[1]}/{b}/area.json")); M = d["modules"]
    @lru_cache(None)
    def tot(m):
        x = M[m]; s = [x["seq"], x["comb"], x["sram"], x["flops"]]
        for sub, n in x["subs"].items():
            if sub in M: s = [a + n*c for a, c in zip(s, tot(sub))]
        return tuple(s)
    blk = {k: [0.0]*4 for k, _ in BLOCKS}; conv = [0.0]*4
    def walk(m, n=1):
        base = m.split("$")[0]
        for k, pre in BLOCKS:
            if base in pre:
                blk[k] = [a + n*c for a, c in zip(blk[k], tot(m))]; return
        if base.startswith("axi4_dwidth_converter"):
            conv[:] = [a + n*c for a, c in zip(conv, tot(m))]; return
        for sub, k2 in M[m]["subs"].items():
            if sub in M: walk(sub, n*k2)
    walk(d["top"])
    top = list(tot(d["top"])); core = [a - c for a, c in zip(top, conv)]
    blk["Glue (planes, scheduler, init, training, top)"] = [core[i] - sum(v[i] for v in blk.values()) for i in range(4)]
    return dict(top=top, core=core, conv=conv, blk=blk, macros=d["macros"])
R = {b: load(b) for b, _ in BUILDS}
with open(sys.argv[2], "w", newline="") as f:
    w = csv.writer(f); w.writerow(["build", "scope", "flops", "flop_um2", "comb_um2", "sram_um2", "total_um2", "ge_logic"])
    for b, lab in BUILDS:
        for scope in ("core", "conv", "top"):
            v = R[b][scope]; w.writerow([lab, scope, int(v[3]), round(v[0], 1), round(v[1], 1), round(v[2], 1), round(sum(v[:3]), 1), round((v[0]+v[1])/GE)])
        for k, v in R[b]["blk"].items():
            w.writerow([lab, "block:" + k, int(v[3]), round(v[0], 1), round(v[1], 1), round(v[2], 1), round(sum(v[:3]), 1), round((v[0]+v[1])/GE)])
def f0(x): return f"{x:,.0f}"
print("| build | scope | flip-flops | flip-flop area | combinational area | SRAM area | total |")
print("|---|---|---|---|---|---|---|")
for scope, sl in (("core", "core"), ("top", "whole top")):
    for b, lab in BUILDS:
        v = R[b][scope]; t = sum(v[:3])
        print(f"| {lab} | {sl} | {f0(v[3])} | {f0(v[0])} ({100*v[0]/t:.0f} %) | {f0(v[1])} ({100*v[1]/t:.0f} %) | {f0(v[2])} ({100*v[2]/t:.0f} %) | **{f0(t)}** |")
print()
print("| block | " + " | ".join(l for _, l in BUILDS) + " |"); print("|---|" + "---|"*len(BUILDS))
for k in [k for k, _ in BLOCKS] + ["Glue (planes, scheduler, init, training, top)"]:
    print(f"| {k} | " + " | ".join(("--" if R[b]['blk'][k][3] == 0 and sum(R[b]['blk'][k][:3]) < 1 else f"{f0(sum(R[b]['blk'][k][:3]))} ({f0(R[b]['blk'][k][3])})") for b, _ in BUILDS) + " |")
for scope, lab in (("core", "**core**"), ("conv", "AXI width converters (not in the core)"), ("top", "**whole top**")):
    print(f"| {lab} | " + " | ".join(f"{f0(sum(R[b][scope][:3]))} ({f0(R[b][scope][3])})" for b, _ in BUILDS) + " |")
print()
for b, lab in BUILDS:
    print(lab, "macros", [(m["depth"], m["width"], round(m["um2"])) for m in R[b]["macros"]], "core GE", f0((R[b]["core"][0]+R[b]["core"][1])/GE))
