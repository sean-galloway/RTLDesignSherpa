import json, sys, collections, re
def load(t):
    d=json.load(open(f"{t}/area.json")); g=collections.defaultdict(lambda:[0,0.0,0.0,0.0,0])
    for name,m in d["modules"].items():
        typ,_,inst=name.partition("$"); typ=typ.lstrip("\\")
        inst=inst.replace("granite_top_geared.","")
        # group the per-bank instances
        key=re.sub(r"\[\d+\]","[*]",inst) or "(top)"
        key=f"{typ} @ {key}"
        a=g[key]; a[0]+=m["flops"]; a[1]+=m["seq"]; a[2]+=m["comb"]; a[3]+=m["sram"]; a[4]+=1
    return g
for var in ("std","fine"):
    O,N=load("old_"+var),load("new_"+var)
    print(f"===== {var}: per block (flops | flop um2 | comb um2 | sram um2 | total um2), old -> new")
    tot=[[0,0,0,0],[0,0,0,0]]
    rows=[]
    for k in sorted(set(O)|set(N)):
        o,n=O.get(k,[0,0,0,0,0]),N.get(k,[0,0,0,0,0])
        for i in range(4): tot[0][i]+=o[i]; tot[1][i]+=n[i]
        to,tn=sum(o[1:4]),sum(n[1:4])
        rows.append((tn-to,k,o,n,to,tn))
    for d,k,o,n,to,tn in sorted(rows,key=lambda r:-abs(r[0])):
        if abs(d)<0.5 and o[0]==n[0]: continue
        print(f"{k[:78]:78s} x{max(o[4],n[4]):2d} flops {o[0]:5d}->{n[0]:5d}  seq {o[1]:8.1f}->{n[1]:8.1f}  comb {o[2]:8.1f}->{n[2]:8.1f}  total {to:9.1f}->{tn:9.1f}  ({d:+.1f})")
    same=sum(1 for d,k,o,n,to,tn in rows if abs(d)<0.5 and o[0]==n[0])
    print(f"   ({same} other block groups unchanged within 0.5 um2)")
    o,n=tot
    print(f"TOTAL flops {o[0]}->{n[0]}  seq {o[1]:.1f}->{n[1]:.1f}  comb {o[2]:.1f}->{n[2]:.1f}  sram {o[3]:.1f}->{n[3]:.1f}  total {sum(o[1:]):.1f}->{sum(n[1:]):.1f} ({sum(n[1:])-sum(o[1:]):+.1f})")
