import csv, sys, glob, collections
D="/mnt/data/github/RTLDesignSherpa/projects/fpga-systems/NexysA7/mem-ctrl-ip-ddr2/ddr2-characterization/char_results/csv"
def load(f): return {(r["config"],r["scenario"]):r for r in csv.DictReader(open(f))}
def fl(r,c):
    try: return float(r[c])
    except: return 0.0
mean=lambda v: sum(v)/len(v) if v else 0
out=[]
for f in ("75","100"):
    new_tag,old_tag=f"sku{f}mc058",f"sku{f}b21"
    print(f"== {f} MHz: old {old_tag} (12-21) -> new {new_tag} (12-26); means over the cells in both runs")
    print(f"{'profile':13s} cells ok mism |  wr MB/s old   new |  rd MB/s old   new | total old    new | rd lat mean old  new | rd lat worst old  new")
    T=collections.defaultdict(list); moved=[]
    for p in ("every","windows","concurrent","multigen","half_burst","half_burst8","half_gap","half_threads"):
        N=load(glob.glob(f"{D}/char_granite_{new_tag}_{p}_*.csv")[0]); O=load(glob.glob(f"{D}/char_granite_{old_tag}_{p}_*.csv")[0])
        K=[k for k in N if k in O]
        cols=[]
        for c in ("wr_bw_mb_s","rd_bw_mb_s",None,"rd_lat_mean","rd_lat_max"):
            g=(lambda r:fl(r,"wr_bw_mb_s")+fl(r,"rd_bw_mb_s")) if c is None else (lambda r,c=c:fl(r,c))
            o=[g(O[k]) for k in K]; n=[g(N[k]) for k in K]; cols+= [mean(o),mean(n)]
            T[c]+= list(zip(o,n))
        ok=sum(int(fl(N[k],"ok")) for k in N); mm=sum(int(fl(N[k],"mismatched")) for k in N)
        print(f"{p:13s} {len(K):3d} {ok:3d} {mm:3d}  | {cols[0]:9.1f} {cols[1]:7.1f} | {cols[2]:9.1f} {cols[3]:7.1f} | {cols[4]:8.1f} {cols[5]:7.1f} | {cols[6]:10.1f} {cols[7]:7.1f} | {cols[8]:10.1f} {cols[9]:7.1f}  (new-only cells {len(N)-len(K)})")
        for k in K:
            a=fl(O[k],"wr_bw_mb_s")+fl(O[k],"rd_bw_mb_s"); b=fl(N[k],"wr_bw_mb_s")+fl(N[k],"rd_bw_mb_s")
            la,lb=fl(O[k],"rd_lat_mean"),fl(N[k],"rd_lat_mean")
            moved.append((b-a,p,k,a,b,la,lb,fl(O[k],"rd_lat_max"),fl(N[k],"rd_lat_max")))
            out.append([f,p,k[0],k[1],fl(O[k],"wr_bw_mb_s"),fl(N[k],"wr_bw_mb_s"),fl(O[k],"rd_bw_mb_s"),fl(N[k],"rd_bw_mb_s"),la,lb,fl(O[k],"rd_lat_max"),fl(N[k],"rd_lat_max"),int(fl(N[k],"mismatched"))])
    c=[mean([x[i] for x in T[k]]) for k in ("wr_bw_mb_s","rd_bw_mb_s",None,"rd_lat_mean","rd_lat_max") for i in (0,1)]
    print(f"{'ALL':13s} {len(T[None]):3d}          | {c[0]:9.1f} {c[1]:7.1f} | {c[2]:9.1f} {c[3]:7.1f} | {c[4]:8.1f} {c[5]:7.1f} | {c[6]:10.1f} {c[7]:7.1f} | {c[8]:10.1f} {c[9]:7.1f}")
    big=[m for m in moved if abs(m[0])>=0.02*max(m[3],1)]
    print(f"   cells whose total bandwidth moved 2% or more: {len(big)} of {len(moved)} (up {sum(m[0]>0 for m in big)}, down {sum(m[0]<0 for m in big)})")
    moved.sort()
    for m in moved[:6]+moved[-6:]:
        print(f"     {m[1]}/{m[2][0]}/{m[2][1]}: total {m[3]:.1f} -> {m[4]:.1f} MB/s, rd lat mean {m[5]:.1f} -> {m[6]:.1f}, worst {m[7]:.0f} -> {m[8]:.0f}")
with open(D+"/char_granite_board_mc058_old_vs_new_2026-12-26.csv","w",newline="") as fh:
    w=csv.writer(fh); w.writerow("clk_mhz,profile,config,scenario,wr_mbs_old,wr_mbs_new,rd_mbs_old,rd_mbs_new,rd_lat_mean_old,rd_lat_mean_new,rd_lat_max_old,rd_lat_max_new,mismatched_new".split(",")); w.writerows(out)
print("rows",len(out))
