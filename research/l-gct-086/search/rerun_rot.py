import os
os.environ["OMP_NUM_THREADS"]="1"; os.environ["OPENBLAS_NUM_THREADS"]="1"; os.environ["VECLIB_MAXIMUM_THREADS"]="1"
import numpy as np, sys, json, importlib.util
here = os.path.dirname(os.path.abspath(__file__))
spec = importlib.util.spec_from_file_location("dt", os.path.join(here,"diag_track.py")); dt = importlib.util.module_from_spec(spec); spec.loader.exec_module(dt)
pool = []
for r in (1,2,3):
    z = np.load(os.path.join(here, f"track_r{r}_6.npz")); rows = json.loads(str(z["rows"]))
    for i,row in enumerate(rows): pool.append((row["rho"], r, i, row, z["B0"][i], z["B"][i]))
pool.sort(key=lambda x: x[0]); top = pool[:10]
if len(sys.argv) > 1:
    want = [tuple(p) for p in json.loads(sys.argv[1])]; top = [p for p in pool if (p[1], p[2]) in want]
R = 5; rng = np.random.default_rng(int(sys.argv[3]) if len(sys.argv) > 3 else 777); out = []
keep = ("rho","mx0","mxpath","mxend","gf1","iters","reason","smin","found")
for rh, r, i, row, B0, B in top:
    rec = dict(r=r, idx=i, orig=row, A=[], B=[], C=[])
    for j in range(R):
        p = dt.chart(f"r{r}", 6, rng); Xs, e = dt.rechart(B0, p)                       # A: same chart type, rotated, from the start
        res,_,_ = dt.run(p, rng, Xs=Xs, iters=500, kind=f"r{r}"); rec["A"].append(res)
        p = dt.chart(f"g{r}", 6, rng); Xs, z0 = dt.rechart_gf(B0, p, f"g{r}", 6)       # B: gauge-free chart, rotated, from the start
        res,_,_ = dt.run(p, rng, Xs=Xs, iters=3000, kind=f"g{r}"); rec["B"].append(res)
        p = dt.chart(f"g{r}", 6, rng); Xs, z1 = dt.rechart_gf(B, p, f"g{r}", 6)        # C: gauge-free chart, rotated, from the end point
        res,_,_ = dt.run(p, rng, Xs=Xs, iters=3000, kind=f"g{r}"); rec["C"].append(res)
    for k in ("A","B","C"):
        for res in rec[k]: res["found"] = bool(res["rho"]<1e-6 and res["smin"]>1e-4)
    out.append(rec)
    f = lambda L,key: [round(x[key],3) for x in L]
    print(json.dumps(dict(r=r, idx=i, rho=round(row["rho"],3), mx0=round(row["mx0"],2), mxpath=round(row["mxpath"],1), mxend=round(row["mxend"],1),
        gf0=round(row["gf0"],1), gf1=round(row["gf1"],1), A_rho=min(f(rec["A"],"rho")), A_mxend=f(rec["A"],"mxend"),
        B_rho=min(f(rec["B"],"rho")), B_mx0=f(rec["B"],"mx0"), B_mxend=f(rec["B"],"mxend"), C_rho=min(f(rec["C"],"rho")), C_mx0=f(rec["C"],"mx0"), C_mxend=f(rec["C"],"mxend"),
        found=sum(x["found"] for k in "ABC" for x in rec[k]))), flush=True)
json.dump(out, open(os.path.join(here, sys.argv[2] if len(sys.argv) > 2 else "rerun_rot.json"), "w"))
print("DONE", flush=True)
