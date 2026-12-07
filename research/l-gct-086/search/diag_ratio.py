
import os
os.environ["OMP_NUM_THREADS"]="1"; os.environ["OPENBLAS_NUM_THREADS"]="1"; os.environ["VECLIB_MAXIMUM_THREADS"]="1"
import numpy as np, sys, json, importlib.util
from math import comb
here = os.path.dirname(os.path.abspath(__file__))
def load(name):
    spec = importlib.util.spec_from_file_location(name, os.path.join(here, name + ".py"))
    m = importlib.util.module_from_spec(spec); spec.loader.exec_module(m); return m
camp = load("ls6_campaign"); br = load("blocks_r")
lsf = camp.lsf; SZ = np.vstack([camp.MB, camp.DCB])
def run_parts(parts, rng, iters=500):
    d = sum(b.shape[0] for b,D in parts)
    S = int(1.6*comb(d+3,4)) + 10
    U = rng.normal(size=(S,d)) + 1j*rng.normal(size=(S,d))
    Xs = [(rng.normal(size=(b.shape[0],D.shape[0]))+1j*rng.normal(size=(b.shape[0],D.shape[0])))*0.7 for b,D in parts]
    def basis(Xs): return np.vstack([b + x @ D for (b,D),x in zip(parts,Xs)])
    def resid(Xs):
        t = (U @ basis(Xs)).reshape(S,4,4); return lsf.sig_batch(t)[:,2:], t
    lam=1e-2; r,t = resid(Xs); cost = np.vdot(r,r).real; c0 = cost
    for it in range(iters):
        G = lsf.grad_batch(t)[:,2:].reshape(S,3,16); Js=[]; off=0
        for (b,D),x in zip(parts,Xs):
            di=b.shape[0]; Gf=G @ D.T
            Js.append((Gf[:,:,None,:]*U[:,None,off:off+di,None]).reshape(S*3, di*D.shape[0])); off+=di
        J=np.hstack(Js); rv=r.reshape(-1); JH=J.conj().T; A_=JH@J; g=JH@rv
        while True:
            try: dx=np.linalg.solve(A_+lam*np.diag(np.diag(A_).real+1e-12),-g)
            except np.linalg.LinAlgError: lam*=10; continue
            Xn=[]; o=0
            for x in Xs: Xn.append(x+dx[o:o+x.size].reshape(x.shape)); o+=x.size
            rn,tn=resid(Xn); cn=np.vdot(rn,rn).real
            if cn<cost: Xs,r,t,cost=Xn,rn,tn,cn; lam=max(lam/3,1e-13); break
            lam*=4
            if lam>1e13: break
        if cost<1e-22 or lam>1e13: break
    B = basis(Xs); Bn = B/np.linalg.norm(B,axis=1,keepdims=True)
    smin = float(np.linalg.svd(Bn, compute_uv=False)[-1])
    ok = cost < 1e-10 and smin > 1e-4 and camp.verify(B, rng) < 1e-6
    return c0, cost, smin, ok
def chart(kind, d, rng):
    if kind == "free":
        Gb = camp.cmix(15, rng) @ SZ; return [(Gb[:d], Gb[d:])]
    if kind == "graph":
        return [(camp.cmix(6, rng) @ camp.MB, camp.cmix(9, rng) @ camp.DCB)]
    r = int(kind[1:])
    K = camp.cmix(9, rng) @ camp.DCB; Mb = camp.cmix(6, rng) @ camp.MB
    V2 = np.vstack([Mb, camp.cmix(9, rng) @ camp.DCB])
    return [(K[:r], K[r:]), (V2[:d-r], V2[d-r:])]
if __name__ == "__main__":
    kind, d, n, seed = sys.argv[1], int(sys.argv[2]), int(sys.argv[3]), int(sys.argv[4])
    rng = np.random.default_rng(seed); rows = [run_parts(chart(kind,d,rng), rng) for _ in range(n)]
    c0 = np.array([x[0] for x in rows]); c = np.array([x[1] for x in rows]); sm = np.array([x[2] for x in rows]); ok = sum(x[3] for x in rows)
    ratio = c / c0
    print(json.dumps(dict(kind=kind, d=d, starts=n, found=int(ok), min_ratio=float(ratio.min()), median_ratio=float(np.median(ratio)),
        smin_min=float(sm.min()), smin_median=float(np.median(sm)), low_cost_degenerate=int(((c<1e-8)&(sm<1e-4)).sum()))), flush=True)
