
import os
os.environ["OMP_NUM_THREADS"]="1"; os.environ["OPENBLAS_NUM_THREADS"]="1"; os.environ["VECLIB_MAXIMUM_THREADS"]="1"
import numpy as np, sys, json, time, importlib.util
from math import comb
here = os.path.dirname(os.path.abspath(__file__))
spec = importlib.util.spec_from_file_location("camp", os.path.join(here, "ls6_campaign.py"))
camp = importlib.util.module_from_spec(spec); spec.loader.exec_module(camp)
lsf = camp.lsf; SZ = np.vstack([camp.MB, camp.DCB])
def solve_blocks(blocks, rng, iters=500, mix=True):
    parts = []
    for V,dd in blocks:
        if mix: V = camp.cmix(V.shape[0], rng) @ V
        parts.append((V[:dd], V[dd:]))
    d = sum(p[0].shape[0] for p in parts)
    S = int(1.6*comb(d+3,4)) + 10
    U = rng.normal(size=(S,d)) + 1j*rng.normal(size=(S,d))
    Xs = [(rng.normal(size=(b.shape[0],D.shape[0]))+1j*rng.normal(size=(b.shape[0],D.shape[0])))*0.7 for b,D in parts]
    def basis(Xs): return np.vstack([b + x @ D for (b,D),x in zip(parts,Xs)])
    def resid(Xs):
        t = (U @ basis(Xs)).reshape(S,4,4); return lsf.sig_batch(t)[:,2:], t
    lam=1e-2; r,t = resid(Xs); cost = np.vdot(r,r).real
    for it in range(iters):
        G = lsf.grad_batch(t)[:,2:].reshape(S,3,16)
        Js=[]; off=0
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
    return cost, basis(Xs)
def chart_r(r, d, rng):
    K = camp.cmix(9, rng) @ camp.DCB
    Mb = camp.cmix(6, rng) @ camp.MB
    V2 = np.vstack([Mb, camp.cmix(9, rng) @ camp.DCB])   # first 6-r rows of Mb are the base
    return [(K, r), (V2, d-r)]
if __name__=="__main__":
    r, d, n, seed = map(int, sys.argv[1:5])
    rng=np.random.default_rng(seed); costs=[]; hits=0; near=[]
    for tr in range(n):
        c,B = solve_blocks(chart_r(r,d,rng), rng, mix=False); costs.append(c)
        if c < 1e-8:
            Bn = B/np.linalg.norm(B,axis=1,keepdims=True); smin = float(np.linalg.svd(Bn, compute_uv=False)[-1])
            v = float(camp.verify(B,rng))
            if v < 1e-6: hits += 1
            else: near.append((float(c), smin, v))
    print(json.dumps(dict(r=r,d=d,n=n,hits=hits,min_cost=float(min(costs)),median=float(np.median(costs)),near=near[:5])), flush=True)
