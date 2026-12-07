import os
os.environ["OMP_NUM_THREADS"]="1"; os.environ["OPENBLAS_NUM_THREADS"]="1"; os.environ["VECLIB_MAXIMUM_THREADS"]="1"
import numpy as np, sys, json, importlib.util, time
from math import comb
here = os.path.dirname(os.path.abspath(__file__))
def load(name):
    spec = importlib.util.spec_from_file_location(name, os.path.join(here, name + ".py"))
    m = importlib.util.module_from_spec(spec); spec.loader.exec_module(m); return m
camp = load("ls6_campaign"); lsf = camp.lsf; SZ = np.vstack([camp.MB, camp.DCB])

def rho(B, S=4000):
    """Scale-free residual: RMS of (sum_k |sigma_k|^2)^(1/2), k=2..4, over S random members t of span(B) with ||t||_F = 1."""
    Q,_ = np.linalg.qr(B.T); rng = np.random.default_rng(12345)
    u = rng.normal(size=(S,B.shape[0])) + 1j*rng.normal(size=(S,B.shape[0]))
    u /= np.linalg.norm(u, axis=1, keepdims=True)
    s = lsf.sig_batch((u @ Q.T).reshape(S,4,4))[:,2:]
    return float(np.sqrt(np.mean(np.sum(np.abs(s)**2, axis=1))))

def smin(B):
    Bn = B/np.linalg.norm(B,axis=1,keepdims=True); return float(np.linalg.svd(Bn, compute_uv=False)[-1])

def chart(kind, d, rng):
    if kind == "free":
        Gb = camp.cmix(15, rng) @ SZ; return [(Gb[:d], Gb[d:])]
    if kind == "graph":
        return [(camp.cmix(6, rng) @ camp.MB, camp.cmix(9, rng) @ camp.DCB)]
    r = int(kind[1:])
    K = camp.cmix(9, rng) @ camp.DCB; Mb = camp.cmix(6, rng) @ camp.MB
    if kind[0] == "g":   # gauge-free: second block moves only along Mb[d-r:] and K[r:]
        return [(K[:r], K[r:]), (Mb[:d-r], np.vstack([Mb[d-r:], K[r:]]))]
    V2 = np.vstack([Mb, camp.cmix(9, rng) @ camp.DCB])
    return [(K[:r], K[r:]), (V2[:d-r], V2[d-r:])]

def gf_coords(B, K, Mb, r, d):
    """Unique coordinates of span(B) in the gauge-free chart with bases K[:r], Mb[:d-r]."""
    F = np.vstack([K[:r], Mb[:d-r], Mb[d-r:], K[r:]])
    Q = np.linalg.qr(B.T)[0].T; C = Q @ np.linalg.pinv(F)
    Xf = np.linalg.solve(C[:, :d], C[:, d:]); m = 6-d+r
    return Xf, float(np.abs(Xf[:r, :m]).max()) if r else 0.0   # second value: should be ~0 (block 1 in DC)

def chart_bases(parts, kind, d):
    r = int(kind[1:]); K = np.vstack(parts[0]); m = 6-d+r
    Mb = np.vstack([parts[1][0], parts[1][1][:m]]); return K, Mb, r

def rechart_gf(B, parts, kind, d):
    K, Mb, r = chart_bases(parts, kind, d); Xf, z = gf_coords(B, K, Mb, r, d); m = 6-d+r
    return [Xf[:r, m:], Xf[r:, :]], z

def rechart(B, parts):
    """Coordinates X of span(B) in the chart `parts`, block by block (same row split)."""
    Xs = []; o = 0; err = 0.0
    for b, D in parts:
        k = b.shape[0]; Bb = B[o:o+k]; o += k
        V = np.vstack([b, D]); C = Bb @ np.linalg.pinv(V)
        err = max(err, float(np.abs(C @ V - Bb).max()))
        A, Cr = C[:, :k], C[:, k:]
        Xs.append(np.linalg.solve(A, Cr))
    return Xs, err

def run(parts, rng, Xs=None, iters=int(os.environ.get('LM_ITERS','500')), kind=None):
    d = sum(b.shape[0] for b,D in parts)
    S = int(1.6*comb(d+3,4)) + 10
    U = rng.normal(size=(S,d)) + 1j*rng.normal(size=(S,d))
    if Xs is None:
        Xs = [(rng.normal(size=(b.shape[0],D.shape[0]))+1j*rng.normal(size=(b.shape[0],D.shape[0])))*0.7 for b,D in parts]
    def basis(Xs): return np.vstack([b + x @ D for (b,D),x in zip(parts,Xs)])
    def mx(Xs): return max(float(np.abs(x).max()) for x in Xs)
    def resid(Xs):
        t = (U @ basis(Xs)).reshape(S,4,4); return lsf.sig_batch(t)[:,2:], t
    B0 = basis(Xs); mx0 = mx(Xs); mxpath = mx0
    lam=1e-2; r,t = resid(Xs); cost = np.vdot(r,r).real; c0 = cost; reason = "iters"; it = 0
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
            if cn<cost: Xs,r,t,cost=Xn,rn,tn,cn; lam=max(lam/3,1e-13); mxpath=max(mxpath,mx(Xs)); break
            lam*=4
            if lam>1e13: break
        if cost<1e-22: reason="tol"; break
        if lam>1e13: reason="stalled"; break
    B = basis(Xs); gf0 = gf1 = None
    if kind is not None and kind[0] in "rg":
        K, Mb, r = chart_bases(parts, kind, d)
        gf0 = float(np.abs(gf_coords(B0, K, Mb, r, d)[0]).max()); gf1 = float(np.abs(gf_coords(B, K, Mb, r, d)[0]).max())
    return dict(gf0=gf0, gf1=gf1, c0=float(c0), c=float(cost), ratio=float(cost/c0), rho0=rho(B0), rho=rho(B), mx0=mx0, mxpath=mxpath,
                mxend=mx(Xs), iters=it+1, reason=reason, smin=smin(B)), B0, B

if __name__ == "__main__":
    kind, d, n, seed = sys.argv[1], int(sys.argv[2]), int(sys.argv[3]), int(sys.argv[4])
    rng = np.random.default_rng(seed); rows=[]; B0s=[]; Bs=[]; t0=time.time()
    for i in range(n):
        res, B0, B = run(chart(kind,d,rng), rng, kind=kind); res["found"] = bool(res["rho"]<1e-6 and res["smin"]>1e-4)
        rows.append(res); B0s.append(B0); Bs.append(B)
    np.savez(os.path.join(here, f"track_{kind}_{d}.npz"), rows=json.dumps(rows), B0=np.array(B0s), B=np.array(Bs))
    rh = np.array([x["rho"] for x in rows]); g = np.array([x["mxend"]/x["mx0"] for x in rows])
    print(json.dumps(dict(kind=kind,d=d,starts=n,seed=seed,found=sum(x["found"] for x in rows),rho_min=float(rh.min()),
        rho_med=float(np.median(rh)),growth_med=float(np.median(g)),growth_max=float(g.max()),secs=round(time.time()-t0))), flush=True)
