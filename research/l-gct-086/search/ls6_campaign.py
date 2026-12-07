
import os
os.environ["OMP_NUM_THREADS"]="1"; os.environ["OPENBLAS_NUM_THREADS"]="1"; os.environ["MKL_NUM_THREADS"]="1"; os.environ["VECLIB_MAXIMUM_THREADS"]="1"
import numpy as np, sys, json, time, importlib.util
from math import comb
spec = importlib.util.spec_from_file_location("lsf", os.path.join(os.path.dirname(__file__), "lsfind.py"))
lsf = importlib.util.module_from_spec(spec); spec.loader.exec_module(lsf)
N4 = 4

def E(i,j):
    m = np.zeros((4,4)); m[i,j] = 1; return m.reshape(-1)
# doubly centred basis (9) and totals basis (6), real
DCB = np.array([E(i,j)-E(i,3)-E(3,j)+E(3,3) for i in range(3) for j in range(3)], dtype=complex)
MB = np.array([np.outer(np.eye(4)[i]-np.eye(4)[3], np.ones(4)).reshape(-1) for i in range(3)] +
              [np.outer(np.ones(4), np.eye(4)[j]-np.eye(4)[3]).reshape(-1) for j in range(3)], dtype=complex)

def cmix(n, rng):
    Q,_ = np.linalg.qr(rng.normal(size=(n,n)) + 1j*rng.normal(size=(n,n))); return Q

def solve_chart(base, dirs, rng, iters=500, tol=1e-22):
    """basis = base + X @ dirs; drive sigma_2..sigma_4 to zero on random members."""
    d = base.shape[0]; M = dirs.shape[0]
    S = int(1.6*comb(d+N4-1, N4)) + 10
    U = rng.normal(size=(S,d)) + 1j*rng.normal(size=(S,d))
    X = (rng.normal(size=(d,M)) + 1j*rng.normal(size=(d,M)))*0.7
    lam = 1e-2
    def resid(X):
        t = (U @ (base + X @ dirs)).reshape(S,4,4)
        return lsf.sig_batch(t)[:,2:], t
    r,t = resid(X); cost = np.vdot(r,r).real
    for it in range(iters):
        G = lsf.grad_batch(t)[:,2:]
        Gf = G.reshape(S,3,16) @ dirs.T
        J = (Gf[:,:,None,:] * U[:,None,:,None]).reshape(S*3, d*M)
        rv = r.reshape(-1); JH = J.conj().T; A = JH@J; g = JH@rv
        while True:
            try:
                dx = np.linalg.solve(A + lam*np.diag(np.diag(A).real+1e-12), -g)
            except np.linalg.LinAlgError:
                lam *= 10; continue
            Xn = X + dx.reshape(d,M); rn,tn = resid(Xn); cn = np.vdot(rn,rn).real
            if cn < cost: X,r,t,cost = Xn,rn,tn,cn; lam = max(lam/3,1e-13); break
            lam *= 4
            if lam > 1e13: break
        if cost < tol or lam > 1e13: break
    return cost, base + X @ dirs

def verify(B, rng, S=300):
    Q,_ = np.linalg.qr(B.T); U = rng.normal(size=(S,B.shape[0])) + 1j*rng.normal(size=(S,B.shape[0]))
    t = (U @ Q.T).reshape(S,4,4); return np.abs(lsf.sig_batch(t)[:,1:]).max()

def run(mode, d, trials, seed, out):
    rng = np.random.default_rng(seed); costs=[]; hits=[]; t0=time.time()
    SZ = np.vstack([MB, DCB])            # 15 x 16, spans the sum-zero matrices
    for tr in range(trials):
        if mode == "free":                # generic chart of Gr(d, sum-zero)
            Gb = cmix(15, rng) @ SZ
            base, dirs = Gb[:d], Gb[d:]
        elif mode == "graph":             # r = 0: L = graph of a map from the totals space into DC
            base, dirs = cmix(6, rng) @ MB, cmix(9, rng) @ DCB
        c, B = solve_chart(base, dirs, rng)
        costs.append(c)
        if c < 1e-10 and verify(B, rng) < 1e-6:
            hits.append(B)
    np.savez(out, costs=np.array(costs), hits=np.array(hits) if hits else np.zeros((0,d,16),complex))
    print(json.dumps(dict(mode=mode,d=d,trials=trials,seed=seed,hits=len(hits),min_cost=float(min(costs)),
        q05=float(np.quantile(costs,0.05)),median=float(np.median(costs)),secs=round(time.time()-t0))), flush=True)

if __name__ == "__main__":
    run(sys.argv[1], int(sys.argv[2]), int(sys.argv[3]), int(sys.argv[4]), sys.argv[5])
