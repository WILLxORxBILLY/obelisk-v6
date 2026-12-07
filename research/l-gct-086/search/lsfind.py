
import numpy as np, time, sys, json

def sig_batch(t):
    """t: (S,p,q) complex. returns (S, min(p,q)+1): sigma_k."""
    S,p,q = t.shape
    f = np.zeros((S, 1<<q), dtype=complex); f[:,0] = 1
    masks_with = [[m for m in range(1<<q) if m>>j & 1] for j in range(q)]
    for i in range(p):
        g = f.copy()
        for j in range(q):
            mw = np.array(masks_with[j]); 
            g[:, mw] += t[:, i, j][:,None] * f[:, mw ^ (1<<j)]
        f = g
    K = min(p,q)
    pc = np.array([bin(m).count('1') for m in range(1<<q)])
    out = np.zeros((S,K+1), dtype=complex)
    for k in range(K+1):
        out[:,k] = f[:, pc==k].sum(axis=1)
    return out

def grad_batch(t):
    """returns G: (S, K+1, p, q): d sigma_k / d t_ij = sigma_{k-1}(minor ij)."""
    S,p,q = t.shape; K=min(p,q)
    G = np.zeros((S,K+1,p,q), dtype=complex)
    for i in range(p):
        ri = [a for a in range(p) if a!=i]
        for j in range(q):
            cj = [b for b in range(q) if b!=j]
            s = sig_batch(t[:, ri][:, :, cj]) if (p>1 and q>1) else np.ones((S,1),dtype=complex)
            G[:,1:1+s.shape[1],i,j] = s[:, :K]
    return G

def sumzero_basis(p,q,rng):
    N=p*q
    A = rng.normal(size=(N,N)) + 1j*rng.normal(size=(N,N))
    A[:,0] = 1
    Q,_ = np.linalg.qr(A)           # first column prop. to all-ones
    return Q[:,1:].T.conj().copy()  # (N-1, N) rows orthonormal, each orthogonal to ones (Hermitian) 

def solve(p,q,d,rng,iters=400,S=None,tol=1e-11,verbose=False):
    """search a d-dim level space of p x q matrices. chart: t = u [I | X] Gb."""
    N=p*q; K=min(p,q); M=N-1-d
    Gb = sumzero_basis(p,q,rng)                      # generic unitary chart of the sum-zero space
    # make rows exactly sum-zero in the bilinear sense: Q's columns orth to ones under Hermitian product; ones is real so sum = 0.
    if S is None:
        from math import comb
        S = int(1.6*comb(d+K-1,K))+10
    U = rng.normal(size=(S,d)) + 1j*rng.normal(size=(S,d))
    X = (rng.normal(size=(d,M)) + 1j*rng.normal(size=(d,M)))*0.7
    lam = 1e-2
    def resid(X):
        Bm = np.hstack([np.eye(d), X]) @ Gb          # (d,N)
        t = (U @ Bm).reshape(S,p,q)
        return sig_batch(t)[:,2:], t
    r,t = resid(X); cost = np.vdot(r,r).real
    for it in range(iters):
        G = grad_batch(t)[:,2:]                      # (S,K-1,p,q)
        Gf = G.reshape(S,K-1,N) @ Gb[d:].T           # (S,K-1,M): <grad, G_{d+b}> (bilinear)
        J = (Gf[:,:,None,:] * U[:,None,:,None]).reshape(S*(K-1), d*M)
        rv = r.reshape(-1)
        JH = J.conj().T; A = JH@J; g = JH@rv
        while True:
            try:
                dx = np.linalg.solve(A + lam*np.diag(np.diag(A).real+1e-12), -g)
            except np.linalg.LinAlgError:
                lam*=10; continue
            Xn = X + dx.reshape(d,M)
            rn,tn = resid(Xn); cn = np.vdot(rn,rn).real
            if cn < cost:
                X,r,t,cost = Xn,rn,tn,cn; lam = max(lam/3,1e-12); break
            lam *= 4
            if lam>1e12: break
        if cost < tol or lam>1e12: break
    Bm = np.hstack([np.eye(d), X]) @ Gb
    return cost, Bm, it

def verify(Bm,p,q,rng,S=400):
    d=Bm.shape[0]
    Q,_ = np.linalg.qr(Bm.T)        # orthonormalise the basis
    U = rng.normal(size=(S,d)) + 1j*rng.normal(size=(S,d))
    t = (U @ Q.T).reshape(S,p,q)
    return np.abs(sig_batch(t)[:,1:]).max()

if __name__=="__main__":
    p,q,d,trials,seed = map(int, sys.argv[1:6]); out = sys.argv[6]
    rng = np.random.default_rng(seed); t0=time.time(); hits=[]; costs=[]
    for tr in range(trials):
        c,Bm,it = solve(p,q,d,rng)
        costs.append(c)
        if c<1e-11:
            v = verify(Bm,p,q,rng)
            if v<1e-6: hits.append(Bm)
        if (tr+1)%max(1,trials//10)==0:
            print(f"p={p} q={q} d={d} trials={tr+1} hits={len(hits)} min_cost={min(costs):.2e} median={np.median(costs):.2e} t={time.time()-t0:.0f}s", flush=True)
    np.save(out, np.array(hits) if hits else np.zeros((0,d,p*q),dtype=complex))
    print("DONE", json.dumps(dict(p=p,q=q,d=d,trials=trials,hits=len(hits),min_cost=float(min(costs)),median_cost=float(np.median(costs)))), flush=True)
