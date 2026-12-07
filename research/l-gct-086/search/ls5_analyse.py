
import os
os.environ["OMP_NUM_THREADS"]="1"; os.environ["OPENBLAS_NUM_THREADS"]="1"; os.environ["VECLIB_MAXIMUM_THREADS"]="1"
import numpy as np, sys, json, time, importlib.util
here = os.path.dirname(__file__)
spec = importlib.util.spec_from_file_location("camp", os.path.join(here, "ls6_campaign.py"))
camp = importlib.util.module_from_spec(spec); spec.loader.exec_module(camp)
lsf = camp.lsf; DCB = camp.DCB; MB = camp.MB
SZ = np.vstack([MB, DCB])
ROWC = np.array([ (lambda m: m.reshape(-1))(np.outer(np.eye(4)[i], np.eye(4)[j]-np.eye(4)[3])) for i in range(4) for j in range(3)], dtype=complex)  # row sums 0: 12
COLC = np.array([ (lambda m: m.reshape(-1))(np.outer(np.eye(4)[i]-np.eye(4)[3], np.eye(4)[j])) for i in range(3) for j in range(4)], dtype=complex)  # col sums 0: 12

def rank(A, tol=1e-8):
    s = np.linalg.svd(A, compute_uv=False); return int((s > tol*s[0]).sum())

def inter(B, C):
    return B.shape[0] + C.shape[0] - rank(np.vstack([B, C]))

def null(A, tol=1e-8):
    u,s,vh = np.linalg.svd(A); k = int((s > tol*s[0]).sum()); return vh[k:].conj()   # rows: null vectors (A v = 0)

def analyse(B, rng, S=80):
    d = B.shape[0]
    Q,_ = np.linalg.qr(B.T); B = Q.T                       # orthonormal basis rows (Hermitian)
    U = rng.normal(size=(S,d)) + 1j*rng.normal(size=(S,d))
    t = (U @ B).reshape(S,4,4)
    G = lsf.grad_batch(t)[:,2:].reshape(S*3,16)           # d sigma_k / dt, k = 2,3,4 (bilinear pairing)
    # first-order extension: v in sum-zero with <G, v> = 0
    A = np.vstack([G, np.ones((1,16))])
    nv = null(A)                                           # contains L
    e1 = nv.shape[0] - d
    # tangent dimension of the variety of d-dim level spaces at L: psi in Hom(L, Z/L)
    Comp = null(np.vstack([B.conj(), np.ones((1,16))]))   # complement of L inside sum-zero (Hermitian-orth)
    Comp = Comp[:15-d]
    Gr = lsf.grad_batch(t)[:,2:]                           # (S,3,4,4)
    Gf = Gr.reshape(S,3,16) @ Comp.T                       # (S,3,15-d)
    Jt = (Gf[:,:,None,:] * U[:,None,:,None]).reshape(S*3, d*(15-d))
    tang = d*(15-d) - rank(Jt)
    return dict(r=inter(B, DCB), rowc=inter(B, ROWC), colc=inter(B, COLC), e1=e1, tang=tang)

if __name__ == "__main__":
    n, seed, out = int(sys.argv[1]), int(sys.argv[2]), sys.argv[3]
    rng = np.random.default_rng(seed); res = []; t0 = time.time(); tries = 0
    while len(res) < n:
        tries += 1
        Gb = camp.cmix(15, rng) @ SZ
        c, B = camp.solve_chart(Gb[:5], Gb[5:], rng)
        if c < 1e-10 and camp.verify(B, rng) < 1e-6:
            a = analyse(B, rng); a["cost"] = float(c); res.append(a)
    json.dump(res, open(out, "w"))
    from collections import Counter
    print(json.dumps(dict(found=len(res), tries=tries, secs=round(time.time()-t0),
        types=Counter((a["r"],a["rowc"],a["colc"],a["e1"],a["tang"]) for a in res).most_common())), flush=True)
