"""Route A of the two-sheet question: does the joint statement hold for any radial weights?

THE JOINT STATEMENT. L_E u = lam u, L_I^T v = lam v, triP(u + v) = 0, lam != 0 imply u = v = 0.
In density form (taper_probe.py, `pencil`): K_E x = lam M_E x, K_I y = lam M_I y, and the sensor
reads the raw values u = M_E x, v = M_I y. A blind pair is a nonzero (x, y) in the kernel of the
stacked matrix  [lam M_E - K_E, 0; 0, lam M_I - K_I; S M_E, S M_I],  S the n x N matrix of triP.

The weights. Ring weight r_k (the grid has r_k = 2k + 1), face weight f_k between rings k, k + 1
(the grid has f_k = 2k + 2). The interior sheet uses the same sequences in q.

KILL RULE, FIXED BEFORE THE FIRST RUN. Route A in its weight-free form (an argument from the
graph, the sensor, the ring weights and positivity of the face weights, not their values) is
closed at the first size with positive weights, grid rings, and a rational lam != 0 at which the
stacked matrix has a kernel vector with x != 0 and y != 0. Decided by exact rank over Q
(fractions only). Control: the same lam with the grid's own faces must have full rank.

Also recorded (not a kill of the joint statement, a boundary of the hypotheses): weights at which
a single sheet is already blind, rank 2N - 2.

Run:  python3 engine/arena/certs/s2/joint_weights.py       (standard library only; instant)
"""
from fractions import Fraction as Fr


def pencil(n, which, r, f):
    cs = [(p, q) for p in range(n) for q in range(p + 1)]
    ix = {c: i for i, c in enumerate(cs)}
    N = len(cs)
    M = [0] * N
    K = [[0] * N for _ in range(N)]
    for (p, q) in cs:
        i = ix[(p, q)]
        k = p if which == "E" else q
        M[i] = (1 if p == q else 2) * r[k]
        nb = []
        if which == "E":
            if p + 1 < n: nb.append((f[p], (p + 1, q)))
            if q < p: nb.append((f[p - 1], (p - 1, q)))
            if q + 1 <= p: nb.append((r[p], (p, q + 1)))
            if 0 < q: nb.append((r[p], (p, q - 1)))
        else:
            if p + 1 < n: nb.append((r[q], (p + 1, q)))
            if q < p: nb.append((r[q], (p - 1, q)))
            if q + 1 <= p: nb.append((f[q], (p, q + 1)))
            if 0 < q: nb.append((f[q - 1], (p, q - 1)))
        for w, c in nb:
            K[i][ix[c]] += 2 * w
            K[i][i] -= 2 * w
    return cs, M, K


def stacked(n, r, f, lam):
    cs, ME, KE = pencil(n, "E", r, f)
    _, MI, KI = pencil(n, "I", r, f)
    N = len(cs)
    A = [[Fr(0)] * (2 * N) for _ in range(2 * N + n)]
    for i in range(N):
        for j in range(N):
            A[i][j] = Fr((lam * ME[i] if i == j else 0) - KE[i][j])
            A[N + i][N + j] = Fr((lam * MI[i] if i == j else 0) - KI[i][j])
    for i, (p, q) in enumerate(cs):
        for k in (p, q):
            A[2 * N + k][i] += Fr(ME[i], 2)
            A[2 * N + k][N + i] += Fr(MI[i], 2)
    return A, N


def kernel(A, cols):
    """Reduced row echelon form over Q; returns (rank, basis of the kernel)."""
    A = [row[:] for row in A]
    piv, r = [], 0
    for c in range(cols):
        pr = next((i for i in range(r, len(A)) if A[i][c] != 0), None)
        if pr is None:
            continue
        A[r], A[pr] = A[pr], A[r]
        inv = 1 / A[r][c]
        A[r] = [x * inv for x in A[r]]
        for i in range(len(A)):
            if i != r and A[i][c] != 0:
                m = A[i][c]
                A[i] = [a - m * b for a, b in zip(A[i], A[r])]
        piv.append(c)
        r += 1
    free = [c for c in range(cols) if c not in piv]
    basis = []
    for fc in free:
        v = [Fr(0)] * cols
        v[fc] = Fr(1)
        for i, pc in enumerate(piv):
            v[pc] = -A[i][fc]
        basis.append(v)
    return r, basis


def show(label, n, r, f, lam):
    A, N = stacked(n, r, f, lam)
    rank, basis = kernel(A, 2 * N)
    print(f"{label}: n = {n}, rings {r}, faces {f}, lam = {lam}: stacked rank {rank} of {2 * N}")
    for v in basis:
        x, y = v[:N], v[N:]
        print(f"   x = {[str(t) for t in x]}")
        print(f"   y = {[str(t) for t in y]}")
        print(f"   x != 0: {any(x)}, y != 0: {any(y)}")
    return rank, basis, N


print("Route A, weight-free form")
rank, basis, N = show("witness", 3, [1, 3, 5], [3, 3], -2)
killed = any(any(v[:N]) and any(v[N:]) for v in basis)
rank_c, _, _ = show("control (grid faces)", 3, [1, 3, 5], [2, 4], -2)
print(f"control has full rank: {rank_c == 2 * N}")
print("VERDICT:", "weight-free Route A KILLED at n = 3" if killed and rank_c == 2 * N else "not killed")
print()
print("Boundary of the hypotheses: two equal rings make each sheet blind on its own")
show("single-sheet failure", 3, [2, 4, 4], [3, 4], -6)
