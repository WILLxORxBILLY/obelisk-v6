"""Brute elimination at n = 3 (closed route, witness with elim3.wl): the two sheets' polynomials
for rings (1, a, b) with averaged faces, and the degree of Res_lam(f_E, f_I) and its factors.
Exact (SymPy). Output in elim3_sheets.log. Run: python3 engine/arena/certs/s2/elim3_sheets.py
"""
import sympy as sp, time
lam, a, b = sp.symbols('lam a b')
n = 3
r = [sp.Integer(1), a, b]; f = [(r[0]+r[1])/2, (r[1]+r[2])/2]
cs = [(p, q) for p in range(n) for q in range(p + 1)]; ix = {c: i for i, c in enumerate(cs)}; N = len(cs)
def pencil(which):
    M = [0]*N; K = [[0]*N for _ in range(N)]
    for (p, q) in cs:
        i = ix[(p, q)]; k = p if which == "E" else q
        M[i] = (1 if p == q else 2) * r[k]; nb = []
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
            K[i][ix[c]] += 2*w; K[i][i] -= 2*w
    return M, K
S = sp.zeros(n, N)
for (p, q), i in ix.items(): S[p, i] += sp.Rational(1, 2); S[q, i] += sp.Rational(1, 2)
out = {}
for w in "EI":
    M, K = pencil(w)
    A = sp.Matrix(N, N, lambda i, j: (lam*M[i] if i == j else 0) - K[i][j])
    t0 = time.time()
    fpoly = sp.factor(sp.cancel(A.det()/lam))
    adj = A.adjugate()
    reads = []
    for c in (0, N-1):
        x = adj[:, c]
        reads.append([sp.expand(sum(S[k, i]*M[i]*x[i] for i in range(N))) for k in range(n)])
    out[w] = (fpoly, reads)
    print(w, "f has degree", sp.Poly(fpoly, lam).degree(), "in lam")
for cE in range(2):
    for cI in range(2):
        sE, sI = out['E'][1][cE], out['I'][1][cI]
        P = sp.factor(sE[0]*sI[1] - sE[1]*sI[0])
        print(f"cols {cE},{cI}: P has total degree", sp.Poly(P, lam, a, b).total_degree(), " factors:", [sp.Poly(g, lam, a, b).total_degree() for g, _ in sp.factor_list(P)[1]])

fE = sp.Poly(sp.cancel(out['E'][0] / b), lam)
fI = sp.Poly(out['I'][0], lam)
R1 = sp.Poly(sp.resultant(fE, fI), a, b)
print("Res_lam(f_E, f_I): total degree", R1.total_degree())
for g, e in sp.factor_list(R1.as_expr())[1]:
    P = sp.Poly(g, a, b)
    print("  factor of degree", P.degree(a), "in a,", P.degree(b), "in b, multiplicity", e, ":", g if P.total_degree() <= 2 else "...")
