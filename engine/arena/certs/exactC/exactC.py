#!/usr/bin/env python3
"""EXACT (over Q, fractions.Fraction) cumulative Krylov observability ranks, CORRECTED.

Hosts/sensor/generator come READ-ONLY from the sealed arena:
  /Users/will/Developer/obelisk-v5/arena/{hosts.py,evaluate.py}
  h = hosts.Cone3D(n) | hosts.Cone3DExactArea(n)     N = n(n+1) sites
  L = evaluate.generator(h, g)                        du/dt = L u, Fraction entries
  R = evaluate.fine_pooled(h)                         n x N, x-bin and y-bin each weight 1/2

Cumulative Krylov accumulation (the CORRECTED scheme, as in obelisk-target/observe.py krylov()):
one single row-echelon basis W over Q; at each step k add ALL rows of the block R L^k to W
(keep W in reduced row echelon form); rank_k = |W| after absorbing block k. Loop until rank
stops growing (no new pivot) or rank = N, with a hard cap k_max = N and a per-case wall-clock
cap. Cross-check: at every step the basis size is also compared with evaluate.rank(stack of
all blocks so far) -- they must agree exactly (asserted); this guards against the duplicated-
pivot bug found in obelisk-target/exactA/exact_krylov.py.

Rank over Q is exact: no modulus, no floats. (Sanity cross-check mod two primes available via
--modcheck; ranks over Q and mod p must agree since entries are rationals with denominators
coprime to both primes... only claimed as a consistency check, not used for the reported rank.)

Cases (default): Cone3D g=0 n=4,5,6,7,8 (N=20..72); Cone3D g=F(1) n=4,5,6;
Cone3DExactArea g=0 n=4..8. Per-case wall cap default 300 s.

Writes: results_exactC.json in the output dir (first writable of $EXACTC_OUT, /tmp/exactC,
~/Developer/obelisk-target/exactC). Prints a table to stdout.

Usage: python3 exactC.py [--cases spec] [--cap SECONDS] [--outdir DIR] [--modcheck]
  spec examples: "cone:4-8:0"  "cone:4,5,6:1"  "area:4-8:0"
"""
import json
import os
import signal
import sys
import time
from fractions import Fraction as F
from pathlib import Path

ARENA = str(Path(__file__).resolve().parents[2])
sys.path.insert(0, ARENA)
import hosts as H   # noqa: E402  (read-only import of the sealed arena)
import evaluate as E  # noqa: E402

PRIMES = (1000003, 999983)


# ------------------------------------------------------------------ exact echelon over Q
class Timeout(Exception):
    pass


def _alarm(signum, frame):
    raise Timeout()


class QBasis:
    """Reduced row-echelon basis over Q. rows: list of (pivot_col, row list), kept sorted by
    pivot, each row normalised to pivot 1 and zero at every other known pivot column."""

    def __init__(self, ncols):
        self.ncols = ncols
        self.rows = []   # list of [pivot, row]

    def _reduce(self, v):
        for p, r in self.rows:
            if v[p]:
                f = v[p]
                v = [x - f * y for x, y in zip(v, r)]
        return v

    def add(self, v):
        """Add one row; return True if it introduced a new pivot."""
        v = list(v)
        v = self._reduce(v)
        piv = next((i for i, x in enumerate(v) if x), None)
        if piv is None:
            return False
        inv = F(1) / v[piv]
        v = [x * inv for x in v]
        # eliminate the new pivot column from all existing rows (RREF maintenance)
        newrows = []
        for p, r in self.rows:
            if r[piv]:
                f = r[piv]
                r = [x - f * y for x, y in zip(r, v)]
            newrows.append([p, r])
        newrows.append([piv, v])
        newrows.sort(key=lambda t: t[0])
        self.rows = newrows
        return True

    def __len__(self):
        return len(self.rows)


def mm(A, B):
    Bt = list(zip(*B))
    return [[sum(x * y for x, y in zip(row, col) if x and y) for col in Bt] for row in A]


def krylov_exact(L, R, N, kmax=None, cap=None, check_stack=False):
    """Cumulative ranks of span{R, RL, ..., RL^k} over Q, one echelon basis, corrected.

    Returns dict with ranks (list of (k, rank)), final_rank, stopped_reason, seconds.
    """
    if kmax is None:
        kmax = N
    t0 = time.time()
    W = QBasis(N)
    ranks = []
    block = [list(r) for r in R]          # rows of R L^k
    stack = []                            # only used if check_stack
    k = 0
    reason = "kmax"
    while k <= kmax:
        added = 0
        for v in block:
            if W.add(v):
                added += 1
        rk = len(W)
        ranks.append((k, rk))
        if check_stack:
            stack.extend(block)
            r_stack = E.rank([list(r) for r in stack])
            assert r_stack == rk, f"basis/stack disagree at k={k}: {rk} vs {r_stack}"
        if cap is not None and time.time() - t0 > cap:
            reason = "cap"
            break
        if rk == N:
            reason = "full"
            break
        if k >= 1 and rk == ranks[-2][1]:
            reason = "stalled"
            break
        block = mm(block, L)
        k += 1
    return {"ranks": ranks, "final_rank": ranks[-1][1], "reason": reason,
            "seconds": time.time() - t0}


def krylov_mod(L, R, p, kmax=None):
    """Consistency cross-check only: same cumulative staircase mod p (numpy)."""
    import numpy as np

    def modmat(A):
        return np.array([[(x.numerator % p) * pow(int(x.denominator) % p, -1, p) % p
                          for x in row] for row in A], dtype=np.int64)
    if kmax is None:
        kmax = len(R) + len(L)
    Lm, B = modmat(L), modmat(R)
    N = Lm.shape[0]
    rows, piv = [], []

    def add(v):
        v = v.copy() % p
        for r, c in zip(rows, piv):
            if v[c]:
                v = (v - v[c] * r) % p
        nz = v.nonzero()[0]
        if len(nz) == 0:
            return False
        c = int(nz[0])
        v = (v * pow(int(v[c]), -1, p)) % p
        rows.append(v)
        piv.append(c)
        return True

    ranks = []
    block = B
    k = 0
    while k <= kmax:
        for v in block:
            add(v)
        ranks.append(len(rows))
        if len(ranks) > 1 and ranks[-1] == ranks[-2] or ranks[-1] == N:
            break
        block = (block @ Lm) % p
        k += 1
    return ranks


# ------------------------------------------------------------------ cases
def run_case(maker, n, g, cap, modcheck=False, check_stack=True):
    h = maker(n)
    N = len(h.sites)
    L = E.generator(h, g, transport=bool(h.links))
    R = E.fine_pooled(h)
    t0 = time.time()
    res = krylov_exact(L, R, N, cap=cap, check_stack=check_stack)
    res.update({"host": h.name, "n": n, "g": str(g), "N": N,
                "ranks_by_k": {str(k): rk for k, rk in res["ranks"]},
                "blind": N - res["final_rank"],
                "total_seconds": round(time.time() - t0, 3),
                "case_seconds": round(res["seconds"], 3)})
    if modcheck:
        res["mod_check"] = {str(p): krylov_mod(L, R, p) for p in PRIMES}
    return res


def formula(n, k):
    return min(n + k * (n - 1), n * (n + 1))


def parse_cases(specs):
    cases = []
    for spec in specs:
        host, ns, g = spec.split(":")
        g = F(g)
        maker = {"cone": H.Cone3D, "area": H.Cone3DExactArea}[host]
        if "-" in ns:
            a, b = ns.split("-")
            rng = range(int(a), int(b) + 1)
        else:
            rng = [int(x) for x in ns.split(",")]
        for n in rng:
            cases.append((maker, n, g))
    return cases


def main():
    raw = sys.argv[1:]
    cap = 300.0
    if "--cap" in raw:
        i = raw.index("--cap")
        cap = float(raw[i + 1])
        del raw[i:i + 2]
    modcheck = "--modcheck" in raw
    specs = [a for a in raw if not a.startswith("--")]
    if not specs:
        specs = ["cone:4-8:0", "cone:4,5,6:1", "area:4-8:0"]
    cases = parse_cases(specs)

    outdir = os.environ.get("EXACTC_OUT")
    if not outdir:
        for cand in ("/tmp/exactC", str(Path.home() / "Developer/obelisk-target/exactC")):
            try:
                Path(cand).mkdir(parents=True, exist_ok=True)
                outdir = cand
                break
            except Exception:
                pass
    outdir = Path(outdir)

    signal.signal(signal.SIGALRM, _alarm)
    results = []
    for maker, n, g in cases:
        N = n * (n + 1)
        print(f"\n=== {maker.__name__}(n={n})  g={g}  N={N}  cap={cap:.0f}s ===", flush=True)
        t0 = time.time()
        signal.alarm(int(cap) + 5)
        try:
            res = run_case(maker, n, g, cap=cap, modcheck=modcheck)
            res["status"] = "ok"
        except Timeout:
            res = {"host": maker.__name__, "n": n, "g": str(g), "N": N, "status": "TIMEOUT",
                   "total_seconds": round(time.time() - t0, 3)}
        finally:
            signal.alarm(0)
        results.append(res)
        if res.get("status") == "ok":
            ranks = res["ranks_by_k"]
            ks = sorted(int(k) for k in ranks)
            rlist = [ranks[str(k)] for k in ks]
            ok_formula = all(rk == formula(n, k) for k, rk in zip(ks, rlist))
            ok_kn = all(rk == min((k + 1) * n, N) for k, rk in zip(ks, rlist))
            res["equals_min(n+k(n-1),n(n+1))"] = ok_formula
            res["equals_min((k+1)n,N)"] = ok_kn
            print(f"  ranks by k: {rlist}", flush=True)
            print(f"  final rank={res['final_rank']}  blind={res['blind']}  "
                  f"stopped={res['reason']}  time={res['case_seconds']:.2f}s", flush=True)
            print(f"  == min(n+k(n-1),n(n+1)) for all k: {ok_formula}   "
                  f"== min((k+1)n,N) for all k: {ok_kn}", flush=True)
            if modcheck:
                agree = all(res["mod_check"][str(p)] == rlist[:len(res['mod_check'][str(p)])]
                            for p in PRIMES)
                print(f"  mod-check primes agree with Q ranks over computed range: {agree}",
                      flush=True)
        else:
            print(f"  {res['status']} after {res['total_seconds']}s", flush=True)
        out = outdir / "results_exactC.json"
        out.write_text(json.dumps({"cap": cap, "cases": results}, indent=1, default=str) + "\n")
    print(f"\nwrote {outdir / 'results_exactC.json'}")


if __name__ == "__main__":
    main()
