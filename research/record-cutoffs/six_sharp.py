"""Exact upper certificate for six arbitrary cube points in five dimensions."""
from fractions import Fraction as F
from functools import lru_cache, reduce
from itertools import combinations, permutations, product
import json
from pathlib import Path
from math import gcd

J = range(5)
I = range(6)
C = F(69059,100000)
S = tuple(frozenset(((k-1)%5, k, 5)) for k in J)
R = tuple(tuple((k+j)%5 for j in (1,2,3)) for k in J)
D = 100000


def check(ok):
    if not ok:
        raise ValueError("six-state certificate failed")


def nonnegative(a,b):
    """Sign test for a+b sqrt(3) in Z[sqrt(3)]."""
    if b >= 0:
        return a >= 0 or 3*b*b >= a*a
    return a >= 0 and a*a >= 3*b*b


def weight(U, root, scale=1):
    """Four times scale times W, at U = 4 scale u and root = scale sqrt(3)."""
    w = [[int(i != j)*4*scale for i in I] for j in I]
    for i in J:
        j = (i+1)%5
        w[i][j] = w[j][i] = 4*(root-scale)+U[j]
        w[i][5] = w[5][i] = U[i]+U[j]
    return w


def equality_faces():
    """Compute 12G exactly at the full sign matrix and selected deletions."""
    def value(deleted):
        x = [[0 if (i,k) in deleted else (-1 if i in S[k] else 1) for k in J] for i in I]
        U = [x[i][k]+2*x[j][k]+x[h][k] for k,(i,j,h) in enumerate(R)]
        a,b = 0,0
        zero,one = weight(U,0),weight(U,1)
        for i,j in combinations(I,2):
            h = 9+3*sum(x[i][k]*x[j][k] for k in J)
            r = zero[i][j]
            s = one[i][j]-r
            a += r*h-12*s
            b += s*h-4*r
        return a,b
    check(value(set())==(0,0))
    for i in J:
        check(value({(5,i)})==(24,0))
        check(value({(i,(i+2)%5)})==(0,12))
        check(value({(i,(i+4)%5)})==(0,12))
        check(value({(i,i),((i-1)%5,i)})==(0,12))
    print("Equality checks passed at the full corner and 20 deletion corners")


def corners():
    # For each fixed U, minimize column by column. Split 4W into A+B sqrt(3).
    masks = [[[] for _ in J] for _ in J]
    for k in J:
        for y in product(*[(0,-1) if i in S[k] else (0,1) for i in I]):
            i,j,h = R[k]
            masks[k][y[i]+2*y[j]+y[h]].append(y)
    pairs = list(combinations(I,2))
    tight = 0
    for U in product(J, repeat=5):
        A = weight(U,0)
        full = weight(U,1)
        B = [[full[i][j]-A[i][j] for j in I] for i in I]
        a = sum(A[i][j] for i,j in pairs)
        b = sum(B[i][j] for i,j in pairs)
        # Constant term of 12G, using 3c0 = 9-4 sqrt(3).
        v,w = 9*a-12*b, 9*b-4*a
        for k in J:
            best = None
            for y in masks[k][U[k]]:
                s = sum(A[i][j]*y[i]*y[j] for i,j in pairs)
                t = sum(B[i][j]*y[i]*y[j] for i,j in pairs)
                if best is None or nonnegative(best[0]-s,best[1]-t):
                    best = s,t
            v += 3*best[0]
            w += 3*best[1]
        check(nonnegative(v,w))
        tight += (v,w)==(0,0)
    print("Signed corner bound passed for all 3125 choices of U,",tight,"with equality")


def cut(V, direction, threshold, side, index):
    """Intersect a polytope given by homogeneous vertices with one halfspace."""
    def slack(p):
        return side*(threshold.denominator*sum(p[i] for i in direction)
                     -threshold.numerator*sum(p))
    vals = {v:slack(v) for v in V}
    flag = 1 << index
    out = {v: V[v] | (0 if a else flag) for v,a in vals.items() if a >= 0}
    for v,a in vals.items():
        if a <= 0:
            continue
        for w,b in vals.items():
            if b >= 0:
                continue
            common = V[v] & V[w]
            if bin(common).count("1") < 4:
                continue
            if any(u != v and u != w and V[u]&common == common for u in V):
                continue
            z = tuple(a*y-b*x for x,y in zip(v,w))
            g = reduce(gcd,z)
            out[tuple(x//g for x in z)] = common | flag
    return out


def weight_polytope(cols, ordered=False):
    # Start with the six probability-simplex vertices and their active facets.
    V = {tuple(int(i==j) for i in I):63-2**j for j in I}
    constraints = [((i,),C/(5+C)) for i in I]
    if not ordered:
        constraints += [(col,C/2) for col in cols if len(col)==2]
    for i,j in combinations(I,2):
        d = sum((i in col)!=(j in col) for col in cols)
        constraints.append(((i,j),4*C/(10-abs(5-2*d)+C*C+2*C*(d>=3))))
    if ordered:
        # p_i >= p_j iff p_i + sum_{h != j} p_h >= 1.
        for i,j in [(0,h) for h in range(1,5)]+[(1,4)]:
            constraints.append(((i,)+tuple(h for h in I if h!=j),F(1)))
    for k,(indices,rhs) in enumerate(constraints,6):
        V = cut(V,indices,rhs,1,k)
    return V


@lru_cache(None)
def intervals(p):
    """Outward bounds in units of 1/D for each u_k at this normalized vertex."""
    total = sum(p)
    values = []
    for indices in R:
        costs = sorted((F(a,4*p[i]),p[i]) for a,i in zip((1,2,1),indices))
        def lower(need):
            result = F(0)
            for ratio,mass in costs:
                take = min(mass,max(0,need))
                result += take*ratio
                need -= take
            check(need<=0)
            return int(D*result)
        lo = lower(total*C/2)
        hi = D-lower(2*sum(p[i] for i in indices)-total)
        values.append((lo,hi))
    return values


def definite(w,p):
    """Positive pivots of -W on the basis p5 e_i - p_i e5 of p-perp."""
    n = p[5]
    a = [[w[i][5]*p[j]+w[j][5]*p[i]-n*w[i][j] for j in J] for i in J]
    for k in J:
        if a[k][k] <= 0:
            return False
        for i in range(k+1,5):
            for j in range(i,5):
                a[i][j] = a[k][k]*a[i][j]-a[k][i]*a[k][j]
    return True


def negative(V):
    endpoints = [intervals(p) for p in V]
    bounds = [(min(e[k][0] for e in endpoints), max(e[k][1] for e in endpoints))
              for k in J]
    for u in product(*bounds):
        for root in (173205,173206):
            w = weight(tuple(4*v for v in u),root,D)
            if not all(definite(w,p) for p in V):
                return False
    return True


def verify(V, depth=0):
    if negative(V):
        return 1,len(V)
    check(depth<25)
    def split_key(indices):
        vals = [F(sum(p[i] for i in indices),sum(p)) for p in V]
        size = (max(vals)-min(vals))*(5 if len(indices)==3 else 4)
        return size, round(500*(min(vals)+max(vals)))
    direction = max([(i,) for i in I]+list(R),key=lambda t:split_key(t)[0])
    threshold = F(split_key(direction)[1],1000)
    cuts = [cut(V,direction,threshold,s,32+depth) for s in (-1,1)]
    check(all(cuts))
    sums = [verify(W,depth+1) for W in cuts]
    return tuple(map(sum,zip(*sums)))


def fixed_box(cols, V, tree, box):
    """Check a binary partition of the 30 magnitudes, including both cut faces."""
    check(type(tree) is list)
    if len(tree)==3:
        j,left,right = tree
        check(type(j) is int and 0<=j<30)
        l,h = box[j]
        mid = (l+h)/2
        def child(t,interval):
            return fixed_box(cols,V,t,box[:j]+[interval]+box[j+1:])
        return child(left,(l,mid))+child(right,(mid,h))
    pairs = list(combinations(I,2))
    check(len(tree)==15 and all(type(w) is int and w>0 for w in tree))
    W = [[0]*6 for _ in I]
    for (i,j),w in zip(pairs,tree):
        W[i][j] = W[j][i] = w
    check(all(definite(W,p) for p in V))
    # All endpoints are dyadic. Use a common denominator for integer dot products.
    den = max(a.denominator for interval in box for a in interval)
    def minimum(k):
        entries = [tuple(int(a*den)*(-1 if i in cols[k] else 1)
                         for a in box[5*i+k]) for i in I]
        return min(sum(w*y[i]*y[j] for (i,j),w in zip(pairs,tree))
                   for y in product(*entries))
    check(all(den % a.denominator == 0 for interval in box for a in interval))
    check(C*den**2*sum(tree)+sum(minimum(k) for k in J)>0)
    return 1


def orbits():
    """Generate all sign patterns modulo column flips and permutations of both axes."""
    all_rows = frozenset(I)
    cols = [frozenset(s) for n in (2,3) for s in combinations(I,n) if n==2 or 0 in s]
    index = {s:i for i,s in enumerate(cols)}
    def key(s):
        return index[s if s in index else all_rows-s]
    transforms = [[key(frozenset(perm[i] for i in s)) for s in cols]
                  for perm in permutations(I)]
    cycle = tuple(sorted(map(key,S)))
    seen = set()
    data = json.loads(Path(__file__).with_name("six_sharp.json").read_text())
    empty = boxes = leaves = cycles = 0
    for rep in combinations(range(len(cols)),5):
        if rep in seen:
            continue
        orbit = {tuple(sorted(perm[j] for j in rep)) for perm in transforms}
        check(rep in orbit and not seen.intersection(orbit))
        seen.update(orbit)
        if cycle in orbit:
            cycles += 1
            continue
        pattern = [cols[j] for j in rep]
        V = weight_polytope(pattern)
        if not V:
            empty += 1
            continue
        label = ",".join("".join(map(str,sorted(s))) for s in pattern)
        leaves += fixed_box(pattern,V,data.pop(label),[(F(0),F(1))]*30)
        boxes += 1
    check(not data and cycles==1 and len(seen)==53130)
    print("Checked",len(seen),"patterns in",empty+boxes+cycles,"orbits")
    print(empty,"empty weight polytopes,",boxes,"orbits with",leaves,"boxes, one cycle orbit")


def main():
    check((3-C)**2>F(16,3))
    check(173205**2<3*D**2<173206**2)
    check(C/(5+C)>F(121,1000))
    check(min(4*C/(10-abs(5-2*d)+C*C+2*C*(d>=3)) for d in (0,2,4))>F(291,1000))
    check(2*F(291,1000)+F(121,1000)>1-C/2)
    check(5*F(291,2000)>1-C/2)
    orbits()
    corners()
    equality_faces()
    V = weight_polytope(S,ordered=True)
    check(V)
    count,vertices = verify(V)
    print("Negative restrictions passed on",count,"cells with",vertices,"vertex occurrences")


if __name__ == "__main__":
    main()
