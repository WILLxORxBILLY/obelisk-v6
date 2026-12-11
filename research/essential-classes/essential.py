"""Classes on (Z/2)^n, over Q/Z, that vanish on every proper subgroup.

A degree-d class over Q/Z is its mod-2 image under Sq^1 in degree d + 1 of F2[x1..xn]; restriction
to the subgroup ker l is the quotient by the linear form l. For each n and d this counts the classes
(the dimension of im Sq^1 in degree d + 1) and those killed by every restriction to an index-2
subgroup. Exact F2 linear algebra; no floating point.
"""
# Exact F2 linear algebra in F2[x1..xn]: which degree-(d+1) classes in im Sq1 vanish on every
# index-2 subgroup (restriction to ker l = quotient by l)?  Monomials as exponent tuples.
import itertools, sys
def monos(n,d):
    if n==1: yield (d,); return
    for k in range(d+1):
        for r in monos(n-1,d-k): yield (k,)+r
def sq1_mono(m):  # derivation, Sq1 x = x^2: Sq1 x^k = k x^{k+1}
    out={}
    for i,k in enumerate(m):
        if k%2:
            t=list(m); t[i]+=1; t=tuple(t); out[t]=out.get(t,0)^1
    return {k for k,v in out.items() if v}
def rank(rows):
    rows=[r for r in rows if r]; piv={}
    basis=[]
    for r in rows:
        r=set(r)
        while r:
            p=max(r)
            if p in piv: r^=piv[p]
            else: piv[p]=r; basis.append(r); break
    return basis
def restrict(poly,n,l):
    # substitute x_j = sum of others along l: pick pivot j (largest index with l_j=1), x_j = sum_{i!=j, l_i} x_i
    j=max(i for i in range(n) if l[i]); others=[i for i in range(n) if l[i] and i!=j]
    res={}
    for m in poly:
        # expand (sum others)^{m_j} over F2: multinomial mod 2
        terms={tuple(0 for _ in range(n)):1}
        for _ in range(m[j]):
            new={}
            for t in terms:
                for o in others:
                    u=list(t); u[o]+=1; u=tuple(u); new[u]=new.get(u,0)^1
            terms={k:1 for k,v in new.items() if v}
        base=list(m); base[j]=0
        for t in terms:
            u=tuple(base[i]+t[i] for i in range(n)); res[u]=res.get(u,0)^1
    return frozenset(k for k,v in res.items() if v)
def essential_dim(n,D):  # dim of {f in im Sq1, degree D : f|ker l = 0 for all l}
    img=rank([sq1_mono(m) for m in monos(n,D-1)])
    if not img: return 0,0
    ls=[l for l in itertools.product([0,1],repeat=n) if any(l)]
    # kernel of restriction map on span(img): solve via combos
    cols=[]
    for b in img:
        v=set()
        for li,l in enumerate(ls):
            for mono in restrict(b,n,l): v^={(li,mono)}
        cols.append(v)
    # dim kernel = len(img) - rank(cols)
    return len(img), len(img)-len(rank(cols))
for n in (2,3,4):
    for d in range(1, (2**n)+1):
        tot,ess=essential_dim(n,d+1)
        print(f"n={n} QZ-degree d={d}: classes={tot} seen only by the whole group={ess}")
        if ess: break
print("degree 5:")
for n in (2,3,4):
    tot,ess=essential_dim(n,6)
    print(f"n={n} QZ-degree 5: classes={tot} seen only by the whole group={ess}")
