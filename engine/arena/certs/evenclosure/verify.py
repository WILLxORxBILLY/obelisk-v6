"""Exact verification for /tmp/evenclosure/CLOSURE.md.

Uses the read-only verified Cone3D implementation, computes L on each explicit
witness, applies the proved column defect, and compares every bond coordinate
with the closed forms. No floating point or modular arithmetic is used.
"""
from fractions import Fraction as F
from pathlib import Path
import sys
sys.path.insert(0, str(Path(__file__).resolve().parents[2]))
import evaluate as E
import hosts as H


def matvec(A, u):
    return [sum((x*y for x, y in zip(row, u) if y), F(0)) for row in A]


def defect(load, sites, n):
    out=[F(0)]*n
    for s,z in zip(sites,load):
        if not z: continue
        tag,i,j=s
        if i!=j:
            den=2*(2*i+1)
            if i==0:
                out[0]-=z/den; out[1]+=z/den
            elif i==n-1:
                out[n-2]-=z/den; out[n-1]+=z/den
            else:
                out[i-1]-=z/den; out[i+1]+=z/den
        elif tag=='E' and i<n-1:
            out[i]-=z/(2*i+1); out[i+1]+=z/(2*i+1)
        elif tag=='I' and i>0:
            out[i]+=z/(2*i+1); out[i-1]-=z/(2*i+1)
    return out


def bonds(d):
    return [-sum(d[:j+1]) for j in range(len(d)-1)]


def witnesses(n):
    apex={('E',0,0):F(1),('I',0,0):F(1),('E',1,1):F(1),('I',1,1):F(1),
          ('E',1,0):F(-2),('I',0,1):F(-2)}
    out=[apex]
    for k in range(n-2):
        out.append({('E',k+1,k):F(1),('E',k+1,k+1):F(-1),
                    ('E',k+2,k):F(-1),('E',k+2,k+1):F(1),
                    ('I',k,k+1):F(1),('I',k+1,k+1):F(-1),
                    ('I',k,k+2):F(-1),('I',k+1,k+2):F(1)})
    return out


def expected(n,k):
    """Return the full bond vector of plaquette k."""
    c=[F(0)]*(n-1)
    if k==0:
        c[:3]=[F(-17,90),F(1,18),F(-1,30)]
        return c
    c[k-1]=F(1,2*(2*k+1)*(2*k+3))
    c[k]=F(-(6*k+17),2*(2*k+3)**2*(2*k+5))
    if k<=n-4:
        c[k+1]=F(6*k+1,2*(2*k+1)*(2*k+3)**2)
        c[k+2]=F(-1,2*(2*k+3)*(2*k+5))
    else:
        assert k==n-3
        c[k+1]=F(6*n-17,2*(2*n-3)**2*(2*n-5))
    return c


def residual(n):
    return F(48*n**4-416*n**3+1192*n**2-1304*n+499,(2*n-7)*(2*n-5)**2*(2*n-3)**2*(2*n-1))


def check(n):
    h=H.Cone3D(n)
    sites=h.sites
    L=E.generator(h,F(0))
    R=E.fine_pooled(h)
    W=witnesses(n)
    images=[]
    for u in W:
        assert sum(u.values())==0
        uv=[u.get(s,F(0)) for s in sites]
        assert not any(matvec(R,uv))
        load=matvec(L,uv)
        assert sum(load)==0
        images.append(bonds(defect(load,sites,n)))
    assert images[0]==[F(-7,9),F(1,9)]+[F(0)]*(n-3)
    for k in range(n-2):
        assert images[k+1]==expected(n,k),(n,k,images[k+1],expected(n,k))
    # n=4 is separate: p0 is interior and its top bond 2 is unoccupied.
    if n==4:
        assert images[1][2]!=0 and images[2][2]!=0
        return None
    # Add lambda times p_(n-4) to outer p_(n-3), lambda=(6n-17)/(2n-3).
    lam=F(6*n-17,2*n-3)
    rem=[images[-1][j]+lam*images[-2][j] for j in range(n-1)]
    assert rem[-1]==0
    assert rem[-2]==residual(n),(n,rem[-2],residual(n))
    # Lower entries are removed by earlier pivots in forward elimination.
    assert residual(n)>0
    return rem

if __name__=='__main__':
    for n in range(4,13):
        rem=check(n)
        print(f'n={n}: all {n-1} image formulas exact'+(f'; boundary remainder={rem[-2]} > 0' if rem else '; direct pivots 0,2,2 with outer lower nonzero'))
    print('ALL EXACT CHECKS PASSED')
