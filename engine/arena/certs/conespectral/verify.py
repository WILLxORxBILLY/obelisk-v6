"""Direct canonical-arena spectral checks; canonical repository is read-only."""
import sys
from fractions import Fraction as F
from math import gcd
from functools import reduce
from pathlib import Path
import sympy as sp
sys.path.insert(0, str(Path(__file__).resolve().parents[2]))
import hosts
import evaluate

X = sp.symbols('x')

def sym_matrix(A):
    return sp.Matrix(len(A), len(A[0]), lambda i,j: sp.Rational(A[i][j]))

def canonical_sheets(n):
    h = hosts.Cone3D(n)
    L = evaluate.generator(h, F(0))
    ix = {s:i for i,s in enumerate(h.sites)}
    coords = [(p,q) for p in range(n) for q in range(p+1)]
    out=[]
    for transpose in (False, True):
        sites = [('E',p,q) if not transpose else ('I',q,p) for p,q in coords]
        ids = [ix[s] for s in sites]
        A = sp.Matrix(len(ids),len(ids),lambda i,j:sp.Rational(L[ids[i]][ids[j]]))
        Vv = sp.Matrix([sp.Rational(h.vol[s]) for s in sites])
        V = sp.diag(*Vv)
        P = sp.Matrix(n,len(ids),lambda k,j:sp.Rational(1,2)*(int(coords[j][0]==k)+int(coords[j][1]==k)))
        S = V**(-sp.Rational(1,2))*A*V**sp.Rational(1,2)
        assert (S-S.T).is_zero_matrix
        assert A*Vv == sp.zeros(A.rows,1)
        assert P*Vv != sp.zeros(n,1)
        out.append((A,P))
    return out

def gcd_degrees(n, with_adjugate=False):
    sheets = canonical_sheets(n)
    ch = [sp.Poly(A.charpoly(X).as_expr()/X,X) for A,P in sheets]
    result = {'gcd_nonzero_charpoly':sp.gcd(*ch).degree(),
              'discriminants_nonzero':[sp.discriminant(f.as_expr(),X)!=0 for f in ch]}
    if with_adjugate:
        result['max_pbh_entry_gcd_degree']=[]
        for (A,P),f in zip(sheets,ch):
            H=P*(X*sp.eye(A.rows)-A).adjugate()
            result['max_pbh_entry_gcd_degree'].append(
                max(sp.gcd(f,sp.Poly(sp.expand(z),X)).degree() for row in H.tolist() for z in row))
    return result

if __name__ == '__main__':
    import argparse
    parser=argparse.ArgumentParser()
    parser.add_argument('--max-n',type=int,default=6)
    parser.add_argument('--pbh-max-n',type=int,default=3)
    args=parser.parse_args()
    for n in range(2,args.max_n+1):
        print(n,gcd_degrees(n,n<=args.pbh_max_n),flush=True)
