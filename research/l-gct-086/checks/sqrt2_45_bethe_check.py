"""sqrt(2) and 45 degrees in the Bethe permanent of a 2x2 block.  Needs numpy, sympy.
Bethe permanent (Anari-Rezaei, Def. 2): bethe(A) = max over doubly stochastic P of exp(beta),
beta(A,P) = sum_e P_e log(A_e/P_e) + (1-P_e) log(1-P_e).
"""
import itertools, numpy as np, sympy as sp

# T1. On 2x2, P = [[x,1-x],[1-x,x]]: the entropy terms cancel, beta is linear in x, so bethe(A) = max(ad, bc).
x,a,b,c,d = sp.symbols('x a b c d', positive=True)
P = [x,1-x,1-x,x]; A = [a,b,c,d]
beta = sum(p*sp.log(ai/p) + (1-p)*sp.log(1-p) for p,ai in zip(P,A))
lin = x*sp.log(a*d) + (1-x)*sp.log(b*c)
print("T1  beta - [x log(ad) + (1-x) log(bc)] =", sp.simplify(sp.expand_log(beta - lin, force=True)))

# T2. perm/bethe = (ad+bc)/max(ad,bc) = |v|_2^2/|v|_inf^2 with v = (sqrt(ad), sqrt(bc)) <= 2, equality iff ad = bc (det = 0).
def ratio(ad, bc): return (ad+bc)/max(ad,bc)
for phi in (10, 30, 45, 60, 80):
    t=np.radians(phi); ad,bc=np.cos(t)**2,np.sin(t)**2
    print(f"T2  phi={phi:2d} deg: sqrt(perm/bethe) = {np.sqrt(ratio(ad,bc)):.6f}   sec(min(phi,90-phi)) = {1/np.cos(np.radians(min(phi,90-phi))):.6f}")

# T3. Symmetric block D*I + r(cos th sigma_z + sin th sigma_x): ad - bc = D^2 - r^2, so ratio 2 exactly on the 45 deg cone r = D.
D,r,th = sp.symbols('D r theta', positive=True)
M = sp.Matrix([[D+r*sp.cos(th), r*sp.sin(th)],[r*sp.sin(th), D-r*sp.cos(th)]])
print("T3  ad - bc =", sp.simplify(M[0,0]*M[1,1]-M[0,1]*M[1,0]))

# T4. Block sums: a doubly stochastic P with A's block support is a block sum, beta adds, so bethe multiplies.
#     Exact check at a vertex: beta at the permutation that takes the heavier matching in each block = sum of log max.
rng=np.random.default_rng(3); B1=rng.random((2,2))+0.1; B2=rng.random((2,2))+0.1
def best_vertex_beta(B): return np.log(max(B[0,0]*B[1,1], B[0,1]*B[1,0]))
A4=np.zeros((4,4)); A4[:2,:2]=B1; A4[2:,2:]=B2
vals=[]
for s in itertools.permutations(range(4)):
    w=np.prod([A4[i,s[i]] for i in range(4)])
    if w>0: vals.append(np.log(w))
print(f"T4  best vertex of the 4x4 block sum = {max(vals):.12f};  sum of block maxima = {best_vertex_beta(B1)+best_vertex_beta(B2):.12f}")
J2=np.ones((2,2)); print("    J2 (Anari-Rezaei tight case): ad = bc =", J2[0,0]*J2[1,1], "-> ratio", ratio(1.0,1.0), "per block, sqrt(2) per row")
