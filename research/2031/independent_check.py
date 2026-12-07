"""Independent check by dense Heisenberg commutators and diagonalization.
Requires NumPy. No imports from the Taylor-coefficient implementation.
"""
from itertools import combinations
from math import factorial
import numpy as np

UPPER = [13,19,26,27]
P = [0,1,2,3]
Q = [0,2,1,3]
# Exchange and the applied pulses preserve the four-up spin sector.
basis = [frozenset(x) for x in combinations(range(8),4)]
index = {v:i for i,v in enumerate(basis)}
port_z = np.diag([1 if 0 not in s else -1 for s in basis])
pulse = np.array([1 if 0 not in s else 1j for s in basis])

def dimer_state(partners):
    vals=[]
    for s in basis:
        allowed=all(((i in s) != (4+j in s)) for i,j in enumerate(partners))
        vals.append((-1)**len(s.intersection(range(4))) / 4 if allowed else 0)
    return np.array(vals)

def hamiltonian(g):
    H=np.zeros((len(basis),len(basis)),dtype=int)
    for i,x in enumerate([8,11,17,22]):
        for j,y in enumerate(UPPER,4):
            w=g if (i,j)==(0,6) else int(x<=y<=3*x)
            if w==0: continue
            for col,s in enumerate(basis):
                target=s.symmetric_difference([i,j]) if (i in s)!=(j in s) else s
                H[index[target],col]+=w
    return H

def responses(O):
    values=[]
    for p in [P,Q]:
        psi=dimer_state(p)
        a,b=pulse*psi,pulse.conj()*psi
        values.append((np.vdot(a,O@a)-np.vdot(b,O@b)).real/2)
    return values

for g in [0,1,2,3]:
    H=hamiltonian(g)
    O=port_z.copy()
    delta=[]
    for n in range(6):
        a,b=responses(1j**n*O/factorial(n))
        delta.append(b-a)
        O=H@O-O@H
    assert abs(delta[3]-(1-g)/3)<1e-11
    if g==1: assert abs(delta[5]-17/30)<1e-11
    print('extra coupling',g,'Taylor coefficients',np.round(delta,8))
    if g in [0,1]:
        E,V=np.linalg.eigh(H)
        for t in [.1,.5,1.]:
            U=(V*np.exp(-1j*t*E))@V.T
            a,b=responses(U.conj().T@port_z@U)
            print('  t=',t,'Q minus P=',round(b-a,9))

# A finite-time version for three symmetry classes. These two times are
# illustrative. They were not selected or tested on held-out physical data.
H=hamiltonian(0)
E,V=np.linalg.eigh(H)
def finite_response(partners,site,t):
    z=np.diag([1 if site not in s else -1 for s in basis])
    kick=np.array([1 if site not in s else 1j for s in basis])
    U=(V*np.exp(-1j*t*E))@V.T
    O=U.conj().T@z@U
    psi=dimer_state(partners)
    a,b=kick*psi,kick.conj()*psi
    return ((np.vdot(a,O@a)-np.vdot(b,O@b))/2).real
representatives=[P,Q,[1,0,2,3]]
for t1,t2 in [(.1,.2),(.5,1.)]:
    A=np.array([[finite_response(m,0,t) for t in [t1,t2]] for m in representatives])
    y=np.array([finite_response(m,2,1.) for m in representatives])
    design=np.column_stack((np.ones(3),A))
    beta=np.linalg.solve(design,y)
    print('times',t1,t2,'minimum singular value of two class differences',
          np.linalg.svd(A[1:]-A[0],compute_uv=False).min(),
          'finite-time predictor coefficients (constant, first, second)',beta)

# Verify the cross-port identity independently on every allowed matching.
from itertools import permutations

def coefficient(partners,site,order):
    O=np.diag([1 if site not in s else -1 for s in basis])
    for _ in range(order):
        O=H@O-O@H
    O=1j**order*O/factorial(order)
    kick=np.array([1 if site not in s else 1j for s in basis])
    psi=dimer_state(partners)
    a,b=kick*psi,kick.conj()*psi
    return ((np.vdot(a,O@a)-np.vdot(b,O@b))/2).real

checked=0
for m in permutations(range(4)):
    if all(x<=UPPER[j]<=3*x for x,j in zip([8,11,17,22],m)):
        prediction=307/64+9/128*coefficient(m,0,3)-5/32*coefficient(m,0,5)
        assert abs(prediction-coefficient(m,2,3))<1e-12
        checked+=1
assert checked==6
print('independent cross-port checks:',checked)
