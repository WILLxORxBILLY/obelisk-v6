"""Exact short-time polarized port readings for the exchange-contact model.
Python 3 standard library. An amplitude vector is a pair of integer arrays;
normalizations and Taylor coefficients are Fractions.
"""
from fractions import Fraction
from itertools import permutations
from math import factorial

def singlets(matching, site, sign):
    n = 2 * len(matching)
    real, imag = [0] * (1 << n), [0] * (1 << n)
    for x in range(1 << n):
        bit = lambda i: (x >> i) & 1
        if all(bit(i) != bit(j) for i, j in matching):
            amp = (-1) ** sum(bit(i) for i, j in matching)
            if bit(site):
                imag[x] = sign * amp
            else:
                real[x] = amp
    return real, imag

def minus_i_h(vector, contacts):
    real, imag = vector
    r, s = [0] * len(real), [0] * len(real)
    for x in range(len(real)):
        for i, j, weight in contacts:
            flip = ((x >> i) ^ (x >> j)) & 1
            y = x ^ ((1 << i) | (1 << j)) * flip
            r[y] += weight * imag[x]
            s[y] -= weight * real[x]
    return r, s

def z_inner(u, v, site):
    return sum((1 - 2 * ((x >> site) & 1)) * (a*b + c*d)
               for x, (a,b,c,d) in enumerate(zip(u[0],v[0],u[1],v[1])))

def readout(matching, contacts, site, order):
    # coefficient of t^k in (<Z>_+ - <Z>_-)/2
    contrast = [Fraction(0) for _ in range(order + 1)]
    for sign in [1, -1]:
        powers = [singlets(matching, site, sign)]
        for _ in range(order):
            powers.append(minus_i_h(powers[-1], contacts))
        for k in range(order + 1):
            for j in range(k + 1):
                contrast[k] += Fraction(sign * z_inner(powers[j], powers[k-j], site),
                                        2 * 2**len(matching) * factorial(j) * factorial(k-j))
    return contrast

def board(lower, upper, ratio):
    n = len(lower)
    return [(i, j+n, 1) for i, x in enumerate(lower) for j, y in enumerate(upper)
            if x <= y <= ratio*x]

def main():
    # four endpoints, one calibrated exchange
    edge = [(0,1,1)]
    p = [(0,1),(2,3)]
    q = [(0,2),(1,3)]
    for name,m in [('paired',p),('apart',q)]:
        c=readout(m,edge,0,5)
        print('one contact',name, list(map(str,c)))
    assert readout(p,edge,0,5)==[0,-2,0,Fraction(4,3),0,Fraction(-4,15)]
    assert not any(readout(q,edge,0,5))
    lower, upper, rho = (2,3,4), (5,6,7), 3
    edges=board(lower,upper,rho)
    allowed={(i,j) for i,j,_ in edges}
    print('six endpoints', lower, upper, 'ratio',rho,'edges',edges)
    for perm in permutations(range(3,6)):
        m=list(enumerate(perm))
        if all(e in allowed for e in m):
            data=readout(m,edges,1,5)
            assert data[1]==-2
            print('partners',tuple(upper[j-3] for j in perm),'port depth',lower[1],
                  'coefficients k=0..5',list(map(str,data)))
    # Remote re-pairing: the observed site keeps its own partner in both states.
    upper = (13,19,26,27)
    p = [(0,4),(1,5),(2,6),(3,7)]
    q = [(0,4),(1,6),(2,5),(3,7)]
    for depth in [8,Fraction(17,2),Fraction(35,4)]:
        lower=(depth,11,17,22)
        edges=board(lower,upper,3)
        assert all((i,j,1) in edges for i,j in p+q)
        cp,cq=(readout(m,edges,0,5) for m in (p,q))
        extra=(0,6,1) in edges
        if not extra:
            assert cp[:4]==[0,-2,0,Fraction(10,3)]
            assert cq[:4]==[0,-2,0,Fraction(11,3)]
        print('remote',depth,'edges',len(edges),'P',list(map(str,cp)),
              'Q',list(map(str,cq)),'third-order contrast',cq[3]-cp[3])
    complete=[(i,j,1) for i in range(4) for j in range(4,8)]
    assert readout(p,complete,0,5)==readout(q,complete,0,5)
    # The cubic coefficient is polynomial of degree at most three in g.
    # Four exact samples therefore establish the identity for all real g.
    base = board((8,11,17,22), upper, 3)
    for g in range(4):
        edges = base+[(0,6,g)]
        c3 = readout(q,edges,0,3)[3] - readout(p,edges,0,3)[3]
        assert c3 == Fraction(1-g,3)
    allowed={(i,j) for i,j,_ in base}
    matchings=[list(enumerate(perm)) for perm in permutations(range(4,8))
               if all(e in allowed for e in enumerate(perm))]
    assert len(matchings)==6
    for m in matchings:
        c=readout(m,base,0,5)
        y=readout(m,base,2,3)[3]
        assert y == Fraction(307,64)+Fraction(9,128)*c[3]-Fraction(5,32)*c[5]
        print('predict port 17', [upper[j-4] for i,j in m], c[3], c[5], y)
    wrong_twin = [(0,4),(1,5),(2,7),(3,6)]
    assert readout(p,base,6,3)[3]==Fraction(16,3)
    assert readout(wrong_twin,base,6,3)[3]==5
if __name__ == '__main__':
    main()
