"""Exact polynomial certificate and independent full-graph walks, standard library only."""
from fractions import Fraction as F
from functools import lru_cache
from itertools import combinations
from math import factorial, prod

from pxp_next_order import weighted_walk_entry


def one_site(i, terminal):
    if i == 1:
        return F(16, 15) if terminal else F(3, 5)
    if terminal:
        return F(8*i*i-5, 45)
    return F(6*i**4+i**3-10*i*i+i-1, 15*(2*i-1)*(2*i+1))


def two_sites(i, j, terminal):
    s = 2*i-1
    left = 1 if i == 1 else F(i*(i-1), s)
    right = F(2*j+1, 3) if terminal else F(j*(j+1), 2*j+1)
    base = left*right
    if j-i == 1:
        if terminal:
            return base-F(s**4+5*s**3-5*s*s+3*s+80, 60*s*(s+2))
        return base-F(4*s**5+43*s**4+80*s**3-154*s*s+372*s+1695,
                      360*s*(s+2)*(s+4))
    if j-i == 2:
        if terminal:
            return base+F((s+8)*(3*s**3+s*s+5*s+15), 360*s*(s+2))
        return base+F(17*s**6+390*s**5+2750*s**4+6660*s**3+6473*s*s+21510*s+27720,
                      5040*s*(s+2)*(s+4)*(s+6))
    return base


def harmonic_total(length):
    if length < 3:
        return [F(16, 15), F(12, 5)][length-1]
    h = sum(F(1, 2*j-1) for j in range(1, length+1))
    h2 = sum(F(1, (2*j-1)**2) for j in range(1, length+1))
    return ((h*h-h2)/32 - (3*length**2+8*length+22)*h/48
            + F(length**4, 32)+F(163*length**3, 2520)+F(82*length**2, 315)
            + F(83*length, 96)-F(403, 10080)
            + F(127, 192*(2*length-1))-F(37, 192*(2*length-3))+F(5, 96*(2*length-5)))


def words(events, cut, mark=None):
    """Legal block words with empty terminal site at cut, and first-site flip at mark."""
    @lru_cache(None)
    def count(done):
        steps = sum(done)
        if steps == cut and done[-1] % 2:
            return 0
        if done == events:
            return 1
        total = 0
        for j, used in enumerate(done):
            if used == events[j] or (steps+1 == mark and j != 0):
                continue
            if (j and done[j-1] % 2) or (j+1 < len(done) and done[j+1] % 2):
                continue
            nxt = list(done)
            nxt[j] += 1
            total += count(tuple(nxt))
        return total
    return count((0,)*len(events))


def local_certificate():
    for pattern in [(6,), (4, 4), (4, 2, 4)]:
        for tail in [(), (2,)]:
            terminal = not tail

            def predicted(i):
                if len(pattern) == 1:
                    return one_site(i, terminal)
                return two_sites(i, i+len(pattern)-1, terminal)

            # Boundary blocks start at the actual writer. Here the writer has odd count.
            for i in [1, 2]:
                events = (pattern[0]-1,)+pattern[1:]+tail if i == 1 else (1,)+pattern+tail
                m = sum(events)
                signed = sum(F((-1)**(m-k)*words(events, k), factorial(k)*factorial(m-k))
                             for k in range(m+1))
                normalized = -2**(len(events)+1)*factorial(len(events)+1)*signed
                assert normalized == predicted(i), (events, normalized, predicted(i))

            # Both numerator polynomials have degree <= m-1 after clearing even factors.
            events = (2,)+pattern+tail
            m = sum(events)
            counts = {(k, r): words(events, k, r) for k in range(1, m+1) for r in range(1, k+1)}
            for i in range(3, 3+m):
                d = 2*i-5
                numerator = sum(F((-1)**(m-k)*count, factorial(r-1)*factorial(m-k)) *
                                prod(d+h for h in range(1, m+1) if not r <= h <= k)
                                for (k, r), count in counts.items())
                assert numerator == predicted(i)*prod(d+h for h in range(2, m+1, 2)), (events, i)
    print('Six polynomial identities and twelve writer-boundary identities passed.')


def check_walks(length):
    order = 2*length+3
    scale = -prod(range(1, order+1, 2))

    def reduced(changes):
        weights = [changes.get(i, 1) for i in range(1, length+1)]
        return F(weighted_walk_entry(length, weights, order), weights[0]*prod(weights[1:])**2)

    base = reduced({})
    doubled = {i: reduced({i: 2}) for i in range(1, length+1)}
    same = mixed = 0
    for i, value in doubled.items():
        coeff = ((reduced({i: 3})-base)/8-(value-base)/3)/5
        assert coeff == scale*one_site(i, i == length)
        same += coeff
    for i, j in combinations(doubled, 2):
        coeff = (reduced({i: 2, j: 2})-doubled[i]-doubled[j]+base)/9
        assert coeff == scale*two_sites(i, j, j == length)
        mixed += coeff
    assert same+mixed == base == scale*harmonic_total(length)
    print(f'L={length:2}  order={order:2}  one={same}  two={mixed}  total={base}', flush=True)


if __name__ == '__main__':
    local_certificate()
    for length in range(1, 13):
        check_walks(length)
