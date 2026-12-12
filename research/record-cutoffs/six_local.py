"""Exact positive multipliers and minor for the unrestricted local test."""

from itertools import product
from six_simplex import K, require, rotate


def determinant(a):
    """Row elimination over the reals of the form u + v sqrt(3) for rational u,v."""
    a = [row[:] for row in a]
    n, det = len(a), K(1)
    for j in range(n):
        i = next((i for i in range(j, n) if a[i][j] != K()), None)
        if i is None:
            return K()
        if i != j:
            a[j], a[i] = a[i], a[j]
            det = -det
        det = det * a[j][j]
        inv = a[j][j].inverse()
        for k in range(j+1, n):
            f = a[k][j] * inv
            a[k] = [b-f*t for b, t in zip(a[k], a[j])]
    return det


def check():
    r = K(0, 1)
    c = 3 - K(3).inverse()*4*r
    row = (K(-1), K(1), K(1), 3-2*r, 2*K(3).inverse()*r-1)
    v = [rotate(row, i) for i in range(5)] + [(K(-1),)*5]
    w = [K(1)]*5 + [c]
    coords = list(product(range(6), range(5)))
    def group(j, i):
        return (i+j) % 5 if j < 5 else 3
    active = [(j, i) for j, i in coords if v[j][i]*v[j][i] == K(1)]
    free = [u for u in coords if u not in active]
    require((len(active), len(free)) == (20, 10), "contact count")
    def coeff(j, i, k, l):
        return w[k] * v[j][l] * (v[j][i]*v[k][i] - 1)
    alpha = [36-15*r, 24+36*r, K(46), K(23)]
    require(all(x.sign() > 0 for x in alpha), "dual multipliers")
    for k, l in coords:
        x = sum(alpha[group(j, i)]*coeff(j, i, k, l) for j, i in active)
        if (k, l) in free:
            require(x == K(), "free entry must cancel")
        else:
            require((x*v[k][l]).sign() > 0, "primal multiplier")
    rows = [(j, i) for j, i in active if j < 5 and group(j, i) in (1, 2)]
    matrix = [[3*coeff(j, i, k, l) for k, l in free] for j, i in rows]
    det = determinant(matrix)
    require(len(rows) == 10 and det != K(), "full rank minor")
    require(det == K(5899180061491200, -3405892976640000), "minor expansion")
    print("20 positive dual multipliers, 20 positive primal multipliers, 10 cancellations.")
    print("The scaled 10 by 10 minor has determinant", str(det))


if __name__ == "__main__":
    check()
