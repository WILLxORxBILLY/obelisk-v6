"""Exact witness and obstruction checks for six responses in five coordinates.

Run python3 six_simplex.py. Uses the standard library, without numerical tolerances.
The necessity argument in six_simplex.md assumes a cyclic simplex.
"""
from dataclasses import dataclass
from fractions import Fraction as F
from itertools import product
import json


@dataclass(frozen=True)
class K:
    """Elements u + v*sqrt(3), with an exact real ordering."""
    u: F = F(0)
    v: F = F(0)

    def __post_init__(self):
        object.__setattr__(self, "u", F(self.u))
        object.__setattr__(self, "v", F(self.v))

    @staticmethod
    def coerce(value):
        return value if isinstance(value, K) else K(value)

    def __add__(self, other):
        z = K.coerce(other)
        return K(self.u + z.u, self.v + z.v)

    __radd__ = __add__

    def __neg__(self):
        return K(-self.u, -self.v)

    def __sub__(self, other):
        return self + (-K.coerce(other))

    def __rsub__(self, other):
        return (-self) + other

    def __mul__(self, other):
        z = K.coerce(other)
        return K(self.u*z.u + 3*self.v*z.v, self.u*z.v + self.v*z.u)

    __rmul__ = __mul__

    def inverse(self):
        norm = self.u*self.u - 3*self.v*self.v
        return K(self.u / norm, -self.v / norm)

    def sign(self):
        if self.v == 0:
            return (self.u > 0) - (self.u < 0)
        if self.u * self.v >= 0:
            return 1 if self.v > 0 else -1
        if self.u*self.u > 3*self.v*self.v:
            return 1 if self.u > 0 else -1
        return 1 if self.v > 0 else -1

    def __str__(self):
        if self.v == 0:
            return str(self.u)
        op = "+" if self.v > 0 else "-"
        return f"{self.u} {op} {abs(self.v)}*sqrt(3)"


def require(test, message):
    if not test:
        raise AssertionError(message)


def rotate(row, k):
    return row[k:] + row[:k]


def dot(x, y):
    return sum(a*b for a, b in zip(x, y))


def delta(row):
    return dot(row, rotate(row, 1)) - dot(row, rotate(row, 2))


def witness():
    a, b, c = K(3, -2), K(-1, F(2, 3)), K(3, F(-4, 3))
    require((3*c*c - 18*c + 11) == K(), "cutoff polynomial")
    require((c-F(69,100)).sign() > 0 and (c-F(7,10)).sign() < 0, "cutoff root")
    first = (K(-1), K(1), K(1), a, b)
    V = tuple(rotate(first, j) for j in range(5)) + ((K(-1),)*5,)
    p = (5+c).inverse()
    weights = (p,)*5 + (c*p,)
    require(all((1-z*z).sign() >= 0 for row in V for z in row), "response range")
    require(sum(weights) == K(1) and all(t.sign() > 0 for t in weights), "origin weights")
    require(all(sum(weights[j]*V[j][i] for j in range(6)) == K()
                for i in range(5)), "zero mean")
    for i, j in product(range(6), repeat=2):
        require((dot(V[i], V[j])+c)*weights[j] == (c if i == j else K()),
                "weighted cross product")
    for i, j in product(range(5), repeat=2):
        require(sum(weights[h]*V[h][i]*V[h][j] for h in range(6))
                == (c if i == j else K()), "cross covariance")
    preps = {}
    for i, sign in product(range(5), (1, -1)):
        w = tuple(weights[h]*(1+sign*V[h][i]) for h in range(6))
        require(sum(w) == K(1) and all(x.sign() >= 0 for x in w), "preparation distribution")
        value = tuple(sum(w[h]*V[h][j] for h in range(6)) for j in range(5))
        target = tuple(sign*c if i == j else K() for j in range(5))
        require(value == target, "visible endpoint")
        preps[f"{'+' if sign > 0 else '-'}e{i+1}"] = [str(z) for z in w]
    # Negative control. A larger contrast makes a saturated coefficient negative.
    require(any((1-(c+F(1,100))*c.inverse()*row[0]).sign() < 0 for row in V),
            "larger contrast should fail for this fixed simplex")
    return c, dict(contrast=str(c), responses=[[str(x) for x in row] for row in V],
                   origin=[str(t) for t in weights], preparations=preps)


def edge_checks(c):
    """Check the scalar case table used after the geometric reduction."""
    require((5*c+c*c - 3).sign() > 0, "low sum threshold")
    require((5*c+6*c-c*c - 4).sign() > 0, "high sum threshold")
    require((5*c+c*c - (5+c*c-4*c)).sign() > 0, "one free coordinate")
    # For fixed signs, delta(x) is affine in the one free entry.
    for tail in product((-1,1), repeat=4):
        d0, d1 = delta((0,)+tail), delta((1,)+tail)
        if sum(tail) == 0:
            require((abs(d0), abs(d1-d0)) in ((4,0), (0,4)), "two plus signs")
        elif sum(tail) == 2:
            require(abs(d0) == 2 and d1 == 0, "three plus signs")
        elif sum(tail) == 4:
            require(d0 == d1 == 0, "four plus signs")
    # Check polynomial coefficients by interpolation on the multilinear grid.
    forms = {
        (-1,-1,1): lambda x,y:x*y+3*x-y+1,
        (-1,1,-1): lambda x,y:x*y-x-y-3,
        (1,-1,1): lambda x,y:x*y+x+y-3,
        (-1,1,1): lambda x,y:x*y+x-3*y+1,
    }
    for tail in product((-1,1), repeat=3):
        if abs(sum(tail)) == 3:
            continue
        t = min(tail,tail[::-1])
        for x,y in product((0,1), repeat=2):
            require(delta((x,y)+tail) == (forms[t](x,y) if tail == t else forms[t](y,x)),
                    "two-coordinate polynomial table")
    a, b, root = K(3,-2), K(-1,F(2,3)), K(3,F(2,3))
    for x in (K(-1),K(),K(1)):
        require(forms[-1,1,1](x,c-1-x) == -(x-a)*(x-root), "quadratic roots")
    require((root-1).sign() > 0 and a+b+1 == c, "only allowed root")
    require(5*(3+a*a+b*b)-c*c == 4*c*(5+c), "equal powers at allowed root")


if __name__ == "__main__":
    cutoff, result = witness()
    edge_checks(cutoff)
    result["checks"] = "six states, ten preparations, all moments, cyclic case table, negative control"
    print(json.dumps(result, indent=2))
