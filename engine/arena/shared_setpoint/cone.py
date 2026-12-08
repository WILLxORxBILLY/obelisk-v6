"""Exact cone Gram and meridional integrals, with a rational angular enclosure."""
from fractions import Fraction as Q

from profiles import EXTENT, PRIVATE, SHARED, WIDTH, analytic, simpson_nodes


def tent_pieces(left, right, points, center, width):
    mid = (left + right) / 2
    inside = abs(mid-center) < width
    slope = (1 if mid < center else -1) / width if inside else 0
    return [(max(0, 1-abs(x-center)/width), slope) for x, _ in points]


def cone_integrals(normal_subdivisions=8):
    """Rational mass and meridional stiffness, rational brackets on angular stiffness."""
    s_knots = sorted({p+j*WIDTH for p in (SHARED, *PRIVATE) for j in (-1, 0, 1)})
    n_knots = [Q(0), *EXTENT]
    mass, mer, low, high = ([Q(0)]*3 for _ in range(4))
    for sl, sr in zip(s_knots, s_knots[1:]):
        sn = list(simpson_nodes((sl, sr)))
        common = tent_pieces(sl, sr, sn, SHARED, WIDTH)
        private = [tent_pieces(sl, sr, sn, p, WIDTH) for p in PRIVATE]
        for left, right in zip(n_knots, n_knots[1:]):
            for segment in range(normal_subdivisions):
                nl = left+(right-left)*segment/normal_subdivisions
                nr = left+(right-left)*(segment+1)/normal_subdivisions
                nn = list(simpson_nodes((nl, nr)))
                normal = [tent_pieces(nl, nr, nn, Q(0), h) for h in EXTENT]
                w_min = (sl-nr)/SHARED
                w_mid = (sl+sr-nl-nr)/(2*SHARED)
                spread = (sr-sl+nr-nl)/(2*SHARED)
                assert w_min > 0
                error = spread**2/(w_mid**2*w_min)
                for si, (s, ws) in enumerate(sn):
                    for ni, (n, wn) in enumerate(nn):
                        weight = ws*wn
                        w = (s-n)/SHARED
                        values, along, inward = [], [], []
                        for i in range(2):
                            u, du = common[si]
                            v, dv = private[i][si]
                            f, df = normal[i][ni]
                            values.append((u+v)*f)
                            along.append((du+dv)*f)
                            inward.append((u+v)*df)
                        for k, (i, j) in enumerate(((0, 0), (0, 1), (1, 1))):
                            aa = values[i]*values[j]*weight
                            mass[k] += aa*w
                            mer[k] += weight*w*(along[i]*along[j]+inward[i]*inward[j])/2
                            # Taylor's exact identity for 1/w on the rectangle.
                            linear = 1/w_mid-(w-w_mid)/w_mid**2
                            low[k] += aa*linear
                            high[k] += aa*(linear+error)
    expected = analytic(Q(1), True)
    assert tuple(mass) == tuple(x/SHARED for x in expected)
    return mass, mer, low, high
