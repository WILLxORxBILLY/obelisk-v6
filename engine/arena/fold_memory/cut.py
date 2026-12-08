"""Matched diagonal seal for controls built from the open cylinder."""
from fractions import Fraction as F

from hosts import Host


def cut_cylinder(cylinder, integrated):
    """Split diagonal cells and assign the original open cylinder faces by side."""
    n = cylinder.n
    name = "SealedCylinderExactArea" if integrated else "SealedCylinder"
    cut = Host(name, n, "matched cylinder sealed on the cone diagonal", False)
    for (i, j), v in cylinder.vol.items():
        if i == j:
            exterior = v / 2 + (F(1, 12*n) if integrated else 0)
            cut.add(("E", i, j), exterior, i, j)
            cut.add(("I", i, j), v - exterior, i, j)
        else:
            cut.add(("E" if i > j else "I", i, j), v, i, j)
    for (a, b), c in cylinder.links.items():
        i, j = b if a[0] == a[1] else a
        side = "E" if i > j else "I"
        cut.link((side, *a), (side, *b), c)
    return cut
