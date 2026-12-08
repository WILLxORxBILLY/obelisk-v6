"""The hosts a candidate law is run on. Standard library only; every number is an exact Fraction.

A host is a finite set of sites. Each site carries
  x, y     the bins of its two setpoint depths (x: radial setpoint, y: vertical setpoint),
  vol      its measure,
  links    symmetric conductances to neighbouring sites,
  partner  its mirror partner, on hosts that have a mirror (None otherwise),
  seed     the weight used to spread a preparation over a block of sites.

Lattice convention, shared by every host: n bins a side, radius index i, depth index j.
Ring weight of radius bin k is r_k = (2k+1)/(2n); the face between radius bins k and k+1 has
radius (k+1)/n. A site with i > j is exterior and i < j interior. Cone3D splits the ring
weight equally across the diagonal. Cone3DExactArea integrates radius over each triangle.
"""
import hashlib
import json
from fractions import Fraction as F


class Host:
    def __init__(self, name, n, what, has_partner, diagonal="unspecified"):
        self.name, self.n, self.what, self.has_partner = name, n, what, has_partner
        self.diagonal = diagonal
        self.sites, self.vol, self.seed, self.x, self.y = [], {}, {}, {}, {}
        self._position = {}
        self.links, self.partner = {}, {}

    def add(self, s, vol, i, j, seed=None):
        self._position[s] = len(self.sites)
        self.sites.append(s)
        self.vol[s], self.y[s], self.x[s] = F(vol), i, j
        self.seed[s] = F(vol) if seed is None else F(seed)

    def link(self, a, b, c):
        if c:
            k = (a, b) if self._position[a] < self._position[b] else (b, a)
            self.links[k] = self.links.get(k, F(0)) + F(c)

    def block(self, depth_bin, radius_bin, bins=4):
        """Sites of the exterior block (depth bin, radius bin) on a `bins`-bin coarse grid."""
        m = self.n // bins
        return [s for s in self.sites if self.x[s] // m == depth_bin and self.y[s] // m == radius_bin
                and (len(s) == 2 or s[0] == "E")]

    def geometry(self):
        """Unordered, undirected transport graph before any partner exchange is added."""
        sites = [(s, self.x[s], self.y[s], str(self.vol[s]), str(self.seed[s]), self.partner.get(s))
                 for s in sorted(self.sites)]
        links = sorted((min(a, b), max(a, b), str(c)) for (a, b), c in self.links.items())
        state = json.dumps([sites, links], separators=(",", ":")).encode()
        return {"sites": len(sites), "links": len(links), "total_volume": str(sum(self.vol.values())),
                "total_conductance": str(sum(self.links.values())), "diagonal": self.diagonal,
                "has_partner": self.has_partner, "sha256": hashlib.sha256(state).hexdigest()}


def rings(n):
    return [F(2 * k + 1, 2 * n) for k in range(n)], [F(k + 1, n) for k in range(n - 1)]


def _two_sided(name, n, ring, what, linked=True, exact_area=False):
    r, rh = rings(n)
    w = (lambda k: r[k]) if ring else (lambda k: F(1))
    h = Host(name, n, what, True, "ring-weighted triangle integrals" if exact_area else "equal halves")
    for i in range(n):
        for j in range(n):
            if i > j: h.add(("E", i, j), w(i), i, j)
            if i < j: h.add(("I", i, j), w(i), i, j)
    for k in range(n):
        # The exterior triangle spans depth 0..u at local radial coordinate u in [0,1].
        # Its normalized volume is integral_0^1 (k+u)*u/n du = (3k+2)/(6n).
        ext = F(3 * k + 2, 6 * n) if exact_area else w(k) / 2
        h.add(("E", k, k), ext, k, k)
        h.add(("I", k, k), w(k) - ext, k, k)
    side = lambda i, j: "I" if i < j else "E"
    if linked:
        for i in range(n):
            for j in range(n):
                if i + 1 < n:      # radial neighbour, staying on one side of the surface
                    a = side(i, j) if i != j else "E"
                    h.link((a, i, j), (a, i + 1, j), rh[i] if ring else 1)
                if j + 1 < n:      # vertical neighbour
                    a = side(i, j) if i != j else "I"
                    h.link((a, i, j), (a, i, j + 1), w(i))
    for s in h.sites:
        h.partner[s] = ("I" if s[0] == "E" else "E", s[2], s[1])
    return h


def Cone3D(n):
    return _two_sided("Cone3D", n, True, "exterior and interior of the round cone, ring weight r, mirror partners")


def Cone3DExactArea(n):
    return _two_sided("Cone3DExactArea", n, True, "round cone with each diagonal triangle weighted "
                      "by its integrated ring volume, same transport links as Cone3D", exact_area=True)


def FlatMeridian(n):
    return _two_sided("FlatMeridian", n, False, "the same two triangles as a flat slice, every weight 1, mirror partners")


def MonotoneNull(n):
    return _two_sided("MonotoneNull", n, True, "the round cone's sites with no transport at all", linked=False)


def _ordered_table(n, name, diagonal_weight):
    h = Host(name, n, f"ordered pairs with unit links and unit site weights off the diagonal, "
             f"diagonal weight {diagonal_weight}", False, f"weight {diagonal_weight}")
    for i in range(n):
        for j in range(i + 1):
            h.add((i, j), diagonal_weight if i == j else 1, i, j)
    for (i, j) in list(h.sites):
        if i + 1 < n: h.link((i, j), (i + 1, j), 1)
        if j + 1 <= i: h.link((i, j), (i, j + 1), 1)
    return h


def OrderedTable(n):
    return _ordered_table(n, "OrderedTable", F(1))


def OrderedTableHalfDiagonal(n):
    return _ordered_table(n, "OrderedTableHalfDiagonal", F(1, 2))


def MatchedCylinder(n):
    r, rh = rings(n)
    h = Host("MatchedCylinder", n, "ring weight r on the full rectangle, no 45-degree surface, no mirror",
             False, "whole rectangular cells")
    for i in range(n):
        for j in range(n):
            h.add((i, j), r[i], i, j)
    for (i, j) in list(h.sites):
        if i + 1 < n: h.link((i, j), (i + 1, j), rh[i])
        if j + 1 < n: h.link((i, j), (i, j + 1), r[i])
    return h


def WeightedTable(n):
    """One field on one table of pairs. Off the surface, cell (i, j) weighs r_i + r_j, which is
    x + y; a surface cell (k, k) weighs r_k, its own ring weight.

    The weights and links are the round cone's, folded across the mirror: this is the cone in the
    limit of strong exchange between partners (see `lumping_certificate`). Matching this host says
    a result does not need two fields. It does not say the result is independent of the cone.
    Preparations are spread with seed r_i, the amount the cone's exterior block holds, so that
    they are the cone's preparations folded."""
    r, rh = rings(n)
    h = Host("WeightedTable", n, "ONE field on one table of pairs; weights and links are the cone's folded across the mirror (x + y off the surface); no second field", False, "folded ring weight")
    for i in range(n):
        for j in range(i + 1):
            h.add((i, j), r[i] if i == j else r[i] + r[j], i, j, seed=r[i])
    for (i, j) in list(h.sites):
        if i + 1 < n: h.link((i, j), (i + 1, j), rh[i] + r[j])
        if j + 1 <= i: h.link((i, j), (i, j + 1), r[i] + rh[j])
    return h


HOSTS = [OrderedTable, FlatMeridian, MatchedCylinder, Cone3D, MonotoneNull, WeightedTable,
         OrderedTableHalfDiagonal, Cone3DExactArea]
