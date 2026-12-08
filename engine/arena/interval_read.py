"""Exact joint reading of the prepared endpoints, before any transport.

For an ordered pair (x,y), a band [a,b] contains the pair when a <= x <= y <= b.
Taking a difference at each end of the band recovers the mass at precisely (a,b).
Both operations make sense on a bare table. No host metric or clock is used.
"""
from fractions import Fraction

from evaluate import BINS, PREP_I, PREP_II, prepare, rank
from hosts import HOSTS


def containment(table, bins):
    return {
        (a, b): sum(mass for (x, y), mass in table.items() if a <= x <= y <= b)
        for a in range(bins) for b in range(a, bins)
    }


def recover(bands, x, y):
    # An empty band contains no ordered pair, including when x == y.
    return (bands[x, y] - bands.get((x + 1, y), 0)
            - bands.get((x, y - 1), 0) + bands.get((x + 1, y - 1), 0))


def check_endpoint_rank(n):
    """Rank on distinct ordered addresses, before volumes, transport or pooling."""
    inner_bands = [(a, b) for a in range(1, n - 1) for b in range(a, n - 1)]
    for make_host in HOSTS:
        host = make_host(n)
        pairs = sorted({(host.x[s], host.y[s]) for s in host.sites if host.x[s] <= host.y[s]})
        rows = [[Fraction(pair[end] == k) for pair in pairs] for end in (0, 1) for k in range(n)]
        observed = rank(rows)
        if observed != 2 * n - 1 or len(pairs) - observed != (n - 1) * (n - 2) // 2:
            raise ValueError(f"{host.name}, {n} bins: {len(pairs)} addresses, rank {observed}")

        # A band touching either end is already determined by one endpoint profile.
        # Check exactly how many additional linear measurements identify the address table.
        band_rows = [[Fraction(a <= i and j <= b) for i, j in pairs] for a, b in inner_bands]
        if len(band_rows) != len(pairs) - observed or rank(rows + band_rows) != len(pairs):
            raise ValueError(f"{host.name}, {n} bins: internal bands failed to complete the totals")

    # Drop each internal band in turn. Two probability tables keep both endpoint profiles
    # by exchanging second endpoints. Every other interval gives the same reading.
    half = Fraction(1, 2)
    for a, b in inner_bands:
        first = {(a, b): half, (a - 1, b + 1): half}
        second = {(a - 1, b): half, (a, b + 1): half}
        lhs, rhs = containment(first, n), containment(second, n)
        differences = {key: lhs[key] - rhs[key] for key in lhs if lhs[key] != rhs[key]}
        if differences != {(a, b): half}:
            raise ValueError(f"{n} bins: omitting {(a, b)} did not hide the predicted pair")


def check():
    # Testing each basis cell checks the linear identity on every table of these sizes.
    for n in range(1, 9):
        check_endpoint_rank(n)
        for x in range(n):
            for y in range(x, n):
                bands = containment({(x, y): 1}, n)
                if any(recover(bands, i, j) != int((x, y) == (i, j)) for i, j in bands):
                    raise ValueError(f"Failed to recover {(x, y)} on {n} bins")

    for make_host in HOSTS:
        host = make_host(BINS)
        readings = []
        for preparation in (PREP_I, PREP_II):
            table = {}
            for site, mass in zip(host.sites, prepare(host, preparation)):
                if mass:
                    x, y = host.x[site], host.y[site]
                    if x > y:
                        raise ValueError("The static control expects an exterior preparation")
                    table[x, y] = table.get((x, y), 0) + mass
            # A single cut counts intervals that straddle the cut, x <= k < y.
            cuts = [sum(m for (x, y), m in table.items() if x <= k < y) for k in range(BINS)]
            readings.append((cuts, containment(table, BINS)[1, 2]))
        expected_cuts = [Fraction(1, 2), 1, Fraction(1, 2), 0]
        if readings != [(expected_cuts, 0), (expected_cuts, Fraction(1, 2))]:
            raise ValueError(f"{host.name}: unexpected cut or containment readings {readings}")
    print("All single cuts tie. Both endpoints in bins 2–3: I = 0, II = 1/2.")
    print("1–8 bins: both endpoint profiles plus the internal bands have full rank on the shared "
          "address triangle. This rank is host-independent by construction. Removing any internal band leaves two probability tables indistinguishable.")


if __name__ == "__main__":
    check()
