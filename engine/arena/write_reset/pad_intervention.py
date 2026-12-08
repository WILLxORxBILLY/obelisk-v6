"""Synchronized local powers and a sham-controlled pad intervention at four depths."""
from fractions import Fraction as Q
from itertools import combinations

from baseline import basis, contact, solve

from propagation import BASE_PAIRS, HOSTS, PAIRS, Walk


def check_complete_contacts():
    """Compare the all-size expression with direct midpoint solves at small sizes."""
    for n in range(3, 13):
        pairs = tuple(combinations(range(n), 2))
        # All single-source choices agree up to a permutation of the pads.
        _, stored = contact(pairs, basis(len(pairs), 0), (0,) * n)
        spill = Q(4, (n + 1) * (n + 2))
        assert stored == [n * spill if k in pairs[0] else -spill for k in range(n)]


def check_diagonal_extension():
    """Hypothetical loop sources use one reciprocal coefficient on both directions."""
    for n in range(2, 13):
        strict = [[int(k in pair) for k in range(n)]
                  for pair in combinations(range(n), 2)]
        for weight in (1, 2):
            loops = [[weight * int(i == k) for k in range(n)] for i in range(n)]
            columns = strict + loops
            midpoint = [[int(i == j) + Q(sum(b[i]*b[j] for b in columns), 4)
                         for j in range(n)] for i in range(n)]
            alpha = Q(4, n + 2 + weight**2)
            divisor = 2*n + 2 + weight**2
            # All sources are permutations of these two representatives.
            for source in (strict[0], loops[0]):
                actual = solve(midpoint, source)
                expected = [alpha * (v - Q(sum(source), divisor)) for v in source]
                assert actual == expected
            max_inactive = 2 * alpha / divisor
            strict_active = alpha * (1 - Q(2, divisor))
            loop_active = weight * alpha * (1 - Q(1, divisor))
            assert max_inactive < strict_active < loop_active


def pad_hits(walk, source_pair):
    launch = [0] * walk.size
    launch[walk.cells[0, source_pair]] = 1
    (state,), den = walk.advance([launch], 1)
    # The meters see only their local dwell powers. The source label is used
    # to prepare the trial and to score the result after acquisition.
    return tuple(Q(state[walk.pads[0, k]], den)**2 > Q(1, 40) for k in (1, 2))


def check_coincidences(walk):
    for k in (1, 2):
        slot = walk.pads[0, k]
        reflection = Q(dict(walk.scatter.rows[slot])[slot], walk.scatter.den)
        assert Q(1, 3) <= abs(reflection) <= 1
    hits = {pair: pad_hits(walk, pair) for pair in PAIRS}
    for pair, bits in hits.items():
        assert bits == tuple(k in pair for k in (1, 2))
    for prep, expected in ((BASE_PAIRS[:2], 0), (BASE_PAIRS[2:], Q(1, 2))):
        first, second = zip(*(hits[p] for p in prep))
        assert sum(first) == sum(second) == 1
        assert Q(sum(a*b for a, b in zip(first, second)), 2) == expected
        # Average over all four independent pairings of these two trials.
        assert Q(sum(a*b for a in first for b in second), 4) == Q(1, 4)


def power_differences(walk, contact_on, ticks):
    """Exact unconditional flip-minus-sham receiver power, equal source weights."""
    states, den = walk.advance(walk.launch(), 1)
    sender, receiver = (walk.pads[0, k] for k in (1, 2))
    flipped = [v.copy() for v in states]
    for v in flipped:
        v[sender] = -v[sender]
    paired = states + flipped
    result = []
    for _ in range(ticks):
        if contact_on:
            paired, den = walk.advance(paired, den)
        else:
            paired = [walk.scatter.apply(v) for v in paired]
            den *= walk.scatter.den
        result.append(Q(sum(f[receiver]**2 - s[receiver]**2
                            for s, f in zip(paired[:4], paired[4:])), 4 * den**2))
    return result


def main():
    check_complete_contacts()
    check_diagonal_extension()
    for make_host in HOSTS:
        host = make_host(4)
        walk = Walk(host, delayed=False)
        check_coincidences(walk)
        engaged, = power_differences(walk, True, 1)
        interrupted = power_differences(walk, False, 3)
        assert engaged != 0
        if host.name == "MonotoneNull":
            assert engaged == Q(112, 50625)
            assert not any(interrupted)
            # With identity contact and identity scatter no later tick changes any slot.
            assert all(dict(row) == {i: walk.scatter.den}
                       for i, row in enumerate(walk.scatter.rows))
            onset = None
        else:
            onset = next(t for t, gap in enumerate(interrupted, start=1) if gap)
            assert onset == (2 if host.name == "MatchedCylinder" else 3)
        print(host.name, "contact on:", engaged, "contact off onset:", onset,
              "power change:", interrupted[onset - 1] if onset else 0)


if __name__ == "__main__":
    main()
