"""Preflight bounds for a shared-pad equilibrium read. No specimen data are bundled."""
import argparse
from fractions import Fraction as F

D = F(16, 15)
GAIN = (F(199, 200), F(201, 200))
SETTLING = F(1, 2000)
READ_ERROR = F(1, 1000)
SHARE_ERROR = F(1, 200)
REFERENCES = {
    "equal halves": (F(21, 4), F(11, 4), F(1, 2)),
    "integrated areas": (F(16, 3), F(8, 3), F(8, 15)),
}


def observed(low, high):
    assert low > SETTLING
    return (GAIN[0] * (low - SETTLING) - READ_ERROR,
            GAIN[1] * (high + SETTLING) + READ_ERROR)


def ranges(tolerance):
    def capacity(x):
        return x * (1 - tolerance), x * (1 + tolerance)

    v_min, v_max = capacity(8)
    result = {"connected": observed(1 / (D * v_max), 1 / (D * v_min))}
    for name, (exterior, interior, p) in REFERENCES.items():
        e_min, e_max = capacity(exterior)
        i_min, i_max = capacity(interior)
        p_min, p_max = p - SHARE_ERROR, p + SHARE_ERROR
        # The shared self decreases in p throughout this box, and decreases in each capacity.
        assert 0 <= p_min <= p_max < e_min / (e_min + i_max) < 1
        def response(share, ve, vi):
            return (share**2 / ve + (1-share)**2 / vi) / D
        result[name] = observed(response(p_max, e_max, i_max), response(p_min, e_min, i_min))
    return result


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--qualified-reading", type=F, metavar="Y",
                        help="Compare a normalized read to the 1%% intervals; qualification is external.")
    read = parser.parse_args().qualified_reading
    for percent in (1, 2):
        intervals = ranges(F(percent, 100))
        print(f"Capacity tolerance ±{percent}%")
        for name, (lo, hi) in intervals.items():
            print(f"  {name}: [{lo}, {hi}]  (~{float(lo):.9f} to {float(hi):.9f})")
        gap = intervals["integrated areas"][0] - intervals["connected"][1]
        print(f"  integrated-area lower minus connected upper: {gap} (~{float(gap):.9f})")
        assert intervals["equal halves"][0] > intervals["connected"][1]
        assert gap != 0 and (gap > 0) == (percent == 1)
        if percent == 1 and read is not None:
            fits = [name for name, (lo, hi) in intervals.items() if lo <= read <= hi]
            print("  Conditional memberships:", ", ".join(fits) or "none")
            print("  Independent qualification must be checked against the forecast.")


if __name__ == "__main__":
    main()
