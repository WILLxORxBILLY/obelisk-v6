"""Replay the four diagonal native-profile energies from the December 4 review."""

import csv
import math
from fractions import Fraction as F
from pathlib import Path


# Bin order in the two equal mixtures: I = (13, 24), II = (14, 23).
PAIRS = ((4, 6), (5, 7), (4, 7), (5, 6))
SLOPE_SQUARED = {30: F(1, 3), 45: F(1), 60: F(3)}
REFERENCE = Path(__file__).with_name("v3_entries.csv")


def inverse_radius_integral(center, width, panels):
    """Integral of one squared lobe divided by r, on the unit-slope cone."""
    def shell(j):
        u = j / panels
        v = float(width / center) * u
        log_ratio = math.log1p(-v * v / 4) - 2 * math.log1p(-v)
        return (1 - u) ** 2 * log_ratio

    # Both ends vanish. Composite Simpson on the dimensionless lobe radius.
    return float(width) / (3 * panels) * math.fsum(
        (4 if j % 2 else 2) * shell(j) for j in range(1, panels)
    )


def components(left, right, panels):
    x, y = F(left, 12), F(right, 12)
    d = y - x
    if not (0 < d < x and y + d <= 1):
        raise ValueError("These half-diamond formulas require support clear of the axis and within unit height")
    # The two lobes have disjoint interiors. Each constant squared meridional
    # derivative contributes the same integral before unit normalization.
    mass = sum(d ** 2 * (c / 6 - d / 40) for c in (x, y))
    depth = sum(c - d / 4 for c in (x, y)) / mass
    inv = sum(inverse_radius_integral(c, d, panels) for c in (x, y))
    angular_hat = (3 / (math.pi / 6) ** 2) * inv / float(mass)
    return depth, angular_hat


def readings(parts, profile, slope_squared, eta):
    q = eta / slope_squared
    cells = [depth * (1 + q) + (q * angular if profile == "hat" else 0)
             for depth, angular in parts]
    first, second = sum(cells[:2]) / 2, sum(cells[2:]) / 2
    return (*cells, first, second, second / first)


def main():
    with REFERENCE.open(newline="") as f:
        refs = list(csv.reader(f))
    header = ["angle", "profile", "E13", "E24", "E14", "E23", "I", "II", "II/I"]
    cases = [(angle, profile) for angle in SLOPE_SQUARED for profile in ("hat", "ring")]
    if refs[0] != header or [(int(row[0]), row[1]) for row in refs[1:]] != cases:
        raise ValueError("Incomplete or misordered v3 reference table")
    parts = [components(*pair, 512) for pair in PAIRS]
    refined = [components(*pair, 1024) for pair in PAIRS]
    print("angle profile       E13         E24         E14         E23           I          II      II/I   eta at 45°")
    for (angle, profile), row in zip(cases, refs[1:]):
        k2 = SLOPE_SQUARED[angle]
        values = readings(refined, profile, k2, F(1))
        coarse = readings(parts, profile, k2, F(1))
        # A fixed 45° host uses one calibrated coefficient across all cells
        # and both profiles for each target angle.
        eta = 1 / k2
        rival = readings(refined, profile, F(1), eta)
        expected = list(map(float, row[2:]))
        if len(expected) != len(values) or rival != values:
            raise ValueError(f"Entry count or calibrated rival mismatch at {angle}° {profile}")
        for name, v, c, ref in zip(header[2:], values, coarse, expected):
            if not math.isclose(v, c, rel_tol=1e-10) or not math.isclose(v, ref, rel_tol=1e-8):
                raise ValueError(f"{angle}° {profile} {name}: refined={v}, coarse={c}, v3={ref}")
        print(f"{angle:5} {profile:5}", *(f"{float(v):11.5f}" for v in values[:6]),
              f"{float(values[6]):9.6f}   {eta}")
    print("Checked 24 cell energies, six pairs of means and six ratios against v3 and the calibrated rival.")


if __name__ == "__main__":
    main()
