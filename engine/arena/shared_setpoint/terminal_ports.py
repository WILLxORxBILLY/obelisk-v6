"""Exact checks of two surface-value terminals under the certified two-mode match."""
import json
from fractions import Fraction as F
from pathlib import Path
import sys

from profiles import EXTENT, PRIVATE, SHARED
from terminal_rival import sign_change
from terminal_timing import timing_certificate

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
from hosts import HOSTS


def responses(mass, rows):
    """Boundary Gram matrix, up to 1/det(mass), in unnormalized native modes."""
    a, b, c = mass
    if a <= 0 or a*c <= b*b:
        raise ValueError("The two modes must have a positive definite Gram")
    return [[x*(c*u - b*v) + y*(a*v - b*u) for u, v in rows] for x, y in rows]


def cross_ratio(k):
    return abs(k[0][1]*k[1][0] / (k[0][0]*k[1][1]))


def ratio_from_overlap(g_squared, u):
    """u = M12/M22, with the bulk squared normalized overlap held fixed."""
    return (1-u)**2 / (1 - 2*u + u*u/g_squared)


def table_controls(mass, target):
    """Run the assigned two-mode rival on a pair table in each registered lattice.

    The stored amplitudes are the coefficients of the two named templates.
    Choosing their metric and boundary rows is part of this rival. The lattice
    transport experiment supplies neither these functions nor a native trace.
    """
    n = 16
    addresses = [(int(n*PRIVATE[0]), int(n*SHARED)), (int(n*SHARED), int(n*PRIVATE[1]))]
    results = {}
    for make in HOSTS:
        host = make(n)
        keys = [(host.x[s], host.y[s]) for s in host.sites]
        if not all(pair in keys for pair in addresses):
            raise ValueError(f"{host.name} cannot host these two pair addresses")
        # Incidence gives the terminal rows: which cell touches this endpoint?
        pads = (addresses[0][0], addresses[0][1])
        rows = [[int(p in pair) for pair in addresses] for p in pads]
        answer = cross_ratio(responses(mass, rows))
        if answer != target:
            raise ValueError(f"{host.name} table countermodel failed")
        results[host.name] = str(answer)
    return results


def check():
    fixture = json.loads((HERE / "certificate.json").read_text())
    g_squared = F(fixture["cone_gram_squared_off_diagonal"])
    mass = tuple(map(F, fixture["cone_mass_11_12_22"]))
    m11, m12, m22 = mass
    if m12*m12 != g_squared*m11*m22:
        raise ValueError("Inconsistent original cone Gram")

    # Positive scalar pad factors cancel. These rows include a nontrivial pair
    # of gains so the calculation actually tests the cancellation.
    k = responses(mass, [(2, 0), (3, 3)])
    cone = cross_ratio(k)
    independent_gains = [[k[i][j] * (3, -7)[i] * (11, 5)[j] for j in range(2)] for i in range(2)]
    if cone != F(2401, 4453) or cone != cross_ratio(independent_gains):
        raise ValueError("Cone ratio or terminal-gain control failed")

    h1, h2 = EXTENT
    normal_ratio = (h1/h2)*(3 - h1/h2)/2
    flat = fixture["full_flat_match"]
    low, high = map(F, flat["private_to_shared_width_bounds"][1])
    # For either host U=M12/M22. On the flat host the common tangential
    # integral cancels, leaving the cross-normal integral divided by the
    # squared-normal integral and by the second cell's two lobe widths.
    u_min = normal_ratio / (1 + high)
    u_max = normal_ratio / (1 + low)
    if not 0 < u_min <= u_max < 1 or not 0 < g_squared < 1:
        raise ValueError("Outside the decreasing branch of the ratio")
    lower = ratio_from_overlap(g_squared, u_max)
    upper = ratio_from_overlap(g_squared, u_min)
    interval = (F("0.53641"), F("0.53646"))
    if not interval[0] < lower <= upper < interval[1] < cone:
        raise ValueError("Surface terminals did not certify disjoint readings")

    # For the local value-plus-slope countermodel the required relative
    # factor t_c/t_f equals u_c/u_f because g is common to both hosts.
    cone_u = m12/m22
    slope_lengths = []
    for u in (u_min, u_max):
        t = cone_u/u
        beta = (t-1) / (t/h1 - 1/h2)
        if not (beta < 0 and u*(1-beta/h2)/(1-beta/h1) == cone_u):
            raise ValueError("Local trace-plus-slope rematch failed")
        slope_lengths.append(beta)
    if not all(F("-0.0008") < b < F("-0.0006") for b in slope_lengths):
        raise ValueError("Unexpected boundary mixing length")
    if cross_ratio([[F(4), F(6)], [F(6), F(9)]]) != 1:
        raise ValueError("Single active mode control failed")
    return {
        "value_only_cone": str(cone),
        "value_only_matched_flat_outer_bounds": list(map(str, interval)),
        "value_only_matched_flat_from_width_bounds": list(map(str, (lower, upper))),
        "one_shared_pad_late_to_early_power": timing_certificate(fixture, g_squared, cone_u, (u_min, u_max)),
        "local_mixed_port_beta_bounds": list(map(str, sorted(slope_lengths))),
        "one_active_mode": "1",
        "homogeneous_value_only_rematch": sign_change(fixture, mass, g_squared),
        "assigned_pair_table_rivals": table_controls(mass, cone),
    }


if __name__ == "__main__":
    verified = check()
    if verified != json.loads((HERE / "surface-certificate.json").read_text()):
        raise ValueError("Surface response differs from its recorded certificate")
    print(json.dumps(verified, indent=2))
