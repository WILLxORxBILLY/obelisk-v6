"""Verify rational continuum enclosures and the meridian control on each finite host."""
import json
from fractions import Fraction as F
from pathlib import Path
import sys

from backing import backing_certificate
from bounds import P, Q, PI_HI, PI_LO, SQRT2_HI, SQRT2_LO, angle_slopes, certificate

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
from hosts import HOSTS


def monopole_gap(a):
    """Enclose the cone minus unbacked planar monopole transfer for matched tents."""
    slopes = [angle_slopes(center, a) for center in (P, Q)]
    delta_max = a * sum(upper for _, upper in slopes)
    if not 0 < delta_max < 1:
        raise ValueError("Taylor bound requires these local angular patches")
    # The height-symmetric marginals have zero odd azimuthal moments.
    # For a normalized tent, E(v²)=a²/6 and E(v⁴)=a⁴/15.
    fourth = [a**4*((s**4+t**4)/15 + s*s*t*t/6) for s, t in zip(*slopes)]
    near = SQRT2_LO*(Q-P-2*a)
    far = SQRT2_HI*(Q-P+2*a)
    # For true azimuth difference d, the squared-distance difference is
    # 2*r_p*r_q times (d⁴/48 - d⁶/960 + ...), an alternating series here.
    # Rationalize 1/D_cone - 1/D_flat; its denominator is at most 2*far³.
    lo = (a*a*(P-a)*(Q-a)*fourth[0]*(1-delta_max**2/20)
          / (4*PI_HI*48*far**3))
    hi = a*a*(P+a)*(Q+a)*fourth[1] / (4*PI_LO*48*near**3)
    if not F(4, 10**19) < lo < hi < F(5, 10**19):
        raise ValueError("Could not certify the absolute monopole contrast")
    return ["4e-19", "5e-19"]


def check():
    result = certificate()
    lo, hi = map(F, result["matched_tent_forward_over_reverse"])
    if not 1 < lo < Q/P < hi:
        raise ValueError("The cone directions were not separated")
    # Embed the native diagonal addresses in one straight meridian. The
    # source normal is perpendicular to that generator at every address.
    # These finite hosts supply neither a resolved azimuth nor a 3D Green law.
    controls = {}
    for make in HOSTS:
        n = 16
        host = make(n)
        pads = [[s for s in host.sites if host.x[s] == host.y[s] == int(n*r)]
                for r in (P, Q)]
        if any(not sites for sites in pads):
            raise ValueError(f"Missing surface address on {host.name}")
        offsets = [(F(host.x[b]-host.x[a], n), F(host.y[b]-host.y[a], n))
                   for a in pads[0] for b in pads[1]]
        if any(dr == 0 or dr-dz != 0 for dr, dz in offsets):
            raise ValueError(f"Unexpected one-meridian normal offset on {host.name}")
        controls[host.name] = "0"
    result["one_meridian_point_dipole_control"] = controls
    result["tilted_grounded_plane"] = backing_certificate(result)
    result["cone_minus_free_flat_monopole_outer_bounds"] = monopole_gap(F(result["pad_half_side"]))
    return result


if __name__ == "__main__":
    actual = check()
    if sys.argv[1:] == ["--emit"]:
        print(json.dumps(actual, indent=2))
    elif sys.argv[1:]:
        raise SystemExit("Expected no argument or --emit")
    elif actual != json.loads((HERE / "certificate.json").read_text()):
        raise SystemExit("Generated setpoint certificate differs from the recorded result")
    else:
        print("Finite-area cone sign and directional bounds verified; eight meridian controls tied.")
