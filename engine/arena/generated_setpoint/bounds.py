"""Rational enclosures for the static off-pad double layer on the 45-degree cone."""
from fractions import Fraction as F
from math import ceil, floor


P, Q = F(3, 8), F(1, 2)
SQRT2_LO, SQRT2_HI = F("1.414213"), F("1.414214")
# Classical bounds 223/71 < pi < 22/7 suffice throughout.
PI_LO, PI_HI = F(223, 71), F(22, 7)


def angle_slopes(radius, a):
    """Bound |azimuth| / |v| in the developed square (u,v) about radius."""
    # phi = sqrt(2) atan(v/(sqrt(2)*radius+u)).
    near = SQRT2_LO * radius - a
    far = SQRT2_HI * radius + a
    if near <= a:
        raise ValueError("Pad too near the apex for the azimuth bounds")
    z_max = a / near
    # z - z^3/3 <= atan(z) <= z for z >= 0.
    return SQRT2_LO * (1 - z_max**2 / 3) / far, SQRT2_HI / near


def magnitude_bounds(source, receiver, a, receiver_is_tent):
    """Absolute return per unit peak jump, with a unit-integral receiver."""
    source_lo, source_hi = angle_slopes(source, a)
    receiver_lo, receiver_hi = angle_slopes(receiver, a)
    # Reflecting v changes the sign of phi and preserves each pad measure.
    # For the independent source and receive points, E(delta^2) is the sum
    # of the two angular second moments. E(v^2) is a^2/6 for the normalized
    # tent and a^2/3 for the uniform mask. The emitted tent has integral a^2.
    variance_divisor = 6 if receiver_is_tent else 3
    mean_square_lo = a**2 * (source_lo**2 / 6 + receiver_lo**2 / variance_divisor)
    mean_square_hi = a**2 * (source_hi**2 / 6 + receiver_hi**2 / variance_divisor)
    delta_max = a * (source_hi + receiver_hi)
    # The center separation is sqrt(2)*|q-p|. Each surface geodesic from
    # its center to a pad point is at most sqrt(2)*a, bounding the 3D chord.
    separation = abs(receiver - source)
    distance_lo = SQRT2_LO * (separation - 2*a)
    distance_hi = SQRT2_HI * (separation + 2*a)
    if distance_lo <= 0 or delta_max >= 1 or receiver <= a:
        raise ValueError("Pad separation, radius or angular span outside certificate")
    # The absolute kernel per physical area is
    # r_receiver*(1-cos(delta))/(4*pi*sqrt(2)*distance^3).
    # Slant radius is sqrt(2)*r; the triangle inequality gives |r-center|<=a.
    lo = (a**2 * (receiver-a) * mean_square_lo * (F(1, 2)-delta_max**2/24)
          / (4*PI_HI*SQRT2_HI*distance_hi**3))
    hi = a**2 * (receiver+a) * mean_square_hi / (8*PI_LO*SQRT2_LO*distance_lo**3)
    return lo, hi


def decimal_bounds(bounds):
    """Use outward rounding for display; the inequalities use exact fractions."""
    digits = 18
    scale = 10**digits
    lo, hi = bounds
    if not 0 < lo <= hi:
        raise ValueError("Expected positive absolute returns")
    return [f"{n // scale}.{n % scale:0{digits}d}"
            for n in (floor(lo*scale), ceil(hi*scale))]


def certificate(half_side=F(1, 1024)):
    """JSON-ready bounds for square pads with matched send/read physical lengths."""
    a = F(half_side)
    if not (0 < a < min(P, (Q-P)/2) and SQRT2_LO**2 < 2 < SQRT2_HI**2):
        raise ValueError("Invalid pad size or square-root enclosure")
    # Both directions use the same area-normalized receiver tent and the
    # same unit-peak source tent. In the common product integral, exchanging
    # arguments changes the absolute kernel by r_q/r_p, point by point.
    ratio = (Q-a)/(P+a), (Q+a)/(P-a)
    readings = {}
    for direction, source, receiver in (("private_to_shared", P, Q), ("shared_to_private", Q, P)):
        readings[direction] = {
            name: decimal_bounds(magnitude_bounds(source, receiver, a, tent))
            for name, tent in (("matched_tent", True), ("uniform_receiver", False))
        }
    return {
        "pad_half_side": str(a),
        "absolute_return_per_unit_peak_jump": readings,
        "matched_tent_forward_over_reverse": [str(v) for v in ratio],
    }
