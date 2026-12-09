"""Run one candidate law on every host and say, exactly, which hosts it separates.

Standard library only. Three kinds of result are kept apart in the output:
  exact   a statement checked in Fractions at this lattice size. A tie is exact for every time at
          the strengths run; `ties_at_every_strength` is a separate identity covering every strength,
  float   a float64 number at one time, for comparison with earlier runs,
  n/a     the law asks for something the host does not have.

The law run here (`transport`): amounts move between linked sites at rate conductance times the
difference of densities; with `g > 0` every site also exchanges with its mirror partner at
conductance g * (mean of the two volumes). Two preparations with equal endpoint totals are
evolved; the reading pools both endpoints, Q = (totals by radial depth + totals by vertical
depth) / 2, on four bins. The question for each host is whether Q ever differs between them.
"""
import hashlib, json, math, sys
from fractions import Fraction as F
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
import hosts as H

BINS = 4
FLOAT_TIE_ATOL = 1e-12  # absolute total-variation gap, each preparation has unit mass
BENCHMARK_STRENGTHS = (F(0), F(1, 4), F(1), F(4))
PREP_I = [(0, 2), (1, 3)]      # (depth bin, radius bin), half the amount on each block
PREP_II = [(0, 3), (1, 2)]


def generator(h, g=F(0), transport=True):
    """L with du/dt = L u for amounts u: L[a][b] is the rate into a from b."""
    ix = {s: a for a, s in enumerate(h.sites)}
    N = len(ix)
    C = [[F(0)] * N for _ in range(N)]
    if transport:
        for (a, b), c in h.links.items():
            C[ix[a]][ix[b]] += c; C[ix[b]][ix[a]] += c
    if g:
        for s in h.sites:
            p = h.partner[s]
            if ix[s] < ix[p]:
                c = g * (h.vol[s] + h.vol[p]) / 2
                C[ix[s]][ix[p]] += c; C[ix[p]][ix[s]] += c
    col = [sum(C[a][b] for a in range(N)) for b in range(N)]
    V = [h.vol[s] for s in h.sites]
    return [[(C[a][b] - (col[b] if a == b else 0)) / V[b] for b in range(N)] for a in range(N)]


def pooled(h):
    m = h.n // BINS
    Q = [[F(0)] * len(h.sites) for _ in range(BINS)]
    for a, s in enumerate(h.sites):
        Q[h.y[s] // m][a] += F(1, 2); Q[h.x[s] // m][a] += F(1, 2)
    return Q


def prepare(h, cells):
    u = [F(0)] * len(h.sites)
    ix = {s: a for a, s in enumerate(h.sites)}
    for (a, b) in cells:
        blk = h.block(a, b, BINS)
        tot = sum(h.seed[s] for s in blk)
        if not tot:
            raise ValueError(f"{h.name}: preparation block {(a, b)} has no seed mass")
        for s in blk: u[ix[s]] += F(1, 2) * h.seed[s] / tot
    return u


def mv(A, v): return [sum(x * y for x, y in zip(row, v) if x and y) for row in A]
def mm(A, B):
    Bt = list(zip(*B))
    return [[sum(x * y for x, y in zip(row, col) if x and y) for col in Bt] for row in A]


def rank(rows):
    rows = [list(r) for r in rows]; rk = 0
    for c in range(len(rows[0]) if rows else 0):
        p = next((i for i in range(rk, len(rows)) if rows[i][c]), None)
        if p is None: continue
        rows[rk], rows[p] = rows[p], rows[rk]
        for i in range(rk + 1, len(rows)):
            if rows[i][c]:
                f = rows[i][c] / rows[rk][c]
                rows[i] = [x - f * y for x, y in zip(rows[i], rows[rk])]
        rk += 1
    return rk


def expm_apply(L, u, t):
    """float64 e^{tL} u by scaling and squaring (pure Python, small matrices only)."""
    N = len(L)
    A = [[float(x) * t for x in row] for row in L]
    norm = max(math.fsum(abs(x) for x in row) for row in A) or 1.0
    s = max(0, int(math.ceil(math.log2(norm))) + 3)
    A = [[x / 2 ** s for x in row] for row in A]
    # The stiff partner comparison squares many times. Use the same compensated
    # dot products across Python versions (the builtin float sum changed in 3.12).
    def fm(left, right):
        columns = list(zip(*right))
        return [[math.fsum(x * y for x, y in zip(row, column)) for column in columns]
                for row in left]
    E = [[float(i == j) for j in range(N)] for i in range(N)]; T = [row[:] for row in E]
    for k in range(1, 14):
        T = [[x / k for x in row] for row in fm(T, A)]
        E = [[x + y for x, y in zip(r1, r2)] for r1, r2 in zip(E, T)]
    for _ in range(s): E = fm(E, E)
    return [math.fsum(x * float(y) for x, y in zip(row, u)) for row in E]


def run(h, g):
    """Exact verdict and a float gap for one host at one partner-exchange strength."""
    if g and not h.has_partner:
        return {"verdict": "n/a", "why": "the host has no mirror partner to exchange with"}
    L, Q = generator(h, g, transport=bool(h.links)), pooled(h)
    d = [a - b for a, b in zip(prepare(h, PREP_I), prepare(h, PREP_II))]
    out = {"same_start": not any(mv(Q, d)), "zero_generator": not any(any(row) for row in L)}
    QL = mm(Q, L)
    out["reading_evolves_on_its_own"] = rank(Q + QL) == rank(Q)
    v, first = d, None
    for k in range(len(h.sites)):          # Q L^k d = 0 for k < dim  =>  Q e^{tL} d = 0 for all t
        q = mv(Q, v)
        if any(q): first = (k, q); break
        v = mv(L, v)
    if first is None:
        out["verdict"] = "tie"
        out["why"] = ("exact: the two pooled readings are equal at every time" +
                      (", because the reading evolves on its own from equal starts" if out["reading_evolves_on_its_own"] else ""))
        if out["zero_generator"]:
            out["why"] = "exact: the generator is zero and the two pooled readings start equal"
    else:
        out["verdict"] = "separates"
        out["first_order"] = first[0]
        out["first_coefficient"] = [str(x) for x in first[1]]
        out["why"] = f"exact: derivative {first[0]} of the pooled gap at time 0 is nonzero"
    sc = (h.n / 4) ** 2
    out["float_gap_t1"] = 0.5 * sum(abs(x) for x in mv([[float(x) for x in r] for r in Q], expm_apply(L, d, sc)))
    return out


def fine_pooled(h):
    """The pooled reading on all n bins (the four-bin reading is a sum of its rows)."""
    Q = [[F(0)] * len(h.sites) for _ in range(h.n)]
    for a, s in enumerate(h.sites):
        Q[h.y[s]][a] += F(1, 2); Q[h.x[s]][a] += F(1, 2)
    return Q


def ties_at_every_strength(h):
    """Exact, for all g and all times at once. Write the generator as L0 + g L1. If the fine pooled
    reading R satisfies R L1 = 0 (exchange is invisible to it), R L0 = M R for some M (it evolves on
    its own under transport) and R d = 0 (equal starts), then R e^{t(L0 + g L1)} d = 0 for every g
    and t."""
    if not h.has_partner: return None
    L0, R = generator(h, F(0), transport=bool(h.links)), fine_pooled(h)
    L1 = [[x - y for x, y in zip(r1, r0)] for r1, r0 in zip(generator(h, F(1), transport=bool(h.links)), L0)]
    d = [a - b for a, b in zip(prepare(h, PREP_I), prepare(h, PREP_II))]
    return (not any(any(r) for r in mm(R, L1))) and rank(R + mm(R, L0)) == rank(R) and not any(mv(R, d))


def lumping_certificate(n):
    """What ties the round cone to the single weighted table, and what does not.

    S adds a site's amount to its partner's; E spreads a table amount over the two partners in
    proportion to volume (equal density). Exact checks:
      pair_averaged_generator_is_table   S L_cone E = L_table: the table's generator is the cone's,
                                         averaged over each partner pair. This is the generator of
                                         the cone in the limit of strong exchange, where partners
                                         are held at equal density.
      reading_agrees, preparations_agree the reading and both preparations correspond under S, E.
      equal_density_is_preserved         whether transport alone keeps partners at equal density.
                                         It does not, so at finite exchange strength the cone is
                                         NOT the table; only the limit is.
    Float: the cone's gap at strengths 64 and 4096 beside the table's, to show the approach.
    """
    c, t = H.Cone3D(n), H.WeightedTable(n)
    ci = {s: a for a, s in enumerate(c.sites)}; ti = {s: a for a, s in enumerate(t.sites)}
    key = lambda s: (max(s[1], s[2]), min(s[1], s[2]))
    S = [[F(0)] * len(ci) for _ in ti]; E = [[F(0)] * len(ti) for _ in ci]
    for s in c.sites:
        S[ti[key(s)]][ci[s]] = F(1)
        E[ci[s]][ti[key(s)]] = c.vol[s] / (c.vol[s] + c.vol[c.partner[s]])
    Lc, Et = generator(c), [list(col) for col in zip(*E)]
    r, _ = H.rings(n)
    return {
        "pair_averaged_generator_is_table": mm(mm(S, Lc), E) == generator(t),
        "reading_agrees": mm(pooled(c), E) == pooled(t),
        "preparations_agree": mv(S, prepare(c, PREP_I)) == prepare(t, PREP_I)
                              and mv(S, prepare(c, PREP_II)) == prepare(t, PREP_II),
        "equal_density_is_preserved": rank(Et + [list(col) for col in zip(*mm(Lc, E))]) == rank(Et),
        "table_weight_is_x_plus_y_off_surface": all(t.vol[(i, j)] == F(i + j + 1, n) for (i, j) in t.sites if i != j),
        "surface_cell_weight_is_its_ring_weight": all(t.vol[(k, k)] == r[k] for k in range(n)),
        "float_gap_cone_g64": run(c, F(64) / (F(n, 4) ** 2))["float_gap_t1"],
        "float_gap_cone_g4096": run(c, F(4096) / (F(n, 4) ** 2))["float_gap_t1"],
        "float_gap_table": run(t, F(0))["float_gap_t1"],
    }


def monotone_null(n):
    """Arithmetic on rounded published overlaps, plus a pointwise monotone example.

    The Lean theorem strict_exterior_apex_order orders the two squared distances. Applying a
    strictly decreasing function reverses that order. This argument concerns point samples.
    The published overlaps instead integrate a computed field against finite patches.
    """
    g_r, g_v, M, published = 0.25359259, 0.14314555, -1.04006211, -0.00574917
    predicted = (g_r - g_v) ** 2 * (1 / (1 - M) + 1 / M)
    h = H.MonotoneNull(n)
    f = lambda k: 1 / (1 + 2 * F(2 * k + 1, 2 * n) ** 2)       # 1/(1 + squared apex distance) at a surface bin
    diffs = {s: f(h.x[s]) - f(h.y[s]) for s in h.sites if s[0] == "E"}
    off = [v for s, v in diffs.items() if s[1] != s[2]]
    on = [v for s, v in diffs.items() if s[1] == s[2]]
    positive = bool(off) and all(v > 0 for v in off)
    coincident = bool(on) and all(v == 0 for v in on)
    arithmetic = abs(predicted - published) < 5e-8
    return {
        "source": "candidates/two-setpoint/results.md (rounded published inputs)",
        "copied_inputs": {"g_r": g_r, "g_v": g_v, "M": M},
        "difference_port_change_published": published,
        "difference_port_change_from_overlaps": round(predicted, 8),
        "formula_reproduces_published": arithmetic,
        "null_positive_on_every_off_surface_cell": positive,
        "null_zero_on_every_surface_cell": coincident,
        "point_field": "1/(1 + squared apex distance)",
        "geometry_theorem": "Obelisk.strict_exterior_apex_order",
        "verdict": ("Rounded-input arithmetic agrees. " if arithmetic else "Rounded-input arithmetic differs. ")
                   + ("The nearer setpoint has the greater point-field value, and coincident setpoints "
                      "have equal values by construction." if positive and coincident else
                      "The point-field sign check failed."),
    }


def arena(n=4, strengths=BENCHMARK_STRENGTHS):
    if n < BINS or n % BINS:
        raise ValueError(f"lattice size must be a positive multiple of {BINS}")
    strengths = tuple(strengths)
    res = {"lattice": n, "bins": BINS, "law": "transport, with partner exchange at strength g",
           "time_convention": "At physical time 1, evolve for (n/4)^2 generator units with exchange g/(n/4)^2. "
                              "first_coefficient is the unscaled derivative Q L^k d in generator time at zero.",
           "hosts": {}, "strengths": [str(g) for g in strengths]}
    for make in H.HOSTS:
        h = make(n)
        if h.name in res["hosts"]:
            raise ValueError(f"duplicate transport host {h.name}")
        res["hosts"][h.name] = {"what": h.what, "sites": len(h.sites),
                                "geometry": h.geometry(),
                                "ties_at_every_strength": ties_at_every_strength(h),
                                "runs": {str(g): run(h, g / (F(n, 4) ** 2)) for g in strengths}}
    res["cone_and_the_weighted_table"] = lumping_certificate(n)
    res["two_setpoint_against_monotone_null"] = monotone_null(n)
    return res


def verdicts(res):
    """What `check` compares against the committed certificate: exact content only."""
    keep = {"lattice": res["lattice"], "hosts": {}}
    for name, h in res["hosts"].items():
        keep["hosts"][name] = {g: {k: r[k] for k in ("verdict", "first_order", "first_coefficient",
                                                      "same_start", "reading_evolves_on_its_own", "zero_generator") if k in r}
                               for g, r in h["runs"].items()}
        keep["hosts"][name]["ties_at_every_strength"] = h["ties_at_every_strength"]
        keep["hosts"][name]["geometry"] = h["geometry"]
    keep["lumping"] = {k: v for k, v in res["cone_and_the_weighted_table"].items() if isinstance(v, bool)}
    null = res["two_setpoint_against_monotone_null"]
    keep["monotone_null"] = {k: null[k] for k in ("null_positive_on_every_off_surface_cell",
                                                  "null_zero_on_every_surface_cell")}
    return keep


def float_gap_errors(res):
    """Check exact ties at t=1 and the observed t=1 separations in these benchmark runs.

    A nonzero Taylor derivative at zero permits a zero gap at a later time. A small
    sampled gap for an exact separation fails this numerical regression only.
    """
    errors = []
    for name, h in res["hosts"].items():
        for g, r in h["runs"].items():
            verdict = r["verdict"]
            if verdict == "n/a":
                continue
            gap = r["float_gap_t1"]
            row = f"{name} g={g}"
            if not math.isfinite(gap) or gap < 0:
                errors.append(f"{row}: invalid t=1 gap {gap}")
            elif verdict == "tie" and gap > FLOAT_TIE_ATOL:
                errors.append(f"{row}: t=1 gap {gap} exceeds tolerance for an exact all-time tie")
            elif (verdict == "separates" and gap <= FLOAT_TIE_ATOL and res["lattice"] in (4, 8)
                  and name in ("Cone3D", "Cone3DExactArea", "OrderedTable", "WeightedTable")
                  and F(g) in BENCHMARK_STRENGTHS):
                errors.append(f"{row}: previously resolved t=1 gap is within tolerance ({gap})")
    return errors


def table(res):
    gs = res["strengths"]
    lines = ["| Host | " + " | ".join(f"g = {g}" for g in gs) + " | Every g and time |",
             "|---|" + "---|" * (len(gs) + 1)]
    for name, h in res["hosts"].items():
        cells = []
        for g in gs:
            r = h["runs"][g]
            cells.append("n/a" if r["verdict"] == "n/a" else
                         "tie (zero generator)" if r.get("zero_generator") else
                         "tie (exact)" if r["verdict"] == "tie" else f"separates, {r['float_gap_t1']:.10f}")
        every = h.get("ties_at_every_strength")
        cells.append("n/a" if every is None else "tie (exact identity)" if every else "no")
        lines.append(f"| {name} | " + " | ".join(cells) + " |")
    return "\n".join(lines)


if __name__ == "__main__":
    n = int(sys.argv[1]) if len(sys.argv) > 1 else 4
    res = arena(n)
    print(table(res))
    print("\ncone and the weighted table:", res["cone_and_the_weighted_table"])
    print("two-setpoint vs monotone null:", res["two_setpoint_against_monotone_null"])
    if "--write" in sys.argv:
        if errors := float_gap_errors(res):
            sys.exit("\n".join(errors))
        out = Path(__file__).resolve().parent / "certs" / f"transport_n{n}.json"
        body = json.dumps({"exact": verdicts(res), "full": res}, indent=1, sort_keys=True)
        out.write_text(body + "\n")
        print("wrote", out.name, hashlib.sha256(body.encode()).hexdigest()[:16])
