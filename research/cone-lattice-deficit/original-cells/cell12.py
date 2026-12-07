apply_figure_style()
plt.rcParams.update({"font.size": 9, "axes.labelsize": 9, "axes.titlesize": 9, "xtick.labelsize": 8, "ytick.labelsize": 8,
                     "legend.fontsize": 8, "axes.spines.top": False, "axes.spines.right": False, "savefig.dpi": 400, "savefig.bbox": "tight"})
# Methods: cone_angle_map.png
# 1. Take every rational slope alpha = p/q (lowest terms, q <= 40, squarefree part of p <= 40) with cone half-angle atan(sqrt(alpha)) between 15 and 80 degrees.
# 2. Compute the predicted T^(3/2) deficit kappa(alpha) from the closed form: kappa45 * alpha^(1/4) * M^(-3/4) * product over primes p = 1 mod 4 dividing M of ((e+1) - (e-1) p^(-3/2)) / (1 + p^(-3/2)); zero if a prime 3 mod 4 divides M to an odd power. M = q times the squarefree part of p.
# 3. Divide by kappa45 * alpha^(1/4), the size the deficit would have if every slope behaved like 45 degrees, so the largest possible value is 1. Slopes with zero deficit are not drawn.
# 4. Open circles: the same quantity measured from exact lattice-point counts up to height 20,000 for 13 slopes (fit of the count remainder to T^(3/2), T log T and T over T = 2,000 to 20,000).
n_all, n_nz = len(pts), int(nz.sum())
fig, ax = plt.subplots(figsize=(6.4, 3.4))
ax.vlines(pts[nz,0], 0, pts[nz,1], color="#9db4d6", lw=0.6)
ax.plot(pts[nz,0], pts[nz,1], "o", ms=1.8, color="#1f4e9c", label=f"predicted, nonzero ({n_nz:,} of {n_all:,} slopes)")
ax.plot(meas_ang, meas_g, "o", ms=6, mfc="none", mec="#c0392b", mew=1.1, label="measured, 13 slopes")
for ang, lab in ((45.0, "45° (tan = 1)"), (math.degrees(math.atan(2)), "tan = 2"), (math.degrees(math.atan(3)), "tan = 3")):
    ax.annotate(lab, (ang, 1.0), xytext=(0, 6), textcoords="offset points", ha="center", fontsize=8, color="#1f4e9c")
ax.set_xlabel("Cone half-angle (degrees)")
ax.set_ylabel("Deficit / (κ₄₅·α^(1/4))")
ax.set_title("The boundary deficit peaks only where tan(half-angle) is an integer", loc="left", pad=22)
ax.set_xlim(14, 81); ax.set_ylim(-0.04, 1.1)
ax.legend(loc="lower left", bbox_to_anchor=(0.0, 1.0), ncol=2, frameon=False, borderaxespad=0.1)
fig.savefig("cone_angle_map.png")
found = render_check(fig, final_width_in=7.2, min_pt=7)
print("layout check:", {k: v for k, v in found.items() if v} or "nothing found")
plt.close(fig)

maxdiff = max(abs(r_[4]-r_[3]) for r_ in rows2)
report = f"""# Lattice-point deficit of rational cones (Obelisk boundary-cone note)

**Status.** Derived and checked by exact computation in this analysis. Not peer-reviewed. A quick literature search did not find it. It is probably known to specialists in lattice-point problems.

## Result

For a rational slope α = p/q > 0 in lowest terms, let

N_α(T) = #{{(x, y, z) ∈ Z³ : x² + y² ≤ α z², 0 ≤ z ≤ T}}.

Then

N_α(T) = πα (T³/3 + T²/2) − κ(α) · T^(3/2) + o(T^(3/2)),

κ(α) = κ₄₅ · α^(1/4) · M^(−3/4) · Π over primes p ≡ 1 (mod 4) dividing M of [(e_p + 1) − (e_p − 1) p^(−3/2)] / (1 + p^(−3/2)),

where M = q × (squarefree part of p) and e_p is the exponent of p in M. If a prime p ≡ 3 (mod 4) divides M to an odd power, then κ(α) = 0.

κ₄₅ = (8 / (3π√2)) · ζ(3/2)² · β(3/2) / ((1 + 2^(−3/2)) · ζ(3)) = {KAPPA1:.5f}  (β is the Dirichlet beta function).

**Consequences**

1. The 45° cone (α = 1) loses κ₄₅ · T^(3/2) ≈ {KAPPA1:.4f} · T^(3/2) lattice points against its smooth volume terms.
2. κ(α) / α^(1/4) ≤ κ₄₅, with equality only when tan(half-angle) = √α is a positive integer. So 45° is the narrowest cone that reaches the maximum. It is also the only self-dual circular cone.
3. The 30° and 60° cones (α = 1/3 and α = 3) have κ = 0.
4. With an irrational slope (α = π/3 was tested), no T^(3/2) term appears in the counts.

![Normalized lattice-point remainder for three cones](cone45_boundary_term.png)

Remainder N(T) − volume terms, divided by T^(3/2), for the 45° cone, the cone with α = 2, and the cone with α = π/3. Dashed lines are the predicted limits. The curves approach them slowly, because lower-order terms (T log T and T) are present.

![Normalized deficit against cone half-angle](cone_angle_map.png)

Predicted normalized deficit κ(α) / (κ₄₅ · α^(1/4)) for {n_all:,} rational slopes ({n_nz:,} nonzero), with 13 measured values. The value is 1 only where tan(half-angle) is an integer.

## Mechanism

Hardy's formula for the circle problem gives the error at radius² = x as a sum of waves: (x^(1/4)/π) Σ r(n) n^(−3/4) cos(2π√(nx) − 3π/4). At x = α z², the waves with √(nα) an integer have the same phase, cos(−3π/4) = −1/√2, at every height z. These are the n = M j². Together they take about (α^(1/4)/(π√2)) · S · √z points away at each height, where S = Σ_j r(M j²) (M j²)^(−3/4). The sum over z gives κ(α) · T^(3/2). All other waves oscillate and cancel.

## Proof sketch (not checked by a second person)

Use the truncated Voronoi formula with N = T^(6/5). For a non-resonant n, |nα − m²| ≥ 1/q, so 1/‖√(nα)‖ ≪ q√(nα). The non-resonant part is then ≪ T^(1/2) N^(3/4). The truncation error is ≪ T^(2+ε) N^(−1/2). Heights z ≤ T^(0.85) are bounded with |P(x)| ≪ x^(1/3). This gives an error O(T^(7/5+ε)). The sketch assumes the standard truncated Voronoi formula for r(n) with error O(x^(1/2+ε) N^(−1/2)); its exact range of validity was not checked here.

## Checks

- Constant: the closed form for Σ r(k²)/4 · k^(−3/2) gives 3.62608; the direct sum (k ≤ 10⁶, with tail estimate) gives 3.62544.
- Euler-factor step: brute-force sums of r(D j²) j^(−3/2) for D = 2, 5, 10, 13 and 3 agree with the closed form within 0.3% (limited by the tail estimate).
- Exact counts up to T = 20,000 for 13 slopes: largest |fitted − predicted| = {maxdiff:.4f} (kappa_by_slope.csv).
- The normalized deficit over all M = 2 … 100,000 is at most 0.5946 (at M = 2), so the maximum 1 occurs only at M = 1.

## Tags (owner's rule)

- The mathematical statement: derived from established literature (Hardy–Voronoi), confirmed numerically. It is not itself established literature.
- Its use in Obelisk: FORMAL CANDIDATE BRIDGE. It gives the fixed 45° cone a measurable boundary invariant that depends on the angle. It does not choose a governing law.

## Open items

- The lower-order terms (T log T and T) are not resolved.
- For irrational slopes, a proof of o(T^(3/2)) needs a Diophantine condition on α.
- The literature check is incomplete.
"""
with open("cone_boundary_deficit.md", "w", encoding="utf-8") as fh: fh.write(report)
print("report written,", len(report), "chars")
