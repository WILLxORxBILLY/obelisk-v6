apply_figure_style()
plt.rcParams.update({"font.size": 9, "axes.labelsize": 9, "axes.titlesize": 9, "xtick.labelsize": 8, "ytick.labelsize": 8,
                     "axes.spines.top": False, "axes.spines.right": False, "savefig.dpi": 400, "savefig.bbox": "tight"})
# Methods: cone45_boundary_term.png
# 1. For each integer height z from 0 to 20,000, count exactly the integer points (x, y) with x^2 + y^2 <= a*z^2, for a = 1 (45-degree cone), a = 2, and a = pi/3 (irrational slope).
# 2. Add up these counts to get N(T), the number of integer points in the cone up to height T.
# 3. Subtract the smooth volume terms a*pi*T^3/3 + a*pi*T^2/2, and divide what is left by T^(3/2).
# 4. Dashed lines: the predicted limits -kappa (a = 1), -kappa/sqrt(2) (a = 2) and 0 (irrational), with kappa = (8/(3*pi*sqrt(2))) * zeta(3/2)^2 * beta(3/2) / ((1 + 2^(-3/2)) * zeta(3)), from the Hardy-Voronoi series for the circle problem.
fig, ax = plt.subplots(figsize=(6.0, 3.4))
ax.plot(idx, R1[idx]/idx**1.5, color=C45, lw=1.4)
ax.plot(idx, R2c[idx]/idx**1.5, color=C2, lw=1.1)
ax.plot(idx, Ri[idx]/idx**1.5, color=CIRR, lw=1.0)
for y, c in ((-kappa, C45), (-kappa/math.sqrt(2), C2), (0.0, CIRR)):
    ax.axhline(y, color=c, lw=0.8, ls="--")
xe = idx[-1]
ax.text(xe*1.02, R1[xe]/xe**1.5, "45° cone", color=C45, va="center", fontsize=8)
ax.text(xe*1.02, R2c[xe]/xe**1.5, "slope² = 2", color=C2, va="center", fontsize=8)
ax.text(xe*1.02, Ri[xe]/xe**1.5, "irrational slope", color=CIRR, va="center", fontsize=8)
ax.text(9000, -kappa+0.04, f"predicted −κ = −{kappa:.3f}", color=C45, fontsize=8, va="bottom")
ax.set_xlabel("Cone height T")
ax.set_ylabel("(N(T) − volume terms) / T^(3/2)")
ax.set_title("Rational cones lose a fixed multiple of T^(3/2) points; irrational ones do not", loc="left")
ax.set_xlim(0, T); ax.set_ylim(-2.35, 0.2)
fig.savefig("cone45_boundary_term.png")
found = render_check(fig, final_width_in=7.2, min_pt=7)
findings = {k: v for k, v in found.items() if v}
saved_w = round(Image.open("cone45_boundary_term.png").size[0]/400, 2)
print(f"layout check: {saved_w} in wide;", findings if findings else ("not checked" if () in found.values() else "nothing found"))
plt.close(fig)
