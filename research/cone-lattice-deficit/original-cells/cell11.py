apply_figure_style()
plt.rcParams.update({"font.size": 9, "axes.labelsize": 9, "axes.titlesize": 9, "xtick.labelsize": 8, "ytick.labelsize": 8,
                     "legend.fontsize": 8, "axes.spines.top": False, "axes.spines.right": False, "savefig.dpi": 400, "savefig.bbox": "tight"})
# Methods: cone_angle_map.png
# 1. Take every rational slope alpha = p/q (lowest terms, q <= 40, squarefree part of p <= 40) with cone half-angle atan(sqrt(alpha)) between 15 and 80 degrees.
# 2. Compute the predicted T^(3/2) deficit kappa(alpha) from the closed form: kappa45 * alpha^(1/4) * M^(-3/4) * product over primes p = 1 mod 4 dividing M of ((e+1) - (e-1) p^(-3/2)) / (1 + p^(-3/2)); zero if a prime 3 mod 4 divides M to an odd power. M = q times the squarefree part of p.
# 3. Divide by kappa45 * alpha^(1/4), the size the deficit would have if every slope behaved like 45 degrees, so the largest possible value is 1. Slopes with zero deficit are not drawn.
# 4. Open circles: the same quantity measured from exact lattice-point counts up to height 20,000 for 13 slopes (fit of the count remainder to T^(3/2), T log T and T over T = 2,000 to 20,000).
fig, ax = plt.subplots(figsize=(6.4, 3.4))
ax.vlines(pts[nz,0], 0, pts[nz,1], color="#9db4d6", lw=0.6)
ax.plot(pts[nz,0], pts[nz,1], "o", ms=1.8, color="#1f4e9c", label="predicted, 3,430 rational slopes")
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
findings = {k: v for k, v in found.items() if v}
print(f"layout check: {round(Image.open('cone_angle_map.png').size[0]/400,2)} in wide;", findings if findings else ("not checked" if () in found.values() else "nothing found"))
plt.close(fig)
