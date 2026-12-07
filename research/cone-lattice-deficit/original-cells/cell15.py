def kappa_hex_pred(alpha):
    al = Fraction(alpha); c = Fraction(4*al.numerator, 3*al.denominator)   # 4p/(3q) reduced = u/v
    u, v = c.numerator, c.denominator
    Mh = v*sqfree_part(u)
    w = 1.0
    for pr, e in factor(Mh).items():
        if pr % 3 == 2 and e % 2 == 1: return 0.0, Mh
        if pr % 3 == 1: w *= ((e+1) - (e-1)*pr**-1.5)/(1 + pr**-1.5)
    return (2/3)*float(al)**0.25/(math.pi*V_hex*math.sqrt(2))*(4*Mh/3)**-0.75*6*H32*w, Mh
KHEX = (2/3)/(math.pi*V_hex*math.sqrt(2))*(4/3)**-0.75*6*H32     # normalized maximum for the hex lattice
hex_out = []
for (label, af, _, kfit) in hex_rows:
    if abs(af - math.pi/3) < 1e-12: kp, Mh = 0.0, None
    else: kp, Mh = kappa_hex_pred(Fraction(af).limit_denominator(100))
    hex_out.append((label, af, Mh, kp, kfit))
    print(f"HEX {label:24s} M'={Mh}  predicted={kp:.4f}  fitted={kfit:.4f}  normalized (max=1) predicted={kp/(KHEX*af**0.25):.4f} measured={kfit/(KHEX*af**0.25):.4f}")
with open("kappa_hex_lattice.csv", "w", newline="") as fh:
    wtr = csv.writer(fh); wtr.writerow(["slope", "alpha", "half_angle_deg", "M_resonance_class", "kappa_predicted", "kappa_fitted_T2000_to_20000", "normalized_predicted", "normalized_measured"])
    for (label, af, Mh, kp, kfit) in hex_out:
        wtr.writerow([label, f"{af:.6f}", f"{math.degrees(math.atan(math.sqrt(af))):.4f}", Mh, f"{kp:.5f}", f"{kfit:.5f}", f"{kp/(KHEX*af**0.25):.5f}", f"{kfit/(KHEX*af**0.25):.5f}"])

# two-lattice angle map
hex_pts = []
for q_ in range(1, 41):
    for p_ in range(1, 41*41):
        if math.gcd(p_, q_) != 1 or sqfree_part(p_) > 40: continue
        ang = math.degrees(math.atan(math.sqrt(p_/q_)))
        if not (15 <= ang <= 80): continue
        kp, _ = kappa_hex_pred(Fraction(p_, q_))
        hex_pts.append((ang, kp/(KHEX*(p_/q_)**0.25)))
hex_pts = np.array(hex_pts); hnz = hex_pts[:,1] > 0
apply_figure_style()
plt.rcParams.update({"font.size": 9, "axes.labelsize": 9, "axes.titlesize": 9, "xtick.labelsize": 8, "ytick.labelsize": 8,
                     "legend.fontsize": 8, "axes.spines.top": False, "axes.spines.right": False, "savefig.dpi": 400, "savefig.bbox": "tight"})
# Methods: lattice_dependence.png
# 1. Two lattices with integer layers in z: square layers (points (x, y) in Z^2) and hexagonal layers (points a(1,0) + b(1/2, sqrt3/2)).
# 2. For every rational slope alpha = p/q (lowest terms, q <= 40, squarefree part of p <= 40) with half-angle atan(sqrt(alpha)) between 15 and 80 degrees, compute the predicted T^(3/2) deficit from the Voronoi resonance formula of that lattice (dual vectors w with |w|^2 * alpha a perfect square).
# 3. Divide by alpha^(1/4) and by the largest possible value for that lattice, so that each panel peaks at 1. Slopes with zero deficit are not drawn.
# 4. Open circles: the same quantity measured from exact lattice-point counts up to height 20,000 (fit of the count remainder to T^(3/2), T log T and T over T = 2,000 to 20,000): 13 slopes on the square lattice, 4 rational slopes on the hexagonal lattice.
fig, axs = plt.subplots(2, 1, figsize=(6.4, 5.0), sharex=True, gridspec_kw={"hspace": 0.18})
for ax, P, nzm, meas, name in ((axs[0], pts, nz, (meas_ang, meas_g), "Square layers (Z³)"),
                                (axs[1], hex_pts, hnz, None, "Hexagonal layers")):
    ax.vlines(P[nzm,0], 0, P[nzm,1], color="#9db4d6", lw=0.6)
    ax.plot(P[nzm,0], P[nzm,1], "o", ms=1.8, color="#1f4e9c")
    ax.axvline(45, color="#c0392b", lw=0.8, ls=":")
    ax.set_ylim(-0.04, 1.12); ax.set_xlim(14, 81)
    ax.text(15, 1.06, name, fontsize=9, va="center")
    ax.set_ylabel("Normalized deficit")
mh_ang = [math.degrees(math.atan(math.sqrt(af))) for (_, af, Mh, kp, kf) in hex_out if Mh is not None]
mh_g = [kf/(KHEX*af**0.25) for (_, af, Mh, kp, kf) in hex_out if Mh is not None]
axs[0].plot(meas_ang, meas_g, "o", ms=6, mfc="none", mec="#c0392b", mew=1.1)
axs[1].plot(mh_ang, mh_g, "o", ms=6, mfc="none", mec="#c0392b", mew=1.1)
axs[0].annotate("45°: peak", (45, 1.0), xytext=(6, -2), textcoords="offset points", fontsize=8, color="#c0392b", va="top")
axs[1].annotate(f"45°: {hex_out[0][4]/KHEX:.2f} of peak", (45, hex_out[0][4]/KHEX), xytext=(6, 4), textcoords="offset points", fontsize=8, color="#c0392b")
axs[1].annotate("40.9°", (math.degrees(math.atan(math.sqrt(0.75))), 1.0), xytext=(-4, 3), textcoords="offset points", ha="right", fontsize=8, color="#1f4e9c")
axs[1].annotate("60°", (60, 1.0), xytext=(4, 3), textcoords="offset points", fontsize=8, color="#1f4e9c")
axs[1].set_xlabel("Cone half-angle (degrees)")
axs[0].set_title("The peak angle belongs to the lattice, not to the cone", loc="left")
fig.savefig("lattice_dependence.png")
found = render_check(fig, final_width_in=7.2, min_pt=7)
print("layout check:", {k: v for k, v in found.items() if v} or "nothing found")
plt.close(fig)
