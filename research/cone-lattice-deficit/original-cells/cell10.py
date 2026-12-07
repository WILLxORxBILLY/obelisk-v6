def g_norm(M):
    w = 1.0
    for pr, e in factor(M).items():
        if pr % 4 == 3 and e % 2 == 1: return 0.0
        if pr % 4 == 1: w *= ((e+1) - (e-1)*pr**-1.5)/(1 + pr**-1.5)
    return M**-0.75*w
gs = np.array([g_norm(M) for M in range(2, 100001)])
print(f"max normalized deficit over M=2..100000: {gs.max():.4f} at M={2+int(gs.argmax())}  (M=1 gives 1.0000)")

# angle map: all alpha = p/q with p, q <= 40, half-angle 15..80 deg
pts = []
for q_ in range(1, 41):
    for p_ in range(1, 41*41):
        if math.gcd(p_, q_) != 1: continue
        al = Fraction(p_, q_)
        if al.numerator > 40*40: continue
        ang = math.degrees(math.atan(math.sqrt(float(al))))
        if not (15 <= ang <= 80): continue
        if q_ > 40 or sqfree_part(p_) > 40: continue
        kp, M = kappa_pred2(al)
        pts.append((ang, kp/(KAPPA1*float(al)**0.25), str(al)))
pts = np.array([(a_, g_) for a_, g_, _ in pts])
print("rational slopes plotted:", len(pts), " with nonzero deficit:", int((pts[:,1] > 0).sum()))

apply_figure_style()
plt.rcParams.update({"font.size": 9, "axes.labelsize": 9, "axes.titlesize": 9, "xtick.labelsize": 8, "ytick.labelsize": 8,
                     "legend.fontsize": 8, "axes.spines.top": False, "axes.spines.right": False, "savefig.dpi": 400, "savefig.bbox": "tight"})
# Methods: cone_angle_map.png
# 1. Take every rational slope alpha = p/q (lowest terms, small p and q, as listed in the cell) with cone half-angle atan(sqrt(alpha)) between 15 and 80 degrees.
# 2. Compute the predicted T^(3/2) deficit kappa(alpha) from the closed form: kappa45 * alpha^(1/4) * M^(-3/4) * product over primes p = 1 mod 4 dividing M of ((e+1) - (e-1) p^(-3/2)) / (1 + p^(-3/2)); zero if a prime 3 mod 4 divides M to an odd power. M = q times the squarefree part of p.
# 3. Divide by kappa45 * alpha^(1/4), the size the deficit would have if every slope behaved like 45 degrees, so the maximum possible value is 1.
# 4. Open circles: the same quantity measured from exact lattice-point counts up to height 20,000 for 13 slopes (fit of the count remainder to T^(3/2), T log T and T over T = 2,000 to 20,000).
fig, ax = plt.subplots(figsize=(6.4, 3.4))
nz = pts[:,1] > 0
ax.vlines(pts[nz,0], 0, pts[nz,1], color="#9db4d6", lw=0.6)
ax.plot(pts[nz,0], pts[nz,1], "o", ms=1.8, color="#1f4e9c")
meas_ang = np.array([math.degrees(math.atan(math.sqrt(r_[1]))) for r_ in rows2])
meas_g = np.array([r_[4]/(KAPPA1*r_[1]**0.25) for r_ in rows2])
ax.plot(meas_ang, meas_g, "o", ms=6, mfc="none", mec="#c0392b", mew=1.1, label="measured (exact counts, 13 slopes)")
for ang, lab in ((45.0, "45°  (tan = 1)"), (math.degrees(math.atan(2)), "tan = 2"), (math.degrees(math.atan(3)), "tan = 3")):
    ax.annotate(lab, (ang, 1.0), xytext=(0, 6), textcoords="offset points", ha="center", fontsize=8, color="#1f4e9c")
ax.set_xlabel("Cone half-angle (degrees)")
ax.set_ylabel("Deficit / (κ₄₅·α^(1/4))")
ax.set_title("The boundary deficit peaks only where tan(half-angle) is an integer", loc="left", pad=14)
ax.set_xlim(14, 81); ax.set_ylim(-0.04, 1.14)
ax.legend(loc="upper left", frameon=False, bbox_to_anchor=(0.0, 0.93))
fig.savefig("cone_angle_map.png")
found = render_check(fig, final_width_in=7.2, min_pt=7)
findings = {k: v for k, v in found.items() if v}
print(f"layout check: {round(Image.open('cone_angle_map.png').size[0]/400,2)} in wide;", findings if findings else ("not checked" if () in found.values() else "nothing found"))
plt.close(fig)
