def factor(n):
    f_, d = {}, 2
    while d*d <= n:
        while n % d == 0: f_[d] = f_.get(d, 0) + 1; n //= d
        d += 1
    if n > 1: f_[n] = f_.get(n, 0) + 1
    return f_
def kappa_pred2(alpha):
    # alpha = p/q lowest terms; resonant n satisfy n*alpha = m^2 (m integer)  <=>  n = q * p0 * j^2, p0 = squarefree part of p
    a = Fraction(alpha); p, q = a.numerator, a.denominator
    p0 = sqfree_part(p); M = q*p0
    w = 1.0
    for pr, e in factor(M).items():
        if pr % 4 == 3 and e % 2 == 1: return 0.0, M
        if pr % 4 == 1: w *= ((e+1) - (e-1)*pr**-1.5)/(1 + pr**-1.5)
    return KAPPA1*float(a)**0.25*M**-0.75*w, M
rows2 = []
for (s_al, af, _, _, kfit) in rows:
    al = Fraction(s_al); kp, M = kappa_pred2(al)
    rows2.append((s_al, af, M, kp, kfit))
    print(f"alpha={s_al:>5}  half-angle={math.degrees(math.atan(math.sqrt(af))):6.2f}  M={M:3d}  predicted={kp:.4f}  fitted={kfit:.4f}  diff={kfit-kp:+.4f}  normalized k/(k1*alpha^1/4)={kp/(KAPPA1*af**0.25):.4f}")
with open("kappa_by_slope.csv", "w", newline="") as fh:
    wtr = csv.writer(fh); wtr.writerow(["alpha", "half_angle_deg", "M_resonance_class", "kappa_predicted", "kappa_fitted_T2000_to_20000", "normalized_kappa_over_kappa45"])
    for r_ in rows2: wtr.writerow([r_[0], f"{math.degrees(math.atan(math.sqrt(r_[1]))):.4f}", r_[2], f"{r_[3]:.5f}", f"{r_[4]:.5f}", f"{r_[3]/(KAPPA1*r_[1]**0.25):.5f}"])
print("max |diff| =", round(max(abs(r_[4]-r_[3]) for r_ in rows2), 4))
