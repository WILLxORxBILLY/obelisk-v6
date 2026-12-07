import time
def cone_R(alpha, T=20000, exact=True):
    if exact:
        a = Fraction(alpha); p, q = a.numerator, a.denominator; af = float(a)
    else:
        af = float(alpha)
    D = np.zeros(T+1, dtype=np.int64)
    for z in range(T+1):
        Rr = (p*z*z)//q if exact else af*z*z
        xm = math.isqrt(Rr) if exact else int(math.floor(math.sqrt(Rr)))
        x = np.arange(0, xm+1, dtype=np.int64)
        if exact:
            v = Rr - x*x
            s = np.floor(np.sqrt(v.astype(np.float64))).astype(np.int64); s += ((s+1)**2 <= v); s -= (s*s > v)
        else:
            s = np.floor(np.sqrt(np.maximum(Rr - x.astype(np.float64)**2, 0.0))).astype(np.int64)
        c = 2*s + 1
        D[z] = c[0] + 2*c[1:].sum()
    N = np.cumsum(D)
    Tz = np.arange(T+1, dtype=np.float64)
    return N - af*(math.pi*Tz**3/3 + math.pi*Tz**2/2)
alphas = [Fraction(1), Fraction(9,16), Fraction(16,9), Fraction(4), Fraction(1,4), Fraction(2), Fraction(1,2),
          Fraction(5), Fraction(5,4), Fraction(10), Fraction(3), Fraction(1,3), Fraction(7,2)]
rows = []
t0 = time.time()
for al in alphas:
    R = cone_R(al)
    coef, *_ = np.linalg.lstsq(A, R[m], rcond=None)
    kp, D = kappa_pred(al)
    rows.append((str(al), float(al), D, kp, -coef[0]))
    print(f"alpha={str(al):>5}  half-angle={math.degrees(math.atan(math.sqrt(float(al)))):6.2f} deg  D={D:2d}  "
          f"kappa predicted={kp:.4f}  fitted={-coef[0]:.4f}  diff={-coef[0]-kp:+.4f}")
print("seconds:", round(time.time()-t0, 1))
import csv
with open("kappa_by_slope.csv", "w", newline="") as fh:
    wtr = csv.writer(fh); wtr.writerow(["alpha", "alpha_float", "half_angle_deg", "squarefree_class_D", "kappa_predicted", "kappa_fitted_T20000"])
    for r_ in rows: wtr.writerow([r_[0], f"{r_[1]:.6f}", f"{math.degrees(math.atan(math.sqrt(r_[1]))):.4f}", r_[2], f"{r_[3]:.5f}", f"{r_[4]:.5f}"])
