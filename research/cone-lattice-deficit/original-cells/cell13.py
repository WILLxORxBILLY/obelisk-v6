import time
V_hex = math.sqrt(3)/2
def cone_R_hex(alpha, T=20000, exact=True):
    if exact:
        a_ = Fraction(alpha); p, q = a_.numerator, a_.denominator; af = float(a_)
    else:
        af = float(alpha)
    Dz = np.zeros(T+1, dtype=np.int64)
    for z in range(T+1):
        if exact:
            amax = math.isqrt((4*p*z*z)//(3*q))
            a = np.arange(0, amax+1, dtype=np.int64)
            K = (4*p*z*z - 3*q*a*a)//q
            s = np.floor(np.sqrt(K.astype(np.float64))).astype(np.int64); s += ((s+1)**2 <= K); s -= (s*s > K)
        else:
            amax = int(math.floor(math.sqrt(4*af*z*z/3)))
            a = np.arange(0, amax+1, dtype=np.int64)
            K = np.floor(4*af*z*z - 3*a.astype(np.float64)**2)
            s = np.floor(np.sqrt(np.maximum(K, 0))).astype(np.int64)
        cnt = np.where(a % 2 == 0, 2*(s//2)+1, 2*((s+1)//2))   # t = 2b+a with t = a (mod 2), |t| <= s
        Dz[z] = cnt[0] + 2*cnt[1:].sum()
    N = np.cumsum(Dz); Tz_ = np.arange(T+1, dtype=np.float64)
    return N - (2*math.pi*af/math.sqrt(3))*(Tz_**3/3 + Tz_**2/2)
# sanity: hex disk count for x=1 is 7 (origin + 6 neighbours)
assert cone_R_hex(Fraction(1), T=1)[1] + (2*math.pi/math.sqrt(3))*(1/3+1/2) - 1 == 7

# prediction: kappa_hex(alpha) = (2/3) * alpha^(1/4)/(pi*V*sqrt2) * sum over resonant dual vectors |w|^(-3/2)
def Lchi3(s, N=3_000_000):
    k = np.arange(N, dtype=np.float64)
    return float(np.sum((3*k+1)**-s - (3*k+2)**-s))
H32 = z32**2*Lchi3(1.5)/(z3*(1+3**-1.5))
pref = lambda al: (2/3)*float(al)**0.25/(math.pi*V_hex*math.sqrt(2))*6*H32
pred_hex = {Fraction(1): pref(1)*2**-1.5, Fraction(3,4): pref(Fraction(3,4))*(3/4)**0.75, Fraction(3): pref(3)*(3/4)**0.75}
t0 = time.time()
hex_rows = []
for al, label in ((Fraction(1), "45.00 deg (alpha=1)"), (Fraction(3,4), "40.89 deg (alpha=3/4)"), (Fraction(3), "60.00 deg (alpha=3)"),
                  (Fraction(1,3), "30.00 deg (alpha=1/3)"), (math.pi/3, "irrational (alpha=pi/3)")):
    R = cone_R_hex(al, exact=isinstance(al, Fraction))
    coef, *_ = np.linalg.lstsq(A, R[m], rcond=None)
    af = float(al); kp = pred_hex.get(al, float("nan")) if isinstance(al, Fraction) else 0.0
    hex_rows.append((label, af, kp, -coef[0]))
    print(f"HEX {label:24s} predicted kappa={kp:.4f}  fitted={-coef[0]:.4f}   normalized fitted/alpha^1/4={-coef[0]/af**0.25:.4f}")
print("seconds:", round(time.time()-t0,1))
print(f"predicted ratio, hex lattice, 45 deg vs 40.89 deg (normalized): {2**-1.5/(3/4)**0.75:.4f}")
