def per_height_hex(alpha, T=20000):
    a_ = Fraction(alpha); p, q = a_.numerator, a_.denominator
    E = np.zeros(T+1)
    for z in range(T+1):
        amax = math.isqrt((4*p*z*z)//(3*q))
        a = np.arange(0, amax+1, dtype=np.int64)
        K = (4*p*z*z - 3*q*a*a)//q
        s = np.floor(np.sqrt(K.astype(np.float64))).astype(np.int64); s += ((s+1)**2 <= K); s -= (s*s > K)
        cnt = np.where(a % 2 == 0, 2*(s//2)+1, 2*((s+1)//2))
        E[z] = cnt[0] + 2*cnt[1:].sum() - (2*math.pi/math.sqrt(3))*float(a_)*z*z
    return E
# r_hex(N) = 6 * sum_{d|N} chi_-3(d), N <= NMAX
NMAX = 2_000_000
chi = np.zeros(NMAX+1); idx_ = np.arange(NMAX+1); chi[idx_ % 3 == 1] = 1; chi[idx_ % 3 == 2] = -1
rh = np.zeros(NMAX+1)
for d in range(1, NMAX+1):
    if chi[d] != 0: rh[d::d] += chi[d]
rh *= 6; rh[0] = 1
assert rh[1] == 6 and rh[3] == 6 and rh[7] == 12
def S_brute(alpha):
    # sum over dual vectors w (|w|^2 = 4N/3) with |w|^2*alpha a perfect integer square, of |w|^-3/2, N <= NMAX
    al = Fraction(alpha); tot = 0.0
    Ns = np.nonzero(rh[1:])[0] + 1
    for N in Ns:
        v = Fraction(4*int(N), 3)*al
        if v.denominator == 1 and math.isqrt(v.numerator)**2 == v.numerator:
            tot += rh[N]*(4*N/3)**-0.75
    return tot
for al in (Fraction(3,4), Fraction(1), Fraction(1,3), Fraction(3)):
    E = per_height_hex(al)
    zz = np.arange(len(E)); sel = zz >= 5000
    c_meas = -np.mean(E[sel]/np.sqrt(zz[sel]))
    S = S_brute(al)
    c_pred = float(al)**0.25/(math.pi*V_hex*math.sqrt(2))*S
    print(f"HEX alpha={str(al):>4}: per-height bias c measured={c_meas:.4f}  predicted from brute S (N<=2e6)={c_pred:.4f}  S={S:.4f}")
