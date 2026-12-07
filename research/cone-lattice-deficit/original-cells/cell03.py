import numpy as np, math, os, time
T = 20000
alpha_irr = math.pi/3          # irrational slope^2, close to 1 (45 deg has alpha=1)
D1 = np.zeros(T+1, dtype=np.int64); B1 = np.zeros(T+1, dtype=np.int64); Di = np.zeros(T+1, dtype=np.int64)
t0 = time.time()
for z in range(T+1):
    x = np.arange(0, z+1, dtype=np.int64)
    v = z*z - x*x
    s = np.floor(np.sqrt(v.astype(np.float64))).astype(np.int64)
    s += ((s+1)*(s+1) <= v); s -= (s*s > v)
    cnt = 2*s + 1
    D1[z] = cnt[0] + 2*cnt[1:].sum()
    sq = (s*s == v)
    w = np.where(v > 0, 2, 1)*sq
    B1[z] = w[0] + 2*w[1:].sum()
    # irrational cone: x^2+y^2 <= alpha z^2
    R2 = alpha_irr*z*z
    xm = int(math.floor(math.sqrt(R2)))
    xi = np.arange(0, xm+1, dtype=np.float64)
    si = np.floor(np.sqrt(np.maximum(R2 - xi*xi, 0.0))).astype(np.int64)
    ci = 2*si + 1
    Di[z] = ci[0] + 2*ci[1:].sum()
print("loop s:", round(time.time()-t0,1))
Tz = np.arange(T+1, dtype=np.float64)
N1 = np.cumsum(D1); Ni = np.cumsum(Di); Bc = np.cumsum(B1)
R1 = N1 - (math.pi*Tz**3/3 + math.pi*Tz**2/2)
Ri = Ni - alpha_irr*(math.pi*Tz**3/3 + math.pi*Tz**2/2)
kappa = 2.17641
pred1 = -kappa*Tz**1.5 + (2/math.pi)*Tz*np.log(np.maximum(Tz,1))
print("sanity: r2(25)=", B1[5], " r2(z^2) cum check vs 4*f:", np.array_equal(B1[1:2001], 4*f[1:2001]))
for t in (1000, 2000, 5000, 10000, 15000, 20000):
    print(f"T={t:6d}  R45/T^1.5={R1[t]/t**1.5:+.4f}  (pred {pred1[t]/t**1.5:+.4f})   "
          f"[R45-pred]/T={(R1[t]-pred1[t])/t:+.3f}   R_irr/T^1.5={Ri[t]/t**1.5:+.4f}")
# least-squares fit on T in [2000, 20000]
m = (Tz >= 2000)
A = np.vstack([Tz[m]**1.5, Tz[m]*np.log(Tz[m]), Tz[m]]).T
coef1, *_ = np.linalg.lstsq(A, R1[m], rcond=None)
coefi, *_ = np.linalg.lstsq(A, Ri[m], rcond=None)
print("fit 45deg   [T^1.5, T logT, T] =", np.round(coef1, 4), " predicted T^1.5 coeff = -2.1764, TlogT = +0.6366")
print("fit irrational [T^1.5, T logT, T] =", np.round(coefi, 4))
np.savez(os.path.join(CACHE, "cone_counts.npz"), D1=D1, B1=B1, Di=Di)
