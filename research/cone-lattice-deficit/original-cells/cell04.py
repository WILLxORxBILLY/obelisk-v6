alpha2 = 2
D2 = np.zeros(T+1, dtype=np.int64)
for z in range(T+1):
    R2i = alpha2*z*z
    xm = math.isqrt(R2i)
    x = np.arange(0, xm+1, dtype=np.int64)
    v = R2i - x*x
    s = np.floor(np.sqrt(v.astype(np.float64))).astype(np.int64)
    s += ((s+1)*(s+1) <= v); s -= (s*s > v)
    c = 2*s + 1
    D2[z] = c[0] + 2*c[1:].sum()
N2 = np.cumsum(D2)
R2c = N2 - alpha2*(math.pi*Tz**3/3 + math.pi*Tz**2/2)
coef2, *_ = np.linalg.lstsq(A, R2c[m], rcond=None)
kappa2_pred = 2.17641/math.sqrt(2)
print("fit slope^2=2 [T^1.5, T logT, T] =", np.round(coef2, 4), f" predicted T^1.5 coeff = -{kappa2_pred:.4f}")
np.savez(os.path.join(CACHE, "cone_counts.npz"), D1=D1, B1=B1, Di=Di, D2=D2)
