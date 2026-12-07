import numpy as np, math, os
CACHE = os.path.join(os.environ.get("CS_WORKDIR","."), ".cache"); os.makedirs(CACHE, exist_ok=True)

def zeta(s, N=200000):
    n = np.arange(1, N, dtype=np.float64)
    return np.sum(n**-s) + N**(1-s)/(s-1) + 0.5*N**-s + s*N**(-s-1)/12 - s*(s+1)*(s+2)*N**(-s-3)/720
def beta(s, N=2000000):
    k = np.arange(N, dtype=np.float64)
    c = np.cumsum((-1.0)**k / (2*k+1)**s)
    return 0.5*(c[-1]+c[-2])
z32, z3, b32 = zeta(1.5), zeta(3.0), beta(1.5)
F32_closed = z32**2*b32/((1+2**-1.5)*z3)

# f(k) = r2(k^2)/4 = prod over p = 1 mod 4 of (2a_p+1); exact integer sieve
K = 1_000_000
f = np.ones(K+1, dtype=np.int64)
isp = np.ones(K+1, dtype=bool); isp[:2] = False
for p in range(2, int(K**0.5)+1):
    if isp[p]: isp[p*p::p] = False
for p in np.nonzero(isp)[0]:
    if p % 4 != 1: continue
    j, pk = 1, int(p)
    while pk <= K:
        f[pk::pk] = f[pk::pk]*(2*j+1)//(2*j-1)
        j += 1; pk *= int(p)
kk = np.arange(1, K+1, dtype=np.float64)
partial = np.sum(f[1:]*kk**-1.5)
S = np.cumsum(f[1:]).astype(np.float64)
C1 = S[-1]/(K/math.pi) - math.log(K)          # sum_{k<=x} f ~ (x/pi)(log x + C1)
tail = (1/math.pi)*(2*(math.log(K)+C1) + 4)/math.sqrt(K)
F32_sum = partial + tail
print(f"zeta(3/2)={z32:.9f}  zeta(3)={z3:.9f}  beta(3/2)={b32:.9f}")
print(f"F(3/2): closed form {F32_closed:.5f} | direct sum + tail {F32_sum:.5f}")
print(f"check sum_(k<=x) f(k) ~ (x/pi) log x: ratio at 1e6 = {S[-1]/(K/math.pi*math.log(K)):.4f} (->1 slowly), C1={C1:.4f}")
c_res = 4*F32_closed/(math.pi*math.sqrt(2)); kappa = 2*c_res/3
print(f"bias per height c = {c_res:.5f};  kappa = {kappa:.5f}")
r2sq = 4*f   # r2(k^2) for k>=1
