import numpy as np, math, time, os
os.makedirs(os.path.join(os.environ.get("CS_WORKDIR","."), ".cache"), exist_ok=True)

# ---- constants computed here (no scipy on this VM) ----
def zeta(s, N=200000):
    n = np.arange(1, N, dtype=np.float64)
    head = np.sum(n**-s)
    # Euler-Maclaurin tail from N
    tail = N**(1-s)/(s-1) + 0.5*N**-s + s*N**(-s-1)/12 - s*(s+1)*(s+2)*N**(-s-3)/720
    return head + tail
def beta(s, N=2000000):
    # Dirichlet beta: sum (-1)^k/(2k+1)^s ; average of two partial sums
    k = np.arange(N, dtype=np.float64)
    t = (-1)**k / (2*k+1)**s
    c = np.cumsum(t)
    return 0.5*(c[-1]+c[-2])
z32, z3, b32 = zeta(1.5), zeta(3.0), beta(1.5)
F32_closed = z32**2*b32/((1+2**-1.5)*z3)

# check closed form F(3/2) = sum_k f(k) k^-3/2, f(k)=r2(k^2)/4 = prod_{p=1 mod 4}(2a_p+1)
K = 2_000_000
f = np.ones(K+1, dtype=np.int64)
sieve = np.ones(K+1, dtype=bool); sieve[:2]=False
for p in range(2, int(K**0.5)+1):
    if sieve[p]: sieve[p*p::p] = False
for p in np.nonzero(sieve)[0]:
    if p % 4 == 1:
        # multiply f by (2a+1) for exponent a of p
        a = np.zeros(K+1, dtype=np.int64)
        pk = p
        while pk <= K:
            a[pk::pk] += 1
            pk *= p
        idx = np.nonzero(a)[0]
        f[idx] *= (2*a[idx]+1)
k = np.arange(1, K+1, dtype=np.float64)
partial = np.sum(f[1:]*k**-1.5)
# tail: sum_{k>K} f(k)k^-1.5 with sum_{k<=x} f ~ (1/pi) x (log x + C1); estimate C1 from data
S = np.cumsum(f[1:]).astype(np.float64)
C1 = S[-1]/(K/math.pi) - math.log(K)
tail = (1/math.pi)*(2*(math.log(K)+C1)+4)/math.sqrt(K)   # integral of (log t + C1 + 1)/pi * t^-1.5
F32_sum = partial + tail
print(f"zeta(3/2)={z32:.10f} zeta(3)={z3:.10f} beta(3/2)={b32:.10f}")
print(f"F(3/2) closed form={F32_closed:.6f}  direct sum to 2e6 + tail={F32_sum:.6f}")
c_res = 4*F32_closed/(math.pi*math.sqrt(2))
kappa = 2*c_res/3
print(f"predicted per-height bias c = {c_res:.6f};  kappa (T^3/2 coeff) = {kappa:.6f}")
np.save(os.path.join(os.environ.get("CS_WORKDIR","."), ".cache", "fvals.npy"), f[:2001])
