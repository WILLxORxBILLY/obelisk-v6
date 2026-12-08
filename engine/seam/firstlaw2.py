# Does the modular commutator of three small adjacent intervals track the heat current when the state is NOT thermal?
# State: far right of a seam with bond t'. Right-movers there carry occupation a(k)=T(k) fL + R(k) fR, left-movers fR.
import mpmath as mp
mp.mp.dps=60
v=2
def trans(k,tp):
    t=tp*(1-mp.e**(2j*k))/(1-tp**2*mp.e**(2j*k)); return abs(t)**2
def setup(TL,TR,tp):
    f=lambda k,T: 1/(mp.e**(-2*mp.cos(k)/T)+1)
    a=lambda k: trans(k,tp)*f(k,TL)+(1-trans(k,tp))*f(k,TR)
    w=12*max(TL,TR); pts=[0,mp.pi/2-w,mp.pi/2-w/4,mp.pi/2,mp.pi/2+w/4,mp.pi/2+w,mp.pi]
    Cd=lambda d: mp.quad(lambda k:(a(k)*mp.e**(1j*k*d)+f(k,TR)*mp.e**(-1j*k*d))/(2*mp.pi),pts)
    JE=mp.quad(lambda k: 2*mp.sin(k)*(-2*mp.cos(k))*trans(k,tp)*(f(k,TL)-f(k,TR))/(2*mp.pi),pts)
    return Cd,JE
def hmat(Cd,idx):
    n=len(idx); M=mp.matrix(n,n)
    for i in range(n):
        for j in range(n):
            d=idx[j]-idx[i]; M[i,j]=Cd[d] if d>=0 else mp.conj(Cd[-d])
    w,V=mp.eigh(M); return M,V*mp.diag([mp.log((1-x)/x) for x in w])*V.H
def Jmod(Cd,a,b,c):
    n=a+b+c; Cf,_=hmat(Cd,list(range(n))); _,hAB=hmat(Cd,list(range(a+b))); _,hBC=hmat(Cd,list(range(a,n)))
    HAB=mp.zeros(n); HBC=mp.zeros(n)
    for i in range(a+b):
        for j in range(a+b): HAB[i,j]=hAB[i,j]
    for i in range(b+c):
        for j in range(b+c): HBC[a+i,a+j]=hBC[i,j]
    cm=HAB*HBC-HBC*HAB
    return mp.re(1j*sum(Cf[i,j]*mp.conj(cm[i,j]) for i in range(n) for j in range(n)))
for (TL,TR,tp,a,b,c) in [(0.008,0.004,1.0,8,8,8),(0.008,0.004,0.6,8,8,8),(0.008,0.004,0.3,8,8,8),(0.008,0.004,0.15,8,8,8),(0.004,0.002,1.0,8,8,8),(0.004,0.002,0.3,8,8,8)]:
    cf,JE=setup(mp.mpf(TL),mp.mpf(TR),mp.mpf(tp)); n=a+b+c; Cd=[cf(d) for d in range(n)]
    j=Jmod(Cd,a,b,c); g=mp.mpf(a*b*c*(a+b+c))/((a+b)*(b+c)); pred=(4*mp.pi**2/(3*v**2))*g*JE
    T0=(2*tp/(1+tp**2))**2
    print(f"t'={tp} (T at Fermi level {float(T0):.3f}) TL={TL} TR={TR} ({a},{b},{c}): J_mod={mp.nstr(j,7)}  heat J_E={mp.nstr(JE,7)}  geometric x J_E={mp.nstr(pred,7)}  ratio={mp.nstr(j/pred,5)}",flush=True)
