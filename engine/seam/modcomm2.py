# Modular commutator J(A,B,C)= i<[K_AB,K_BC]> in the two-temperature state of a clean free-fermion chain
# (right-movers at T_l, left-movers at T_r). High precision (mpmath) because K = ln((1-C)/C) is ill-conditioned.
import mpmath as mp, sys
mp.mp.dps=70
def corr(TL,TR,n):
    # C(d)=<c_x^dag c_{x+d}> = int_0^pi dk/2pi [fL e^{ikd} + fR e^{-ikd}]
    f=lambda k,T: 1/(mp.e**(-2*mp.cos(k)/T)+1)
    out=[]
    for d in range(n):
        g=lambda k: (f(k,TL)*mp.e**(1j*k*d)+f(k,TR)*mp.e**(-1j*k*d))/(2*mp.pi)
        out.append(mp.quad(g,mp.linspace(0,mp.pi,9)))
    return out
def K(Cd,idx):
    n=len(idx); M=mp.matrix(n,n)
    for a in range(n):
        for b in range(n):
            d=idx[b]-idx[a]; M[a,b]=Cd[d] if d>=0 else mp.conj(Cd[-d])
    w,V=mp.eigh(M)
    h=V*mp.diag([mp.log((1-x)/x) for x in w])*V.H
    return M,h
def J(TL,TR,a,b,c):
    n=a+b+c; Cd=corr(TL,TR,n); full=list(range(n))
    Cf,_=K(Cd,full)
    _,hAB=K(Cd,list(range(a+b))); _,hBC=K(Cd,list(range(a,n)))
    HAB=mp.zeros(n); HBC=mp.zeros(n)
    for i in range(a+b):
        for j in range(a+b): HAB[i,j]=hAB[i,j]
    for i in range(b+c):
        for j in range(b+c): HBC[a+i,a+j]=hBC[i,j]
    # K_X = sum c^dag_i h^T_ij c_j convention: <[K1,K2]> = Tr(C^T [h1,h2]) up to transpose; compute both signs consistently
    comm=HAB*HBC-HBC*HAB
    val=sum(Cf[i,j]*mp.conj(comm[i,j]) for i in range(n) for j in range(n))   # rho~exp(-c^dag H c), H=(ln((1-C)/C))^T => <[K1,K2]> = sum C_ij conj([h1,h2]_ij)
    return mp.re(1j*val), mp.im(1j*val)
def eta(beta,a,b,c,v=2):
    s=lambda x: mp.sinh(mp.pi*x/(v*beta))
    return s(a)*s(c)/(s(a+b)*s(b+c))
for (TL,TR,a,b,c) in [(0.25,0.25,8,8,8),(0.3,0.15,8,8,8),(0.3,0.15,6,12,6),(0.15,0.3,8,8,8),(0.3,0.15,10,6,10),(0.2,0.1,12,12,12),(0.2,0.1,8,16,8),(0.12,0.06,16,16,16)]:
    j,im=J(TL,TR,a,b,c)
    if TR<1e-3:
        etaR=mp.mpf(a*c)/((a+b)*(b+c))
    else: etaR=eta(1/mp.mpf(TR),a,b,c)
    pred=(mp.pi/3)*(eta(1/mp.mpf(TL),a,b,c)-etaR)
    JE=(mp.pi/12)*(mp.mpf(TL)**2-mp.mpf(TR)**2)
    print(f"TL={TL} TR={TR} (a,b,c)=({a},{b},{c}): J_num={mp.nstr(j,8)} (im {mp.nstr(im,3)})  (pi/3)[eta_l-eta_r]={mp.nstr(pred,8)}  ratio={mp.nstr(j/pred,6) if pred!=0 else 'n/a'}  J_E(CFT)={mp.nstr(JE,6)}",flush=True)
