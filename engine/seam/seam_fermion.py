# Free-fermion chain, one weak bond (the seam) between sites 0 and 1.
# Left-incoming modes filled at T_L, right-incoming at T_R (scattering steady state).
import numpy as np
def s(p): p=np.clip(p,1e-300,1-1e-16); return -p*np.log(p)-(1-p)*np.log1p(-p)
def run(tp,TL,TR,Ls=(20,40,60,80,100,120),Nk=40000):
    k=(np.arange(Nk)+0.5)*np.pi/Nk; dk=np.pi/Nk
    eps=-2*np.cos(k); v=2*np.sin(k)
    fL=1/(np.exp(eps/TL)+1); fR=1/(np.exp(eps/TR)+1)
    t=tp*(1-np.exp(2j*k))/(1-tp**2*np.exp(2j*k)); r=np.exp(2j*k)*(tp*t-1)
    Tr=np.abs(t)**2; R=1-Tr
    assert np.allclose(np.abs(r)**2,R)
    L=max(Ls); x=np.arange(-L+1,L+1)
    def psiL(xx):
        xx=xx[None,:]; kk=k[:,None]
        return np.where(xx<=0,np.exp(1j*kk*xx)+r[:,None]*np.exp(-1j*kk*xx),t[:,None]*np.exp(1j*kk*xx))
    PL=psiL(x); PR=psiL(1-x)
    C=(PL.conj()*(fL*dk/(2*np.pi))[:,None]).T@PL+(PR.conj()*(fR*dk/(2*np.pi))[:,None]).T@PR
    one=(PL.conj()*(dk/(2*np.pi))).T@PL+(PR.conj()*(dk/(2*np.pi))).T@PR
    comp=np.abs(one-np.eye(len(x))).max()
    def S(idx):
        w=np.linalg.eigvalsh(C[np.ix_(idx,idx)]); return s(w).sum()
    I=[]
    for l in Ls:
        A=np.where((x>-l)&(x<=0))[0]; B=np.where((x>=1)&(x<=l))[0]
        I.append(S(A)+S(B)-S(np.concatenate([A,B])))
    a=Tr*fL+R*fR; b=R*fL+Tr*fR
    m=s(a)+s(b)-s(fL)-s(fR)                         # mixing entropy per mode
    lg=lambda f: np.log(f/(1-f))
    e=Tr*(fL-fR)*(lg(fL)-lg(fR))                    # entropy production per mode
    Db=lambda p,q: p*np.log(p/q)+(1-p)*np.log((1-p)/(1-q))
    dL=Db(b,fL); dR=Db(a,fR)
    ident=np.abs(e-(m+dL+dR)).max()
    slope_pred=(m*dk/(2*np.pi)).sum()
    slope_fit=np.polyfit(Ls[2:],I[2:],1)[0]
    JQ=(v*eps*Tr*(fL-fR)*dk/(2*np.pi)).sum()        # heat current, left to right
    sigma=(v*e*dk/(2*np.pi)).sum(); Idot=(v*m*dk/(2*np.pi)).sum()
    sig_check=(1/TR-1/TL)*JQ
    print(f"t'={tp} TL={TL} TR={TR} | completeness err {comp:.1e} | identity e=m+dL+dR err {ident:.1e}")
    print("   I(l):",[round(float(i),4) for i in I])
    print(f"   MI per site: fit {slope_fit:.6f}  predicted {slope_pred:.6f}")
    print(f"   heat current J={JQ:.6f}  sigma={sigma:.6f} (=(1/TR-1/TL)J: {sig_check:.6f})  MI rate={Idot:.6f}  ratio MI/sigma={Idot/sigma:.4f}  max_k m/e={np.nanmax(m/e):.4f}  bound min(T,R) check: {np.all(m<=np.minimum(Tr,R)*(fL-fR)*(lg(fL)-lg(fR))+1e-14)}")
for tp in (1.0,0.8,0.5,0.2,0.05): run(tp,2.0,0.5)
run(0.5,1.05,0.95); run(0.5,1.2,0.8)
