"""Exact global contact constants at the asymmetric certified branch peak."""
import argparse,json,sys
from pathlib import Path
from fractions import Fraction as F
sys.dont_write_bytecode=True
ROOT=Path(__file__).resolve().parents[1];sys.path.insert(0,str(ROOT/'inputs'))
import exact_intervals as c
I=c.Iv;S=c.SCALE
def dec(v):return I(int(v['lo_numerator']),int(v['hi_numerator']),raw=True)
def up(x):return I(x.hi,x.hi,raw=True)
def low(x):return I(x.lo,x.lo,raw=True)
def ab(x):return I(x.abs_upper(),x.abs_upper(),raw=True)
def report(x):return {'lo':str(F(x.lo,S)),'hi':str(F(x.hi,S)),'display':x.floats()}
rec=json.loads((ROOT/'inputs/bm7-local-certificate.json').read_text())['cases'][1]
a,b=dec(rec['a_interval']),dec(rec['b_interval'])
R=up(dec(rec['r_interval']));t=1+R;D=t*t+R*R
mn=I(min(a.lo,b.lo),min(a.lo,b.lo),raw=True);mx=I(max(a.hi,b.hi),max(a.hi,b.hi),raw=True)
k11=a*a-2*a*R+2*R*R;k22=b*b-2*b*R+2*R*R;k12=-R*(a+b)+2*R*R
mu=(k11+k22-((k11-k22)**2+4*k12*k12).sqrt())/2
Delta=D/2-mu;g=mu/D;kappa=1-(4*g-1).sqrt();detmin=2*mu
A0a=(a*a-2*a*R)/D;A0b=(b*b-2*b*R)/D
A0=I(min(A0a.lo,A0b.lo),min(A0a.lo,A0b.lo),raw=True)
small=mn*mn-2*I(2).sqrt()*mx*R-D/2
same_sign=((kappa/2)**2+(I(3).sqrt()/2-(A0-I('1/4')).sqrt())**2)/2
assert small.lo>0 and mu.lo>0 and A0.lo>S//2 and same_sign.hi<g.lo
assert Delta.lo>0 and g.lo>(2-I(3).sqrt()).hi and g.hi<S//2
# For the positive minimum Gram direction, bound d=|u-v| by a quadratic.
base=(k11+k22)/2+k12;budget0=D/2-base;cross=-k12;linear=ab(k11-k22)/I(2).sqrt()
assert budget0.lo>0 and cross.lo>0
dbound=(linear+(linear*linear+4*cross*budget0).sqrt())/(2*cross)
delta0=dbound*dbound
def budget(delta):
 m=((2-delta).sqrt()-delta.sqrt())/2;n=mn*m-I(2).sqrt()*R
 assert m.lo>0 and n.lo>0
 return Delta/(n*m),m,n
H0,m0,n0=budget(delta0);J=2*Delta/(1-R);K=2*Delta/R
def traces(H):return ((a-R)*J+R*K+t*H)/detmin,(R*J+(b-R)*K+t*H)/detmin
TA0,TB0=traces(H0)
cstar=((A0a-I('1/4'))*(A0b-I('1/4'))).sqrt()-I('1/4');assert cstar.lo>0
base_difference=ab((a-b)*(a+b-2*R))
E=(base_difference+(mx-R)*H0+H0*H0/4)/detmin+max(TA0,TB0,key=lambda z:z.hi)**2/4
delta1=E*E/(8*cstar*cstar);assert delta1.hi<delta0.lo
H,m,n=budget(delta1);TA,TB=traces(H)
K0=(1+2*R)/detmin
kinvs=[(strength+H)*(1+2*R)/(strength*strength-2*strength*R) for strength in [a,b]]
Kinv=up(max(kinvs,key=lambda z:z.hi));assert Kinv.lo>S
prep_n=Kinv*H/8;prep_m=J/2+prep_n
stationarity=K0*((1+Kinv)*H/2+2*J)
midpoint_difference=K0*Kinv*H/2
ql=[];qh=[]
for strength,T in [(a,TA),(b,TB)]:
 d=strength-R
 ql.append((d*d+R*R-R*H)/D)
 qh.append((d*d+R*R+d*H+H*H/4)/detmin+T*T/4)
assert (R*R-2*Delta).lo>0
fields=dict(R=R,a=a,b=b,g=g,A0=A0,A0_A=A0a,A0_B=A0b,kappa=kappa,
 determinant_quadratic_k11=k11,determinant_quadratic_k22=k22,determinant_quadratic_k12=k12,
 determinant_quadratic_minimum=mu,determinant_C0_lower=detmin,Delta=Delta,
 same_sign_rayleigh_upper=same_sign,small_coordinate_exclusion_margin=small,
 first_eigenvector_difference_squared=delta0,first_gate_deficit_budget=H0,
 improved_eigenvector_difference_squared=delta1,gate_deficit_budget=H,
 minimum_eigenvector_component=m,minimum_determinant_factor=n,
 identity_diagonal_deficit_budget=J,identity_skew_sum_bound=K,
 identity_offdiagonal_magnitude_lower=R-K,trace_A_bound=TA,trace_B_bound=TB,
 gated_pair_mean_total=H/2,initial_pair_midpoint_half_difference=prep_n,
 initial_mean_bound=prep_m,common_stationarity_total=stationarity,
 latent_pair_midpoint_difference=midpoint_difference,inverse_response_bound=Kinv,
 q_lower_A=ql[0],q_lower_B=ql[1],q_upper_A=qh[0],q_upper_B=qh[1])
out={'status':'exact asymmetric contact constants evaluated; global scope requires the analytic anisotropic determinant lemma',
 'center_case':'stationary_design','constants':{k:report(v) for k,v in fields.items()},
 'non_claims':['Contact bounds alone do not establish global model optimality.']}
ap=argparse.ArgumentParser();ap.add_argument('--output',required=True);args=ap.parse_args()
Path(args.output).write_text(json.dumps(out,indent=2)+'\n')
print(json.dumps({k:fields[k].floats() for k in ['a','b','g','kappa','gate_deficit_budget','identity_skew_sum_bound','common_stationarity_total','trace_A_bound','trace_B_bound']},indent=2))
