"""Standard-library interval verifier for a parameter-dependent exact branch."""
import sys
from pathlib import Path
ROOT=Path(__file__).resolve().parents[1];sys.path.insert(0,str(ROOT/'inputs'))
import exact_intervals as c
I=c.Iv;S=c.SCALE
def dec(v):return I(int(v['lo_numerator']),int(v['hi_numerator']),raw=True)
def point(x):return I(x).midpoint()
def interval(l,u):return I(I(l).lo,I(u).hi,raw=True)
def intersect(x,y):return I(max(x.lo,y.lo),min(x.hi,y.hi),raw=True)
def hull(x,y):return I(min(x.lo,y.lo),max(x.hi,y.hi),raw=True)
def equations(A,Y):
 o=c.pencil(c.Ad.variable(A,0),c.Ad.variable(Y[0],1),c.Ad.variable(Y[1],2))
 return [o['F'],o['G']]
def jac(eq):return [[f.g[1],f.g[2]] for f in eq]
def norm(A):return max(sum(z.abs_upper() for z in row) for row in A)
def mulvec(A,v):return [row[0] for row in c.mm(A,[[z] for z in v])]
def inspect(record):
 A=dec(record['parameter_interval']);am=dec(record['parameter_midpoint']);assert am.lo==am.hi
 mid=[dec(z) for z in record['root_midpoint']];radii=[dec(z) for z in record['root_radii']]
 assert all(z.lo==z.hi for z in mid+radii) and min(z.lo for z in radii)>0
 Y=[x+I(-rad.hi,rad.hi,raw=True) for x,rad in zip(mid,radii)]
 C=[[dec(z) for z in row] for row in record['rational_preconditioner']]
 assert all(z.lo==z.hi for row in C for z in row)
 f0=equations(am,mid);fa=equations(A,mid)
 offset=mulvec(C,[f.v for f in f0]);param=mulvec(C,[f.g[0] for f in fa])
 offset=[z+d*(A-am) for z,d in zip(offset,param)]
 domain=Y;stages=[];initial_norm=None;initial_margin=None
 for iteration in range(3):
  # The anchor midpoint is retained in the derivative domain of the segment.
  domain_hull=[hull(y,m) for y,m in zip(domain,mid)]
  E=c.madd(c.eye(2),c.mscale(c.mm(C,jac(equations(A,domain_hull))),-1))
  eta=norm(E)
  spread=mulvec(E,[y-m for y,m in zip(domain,mid)])
  K=[m-z+d for m,z,d in zip(mid,offset,spread)]
  if iteration==0:
   initial_norm=eta;initial_margin=min(min(k.lo-y.lo,y.hi-k.hi) for y,k in zip(Y,K))
   if not (eta<S and initial_margin>0):
    return {'certified':False,'failure':'parameter Krawczyk inclusion or contraction','contraction_norm_display':eta/S,'inclusion_margin_display':initial_margin/S}
  domain=[intersect(x,y) for x,y in zip(domain,K)];stages.append([z.encoded() for z in domain])
 eq=equations(A,domain);J=jac(eq);Ji=c.inv2(J)
 slope=[-z for z in mulvec(Ji,[f.g[0] for f in eq])];v=[I(1),*slope]
 second=[sum(v[i]*f.h[i][j]*v[j] for i in range(3) for j in range(3)) for f in eq]
 acceleration=[-z for z in mulvec(Ji,second)]
 if acceleration[0].hi>=0:
  return {'certified':False,'failure':'strict concavity not certified','r_second_derivative':acceleration[0].encoded(),'display_rpp':acceleration[0].floats(),'root_enclosure':[z.encoded() for z in domain]}
 rr,hh=domain
 if hh.lo<=0 or (rr-hh).lo<=0:
  return {'certified':False,'failure':'inactive contrast contact not certified','root_enclosure':[z.encoded() for z in domain]}
 P,Q,U,V,slacks=c.reconstruct(c.pencil(A,*domain))
 endpoints=[]
 for edge in [I(A.lo,A.lo,raw=True),I(A.hi,A.hi,raw=True)]:
  E=c.madd(c.eye(2),c.mscale(c.mm(C,jac(equations(edge,[hull(y,m) for y,m in zip(domain,mid)]))),-1))
  off=mulvec(C,[f.v for f in equations(edge,mid)]);spread=mulvec(E,[y-m for y,m in zip(domain,mid)])
  endpoints.append([intersect(y,m-z+d).encoded() for y,m,z,d in zip(domain,mid,off,spread)])
 return {'certified':True,'root_box':[z.encoded() for z in Y],'root_enclosure':[z.encoded() for z in domain],
  'refinement_stages':stages,'initial_contraction_norm':I(initial_norm,initial_norm,raw=True).encoded(),
  'strict_inclusion_margin':I(initial_margin,initial_margin,raw=True).encoded(),
  'r_first_derivative':slope[0].encoded(),'h_first_derivative':slope[1].encoded(),
  'r_second_derivative':acceleration[0].encoded(),'h_second_derivative':acceleration[1].encoded(),
  'feasibility_slacks':slacks,'positive_h_lower':I(hh.lo,hh.lo,raw=True).encoded(),
  'inactive_contact_slack_lower':I((rr-hh).lo,(rr-hh).lo,raw=True).encoded(),
  'endpoint_root_enclosures':endpoints}
