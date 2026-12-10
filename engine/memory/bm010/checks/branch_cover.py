"""Uniform exact branch, feasibility and concavity cover of [.754,.766]."""
import argparse,json,time
from pathlib import Path
from fractions import Fraction as F
import branch_proposal as p
import branch_interval as v
ROOT=Path(__file__).resolve().parents[1]
left,right=F('0.754'),F('0.766');N=60;step=(right-left)/N
rows=[];started=time.monotonic();failures=[]
for i in range(N):
 if time.monotonic()-started>35:failures.append({'index':i,'reason':'bounded internal time budget'});break
 lo,hi=left+i*step,left+(i+1)*step
 record=p.propose(lo,hi)
 try:result=v.inspect(record)
 except (AssertionError,ZeroDivisionError,ValueError) as e:result={'certified':False,'failure':'interval domain or feasibility','error':str(e)}
 A=v.dec(record['parameter_interval']);b=1/(v.I(3).sqrt()*A)
 assert A.lo>0 and A.hi<=v.S and b.lo>0 and b.hi<=v.S
 rows.append({'index':i,'proposal':record,'result':result})
 if not result['certified']:failures.append({'index':i,'reason':result.get('failure')});break
 if (i+1)%10==0:print(json.dumps({'certified_slabs':i+1,'rpp':v.dec(result['r_second_derivative']).floats(),'elapsed':time.monotonic()-started}),flush=True)
complete=len(rows)==N and not failures
joins=[];peak=None
if complete:
 for i in range(N-1):
  a,b=rows[i],rows[i+1]
  assert v.dec(a['proposal']['parameter_interval']).hi==v.dec(b['proposal']['parameter_interval']).lo
  endpoint=[v.dec(z) for z in a['result']['endpoint_root_enclosures'][1]]
  nextbox=[v.dec(z) for z in b['result']['root_box']]
  forward=all(y.lo<=x.lo<=x.hi<=y.hi for x,y in zip(endpoint,nextbox))
  back_endpoint=[v.dec(z) for z in b['result']['endpoint_root_enclosures'][0]]
  prevbox=[v.dec(z) for z in a['result']['root_box']]
  backward=all(y.lo<=x.lo<=x.hi<=y.hi for x,y in zip(back_endpoint,prevbox))
  joins.append({'left_index':i,'right_index':i+1,'forward_inclusion':forward,'backward_inclusion':backward})
  if not (forward or backward):failures.append({'join':i,'reason':'no endpoint root inclusion'});complete=False
 rec=json.loads((ROOT/'inputs/bm7-local-certificate.json').read_text())['cases'][1]
 pa,pr,ph=[v.dec(rec[k+'_interval']) for k in ['a','r','h']]
 for row in rows:
  A=v.dec(row['proposal']['parameter_interval']);Y=[v.dec(z) for z in row['result']['root_box']]
  if A.lo<=pa.lo<=pa.hi<=A.hi and all(y.lo<=x.lo<=x.hi<=y.hi for x,y in zip([pr,ph],Y)):
   peak={'slab_index':row['index'],'a_interval':pa.encoded(),'r_interval':pr.encoded(),'h_interval':ph.encoded(),
    'stationarity_source':'accepted BM7 exact F=G=H=0 root with H=F_a G_h-G_a F_h','same_branch_by_uniqueness':True};break
 if peak is None:failures.append({'reason':'peak root not identified in uniqueness boxes'});complete=False
curvatures=[v.dec(z['result']['r_second_derivative']) for z in rows if z['result']['certified']]
global_rpp=v.I(min(z.lo for z in curvatures),max(z.hi for z in curvatures),raw=True) if curvatures else None
assert not complete or (global_rpp.hi<0 and len(joins)==59 and peak is not None)
out={'status':'complete exact admissible strictly concave branch envelope' if complete else 'partial branch envelope; unresolved items retained',
 'complete':complete,'parameter_domain':{'left':str(left),'right':str(right),'slabs':N},'slabs':rows,'endpoint_gluing':joins,
 'stationary_peak':peak,'global_r_second_derivative':global_rpp.encoded() if global_rpp else None,
 'failures':failures,'elapsed_seconds':time.monotonic()-started,
 'claim':'If complete: an admissible F=G=0 model of error r(a)/4 exists for every a in [.754,.766], the branch is analytic and strictly concave, and its unique maximum is the pinned BM7 stationary root.',
 'non_claims':['The upper envelope is not asserted to equal the unrestricted minimax distance away from the certified peak.']}
ap=argparse.ArgumentParser();ap.add_argument('--output',required=True);args=ap.parse_args()
Path(args.output).write_text(json.dumps(out,separators=(',',':'))+'\n')
print(json.dumps({'status':out['status'],'slabs':len(rows),'joins':len(joins),'peak_slab':None if peak is None else peak['slab_index'],
 'rpp':None if global_rpp is None else global_rpp.floats(),'failures':failures,'elapsed':out['elapsed_seconds']},indent=2))
