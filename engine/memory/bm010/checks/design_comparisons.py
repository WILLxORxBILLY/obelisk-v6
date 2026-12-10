"""Exact comparisons composing the design theorem and quantitative gap."""
import argparse,json,sys
from pathlib import Path
from decimal import Decimal,localcontext,ROUND_FLOOR,ROUND_CEILING
ROOT=Path(__file__).resolve().parents[1];sys.path.insert(0,str(ROOT/'inputs'))
import exact_intervals as c
I=c.Iv;S=c.SCALE
def dec(z):return I(int(z['lo_numerator']),int(z['hi_numerator']),raw=True)
def display(z,places=45):
 with localcontext() as ctx:
  ctx.prec=100
  quantum=Decimal(1).scaleb(-places)
  return [str((Decimal(z.lo)/S).quantize(quantum,rounding=ROUND_FLOOR)),str((Decimal(z.hi)/S).quantize(quantum,rounding=ROUND_CEILING))]
source=json.loads((ROOT/'inputs/bm7-local-certificate.json').read_text())
peak,balanced=source['cases'][1],source['cases'][0]
a,b=[dec(peak[k+'_interval']) for k in ['a','b']]
epsilon=dec(peak['r_interval'])/4;eb=dec(balanced['r_interval'])/4
corner=json.loads((ROOT/'inputs/bm6-exterior-certificate.json').read_text())
B=I(corner['threshold_B']);boundary_c=1/I(3).sqrt()
assert eb.lo>B.hi and epsilon.lo>eb.hi
assert I('.754').hi<a.lo<a.hi<I('.766').lo
assert (a-b).lo>0 and (a*b-boundary_c).contains_zero()
curvature=dec(json.loads((ROOT/'computations/branch-replay-001/results.json').read_text())['global_r_second_derivative'])
assert curvature.hi<I('-431/500').lo
central_coefficient=I('431/4000');global_coefficient=I('1/50000')
assert central_coefficient.lo>global_coefficient.hi
maxdist=max((a-boundary_c).abs_upper(),(1-a).abs_upper())
maxdist=I(maxdist,maxdist,raw=True)
global_gap_margin=epsilon-B-global_coefficient*maxdist*maxdist
assert global_gap_margin.lo>0
improvement=epsilon-eb;relative_percent=100*improvement/eb
values=dict(a_star=a,b_star=b,epsilon_star=epsilon,epsilon_balanced=eb,
 improvement=improvement,relative_improvement_percent=relative_percent,
 exterior_gap=epsilon-B,global_gap_comparison_margin=global_gap_margin,
 central_gap_coefficient=central_coefficient,global_gap_coefficient=global_coefficient)
out={'status':'all exact design comparison and global quadratic-gap constants certified',
 'intervals':{k:v.encoded() for k,v in values.items()},
 'decimal_enclosures':{k:display(v) for k,v in values.items()},
 'exterior_threshold_B':corner['threshold_B'],
 'boundary_gap':'epsilon_star-d(a,c/a,1/2) >= (a-a_star)^2/50000 for c<=a<=1',
 'central_gap':'epsilon_star-d(a,c/a,1/2) >= (431/4000)*(a-a_star)^2 for .754<=a<=.766',
 'full_domain_gap':'epsilon_star-d(a,b,lambda) >= (1-2*lambda)*epsilon_star + (lambda/25000)*max((max(a,c)-a_star)^2,(min(1,c/b)-a_star)^2)',
 'dependencies':['Global model optimality at the peak.','Certified admissible concave branch.','Accepted BM-006 exterior continuum certificate and monotonicity.'],
 'review_provenance':'self-review'}
ap=argparse.ArgumentParser();ap.add_argument('--output',required=True);args=ap.parse_args()
Path(args.output).write_text(json.dumps(out,indent=2)+'\n')
print(json.dumps({'status':out['status'],'decimal_enclosures':out['decimal_enclosures']},indent=2))
