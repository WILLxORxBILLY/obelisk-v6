"""Bounded interval-width discriminator at three branch locations."""
import argparse,json
from fractions import Fraction as F
from pathlib import Path
import branch_proposal as p
import branch_interval as v
rows=[]
for center in ['.7545','.7603','.7655']:
 for halfwidth in ['.0001','.00001']:
  A=F(center);h=F(halfwidth);record=p.propose(A-h,A+h)
  try:result=v.inspect(record)
  except (AssertionError,ZeroDivisionError,ValueError) as e:result={'certified':False,'failure':'interval domain or feasibility','error':str(e)}
  rows.append({'center':center,'halfwidth':halfwidth,'proposal':record,'result':result})
  print(json.dumps({'center':center,'halfwidth':halfwidth,'certified':result['certified'],'failure':result.get('failure'),
   'rpp':v.dec(result['r_second_derivative']).floats() if 'r_second_derivative' in result else None,
   'inclusion':result.get('inclusion_margin_display')}),flush=True)
ap=argparse.ArgumentParser();ap.add_argument('--output',required=True);args=ap.parse_args()
Path(args.output).write_text(json.dumps({'status':'six bounded interval slab attempts; only the certified slabs have proved continuum scope','cases':rows,
 'non_claims':['This pilot does not cover the whole design interval.']},indent=2)+'\n')
