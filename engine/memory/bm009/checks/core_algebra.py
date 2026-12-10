"""Exact centered-face pencil relation with two free identity off-diagonals."""
import argparse,json
from pathlib import Path
import sympy as z
s,r,h,k=z.symbols('s r h k',real=True)
t=1+r;d=s-r
C0=z.Matrix([[t,h],[-k,t]]);CA=z.Matrix([[d,-r],[-r,-d]]);CB=z.Matrix([[-r,d],[d,r]])
det0=z.factor(C0.det());LA=C0.adjugate()*CA/det0;LB=C0.adjugate()*CB/det0
B=LB-LA;R=z.eye(2)-LA
a=z.factor(B.det());b=z.factor(z.trace(R*B)-z.trace(R)*z.trace(B));c=z.factor(R.det())
Fnum=z.factor(a*(z.trace(R*R)-1)+b*z.trace(R*B)+c*z.trace(B*B))
F=z.factor(Fnum/a)
num,den=z.fraction(F)
u,v=z.symbols('u v',real=True)
sumdiff=z.factor(num.subs({h:u+v,k:u-v}))
disc=z.factor(z.discriminant(num,h))
out={'status':'exact symbolic pencil identity','variables':'s,r,h,k real; det(C0) and det(LB-LA) nonzero',
 'C0_determinant':str(det0),'F_minus_one':str(F),'numerator':str(num),'denominator':str(den),
 'sum_difference_numerator':str(sumdiff),'h_discriminant':str(disc),
 'interpretation':'F=tr(R(t0)R(t1))-1; F=0 is the centered common-support reconstruction relation only under the separate BM7 hypotheses.',
 'non_claims':['This does not impose F<=0 on unrestricted nonstationary competitors.','No global minimum is proved.']}
ap=argparse.ArgumentParser();ap.add_argument('--output',required=True);args=ap.parse_args()
Path(args.output).write_text(json.dumps(out,indent=2)+'\n');print(json.dumps(out,indent=2))
