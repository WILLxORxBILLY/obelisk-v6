import json
import sys
import time
from fractions import Fraction as F
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
from allg2 import build_rows, choose_rows, det_q, lagrange, peval

t0 = time.time()
h, rows, N, blocks = build_rows(4, 6)
O0 = [[peval(p, F(0)) for p in row] for row in rows]
ridx = choose_rows(O0, N)
deg = sum(blocks[i] for i in ridx)
npts = deg + 1
xs = [F(i) for i in range(npts)]
ys = []
for x in xs:
    M = [[peval(rows[i][c], x) for c in range(N)] for i in ridx]
    d = det_q(M)
    ys.append(d)
    print(f'det M({x}) done, nonzero={d!=0}, {time.time()-t0:.1f}s', flush=True)
coeffs = lagrange(xs, ys)
while coeffs and coeffs[-1] == 0:
    coeffs.pop()
print('degree:', len(coeffs) - 1)
print('det M(0) =', peval(coeffs, F(0)))
gx = F(2 * npts + 1, 3)
Mx = [[peval(rows[i][c], gx) for c in range(N)] for i in ridx]
print('check at', gx, ':', det_q(Mx) == peval(coeffs, gx))
(HERE / 'det_n4.json').write_text(json.dumps({'coeffs': [str(c) for c in coeffs], 'deg': len(coeffs) - 1}))
print('total', time.time() - t0)
