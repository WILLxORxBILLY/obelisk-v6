import sys
import time
from fractions import Fraction as F
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
from allg2 import build_rows, choose_rows, peval, rank_q

t0 = time.time()
h, rows, N, blocks = build_rows(4, 6)
O0 = [[peval(p, F(0)) for p in row] for row in rows]
rk = rank_q(O0)
print('rank O_6(0) =', rk, '/', N, f'{time.time()-t0:.1f}s')
ridx = choose_rows(O0, N)
print('rows chosen:', ridx)
print('blocks of chosen:', [blocks[i] for i in ridx])
print('deg bound:', sum(blocks[i] for i in ridx))
