import sys
from fractions import Fraction as F
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
from allg2 import EV, L0L1, build_rows, fine_pooled, peval

h, rows, N, blocks = build_rows(4, 6)
print('n=4 N=', N, 'rows:', len(rows), 'max block:', max(blocks))
L0, L1 = L0L1(h)
g = F(37, 11)
Lg = EV.generator(h, g, transport=bool(h.links))
ok = all(Lg[a][b] == L0[a][b] + g * L1[a][b] for a in range(N) for b in range(N))
print('L(g)=L0+gL1 exactly:', ok)
R = fine_pooled(h)
t = [[L0[a][b] + g * L1[a][b] for b in range(N)] for a in range(N)]
RL = [[sum(R[i][k] * t[k][j] for k in range(N)) for j in range(N)] for i in range(len(R))]
b1 = rows[len(R):2 * len(R)]
ok2 = all(peval(b1[i][j], g) == RL[i][j] for i in range(len(R)) for j in range(N))
print('block1 = R L(g) at g=37/11:', ok2)
v = [list(r) for r in R]
for j in range(6):
    v = [[sum(v[i][k] * t[k][c] for k in range(N)) for c in range(N)] for i in range(len(R))]
b6 = rows[6 * len(R):7 * len(R)]
ok6 = all(peval(b6[i][j], g) == v[i][j] for i in range(len(R)) for j in range(N))
print('block6 = R L(g)^6 at g=37/11:', ok6)
print('max poly degree in block6:', max(len(p) - 1 for row in b6 for p in row))
