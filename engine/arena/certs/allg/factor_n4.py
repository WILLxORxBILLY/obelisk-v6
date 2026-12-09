import json
import time
from pathlib import Path

import sympy as sp

HERE = Path(__file__).resolve().parent
d = json.loads((HERE / 'det_n4.json').read_text())
g = sp.symbols('g')
poly = sp.Poly([sp.Rational(c) for c in d['coeffs']], g)
print('degree:', poly.degree())
expr = poly.as_expr()
t = time.time()
fac = sp.factor_list(expr)
print('factor_list:', fac)
print('factor time', time.time() - t)
roots = sp.roots(expr, g)
print('all roots:', roots)
rat = [r for r in roots if r.is_Rational]
print('RATIONAL ROOTS:', rat)
print('det M(0) =', sp.Rational(d['coeffs'][0]))
