"""Exact general-n identity used in CLOSURE.md (SymPy only)."""
import sympy as s
n=s.symbols('n', integer=True, positive=True)
# p_(n-4), restricted to bonds n-3 and n-2: (B,A).
A=-s.Integer(1)/(2*(2*n-5)*(2*n-3))
B=(6*n-23)/(2*(2*n-7)*(2*n-5)**2)
# p_(n-3), restricted to the same two bonds: (D,T).
D=-(6*n-1)/(2*(2*n-3)**2*(2*n-1))
T=(6*n-17)/(2*(2*n-3)**2*(2*n-5))
lam=s.factor(-T/A)
residual=s.factor(D+lam*B)
expected=(48*n**4-416*n**3+1192*n**2-1304*n+499)/((2*n-7)*(2*n-5)**2*(2*n-3)**2*(2*n-1))
assert s.simplify(residual-expected)==0
# The rank proof uses only this residual after forward elimination. No optional
# determinant-factorization assertion is needed.
# Positivity certificate for every integer n>=5.
num=48*n**4-416*n**3+1192*n**2-1304*n+499
assert s.Poly(s.expand(num.subs(n,n+5)),n).all_coeffs()==[48,544,2152,3416,1779]
print('lambda =',lam)
print('residual =',residual)
print('for n=m+5, numerator = 48m^4+544m^3+2152m^2+3416m+1779 > 0')
