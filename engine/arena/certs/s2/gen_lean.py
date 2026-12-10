import sys
import sympy as sp
from gen_small import data, lam

NAMES = {3: 'three', 4: 'four'}

def lean_poly(expr, var='lam'):
    """A sympy polynomial in lam, as Lean text over ℂ."""
    p = sp.Poly(sp.expand(expr), lam)
    if p.is_zero:
        return '0'
    terms = []
    for (k,), c in sorted(p.terms(), reverse=True):
        cs = f'({c.p} / {c.q})' if c.q != 1 else (f'({int(c)})' if c < 0 else f'{int(c)}')
        if k == 0: terms.append(cs)
        elif k == 1: terms.append(f'{cs} * {var}')
        else: terms.append(f'{cs} * {var} ^ {k}')
    return ' + '.join(terms)

def wrap(s, indent, width=100):
    """Break a ' + '-joined expression across lines."""
    parts = s.split(' + ')
    lines, cur = [], ''
    for i, part in enumerate(parts):
        piece = part if i == 0 else ' + ' + part
        if cur and len(indent) + len(cur) + len(piece) > width:
            lines.append(cur)
            cur = piece.lstrip()
            cur = '+ ' + cur[2:] if cur.startswith('+ ') else cur
        else:
            cur += piece
    lines.append(cur)
    return ('\n' + indent).join(lines)

def sheet_theorem(n, which):
    cs, f, adj = data(n, which)
    # clear denominators in adj rows
    name = NAMES[n]
    sheet = 'sheetLE' if which == 'E' else 'sheetLIT'
    vol = 'volE' if which == 'E' else 'volIT'
    F = lean_poly(f.as_expr())
    out = []
    out.append(f'/-- A nonzero eigenvalue of `{sheet} {n}` over `ℂ` is a root of its characteristic polynomial\n'
               f'divided by `λ`, of degree {f.degree()}. -/')
    out.append(f'theorem {sheet}_{name}_eigenvalue (lam : ℂ) (hlam : lam ≠ 0)\n'
               f'    (h : HasSheetEig ratHomComplex {n} lam ({sheet}Kernel {n})) :\n'
               f'    {wrap(F, "      ")} = 0 := by')
    out.append('  obtain ⟨u, heig, p, q, hpq, hne⟩ := h')
    enames = []
    for (p, q) in cs:
        e = f'e{p}{q}'
        enames.append(e)
        out.append(f'  have {e} := {sheet}_eigen_density_eq ratHomComplex {n} (by omega) lam u heig {p} {q}\n'
                   f'    ⟨by omega, by omega⟩')
    out.append(f'  simp only [ratHomComplex] at {" ".join(enames)}')
    out.append(f'  norm_num at {" ".join(enames)}')
    out.append('  by_contra hpoly')
    out.append(f'  have hz : ∀ a b, lam * ({wrap(F, "      ")}) *\n'
               f'      (u a b * (({vol} {n} a b : ℚ) : ℂ)⁻¹) = 0 → u a b = 0 := by')
    out.append('    intro a b hab')
    out.append('    rcases mul_eq_zero.mp hab with h1 | h1')
    out.append('    · rcases mul_eq_zero.mp h1 with h2 | h2')
    out.append('      · exact absurd h2 hlam')
    out.append('      · exact absurd h2 hpoly')
    out.append('    · rcases mul_eq_zero.mp h1 with h3 | h3')
    out.append('      · exact h3')
    out.append(f'      · exact absurd (inv_eq_zero.mp h3) ({vol}_cast_ne_zero {n} (by omega) a b)')
    alts = ' ∨ '.join(f'(p = {p} ∧ q = {q})' for (p, q) in cs)
    out.append(f'  have hcell : {wrap(alts.replace(" ∨ ", " + "), "      ").replace(" + ", " ∨ ").replace("+ (", "∨ (")} := by')
    out.append('    unfold inTri at hpq')
    out.append('    omega')
    pats = ' | '.join('⟨rfl, rfl⟩' for _ in cs)
    out.append(f'  rcases hcell with {pats}')
    for i, (p, q) in enumerate(cs):
        # row i of adj: sum_j adj[i,j] * (LHS_j - RHS_j) = lam*f*x_i
        row = [sp.expand(adj[i, j]) for j in range(len(cs))]
        # denominators
        combo = ' + '.join(f'({lean_poly(r)}) * {enames[j]}' for j, r in enumerate(row) if r != 0)
        # wrap at ') * e..' boundaries
        segs = combo.split(' + (')
        lines = []
        cur = ''
        for k, s in enumerate(segs):
            piece = s if k == 0 else '+ (' + s
            lines.append(piece)
        combo_w = '\n      '.join(lines)
        out.append(f'  · refine hne (hz {p} {q} ?_)')
        out.append(f'    linear_combination\n      {combo_w}')
    return '\n'.join(out), f

def bezout(n, fE, fI):
    s, t, g = sp.gcdex(fE.as_expr(), fI.as_expr(), lam)
    assert sp.Poly(g, lam).degree() == 0
    s = sp.Poly(s / g, lam); t = sp.Poly(t / g, lam)
    ds, S = s.clear_denoms(); dt, T = t.clear_denoms()
    R = sp.ilcm(ds, dt)
    S = sp.Poly(s.as_expr() * R, lam); T = sp.Poly(t.as_expr() * R, lam)
    g0 = sp.gcd(sp.gcd(sp.Poly(S, lam).content(), sp.Poly(T, lam).content()), R)
    S = sp.Poly(S.as_expr() / g0, lam); T = sp.Poly(T.as_expr() / g0, lam); R = R / g0
    assert sp.expand(S.as_expr() * fE.as_expr() + T.as_expr() * fI.as_expr() - R) == 0
    return S, T, int(R)

def module(sizes):
    out = []
    for n in sizes:
        tE, fE = sheet_theorem(n, 'E')
        tI, fI = sheet_theorem(n, 'I')
        S, T, R = bezout(n, fE, fI)
        name = NAMES[n]
        out.append(f'/-! ## Size {n} -/\n')
        out.append(tE + '\n')
        out.append(tI + '\n')
        out.append(f'/-- **The two-sheet condition at `n = {n}`.** The two polynomials of degree {fE.degree()} above have\n'
                   f'no common root: an integer combination of them is the nonzero integer in the proof. -/')
        out.append(f'theorem sheetsDisjoint_{name} : SheetsDisjoint {n} := by')
        out.append('  intro lam hlam hboth')
        out.append(f'  have hE := sheetLE_{name}_eigenvalue lam hlam hboth.1')
        out.append(f'  have hI := sheetLIT_{name}_eigenvalue lam hlam hboth.2')
        out.append(f'  have hR : ({R} : ℂ) = 0 := by')
        out.append(f'    linear_combination\n      ({wrap(lean_poly(S.as_expr()), "        ")}) * hE\n      + ({wrap(lean_poly(T.as_expr()), "        ")}) * hI')
        out.append('  norm_num at hR\n')
        out.append(f'/-- **No blind vector over time on `Cone3D({n})`**, with no hypothesis. -/')
        out.append(f'theorem cone_blind_over_time_eq_zero_{name} (v : Vec)\n'
                   f'    (hblind : ∀ k m, m < {n} → finePooled {n} (iterOp (L0 true {n}) k v) m = 0) :\n'
                   f'    ∀ s i j, validSite {n} s i j → v s i j = 0 :=\n'
                   f'  cone_blind_over_time_eq_zero {n} (by omega) sheetsDisjoint_{name} v hblind\n')
    return '\n'.join(out)

if __name__ == '__main__':
    sizes = [int(a) for a in sys.argv[1:]] or [3]
    print(module(sizes))
