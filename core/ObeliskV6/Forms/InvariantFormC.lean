import ObeliskV6.Forms.HarmonicQuadruple

/-!
# Forms — the invariant symmetric form of the law `XZ + ZX = 2c`

Lean core only. `Forms.HarmonicQuadruple` has the law `mulC c` (`X² = Z² = 1`, `XZ + ZX = 2c`)
and, at `c = 0`, `invariant_form_iff`: only multiples of the identity are symmetric forms kept by
`X` and `Z`. Here the same for every `c`.

* `rep_relations`, `rep_mul`: `Z = [[1, 0], [0, −1]]`, `X = [[c, 1 − c²], [1, −c]]` satisfy the
  law, and `ρ(e₀ + e₁X + e₂Z + e₃XZ)` is multiplicative for `mulC c`: a two-dimensional
  representation of the law for every rational `c`.
* `invariant_form_iff_c`: a symmetric form `[[a, b], [b, d]]` is kept by `X` and `Z`
  (`Mᵀ B M = B`) exactly when `b = 0` and `d = (1 − c²) a`. So the invariant form is
  `B_c = diag(1, 1 − c²)`, unique up to scale; at `c = 0` it is the identity
  (`invariant_form_zero`, the statement of `HarmonicQuadruple`).
* The ports of `B_c` (its null directions): `definite_iff` — for `c² < 1` there is none and the
  form is definite (interior); `degenerate_iff` — at `c² = 1` the form is degenerate with the one
  port `(0, 1)`; `ports_iff` — for `c² > 1` a rational port `(x, 1)` exists exactly when `c² − 1`
  is a rational square, and then the ports are `(±r, 1)`.
* `norm_det`, `norm_mul`: the determinant of `ρ` is the norm
  `N(p) = e₀² + 2c e₀e₃ + e₃² − (e₁² + 2c e₁e₂ + e₂²)`, multiplicative for `mulC c`; on a probe
  `aX + bZ` it is `−qc c a b`, minus the square of `HarmonicQuadruple.square_c`.
* `faithful_iff`: `ρ` is injective exactly when `c² ≠ 1`; at `c = 1` it kills `−1 − X + Z + XZ`.
-/

namespace ObeliskV6.Forms.InvariantFormC

open ObeliskV6.Forms.HarmonicQuadruple

/-- The channel sign `Z`. -/
def Zc : M2 Rat := ⟨1, 0, 0, -1⟩

/-- The channel sign `X`, at `XZ + ZX = 2c`. -/
def Xc (c : Rat) : M2 Rat := ⟨c, 1 - c * c, 1, -c⟩

/-- `ρ(e₀ + e₁X + e₂Z + e₃XZ)`. -/
def rho (c : Rat) (p : CliffordC) : M2 Rat :=
  let XZ := (Xc c).mul Zc
  ⟨p.e0 + p.e1 * (Xc c).a + p.e2 * Zc.a + p.e3 * XZ.a,
   p.e1 * (Xc c).b + p.e2 * Zc.b + p.e3 * XZ.b,
   p.e1 * (Xc c).c + p.e2 * Zc.c + p.e3 * XZ.c,
   p.e0 + p.e1 * (Xc c).d + p.e2 * Zc.d + p.e3 * XZ.d⟩

theorem rep_relations (c : Rat) :
    (Xc c).mul (Xc c) = M2.one ∧ Zc.mul Zc = M2.one ∧
      ((Xc c).mul Zc).a + (Zc.mul (Xc c)).a = 2 * c ∧ ((Xc c).mul Zc).b + (Zc.mul (Xc c)).b = 0 ∧
      ((Xc c).mul Zc).c + (Zc.mul (Xc c)).c = 0 ∧ ((Xc c).mul Zc).d + (Zc.mul (Xc c)).d = 2 * c := by
  simp only [Xc, Zc, M2.mul, M2.one, M2.mk.injEq]
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩ <;> grind

/-- **`ρ` is a representation of the law `mulC c`.** -/
theorem rep_mul (c : Rat) (p q : CliffordC) : rho c (mulC c p q) = (rho c p).mul (rho c q) := by
  obtain ⟨p0, p1, p2, p3⟩ := p
  obtain ⟨q0, q1, q2, q3⟩ := q
  simp only [rho, mulC, Xc, Zc, M2.mul, M2.mk.injEq]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> grobner

/-- **The invariant symmetric form, for every `c`.** -/
theorem invariant_form_iff_c (c a b d : Rat) :
    ((Xc c).tr.mul ((⟨a, b, b, d⟩ : M2 Rat).mul (Xc c)) = ⟨a, b, b, d⟩ ∧
      Zc.tr.mul ((⟨a, b, b, d⟩ : M2 Rat).mul Zc) = ⟨a, b, b, d⟩) ↔
      (b = 0 ∧ d = (1 - c * c) * a) := by
  simp only [Xc, Zc, M2.tr, M2.mul, M2.mk.injEq]
  constructor
  · intro ⟨⟨h1, _, _, _⟩, ⟨_, h2, _, _⟩⟩
    have hb : b = 0 := by grind
    subst hb
    refine ⟨rfl, ?_⟩
    grind
  · rintro ⟨rfl, rfl⟩
    refine ⟨⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩⟩ <;> grind

theorem invariant_form_zero (a b d : Rat) :
    ((Xc 0).tr.mul ((⟨a, b, b, d⟩ : M2 Rat).mul (Xc 0)) = ⟨a, b, b, d⟩ ∧
      Zc.tr.mul ((⟨a, b, b, d⟩ : M2 Rat).mul Zc) = ⟨a, b, b, d⟩) ↔ (b = 0 ∧ d = a) := by
  rw [invariant_form_iff_c]; constructor <;> rintro ⟨h1, h2⟩ <;> refine ⟨h1, ?_⟩ <;> grind

/-- The value of `B_c = diag(1, 1 − c²)` on a direction. -/
def Bc (c x y : Rat) : Rat := x * x + (1 - c * c) * (y * y)

theorem sq_nn (x : Rat) : 0 ≤ x * x := by
  by_cases h : x < 0
  · have := Rat.mul_pos (show 0 < -x by grind) (show 0 < -x by grind); grind
  · exact Rat.mul_nonneg (by grind) (by grind)

theorem sq_zero {x : Rat} (h : x * x = 0) : x = 0 := (Rat.mul_eq_zero.mp h).elim id id

/-- **Interior**: for `c² < 1` the invariant form is definite: no port. -/
theorem definite_iff (c : Rat) (hc : c * c < 1) (x y : Rat) : Bc c x y = 0 ↔ x = 0 ∧ y = 0 := by
  unfold Bc
  constructor
  · intro h
    have hx := sq_nn x
    have hy := sq_nn y
    have hk : 0 < 1 - c * c := by grind
    have hy0 : y * y = 0 := by
      apply Classical.byContradiction; intro hne
      have : 0 < y * y := by grind
      have := Rat.mul_pos hk this
      grind
    have hx0 : x * x = 0 := by grind
    exact ⟨sq_zero hx0, sq_zero hy0⟩
  · rintro ⟨rfl, rfl⟩; grind

/-- **Degenerate**: at `c² = 1` the invariant form is `x²`, with the one port `(0, 1)`. -/
theorem degenerate_iff (c : Rat) (hc : c * c = 1) (x y : Rat) : Bc c x y = 0 ↔ x = 0 := by
  unfold Bc
  rw [hc]
  constructor
  · intro h; exact sq_zero (by grind)
  · rintro rfl; grind

/-- **Ports**: `(x, 1)` is a port of `B_c` exactly when `x² = c² − 1`. So for `c² > 1` a rational
port exists exactly when `c² − 1` is a rational square, and the ports are `(±r, 1)`. -/
theorem ports_iff (c x : Rat) : Bc c x 1 = 0 ↔ x * x = c * c - 1 := by
  unfold Bc; constructor <;> intro h <;> grind

theorem ports_pm (c r : Rat) (hr : r * r = c * c - 1) : Bc c r 1 = 0 ∧ Bc c (-r) 1 = 0 := by
  unfold Bc; constructor <;> grind

/-- The norm of the law. -/
def normC (c : Rat) (p : CliffordC) : Rat :=
  p.e0 * p.e0 + 2 * c * p.e0 * p.e3 + p.e3 * p.e3 - (p.e1 * p.e1 + 2 * c * p.e1 * p.e2 + p.e2 * p.e2)

/-- **The determinant of `ρ` is the norm.** -/
theorem norm_det (c : Rat) (p : CliffordC) : det (rho c p) = normC c p := by
  obtain ⟨p0, p1, p2, p3⟩ := p
  simp only [det, rho, normC, Xc, Zc, M2.mul]
  grobner

theorem det_mul (M N : M2 Rat) : det (M.mul N) = det M * det N := by
  simp only [det, M2.mul]; grobner

/-- **The norm is multiplicative**: `N(pq) = N(p) N(q)` in `mulC c`. -/
theorem norm_mul (c : Rat) (p q : CliffordC) : normC c (mulC c p q) = normC c p * normC c q := by
  rw [← norm_det, ← norm_det, ← norm_det, rep_mul, det_mul]

/-- On a probe the norm is minus the square of `square_c`. -/
theorem norm_probe (c a b : Rat) : normC c ⟨0, a, b, 0⟩ = - qc c a b := by
  simp only [normC, qc]; grind

/-- **Faithful exactly off `c² = 1`.** -/
theorem faithful_iff (c : Rat) : (∀ p, rho c p = ⟨0, 0, 0, 0⟩ → p = ⟨0, 0, 0, 0⟩) ↔ c * c ≠ 1 := by
  constructor
  · intro h hc
    -- `ρ(−c − X + cZ + XZ) = 0` at `c² = 1`.
    have := h ⟨-c, -1, c, 1⟩ (by
      simp only [rho, Xc, Zc, M2.mul, M2.mk.injEq]
      refine ⟨?_, ?_, ?_, ?_⟩ <;> grind)
    simp only [CliffordC.mk.injEq] at this
    grind
  · intro hc p hp
    obtain ⟨p0, p1, p2, p3⟩ := p
    simp only [rho, Xc, Zc, M2.mul, M2.mk.injEq] at hp
    obtain ⟨h1, h2, h3, h4⟩ := hp
    have e1 : p1 = -p3 := by grind
    subst e1
    have e3 : p3 * (1 - c * c) = 0 := by grind
    have hk : 1 - c * c ≠ 0 := by grind
    have hp3 : p3 = 0 := by
      rcases Rat.mul_eq_zero.mp e3 with h | h
      · exact h
      · exact absurd h hk
    subst hp3
    simp only [CliffordC.mk.injEq]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> grind

end ObeliskV6.Forms.InvariantFormC
