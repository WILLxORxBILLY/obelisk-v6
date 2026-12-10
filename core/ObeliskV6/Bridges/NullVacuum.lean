import ObeliskV6.Bridges.ConeField

/-!
# Join: the vacuum null equation, among quadratic conformal factors, gives exactly the
# constant-curvature metrics with the cells' cones

Lean core only, over `ℚ`, using order and the cone and no metric beyond it.
`Bridges.ConeField` left one factor per cell free, the conformal factor: a metric with the cells'
cones is `g = η / f²` with `f > 0`, where `η` is the form `det Q = t² − x² − y² − z²` of
`Bridges.LorentzCone`. In four dimensions, for `g = e^{2ω} η` (here `f = e^{−ω}`),
`R_ab k^a k^b = −2 (k·∂)² ω + 2 (k·∂ ω)² = 2 (k·∂)² f / f` for every null `k`: the terms
proportional to `η_ab` drop out on the cone, and the logarithm drops out with `f`. So Jacobson's
`δQ = T dS` on every local null cut, `R_ab k^a k^b = 8πG T_ab k^a k^b`, reads, in terms of `f`,
`(k·∂)² f = 4πG (T_ab k^a k^b) f` along every null direction: **linear in `f`, and stated with the
null directions alone.** This step (Jacobson, Phys. Rev. Lett. 75 (1995) 1260, and the conformal
change of Ricci) is prose here, carried by no `Cited` hypothesis: the Lean below is about quadratic
functions and nine null vectors, and says nothing about gravity. In vacuum the right side is `0`: the second difference of `f` along every
null direction vanishes. This module solves that equation for quadratic `f`, exactly over `ℚ`.

**1. The null second difference of a quadratic is its Hessian on the null vector.** For
`f(v) = a + b·v + ½ H(v, v)` with `H` symmetric (`quad`), `second_diff`:
`f(v + k) − 2 f(v) + f(v − k) = H(k, k)`, at every `v`.

**2. A symmetric form that vanishes on the cone is a multiple of `det`.** Nine rational null
vectors suffice: `(1, ±1, 0, 0)`, `(1, 0, ±1, 0)`, `(1, 0, 0, ±1)`, `(5, 3, 4, 0)`, `(5, 0, 3, 4)`,
`(5, 4, 0, 3)` (`nulls_null`: each has `t² − x² − y² − z² = 0`).
* `null_forces_eta`: if `H(k, k) = 0` on these nine, then `H = c · η` with `c = H₀₀`:
  `H(v, v) = c (t² − x² − y² − z²)` for every `v`.
* `eta_null`: conversely `c · η` vanishes on every null vector.
So the forms that the cone alone cannot tell from zero are exactly the multiples of `det`.

**3. The vacuum factors.** `vacuum_iff`: a quadratic `f` has zero null second difference along the
nine directions at every point exactly when its Hessian is `c · η`, i.e.
`f(v) = a + b·v + (c/2)(t² − x² − y² − z²)`. These are the conformal factors of the
maximally symmetric vacua with the cells' cones (classical: `η / f²` has constant curvature, a fixed
multiple of `2ac − η(b, b)`; zero is flat, the two signs are de Sitter and anti-de Sitter).
`minkowski_vacuum`: `f` constant; `desitter_vacuum`: `f = hτ`, the de Sitter patch `(hτ)⁻² η` of
`DualityResponse` §4 (here `c = 0` with nonzero curvature, so `c` is not the curvature);
`quadratic_vacua`: every `(a, b, c)` solves it. The quadratic solutions keep six parameters (`a`,
the four components of `b`, `c`). Once the conformal symmetries of the cone have acted on them, the
one invariant left is the curvature, a multiple of `2ac − η(b, b)`, and the equation leaves it free:
**it is `Λ`**, which Jacobson's derivation also leaves free (`OPEN.md` target (i)). Tag: classical
(a quadratic form vanishing on the null cone is a multiple of `η`; a conformally flat Einstein metric
`η / f²` has `f = a + b·v + (c/2) η`, Brinkmann 1925). This vacuum is the classical `T_ab = 0`,
not the quantum vacuum state: it proves no part of T3 (no state, no quantisation, no `2π`).

**4. With matter.** `focusing`: where the null energy `σ` is nonnegative (a hypothesis here; that
it is `NullEnergy`'s `λ P± ≥ 0` is not proved) the equation makes the second difference of `f > 0`
along that null line nonnegative; summed along the line (`focusing_sum`), the null slope of `f`
never decreases: `f(N+1) − f(N) ≥ f(1) − f(0)`. This is the discrete Raychaudhuri focusing of the
conformal factor.

The step from "Hessian `= φ(v) η` at every point" to "`φ` constant" (so that every solution, not
only every quadratic one, is of §3's form) is the classical one: differentiate and use the symmetry
of third derivatives in four dimensions. It is not taken here.
-/
namespace ObeliskV6.Bridges.NullVacuum

/-- A point or a displacement of the four-dimensional space, `(t, x, y, z)`. -/
structure V where
  t : Rat
  x : Rat
  y : Rat
  z : Rat

/-- `det Q = t² − x² − y² − z²` (`LorentzCone.det_is_eta`). -/
def eta (v : V) : Rat := v.t * v.t - v.x * v.x - v.y * v.y - v.z * v.z

/-- A symmetric bilinear form, by its ten entries. -/
structure Sym where
  h00 : Rat
  h01 : Rat
  h02 : Rat
  h03 : Rat
  h11 : Rat
  h12 : Rat
  h13 : Rat
  h22 : Rat
  h23 : Rat
  h33 : Rat

def form (H : Sym) (u v : V) : Rat :=
  H.h00 * u.t * v.t + H.h01 * (u.t * v.x + u.x * v.t) + H.h02 * (u.t * v.y + u.y * v.t)
  + H.h03 * (u.t * v.z + u.z * v.t) + H.h11 * u.x * v.x + H.h12 * (u.x * v.y + u.y * v.x)
  + H.h13 * (u.x * v.z + u.z * v.x) + H.h22 * u.y * v.y + H.h23 * (u.y * v.z + u.z * v.y)
  + H.h33 * u.z * v.z

def add (u v : V) : V := ⟨u.t + v.t, u.x + v.x, u.y + v.y, u.z + v.z⟩
def sub (u v : V) : V := ⟨u.t - v.t, u.x - v.x, u.y - v.y, u.z - v.z⟩
def dot (b v : V) : Rat := b.t * v.t + b.x * v.x + b.y * v.y + b.z * v.z

/-- `f(v) = a + b·v + ½ H(v, v)`. -/
def quad (a : Rat) (b : V) (H : Sym) (v : V) : Rat := a + dot b v + form H v v / 2

/-! ## 1. The null second difference of a quadratic -/

theorem second_diff (a : Rat) (b : V) (H : Sym) (v k : V) :
    quad a b H (add v k) - 2 * quad a b H v + quad a b H (sub v k) = form H k k := by
  simp only [quad, add, sub, dot, form]; grind

/-! ## 2. A symmetric form that vanishes on the cone is a multiple of `det` -/

def n1 : V := ⟨1, 1, 0, 0⟩
def n2 : V := ⟨1, -1, 0, 0⟩
def n3 : V := ⟨1, 0, 1, 0⟩
def n4 : V := ⟨1, 0, -1, 0⟩
def n5 : V := ⟨1, 0, 0, 1⟩
def n6 : V := ⟨1, 0, 0, -1⟩
def n7 : V := ⟨5, 3, 4, 0⟩
def n8 : V := ⟨5, 0, 3, 4⟩
def n9 : V := ⟨5, 4, 0, 3⟩

theorem nulls_null :
    eta n1 = 0 ∧ eta n2 = 0 ∧ eta n3 = 0 ∧ eta n4 = 0 ∧ eta n5 = 0 ∧ eta n6 = 0 ∧
    eta n7 = 0 ∧ eta n8 = 0 ∧ eta n9 = 0 := by
  simp only [eta, n1, n2, n3, n4, n5, n6, n7, n8, n9]; grind

/-- `H` vanishes on the nine null vectors. -/
def NullFlat (H : Sym) : Prop :=
  form H n1 n1 = 0 ∧ form H n2 n2 = 0 ∧ form H n3 n3 = 0 ∧ form H n4 n4 = 0 ∧
  form H n5 n5 = 0 ∧ form H n6 n6 = 0 ∧ form H n7 n7 = 0 ∧ form H n8 n8 = 0 ∧ form H n9 n9 = 0

theorem null_forces_eta (H : Sym) (h : NullFlat H) (v : V) : form H v v = H.h00 * eta v := by
  obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8, e9⟩ := h
  simp only [form, n1, n2, n3, n4, n5, n6, n7, n8, n9] at e1 e2 e3 e4 e5 e6 e7 e8 e9
  simp only [form, eta]
  grind

theorem eta_null (c : Rat) (v : V) (hv : eta v = 0) : c * eta v = 0 := by rw [hv]; grind

/-- The form `c · η`. -/
def etaSym (c : Rat) : Sym := ⟨c, 0, 0, 0, -c, 0, 0, -c, 0, -c⟩

theorem etaSym_form (c : Rat) (v : V) : form (etaSym c) v v = c * eta v := by
  simp only [form, etaSym, eta]; grind

/-! ## 3. The vacuum factors -/

/-- The vacuum null equation: zero second difference along the nine null directions, everywhere. -/
def Vacuum (f : V → Rat) : Prop :=
  ∀ v, f (add v n1) - 2 * f v + f (sub v n1) = 0 ∧ f (add v n2) - 2 * f v + f (sub v n2) = 0 ∧
    f (add v n3) - 2 * f v + f (sub v n3) = 0 ∧ f (add v n4) - 2 * f v + f (sub v n4) = 0 ∧
    f (add v n5) - 2 * f v + f (sub v n5) = 0 ∧ f (add v n6) - 2 * f v + f (sub v n6) = 0 ∧
    f (add v n7) - 2 * f v + f (sub v n7) = 0 ∧ f (add v n8) - 2 * f v + f (sub v n8) = 0 ∧
    f (add v n9) - 2 * f v + f (sub v n9) = 0

/-- **The vacuum factors.** A quadratic factor solves the vacuum null equation exactly when its
Hessian is a multiple of `det`: `f = a + b·v + (c/2) η(v)`. -/
theorem vacuum_iff (a : Rat) (b : V) (H : Sym) :
    Vacuum (quad a b H) ↔ ∀ v, form H v v = H.h00 * eta v := by
  constructor
  · intro hv v
    have h0 := hv v
    simp only [second_diff] at h0
    obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8, e9⟩ := h0
    exact null_forces_eta H ⟨e1, e2, e3, e4, e5, e6, e7, e8, e9⟩ v
  · intro hH v
    simp only [second_diff, hH]
    have := nulls_null
    obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8, e9⟩ := this
    rw [e1, e2, e3, e4, e5, e6, e7, e8, e9]
    grind

theorem minkowski_vacuum (a : Rat) : Vacuum (quad a ⟨0, 0, 0, 0⟩ (etaSym 0)) :=
  (vacuum_iff _ _ _).2 fun v => by rw [etaSym_form]; simp [etaSym]

/-- The de Sitter patch `(hτ)⁻² η`: `f = hτ`. -/
theorem desitter_vacuum (h : Rat) : Vacuum (quad 0 ⟨h, 0, 0, 0⟩ (etaSym 0)) :=
  (vacuum_iff _ _ _).2 fun v => by rw [etaSym_form]; simp [etaSym]

/-- Every `(a, b, c)` gives a quadratic vacuum. -/
theorem quadratic_vacua (a c : Rat) (b : V) : Vacuum (quad a b (etaSym c)) :=
  (vacuum_iff _ _ _).2 fun v => by rw [etaSym_form]; simp [etaSym]

/-! ## 4. With matter: focusing -/

/-- Along one null line, `f n` the factor at the `n`-th cell, `σ n ≥ 0` the null energy
(`4πG T_kk`): the equation `f(n+1) − 2 f(n) + f(n−1) = σ(n) f(n)` with `f > 0` makes every second
difference nonnegative. -/
theorem focusing (f σ : Nat → Rat) (hf : ∀ n, 0 < f n) (hσ : ∀ n, 0 ≤ σ n)
    (heq : ∀ n, f (n + 2) - 2 * f (n + 1) + f n = σ (n + 1) * f (n + 1)) (n : Nat) :
    0 ≤ f (n + 2) - 2 * f (n + 1) + f n := by
  rw [heq n]; exact Rat.mul_nonneg (hσ (n + 1)) (Rat.le_of_lt (hf (n + 1)))

/-- Summed along the line: the null slope of the factor never decreases. -/
theorem focusing_sum (f : Nat → Rat) (h : ∀ n, 0 ≤ f (n + 2) - 2 * f (n + 1) + f n) (N : Nat) :
    f 1 - f 0 ≤ f (N + 1) - f N := by
  induction N with
  | zero => grind
  | succ N ih => have := h N; grind

end ObeliskV6.Bridges.NullVacuum
