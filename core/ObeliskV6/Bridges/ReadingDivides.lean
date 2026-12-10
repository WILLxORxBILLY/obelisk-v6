import ObeliskV6.Bridges.ReadingShadow

/-!
# Join: a separated reading sees a divisible flow; a one-sided reading sees it break at the collapse

Lean core only, rational arithmetic. Continues `Bridges.ReadingShadow` (the reading, `F`, the
collapse) and `Bridges.FlowShadow` (the flow `p I + q A` on the conic `p² − s q² = 1`, the
shadow). The times of the flow are its rational points with `p > 0`, `q ≥ 0`, ordered by `q`
(`FlowPt`): along the flow from `I` on the branch through `I`, `q` grows. Every map here is a
shadow, a stochastic table at each time; the statements say when the process of these tables is
divisible.

**Nested intervals divide.** A 2 × 2 stochastic table acts on the mass of reading `0` as an affine
map; its images of the two readings are its column masses `a = S₀₀` and `b = S₀₁`. If
`b₁ ≤ b₂ ≤ a₂ ≤ a₁` with `b₁ < a₁` (the second interval inside the first), a stochastic table joins
the first to the second (`nested_divides`).

**Proved.**
* `separated_divisible`: if `F(e₀) F(e₁) ≤ 0` (the ports separate the reading's two directions, or
  one of them is a port), the shadow process along the flow is divisible: every earlier time
  divides to every later one. Along the flow `x = p + q a` and `y = p − q a` stay positive, `x/q`
  and `y/q` fall (`slope_falls`), so `a` falls and `b` rises, and `b < a` throughout because
  `x²y² − (q² b c)² = 1 + 2 q² b c > 0`.
* `collapse_fails`: if `F(e₀) F(e₁) > 0` and the flow has a rational collapse point, no table joins
  it to any later time; `one_sided_indivisible`: then the three-time process (identity, collapse,
  any later time) is indivisible, and `one_sided_flow_indivisible`: for an exterior or boundary
  flow (`s ≥ 0`) the shadow process along the flow is indivisible.
* On the line `A_c = [[0, 1], [c, 0]]` (`F(e₀) F(e₁) = −c`): `Ac_divisible`, the shadow is
  divisible for **every** `c ≥ 0`; `Ac_interior_indivisible`, for every `c < 0` there is a rational
  point `P` of the flow with `q > 0` such that the process `I, P, −I` is indivisible. The interior's
  collapse is at `p² = ½`, never a rational point, so for `c < 0` the indivisibility comes from the
  return to `−I`, whose shadow is the identity (`FlowShadow.interior_indivisible`); an exterior or
  boundary flow from `I` never reaches `−I` (`p ≥ 1` on its branch).
-/

namespace ObeliskV6.Bridges.ReadingDivides

open Obelisk Obelisk.Readings.CellPermanent Obelisk.Readings.ProductChannel Obelisk.Readings.Dynamics
open ObeliskV6.Forms.HarmonicQuadruple (M2)
open ObeliskV6.Forms.Traceless
open ObeliskV6.Bridges.FlowShadow ObeliskV6.Bridges.ReadingShadow

/-! ## Arithmetic -/

private theorem sq_nn (u : Rat) : 0 ≤ u * u := by
  by_cases h : 0 ≤ u
  · exact Rat.mul_nonneg h h
  · have := Rat.mul_nonneg (show 0 ≤ -u by grind) (show 0 ≤ -u by grind); grind

private theorem inv_pos {D : Rat} (hD : 0 < D) : 0 < D⁻¹ := by
  have hne : D ≠ 0 := by grind
  have h1 : D * D⁻¹ = 1 := Rat.mul_inv_cancel D hne
  have h2 : 0 ≤ D * (D⁻¹ * D⁻¹) := Rat.mul_nonneg (by grind) (sq_nn _)
  have h3 : D * (D⁻¹ * D⁻¹) = D⁻¹ := by
    rw [← Rat.mul_assoc, h1]; grind
  have h4 : D⁻¹ ≠ 0 := by intro h; rw [h] at h1; grind
  grind

/-- `N/D ≤ N'/D'` from `N D' ≤ N' D`, for positive `D, D'`. -/
private theorem frac_le {N D N' D' : Rat} (hD : 0 < D) (hD' : 0 < D') (h : N * D' ≤ N' * D) :
    N * D⁻¹ ≤ N' * D'⁻¹ := by
  have i1 : D * D⁻¹ = 1 := Rat.mul_inv_cancel D (by grind)
  have i2 : D' * D'⁻¹ = 1 := Rat.mul_inv_cancel D' (by grind)
  have hk : 0 ≤ D⁻¹ * D'⁻¹ := Rat.mul_nonneg (Rat.le_of_lt (inv_pos hD)) (Rat.le_of_lt (inv_pos hD'))
  have := Rat.mul_le_mul_of_nonneg_right h hk
  have e1 : N * D' * (D⁻¹ * D'⁻¹) = N * D⁻¹ := by
    calc N * D' * (D⁻¹ * D'⁻¹) = N * D⁻¹ * (D' * D'⁻¹) := by grind
      _ = N * D⁻¹ := by rw [i2]; grind
  have e2 : N' * D * (D⁻¹ * D'⁻¹) = N' * D'⁻¹ := by
    calc N' * D * (D⁻¹ * D'⁻¹) = N' * D'⁻¹ * (D * D⁻¹) := by grind
      _ = N' * D'⁻¹ := by rw [i1]; grind
  rw [e1, e2] at this; exact this

private theorem frac_lt {N D N' D' : Rat} (hD : 0 < D) (hD' : 0 < D') (h : N * D' < N' * D) :
    N * D⁻¹ < N' * D'⁻¹ := by
  have i1 : D * D⁻¹ = 1 := Rat.mul_inv_cancel D (by grind)
  have i2 : D' * D'⁻¹ = 1 := Rat.mul_inv_cancel D' (by grind)
  have hk : 0 < D⁻¹ * D'⁻¹ := Rat.mul_pos (inv_pos hD) (inv_pos hD')
  have := Rat.mul_lt_mul_of_pos_right h hk
  have e1 : N * D' * (D⁻¹ * D'⁻¹) = N * D⁻¹ := by
    calc N * D' * (D⁻¹ * D'⁻¹) = N * D⁻¹ * (D' * D'⁻¹) := by grind
      _ = N * D⁻¹ := by rw [i2]; grind
  have e2 : N' * D * (D⁻¹ * D'⁻¹) = N' * D'⁻¹ := by
    calc N' * D * (D⁻¹ * D'⁻¹) = N' * D'⁻¹ * (D * D⁻¹) := by grind
      _ = N' * D'⁻¹ := by rw [i1]; grind
  rw [e1, e2] at this; exact this

/-- From `0 ≤ v ≤ u` the squares are ordered. -/
private theorem sq_le_sq' {u v : Rat} (hv : 0 ≤ v) (h : v ≤ u) : v * v ≤ u * u := by
  have := Rat.mul_nonneg (show 0 ≤ u - v by grind) (show 0 ≤ u + v by grind); grind

/-- From `u, v ≥ 0` and `v² ≤ u²`, `v ≤ u`. -/
private theorem le_of_sq_le {u v : Rat} (hu : 0 ≤ u) (_hv : 0 ≤ v) (h : v * v ≤ u * u) : v ≤ u := by
  apply Classical.byContradiction; intro hn
  have := Rat.mul_pos (show 0 < v - u by grind) (show 0 < v + u by grind); grind

/-- Two numbers with positive product and positive sum are positive. -/
private theorem both_pos {u v : Rat} (hp : 0 < u * v) (hs : 0 < u + v) : 0 < u ∧ 0 < v := by
  by_cases hu : 0 < u
  · refine ⟨hu, Classical.byContradiction fun hv => ?_⟩
    have := Rat.mul_nonneg (Rat.le_of_lt hu) (show 0 ≤ -v by grind); grind
  · exfalso
    by_cases hv : 0 < v
    · have := Rat.mul_nonneg (show 0 ≤ -u by grind) (Rat.le_of_lt hv); grind
    · grind

/-! ## 1. Nested intervals divide -/

private theorem two_cases (i : Nat) (hi : i < 2) : i = 0 ∨ i = 1 := by omega

/-- **Nested intervals divide.** -/
theorem nested_divides (S₁ S₂ : ChanceTable) (h₁ : Stochastic 2 S₁) (h₂ : Stochastic 2 S₂)
    (hb : S₁ 0 1 ≤ S₂ 0 1) (hba : S₂ 0 1 ≤ S₂ 0 0) (ha : S₂ 0 0 ≤ S₁ 0 0)
    (hlt : S₁ 0 1 < S₁ 0 0) : DividesFrom 2 S₁ S₂ := by
  obtain ⟨p₁, s₁⟩ := h₁
  obtain ⟨p₂, s₂⟩ := h₂
  have c10 := s₁ 0 (by omega); have c11 := s₁ 1 (by omega)
  have c20 := s₂ 0 (by omega); have c21 := s₂ 1 (by omega)
  simp only [sumTo] at c10 c11 c20 c21
  generalize ha1 : S₁ 0 0 = a₁ at *
  generalize hb1 : S₁ 0 1 = b₁ at *
  generalize ha2 : S₂ 0 0 = a₂ at *
  generalize hb2 : S₂ 0 1 = b₂ at *
  have b1n : 0 ≤ b₁ := hb1 ▸ p₁ 0 1 (by omega) (by omega)
  have b2n : 0 ≤ b₂ := hb2 ▸ p₂ 0 1 (by omega) (by omega)
  have a1u : a₁ ≤ 1 := by have := p₁ 1 0 (by omega) (by omega); grind
  have hDp : 0 < a₁ - b₁ := by grind
  have hD := inv_pos hDp
  have i1 : (a₁ - b₁) * (a₁ - b₁)⁻¹ = 1 := Rat.mul_inv_cancel _ (by grind)
  generalize hDd : (a₁ - b₁)⁻¹ = D at *
  -- the joining table, on the mass of reading `0`: `0 ↦ k₀`, `1 ↦ k₁`
  let k₀ := (b₂ * a₁ - a₂ * b₁) * D
  let k₁ := (b₂ * a₁ - a₂ * b₁ + a₂ - b₂) * D
  have n0 : 0 ≤ b₂ * a₁ - a₂ * b₁ := by
    have := Rat.mul_nonneg b2n (show 0 ≤ a₁ - a₂ by grind)
    have := Rat.mul_nonneg (show 0 ≤ a₂ by grind) (show 0 ≤ b₂ - b₁ by grind); grind
  have n1 : 0 ≤ (a₁ - b₁) - (b₂ * a₁ - a₂ * b₁) := by
    have := Rat.mul_nonneg (show 0 ≤ a₁ - b₁ by grind) (show 0 ≤ 1 - b₂ by grind)
    have := Rat.mul_nonneg b1n (show 0 ≤ a₂ - b₂ by grind); grind
  have n2 : 0 ≤ (a₁ - b₁) - (b₂ * a₁ - a₂ * b₁ + a₂ - b₂) := by
    have := Rat.mul_nonneg (show 0 ≤ 1 - a₁ by grind) (show 0 ≤ b₂ - b₁ by grind)
    have := Rat.mul_nonneg (show 0 ≤ 1 - b₁ by grind) (show 0 ≤ a₁ - a₂ by grind); grind
  have hk0 : 0 ≤ k₀ := Rat.mul_nonneg n0 (Rat.le_of_lt hD)
  have hk1 : 0 ≤ k₁ := Rat.mul_nonneg (by grind) (Rat.le_of_lt hD)
  have hk0' : 0 ≤ 1 - k₀ := by
    have := Rat.mul_nonneg n1 (Rat.le_of_lt hD)
    show 0 ≤ 1 - (b₂ * a₁ - a₂ * b₁) * D; grind
  have hk1' : 0 ≤ 1 - k₁ := by
    have := Rat.mul_nonneg n2 (Rat.le_of_lt hD)
    show 0 ≤ 1 - (b₂ * a₁ - a₂ * b₁ + a₂ - b₂) * D; grind
  let K : ChanceTable := fun i j =>
    if i = 0 then (if j = 0 then k₁ else k₀) else (if j = 0 then 1 - k₁ else 1 - k₀)
  have j00 : k₁ * a₁ + k₀ * (1 - a₁) = a₂ := by
    show (b₂ * a₁ - a₂ * b₁ + a₂ - b₂) * D * a₁ + (b₂ * a₁ - a₂ * b₁) * D * (1 - a₁) = a₂
    have : (b₂ * a₁ - a₂ * b₁ + a₂ - b₂) * D * a₁ + (b₂ * a₁ - a₂ * b₁) * D * (1 - a₁)
        = a₂ * ((a₁ - b₁) * D) := by grind
    rw [this, i1]; grind
  have j01 : k₁ * b₁ + k₀ * (1 - b₁) = b₂ := by
    show (b₂ * a₁ - a₂ * b₁ + a₂ - b₂) * D * b₁ + (b₂ * a₁ - a₂ * b₁) * D * (1 - b₁) = b₂
    have : (b₂ * a₁ - a₂ * b₁ + a₂ - b₂) * D * b₁ + (b₂ * a₁ - a₂ * b₁) * D * (1 - b₁)
        = b₂ * ((a₁ - b₁) * D) := by grind
    rw [this, i1]; grind
  refine ⟨K, ⟨fun i j hi hj => ?_, fun j hj => ?_⟩, fun i k hi hk => ?_⟩
  · rcases two_cases i hi with rfl | rfl <;> rcases two_cases j hj with rfl | rfl <;>
      simp [K] <;> assumption
  · rcases two_cases j hj with rfl | rfl <;> simp [sumTo, K] <;> grind
  · rcases two_cases i hi with rfl | rfl <;> rcases two_cases k hk with rfl | rfl <;>
      simp only [tmul, sumTo, K] <;> simp <;> grind

/-! ## 2. The flow's times -/

/-- A time of the flow of `A`: a rational point of the branch through `I`, `p > 0`, `q ≥ 0`. -/
structure FlowPt (A : Traceless) where
  p : Rat
  q : Rat
  conic : p * p - A.sq * q * q = 1
  pos : 0 < p
  fwd : 0 ≤ q

instance (A : Traceless) : LE (FlowPt A) := ⟨fun x y => x.q ≤ y.q⟩

/-- The shadow process along the flow. -/
def shadowAlong (A : Traceless) (x : FlowPt A) : ChanceTable := shadowM (flow A x.p x.q)

/-- Along the flow `x = p + q a` and `y = p − q a` are positive when `b c ≥ 0`, and
`x y = 1 + q² b c`. -/
theorem xy_pos (A : Traceless) (hbc : 0 ≤ A.b * A.c) (p q : Rat) (hc : p * p - A.sq * q * q = 1)
    (hp : 0 < p) : 0 < p + q * A.a ∧ 0 < p - q * A.a ∧
      (p + q * A.a) * (p - q * A.a) = 1 + q * q * (A.b * A.c) := by
  have e : (p + q * A.a) * (p - q * A.a) = 1 + q * q * (A.b * A.c) := by
    simp only [Traceless.sq] at hc; grind
  have hq := Rat.mul_nonneg (sq_nn q) hbc
  obtain ⟨h1, h2⟩ := both_pos (u := p + q * A.a) (v := p - q * A.a) (by rw [e]; grind) (by grind)
  exact ⟨h1, h2, e⟩

/-- **The slopes fall**: for `q₁ ≤ q₂`, `p₁ q₂ ≥ p₂ q₁`. -/
theorem slope_falls (A : Traceless) (x y : FlowPt A) (h : x ≤ y) : y.p * x.q ≤ x.p * y.q := by
  have h' : x.q ≤ y.q := h
  have hx := x.conic; have hy := y.conic
  have sq : (y.p * x.q) * (y.p * x.q) ≤ (x.p * y.q) * (x.p * y.q) := by
    have e : (x.p * y.q) * (x.p * y.q) - (y.p * x.q) * (y.p * x.q) = y.q * y.q - x.q * x.q := by
      have e1 : (x.p * y.q) * (x.p * y.q) = (x.p * x.p) * (y.q * y.q) := by grind
      have e2 : (y.p * x.q) * (y.p * x.q) = (y.p * y.p) * (x.q * x.q) := by grind
      rw [e1, e2, show x.p * x.p = 1 + A.sq * x.q * x.q by grind,
        show y.p * y.p = 1 + A.sq * y.q * y.q by grind]; grind
    have := sq_le_sq' x.fwd h'; grind
  exact le_of_sq_le (Rat.mul_nonneg (Rat.le_of_lt x.pos) y.fwd)
    (Rat.mul_nonneg (Rat.le_of_lt y.pos) x.fwd) sq

private theorem shadow00 (A : Traceless) (p q : Rat) :
    shadowM (flow A p q) 0 0 =
      ((p + q * A.a) * (p + q * A.a)) * ((p + q * A.a) * (p + q * A.a) + (q * A.c) * (q * A.c))⁻¹ := by
  simp [shadowM, colNorm, ent, flow]

private theorem shadow01 (A : Traceless) (p q : Rat) :
    shadowM (flow A p q) 0 1 =
      ((q * A.b) * (q * A.b)) * ((q * A.b) * (q * A.b) + (p - q * A.a) * (p - q * A.a))⁻¹ := by
  simp [shadowM, colNorm, ent, flow]

/-- **A separated reading sees a divisible flow.** -/
theorem separated_divisible (A : Traceless) (hF : A.fixPoly 1 0 * A.fixPoly 0 1 ≤ 0) :
    Divisible 2 (shadowAlong A) := by
  rw [fix_e0, fix_e1] at hF
  have hbc : 0 ≤ A.b * A.c := by grind
  intro x y hxy
  have hxy' : x.q ≤ y.q := hxy
  obtain ⟨x1, y1, e1⟩ := xy_pos A hbc x.p x.q x.conic x.pos
  obtain ⟨x2, y2, e2⟩ := xy_pos A hbc y.p y.q y.conic y.pos
  have sl := slope_falls A x y hxy
  generalize hX1 : x.p + x.q * A.a = X₁ at *
  generalize hY1 : x.p - x.q * A.a = Y₁ at *
  generalize hX2 : y.p + y.q * A.a = X₂ at *
  generalize hY2 : y.p - y.q * A.a = Y₂ at *
  -- `X₁ q₂ ≥ X₂ q₁ ≥ 0` and `Y₁ q₂ ≥ Y₂ q₁ ≥ 0`
  have mx : X₂ * x.q ≤ X₁ * y.q := by rw [← hX1, ← hX2]; grind
  have my : Y₂ * x.q ≤ Y₁ * y.q := by rw [← hY1, ← hY2]; grind
  have mx2 := sq_le_sq' (Rat.mul_nonneg (Rat.le_of_lt x2) x.fwd) mx
  have my2 := sq_le_sq' (Rat.mul_nonneg (Rat.le_of_lt y2) x.fwd) my
  have hS1 := shadowM_stochastic _ (det_flow_conic A x.p x.q x.conic)
  have hS2 := shadowM_stochastic _ (det_flow_conic A y.p y.q y.conic)
  unfold shadowAlong
  have qb1 := sq_nn (x.q * A.b); have qb2 := sq_nn (y.q * A.b)
  have qc1 := sq_nn (x.q * A.c); have qc2 := sq_nn (y.q * A.c)
  have X1p := Rat.mul_pos x1 x1; have X2p := Rat.mul_pos x2 x2
  have Y1p := Rat.mul_pos y1 y1; have Y2p := Rat.mul_pos y2 y2
  have bb := sq_nn A.b; have cc := sq_nn A.c
  -- `b < a` at each time: `X² Y² − (q² b c)² = 1 + 2 q² b c > 0`
  have gap : ∀ (X Y q : Rat), 0 < X → 0 < Y → X * Y = 1 + q * q * (A.b * A.c) →
      (q * A.b) * (q * A.b) * (X * X + (q * A.c) * (q * A.c)) <
        X * X * ((q * A.b) * (q * A.b) + Y * Y) := by
    intro X Y q hX hY hXY
    have hq := Rat.mul_nonneg (sq_nn q) hbc
    have : X * X * (Y * Y) - (q * q * (A.b * A.c)) * (q * q * (A.b * A.c))
        = 1 + 2 * (q * q * (A.b * A.c)) := by
      rw [show X * X * (Y * Y) = (X * Y) * (X * Y) by grind, hXY]; grind
    have e : (q * A.b) * (q * A.b) * ((q * A.c) * (q * A.c))
        = (q * q * (A.b * A.c)) * (q * q * (A.b * A.c)) := by grind
    grind
  apply nested_divides _ _ hS1 hS2
  · -- `b₁ ≤ b₂`
    rw [shadow01, shadow01, hY1, hY2]
    apply frac_le (by grind) (by grind)
    have : (x.q * A.b) * (x.q * A.b) * (Y₂ * Y₂) ≤ (y.q * A.b) * (y.q * A.b) * (Y₁ * Y₁) := by
      have e1 : (x.q * A.b) * (x.q * A.b) * (Y₂ * Y₂) = (A.b * A.b) * ((Y₂ * x.q) * (Y₂ * x.q)) := by
        grind
      have e2 : (y.q * A.b) * (y.q * A.b) * (Y₁ * Y₁) = (A.b * A.b) * ((Y₁ * y.q) * (Y₁ * y.q)) := by
        grind
      rw [e1, e2]; exact Rat.mul_le_mul_of_nonneg_left my2 bb
    grind
  · -- `b₂ ≤ a₂`
    rw [shadow01, shadow00, hX2, hY2]
    exact Rat.le_of_lt (frac_lt (by grind) (by grind) (gap X₂ Y₂ y.q x2 y2 e2))
  · -- `a₂ ≤ a₁`
    rw [shadow00, shadow00, hX1, hX2]
    apply frac_le (by grind) (by grind)
    have : X₂ * X₂ * ((x.q * A.c) * (x.q * A.c)) ≤ X₁ * X₁ * ((y.q * A.c) * (y.q * A.c)) := by
      have e1 : X₂ * X₂ * ((x.q * A.c) * (x.q * A.c)) = (A.c * A.c) * ((X₂ * x.q) * (X₂ * x.q)) := by
        grind
      have e2 : X₁ * X₁ * ((y.q * A.c) * (y.q * A.c)) = (A.c * A.c) * ((X₁ * y.q) * (X₁ * y.q)) := by
        grind
      rw [e1, e2]; exact Rat.mul_le_mul_of_nonneg_left mx2 cc
    grind
  · -- `b₁ < a₁`
    rw [shadow01, shadow00, hX1, hY1]
    exact frac_lt (by grind) (by grind) (gap X₁ Y₁ x.q x1 y1 e1)

/-! ## 3. A one-sided reading breaks at the collapse -/

/-- **From the collapse to any later time no table joins.** -/
theorem collapse_fails (A : Traceless) (xc y : FlowPt A)
    (hc : 2 * (xc.q * xc.q) * (A.fixPoly 1 0 * A.fixPoly 0 1) = 1) (hlt : xc.q < y.q) :
    ¬ DividesFrom 2 (shadowAlong A xc) (shadowAlong A y) := by
  rintro ⟨K, -, hJ⟩
  apply fails_across _ _ (det_flow_conic A xc.p xc.q xc.conic) (det_flow_conic A y.p y.q y.conic)
    ((singular_exactly_at A xc.p xc.q xc.conic).mpr hc)
  · intro h
    have := (singular_exactly_at A y.p y.q y.conic).mp h
    have hF : 0 < A.fixPoly 1 0 * A.fixPoly 0 1 := by
      apply Classical.byContradiction; intro hn
      have := Rat.mul_nonneg (sq_nn xc.q) (show 0 ≤ -(A.fixPoly 1 0 * A.fixPoly 0 1) by grind)
      grind
    have hsq : xc.q * xc.q < y.q * y.q := by
      have := Rat.mul_pos (show 0 < y.q - xc.q by grind) (show 0 < y.q + xc.q by have := xc.fwd; grind)
      grind
    have := Rat.mul_lt_mul_of_pos_right hsq hF
    grind
  · exact ⟨K, hJ⟩

/-- **The three-time process through the collapse is indivisible**: the identity, the collapse,
and any later time. -/
theorem one_sided_indivisible (A : Traceless) (xc y : FlowPt A)
    (hc : 2 * (xc.q * xc.q) * (A.fixPoly 1 0 * A.fixPoly 0 1) = 1) (hlt : xc.q < y.q) :
    Indivisible 2 (proc (flow A xc.p xc.q) (flow A y.p y.q)) := by
  intro h
  exact collapse_fails A xc y hc hlt (h 1 2 (by omega))

/-- The flow doubled: `(p, q) ↦ (p² + s q², 2 p q)`, again a time of the flow. -/
def FlowPt.double {A : Traceless} (x : FlowPt A) (hs : 0 ≤ A.sq) : FlowPt A where
  p := x.p * x.p + A.sq * x.q * x.q
  q := 2 * x.p * x.q
  conic := by
    have := x.conic
    have e : (x.p * x.p + A.sq * x.q * x.q) * (x.p * x.p + A.sq * x.q * x.q)
        - A.sq * (2 * x.p * x.q) * (2 * x.p * x.q)
        = (x.p * x.p - A.sq * x.q * x.q) * (x.p * x.p - A.sq * x.q * x.q) := by grind
    rw [e, this]; grind
  pos := by
    have := Rat.mul_pos x.pos x.pos
    have := Rat.mul_nonneg (Rat.mul_nonneg hs x.fwd) x.fwd; grind
  fwd := by have := Rat.mul_nonneg (Rat.le_of_lt x.pos) x.fwd; grind

/-- **An exterior or boundary flow with a rational collapse is indivisible along the flow.** -/
theorem one_sided_flow_indivisible (A : Traceless) (hs : 0 ≤ A.sq) (xc : FlowPt A)
    (hc : 2 * (xc.q * xc.q) * (A.fixPoly 1 0 * A.fixPoly 0 1) = 1) :
    Indivisible 2 (shadowAlong A) := by
  intro h
  have hq : 0 < xc.q := by
    apply Classical.byContradiction; intro hn
    have : xc.q = 0 := by have := xc.fwd; grind
    rw [this] at hc; grind
  -- `p ≥ 1`, so the doubled time is later
  have hp1 : 1 ≤ xc.p := by
    have hpp : 1 ≤ xc.p * xc.p := by
      have := Rat.mul_nonneg (Rat.mul_nonneg hs xc.fwd) xc.fwd; have := xc.conic; grind
    exact le_of_sq_le (Rat.le_of_lt xc.pos) (by decide) (by grind)
  have hlt : xc.q < (xc.double hs).q := by
    show xc.q < 2 * xc.p * xc.q
    have := Rat.mul_le_mul_of_nonneg_right hp1 xc.fwd; grind
  exact collapse_fails A xc (xc.double hs) hc hlt (h _ _ (Rat.le_of_lt hlt))

/-! ## 4. The line `A_c` -/

/-- **On `A_c` the shadow is divisible for every `c ≥ 0`.** -/
theorem Ac_divisible (c : Rat) (hc : 0 ≤ c) : Divisible 2 (shadowAlong (Ac c)) := by
  apply separated_divisible
  rw [fix_e0, fix_e1]; simp only [Ac]; grind

/-- **On `A_c` the interior flow is indivisible for every `c < 0`**: a rational point `P` with
`q > 0`, between `I` and `−I` along the flow, and the process `I, P, −I`. -/
theorem Ac_interior_indivisible (c : Rat) (hc : c < 0) :
    ∃ p q, p * p - c * q * q = 1 ∧ 0 < q ∧
      Indivisible 2 (proc (flow (Ac c) p q) (flow (Ac c) (-1) 0)) := by
  -- the point at parameter `t`: `p = (1 + c t²)/(1 − c t²)`, `q = 2t/(1 − c t²)`
  have pt : ∀ t : Rat, 0 < t → 1 + c * (t * t) ≠ 0 →
      ∃ p q, p * p - c * q * q = 1 ∧ 0 < q ∧
        Indivisible 2 (proc (flow (Ac c) p q) (flow (Ac c) (-1) 0)) := by
    intro t ht hne
    have tt := Rat.mul_pos ht ht
    have hdp : 0 < 1 - c * (t * t) := by
      have := Rat.mul_pos (show 0 < -c by grind) tt; grind
    have i1 : (1 - c * (t * t)) * (1 - c * (t * t))⁻¹ = 1 := Rat.mul_inv_cancel _ (by grind)
    have hd := inv_pos hdp
    generalize hD : (1 - c * (t * t))⁻¹ = D at *
    refine ⟨(1 + c * (t * t)) * D, 2 * t * D, ?_, ?_, ?_⟩
    · have e : (1 + c * (t * t)) * D * ((1 + c * (t * t)) * D) - c * (2 * t * D) * (2 * t * D)
          = ((1 - c * (t * t)) * D) * ((1 - c * (t * t)) * D) := by grind
      rw [e, i1]; grind
    · have := Rat.mul_pos (show 0 < 2 * t by grind) hd; grind
    · have hdet : det (flow (Ac c) ((1 + c * (t * t)) * D) (2 * t * D)) ≠ 0 := by
        rw [det_flow, Ac_sq]
        have e : (1 + c * (t * t)) * D * ((1 + c * (t * t)) * D) - c * (2 * t * D) * (2 * t * D)
            = ((1 - c * (t * t)) * D) * ((1 - c * (t * t)) * D) := by grind
        rw [e, i1]; grind
      apply interior_indivisible _ _ _ hdet
      -- the shadow's `(0, 1)` entry is `q²/(q² + p²)`, strictly between `0` and `1`
      have hq : 2 * t * D ≠ 0 := by have := Rat.mul_pos (show 0 < 2 * t by grind) hd; grind
      have hp : (1 + c * (t * t)) * D ≠ 0 := by
        intro h; rcases Rat.mul_eq_zero.mp h with h | h
        · exact hne h
        · grind
      generalize (1 + c * (t * t)) * D = P at *
      generalize 2 * t * D = Q at *
      have e01 : shadowM (flow (Ac c) P Q) 0 1 = (Q * Q) * ((Q * Q) + P * P)⁻¹ := by
        simp [shadowM, colNorm, ent, flow, Ac]
      have qq : 0 < Q * Q := by
        rcases (Rat.le_total : (0:Rat) ≤ Q ∨ Q ≤ 0) with h | h
        · exact Rat.mul_pos (by grind) (by grind)
        · have := Rat.mul_pos (show 0 < -Q by grind) (show 0 < -Q by grind); grind
      have pp : 0 < P * P := by
        rcases (Rat.le_total : (0:Rat) ≤ P ∨ P ≤ 0) with h | h
        · exact Rat.mul_pos (by grind) (by grind)
        · have := Rat.mul_pos (show 0 < -P by grind) (show 0 < -P by grind); grind
      have ip : Q * Q * (Q * Q + P * P)⁻¹ < 1 := by
        have hDi := inv_pos (show 0 < Q * Q + P * P by grind)
        have i2 : (Q * Q + P * P) * (Q * Q + P * P)⁻¹ = 1 := Rat.mul_inv_cancel _ (by grind)
        have := Rat.mul_lt_mul_of_pos_right (show Q * Q < Q * Q + P * P by grind) hDi
        grind
      have i0 : 0 < Q * Q * (Q * Q + P * P)⁻¹ := Rat.mul_pos qq (inv_pos (by grind))
      rw [e01]; intro h; rcases h with h | h <;> grind
  by_cases h1 : c = -1
  · exact pt (1/2) (by grind) (by rw [h1]; grind)
  · exact pt 1 (by grind) (by intro h; apply h1; grind)

end ObeliskV6.Bridges.ReadingDivides
