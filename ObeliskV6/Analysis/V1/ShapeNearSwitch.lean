import Mathlib
import ObeliskV6.Analysis.V1.SurfaceLoop
import ObeliskV6.Analysis.V1.ConeSwitch
import ObeliskV6.Analysis.V1.RoundTheAxis
import ObeliskV6.Analysis.V1.CheckLoopSwitch
import ObeliskV6.Analysis.V1.ConeLitState

/-! **Carried into v6** from obelisk v1 (GitHub `obelisk-theory`), `theory/proofs/lean/Obelisk/ShapeNearSwitch.lean` at main `3a067ad6` (contained in obelisk-theory main `6eb1683`); Lean 4.34. Namespace `Obelisk` is renamed `ObeliskV1`; imports point here. Proofs unchanged except local fixes for Lean 4.36 and the Physlib Mathlib. Quotations of the owner inside comments are replaced by a marker; the words stay in the source repository. v1 has its own geometry; nothing here is stated on the primitives of `Obelisk/Primitives.lean`. Record labels (W-, TC-, R-, S-) are v1's. -/


/-!
# The lit state takes the leading pattern's shape as the switch is approached
(ADDED candidate encoding, adopts nothing)

Agent-written (Claude Code subagent alpha-trion for the session e13cf057, 2026-11-12),
**tracker #177**. Brief and results: `records/runs/20261112-shape-near-switch/brief.md`,
`records/runs/20261112-shape-near-switch/RESULTS.md`. Outside the build root (not imported by
`Obelisk.lean`): build with `lake build ObeliskV1.ShapeNearSwitch`; axioms in
`check/ShapeNearSwitchAxioms.lean`. No existing module is changed.

**ADDED candidate encoding, adopts nothing.** The definitions below (`wip`, `tm`, `symF`, `coef`,
`perp`, `pat`, `conePsi`) are an agent's bookkeeping: a weighted pairing of place patterns, the
round trip applied to a pattern, the round trip weighted by the receiving place, the part of a
pattern along the leading one and the rest, the place pattern built from a surface pattern, and
C-057's leading surface pattern. They are not theory text. The standing assumptions are those of
`ConeSwitch` (flat slice) and `RoundTheAxis` (round the axis), each an example chosen to isolate
the geometry. Nothing here is read as, or measures, activation. No meaning is proposed for any
held item, for the 45° angle or for A. No way of counting is proposed for the theory: each result
is stated for each count. No law is chosen. No definition is motivated by Canonicle or any other
application.

## What is proved (plain words)

* **A gap** (`gap_exists`; `rayleigh`, `eigen_of_attain`, `eig_nonneg_pos`, `sign_change`). For a
  non-negative round trip on finitely many places that is connected and symmetric against
  positive place weights (`T x y · a x = T y x · a y`), with a positive pattern `T v = λ v`,
  `λ > 0`: there is `λ₂ < λ` such that every pattern weighted-orthogonal to `v` is returned at
  most `λ₂`-fold in the weighted quadratic form. `gap_le_of_eigen`: any `β ≥ 0` above every
  characteristic value whose pattern is orthogonal to `v` serves as `λ₂`.
* **Shape, with a rate** (`shape_core`, `shape_of_bend`, `shape_order_one`, `shape_order_two`,
  `pyth`, `perp_pointwise`). Split a lit state `e` as `coef·v + perp` with `perp`
  weighted-orthogonal to `v`. If `g(y)/y` stays within `r̄ < γ` of its slope `γ` at zero over the
  values the state returns, then `(1 − γλ₂)² ‖perp‖² ≤ (r̄/(γ − r̄))² ‖e‖²` (weighted square
  norms; place by place with a lattice-dependent constant). Close to the switch `r̄` is in
  proportion to `ε = γλ − 1`, for a response bending at first order and for one bending at
  second order alike: the rate is `ε` in both cases (not `√ε`).
* **The cone** (`cone_symm`, `axis_symm`, `cone_gap`, `axis_gap`, `cone_shape`, `axis_shape`). Both
  counts are symmetric against their place weights (area, volume); the gap and the shape bound
  hold for the flat slice and round the axis, `0 < p < 1`, `σ > 0`.
* **Round the axis, the off-A share** (`share_close`, `share_diff`, `axis_share_near`,
  `axis_lead_share`, `axis_wip_arr`, `arrA_pat`). The share of what the lit state sends to the
  surface that lies off the band nearest A is within `(4η + η²)/(1 − η)²` of the leading surface
  pattern's, with `η` in proportion to `ε` on each lattice; the leading pattern's share is at
  most C-059's bound where its gap number is positive.
* **The gap for the cone** (`lift_gap`, `gram_quad`, `half_place_gap`, `half_gap_attained`,
  `wip_tm_symm`, `flat_surface_second`, `cone_place_gap`). The place gap is at most the share
  times the surface gap. Flat slice, even split: `λ₂ = σ/4` exactly against `σ/2` (two or more
  cells). Flat slice, any split strictly between: the surface's second value is at most the
  largest diagonal entry `max m(ρ_k)`, so the place gap is at least `σ(μ − max m(ρ_k))`, at
  least `σ p(1 − p)/n`.
-/

namespace ObeliskV1.ShapeNearSwitch
noncomputable section
open Finset ObeliskV1.SurfaceLoop ObeliskV1.ConeSwitch ObeliskV1.RoundTheAxis ObeliskV1.ConeLitState

/-! ## 1. Abstract: a weighted pairing, the Rayleigh bound, a gap -/

section abstract
variable {X : Type*} [Fintype X]

/-- ADDED candidate encoding, adopts nothing. The pairing of two place patterns weighted by `a`. -/
def wip (a u w : X → ℝ) : ℝ := ∑ x, a x * u x * w x

/-- ADDED candidate encoding, adopts nothing. The round trip applied to a pattern. -/
def tm (T : X → X → ℝ) (u : X → ℝ) (x : X) : ℝ := ∑ y, T x y * u y

/-- ADDED candidate encoding, adopts nothing. The weighted round trip `a x · T x y`. -/
def symF (T : X → X → ℝ) (a : X → ℝ) (x y : X) : ℝ := a x * T x y

theorem wip_self (a u : X → ℝ) : wip a u u = ∑ x, a x * u x ^ 2 :=
  Finset.sum_congr rfl fun x _ => by ring

theorem wip_self_nonneg {a : X → ℝ} (ha : ∀ x, 0 ≤ a x) (u : X → ℝ) : 0 ≤ wip a u u := by
  rw [wip_self]; exact Finset.sum_nonneg fun x _ => mul_nonneg (ha x) (sq_nonneg _)

theorem wip_comm (a u w : X → ℝ) : wip a u w = wip a w u :=
  Finset.sum_congr rfl fun x _ => by ring

theorem quad_symF (T : X → X → ℝ) (a u : X → ℝ) : quad (symF T a) u = wip a u (tm T u) := by
  unfold quad symF wip tm
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun y _ => by ring

/-- Weighted Cauchy–Schwarz. -/
theorem wcs {a : X → ℝ} (ha : ∀ x, 0 ≤ a x) (u f : X → ℝ) :
    wip a u f ^ 2 ≤ wip a u u * wip a f f := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun x => Real.sqrt (a x) * u x)
    (fun x => Real.sqrt (a x) * f x)
  have e1 : ∀ x, Real.sqrt (a x) * u x * (Real.sqrt (a x) * f x) = a x * u x * f x := fun x => by
    rw [show Real.sqrt (a x) * u x * (Real.sqrt (a x) * f x) =
      (Real.sqrt (a x) * Real.sqrt (a x)) * u x * f x by ring, Real.mul_self_sqrt (ha x)]
  have e2 : ∀ (x : X) (u : X → ℝ), (Real.sqrt (a x) * u x) ^ 2 = a x * u x * u x := fun x u => by
    rw [mul_pow, Real.sq_sqrt (ha x)]; ring
  simp only [e1, e2] at h
  exact h

/-- **The weighted Rayleigh bound.** A non-negative round trip, symmetric against positive weights
`a`, with a positive pattern `T v = λ v`: `⟨u, T u⟩_a ≤ λ ⟨u, u⟩_a` for every `u` (Schur's test). -/
theorem rayleigh (T : X → X → ℝ) (hT : ∀ x y, 0 ≤ T x y) (a : X → ℝ) (ha : ∀ x, 0 < a x)
    (hsym : ∀ x y, T x y * a x = T y x * a y) (v : X → ℝ) (hv : ∀ x, 0 < v x) (lam : ℝ)
    (heig : ∀ x, ∑ y, T x y * v y = lam * v x) : IsAreaBound (symF T a) a lam := by
  refine schur (fun x y => mul_nonneg (ha x).le (hT x y)) (fun x y => ?_) a v hv lam
    (fun x => le_of_eq ?_)
  · linarith [hsym x y, mul_comm (a x) (T x y), mul_comm (a y) (T y x)]
  · rw [show ∑ y, a x * T x y * v y = a x * ∑ y, T x y * v y by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun y _ => by ring, heig x]
    ring

theorem rayleigh_wip {T : X → X → ℝ} {a : X → ℝ} {lam : ℝ} (hB : IsAreaBound (symF T a) a lam)
    (u : X → ℝ) : wip a u (tm T u) ≤ lam * wip a u u := by
  have := hB u; rw [quad_symF] at this; rw [wip_self]; exact this

/-- A pattern at which a symmetric form attains its area bound is a characteristic vector. -/
theorem eigen_of_attain {G : X → X → ℝ} (hsym : ∀ k l, G k l = G l k) (s : X → ℝ) (lam : ℝ)
    (hB : IsAreaBound G s lam) (u : X → ℝ) (hu : quad G u = lam * ∑ k, s k * u k ^ 2) :
    ∀ k, ∑ l, G k l * u l = lam * s k * u k := by
  set r : X → ℝ := fun k => ∑ l, G k l * u l - lam * s k * u k with hr
  set A := ∑ k, r k ^ 2 with hA
  set C := quad G r - lam * ∑ k, s k * r k ^ 2 with hC
  have hlin : ∀ t, 2 * t * A + t ^ 2 * C ≤ 0 := by
    intro t
    have h1 := hB (fun k => u k + t * r k)
    rw [quad_add_smul hsym, wnorm_add_smul] at h1
    have hA' : ∑ k, r k * ∑ l, G k l * u l - lam * ∑ k, r k * (s k * u k) = A := by
      rw [hA, Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun k _ => by rw [hr]; ring
    have : 2 * t * A + t ^ 2 * C = (quad G u + 2 * t * ∑ k, r k * ∑ l, G k l * u l +
        t ^ 2 * quad G r) - lam * (∑ k, s k * u k ^ 2 + 2 * t * ∑ k, r k * (s k * u k) +
        t ^ 2 * ∑ k, s k * r k ^ 2) := by
      rw [← hA', hC, hu]; ring
    linarith
  have hA0 : 0 ≤ A := Finset.sum_nonneg fun k _ => sq_nonneg _
  have hAz : A = 0 := by
    by_contra hne
    have hpos : 0 < A := lt_of_le_of_ne hA0 (Ne.symm hne)
    set t := A / (|C| + 1)
    have ht : 0 < t := by positivity
    have h := hlin t
    have hCabs : -|C| ≤ C := neg_abs_le C
    have : t * |C| < A := by
      rw [show t * |C| = A * (|C| / (|C| + 1)) by ring]
      have : |C| / (|C| + 1) < 1 := by rw [div_lt_one (by positivity)]; linarith
      nlinarith
    nlinarith [mul_le_mul_of_nonneg_left hCabs (sq_nonneg t)]
  intro k
  have := (Finset.sum_eq_zero_iff_of_nonneg (fun k _ => sq_nonneg (r k))).mp hAz k
    (Finset.mem_univ _)
  have h0 : r k = 0 := pow_eq_zero_iff (n := 2) (by norm_num) |>.mp this
  simp only [hr] at h0
  linarith

/-- In a connected round trip a non-negative characteristic vector that is positive somewhere is
positive everywhere. -/
theorem eig_nonneg_pos (T : X → X → ℝ) (hT : ∀ x y, 0 ≤ T x y) (hirr : SurfaceLoop.Irreducible T)
    (u : X → ℝ) (hu0 : ∀ x, 0 ≤ u x) (hne : ∃ x, 0 < u x) (lam : ℝ)
    (heig : ∀ x, ∑ y, T x y * u y = lam * u x) : ∀ x, 0 < u x := by
  classical
  set S := Finset.univ.filter (fun x => 0 < u x) with hS
  obtain ⟨x0, hx0⟩ := hne
  have hSne : S.Nonempty := ⟨x0, by simp [hS, hx0]⟩
  by_contra hc
  push Not at hc
  obtain ⟨x1, hx1⟩ := hc
  have hSu : S ≠ Finset.univ := by
    intro h
    have : x1 ∈ S := h ▸ Finset.mem_univ x1
    simp [hS] at this
    linarith
  obtain ⟨x, hxS, y, hyS, hTxy⟩ := hirr S hSne hSu
  have hux : u x = 0 := by
    simp [hS] at hxS
    linarith [hu0 x]
  have huy : 0 < u y := by simpa [hS] using hyS
  have h1 : T x y * u y ≤ ∑ z, T x z * u z :=
    Finset.single_le_sum (f := fun z => T x z * u z) (fun z _ => mul_nonneg (hT x z) (hu0 z))
      (Finset.mem_univ y)
  have h2 : 0 < T x y * u y := mul_pos hTxy huy
  rw [heig x, hux, mul_zero] at h1
  linarith

/-- A pattern weighted-orthogonal to a positive one, and not zero, is positive somewhere and
negative somewhere. -/
theorem sign_change {a v ψ : X → ℝ} (ha : ∀ x, 0 < a x) (hv : ∀ x, 0 < v x)
    (horth : ∑ x, a x * v x * ψ x = 0) (hψ : ψ ≠ 0) :
    (∃ x, 0 < ψ x) ∧ ∃ x, ψ x < 0 := by
  have key : ∀ (φ : X → ℝ), φ ≠ 0 → ∑ x, a x * v x * φ x = 0 → ∃ x, 0 < φ x := by
    intro φ hφ hor
    by_contra hc
    push Not at hc
    have hnn : ∀ x ∈ Finset.univ, 0 ≤ -(a x * v x * φ x) := fun x _ => by
      have := mul_pos (ha x) (hv x); nlinarith [hc x]
    have hs : ∑ x, -(a x * v x * φ x) = 0 := by rw [Finset.sum_neg_distrib, hor, neg_zero]
    have hz := (Finset.sum_eq_zero_iff_of_nonneg hnn).mp hs
    apply hφ; funext x
    have := hz x (Finset.mem_univ x)
    have hav := mul_pos (ha x) (hv x)
    have : a x * v x * φ x = 0 := by linarith
    rcases mul_eq_zero.mp this with h | h
    · exact absurd h hav.ne'
    · exact h
  refine ⟨key ψ hψ horth, ?_⟩
  obtain ⟨x, hx⟩ := key (fun x => -ψ x) (fun h => hψ (funext fun x => by
    have := congrFun h x; simp at this; exact this)) (by
      rw [show ∑ x, a x * v x * -ψ x = -∑ x, a x * v x * ψ x by
        rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun x _ => by ring, horth,
        neg_zero])
  exact ⟨x, by linarith⟩

/-- **Statement 1, a gap.** A non-negative round trip `T` on finitely many places, connected,
symmetric against positive weights `a` (`T x y · a x = T y x · a y`), with a positive pattern
`T v = λ v`, `λ > 0`: there is `λ₂ < λ` such that `⟨u, T u⟩_a ≤ λ₂ ⟨u, u⟩_a` for every `u` with
`⟨u, v⟩_a = 0`. -/
theorem gap_exists (T : X → X → ℝ) (hT : ∀ x y, 0 ≤ T x y) (hirr : SurfaceLoop.Irreducible T)
    (a : X → ℝ) (ha : ∀ x, 0 < a x) (hsym : ∀ x y, T x y * a x = T y x * a y) (v : X → ℝ)
    (hv : ∀ x, 0 < v x) (lam : ℝ) (hl : 0 < lam) (heig : ∀ x, ∑ y, T x y * v y = lam * v x) :
    ∃ lam2, lam2 < lam ∧ ∀ u, wip a u v = 0 → wip a u (tm T u) ≤ lam2 * wip a u u := by
  rcases isEmpty_or_nonempty X with hX | hX
  · exact ⟨lam - 1, by linarith, fun u _ => by simp [wip, tm]⟩
  have hB := rayleigh T hT a ha hsym v hv lam heig
  set Nv := ∑ x, a x * v x ^ 2 with hNv
  have hNv0 : 0 < Nv := by
    obtain ⟨x0⟩ := hX
    have h1 : a x0 * v x0 ^ 2 ≤ Nv := Finset.single_le_sum (f := fun x => a x * v x ^ 2)
      (fun x _ => mul_nonneg (ha x).le (sq_nonneg _)) (Finset.mem_univ x0)
    have : 0 < a x0 * v x0 ^ 2 := mul_pos (ha x0) (pow_pos (hv x0) 2)
    linarith
  set c := lam / Nv with hc
  have hcN : c * Nv = lam := by rw [hc]; field_simp
  set G : X → X → ℝ := fun x y => symF T a x y - c * (a x * v x) * (a y * v y) with hG
  have hsF : ∀ x y, symF T a x y = symF T a y x := fun x y => by
    unfold symF; linarith [hsym x y, mul_comm (a x) (T x y), mul_comm (a y) (T y x)]
  have hGs : ∀ x y, G x y = G y x := fun x y => by simp only [hG]; rw [hsF x y]; ring
  obtain ⟨μ', ψ, hψ, heigψ, hB'⟩ := exists_top hGs ha
  -- the deflated form agrees with the round trip off the leading pattern
  have hquad : ∀ u, quad G u = quad (symF T a) u - c * (∑ x, a x * v x * u x) ^ 2 := by
    intro u
    unfold quad
    have e : ∀ x y, u x * G x y * u y =
        u x * symF T a x y * u y - c * ((a x * v x * u x) * (a y * v y * u y)) := fun x y => by
      show u x * (symF T a x y - c * (a x * v x) * (a y * v y)) * u y = _; ring
    rw [sq, Finset.sum_mul_sum, Finset.mul_sum]
    simp_rw [e, Finset.sum_sub_distrib, Finset.mul_sum]
  refine ⟨μ', ?_, fun u hu => ?_⟩
  swap
  · have h1 := hB' u
    have hu' : ∑ x, a x * v x * u x = 0 := by
      rw [← hu]; unfold wip; exact Finset.sum_congr rfl fun x _ => by ring
    rw [hquad, hu', quad_symF] at h1
    rw [wip_self]; simpa using h1
  by_contra hge
  push Not at hge
  have hμ : 0 < μ' := lt_of_lt_of_le hl hge
  -- the deflated form kills `v`
  have hGv : ∀ y, ∑ x, G y x * v x = 0 := by
    intro y
    simp only [hG, symF, sub_mul, Finset.sum_sub_distrib]
    rw [show ∑ x, a y * T y x * v x = a y * ∑ x, T y x * v x by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun x _ => by ring, heig y]
    rw [show ∑ x, c * (a y * v y) * (a x * v x) * v x = c * (a y * v y) * Nv by
      rw [hNv, Finset.mul_sum]; exact Finset.sum_congr rfl fun x _ => by ring]
    rw [show c * (a y * v y) * Nv = (c * Nv) * (a y * v y) by ring, hcN]
    ring
  -- so `ψ` is orthogonal to `v`
  have horth : ∑ x, a x * v x * ψ x = 0 := by
    have h1 : ∑ x, v x * ∑ y, G x y * ψ y = 0 := by
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      have : ∀ y, ∑ x, v x * (G x y * ψ y) = ψ y * ∑ x, G y x * v x := fun y => by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun x _ => by rw [hGs x y]; ring
      simp_rw [this, hGv, mul_zero, Finset.sum_const_zero]
    have h2 : ∑ x, v x * ∑ y, G x y * ψ y = μ' * ∑ x, a x * v x * ψ x := by
      simp_rw [heigψ, Finset.mul_sum]
      exact Finset.sum_congr rfl fun x _ => by ring
    rw [h2] at h1
    rcases mul_eq_zero.mp h1 with h | h
    · exact absurd h hμ.ne'
    · exact h
  -- hence `ψ` is a characteristic vector of the round trip with value `μ'`
  have heigT : ∀ x, ∑ y, symF T a x y * ψ y = μ' * a x * ψ x := by
    intro x
    have := heigψ x
    simp only [hG, sub_mul, Finset.sum_sub_distrib] at this
    rw [show ∑ y, c * (a x * v x) * (a y * v y) * ψ y = c * (a x * v x) * ∑ y, a y * v y * ψ y by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun y _ => by ring, horth] at this
    linarith
  have hNψ : 0 < ∑ x, a x * ψ x ^ 2 := by
    obtain ⟨x0, hx0⟩ : ∃ x0, ψ x0 ≠ 0 := by
      by_contra h; push Not at h; exact hψ (funext h)
    have h1 : a x0 * ψ x0 ^ 2 ≤ ∑ x, a x * ψ x ^ 2 := Finset.single_le_sum
      (f := fun x => a x * ψ x ^ 2) (fun x _ => mul_nonneg (ha x).le (sq_nonneg _))
      (Finset.mem_univ x0)
    have : 0 < a x0 * ψ x0 ^ 2 := mul_pos (ha x0) (by positivity)
    linarith
  have hqψ : quad (symF T a) ψ = μ' * ∑ x, a x * ψ x ^ 2 := by
    unfold quad; rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [show ∑ y, ψ x * symF T a x y * ψ y = ψ x * ∑ y, symF T a x y * ψ y by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun y _ => by ring, heigT x]
    ring
  have hμeq : μ' = lam := by
    have := hB ψ; rw [hqψ] at this
    have : μ' ≤ lam := le_of_mul_le_mul_right this hNψ
    linarith
  rw [hμeq] at heigT hqψ
  -- `|ψ|` attains the bound too, so it is a characteristic vector
  set u : X → ℝ := fun x => |ψ x| with hu
  have hqu : quad (symF T a) u = lam * ∑ x, a x * u x ^ 2 := by
    apply le_antisymm (hB u)
    have hN : ∑ x, a x * u x ^ 2 = ∑ x, a x * ψ x ^ 2 :=
      Finset.sum_congr rfl fun x _ => by simp only [hu, sq_abs]
    rw [hN, ← hqψ]
    unfold quad
    refine Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => ?_
    have hF : 0 ≤ symF T a x y := mul_nonneg (ha x).le (hT x y)
    have : ψ x * ψ y ≤ |ψ x| * |ψ y| := by rw [← abs_mul]; exact le_abs_self _
    simp only [hu]
    nlinarith
  have heigu := eigen_of_attain hsF a lam hB u hqu
  -- divide out the weights
  have hdiv : ∀ (φ : X → ℝ), (∀ x, ∑ y, symF T a x y * φ y = lam * a x * φ x) →
      ∀ x, ∑ y, T x y * φ y = lam * φ x := by
    intro φ h x
    have := h x
    simp only [symF] at this
    rw [show ∑ y, a x * T x y * φ y = a x * ∑ y, T x y * φ y by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun y _ => by ring] at this
    have hax := (ha x).ne'
    have : a x * (∑ y, T x y * φ y - lam * φ x) = 0 := by linarith
    rcases mul_eq_zero.mp this with h | h
    · exact absurd h hax
    · linarith
  have h1 := hdiv u heigu
  have h2 := hdiv ψ heigT
  obtain ⟨⟨xp, hxp⟩, ⟨xn, hxn⟩⟩ := sign_change ha hv horth hψ
  have hf := eig_nonneg_pos T hT hirr (fun x => u x + ψ x)
    (fun x => by simp only [hu]; linarith [neg_abs_le (ψ x)])
    ⟨xp, by simp only [hu]; rw [abs_of_pos hxp]; linarith⟩ lam (fun x => by
      rw [show ∑ y, T x y * (u y + ψ y) = ∑ y, T x y * u y + ∑ y, T x y * ψ y by
        rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun y _ => by ring, h1 x, h2 x]
      ring) xn
  simp only [hu] at hf
  rw [abs_of_neg hxn] at hf
  linarith

/-! ## 2. Abstract: shape, with a rate -/

/-- ADDED candidate encoding, adopts nothing. How much of `e` lies along `v` (weighted). -/
def coef (a e v : X → ℝ) : ℝ := wip a e v / wip a v v

/-- ADDED candidate encoding, adopts nothing. The rest of `e`: `e − coef·v`, weighted-orthogonal
to `v`. -/
def perp (a e v : X → ℝ) (x : X) : ℝ := e x - coef a e v * v x

theorem perp_orth {a e v : X → ℝ} (hvv : wip a v v ≠ 0) : wip a (perp a e v) v = 0 := by
  have h : wip a (perp a e v) v = wip a e v - coef a e v * wip a v v := by
    unfold wip perp
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun x _ => by ring
  rw [h]; unfold coef; field_simp; ring

theorem wip_expand (a v w : X → ℝ) (c : ℝ) :
    wip a (fun x => c * v x + w x) (fun x => c * v x + w x) =
      c ^ 2 * wip a v v + 2 * c * wip a w v + wip a w w := by
  simp only [wip, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun x _ => by ring

theorem perp_decomp (a e v : X → ℝ) (x : X) : e x = coef a e v * v x + perp a e v x := by
  unfold perp; ring

/-- Pythagoras for the split `e = coef·v + perp`. -/
theorem pyth {a e v : X → ℝ} (hvv : wip a v v ≠ 0) :
    wip a e e = coef a e v ^ 2 * wip a v v + wip a (perp a e v) (perp a e v) := by
  have : wip a e e = wip a (fun x => coef a e v * v x + perp a e v x)
      (fun x => coef a e v * v x + perp a e v x) := by
    unfold wip; exact Finset.sum_congr rfl fun x _ => by
      show a x * e x * e x = a x * (coef a e v * v x + perp a e v x) *
        (coef a e v * v x + perp a e v x)
      rw [← perp_decomp]
  rw [this, wip_expand, perp_orth hvv]; ring

/-- **Place by place.** The weighted square norm bounds each place: `a_x (e_x − coef·v_x)² ≤
‖perp‖²`, so `(e_x/v_x − coef)² ≤ ‖perp‖² / (a_x v_x²)` (a constant that depends on the lattice). -/
theorem perp_pointwise {a e v : X → ℝ} (ha : ∀ x, 0 ≤ a x) (x : X) :
    a x * v x ^ 2 * (e x / v x - coef a e v) ^ 2 ≤ wip a (perp a e v) (perp a e v) ∧
      a x * perp a e v x ^ 2 ≤ wip a (perp a e v) (perp a e v) := by
  have h : a x * perp a e v x ^ 2 ≤ wip a (perp a e v) (perp a e v) := by
    rw [wip_self]
    exact Finset.single_le_sum (f := fun x => a x * perp a e v x ^ 2)
      (fun x _ => mul_nonneg (ha x) (sq_nonneg _)) (Finset.mem_univ x)
  refine ⟨?_, h⟩
  rcases eq_or_ne (v x) 0 with hv | hv
  · rw [hv]; simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
      zero_mul]
    exact wip_self_nonneg ha _
  · refine le_of_eq_of_le ?_ h
    unfold perp; field_simp

/-- **Statement 2, the core.** `T v = λ v`; every pattern weighted-orthogonal to `v` is returned
at most `λ₂`-fold; `γ ≥ 0` with `γ λ₂ < 1`. If a pattern `e` is returned, scaled by `γ`, to
within `ρ` of itself place by place (`|γ (T e)_x − e_x| ≤ ρ |e_x|`), then its part off `v`
satisfies `(1 − γ λ₂)² ‖perp‖² ≤ ρ² ‖e‖²` (weighted square norms). -/
theorem shape_core (T : X → X → ℝ) (a : X → ℝ) (ha : ∀ x, 0 < a x) (v : X → ℝ) (lam : ℝ)
    (heig : ∀ x, ∑ y, T x y * v y = lam * v x) (hvv : 0 < wip a v v) (lam2 : ℝ)
    (hgap : ∀ u, wip a u v = 0 → wip a u (tm T u) ≤ lam2 * wip a u u) {γ : ℝ} (hγ : 0 ≤ γ)
    (hκ : 0 < 1 - γ * lam2) (ρ : ℝ) (e : X → ℝ) (hR : ∀ x, |γ * tm T e x - e x| ≤ ρ * |e x|) :
    wip a (perp a e v) v = 0 ∧
      wip a e e = coef a e v ^ 2 * wip a v v + wip a (perp a e v) (perp a e v) ∧
      (1 - γ * lam2) ^ 2 * wip a (perp a e v) (perp a e v) ≤ ρ ^ 2 * wip a e e := by
  have hwv : wip a (perp a e v) v = 0 := perp_orth hvv.ne'
  refine ⟨hwv, pyth hvv.ne', ?_⟩
  set w := perp a e v with hw
  set α := coef a e v with hα
  have he : ∀ x, e x = α * v x + w x := fun x => perp_decomp a e v x
  have htm : ∀ x, tm T e x = α * lam * v x + tm T w x := by
    intro x
    unfold tm
    rw [show ∑ y, T x y * e y = ∑ y, (α * (T x y * v y) + T x y * w y) from
      Finset.sum_congr rfl fun y _ => by rw [he y]; ring, Finset.sum_add_distrib, ← Finset.mul_sum,
      heig x]
    ring
  set R : X → ℝ := fun x => γ * tm T e x - e x with hRdef
  have hQ : wip a w R = γ * wip a w (tm T w) - wip a w w := by
    have hwv' : ∑ x, a x * w x * v x = 0 := hwv
    have : ∀ x, a x * w x * R x = γ * (a x * w x * tm T w x) - a x * w x * w x +
        (γ * α * lam - α) * (a x * w x * v x) := by
      intro x; simp only [hRdef]; rw [htm x, he x]; ring
    unfold wip
    rw [Finset.sum_congr rfl fun x _ => this x, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.mul_sum, ← Finset.mul_sum, hwv']
    ring
  have hg := hgap w hwv
  have hww : 0 ≤ wip a w w := wip_self_nonneg (fun x => (ha x).le) w
  have hee : 0 ≤ wip a e e := wip_self_nonneg (fun x => (ha x).le) e
  set κ := 1 - γ * lam2 with hκdef
  have h1 : κ * wip a w w ≤ -wip a w R := by
    rw [hQ]
    have := mul_le_mul_of_nonneg_left hg hγ
    nlinarith
  have h0 : 0 ≤ κ * wip a w w := mul_nonneg hκ.le hww
  have hcs := wcs (fun x => (ha x).le) w R
  have hRR : wip a R R ≤ ρ ^ 2 * wip a e e := by
    rw [wip_self, wip_self, Finset.mul_sum]
    refine Finset.sum_le_sum fun x _ => ?_
    have h := pow_le_pow_left₀ (abs_nonneg _) (hR x) 2
    rw [sq_abs, mul_pow, sq_abs] at h
    have := (ha x).le
    simp only [hRdef]
    nlinarith
  have h2 : (κ * wip a w w) ^ 2 ≤ wip a w R ^ 2 := by
    have := pow_le_pow_left₀ h0 h1 2
    rwa [neg_sq] at this
  have h3 : (κ * wip a w w) ^ 2 ≤ wip a w w * (ρ ^ 2 * wip a e e) :=
    h2.trans (hcs.trans (mul_le_mul_of_nonneg_left hRR hww))
  rcases hww.lt_or_eq with hp | hz
  · have : wip a w w * (κ ^ 2 * wip a w w) ≤ wip a w w * (ρ ^ 2 * wip a e e) := by
      nlinarith
    exact le_of_mul_le_mul_left this hp
  · rw [← hz]; simp only [mul_zero]; positivity

variable {g : ℝ → ℝ} {γ : ℝ}

/-- **Statement 2 for a response.** For a lit state `e` (positive, `e = g(T e)` place by place)
and a number `r̄ < γ` such that `g(y)/y ≥ γ − r̄` at every value `y = (T e)_x` the state returns:
`(1 − γλ₂)² ‖perp‖² ≤ (r̄/(γ − r̄))² ‖e‖²`. -/
theorem shape_of_bend (T : X → X → ℝ) (a : X → ℝ) (ha : ∀ x, 0 < a x) (v : X → ℝ) (lam : ℝ)
    (heig : ∀ x, ∑ y, T x y * v y = lam * v x) (hvv : 0 < wip a v v) (lam2 : ℝ)
    (hgap : ∀ u, wip a u v = 0 → wip a u (tm T u) ≤ lam2 * wip a u u) (hg : Response g γ)
    (hκ : 0 < 1 - γ * lam2) (rb : ℝ) (hrb : rb < γ) (e : X → ℝ) (he : ∀ x, 0 < e x)
    (hfix : loopMap T 0 g e = e) (hbend : ∀ x, γ - rb ≤ g (tm T e x) / tm T e x) :
    wip a (perp a e v) v = 0 ∧
      wip a e e = coef a e v ^ 2 * wip a v v + wip a (perp a e v) (perp a e v) ∧
      (1 - γ * lam2) ^ 2 * wip a (perp a e v) (perp a e v) ≤ (rb / (γ - rb)) ^ 2 * wip a e e := by
  refine shape_core T a ha v lam heig hvv lam2 hgap hg.slope_nonneg hκ _ e fun x => ?_
  have hex : e x = g (tm T e x) := by
    have := fixed_apply hfix x; simpa [tm] using this
  set y := tm T e x with hy
  have hy0 : 0 < y := by
    by_contra hc; push Not at hc
    have : g y ≤ g 0 := hg.mono hc
    rw [hg.zero, ← hex] at this
    linarith [he x]
  have hgr : 0 < γ - rb := by linarith
  have hb := hbend x
  rw [← hy, le_div_iff₀ hy0] at hb
  have hle := hg.le_slope hy0.le
  have hrb0 : 0 ≤ rb := by nlinarith
  rw [abs_of_pos (he x), hex, abs_of_nonneg (by linarith)]
  rw [div_mul_eq_mul_div, le_div_iff₀ hgr]
  nlinarith [mul_nonneg hrb0 hy0.le]

/-- Lit states are positive at their returns. -/
theorem tm_pos (T : X → X → ℝ) (hg : Response g γ) (e : X → ℝ) (he : ∀ x, 0 < e x)
    (hfix : loopMap T 0 g e = e) (x : X) : 0 < tm T e x := by
  have hex : e x = g (tm T e x) := by
    have := fixed_apply hfix x; simpa [tm] using this
  by_contra hc; push Not at hc
  have : g (tm T e x) ≤ g 0 := hg.mono hc
  rw [hg.zero, ← hex] at this
  linarith [he x]

/-- **Statement 2, first-order bend, explicit.** With `ε = γλ − 1 > 0`, a response bending at
first order on `(0, δ)` (`γ − c₂ y ≤ g(y)/y ≤ γ − c₁ y`, `0 < c₁ ≤ c₂`), bounds
`vmin ≤ v ≤ vmax` of the positive pattern, `ε vmax/(c₁ λ vmin) < δ` and
`c₂ ε vmax < c₁ vmin γλ`: every lit state satisfies
`(1 − γλ₂)² ‖perp‖² ≤ (c₂ ε vmax / (c₁ vmin γλ − c₂ ε vmax))² ‖e‖²`. -/
theorem shape_order_one (T : X → X → ℝ) (hT : ∀ x y, 0 ≤ T x y) (a : X → ℝ) (ha : ∀ x, 0 < a x)
    (hg : Response g γ) (v : X → ℝ) (hv : ∀ x, 0 < v x) (lam : ℝ)
    (heig : ∀ x, ∑ y, T x y * v y = lam * v x) (hl : 0 < lam) (lam2 : ℝ)
    (hgap : ∀ u, wip a u v = 0 → wip a u (tm T u) ≤ lam2 * wip a u u)
    (hκ : 0 < 1 - γ * lam2) (c₁ c₂ δ : ℝ) (hc1 : 0 < c₁) (hc12 : c₁ ≤ c₂)
    (hbend : ∀ y, 0 < y → y < δ → γ - c₂ * y ≤ g y / y ∧ g y / y ≤ γ - c₁ * y)
    (vmin vmax : ℝ) (hvmin0 : 0 < vmin) (hvmin : ∀ x, vmin ≤ v x) (hvmax : ∀ x, v x ≤ vmax)
    (hε : 0 < γ * lam - 1) (hδ : (γ * lam - 1) * vmax / (c₁ * lam * vmin) < δ)
    (hclose : c₂ * (γ * lam - 1) * vmax < c₁ * vmin * (γ * lam))
    (e : X → ℝ) (he : ∀ x, 0 < e x) (hfix : loopMap T 0 g e = e) :
    wip a (perp a e v) v = 0 ∧
      wip a e e = coef a e v ^ 2 * wip a v v + wip a (perp a e v) (perp a e v) ∧
      (1 - γ * lam2) ^ 2 * wip a (perp a e v) (perp a e v) ≤
        (c₂ * (γ * lam - 1) * vmax / (c₁ * vmin * (γ * lam) - c₂ * (γ * lam - 1) * vmax)) ^ 2 *
          wip a e e := by
  rcases isEmpty_or_nonempty X with hX | ⟨⟨x0⟩⟩
  · simp [wip]
  have hvv0 : vmin ≤ vmax := (hvmin x0).trans (hvmax x0)
  have hvmax0 : 0 < vmax := lt_of_lt_of_le hvmin0 hvv0
  have hc2 : 0 < c₂ := lt_of_lt_of_le hc1 hc12
  set ε := γ * lam - 1 with hεdef
  set S := ε / (c₁ * lam ^ 2 * vmin) with hS
  set Y := ε * vmax / (c₁ * lam * vmin) with hY
  have hSY : lam * S * vmax = Y := by rw [hS, hY]; field_simp
  have hup := (ObeliskV1.TheoristCheck.T1.lit_order_one T hT hg v hv lam heig hl c₁ c₂ δ hc1 hc12
    hbend vmin vmax hvmin0 hvmin hvmax (ε / (c₂ * lam ^ 2 * vmax)) S (by positivity)
    (le_of_eq (by field_simp; rw [hεdef]; ring)) (le_of_eq (by rw [hS]; field_simp; rw [hεdef]))
    (by rw [hSY]; exact hδ)).2
    e he hfix
  have hvpos : 0 < wip a v v := by
    rw [wip_self]
    have h1 : a x0 * v x0 ^ 2 ≤ ∑ x, a x * v x ^ 2 := Finset.single_le_sum
      (f := fun x => a x * v x ^ 2) (fun x _ => mul_nonneg (ha x).le (sq_nonneg _))
      (Finset.mem_univ x0)
    have : 0 < a x0 * v x0 ^ 2 := mul_pos (ha x0) (pow_pos (hv x0) 2)
    linarith
  have hyY : ∀ x, tm T e x ≤ Y := by
    intro x
    have h1 : tm T e x ≤ ∑ y, T x y * (S * v y) := Finset.sum_le_sum fun y _ =>
      mul_le_mul_of_nonneg_left (hup y).2 (hT x y)
    have h2 : ∑ y, T x y * (S * v y) = S * (lam * v x) := by
      rw [← heig x, Finset.mul_sum]; exact Finset.sum_congr rfl fun y _ => by ring
    have hS0 : 0 ≤ S := by positivity
    have h3 : S * (lam * v x) ≤ lam * S * vmax := by
      have := mul_le_mul_of_nonneg_left (hvmax x) (mul_nonneg hS0 hl.le); nlinarith
    linarith
  have hrb : c₂ * Y < γ := by
    rw [hY, mul_div_assoc', div_lt_iff₀ (by positivity)]
    nlinarith
  have hres := shape_of_bend T a ha v lam heig hvpos lam2 hgap hg hκ (c₂ * Y) hrb e he hfix
    (fun x => by
      have hy0 := tm_pos T hg e he hfix x
      have hb := (hbend _ hy0 (lt_of_le_of_lt (hyY x) hδ)).1
      have := mul_le_mul_of_nonneg_left (hyY x) hc2.le
      linarith)
  refine ⟨hres.1, hres.2.1, le_of_le_of_eq hres.2.2 ?_⟩
  congr 2
  have hden : 0 < c₁ * vmin * (γ * lam) - c₂ * ε * vmax := by linarith
  have hγ' : 0 < γ - c₂ * Y := by linarith
  rw [div_eq_div_iff hγ'.ne' hden.ne', hY]
  field_simp

/-- **Statement 3, second-order bend, explicit.** For a response flat to second order and bending
at third (`γ − c₂ y² ≤ g(y)/y ≤ γ − c₁ y²` on `(0, δ)`, `0 < c₁ ≤ c₂`), with `ε = γλ − 1 > 0`,
`ε vmax²/(c₁ λ vmin²) < δ²` and `c₂ ε vmax² < c₁ vmin² γλ`: every lit state satisfies
`(1 − γλ₂)² ‖perp‖² ≤ (c₂ ε vmax² / (c₁ vmin² γλ − c₂ ε vmax²))² ‖e‖²`. The rate is `ε`, not
`√ε`: the size of the lit state is of order `√ε`, but its distortion is of order `ε`. -/
theorem shape_order_two (T : X → X → ℝ) (hT : ∀ x y, 0 ≤ T x y) (a : X → ℝ) (ha : ∀ x, 0 < a x)
    (hg : Response g γ) (v : X → ℝ) (hv : ∀ x, 0 < v x) (lam : ℝ)
    (heig : ∀ x, ∑ y, T x y * v y = lam * v x) (hl : 0 < lam) (lam2 : ℝ)
    (hgap : ∀ u, wip a u v = 0 → wip a u (tm T u) ≤ lam2 * wip a u u)
    (hκ : 0 < 1 - γ * lam2) (c₁ c₂ δ : ℝ) (hc1 : 0 < c₁) (hc12 : c₁ ≤ c₂) (hδ0 : 0 < δ)
    (hbend : ∀ y, 0 < y → y < δ → γ - c₂ * y ^ 2 ≤ g y / y ∧ g y / y ≤ γ - c₁ * y ^ 2)
    (vmin vmax : ℝ) (hvmin0 : 0 < vmin) (hvmin : ∀ x, vmin ≤ v x) (hvmax : ∀ x, v x ≤ vmax)
    (hε : 0 < γ * lam - 1) (hδ : (γ * lam - 1) * vmax ^ 2 / (c₁ * lam * vmin ^ 2) < δ ^ 2)
    (hclose : c₂ * (γ * lam - 1) * vmax ^ 2 < c₁ * vmin ^ 2 * (γ * lam))
    (e : X → ℝ) (he : ∀ x, 0 < e x) (hfix : loopMap T 0 g e = e) :
    wip a (perp a e v) v = 0 ∧
      wip a e e = coef a e v ^ 2 * wip a v v + wip a (perp a e v) (perp a e v) ∧
      (1 - γ * lam2) ^ 2 * wip a (perp a e v) (perp a e v) ≤
        (c₂ * (γ * lam - 1) * vmax ^ 2 /
          (c₁ * vmin ^ 2 * (γ * lam) - c₂ * (γ * lam - 1) * vmax ^ 2)) ^ 2 * wip a e e := by
  rcases isEmpty_or_nonempty X with hX | ⟨⟨x0⟩⟩
  · simp [wip]
  have hvv0 : vmin ≤ vmax := (hvmin x0).trans (hvmax x0)
  have hvmax0 : 0 < vmax := lt_of_lt_of_le hvmin0 hvv0
  have hc2 : 0 < c₂ := lt_of_lt_of_le hc1 hc12
  set ε := γ * lam - 1 with hεdef
  set S := Real.sqrt (ε / (c₁ * lam ^ 3 * vmin ^ 2)) with hS
  set s := Real.sqrt (ε / (c₂ * lam ^ 3 * vmax ^ 2)) with hs
  have hS2 : S ^ 2 = ε / (c₁ * lam ^ 3 * vmin ^ 2) := Real.sq_sqrt (by positivity)
  have hs2 : s ^ 2 = ε / (c₂ * lam ^ 3 * vmax ^ 2) := Real.sq_sqrt (by positivity)
  have hS0 : 0 ≤ S := Real.sqrt_nonneg _
  set Y2 := ε * vmax ^ 2 / (c₁ * lam * vmin ^ 2) with hY2
  have hYY : (lam * S * vmax) ^ 2 = Y2 := by
    rw [mul_pow, mul_pow, hS2, hY2]; field_simp
  have hYδ : lam * S * vmax < δ := by
    by_contra hc; push Not at hc
    have h0 : 0 ≤ lam * S * vmax := by positivity
    have := pow_le_pow_left₀ hδ0.le hc 2
    rw [hYY] at this; linarith
  have hsS : s ≤ S := by
    rw [hs, hS]
    apply Real.sqrt_le_sqrt
    apply div_le_div_of_nonneg_left hε.le (by positivity)
    have h1 : vmin ^ 2 ≤ vmax ^ 2 := pow_le_pow_left₀ hvmin0.le hvv0 2
    have := mul_le_mul hc12 h1 (by positivity) hc2.le
    have hl3 : 0 < lam ^ 3 := by positivity
    nlinarith
  have hup := (ObeliskV1.TheoristCheck.T1.lit_order_two T hT hg v hv lam heig hl c₁ c₂ δ hc1 hbend
    vmin vmax hvmin0 hvmin hvmax s S (Real.sqrt_pos.mpr (by positivity)) hsS
    (le_of_eq (by rw [hs2]; field_simp; rw [hεdef]; ring))
    (le_of_eq (by rw [hS2]; field_simp; rw [hεdef])) hYδ).2 e he hfix
  have hvpos : 0 < wip a v v := by
    rw [wip_self]
    have h1 : a x0 * v x0 ^ 2 ≤ ∑ x, a x * v x ^ 2 := Finset.single_le_sum
      (f := fun x => a x * v x ^ 2) (fun x _ => mul_nonneg (ha x).le (sq_nonneg _))
      (Finset.mem_univ x0)
    have : 0 < a x0 * v x0 ^ 2 := mul_pos (ha x0) (pow_pos (hv x0) 2)
    linarith
  have hyY : ∀ x, tm T e x ≤ lam * S * vmax := by
    intro x
    have h1 : tm T e x ≤ ∑ y, T x y * (S * v y) := Finset.sum_le_sum fun y _ =>
      mul_le_mul_of_nonneg_left (hup y).2 (hT x y)
    have h2 : ∑ y, T x y * (S * v y) = S * (lam * v x) := by
      rw [← heig x, Finset.mul_sum]; exact Finset.sum_congr rfl fun y _ => by ring
    have h3 : S * (lam * v x) ≤ lam * S * vmax := by
      have := mul_le_mul_of_nonneg_left (hvmax x) (mul_nonneg hS0 hl.le); nlinarith
    linarith
  have hrb : c₂ * Y2 < γ := by
    rw [hY2, mul_div_assoc', div_lt_iff₀ (by positivity)]
    nlinarith
  have hres := shape_of_bend T a ha v lam heig hvpos lam2 hgap hg hκ (c₂ * Y2) hrb e he hfix
    (fun x => by
      have hy0 := tm_pos T hg e he hfix x
      have hb := (hbend _ hy0 (lt_of_le_of_lt (hyY x) hYδ)).1
      have hsq : tm T e x ^ 2 ≤ Y2 := by
        rw [← hYY]; exact pow_le_pow_left₀ hy0.le (hyY x) 2
      have := mul_le_mul_of_nonneg_left hsq hc2.le
      linarith)
  refine ⟨hres.1, hres.2.1, le_of_le_of_eq hres.2.2 ?_⟩
  congr 2
  have hden : 0 < c₁ * vmin ^ 2 * (γ * lam) - c₂ * ε * vmax ^ 2 := by linarith
  have hγ' : 0 < γ - c₂ * Y2 := by linarith
  rw [div_eq_div_iff hγ'.ne' hden.ne', hY2]
  field_simp

/-! ## 3. The cone: flat slice and round the axis -/

variable {n : ℕ}

/-- ADDED candidate encoding, adopts nothing. The place pattern built from a surface pattern `ψ`:
`v(x) = p ψ(down cell) + (1 − p) ψ(across cell)`. -/
def pat (p : ℝ) (ψ : Fin n → ℝ) (x : ConeSwitch.Place n) : ℝ := ∑ s, coneK p x s * ψ s

/-- ADDED candidate encoding, adopts nothing. C-057's leading surface pattern in the flat slice,
`1/(μ − m(ρ_k))`. -/
def conePsi (n : ℕ) (p μ : ℝ) (k : Fin n) : ℝ := 1 / (μ - mLine p (mid n k))

/-- **The flat slice is symmetric against place area.** -/
theorem cone_symm (p σ : ℝ) (x y : ConeSwitch.Place n) :
    placeT (coneK (n := n) p) coneA (1 / n) σ x y * coneA x =
      placeT (coneK (n := n) p) coneA (1 / n) σ y x * coneA y := by
  unfold placeT; rw [loopM_symm _ _ _ x y]; ring

/-- **Round the axis is symmetric against place volume.** -/
theorem axis_symm (p σ : ℝ) (x y : ConeSwitch.Place n) :
    axisT n p σ x y * volP x = axisT n p σ y x * volP y := by
  unfold axisT; rw [loopM_symm _ _ _ x y]; ring

/-- **Statement 4, flat slice: the gap.** For `0 < p < 1`, `σ > 0`: with `μ` C-057's largest value
and its positive pattern, the place pattern `v` is positive with `T v = σμ v`, and there is
`λ₂ < σμ` bounding the round trip on patterns orthogonal to `v` (weighted by place area). -/
theorem cone_gap (hn : 0 < n) {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) {σ : ℝ} (hσ : 0 < σ) :
    ∃ μ lam2, (∀ μ' u, HasEigen (latA n p) μ' u → μ' ≤ μ) ∧ HasEigen (latA n p) μ (conePsi n p μ) ∧
      (∀ k, mLine p (mid n k) + p * (1 - p) / n ≤ μ) ∧ 0 < μ ∧
      (∀ x, 0 < pat p (conePsi n p μ) x) ∧
      (∀ x, ∑ y, placeT (coneK (n := n) p) coneA (1 / n) σ x y * pat p (conePsi n p μ) y =
        σ * μ * pat p (conePsi n p μ) x) ∧
      lam2 < σ * μ ∧
      ∀ u, wip coneA u (pat p (conePsi n p μ)) = 0 →
        wip coneA u (tm (placeT (coneK (n := n) p) coneA (1 / n) σ) u) ≤ lam2 * wip coneA u u := by
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  obtain ⟨μ, hlo, -, -, heig, hψ, -, htop⟩ := lattice_top hn hp0 hp1
  have hμ : 0 < μ := by
    have := hlo ⟨0, hn⟩
    have := mLine_nonneg (p := p) (mid_mem hn ⟨0, hn⟩).1.le (mid_mem hn ⟨0, hn⟩).2.le
    have : 0 < p * (1 - p) / n := by have : 0 < 1 - p := by linarith
                                     positivity
    linarith
  have hT : ∀ x y, 0 ≤ placeT (coneK (n := n) p) coneA (1 / n) σ x y := fun x y =>
    mul_nonneg (loopM_nonneg _ (fun z k => by unfold coneK; exact castK_nonneg hp0.le hp1.le z.1 k) _ _
      (fun _ => by positivity) (fun _ => hσ.le) x y) (coneA_pos y).le
  have hpe := place_eig (coneK (n := n) p) coneA (fun _ => (1:ℝ) / n) σ μ _ (cone_heig heig)
  have hv := coneK_pos_of hp0.le hp1.le hψ
  obtain ⟨lam2, hl2, hgap⟩ := gap_exists _ hT (cone_irreducible hn hp0 hp1 hσ) coneA coneA_pos
    (cone_symm p σ) _ hv (σ * μ) (by positivity) hpe
  exact ⟨μ, lam2, htop, heig, hlo, hμ, hv, hpe, hl2, hgap⟩

/-- **Statement 4, flat slice: the shape near the switch** (first-order bend). Every lit state of
the flat slice, close enough to the switch in the explicit sense of `shape_order_one`, satisfies
`(1 − γλ₂)² ‖perp‖² ≤ (c₂ ε vmax / (c₁ vmin (1 + ε) − c₂ ε vmax))² ‖e‖²`, `ε = γσμ − 1`, norms
weighted by place area (for instance `vmin = 1/μ`, `vmax = n/(p(1 − p))`, `cone_v_bounds`). -/
theorem cone_shape (hn : 0 < n) {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) {σ : ℝ} (hσ : 0 < σ)
    {g : ℝ → ℝ} {γ : ℝ} (hg : Response g γ) :
    ∃ μ lam2, (∀ μ' u, HasEigen (latA n p) μ' u → μ' ≤ μ) ∧ HasEigen (latA n p) μ (conePsi n p μ) ∧
      lam2 < σ * μ ∧
      (∀ u, wip coneA u (pat p (conePsi n p μ)) = 0 →
        wip coneA u (tm (placeT (coneK (n := n) p) coneA (1 / n) σ) u) ≤ lam2 * wip coneA u u) ∧
      ∀ (c₁ c₂ δ : ℝ), 0 < c₁ → c₁ ≤ c₂ →
        (∀ y, 0 < y → y < δ → γ - c₂ * y ≤ g y / y ∧ g y / y ≤ γ - c₁ * y) →
        ∀ (vmin vmax : ℝ), 0 < vmin → (∀ x, vmin ≤ pat p (conePsi n p μ) x) →
        (∀ x, pat p (conePsi n p μ) x ≤ vmax) → 0 < γ * (σ * μ) - 1 →
        (γ * (σ * μ) - 1) * vmax / (c₁ * (σ * μ) * vmin) < δ →
        c₂ * (γ * (σ * μ) - 1) * vmax < c₁ * vmin * (γ * (σ * μ)) → 0 < 1 - γ * lam2 →
        ∀ e : ConeSwitch.Place n → ℝ, (∀ x, 0 < e x) →
          loopMap (placeT (coneK (n := n) p) coneA (1 / n) σ) 0 g e = e →
          (1 - γ * lam2) ^ 2 * wip coneA (perp coneA e (pat p (conePsi n p μ)))
              (perp coneA e (pat p (conePsi n p μ))) ≤
            (c₂ * (γ * (σ * μ) - 1) * vmax /
              (c₁ * vmin * (γ * (σ * μ)) - c₂ * (γ * (σ * μ) - 1) * vmax)) ^ 2 * wip coneA e e := by
  obtain ⟨μ, lam2, htop, heig, -, hμ, hv, hpe, hl2, hgap⟩ := cone_gap hn hp0 hp1 hσ
  have hT : ∀ x y, 0 ≤ placeT (coneK (n := n) p) coneA (1 / n) σ x y := fun x y =>
    mul_nonneg (loopM_nonneg _ (fun z k => by unfold coneK; exact castK_nonneg hp0.le hp1.le z.1 k) _ _
      (fun _ => by have : (0:ℝ) < n := by exact_mod_cast hn
                   positivity) (fun _ => hσ.le) x y) (coneA_pos y).le
  refine ⟨μ, lam2, htop, heig, hl2, hgap, fun c₁ c₂ δ hc1 hc12 hbend vmin vmax hv0 hvmin hvmax hε
    hδ hclose hκ e he hfix => ?_⟩
  exact (shape_order_one _ hT coneA coneA_pos hg _ hv (σ * μ) hpe (by positivity) lam2 hgap hκ
    c₁ c₂ δ hc1 hc12 hbend vmin vmax hv0 hvmin hvmax hε hδ hclose e he hfix).2.2

/-- **Statement 4, round the axis: the gap.** For `0 < p < 1`, `σ > 0`: with `μ` the largest value
of `latA3` and its positive pattern `ψ`, the place pattern `v` is positive with `T v = σμ v`, and
there is `λ₂ < σμ` bounding the round trip on patterns orthogonal to `v` (weighted by place
volume). -/
theorem axis_gap (hn : 0 < n) {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) {σ : ℝ} (hσ : 0 < σ) :
    ∃ μ ψ lam2, HasEigen (latA3 n p) μ ψ ∧ (∀ μ' ψ', HasEigen (latA3 n p) μ' ψ' → μ' ≤ μ) ∧
      IsAreaBound (gram3 n p) (area n) μ ∧ 0 < μ ∧ (∀ k, 0 < ψ k) ∧
      (∀ k, ∑ l, gram3 n p k l * ψ l = μ * area n k * ψ k) ∧
      (∀ x, 0 < pat p ψ x) ∧
      (∀ x, ∑ y, axisT n p σ x y * pat p ψ y = σ * μ * pat p ψ x) ∧
      lam2 < σ * μ ∧
      ∀ u, wip volP u (pat p ψ) = 0 → wip volP u (tm (axisT n p σ) u) ≤ lam2 * wip volP u u := by
  obtain ⟨μ, ψ, hE, htop, hB, hμ, hpos, heig⟩ := axis_top_pos hn hp0 hp1
  have hpe := place_eig (coneK (n := n) p) volP (wA n) σ μ ψ (axis_heig heig)
  have hv := coneK_pos_of hp0.le hp1.le hpos
  obtain ⟨lam2, hl2, hgap⟩ := gap_exists _ (axisT_nonneg hp0.le hp1.le hσ.le)
    (axis_irreducible hn hp0 hp1 hσ) volP volP_pos (axis_symm p σ) _ hv (σ * μ) (by positivity)
    hpe
  exact ⟨μ, ψ, lam2, hE, htop, hB, hμ, hpos, heig, hv, hpe, hl2, hgap⟩

/-- **Statement 4, round the axis: the shape near the switch** (first-order bend). -/
theorem axis_shape (hn : 0 < n) {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) {σ : ℝ} (hσ : 0 < σ)
    {g : ℝ → ℝ} {γ : ℝ} (hg : Response g γ) :
    ∃ μ ψ lam2, HasEigen (latA3 n p) μ ψ ∧ (∀ μ' ψ', HasEigen (latA3 n p) μ' ψ' → μ' ≤ μ) ∧
      (∀ k, 0 < ψ k) ∧ lam2 < σ * μ ∧
      (∀ u, wip volP u (pat p ψ) = 0 → wip volP u (tm (axisT n p σ) u) ≤ lam2 * wip volP u u) ∧
      ∀ (c₁ c₂ δ : ℝ), 0 < c₁ → c₁ ≤ c₂ →
        (∀ y, 0 < y → y < δ → γ - c₂ * y ≤ g y / y ∧ g y / y ≤ γ - c₁ * y) →
        ∀ (vmin vmax : ℝ), 0 < vmin → (∀ x, vmin ≤ pat p ψ x) → (∀ x, pat p ψ x ≤ vmax) →
        0 < γ * (σ * μ) - 1 → (γ * (σ * μ) - 1) * vmax / (c₁ * (σ * μ) * vmin) < δ →
        c₂ * (γ * (σ * μ) - 1) * vmax < c₁ * vmin * (γ * (σ * μ)) → 0 < 1 - γ * lam2 →
        ∀ e : ConeSwitch.Place n → ℝ, (∀ x, 0 < e x) → loopMap (axisT n p σ) 0 g e = e →
          (1 - γ * lam2) ^ 2 * wip volP (perp volP e (pat p ψ)) (perp volP e (pat p ψ)) ≤
            (c₂ * (γ * (σ * μ) - 1) * vmax /
              (c₁ * vmin * (γ * (σ * μ)) - c₂ * (γ * (σ * μ) - 1) * vmax)) ^ 2 * wip volP e e := by
  obtain ⟨μ, ψ, lam2, hE, htop, -, hμ, hpos, -, hv, hpe, hl2, hgap⟩ := axis_gap hn hp0 hp1 hσ
  refine ⟨μ, ψ, lam2, hE, htop, hpos, hl2, hgap, fun c₁ c₂ δ hc1 hc12 hbend vmin vmax hv0 hvmin
    hvmax hε hδ hclose hκ e he hfix => ?_⟩
  exact (shape_order_one _ (axisT_nonneg hp0.le hp1.le hσ.le) volP volP_pos hg _ hv (σ * μ) hpe
    (by positivity) lam2 hgap hκ c₁ c₂ δ hc1 hc12 hbend vmin vmax hv0 hvmin hvmax hε hδ hclose e he
    hfix).2.2

/-! ## 4. Round the axis: the off-A share tends to the leading pattern's -/

/-- Two surface patterns close in weighted square (`‖ω‖² ≤ η² ‖χ‖²`, `0 < η < 1`): the share of
`χ + ω` on any set of cells is within an explicit `O(η)` of `χ`'s, on both sides. -/
theorem share_close {S : Type*} [Fintype S] (s : S → ℝ) (hs : ∀ k, 0 ≤ s k) (U : Finset S)
    (χ ω : S → ℝ) {η : ℝ} (hη0 : 0 < η) (hη1 : η < 1) (hχ : 0 < ∑ k, s k * χ k ^ 2)
    (hω : ∑ k, s k * ω k ^ 2 ≤ η ^ 2 * ∑ k, s k * χ k ^ 2) :
    (1 - η) * ((∑ k ∈ U, s k * χ k ^ 2) / (∑ k, s k * χ k ^ 2) - η) / (1 + η) ^ 2 ≤
        (∑ k ∈ U, s k * (χ k + ω k) ^ 2) / (∑ k, s k * (χ k + ω k) ^ 2) ∧
      (∑ k ∈ U, s k * (χ k + ω k) ^ 2) / (∑ k, s k * (χ k + ω k) ^ 2) ≤
        (1 + η) * ((∑ k ∈ U, s k * χ k ^ 2) / (∑ k, s k * χ k ^ 2) + η) / (1 - η) ^ 2 := by
  have hup : ∀ F : Finset S, η * ∑ k ∈ F, s k * (χ k + ω k) ^ 2 ≤
      η * (1 + η) * ∑ k ∈ F, s k * χ k ^ 2 + (1 + η) * ∑ k ∈ F, s k * ω k ^ 2 := by
    intro F
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun k _ => ?_
    have := hs k
    nlinarith [mul_nonneg (hs k) (sq_nonneg (η * χ k - ω k))]
  have hlo : ∀ F : Finset S, η * (1 - η) * ∑ k ∈ F, s k * χ k ^ 2 -
      (1 - η) * ∑ k ∈ F, s k * ω k ^ 2 ≤ η * ∑ k ∈ F, s k * (χ k + ω k) ^ 2 := by
    intro F
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun k _ => ?_
    have := hs k
    nlinarith [mul_nonneg (hs k) (sq_nonneg (η * χ k + ω k))]
  set A := ∑ k ∈ U, s k * χ k ^ 2
  set B := ∑ k, s k * χ k ^ 2
  set a' := ∑ k ∈ U, s k * (χ k + ω k) ^ 2
  set b' := ∑ k, s k * (χ k + ω k) ^ 2
  set WU := ∑ k ∈ U, s k * ω k ^ 2
  set W := ∑ k, s k * ω k ^ 2
  have hWU : WU ≤ W := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ U)
    fun k _ _ => mul_nonneg (hs k) (sq_nonneg _)
  have hWU0 : 0 ≤ WU := Finset.sum_nonneg fun k _ => mul_nonneg (hs k) (sq_nonneg _)
  have ha'0 : 0 ≤ a' := Finset.sum_nonneg fun k _ => mul_nonneg (hs k) (sq_nonneg _)
  have h1 := hup U; have h2 := hup Finset.univ; have h3 := hlo U; have h4 := hlo Finset.univ
  have h1η : 0 < 1 - η := by linarith
  -- the four bounds, divided by `η`
  have ha'up : a' ≤ (1 + η) * (A + η * B) := by
    have : η * a' ≤ η * ((1 + η) * (A + η * B)) := by nlinarith
    exact le_of_mul_le_mul_left this hη0
  have hb'lo : (1 - η) ^ 2 * B ≤ b' := by
    have : η * ((1 - η) ^ 2 * B) ≤ η * b' := by nlinarith
    exact le_of_mul_le_mul_left this hη0
  have ha'lo : (1 - η) * (A - η * B) ≤ a' := by
    have : η * ((1 - η) * (A - η * B)) ≤ η * a' := by nlinarith
    exact le_of_mul_le_mul_left this hη0
  have hb'up : b' ≤ (1 + η) ^ 2 * B := by
    have : η * b' ≤ η * ((1 + η) ^ 2 * B) := by nlinarith
    exact le_of_mul_le_mul_left this hη0
  have hb'0 : 0 < b' := lt_of_lt_of_le (by positivity) hb'lo
  constructor
  · rw [show (1 - η) * (A / B - η) / (1 + η) ^ 2 = (1 - η) * (A - η * B) / ((1 + η) ^ 2 * B) by
      field_simp, div_le_div_iff₀ (by positivity) hb'0]
    rcases le_total 0 ((1 - η) * (A - η * B)) with hc | hc
    · nlinarith [mul_le_mul_of_nonneg_left hb'up hc, mul_le_mul_of_nonneg_right ha'lo
        (by positivity : (0:ℝ) ≤ (1 + η) ^ 2 * B)]
    · nlinarith [mul_nonneg ha'0 (by positivity : (0:ℝ) ≤ (1 + η) ^ 2 * B)]
  · rw [show (1 + η) * (A / B + η) / (1 - η) ^ 2 = (1 + η) * (A + η * B) / ((1 - η) ^ 2 * B) by
      field_simp, div_le_div_iff₀ hb'0 (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left hb'lo ha'0, mul_le_mul_of_nonneg_right ha'up hb'0.le]

/-- A share pinched as in `share_close`, with `0 ≤ O ≤ 1`, is within `(4η + η²)/(1 − η)²`. -/
theorem share_diff {O Z η : ℝ} (hη0 : 0 < η) (hη1 : η < 1) (hO0 : 0 ≤ O) (hO1 : O ≤ 1)
    (hlo : (1 - η) * (O - η) / (1 + η) ^ 2 ≤ Z) (hhi : Z ≤ (1 + η) * (O + η) / (1 - η) ^ 2) :
    |Z - O| ≤ (4 * η + η ^ 2) / (1 - η) ^ 2 := by
  have h1η : 0 < 1 - η := by linarith
  have hpos : 0 < (1 - η) ^ 2 := by positivity
  rw [abs_le]
  constructor
  · have hz : O - (4 * η + η ^ 2) / (1 - η) ^ 2 ≤ (1 - η) * (O - η) / (1 + η) ^ 2 := by
      rw [sub_le_iff_le_add, div_add' _ _ _ (by positivity : (1 + η) ^ 2 ≠ 0), le_div_iff₀
        (by positivity)]
      have : (4 * η + η ^ 2) / (1 - η) ^ 2 * (1 + η) ^ 2 ≥ 4 * η + η ^ 2 := by
        rw [ge_iff_le, div_mul_eq_mul_div, le_div_iff₀ hpos]
        have : (1 - η) ^ 2 ≤ (1 + η) ^ 2 := by nlinarith
        nlinarith
      nlinarith
    linarith
  · have hz : (1 + η) * (O + η) / (1 - η) ^ 2 ≤ O + (4 * η + η ^ 2) / (1 - η) ^ 2 := by
      have e1 : (O + (4 * η + η ^ 2) / (1 - η) ^ 2) * (1 - η) ^ 2 =
          O * (1 - η) ^ 2 + (4 * η + η ^ 2) := by field_simp
      rw [div_le_iff₀ hpos, e1]
      nlinarith
    linarith

/-- The round trip round the axis, paired with a pattern, is the share times the area-weighted
square of what the pattern sends to the surface. -/
theorem axis_wip_arr (p σ : ℝ) (u : ConeSwitch.Place n → ℝ) :
    wip volP u (tm (axisT n p σ) u) = σ * ∑ k, area n k * arrA n p u k ^ 2 := by
  rw [axis_norm_eq, Finset.mul_sum]
  unfold wip tm
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [axis_arg]; ring

theorem arrA_lin (p c : ℝ) (v w : ConeSwitch.Place n → ℝ) (k : Fin n) :
    arrA n p (fun x => c * v x + w x) k = c * arrA n p v k + arrA n p w k := by
  unfold arrA
  rw [show ∑ x : ConeSwitch.Place n, volP x * coneK p x k * (c * v x + w x) =
      c * ∑ x : ConeSwitch.Place n, volP x * coneK p x k * v x +
        ∑ x : ConeSwitch.Place n, volP x * coneK p x k * w x by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun x _ => by ring]
  ring

/-- What the leading place pattern sends to the surface is `μ` times the leading surface
pattern. -/
theorem arrA_pat {p μ : ℝ} {ψ : Fin n → ℝ}
    (heig : ∀ k, ∑ l, gram3 n p k l * ψ l = μ * area n k * ψ k) (k : Fin n) :
    arrA n p (pat p ψ) k = μ * ψ k :=
  push_eig_w (coneK (n := n) p) volP (wA n) μ ψ (axis_heig heig) k

/-- **Statement 5, round the axis.** Let `μ` be the largest value of `latA3` with positive
pattern `ψ`, and `e` a positive place pattern whose part off the leading place pattern is small,
`κ² ‖perp‖² ≤ ρ² ‖e‖²` (as `axis_shape` gives with `κ = 1 − γλ₂`), and `0 < η < 1` with
`ρ² (1 + η²) ≤ κ² η²`. Then the share of what `e` sends to the surface that lies off the band
nearest A (area times density squared) is within `(4η + η²)/(1 − η)²` of the leading surface
pattern's share, with the two-sided pinch of `share_close`. -/
theorem axis_share_near (hn : 0 < n) {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) {σ : ℝ} (hσ : 0 < σ)
    {μ : ℝ} {ψ : Fin n → ℝ} (hμ : 0 < μ) (hpos : ∀ k, 0 < ψ k)
    (heig : ∀ k, ∑ l, gram3 n p k l * ψ l = μ * area n k * ψ k)
    (e : ConeSwitch.Place n → ℝ) (he : ∀ x, 0 < e x) {κ ρ η : ℝ} (hκ : 0 < κ) (hη0 : 0 < η)
    (hη1 : η < 1)
    (hshape : κ ^ 2 * wip volP (perp volP e (pat p ψ)) (perp volP e (pat p ψ)) ≤
      ρ ^ 2 * wip volP e e)
    (hρη : ρ ^ 2 * (1 + η ^ 2) ≤ κ ^ 2 * η ^ 2) :
    (1 - η) * ((∑ k ∈ Finset.univ.erase ⟨0, hn⟩, area n k * ψ k ^ 2) /
          (∑ k, area n k * ψ k ^ 2) - η) / (1 + η) ^ 2 ≤
        (∑ k ∈ Finset.univ.erase ⟨0, hn⟩, area n k * arrA n p e k ^ 2) /
          (∑ k, area n k * arrA n p e k ^ 2) ∧
      (∑ k ∈ Finset.univ.erase ⟨0, hn⟩, area n k * arrA n p e k ^ 2) /
          (∑ k, area n k * arrA n p e k ^ 2) ≤
        (1 + η) * ((∑ k ∈ Finset.univ.erase ⟨0, hn⟩, area n k * ψ k ^ 2) /
          (∑ k, area n k * ψ k ^ 2) + η) / (1 - η) ^ 2 ∧
      |(∑ k ∈ Finset.univ.erase ⟨0, hn⟩, area n k * arrA n p e k ^ 2) /
          (∑ k, area n k * arrA n p e k ^ 2) -
        (∑ k ∈ Finset.univ.erase ⟨0, hn⟩, area n k * ψ k ^ 2) / (∑ k, area n k * ψ k ^ 2)| ≤
        (4 * η + η ^ 2) / (1 - η) ^ 2 := by
  set v := pat p ψ with hvdef
  have hv : ∀ x, 0 < v x := coneK_pos_of hp0.le hp1.le hpos
  have hpe := place_eig (coneK (n := n) p) volP (wA n) σ μ ψ (axis_heig heig)
  have hB := rayleigh _ (axisT_nonneg hp0.le hp1.le hσ.le) volP volP_pos (axis_symm p σ) v hv
    (σ * μ) hpe
  have : Nonempty (ConeSwitch.Place n) := ⟨hub hn ⟨0, hn⟩⟩
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have x0 : ConeSwitch.Place n := hub hn ⟨0, hn⟩
  have hvv : 0 < wip volP v v := by
    rw [wip_self]
    have h1 : volP x0 * v x0 ^ 2 ≤ ∑ x, volP x * v x ^ 2 := Finset.single_le_sum
      (f := fun x => volP x * v x ^ 2) (fun x _ => mul_nonneg (volP_pos x).le (sq_nonneg _))
      (Finset.mem_univ x0)
    have : 0 < volP x0 * v x0 ^ 2 := mul_pos (volP_pos x0) (pow_pos (hv x0) 2)
    linarith
  have hev : 0 < wip volP e v := Finset.sum_pos (fun x _ => mul_pos (mul_pos (volP_pos x) (he x))
    (hv x)) Finset.univ_nonempty
  set α := coef volP e v with hα
  have hα0 : 0 < α := div_pos hev hvv
  set w := perp volP e v with hw
  have hpy := pyth (a := volP) (e := e) hvv.ne'
  have hww0 : 0 ≤ wip volP w w := wip_self_nonneg (fun x => (volP_pos x).le) w
  -- the part off the leading pattern, against the part along it
  have hwsmall : wip volP w w ≤ η ^ 2 * (α ^ 2 * wip volP v v) := by
    rw [hpy] at hshape
    have hA : 0 ≤ α ^ 2 * wip volP v v := by positivity
    have hκρ : ρ ^ 2 < κ ^ 2 := by nlinarith [mul_pos (pow_pos hκ 2) (pow_pos hη0 2)]
    have h1 : (κ ^ 2 - ρ ^ 2) * wip volP w w ≤ ρ ^ 2 * (α ^ 2 * wip volP v v) := by nlinarith
    have h2 : ρ ^ 2 ≤ η ^ 2 * (κ ^ 2 - ρ ^ 2) := by nlinarith
    have h3 : (κ ^ 2 - ρ ^ 2) * wip volP w w ≤
        (κ ^ 2 - ρ ^ 2) * (η ^ 2 * (α ^ 2 * wip volP v v)) := by
      nlinarith [mul_le_mul_of_nonneg_right h2 hA]
    exact le_of_mul_le_mul_left h3 (by linarith)
  -- what each part sends to the surface
  have hNw : ∑ k, area n k * arrA n p w k ^ 2 ≤ μ * wip volP w w := by
    have h := rayleigh_wip hB w
    rw [axis_wip_arr] at h
    have : σ * ∑ k, area n k * arrA n p w k ^ 2 ≤ σ * (μ * wip volP w w) := by linarith
    exact le_of_mul_le_mul_left this hσ
  have hNv : ∑ k, area n k * arrA n p v k ^ 2 = μ * wip volP v v := by
    have h : wip volP v (tm (axisT n p σ) v) = σ * μ * wip volP v v := by
      unfold wip tm
      rw [Finset.mul_sum]
      have hpe' : ∀ x, ∑ y, axisT n p σ x y * v y = σ * μ * v x := hpe
      exact Finset.sum_congr rfl fun x _ => by rw [hpe' x]; ring
    rw [axis_wip_arr] at h
    have : σ * ∑ k, area n k * arrA n p v k ^ 2 = σ * (μ * wip volP v v) := by linarith
    exact mul_left_cancel₀ hσ.ne' this
  set χ : Fin n → ℝ := fun k => α * arrA n p v k with hχ
  set ω : Fin n → ℝ := fun k => arrA n p w k with hω
  have hsplit : ∀ k, arrA n p e k = χ k + ω k := by
    intro k
    have : e = fun x => α * v x + w x := funext fun x => perp_decomp volP e v x
    rw [this, arrA_lin]
  have hNχ : ∑ k, area n k * χ k ^ 2 = α ^ 2 * (μ * wip volP v v) := by
    rw [← hNv, Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ => by simp only [hχ]; ring
  have hχpos : 0 < ∑ k, area n k * χ k ^ 2 := by rw [hNχ]; positivity
  have hωs : ∑ k, area n k * ω k ^ 2 ≤ η ^ 2 * ∑ k, area n k * χ k ^ 2 := by
    rw [hNχ]
    have := mul_le_mul_of_nonneg_left hwsmall hμ.le
    simp only [hω]; nlinarith
  obtain ⟨hlo, hhi⟩ := share_close (area n) (fun k => (area_pos k).le) (Finset.univ.erase ⟨0, hn⟩)
    χ ω hη0 hη1 hχpos hωs
  -- the leading part's share is the leading surface pattern's
  have hχψ : ∀ F : Finset (Fin n), ∑ k ∈ F, area n k * χ k ^ 2 =
      (α * μ) ^ 2 * ∑ k ∈ F, area n k * ψ k ^ 2 := by
    intro F; rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => by simp only [hχ]; rw [arrA_pat heig]; ring
  have hc : (α * μ) ^ 2 ≠ 0 := by positivity
  have hO : (∑ k ∈ Finset.univ.erase ⟨0, hn⟩, area n k * χ k ^ 2) / (∑ k, area n k * χ k ^ 2) =
      (∑ k ∈ Finset.univ.erase ⟨0, hn⟩, area n k * ψ k ^ 2) / (∑ k, area n k * ψ k ^ 2) := by
    rw [hχψ, hχψ, mul_div_mul_left _ _ hc]
  have hE : ∀ F : Finset (Fin n), ∑ k ∈ F, area n k * arrA n p e k ^ 2 =
      ∑ k ∈ F, area n k * (χ k + ω k) ^ 2 :=
    fun F => Finset.sum_congr rfl fun k _ => by rw [hsplit k]
  rw [hO] at hlo hhi
  rw [hE, hE]
  have hψN : 0 < ∑ k, area n k * ψ k ^ 2 :=
    Finset.sum_pos (fun k _ => mul_pos (area_pos k) (pow_pos (hpos k) 2)) Finset.univ_nonempty
  have hO0 : 0 ≤ (∑ k ∈ Finset.univ.erase ⟨0, hn⟩, area n k * ψ k ^ 2) /
      (∑ k, area n k * ψ k ^ 2) :=
    div_nonneg (Finset.sum_nonneg fun k _ => mul_nonneg (area_pos k).le (sq_nonneg _)) hψN.le
  have hO1 : (∑ k ∈ Finset.univ.erase ⟨0, hn⟩, area n k * ψ k ^ 2) /
      (∑ k, area n k * ψ k ^ 2) ≤ 1 := by
    rw [div_le_one hψN]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _)
      fun k _ _ => mul_nonneg (area_pos k).le (sq_nonneg _)
  exact ⟨hlo, hhi, share_diff hη0 hη1 hO0 hO1 hlo hhi⟩

/-- **The leading surface pattern round the axis concentrates toward A** (C-059's bound for this
`ψ`): where `gapN n p > 0`, its off-A share is at most `p(1 − p)·hsum n / gapN n p`, a bound that
tends to zero as the bands are refined (`share_bound_tendsto`, `p < 1`). -/
theorem axis_lead_share (hn : 0 < n) {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) {μ : ℝ} {ψ : Fin n → ℝ}
    (hB : IsAreaBound (gram3 n p) (area n) μ)
    (heig : ∀ k, ∑ l, gram3 n p k l * ψ l = μ * area n k * ψ k)
    (hψN : 0 < ∑ k, area n k * ψ k ^ 2) (hgap : 0 < gapN n p) :
    (∑ k ∈ Finset.univ.erase ⟨0, hn⟩, area n k * ψ k ^ 2) / (∑ k, area n k * ψ k ^ 2) ≤
      p * (1 - p) * hsum n / gapN n p := by
  have hge : Dg n p ⟨0, hn⟩ ≤ μ := by
    have h := bound_ge_cell hB ⟨0, hn⟩ (area_pos _)
    have e : gram3 n p ⟨0, hn⟩ ⟨0, hn⟩ / area n ⟨0, hn⟩ = latA3 n p ⟨0, hn⟩ ⟨0, hn⟩ := rfl
    rw [e, latA3_eq] at h
    simp only [↓reduceIte, max_self] at h
    unfold Dg
    have hc : 0 ≤ p * (1 - p) * hq (⟨0, hn⟩ : Fin n) / (n * hq (⟨0, hn⟩ : Fin n)) := by
      have := hq_pos (⟨0, hn⟩ : Fin n); have : (0:ℝ) < n := by exact_mod_cast hn
      have : 0 ≤ p * (1 - p) := mul_nonneg h0 (by linarith)
      positivity
    rw [add_div] at h
    linarith
  have hc := concentrate hn h0 h1 ψ (by
    rw [quad_weighted heig]
    exact mul_le_mul_of_nonneg_right hge
      (Finset.sum_nonneg fun k _ => mul_nonneg (area_pos k).le (sq_nonneg _)))
  rw [div_le_div_iff₀ hψN hgap]
  linarith

/-! ## 5. The gap for the cone -/

/-- **The gap is set by the characteristic values off the leading pattern.** Under the symmetry
of `gap_exists` (connectedness is not needed), if every characteristic value of `T` with a
pattern weighted-orthogonal to `v` is at most `β ≥ 0`, then `⟨u, T u⟩_a ≤ β ⟨u, u⟩_a` for every
`u` orthogonal to `v`. -/
theorem gap_le_of_eigen {X : Type*} [Fintype X] (T : X → X → ℝ) (a : X → ℝ) (ha : ∀ x, 0 < a x)
    (hsym : ∀ x y, T x y * a x = T y x * a y) (v : X → ℝ) (hv : ∀ x, 0 < v x) (lam : ℝ)
    (heig : ∀ x, ∑ y, T x y * v y = lam * v x) (β : ℝ) (hβ0 : 0 ≤ β)
    (hβ : ∀ (ν : ℝ) (φ : X → ℝ), φ ≠ 0 → wip a φ v = 0 → (∀ x, ∑ y, T x y * φ y = ν * φ x) →
      ν ≤ β) :
    ∀ u, wip a u v = 0 → wip a u (tm T u) ≤ β * wip a u u := by
  rcases isEmpty_or_nonempty X with hX | hX
  · intro u _; simp [wip, tm]
  set Nv := ∑ x, a x * v x ^ 2 with hNv
  have hNv0 : 0 < Nv := by
    obtain ⟨x0⟩ := hX
    have h1 : a x0 * v x0 ^ 2 ≤ Nv := Finset.single_le_sum (f := fun x => a x * v x ^ 2)
      (fun x _ => mul_nonneg (ha x).le (sq_nonneg _)) (Finset.mem_univ x0)
    have : 0 < a x0 * v x0 ^ 2 := mul_pos (ha x0) (pow_pos (hv x0) 2)
    linarith
  set c := lam / Nv with hc
  have hcN : c * Nv = lam := by rw [hc]; field_simp
  set G : X → X → ℝ := fun x y => symF T a x y - c * (a x * v x) * (a y * v y) with hG
  have hsF : ∀ x y, symF T a x y = symF T a y x := fun x y => by
    unfold symF; linarith [hsym x y, mul_comm (a x) (T x y), mul_comm (a y) (T y x)]
  have hGs : ∀ x y, G x y = G y x := fun x y => by simp only [hG]; rw [hsF x y]; ring
  obtain ⟨μ', ψ, hψ, heigψ, hB'⟩ := exists_top hGs ha
  have hquad : ∀ u, quad G u = quad (symF T a) u - c * (∑ x, a x * v x * u x) ^ 2 := by
    intro u
    unfold quad
    have e : ∀ x y, u x * G x y * u y =
        u x * symF T a x y * u y - c * ((a x * v x * u x) * (a y * v y * u y)) := fun x y => by
      show u x * (symF T a x y - c * (a x * v x) * (a y * v y)) * u y = _; ring
    rw [sq, Finset.sum_mul_sum, Finset.mul_sum]
    simp_rw [e, Finset.sum_sub_distrib, Finset.mul_sum]
  have hμβ : μ' ≤ β := by
    by_contra hlt
    push Not at hlt
    have hμ : 0 < μ' := lt_of_le_of_lt hβ0 hlt
    have hGv : ∀ y, ∑ x, G y x * v x = 0 := by
      intro y
      simp only [hG, symF, sub_mul, Finset.sum_sub_distrib]
      rw [show ∑ x, a y * T y x * v x = a y * ∑ x, T y x * v x by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun x _ => by ring, heig y]
      rw [show ∑ x, c * (a y * v y) * (a x * v x) * v x = c * (a y * v y) * Nv by
        rw [hNv, Finset.mul_sum]; exact Finset.sum_congr rfl fun x _ => by ring]
      rw [show c * (a y * v y) * Nv = (c * Nv) * (a y * v y) by ring, hcN]
      ring
    have horth : ∑ x, a x * v x * ψ x = 0 := by
      have h1 : ∑ x, v x * ∑ y, G x y * ψ y = 0 := by
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        have : ∀ y, ∑ x, v x * (G x y * ψ y) = ψ y * ∑ x, G y x * v x := fun y => by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun x _ => by rw [hGs x y]; ring
        simp_rw [this, hGv, mul_zero, Finset.sum_const_zero]
      have h2 : ∑ x, v x * ∑ y, G x y * ψ y = μ' * ∑ x, a x * v x * ψ x := by
        simp_rw [heigψ, Finset.mul_sum]
        exact Finset.sum_congr rfl fun x _ => by ring
      rw [h2] at h1
      rcases mul_eq_zero.mp h1 with h | h
      · exact absurd h hμ.ne'
      · exact h
    have heigT : ∀ x, ∑ y, T x y * ψ y = μ' * ψ x := by
      intro x
      have := heigψ x
      simp only [hG, sub_mul, Finset.sum_sub_distrib, symF] at this
      rw [show ∑ y, c * (a x * v x) * (a y * v y) * ψ y = c * (a x * v x) * ∑ y, a y * v y * ψ y
        by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun y _ => by ring, horth] at this
      rw [show ∑ y, a x * T x y * ψ y = a x * ∑ y, T x y * ψ y by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun y _ => by ring] at this
      have hax := (ha x).ne'
      have : a x * (∑ y, T x y * ψ y - μ' * ψ x) = 0 := by linarith
      rcases mul_eq_zero.mp this with h | h
      · exact absurd h hax
      · linarith
    have := hβ μ' ψ hψ (by rw [← horth]; unfold wip; exact Finset.sum_congr rfl fun x _ => by ring)
      heigT
    linarith
  intro u hu
  have h1 := hB' u
  have hu' : ∑ x, a x * v x * u x = 0 := by
    rw [← hu]; unfold wip; exact Finset.sum_congr rfl fun x _ => by ring
  rw [hquad, hu', quad_symF] at h1
  have hN := wip_self_nonneg (fun x => (ha x).le) u
  rw [wip_self] at hN ⊢
  have : wip a u (tm T u) ≤ μ' * ∑ x, a x * u x ^ 2 := by simpa using h1
  nlinarith

theorem gram_quad {X S : Type*} [Fintype X] [Fintype S] (K : X → S → ℝ) (a : X → ℝ)
    (φ : S → ℝ) :
    quad (fun k l => ∑ x, a x * K x k * K x l) φ = ∑ x, a x * (∑ k, K x k * φ k) ^ 2 := by
  have e1 : quad (fun k l => ∑ x, a x * K x k * K x l) φ =
      ∑ k, ∑ l, ∑ x, a x * (K x k * φ k) * (K x l * φ l) := by
    unfold quad
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
    rw [Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun x _ => by ring
  rw [e1]
  rw [Finset.sum_congr rfl fun k _ => (Finset.sum_comm :
    ∑ l, ∑ x, a x * (K x k * φ k) * (K x l * φ l) = ∑ x, ∑ l, a x * (K x k * φ k) * (K x l * φ l))]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [sq, Finset.sum_mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun l _ => by ring

/-- **The place gap is the share times the surface gap.** For a round trip of C-044's form
`T x y = Σ_s K(x,s) w_s σ K(y,s) · a(y)` (`w > 0`, `a ≥ 0`, `σ ≥ 0`), with the place pattern
`v = Σ_s K(·,s) ψ_s`: if the surface Gram form `G = Σ_x a K K` returns every surface pattern
`φ` with `Σ_s ψ_s φ_s / w_s = 0` at most `ν`-fold against `Σ_s φ_s²/w_s` (`ν ≥ 0`), then the
place round trip returns every place pattern orthogonal to `v` at most `σν`-fold. -/
theorem lift_gap {X S : Type*} [Fintype X] [Fintype S] (K : X → S → ℝ) (w : S → ℝ)
    (hw : ∀ s, 0 < w s) (a : X → ℝ) (ha : ∀ x, 0 ≤ a x) (σ : ℝ) (hσ : 0 ≤ σ) (ψ : S → ℝ)
    (ν : ℝ) (hν : 0 ≤ ν)
    (hsurf : ∀ φ : S → ℝ, ∑ s, ψ s * φ s / w s = 0 →
      quad (fun k l => ∑ x, a x * K x k * K x l) φ ≤ ν * ∑ s, φ s ^ 2 / w s) :
    ∀ u, wip a u (fun x => ∑ s, K x s * ψ s) = 0 →
      wip a u (tm (fun x y => loopM K w (fun _ => σ) x y * a y) u) ≤ σ * ν * wip a u u := by
  intro u hu
  set B : S → ℝ := fun s => ∑ y, a y * K y s * u y with hB
  set φ : S → ℝ := fun s => w s * B s with hφ
  have hBs : ∀ s, ∑ y, a y * K y s * u y = B s := fun s => rfl
  have hφs : ∀ s, φ s = w s * B s := fun s => rfl
  have hφw : ∀ s, φ s / w s = B s := fun s => by
    rw [hφs]; exact mul_div_cancel_left₀ _ (hw s).ne'
  clear_value φ B
  have horth : ∑ s, ψ s * φ s / w s = 0 := by
    rw [← hu]; unfold wip
    simp_rw [mul_div_assoc, hφw, hB, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun s _ => by ring
  set Z := ∑ s, w s * B s ^ 2 with hZ
  have hZ0 : 0 ≤ Z := Finset.sum_nonneg fun s _ => mul_nonneg (hw s).le (sq_nonneg _)
  have hTu : wip a u (tm (fun x y => loopM K w (fun _ => σ) x y * a y) u) = σ * Z := by
    have h1 : ∀ x, tm (fun x y => loopM K w (fun _ => σ) x y * a y) u x =
        ∑ s, K x s * σ * (w s * B s) := fun x =>
      (T_apply K w σ a u x).trans (by simp only [hBs])
    unfold wip
    simp only [h1, Finset.mul_sum]
    rw [Finset.sum_comm, hZ, Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    have hh : ∑ x : X, a x * u x * (K x s * σ * (w s * B s)) =
        (σ * (w s * B s)) * ∑ x : X, a x * K x s * u x := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun x _ => by ring
    rw [hh, hBs s]
    ring
  set f : X → ℝ := fun x => ∑ s, K x s * φ s with hf
  have hfx : ∀ x, f x = ∑ s, K x s * φ s := fun x => rfl
  have hZf : Z = wip a u f := by
    rw [hZ]; unfold wip
    simp only [hfx, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [show ∑ x, a x * u x * (K x s * φ s) = φ s * ∑ x, a x * K x s * u x by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun x _ => by ring, hBs s, hφs]
    ring
  have hff : wip a f f = quad (fun k l => ∑ x, a x * K x k * K x l) φ := by
    rw [gram_quad, wip_self]
  have hZφ : ∑ s, φ s ^ 2 / w s = Z := by
    rw [hZ]; exact Finset.sum_congr rfl fun s _ => by
      simp only [hφ]; have := (hw s).ne'; field_simp
  have hcs := wcs ha u f
  rw [← hZf, hff] at hcs
  have hs := hsurf φ horth
  rw [hZφ] at hs
  have huu := wip_self_nonneg ha u
  have hZle : Z ≤ ν * wip a u u := by
    rcases hZ0.lt_or_eq with hp | hz
    · have : Z * Z ≤ Z * (ν * wip a u u) := by nlinarith
      exact le_of_mul_le_mul_left this hp
    · rw [← hz]; positivity
  rw [hTu]
  have := mul_le_mul_of_nonneg_left hZle hσ
  linarith

/-- **Statement 6, flat slice, even split: `λ₂ = σ/4` against `σ/2`** (the bound). Every place
pattern orthogonal (by place area) to the level pattern is returned at most `σ/4`-fold. -/
theorem half_place_gap (hn : 0 < n) {σ : ℝ} (hσ : 0 ≤ σ) :
    ∀ u, wip coneA u (fun _ => 1) = 0 →
      wip coneA u (tm (placeT (coneK (n := n) (1/2)) coneA (1 / n) σ) u) ≤
        σ * (1/4) * wip coneA u u := by
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  intro u hu
  have hv : (fun _ : ConeSwitch.Place n => (1:ℝ)) = fun x => ∑ s, coneK (1/2) x s * (fun _ => 1) s :=
    funext fun x => (coneK_sum (1/2) x).symm
  rw [hv] at hu
  refine lift_gap (coneK (n := n) (1/2)) (fun _ => (1:ℝ) / n) (fun _ => by positivity) coneA
    (fun x => (coneA_pos x).le) σ hσ (fun _ => 1) (1/4) (by norm_num) (fun φ hφ => ?_) u hu
  have hs : ∑ l, φ l = 0 := by
    have : ∑ s, (1:ℝ) * φ s / (1 / n) = n * ∑ l, φ l := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun s _ => by field_simp
    rw [this] at hφ
    rcases mul_eq_zero.mp hφ with h | h
    · exact absurd h hn'.ne'
    · exact h
  have hG : (fun k l => ∑ x : ConeSwitch.Place n, coneA x * coneK (1/2) x k * coneK (1/2) x l) =
      fun k l => n * latA n (1/2) k l := by
    funext k l; rw [cone_gram]; unfold latA; field_simp
  rw [hG]
  have : quad (fun k l => (n:ℝ) * latA n (1/2) k l) φ = n * quad (latA n (1/2)) φ := by
    unfold quad; rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun l _ => by ring
  rw [this, half_quad hn, hs]
  unfold normSq
  have : ∑ s, φ s ^ 2 / (1 / (n:ℝ)) = n * ∑ s, φ s ^ 2 := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun s _ => by field_simp
  rw [this]; apply le_of_eq; ring

/-- **Statement 6, flat slice, uneven split: the surface's second value is at most the largest
diagonal entry.** For `0 < p < 1` with C-057's largest value `μ` and pattern `ψ_k = 1/(μ − m_k)`:
every characteristic value of `latA` whose pattern is orthogonal to `ψ` is at most any `β` with
`m(ρ_k) ≤ β` at every cell midpoint, `β ≥ 0`; so the surface round trip returns every pattern
orthogonal to `ψ` at most `β`-fold. -/
theorem flat_surface_second (hn : 0 < n) {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) {μ : ℝ}
    (hlo : ∀ k, mLine p (mid n k) + p * (1 - p) / n ≤ μ)
    (heig : HasEigen (latA n p) μ (conePsi n p μ)) (β : ℝ) (hβ0 : 0 ≤ β)
    (hβ : ∀ k, mLine p (mid n k) ≤ β) :
    ∀ φ : Fin n → ℝ, ∑ k, conePsi n p μ k * φ k = 0 →
      quad (latA n p) φ ≤ β * ∑ k, φ k ^ 2 := by
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hc : 0 < p * (1 - p) / n := by have : 0 < 1 - p := by linarith
                                      positivity
  have hψ : ∀ k, 0 < conePsi n p μ k := fun k => by
    unfold conePsi; have := hlo k; exact one_div_pos.mpr (by linarith)
  have hT : ∀ k l, latA n p k l * (1:ℝ) = latA n p l k * 1 := fun k l => by rw [latA_symm]
  have hgap := gap_le_of_eigen (latA n p) (fun _ => 1) (fun _ => one_pos) hT (conePsi n p μ) hψ μ
    (fun k => heig.2 k) β hβ0 (fun ν φ hφ hor hν => ?_)
  · intro φ hφ
    have := hgap φ (by rw [← hφ]; unfold wip; exact Finset.sum_congr rfl fun k _ => by ring)
    have e : wip (fun _ => (1:ℝ)) φ (tm (latA n p) φ) = quad (latA n p) φ := by
      rw [← quad_symF]; unfold quad symF; simp
    rw [e, wip_self] at this; simpa using this
  -- a characteristic value above every diagonal entry has a pattern of one sign
  by_contra hlt; push Not at hlt
  have hd : ∀ k, mLine p (mid n k) < ν := fun k => lt_of_le_of_lt (hβ k) hlt
  have happ : ∀ k, mLine p (mid n k) * φ k + p * (1 - p) / n * ∑ l, φ l = ν * φ k := by
    intro k
    have := hν k
    rw [latA_rk1 hn, rk1_apply] at this
    exact this
  set S := ∑ l, φ l with hS
  have hφk : ∀ k, φ k = p * (1 - p) / n * S / (ν - mLine p (mid n k)) := by
    intro k
    have := happ k; have := hd k
    rw [eq_div_iff (by linarith)]; linarith
  have hS0 : S ≠ 0 := by
    intro h0
    apply hφ; funext k; rw [hφk k, h0]; simp
  have hsum : ∑ k, (fun _ => (1:ℝ)) k * φ k * conePsi n p μ k =
      p * (1 - p) / n * S * ∑ k, conePsi n p μ k / (ν - mLine p (mid n k)) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => by rw [hφk k]; ring
  have hpos : 0 < ∑ k, conePsi n p μ k / (ν - mLine p (mid n k)) := by
    have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    exact Finset.sum_pos (fun k _ => div_pos (hψ k) (by linarith [hd k])) Finset.univ_nonempty
  have h0 : ∑ k, (fun _ => (1:ℝ)) k * φ k * conePsi n p μ k = 0 := hor
  rw [hsum] at h0
  rcases mul_eq_zero.mp h0 with h | h
  · rcases mul_eq_zero.mp h with h' | h'
    · exact absurd h' hc.ne'
    · exact hS0 h'
  · exact absurd h hpos.ne'

/-- **Statement 6, flat slice, any split strictly between: the place gap.** With `μ`, `ψ` as in
`cone_gap` and any `β ≥ 0` at or above `m(ρ_k)` at every cell midpoint, every place pattern
orthogonal (by place area) to the leading place pattern is returned at most `σβ`-fold. For
instance `β = μ − p(1 − p)/n` (C-057), so the relative gap is at least `p(1 − p)/(nμ)`. -/
theorem cone_place_gap (hn : 0 < n) {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) {σ : ℝ} (hσ : 0 ≤ σ)
    {μ : ℝ} (hlo : ∀ k, mLine p (mid n k) + p * (1 - p) / n ≤ μ)
    (heig : HasEigen (latA n p) μ (conePsi n p μ)) (β : ℝ) (hβ0 : 0 ≤ β)
    (hβ : ∀ k, mLine p (mid n k) ≤ β) :
    ∀ u, wip coneA u (pat p (conePsi n p μ)) = 0 →
      wip coneA u (tm (placeT (coneK (n := n) p) coneA (1 / n) σ) u) ≤ σ * β * wip coneA u u := by
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hsurf := flat_surface_second hn hp0 hp1 hlo heig β hβ0 hβ
  intro u hu
  refine lift_gap (coneK (n := n) p) (fun _ => (1:ℝ) / n) (fun _ => by positivity) coneA
    (fun x => (coneA_pos x).le) σ hσ (conePsi n p μ) β hβ0 (fun φ hφ => ?_) u hu
  have hs : ∑ k, conePsi n p μ k * φ k = 0 := by
    have : ∑ s, conePsi n p μ s * φ s / (1 / n) = n * ∑ k, conePsi n p μ k * φ k := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun s _ => by field_simp
    rw [this] at hφ
    rcases mul_eq_zero.mp hφ with h | h
    · exact absurd h hn'.ne'
    · exact h
  have hG : (fun k l => ∑ x : ConeSwitch.Place n, coneA x * coneK p x k * coneK p x l) =
      fun k l => n * latA n p k l := by
    funext k l; rw [cone_gram]; unfold latA; field_simp
  rw [hG]
  have : quad (fun k l => (n:ℝ) * latA n p k l) φ = n * quad (latA n p) φ := by
    unfold quad; rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun l _ => by ring
  rw [this]
  have h := hsurf φ hs
  have : ∑ s, φ s ^ 2 / (1 / (n:ℝ)) = n * ∑ s, φ s ^ 2 := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun s _ => by field_simp
  rw [this]
  nlinarith

/-- Weighted symmetry moves the round trip across the pairing. -/
theorem wip_tm_symm {X : Type*} [Fintype X] (T : X → X → ℝ) (a : X → ℝ)
    (hsym : ∀ x y, T x y * a x = T y x * a y) (u w : X → ℝ) :
    wip a u (tm T w) = wip a (tm T u) w := by
  unfold wip tm
  simp_rw [Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun x _ => by
    rw [show a x * u x * (T x y * w y) = u x * w y * (T x y * a x) by ring, hsym x y]; ring

/-- **Statement 6, flat slice, even split: the bound `σ/4` is attained** (two or more cells): a
non-zero place pattern orthogonal to the level one is returned exactly `σ/4`-fold, so no smaller
`λ₂` works and `λ₂ = σ/4` exactly against `σ/2`. -/
theorem half_gap_attained (hn : 2 ≤ n) {σ : ℝ} (hσ : 0 < σ) :
    ∃ u : ConeSwitch.Place n → ℝ, u ≠ 0 ∧ wip coneA u (fun _ => 1) = 0 ∧
      ∀ x, ∑ y, placeT (coneK (n := n) (1/2)) coneA (1 / n) σ x y * u y = σ * (1/4) * u x := by
  have hn0 : 0 < n := by omega
  set i0 : Fin n := ⟨0, hn0⟩
  set i1 : Fin n := ⟨1, by omega⟩
  have h01 : i0 ≠ i1 := by simp [i0, i1, Fin.ext_iff]
  set φ : Fin n → ℝ := fun k => (if k = i0 then 1 else 0) - (if k = i1 then 1 else 0) with hφ
  have hsum : ∑ l, φ l = 0 := by
    simp only [hφ, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    ring
  have hφ0 : φ i0 = 1 := by simp [hφ, h01]
  have hE : HasEigen (latA n (1/2)) (1/4) φ :=
    ⟨fun h => by have := congrFun h i0; rw [hφ0] at this; simp at this,
      fun k => half_zero_sum hn0 φ hsum k⟩
  have hpe := place_eig (coneK (n := n) (1/2)) coneA (fun _ => (1:ℝ) / n) σ (1/4) φ
    (cone_heig hE)
  refine ⟨pat (1/2) φ, fun h => ?_, ?_, hpe⟩
  · have := congrFun h (hub hn0 i0)
    simp only [pat, coneK, hub, castK_apply, Pi.zero_apply] at this
    rw [hφ0] at this; norm_num at this
  · have hsym := cone_symm (n := n) (1/2) σ
    have h1 := wip_tm_symm _ coneA hsym (pat (1/2) φ) (fun _ => 1)
    have hT1 : tm (placeT (coneK (n := n) (1/2)) coneA (1 / n) σ) (fun _ => (1:ℝ)) =
        fun _ => σ / 2 * 1 := funext fun x => half_row hn0 σ 1 x
    have hTu : tm (placeT (coneK (n := n) (1/2)) coneA (1 / n) σ) (pat (1/2) φ) =
        fun x => σ * (1/4) * pat (1/2) φ x := funext fun x => hpe x
    rw [hT1, hTu] at h1
    have e1 : wip coneA (pat (1/2) φ) (fun _ => σ / 2 * 1) =
        σ / 2 * wip coneA (pat (1/2) φ) (fun _ => 1) := by
      unfold wip; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun x _ => by ring
    have e2 : wip coneA (fun x => σ * (1/4) * pat (1/2) φ x) (fun _ => 1) =
        σ * (1/4) * wip coneA (pat (1/2) φ) (fun _ => 1) := by
      unfold wip; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun x _ => by ring
    rw [e1, e2] at h1
    have : σ * (1/4) * wip coneA (pat (1/2) φ) (fun _ => 1) = 0 := by linarith
    rcases mul_eq_zero.mp this with h | h
    · exact absurd h (by positivity)
    · exact h

end abstract

end

end ObeliskV1.ShapeNearSwitch
