import ObeliskV6.Bridges.SpinFactor

/-!
# Join: the cone's own distance, a cross-ratio, for every `n`

Lean core only, over any field (the algebra) and any ordered field (the order). Continues
`Bridges.SpinFactor` (the spin factor `V_n`, its norm `N(t, v) = t² − v·v`, its boosts and
reflections). No distance is put in: the one quantity here is the cross-ratio of four points on a
line, two of them where the line meets the null cone `N = 0`. Its logarithm is the Hilbert
distance of the cone, which `Analysis` reaches at `n = 2` through `log` and `cosh`
(`Information.HilbertDisk`, `Information.FormTemperature`, `Information.BoostTemperature`,
`Tunnelling`, `TunnellingHolonomy`, `HolonomyTemperature`); here it is rational and holds for
every `n`.

**1. The polar form and the line.** `lor a b = st − u·v` is the polar form of `N`
(`lor_self`, `lor_comm`). On the line `a + λb` (`line`),
`N(a + λb) = N(a) + 2λ·lor a b + λ²·N(b)` (`norm_line`).

**2. The crossings fix the cross-ratio** (`crossings`, `cross_ratio_law`). If the line meets the
null cone at two distinct parameters `λ₁ ≠ λ₂`, then `λ₁λ₂ N(b) = N(a)` and
`(λ₁ + λ₂) N(b) = −2 lor a b`. With `a` at `λ = 0` and `b` at `λ = ∞`, the cross-ratio of
`(a, b; e₁, e₂)` is `K = λ₁/λ₂`, and
`(K + K⁻¹ + 2) · N(a) N(b) = 4 (lor a b)²`.
So the **Hilbert invariant** `hc a b = 4 (lor a b)² / (N(a) N(b))` (`hc`) is `K + K⁻¹ + 2`:
rational in `a` and `b`, even when the crossings are not (over `ℚ` they usually are not). In the
convention of `FormTemperature`, `d = log K` and `hc = 4 cosh²(d/2)`.

**3. The order: `hc ≥ 4`, with equality only on one ray** (`reverse_cs`, `same_ray`,
`same_ray_eq`). For two points inside the cone (`PosDef`), `N(a) N(b) ≤ (lor a b)²` and
`lor a b > 0`; equality holds exactly when `t_b·a = t_a·b`, so `a` and `b` are on one ray. So
the cross-ratio `K` is `1` (distance zero) only for two points of one ray. The proof uses no
square root: the line meets the time-zero slice at `λ₀ = −s/t`, where `N = −w·w ≤ 0`, and
`N(b)·N(a + λb) = (λN(b) + lor a b)² − ((lor a b)² − N(a)N(b))`.

**4. The group keeps it** (`boost_line`, `refl_line`, `norm_line_boost`, `norm_line_refl`,
`lor_boost`, `lor_refl`, `hc_boost`, `hc_refl`). Boosts and reflections carry lines to lines with
the same parameter and keep `N`, so they keep the crossings parameter by parameter, hence `K`,
`lor` and `hc`.

**5. The instances.**
* **The state's odds** (`center_crossings`, `center_cross_ratio`). On the line from `ω = 1` to
  `ρ = (1, x)` with `x·x = r²`, `r ≠ ±1`, the crossings are `λ = −1/(1 − r)` and `−1/(1 + r)`,
  and `K = (1 + r)/(1 − r)`: the odds `p/(1 − p)` of the state's two eigenvalues
  `p = (1 ± r)/2` (`odds_eq`). So the inverse temperature of `FormTemperature` is the log of a
  cross-ratio, for every `n`.
* **The boost** (`boost_center_crossings`, `boost_cross_ratio`, `boost_compose`). The boost
  `(C, S)` along `γᵢ` moves `ω` to a point with `K = (C + S)²`; two boosts along `γᵢ` compose to
  the boost `(C₁C₂ + S₁S₂, C₁S₂ + S₁C₂)`, whose `C + S` is the product. So `log K` adds along a
  boost orbit: rapidity is `log(C + S)`, the cross-ratio is its doubled exponential, and
  `√R = tanh(η/2)` of `BoostTemperature` is this at `n = 1`.
* **The square of cells** (`square_odds`). With `r = (x² − 1)/(x² + 1)`, `K = x²`: the state of
  `HolonomyTemperature`, whose holonomy has trace `−(x + 1/x)` for port cross-ratio `x`
  (`PortTransport.square_trace`), sits at cross-ratio `x²` from `ω`. The holonomy's cross-ratio
  of ports and the state's cross-ratio on the cone are one number squared.

This module adds no choice: the cross-ratio is the projective invariant of four points on a line,
and the null cone is `N = 0`, the boundary stratum of `SpinFactor.interface_iff`.
-/

namespace ObeliskV6.Bridges.HilbertCross

open ObeliskV6.Bridges.SpinFactor
open Lean.Grind

/-! ## 1. The polar form and the line -/

section Algebra

variable {α : Type} [Field α] {n : Nat}

/-- The polar form of the norm: `lor (s, u) (t, v) = st − u·v`. -/
def lor (a b : SF α n) : α := a.t * b.t - dot n a.v b.v

theorem lor_self (a : SF α n) : lor a a = norm a := rfl

theorem lor_comm (a b : SF α n) : lor a b = lor b a := by
  simp only [lor]; rw [dot_comm]; grind

/-- The point `a + λb` of the line through `a` and `b`. -/
def line (a b : SF α n) (l : α) : SF α n := ⟨a.t + l * b.t, fun i => a.v i + l * b.v i⟩

/-- **The norm on a line.** `N(a + λb) = N(a) + 2λ lor(a, b) + λ² N(b)`. -/
theorem norm_line (a b : SF α n) (l : α) :
    norm (line a b l) = norm a + 2 * l * lor a b + l * l * norm b := by
  simp only [norm, lor, line]
  have e : (fun i => a.v i + l * b.v i) = fun i => 1 * a.v i + l * b.v i := by
    funext i; grind
  rw [e, dot_lin, dot_lin_right, dot_lin_right, dot_comm n b.v a.v]
  grind

/-! ## 2. The crossings fix the cross-ratio -/

/-- **Two crossings.** If the line meets the null cone at two distinct parameters, their product
and sum are fixed by `N(a)`, `N(b)` and `lor a b`. -/
theorem crossings (a b : SF α n) (l₁ l₂ : α) (h12 : l₁ ≠ l₂)
    (h1 : norm (line a b l₁) = 0) (h2 : norm (line a b l₂) = 0) :
    l₁ * l₂ * norm b = norm a ∧ (l₁ + l₂) * norm b = -2 * lor a b := by
  rw [norm_line] at h1 h2
  have hd : l₁ - l₂ ≠ 0 := fun h => h12 (by grind)
  have hprod : (l₁ - l₂) * (2 * lor a b + (l₁ + l₂) * norm b) = 0 := by grind
  have hs : 2 * lor a b + (l₁ + l₂) * norm b = 0 := by
    have := congrArg (HMul.hMul (l₁ - l₂)⁻¹) hprod
    rw [← Semiring.mul_assoc, Field.inv_mul_cancel hd, Semiring.one_mul, Semiring.mul_zero] at this
    exact this
  constructor <;> grind

/-- The Hilbert invariant `4 (lor a b)² / (N(a) N(b))`. -/
def hc (a b : SF α n) : α := 4 * lor a b * lor a b / (norm a * norm b)

/-- **The cross-ratio law.** With `a` at `0`, `b` at `∞` and the two crossings at `λ₁ ≠ λ₂`, the
cross-ratio `K = λ₁/λ₂` satisfies `(K + K⁻¹ + 2) N(a) N(b) = 4 (lor a b)²`. -/
theorem cross_ratio_law (a b : SF α n) (l₁ l₂ : α) (ha : norm a ≠ 0) (hb : norm b ≠ 0)
    (h12 : l₁ ≠ l₂) (h1 : norm (line a b l₁) = 0) (h2 : norm (line a b l₂) = 0) :
    (l₁ / l₂ + l₂ / l₁ + 2) * (norm a * norm b) = 4 * lor a b * lor a b := by
  obtain ⟨hp, hs⟩ := crossings a b l₁ l₂ h12 h1 h2
  have hl₁ : l₁ ≠ 0 := fun h => ha (by rw [← hp, h]; grind)
  have hl₂ : l₂ ≠ 0 := fun h => ha (by rw [← hp, h]; grind)
  -- `(K + K⁻¹ + 2) = (λ₁ + λ₂)² / (λ₁λ₂)` and `N(a) = λ₁λ₂ N(b)`
  have e : (l₁ / l₂ + l₂ / l₁ + 2) * (l₁ * l₂) = (l₁ + l₂) * (l₁ + l₂) := by
    have i1 : l₁ / l₂ * l₂ = l₁ := by
      rw [Field.div_eq_mul_inv, Semiring.mul_assoc, Field.inv_mul_cancel hl₂, Semiring.mul_one]
    have i2 : l₂ / l₁ * l₁ = l₂ := by
      rw [Field.div_eq_mul_inv, Semiring.mul_assoc, Field.inv_mul_cancel hl₁, Semiring.mul_one]
    grind
  have : (l₁ / l₂ + l₂ / l₁ + 2) * (norm a * norm b)
      = ((l₁ / l₂ + l₂ / l₁ + 2) * (l₁ * l₂)) * (norm b * norm b) := by rw [← hp]; grind
  rw [this, e]
  have hs' : (l₁ + l₂) * norm b = -2 * lor a b := hs
  grind

/-- **The Hilbert invariant is `K + K⁻¹ + 2`.** -/
theorem hc_eq (a b : SF α n) (l₁ l₂ : α) (ha : norm a ≠ 0) (hb : norm b ≠ 0)
    (h12 : l₁ ≠ l₂) (h1 : norm (line a b l₁) = 0) (h2 : norm (line a b l₂) = 0) :
    hc a b = l₁ / l₂ + l₂ / l₁ + 2 := by
  have law := cross_ratio_law a b l₁ l₂ ha hb h12 h1 h2
  have hab : norm a * norm b ≠ 0 := by
    intro h
    have := congrArg (HMul.hMul (norm a)⁻¹) h
    rw [← Semiring.mul_assoc, Field.inv_mul_cancel ha, Semiring.one_mul, Semiring.mul_zero] at this
    exact hb this
  simp only [hc]
  rw [← law, Field.div_eq_mul_inv, Semiring.mul_assoc, Field.mul_inv_cancel hab, Semiring.mul_one]

/-! ## 4. The group keeps it -/

/-- A boost carries the line through `a` and `b` to the line through their images, parameter by
parameter. -/
theorem boost_line (C S : α) (i : Fin n) (a b : SF α n) (l : α) :
    boost C S i (line a b l) = line (boost C S i a) (boost C S i b) l := by
  apply SF.ext' <;> simp only [boost, line]
  · grind
  · intro j; grind

/-- The polar form is read off the line at `λ = 1`. -/
theorem lor_polar (a b : SF α n) :
    2 * lor a b = norm (line a b 1) - norm a - norm b := by
  rw [norm_line]; grind

/-- A boost along `γᵢ` with `(C, S)` applied to `ω = 1`. -/
theorem boost_one_t (C S : α) (i : Fin n) : (boost C S i (one : SF α n)).t = C := by
  simp only [boost, one]; grind

theorem lor_one_boost (C S : α) (i : Fin n) : lor (one : SF α n) (boost C S i one) = C := by
  simp only [lor, boost_one_t]
  have : dot n (one : SF α n).v (boost C S i one).v = 0 := dot_zero_of n _ _ (fun _ => rfl)
  rw [this]; simp only [one]; grind

/-- **Boosts compose along one axis**, and `C + S` multiplies. -/
theorem boost_compose (C₁ S₁ C₂ S₂ : α) (i : Fin n) (a : SF α n) :
    boost C₁ S₁ i (boost C₂ S₂ i a) = boost (C₁ * C₂ + S₁ * S₂) (C₁ * S₂ + S₁ * C₂) i a ∧
    (C₁ * C₂ + S₁ * S₂) + (C₁ * S₂ + S₁ * C₂) = (C₁ + S₁) * (C₂ + S₂) := by
  refine ⟨?_, by grind⟩
  apply SF.ext' <;> simp only [boost]
  · simp only [basis, ite_true]; grind
  · intro j
    simp only [basis]
    by_cases h : j = i
    · subst h; simp only [ite_true]; grind
    · simp only [h, ite_false]; grind

/-- **The boost's cross-ratio is `(C + S)²`.** -/
theorem boost_cross_ratio (C S : α) (hCS : C * C - S * S = 1) :
    (-(C + S)) / (-(C - S)) = (C + S) * (C + S) := by
  have h : (C - S) * (C + S) = 1 := by grind
  have hm : C - S ≠ 0 := fun e => by rw [e] at h; grind
  have inv : (C - S)⁻¹ = C + S := by
    have := congrArg (HMul.hMul (C - S)⁻¹) h
    rw [← Semiring.mul_assoc, Field.inv_mul_cancel hm, Semiring.one_mul, Semiring.mul_one] at this
    exact this.symm
  rw [Field.div_eq_mul_inv, show -(C - S) = (-1) * (C - S) by grind, Field.inv_mul,
    inv, show ((-1 : α))⁻¹ = -1 by grind]
  grind

/-- **The state's crossings.** On the line from `ω = 1` to `ρ = (1, x)` with `x·x = r²`, the
crossings are `−1/(1 − r)` and `−1/(1 + r)`. -/
theorem center_crossings (x : Vec α n) (r : α) (hr : dot n x x = r * r) (h1 : 1 - r ≠ 0)
    (h2 : 1 + r ≠ 0) :
    norm (line (one : SF α n) (ray x) (-(1 - r)⁻¹)) = 0 ∧
    norm (line (one : SF α n) (ray x) (-(1 + r)⁻¹)) = 0 := by
  have hl : lor (one : SF α n) (ray x) = 1 := by
    simp only [lor, one, ray]; rw [dot_zero_left]; grind
  have hn : norm (ray x : SF α n) = 1 - r * r := by simp only [norm, ray]; rw [hr]; grind
  rw [norm_line, norm_line, hl, hn, norm_one]
  have u1 : (1 - r)⁻¹ * (1 - r) = 1 := Field.inv_mul_cancel h1
  have u2 : (1 + r)⁻¹ * (1 + r) = 1 := Field.inv_mul_cancel h2
  constructor <;> grind

/-- **The state's cross-ratio is `(1 + r)/(1 − r)`.** -/
theorem center_cross_ratio (r : α) (h1 : 1 - r ≠ 0) (h2 : 1 + r ≠ 0) :
    (-(1 - r)⁻¹) / (-(1 + r)⁻¹) = (1 + r) / (1 - r) := by
  have u1 : (1 - r)⁻¹ * (1 - r) = 1 := Field.inv_mul_cancel h1
  have u2 : (1 + r)⁻¹ * (1 + r) = 1 := Field.inv_mul_cancel h2
  rw [Field.div_eq_mul_inv, Field.div_eq_mul_inv,
    show -(1 + r)⁻¹ = (-1) * (1 + r)⁻¹ by grind, Field.inv_mul, Field.inv_inv,
    show ((-1 : α))⁻¹ = -1 by grind]
  grind

end Algebra

/-! ## 3. The order -/

section Order

variable {α : Type} [Field α] [LE α] [LT α] [Std.IsLinearOrder α] [Std.LawfulOrderLT α]
  [OrderedRing α] {n : Nat}

theorem two_ne : (2 : α) ≠ 0 := by
  have := OrderedRing.zero_lt_one (R := α)
  grind

theorem cancel_two (x y : α) (h : 2 * x = 2 * y) : x = y := by
  have := congrArg (HMul.hMul (2 : α)⁻¹) h
  rw [← Semiring.mul_assoc, ← Semiring.mul_assoc, Field.inv_mul_cancel two_ne, Semiring.one_mul,
    Semiring.one_mul] at this
  exact this

omit [LE α] [LT α] [Std.IsLinearOrder α] [Std.LawfulOrderLT α] [OrderedRing α] in
/-- A reflection carries the line through `a` and `b` to the line through their images. -/
theorem refl_line (u : Vec α n) (a b : SF α n) (l : α) :
    refl u (line a b l) = line (refl u a) (refl u b) l := by
  apply SF.ext' <;> simp only [refl, line]
  · intro j
    have e : (fun i => a.v i + l * b.v i) = fun i => 1 * a.v i + l * b.v i := by funext i; grind
    rw [e, dot_lin_right]; grind

theorem norm_line_refl (u : Vec α n) (hu : dot n u u ≠ 0) (a b : SF α n) (l : α) :
    norm (line (refl u a) (refl u b) l) = norm (line a b l) := by
  rw [← refl_line, norm_refl u hu]

theorem norm_line_boost (C S : α) (hCS : C * C - S * S = 1) (i : Fin n) (a b : SF α n) (l : α) :
    norm (line (boost C S i a) (boost C S i b) l) = norm (line a b l) := by
  rw [← boost_line, norm_boost C S hCS]

/-- **The boost's crossings.** The line from `ω` to its boost meets the null cone at `−(C + S)`
and `−(C − S)`. -/
theorem boost_center_crossings (C S : α) (hCS : C * C - S * S = 1) (i : Fin n) :
    norm (line (one : SF α n) (boost C S i one) (-(C + S))) = 0 ∧
    norm (line (one : SF α n) (boost C S i one) (-(C - S))) = 0 := by
  rw [norm_line, norm_line, lor_one_boost, norm_boost C S hCS, norm_one]
  constructor <;> grind

theorem lor_boost (C S : α) (hCS : C * C - S * S = 1) (i : Fin n) (a b : SF α n) :
    lor (boost C S i a) (boost C S i b) = lor a b := by
  apply cancel_two
  rw [lor_polar, lor_polar, norm_line_boost C S hCS, norm_boost C S hCS, norm_boost C S hCS]

theorem lor_refl (u : Vec α n) (hu : dot n u u ≠ 0) (a b : SF α n) :
    lor (refl u a) (refl u b) = lor a b := by
  apply cancel_two
  rw [lor_polar, lor_polar, norm_line_refl u hu, norm_refl u hu, norm_refl u hu]

theorem hc_boost (C S : α) (hCS : C * C - S * S = 1) (i : Fin n) (a b : SF α n) :
    hc (boost C S i a) (boost C S i b) = hc a b := by
  simp only [hc]; rw [lor_boost C S hCS, norm_boost C S hCS, norm_boost C S hCS]

theorem hc_refl (u : Vec α n) (hu : dot n u u ≠ 0) (a b : SF α n) :
    hc (refl u a) (refl u b) = hc a b := by
  simp only [hc]; rw [lor_refl u hu, norm_refl u hu, norm_refl u hu]

omit [LE α] [LT α] [Std.IsLinearOrder α] [Std.LawfulOrderLT α] [OrderedRing α] in
/-- `k·a`. -/
def sc (k : α) (a : SF α n) : SF α n := ⟨k * a.t, fun i => k * a.v i⟩

omit [LE α] [LT α] [Std.IsLinearOrder α] [Std.LawfulOrderLT α] [OrderedRing α] in
theorem norm_sc (k : α) (a : SF α n) : norm (sc k a) = k * k * norm a := by
  simp only [norm, sc]; rw [dot_smul, dot_comm, dot_smul, dot_comm]; grind

omit [LE α] [LT α] [Std.IsLinearOrder α] [Std.LawfulOrderLT α] [OrderedRing α] in
theorem lor_sc (k : α) (a b : SF α n) : lor (sc k a) b = k * lor a b := by
  simp only [lor, sc]; rw [dot_smul]; grind

omit [LE α] [LT α] [Std.IsLinearOrder α] [Std.LawfulOrderLT α] [OrderedRing α] in
/-- The point `t_b·a − t_a·b` lies on the time-zero slice. -/
theorem slice_norm (a b : SF α n) :
    norm (line (sc b.t a) b (-a.t)) =
      -dot n (line (sc b.t a) b (-a.t)).v (line (sc b.t a) b (-a.t)).v := by
  simp only [norm]
  have : (line (sc b.t a) b (-a.t)).t = 0 := by simp only [line, sc]; grind
  rw [this]; grind

omit [LE α] [LT α] [Std.IsLinearOrder α] [Std.LawfulOrderLT α] [OrderedRing α] in
/-- The quadratic `Q = t_b² N(a) − 2 t_a t_b lor(a, b) + t_a² N(b)` is `−w·w`. -/
theorem slice_Q (a b : SF α n) :
    b.t * b.t * norm a - 2 * a.t * b.t * lor a b + a.t * a.t * norm b =
      -dot n (line (sc b.t a) b (-a.t)).v (line (sc b.t a) b (-a.t)).v := by
  rw [← slice_norm, norm_line, norm_sc, lor_sc]; grind

/-- **Reverse Cauchy–Schwarz, with no square root.** Inside the cone, `N(a) N(b) ≤ (lor a b)²`
and `lor a b > 0`. -/
theorem reverse_cs (a b : SF α n) (ha : PosDef a) (hb : PosDef b) :
    norm a * norm b ≤ lor a b * lor a b ∧ 0 < lor a b := by
  obtain ⟨hta, hNa⟩ := ha
  obtain ⟨htb, hNb⟩ := hb
  have hQ := slice_Q a b
  have hW := dot_self_nonneg n (line (sc b.t a) b (-a.t)).v
  -- `N(b) Q = (t_a N(b) − t_b B)² − t_b² (B² − N(a)N(b))`
  constructor
  · refine Classical.byContradiction fun hn => ?_
    have hX : 0 < norm a * norm b - lor a b * lor a b := by grind
    have hbb : 0 < b.t * b.t := mul_pos'' _ _ htb htb
    have p1 := mul_pos'' _ _ hbb hX
    have p2 := sq_nonneg' (a.t * norm b - b.t * lor a b)
    have p3 := mul_nonneg'' _ _ (by grind : (0 : α) ≤ norm b) hW
    have id : norm b * (b.t * b.t * norm a - 2 * a.t * b.t * lor a b + a.t * a.t * norm b) =
        (a.t * norm b - b.t * lor a b) * (a.t * norm b - b.t * lor a b) +
          b.t * b.t * (norm a * norm b - lor a b * lor a b) := by grind
    rw [hQ] at id
    grind
  · refine Classical.byContradiction fun hn => ?_
    have hB : 0 ≤ -lor a b := by grind
    have q1 := mul_pos'' _ _ (mul_pos'' _ _ htb htb) hNa
    have hab := mul_pos'' _ _ hta htb
    have q2 := mul_nonneg'' _ _ (by grind : (0 : α) ≤ 2 * (a.t * b.t))
      (by grind : (0 : α) ≤ -lor a b)
    have q3 := mul_nonneg'' _ _ (sq_nonneg' a.t) (by grind : (0 : α) ≤ norm b)
    grind

/-- **Equality only on one ray.** Inside the cone, `(lor a b)² = N(a) N(b)` forces
`t_b·a = t_a·b`. -/
theorem same_ray (a b : SF α n) (ha : PosDef a) (hb : PosDef b)
    (h : lor a b * lor a b = norm a * norm b) : ∀ i, b.t * a.v i = a.t * b.v i := by
  obtain ⟨_, _⟩ := ha
  obtain ⟨_, hNb⟩ := hb
  have hQ := slice_Q a b
  have hW := dot_self_nonneg n (line (sc b.t a) b (-a.t)).v
  have p2 := sq_nonneg' (a.t * norm b - b.t * lor a b)
  have id : norm b * (b.t * b.t * norm a - 2 * a.t * b.t * lor a b + a.t * a.t * norm b) =
      (a.t * norm b - b.t * lor a b) * (a.t * norm b - b.t * lor a b) +
        b.t * b.t * (norm a * norm b - lor a b * lor a b) := by grind
  rw [hQ, h] at id
  have hW0 : dot n (line (sc b.t a) b (-a.t)).v (line (sc b.t a) b (-a.t)).v = 0 := by
    refine Classical.byContradiction fun hne => ?_
    have := mul_pos'' _ _ hNb (by grind : (0 : α) < dot n (line (sc b.t a) b (-a.t)).v
      (line (sc b.t a) b (-a.t)).v)
    grind
  intro i
  have := dot_self_eq_zero n _ hW0 i
  simp only [line, sc] at this
  grind

/-- **And conversely:** on one ray, `(lor a b)² = N(a) N(b)`. -/
theorem same_ray_eq (a b : SF α n) (hbt : b.t ≠ 0) (h : ∀ i, b.t * a.v i = a.t * b.v i) :
    lor a b * lor a b = norm a * norm b := by
  have hk : a = sc (a.t / b.t) b := by
    have u : b.t⁻¹ * b.t = 1 := Field.inv_mul_cancel hbt
    apply SF.ext' <;> simp only [sc]
    · rw [Field.div_eq_mul_inv]; grind
    · intro i; have := h i; rw [Field.div_eq_mul_inv]; grind
  rw [hk, lor_sc, norm_sc, lor_self]; grind

/-- **The odds of the state.** With eigenvalues `p = (1 + r)/2` and `1 − p`, `p/(1 − p)` is the
cross-ratio `(1 + r)/(1 − r)` of `center_cross_ratio`. -/
theorem odds_eq (r : α) :
    ((1 + r) / 2) / (1 - (1 + r) / 2) = (1 + r) / (1 - r) := by
  have e : 1 - (1 + r) / 2 = (1 - r) * 2⁻¹ := by
    have := Field.mul_inv_cancel (two_ne (α := α)); rw [Field.div_eq_mul_inv]; grind
  rw [e, Field.div_eq_mul_inv, Field.div_eq_mul_inv, Field.div_eq_mul_inv, Field.inv_mul,
    Field.inv_inv]
  have := Field.mul_inv_cancel (two_ne (α := α))
  grind

/-- **The square of cells.** At Bloch length `r = (x² − 1)/(x² + 1)` the cross-ratio
`(1 + r)/(1 − r)` is `x²`. -/
theorem square_odds (x : α) :
    (1 + (x * x - 1) / (x * x + 1)) / (1 - (x * x - 1) / (x * x + 1)) = x * x := by
  have hp : (0 : α) < x * x + 1 := by have := sq_nonneg' x; have := OrderedRing.zero_lt_one (R := α); grind
  have hd : x * x + 1 ≠ 0 := by grind
  have u : (x * x + 1)⁻¹ * (x * x + 1) = 1 := Field.inv_mul_cancel hd
  have e1 : 1 + (x * x - 1) / (x * x + 1) = 2 * x * x * (x * x + 1)⁻¹ := by
    rw [Field.div_eq_mul_inv]; grind
  have e2 : 1 - (x * x - 1) / (x * x + 1) = 2 * (x * x + 1)⁻¹ := by
    rw [Field.div_eq_mul_inv]; grind
  rw [e1, e2, Field.div_eq_mul_inv, Field.inv_mul, Field.inv_inv]
  have := Field.mul_inv_cancel (two_ne (α := α))
  grind

end Order

end ObeliskV6.Bridges.HilbertCross
