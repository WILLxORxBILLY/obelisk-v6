import Obelisk.ThreeOrders
import Obelisk.Geometry
import Obelisk.SwapFields
import ObeliskV6.Analysis.Substrate.AutDimension
import ObeliskV6.Analysis.Substrate.Circular
import ObeliskV6.Analysis.Substrate.Polarity

/-!
# Join: `Obelisk/Primitives.lean` and `Obelisk.Substrate`

Mathlib + `Obelisk` (`Analysis` layer, authorized by `scripts/layers.py` to join `Obelisk` with
Mathlib modules).

**What this file chooses (the chart) and what it proves.**
`Obelisk/Primitives.lean` gives cylindrical coordinates `(r, θ, h)` over a ring `α` and an
unstructured meridian index type `Θ`, with the point `A = (0, θ, 1)`, the boundary `r = 1 - h`,
interior `0 ≤ r < 1 - h`, and two-setpoint exterior cells `0 < 1 - h ≤ r ≤ 1`. It postulates no
vector-space structure across distinct meridians `θ₁ ≠ θ₂`.

Given any `(J : QuadraticLaw E)` and a choice of normalized trace-zero direction `μ : Θ → E` for
each meridian (`J.trace (μ θ) = 0`, `form J (μ θ) (μ θ) = 1`), we embed `p : Obelisk.Pt ℝ Θ` into
the meridian plane `ℝ J.e ⊕ ℝ (μ p.θ)` with `A` at the origin `0 ∈ E`:
`meridianField J μ p = (1 - p.h) • J.e + p.r • μ p.θ`.

1. **Operator-trace characterization (`trace_mul_eq_metric`, `trace_leftMul_mul`,
   `leftTraceForm_eq_trace_leftMul_mul`)**: for any `QuadraticLaw E`, `τ(x ∘ y) = metric J x y`,
   so in finite dimensions `Tr(L_{x ∘ y}) = dim E · metric J x y`, and when `dim E = 3` (in
   particular on `Spin3`), `leftTraceForm J x y = Tr(L_{x ∘ y})`.
2. **Spectral coordinates and `Obelisk.swap = L(μ θ)` (`meridianField_eq_spectral`,
   `meridianField_swap_eq_mul`)**: in the Jordan frame `c_± = (e ± μ θ) / 2`, the eigenvalues of
   `meridianField J μ p` are `λ₊ = 1 - h + r` and `λ₋ = 1 - h - r = -Obelisk.departure p`, its
   quadratic residual is `J.norm = (1 - h)² - r²`, and Obelisk's meridional reflection
   `Obelisk.swap p = (1 - h, θ, 1 - r)` acts identically as Jordan left-multiplication
   `J.mul (μ p.θ)` by the meridian unit `μ p.θ` (fixing the `c₊` boundary ray `Γ₀` and negating the
   `c₋` eigenvalue).
3. **Domain dictionary (`onLateralInterface_spectral`, `inInterior_norm_pos`,
   `isCell_norm_nonpos`, `inStrictExterior_to_substrate_exterior`)**: `InInterior`,
   `OnLateralInterface`, `IsCell`, and `InStrictExterior` translate into the sign of `λ₋ = 1 - h - r`
   (and of `J.norm`), mapping `Obelisk.InStrictExterior` into `Obelisk.Substrate.Exterior`, with
   concrete `Spin3` circle-direction witness `spin3CircleDir`.
4. **Cross-meridian bilinearity no-go witness (`l1PlanewiseSquare_in_span`,
   `l1PlanewiseSquare_not_parallelogram`, `no_bilinear_mul_for_l1PlanewiseSquare`)**: the `ℓ₁`
   square-pyramid planewise square map `(α, u₁, u₂) ↦ (α² + (|u₁| + |u₂|)², 2αu₁, 2αu₂)` satisfies
   the rank-2 subspace square condition `sq x ∈ ℝ e + ℝ x` everywhere on `ℝ³` and agrees with
   `spin3Law` on the coordinate meridian planes, yet violates the parallelogram identity across
   orthogonal meridians `(0, 1, 0)` and `(0, 0, 1)`, so no bilinear product induces it.
-/

namespace Obelisk.Substrate

noncomputable section

section OperatorTrace

variable {E : Type*} [AddCommGroup E] [Module ℝ E]
variable (J : QuadraticLaw E)

/-- Vector decomposition into trace multiple of the unit plus horizontal part. -/
lemma eq_trace_smul_add_horizontal (x : E) :
    J.trace x • J.e + horizontal J x = x := by
  simp only [horizontal]
  abel

/-- Multiplication decomposed along `ℝ e ⊕ ker τ`. -/
lemma mul_decomp (x y : E) :
    J.mul x y =
      (J.trace x * J.trace y + form J (horizontal J x) (horizontal J y)) • J.e +
        J.trace x • horizontal J y + J.trace y • horizontal J x := by
  conv_lhs =>
    rw [← eq_trace_smul_add_horizontal J x, ← eq_trace_smul_add_horizontal J y]
  have hmul_uv : J.mul (horizontal J x) (horizontal J y) =
      form J (horizontal J x) (horizontal J y) • J.e :=
    horizontal_mul J (horizontal J x) (horizontal J y)
      (trace_horizontal J x) (trace_horizontal J y)
  simp only [J.mul_add, mul_add_right, J.mul_smul, mul_smul_right, J.mul_e]
  rw [J.mul_comm (horizontal J x) J.e, J.mul_e, hmul_uv]
  module

/-- Normalized trace of a Jordan product equals the induced trace metric `metric J x y`. -/
theorem trace_mul_eq_metric (x y : E) :
    J.trace (J.mul x y) = metric J x y := by
  rw [mul_decomp J x y]
  simp only [map_add, map_smul, J.trace_e, trace_horizontal, smul_eq_mul, mul_one, mul_zero,
    add_zero, metric]

/-- Operator trace of left multiplication by `x ∘ y` equals `dim E · metric J x y`. -/
theorem trace_leftMul_mul [FiniteDimensional ℝ E] (x y : E) :
    LinearMap.trace ℝ E (leftMul J (J.mul x y)) =
      (Module.finrank ℝ E : ℝ) * metric J x y := by
  rw [trace_leftMul J (J.mul x y), trace_mul_eq_metric J x y]

/-- Whenever `dim E = 3`, `leftTraceForm` is literally the operator trace `Tr(L_{x ∘ y})`. -/
theorem leftTraceForm_eq_trace_leftMul_mul [FiniteDimensional ℝ E]
    (hdim : Module.finrank ℝ E = 3) (x y : E) :
    leftTraceForm J x y = LinearMap.trace ℝ E (leftMul J (J.mul x y)) := by
  rw [trace_leftMul_mul J x y, hdim]
  simp only [leftTraceForm, metric, Nat.cast_ofNat]

/-- Concrete specialization on `Spin3`: `leftTraceForm` equals `Tr(L_{x ∘ y})`. -/
theorem spin3_leftTraceForm_eq_trace_leftMul_mul (x y : Spin3) :
    leftTraceForm spin3Law x y = LinearMap.trace ℝ Spin3 (leftMul spin3Law (spin3Law.mul x y)) := by
  apply leftTraceForm_eq_trace_leftMul_mul spin3Law _ x y
  simp [Spin3]

end OperatorTrace

section PrimitivesBridge

variable {E : Type*} [AddCommGroup E] [Module ℝ E]
variable (J : QuadraticLaw E)

/-- A family of normalized trace-zero meridian directions indexed by `Θ : Type`. -/
structure MeridianDirections (Θ : Type) where
  dir : Θ → E
  trace_zero : ∀ θ, J.trace (dir θ) = 0
  unit_form : ∀ θ, form J (dir θ) (dir θ) = 1

variable {Θ : Type} (μ : MeridianDirections J Θ)

/-- Meridian chart centred at `A`, mapping `p = (r, θ, h) : Obelisk.Pt ℝ Θ` to `(1 - h) e + r μ(θ)`. -/
def meridianField (p : Obelisk.Pt ℝ Θ) : E :=
  (1 - p.h) • J.e + p.r • μ.dir p.θ

/-- The point `A = (r = 0, h = 1)` of `Obelisk/Primitives.lean` maps to the vertex `0 ∈ E`. -/
theorem meridianField_apex (θ : Θ) :
    meridianField J μ (Obelisk.apex θ) = 0 := by
  simp [meridianField, Obelisk.apex]

/-- The trace coordinate of `meridianField` is the radial-setpoint depth `x p = 1 - p.h`. -/
theorem trace_meridianField (p : Obelisk.Pt ℝ Θ) :
    J.trace (meridianField J μ p) = Obelisk.ThreeOrders.x p := by
  simp only [meridianField, Obelisk.ThreeOrders.x_eq, map_add, map_smul, J.trace_e,
    μ.trace_zero, smul_eq_mul, mul_one, mul_zero, add_zero]

/-- The horizontal component of `meridianField` is `y p • μ(p.θ) = p.r • μ(p.θ)`. -/
theorem horizontal_meridianField (p : Obelisk.Pt ℝ Θ) :
    horizontal J (meridianField J μ p) = Obelisk.ThreeOrders.y p • μ.dir p.θ := by
  simp only [meridianField, Obelisk.ThreeOrders.y_eq, horizontal_add, horizontal_smul,
    horizontal_e, horizontal_of_trace_zero J (μ.trace_zero p.θ), smul_zero, zero_add]

/-- Spectral decomposition in the meridian Jordan frame `c_± = (e ± μ(θ)) / 2`:
the two eigenvalues are `λ₊ = 1 - h + r` and `λ₋ = 1 - h - r = -Obelisk.departure p`. -/
theorem meridianField_eq_spectral (p : Obelisk.Pt ℝ Θ) :
    meridianField J μ p =
      (1 - p.h + p.r) • spectralIdempotent J (μ.dir p.θ) 1 +
        (1 - p.h - p.r) • spectralIdempotent J (μ.dir p.θ) (-1) := by
  simp only [meridianField, spectralIdempotent]
  module

/-- Quadratic residual `J.norm` on the meridian image equals `(1 - h)² - r² = λ₊ λ₋`. -/
theorem norm_meridianField (p : Obelisk.Pt ℝ Θ) :
    J.norm (meridianField J μ p) = (1 - p.h) ^ 2 - p.r ^ 2 := by
  have hsq := J.square (meridianField J μ p)
  have htr := congrArg J.trace hsq
  have hmul : J.trace (J.mul (meridianField J μ p) (meridianField J μ p)) =
      (1 - p.h) ^ 2 + p.r ^ 2 := by
    rw [trace_mul_eq_metric, metric, trace_meridianField, horizontal_meridianField,
      Obelisk.ThreeOrders.x_eq, Obelisk.ThreeOrders.y_eq, form_smul_left, form_smul_right,
      μ.unit_form]
    ring
  simp only [map_sub, map_nsmul, map_smul, trace_meridianField, Obelisk.ThreeOrders.x_eq,
    J.trace_e, nsmul_eq_mul, Nat.cast_ofNat, smul_eq_mul] at htr
  rw [hmul] at htr
  linarith

/-- **Setpoint Swap = Jordan Left-Multiplication**:
Obelisk's meridional reflection `Obelisk.swap p = (1 - h, θ, 1 - r)` across `Γ₀` acts identically
as Jordan multiplication `J.mul (μ p.θ)` by the meridian unit `μ p.θ`. -/
theorem meridianField_swap_eq_mul (p : Obelisk.Pt ℝ Θ) :
    meridianField J μ (Obelisk.swap p) = J.mul (μ.dir p.θ) (meridianField J μ p) := by
  have hu2 : J.mul (μ.dir p.θ) (μ.dir p.θ) = J.e :=
    spectral_square J (μ.dir p.θ) (μ.trace_zero p.θ) (μ.unit_form p.θ)
  simp only [meridianField, Obelisk.swap, mul_add_right, mul_smul_right]
  rw [J.mul_comm (μ.dir p.θ) J.e, J.mul_e, hu2]
  module

/-- On the boundary `Γ₀` (`OnLateralInterface p`), `λ₋ = 0`, `J.norm = 0`, and
`meridianField` lies on the rank-1 primitive idempotent ray `ℝ₊ · c₊(μ(θ))`. -/
theorem onLateralInterface_spectral (p : Obelisk.Pt ℝ Θ)
    (hp : Obelisk.OnLateralInterface p) :
    meridianField J μ p = (2 * (1 - p.h)) • spectralIdempotent J (μ.dir p.θ) 1 ∧
      J.norm (meridianField J μ p) = 0 := by
  obtain ⟨_, _, hr⟩ := hp
  constructor
  · rw [meridianField_eq_spectral, hr]
    module
  · rw [norm_meridianField, hr]
    ring

/-- Every interior point `InInterior p` has strictly positive quadratic residual `J.norm > 0`
(both Jordan eigenvalues strictly positive when `r ≥ 0`, with `λ₋ = 1 - h - r > 0`). -/
theorem inInterior_norm_pos (p : Obelisk.Pt ℝ Θ) (hp : Obelisk.InInterior p) :
    0 < J.norm (meridianField J μ p) := by
  obtain ⟨_, _, hr0, hlt⟩ := hp
  rw [norm_meridianField]
  nlinarith

/-- Every two-setpoint exterior cell `IsCell p` has non-positive quadratic residual `J.norm ≤ 0`
(`λ₋ = 1 - h - r ≤ 0` and `λ₊ = 1 - h + r > 0`). -/
theorem isCell_norm_nonpos (p : Obelisk.Pt ℝ Θ) (hp : Obelisk.IsCell p) :
    J.norm (meridianField J μ p) ≤ 0 := by
  have hc := (Obelisk.ThreeOrders.cell_iff p).mp hp
  simp only [Obelisk.ThreeOrders.x_eq, Obelisk.ThreeOrders.y_eq] at hc
  rw [norm_meridianField]
  nlinarith

/-- Every strict exterior cell `InStrictExterior p` (`1 - h < r ≤ 1`, `0 ≤ h < 1`) lands directly
in `Obelisk.Substrate.Exterior J` (opposite-sign spectral eigenvalues `λ₊ > 0 > λ₋`). -/
theorem inStrictExterior_to_substrate_exterior (p : Obelisk.Pt ℝ Θ)
    (hp : Obelisk.InStrictExterior p) :
    Exterior J (meridianField J μ p) := by
  obtain ⟨hh0, hh1, hlt, hr1⟩ := hp
  refine ⟨μ.dir p.θ, 1 - p.h + p.r, 1 - p.h - p.r,
    μ.trace_zero p.θ, μ.unit_form p.θ, by linarith, by linarith,
    meridianField_eq_spectral J μ p⟩

/-- Concrete `Spin3` meridian direction circle `θ ↦ (0, cos θ, sin θ)` inhabiting
`MeridianDirections spin3Law ℝ`. -/
def spin3CircleDir : MeridianDirections spin3Law ℝ where
  dir θ := (0, Real.cos θ, Real.sin θ)
  trace_zero _ := rfl
  unit_form θ := by
    have hself : form spin3Law (0, Real.cos θ, Real.sin θ) (0, Real.cos θ, Real.sin θ) =
        -spin3Law.norm (0, Real.cos θ, Real.sin θ) := form_self spin3Law _
    rw [hself]
    change -(0 ^ 2 - (Real.cos θ ^ 2 + Real.sin θ ^ 2)) = 1
    nlinarith [Real.cos_sq_add_sin_sq θ]

/-- Concrete `Spin3` non-vacuity check: `Obelisk.swap` on `Pt ℝ ℝ` equals Jordan multiplication
by `(0, cos θ, sin θ)` in `spin3Law`. -/
theorem spin3_swap_eq_mul (p : Obelisk.Pt ℝ ℝ) :
    meridianField spin3Law spin3CircleDir (Obelisk.swap p) =
      spin3Law.mul (0, Real.cos p.θ, Real.sin p.θ)
        (meridianField spin3Law spin3CircleDir p) :=
  meridianField_swap_eq_mul spin3Law spin3CircleDir p

end PrimitivesBridge

section CrossMeridianNoGo

/-- The `ℓ₁` (square-pyramid) planewise square map on `ℝ × ℝ × ℝ`:
`(α, u₁, u₂) ↦ (α² + (|u₁| + |u₂|)², 2 α u₁, 2 α u₂)`. -/
def l1PlanewiseSquare (x : Spin3) : Spin3 :=
  (x.1 ^ 2 + (|x.2.1| + |x.2.2|) ^ 2, 2 * x.1 * x.2.1, 2 * x.1 * x.2.2)

/-- `l1PlanewiseSquare` satisfies the rank-2 subspace square condition
`l1PlanewiseSquare x ∈ ℝ e + ℝ x` everywhere on `ℝ³` (with `e = (1, 0, 0)`). -/
theorem l1PlanewiseSquare_in_span (x : Spin3) :
    l1PlanewiseSquare x =
      (2 * x.1) • x + ((|x.2.1| + |x.2.2|) ^ 2 - x.1 ^ 2) • spin3Law.e := by
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · simp [l1PlanewiseSquare, spin3Law]; ring
  · simp [l1PlanewiseSquare, spin3Law]
  · simp [l1PlanewiseSquare, spin3Law]

/-- On each coordinate meridian plane (`u₂ = 0` or `u₁ = 0`), `l1PlanewiseSquare` coincides
identically with the Euclidean `spin3Law` square. -/
theorem l1PlanewiseSquare_agrees_on_axes (α r : ℝ) :
    l1PlanewiseSquare (α, r, 0) = spin3Law.mul (α, r, 0) (α, r, 0) ∧
      l1PlanewiseSquare (α, 0, r) = spin3Law.mul (α, 0, r) (α, 0, r) := by
  refine ⟨Prod.ext ?_ (Prod.ext ?_ ?_), Prod.ext ?_ (Prod.ext ?_ ?_)⟩
  · simp [l1PlanewiseSquare, spin3Law, sq_abs]; ring
  · simp [l1PlanewiseSquare, spin3Law]; ring
  · simp [l1PlanewiseSquare, spin3Law]
  · simp [l1PlanewiseSquare, spin3Law, sq_abs]; ring
  · simp [l1PlanewiseSquare, spin3Law]
  · simp [l1PlanewiseSquare, spin3Law]; ring

/-- Across orthogonal meridians `u = (0, 1, 0)` and `v = (0, 0, 1)`, `l1PlanewiseSquare` violates
the parallelogram law (`8 ≠ 4` in the unit component). -/
theorem l1PlanewiseSquare_not_parallelogram :
    l1PlanewiseSquare ((0, 1, 0) + (0, 0, 1)) +
        l1PlanewiseSquare ((0, 1, 0) - (0, 0, 1)) ≠
      (2 : ℝ) • l1PlanewiseSquare (0, 1, 0) +
        (2 : ℝ) • l1PlanewiseSquare (0, 0, 1) := by
  intro h
  have h1 := congrArg Prod.fst h
  norm_num [l1PlanewiseSquare] at h1

/-- **Cross-Meridian Bilinearity No-Go**:
No bilinear product `mul : Spin3 → Spin3 → Spin3` has square map `fun x => mul x x` equal to
`l1PlanewiseSquare`, even though `l1PlanewiseSquare` satisfies `sq x ∈ ℝ e + ℝ x` globally and
matches `spin3Law` on the coordinate meridian planes. -/
theorem no_bilinear_mul_for_l1PlanewiseSquare
    (mul : Spin3 → Spin3 → Spin3)
    (hadd_l : ∀ x y z, mul (x + y) z = mul x z + mul y z)
    (hadd_r : ∀ x y z, mul x (y + z) = mul x y + mul x z)
    (hsmul_l : ∀ (c : ℝ) x y, mul (c • x) y = c • mul x y)
    (hsmul_r : ∀ (c : ℝ) x y, mul x (c • y) = c • mul x y) :
    (fun x => mul x x) ≠ l1PlanewiseSquare := by
  intro hsq
  apply l1PlanewiseSquare_not_parallelogram
  have app : ∀ z, l1PlanewiseSquare z = mul z z := fun z => (congrFun hsq z).symm
  rw [app, app, app, app]
  have hneg_l : ∀ x y, mul (-x) y = -mul x y := fun x y => by
    calc
      mul (-x) y = mul ((-1 : ℝ) • x) y := by rw [neg_one_smul]
      _ = (-1 : ℝ) • mul x y := hsmul_l (-1) x y
      _ = -mul x y := neg_one_smul _ _
  have hneg_r : ∀ x y, mul x (-y) = -mul x y := fun x y => by
    calc
      mul x (-y) = mul x ((-1 : ℝ) • y) := by rw [neg_one_smul]
      _ = (-1 : ℝ) • mul x y := hsmul_r (-1) x y
      _ = -mul x y := neg_one_smul _ _
  let u : Spin3 := (0, 1, 0)
  let v : Spin3 := (0, 0, 1)
  change mul (u + v) (u + v) + mul (u - v) (u - v) = (2 : ℝ) • mul u u + (2 : ℝ) • mul v v
  rw [sub_eq_add_neg, hadd_l, hadd_l, hadd_r, hadd_r, hadd_r, hadd_r,
    hneg_l, hneg_l, hneg_r, hneg_r, neg_neg]
  module

end CrossMeridianNoGo

end

end Obelisk.Substrate
