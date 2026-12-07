import Mathlib

/-! **Carried into v6** from obelisk-v3 `lean/Mathlib/ObeliskMathlib/Acquisition.lean` (Lean 4.34, Mathlib v4.34.0). Namespaces `Obelisk` and `ObeliskMathlib` are renamed `ObeliskV3` and `ObeliskV3M`; imports point here. Proofs unchanged except where the newer Mathlib and Lean needed a local fix. v3 has its own geometry (`ObeliskV6.Analysis.V3.Canon`); nothing here is stated on the primitives of `Obelisk/Primitives.lean`. Record labels such as `R-026` are v3's. -/


/-!
# Acquisition scalars

Algebra of `theory/acquisition/coactivity-overhead-bound.md`,
`theory/acquisition/probability-fold.md`, `theory/acquisition/full-pair-ceiling.md`,
`theory/acquisition/sharp-coactivity-asymptotic.md`, and
`theory/acquisition/temporal-fold.md`.

Proved here, with no `sorry`:

* the sharp constant `c_∞ = (3 + 2√2) / 4`, as the maximum of `(1 + t)² / (1 + t²)²`;
* the scalar spectral gap from the compression budget in `theory/acquisition/negative-eigenvalue-floor.md`;
* the scalar cubic interpolation and tail comparison in `theory/acquisition/small-gap-ratio.md`;
* the two-mode factor `ρ² ≤ 1 + η²` and the slope bound `x (log φ)' ≤ 1/2`;
* the stationary covariance `(p, q)` of the temporal fold, and `κ(1/5) < 0`;
* the disk inequality and the declared-plane ratio `≤ 1/m + 1/(1 + m) < 2 + η²`;
* the three-mode rational certificate: the closed forms at `η = 5`, `s² = 1/200`
  satisfy the strict spectral comparison that forces the ratio above `26`;
* the additive sandwich: a quantity at most `2`, and at least a branch that tends to `2`,
  tends to `2`; any constant below `2` is eventually beaten; `2 − 4√2/η` tends to `2`;
  `(η² + 2) / η²` tends to `1`, and `c_∞ > 1`;
* the Theorem 4l damping-wall soft-mode moment identity, the inverse-mean bound `μ ≤ η / 2`,
  the physical floor `(η c_max − 1)² ≥ 5` and `η c_max ≥ 1 + √5`, and the exclusion of the
  relaxed 4k witness `η c_max = 3`;
* finite-dimensional operator steps for the calibrated `1 + η²` threshold (`small-gap-ratio.md`:
  complex resolvent Frobenius bound, spectral cube lower bound, and both ratio bounds `R ≤ R_q ≤ 1 + η²`)
  and the full-pair `η² + 2` ceiling (`full-pair-ceiling.md`: symmetric pair inequality,
  common-power trace lower bound `c ≥ ((K + 2) / 3) Tr X³ + (L / 3)(2 − K t)`, and spectral cube tail).

The Bernstein cofactor chart that identifies the resolvent matrix with `R < η² + 2` stays in
`test_full_pair_ceiling.py`. What is proved here is the scalar consequence: the joint estimate
implies the ceiling, the coactivity constant is sharp, and any family squeezed under `η² + 2`
and above a branch whose excess tends to `2` has supremum excess tending to `2`. The quadratic
cost remains: `(η² + 2) / η²` tends to `1`, not to `0`.
-/

namespace ObeliskV3M.Acquisition

lemma sq_sqrt_two : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)

/-! ## Sharp constant -/

private lemma cInf_factor (t s : ℝ) (hs : s ^ 2 = 2) :
    (3 + 2 * s) * (1 + t ^ 2) ^ 2 - 4 * (1 + t) ^ 2
      = ((3 + 2 * s) * t ^ 2 + (2 + 2 * s) * t + (5 + 4 * s)) * (t - (s - 1)) ^ 2 := by
  have h3 : s ^ 3 = 2 * s := by
    calc
      s ^ 3 = s ^ 2 * s := by ring
      _ = 2 * s := by rw [hs]
  apply sub_eq_zero.mp
  ring_nf
  rw [hs, h3]
  ring

private lemma cInf_disc (s : ℝ) (hs : s ^ 2 = 2) :
    (2 + 2 * s) ^ 2 - 4 * (3 + 2 * s) * (5 + 4 * s) = -112 - 80 * s := by
  ring_nf
  rw [hs]
  ring

private lemma cInf_quad_pos (t s : ℝ) (hs : s ^ 2 = 2) (hs0 : 0 ≤ s) :
    0 < (3 + 2 * s) * t ^ 2 + (2 + 2 * s) * t + (5 + 4 * s) := by
  have hdisc : (2 + 2 * s) ^ 2 - 4 * (3 + 2 * s) * (5 + 4 * s) < 0 := by
    rw [cInf_disc s hs]
    have : 0 < 112 + 80 * s := by positivity
    linarith
  set a : ℝ := 3 + 2 * s
  set b : ℝ := 2 + 2 * s
  set c : ℝ := 5 + 4 * s
  have ha : 0 < a := by positivity
  have h4 : 0 < 4 * a := by positivity
  have hcomp :
      4 * a * (a * t ^ 2 + b * t + c) = (2 * a * t + b) ^ 2 - (b ^ 2 - 4 * a * c) := by
    ring
  have hneg : b ^ 2 - 4 * a * c < 0 := by simpa [a, b, c] using hdisc
  have hpos : 0 < (2 * a * t + b) ^ 2 - (b ^ 2 - 4 * a * c) := by
    have : 0 ≤ (2 * a * t + b) ^ 2 := sq_nonneg _
    linarith
  have : 0 < 4 * a * (a * t ^ 2 + b * t + c) := by simpa [hcomp] using hpos
  exact (mul_pos_iff_of_pos_left h4).mp this

/-- `(1 + t)² / (1 + t²)²` never exceeds `(3 + 2√2) / 4`, and it meets that value at `t = √2 - 1`. -/
theorem cInf_ratio (t : ℝ) :
    (1 + t) ^ 2 / (1 + t ^ 2) ^ 2 ≤ (3 + 2 * Real.sqrt 2) / 4 := by
  set s : ℝ := Real.sqrt 2
  have hs : s ^ 2 = 2 := sq_sqrt_two
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hden : 0 < (1 + t ^ 2) ^ 2 := by positivity
  have hfac := cInf_factor t s hs
  have hquad := cInf_quad_pos t s hs hs0
  have hlin : 0 ≤ (t - (s - 1)) ^ 2 := sq_nonneg _
  have hprod : 0 ≤ ((3 + 2 * s) * t ^ 2 + (2 + 2 * s) * t + (5 + 4 * s)) * (t - (s - 1)) ^ 2 :=
    mul_nonneg (le_of_lt hquad) hlin
  have hineq : 4 * (1 + t) ^ 2 ≤ (3 + 2 * s) * (1 + t ^ 2) ^ 2 := by linarith
  rw [div_le_iff₀ hden]
  linarith

theorem cInf_attained :
    (1 + (Real.sqrt 2 - 1)) ^ 2 / (1 + (Real.sqrt 2 - 1) ^ 2) ^ 2
      = (3 + 2 * Real.sqrt 2) / 4 := by
  set s : ℝ := Real.sqrt 2
  have hs : s ^ 2 = 2 := sq_sqrt_two
  have hfac := cInf_factor (s - 1) s hs
  have hzero : (s - 1) - (s - 1) = 0 := sub_self _
  have hnum : 4 * (1 + (s - 1)) ^ 2 = (3 + 2 * s) * (1 + (s - 1) ^ 2) ^ 2 := by
    have := hfac
    simp only [hzero, zero_pow, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, mul_zero, sub_eq_zero] at this
    linarith
  have hden : (1 + (s - 1) ^ 2) ^ 2 ≠ 0 := by positivity
  field_simp [hden]
  linarith

/-! ## Two modes -/

/-- The logarithmic slope of `φ` stays at most `1/2` on `[0, 1)`. -/
theorem phi_log_slope_le (x μ : ℝ) (hx : 0 ≤ x) (hx1 : x < 1) (hμ : 0 ≤ μ) :
    x / (1 + x) - 2 * x ^ 2 / (1 + x ^ 2)
        + μ * x * ((1 - 2 * x) + μ * (1 - x) ^ 2)
          / ((1 + μ * (1 - x)) * (1 + μ * (1 - x ^ 2)))
      ≤ 1 / 2 := by
  have hx1' : 0 < 1 + x := by linarith
  have hx2 : 0 < 1 + x ^ 2 := by positivity
  have hd1 : 0 < 1 + μ * (1 - x) := by nlinarith
  have hd2 : 0 < 1 + μ * (1 - x ^ 2) := by nlinarith
  have hden : 0 < (1 + μ * (1 - x)) * (1 + μ * (1 - x ^ 2)) := mul_pos hd1 hd2
  -- The μ term is at most `x / (1 + x)`.
  have hμle :
      μ * x * ((1 - 2 * x) + μ * (1 - x) ^ 2) / ((1 + μ * (1 - x)) * (1 + μ * (1 - x ^ 2)))
        ≤ x / (1 + x) := by
    rw [div_le_div_iff₀ hden hx1']
    have hgap : (1 + μ * (1 - x)) * (1 + μ * (1 - x ^ 2))
        - μ * (1 + x) * ((1 - 2 * x) + μ * (1 - x) ^ 2) = 1 + μ * (1 + x ^ 2) := by
      ring
    have hpos : 0 ≤ 1 + μ * (1 + x ^ 2) := by positivity
    nlinarith [hgap]
  have hrest : x / (1 + x) - 2 * x ^ 2 / (1 + x ^ 2) + x / (1 + x)
      = 2 * x * (1 - x) / ((1 + x) * (1 + x ^ 2)) := by
    field_simp
    ring
  have hhalf : 2 * x * (1 - x) / ((1 + x) * (1 + x ^ 2)) ≤ 1 / 2 := by
    have hden' : 0 < (1 + x) * (1 + x ^ 2) := mul_pos hx1' hx2
    rw [div_le_iff₀ hden']
    -- `4 x (1 - x) ≤ (1 + x) (1 + x²)`, i.e. `0 ≤ (1 - x)³ + 2 x² (1 + x)`.
    have : 0 ≤ (1 - x) ^ 3 + 2 * x ^ 2 * (1 + x) := by positivity
    linarith
  linarith

theorem phi_at_zero (μ : ℝ) (hμ : 0 ≤ μ) :
    (1 + (0 : ℝ)) * (1 + μ * (1 - 0 ^ 2)) / ((1 + 0 ^ 2) * (1 + μ * (1 - 0))) = 1 := by
  have hden : (1 + μ * (1 - (0 : ℝ))) ≠ 0 := by
    have : 0 < 1 + μ := by positivity
    simpa using this.ne'
  field_simp
  ring

theorem rho_sq_le {k η a b : ℝ} (hk : 0 < k) (hdiam : a ^ 2 + b ^ 2 ≤ η ^ 2) :
    1 + b ^ 2 / (k ^ 2 + a ^ 2) ≤ 1 + η ^ 2 / k ^ 2 := by
  have hden : 0 < k ^ 2 + a ^ 2 := by positivity
  have hk2 : 0 < k ^ 2 := by positivity
  have hnum : k ^ 2 + a ^ 2 + b ^ 2 ≤ k ^ 2 + η ^ 2 := by linarith
  have h1 : (k ^ 2 + a ^ 2 + b ^ 2) / (k ^ 2 + a ^ 2) ≤ (k ^ 2 + η ^ 2) / (k ^ 2 + a ^ 2) := by
    exact div_le_div_of_nonneg_right hnum hden.le
  have h2 : (k ^ 2 + η ^ 2) / (k ^ 2 + a ^ 2) ≤ (k ^ 2 + η ^ 2) / k ^ 2 := by
    have hη : 0 ≤ k ^ 2 + η ^ 2 := by positivity
    exact div_le_div_of_nonneg_left hη hk2 (by nlinarith)
  have hid : 1 + b ^ 2 / (k ^ 2 + a ^ 2) = (k ^ 2 + a ^ 2 + b ^ 2) / (k ^ 2 + a ^ 2) := by
    field_simp
  have hid2 : (k ^ 2 + η ^ 2) / k ^ 2 = 1 + η ^ 2 / k ^ 2 := by
    field_simp
  linarith

/-- The Pauli solution of the two-mode Lyapunov system. -/
theorem two_mode_coefficients (a b g : ℝ) (hΔ : (1 + a ^ 2 + b ^ 2) - g ^ 2 * (1 + a ^ 2) ≠ 0) :
    let σa := 1 + a ^ 2
    let S := 1 + a ^ 2 + b ^ 2
    let Δ := S - g ^ 2 * σa
    let c0 := S / Δ
    let cz := g * σa / Δ
    let cy := -b * cz / σa
    let cx := a * b * cz / σa
    c0 - g * cz = 1 ∧ cx + a * cy = 0 ∧ cy - a * cx + b * cz = 0 ∧ cz - g * c0 - b * cy = 0 := by
  intro σa S Δ c0 cz cy cx
  have hσ : σa ≠ 0 := by
    dsimp [σa]
    nlinarith [sq_nonneg a]
  have hΔ' : Δ ≠ 0 := by
    simpa [Δ, S, σa] using hΔ
  refine ⟨?_, ?_, ?_, ?_⟩
  · dsimp [c0, cz]
    field_simp [hΔ']
    rfl
  · dsimp [cx, cy]
    field_simp [hσ]
    ring
  · dsimp [cx, cy, cz, σa]
    field_simp [hσ]
    ring
  · dsimp [cy, cz, c0, Δ, S, σa]
    field_simp [hΔ', hσ]
    ring

/-! ## Disk and declared plane -/

theorem disk_scalar {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hs : x + y ≤ 1) :
    (x - y) ^ 2 + (Real.sqrt (x * (1 - x)) + Real.sqrt (y * (1 - y))) ^ 2 ≤ 1 := by
  have hx1 : x ≤ 1 := by linarith
  have hy1 : y ≤ 1 := by linarith
  have hxnn : 0 ≤ x * (1 - x) := by nlinarith
  have hynn : 0 ≤ y * (1 - y) := by nlinarith
  have hprod : 0 ≤ x * (1 - x) * (y * (1 - y)) := mul_nonneg hxnn hynn
  have hexp :
      (Real.sqrt (x * (1 - x)) + Real.sqrt (y * (1 - y))) ^ 2
        = x * (1 - x) + y * (1 - y)
          + 2 * Real.sqrt (x * (1 - x) * (y * (1 - y))) := by
    rw [add_sq, Real.sq_sqrt hxnn, Real.sq_sqrt hynn]
    have hmul : Real.sqrt (x * (1 - x)) * Real.sqrt (y * (1 - y))
        = Real.sqrt ((x * (1 - x)) * (y * (1 - y))) := (Real.sqrt_mul hxnn _).symm
    have hpair : 2 * Real.sqrt (x * (1 - x)) * Real.sqrt (y * (1 - y))
        = 2 * Real.sqrt ((x * (1 - x)) * (y * (1 - y))) := by
      rw [mul_assoc, hmul]
    linarith
  set s0 : ℝ := x + y
  set u : ℝ := 4 * x * y
  have hu0 : 0 ≤ u := by dsimp [u]; positivity
  have h1s : 0 ≤ 1 - s0 := by dsimp [s0]; linarith
  have hsq :
      (x - y) ^ 2 + x * (1 - x) + y * (1 - y) = s0 - u / 2 := by
    dsimp [s0, u]
    ring
  have hrad : u * (u + 4 * (1 - s0)) = 4 ^ 2 * (x * (1 - x) * (y * (1 - y))) := by
    dsimp [u, s0]
    ring
  have hsqrt :
      Real.sqrt (u * (u + 4 * (1 - s0))) = 4 * Real.sqrt (x * (1 - x) * (y * (1 - y))) := by
    rw [hrad, Real.sqrt_mul (by positivity), Real.sqrt_sq (by norm_num)]
  have hbound : Real.sqrt (u * (u + 4 * (1 - s0))) ≤ u + 2 * (1 - s0) := by
    have hnn : 0 ≤ u + 2 * (1 - s0) := by linarith
    rw [Real.sqrt_le_left hnn]
    have : 0 ≤ 4 * (1 - s0) ^ 2 := by positivity
    nlinarith
  have hcross :
      2 * Real.sqrt (x * (1 - x) * (y * (1 - y)))
        = Real.sqrt (u * (u + 4 * (1 - s0))) / 2 := by
    rw [hsqrt]
    ring
  linarith [hexp, hsq, hcross, hbound]

theorem declared_plane_trig {m φ : ℝ} (hm : 0 < m) :
    2 * (1 + Real.sin φ) / (1 + 2 * m - Real.cos φ) ≤ 1 / m + 1 / (1 + m) := by
  have hcos : Real.cos φ ≤ 1 := Real.cos_le_one _
  have hden : 0 < 1 + 2 * m - Real.cos φ := by linarith
  have hm1 : 0 < m * (1 + m) := by nlinarith
  set A : ℝ := 1 + 2 * m
  set B : ℝ := 2 * m * (1 + m)
  have hA : 0 < A := by dsimp [A]; linarith
  have hB : 0 < B := by dsimp [B]; nlinarith
  have hshift : A ^ 2 - 2 * B = 1 := by dsimp [A, B]; ring
  have hsquare : (A ^ 2 - B) ^ 2 = A ^ 2 + B ^ 2 := by
    have : (A ^ 2 - B) ^ 2 - (A ^ 2 + B ^ 2) = A ^ 2 * (A ^ 2 - 2 * B) - A ^ 2 := by ring
    linarith
  have hpos : 0 ≤ A ^ 2 - B := by nlinarith [sq_nonneg A, sq_nonneg B, hshift]
  have hCauchy : A * Real.cos φ + B * Real.sin φ ≤ A ^ 2 - B := by
    have hcs : Real.cos φ ^ 2 + Real.sin φ ^ 2 = 1 := Real.cos_sq_add_sin_sq φ
    have hsq : (A * Real.cos φ + B * Real.sin φ) ^ 2 ≤ A ^ 2 + B ^ 2 := by
      nlinarith [sq_nonneg (A * Real.sin φ - B * Real.cos φ), hcs]
    rw [← hsquare] at hsq
    have habs : |A * Real.cos φ + B * Real.sin φ| ≤ A ^ 2 - B :=
      abs_le_of_sq_le_sq hsq hpos
    exact (le_abs_self _).trans habs
  have hsum : 1 / m + 1 / (1 + m) = (1 + 2 * m) / (m * (1 + m)) := by
    field_simp
    ring
  have hclear : 2 * (1 + Real.sin φ) * (m * (1 + m))
      ≤ (1 + 2 * m) * (1 + 2 * m - Real.cos φ) := by
    have hBid : B = 2 * (m * (1 + m)) := by dsimp [B]; ring
    have : B * (1 + Real.sin φ) ≤ A * (A - Real.cos φ) := by
      dsimp [A]
      linarith
    linarith
  rw [hsum, div_le_div_iff₀ hden (by nlinarith : 0 < m * (1 + m))]
  exact hclear

theorem one_over_m_mono {m t : ℝ} (hm : 0 < m) (ht : m ≤ t) :
    1 / t + 1 / (1 + t) ≤ 1 / m + 1 / (1 + m) := by
  have ht0 : 0 < t := by linarith [hm]
  have : 0 ≤ (t - m) / (m * t) + (t - m) / ((1 + m) * (1 + t)) := by
    have h1 : 0 ≤ (t - m) / (m * t) := by
      apply div_nonneg <;> nlinarith
    have h2 : 0 ≤ (t - m) / ((1 + m) * (1 + t)) := by
      apply div_nonneg <;> nlinarith
    linarith
  have hid :
      (1 / m + 1 / (1 + m)) - (1 / t + 1 / (1 + t))
        = (t - m) / (m * t) + (t - m) / ((1 + m) * (1 + t)) := by
    field_simp
    ring
  linarith

theorem declared_plane_ceiling {m s : ℝ} (_hm : 0 < m) (hs : 1 ≤ s) (hfloor : 1 / s ≤ m) :
    1 / m + 1 / (1 + m) ≤ s + s / (1 + s) ∧ s + s / (1 + s) < s + 1 := by
  have hs0 : 0 < s := by linarith
  have hrec : 0 < 1 / s := by positivity
  have hmono := one_over_m_mono hrec hfloor
  have hat : 1 / (1 / s) + 1 / (1 + 1 / s) = s + s / (1 + s) := by
    field_simp
    ring
  have hstrict : s + s / (1 + s) < s + 1 := by
    have : s / (1 + s) < 1 := by
      rw [div_lt_one (by linarith : 0 < 1 + s)]
      linarith
    linarith
  have hbound : 1 / m + 1 / (1 + m) ≤ s + s / (1 + s) := by
    rw [← hat]
    exact hmono
  exact ⟨hbound, hstrict⟩

/-! ## Temporal fold -/

theorem stationary_covariance (k g : ℝ) (hgap : k ^ 2 ≠ g ^ 2) :
    let p := k / (2 * (k ^ 2 - g ^ 2))
    let q := g / (2 * (k ^ 2 - g ^ 2))
    2 * k * p - 2 * g * q = 1 ∧ 2 * k * q - 2 * g * p = 0 := by
  intro p q
  refine ⟨?_, ?_⟩
  · dsimp [p, q]
    field_simp
  · dsimp [p, q]
    field_simp
    ring

theorem stationary_diagonal_even (k g : ℝ) (_hgap : k ^ 2 ≠ g ^ 2) :
    k / (2 * (k ^ 2 - g ^ 2)) = k / (2 * (k ^ 2 - (-g) ^ 2)) := by
  ring

/-- The off-diagonal is odd, `q(k, -g) = -q(k, g)`, the companion of `stationary_diagonal_even`
(`temporal-fold.md`). -/
theorem stationary_offdiagonal_odd (k g : ℝ) (_hgap : k ^ 2 ≠ g ^ 2) :
    (-g) / (2 * (k ^ 2 - (-g) ^ 2)) = - (g / (2 * (k ^ 2 - g ^ 2))) := by
  ring

noncomputable def kappaWitness : ℝ :=
  -Real.exp (-1) * Real.sin 1 *
    (Real.sinh (1 / 5) * 25 / (73 * Real.sqrt 2) + Real.cosh (1 / 5) * 5 / 73)

theorem kappaWitness_neg : kappaWitness < 0 := by
  unfold kappaWitness
  have hexp : 0 < Real.exp (-1) := Real.exp_pos _
  have hsin : 0 < Real.sin 1 :=
    Real.sin_pos_of_pos_of_lt_pi (by norm_num) (lt_of_lt_of_le (by norm_num) Real.two_le_pi)
  have hsh : 0 < Real.sinh ((1 : ℝ) / 5) := (Real.sinh_pos_iff).2 (by norm_num)
  have hch : 0 < Real.cosh ((1 : ℝ) / 5) := by positivity
  have hsqrt : 0 < Real.sqrt 2 := Real.sqrt_pos.2 (by norm_num)
  have hterm1 : 0 < Real.sinh (1 / 5) * 25 / (73 * Real.sqrt 2) := by positivity
  have hterm2 : 0 ≤ Real.cosh (1 / 5) * 5 / 73 := by positivity
  have hsum : 0 < Real.sinh (1 / 5) * 25 / (73 * Real.sqrt 2) + Real.cosh (1 / 5) * 5 / 73 := by
    linarith
  have hprod : 0 < Real.exp (-1) * Real.sin 1 *
      (Real.sinh (1 / 5) * 25 / (73 * Real.sqrt 2) + Real.cosh (1 / 5) * 5 / 73) := by
    positivity
  linarith

/-! ## Three-mode certificate and the trace comparison -/

theorem witness_trace :
    (2 : ℚ) * (199 / 200) / (1 + 5 ^ 2) + 8 * (1 / 200) / (4 + 5 ^ 2) = 235 / 3016 := by
  norm_num

theorem witness_total_sq :
    (9 : ℚ) * (199 / 200) * (1 / 200) ^ 2 * 5 ^ 6 / ((1 + 5 ^ 2) ^ 2 * (4 + 5 ^ 2) ^ 2)
      = 1791 / 291080192 := by
  norm_num

theorem witness_det_sq :
    (16 : ℚ) * (199 / 200) * (1 / 200) ^ 2 * 5 ^ 6 / ((1 + 5 ^ 2) ^ 2 * (4 + 5 ^ 2) ^ 4)
      = 199 / 15299902592 := by
  norm_num

theorem witness_gap :
    let S : ℚ := 235 / 3016
    let tr2 : ℚ := 1791 / 291080192
    let det2 : ℚ := 199 / 15299902592
    let yStar : ℚ := (26 / 4) * (S ^ 2 + tr2)
    S / 2 < yStar ∧ yStar * (yStar - S / 2) ^ 2 < det2 ∧ 4 * yStar / (S ^ 2 + tr2) = 26 := by
  intro S tr2 det2 yStar
  refine ⟨?_, ?_, ?_⟩ <;> dsimp [S, tr2, det2, yStar] <;> norm_num

theorem traceless_radius {a b c : ℝ} (hsum : a + b + c = 0) (hb : |b| ≤ |a|) (hc : |c| ≤ |a|) :
    let S := a ^ 2 + b ^ 2 + c ^ 2
    a * b * c = a * (a ^ 2 - S / 2) ∧ S / 2 ≤ a ^ 2 := by
  intro S
  have hpair : b + c = -a := by linarith
  have hsq : (b + c) ^ 2 = b ^ 2 + c ^ 2 + 2 * b * c := by ring
  have hpairSq : a ^ 2 = (b + c) ^ 2 := by rw [hpair]; ring
  have hbc : a ^ 2 - b ^ 2 - c ^ 2 = 2 * b * c := by nlinarith [hsq, hpairSq]
  have hid : a * b * c = a * (a ^ 2 - S / 2) := by
    have : a ^ 2 - S / 2 = b * c := by dsimp [S]; linarith
    rw [this]
    ring
  have hge : S / 2 ≤ a ^ 2 := by
    by_cases ha : 0 ≤ a
    · have hb0 : b ≤ 0 := by
        by_contra h
        have hbpos : 0 < b := lt_of_not_ge h
        have hcneg : c < 0 := by linarith
        have hcabs : |c| = a + b := by
          rw [abs_of_neg hcneg]
          linarith
        have : |a| < |c| := by
          rw [abs_of_nonneg ha, hcabs]
          linarith
        exact not_lt_of_ge hc this
      have hc0 : c ≤ 0 := by
        by_contra h
        have hcpos : 0 < c := lt_of_not_ge h
        have hbneg : b < 0 := by linarith
        have hbabs : |b| = a + c := by
          rw [abs_of_neg hbneg]
          linarith
        have : |a| < |b| := by
          rw [abs_of_nonneg ha, hbabs]
          linarith
        exact not_lt_of_ge hb this
      have hprod : 0 ≤ b * c := mul_nonneg_of_nonpos_of_nonpos hb0 hc0
      have : a ^ 2 - S / 2 = b * c := by dsimp [S]; linarith
      linarith
    · have hb0 : 0 ≤ b := by
        by_contra h
        have hbneg : b < 0 := lt_of_not_ge h
        have hcpos : 0 < c := by linarith
        have hcabs : |c| = -a - b := by
          rw [abs_of_pos hcpos]
          linarith
        have haabs : |a| = -a := abs_of_neg (lt_of_not_ge ha)
        have : |a| < |c| := by
          rw [haabs, hcabs]
          linarith
        exact not_lt_of_ge hc this
      have hc0 : 0 ≤ c := by
        by_contra h
        have hcneg : c < 0 := lt_of_not_ge h
        have hbpos : 0 < b := by linarith
        have hbabs : |b| = -a - c := by
          rw [abs_of_pos hbpos]
          linarith
        have haabs : |a| = -a := abs_of_neg (lt_of_not_ge ha)
        have : |a| < |b| := by
          rw [haabs, hbabs]
          linarith
        exact not_lt_of_ge hb this
      have hprod : 0 ≤ b * c := mul_nonneg hb0 hc0
      have : a ^ 2 - S / 2 = b * c := by dsimp [S]; linarith
      linarith
  exact ⟨hid, hge⟩

theorem ratio_from_square {S tr2 yStar y : ℝ}
    (hS : 0 ≤ S) (hyStar : S / 2 ≤ yStar) (hy : S / 2 ≤ y)
    (hstrict : yStar * (yStar - S / 2) ^ 2 < y * (y - S / 2) ^ 2)
    (hden : 0 < S ^ 2 + tr2)
    (hscale : 4 * yStar / (S ^ 2 + tr2) = 26) :
    26 < 4 * y / (S ^ 2 + tr2) := by
  have hlt : yStar < y := by
    set z : ℝ := y - S / 2
    set w : ℝ := yStar - S / 2
    have hz : 0 ≤ z := by dsimp [z]; linarith
    have hw : 0 ≤ w := by dsimp [w]; linarith
    have hzid : y * z ^ 2 = z ^ 3 + (S / 2) * z ^ 2 := by dsimp [z]; ring
    have hwid : yStar * w ^ 2 = w ^ 3 + (S / 2) * w ^ 2 := by dsimp [w]; ring
    by_contra h
    have hyx : y ≤ yStar := le_of_not_gt h
    have hzw : z ≤ w := by dsimp [z, w]; linarith
    have hmono : y * z ^ 2 ≤ yStar * w ^ 2 := by
      rw [hzid, hwid]
      have hz3 : z ^ 3 ≤ w ^ 3 := by
        have hdiff : w ^ 3 - z ^ 3 = (w - z) * (w ^ 2 + w * z + z ^ 2) := by ring
        have hnn : 0 ≤ (w - z) * (w ^ 2 + w * z + z ^ 2) :=
          mul_nonneg (by linarith) (by nlinarith)
        linarith
      have hz2 : z ^ 2 ≤ w ^ 2 := by nlinarith
      have hmul : (S / 2) * z ^ 2 ≤ (S / 2) * w ^ 2 :=
        mul_le_mul_of_nonneg_left hz2 (by linarith)
      linarith
    have hstrict' : yStar * w ^ 2 < y * z ^ 2 := by
      simpa [w, z] using hstrict
    exact lt_irrefl _ (lt_of_lt_of_le hstrict' hmono)
  have hy0 : 0 ≤ yStar := by linarith
  have : 4 * yStar < 4 * y := by linarith
  rw [← hscale]
  exact div_lt_div_of_pos_right this hden

/-- Cauchy–Schwarz turns the joint estimate into `4 λ² ≤ (K + 1) (a² + q²)`. -/
theorem joint_estimate_implies_ceiling {K a q : ℝ} (hK : 0 ≤ K) :
    (|a| + Real.sqrt K * |q|) ^ 2 ≤ (K + 1) * (a ^ 2 + q ^ 2) := by
  have hsq : (|a| + Real.sqrt K * |q|) ^ 2 ≤ (1 + K) * (|a| ^ 2 + |q| ^ 2) := by
    -- `(x + √K y)² ≤ (1 + K) (x² + y²)` for `x, y ≥ 0`.
    have hx : 0 ≤ |a| := abs_nonneg _
    have hy : 0 ≤ |q| := abs_nonneg _
    have hK0 : 0 ≤ Real.sqrt K := Real.sqrt_nonneg _
    have : 0 ≤ (Real.sqrt K * |a| - |q|) ^ 2 := sq_nonneg _
    have hKsq : (Real.sqrt K) ^ 2 = K := Real.sq_sqrt hK
    nlinarith [sq_nonneg |a|, sq_nonneg |q|]
  simpa [sq_abs, add_comm] using hsq

/-- The coactivity constant sits strictly above the full-pair leading coefficient `1`. -/
theorem cInf_gt_one : 1 < (3 + 2 * Real.sqrt 2) / 4 := by
  have hsqrt : 1 < Real.sqrt 2 := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  linarith

/-! ## Additive excess of the supremum -/

/-- A quantity pinned at most `2` and at least a branch that tends to `2` itself tends to `2`. -/
theorem excess_tendsto_of_sandwich {f g : ℝ → ℝ}
    (hceil : ∀ η, 0 < η → f η ≤ 2)
    (hbelow : ∀ η, 0 < η → g η ≤ f η)
    (hbranch : Filter.Tendsto g Filter.atTop (nhds 2)) :
    Filter.Tendsto f Filter.atTop (nhds 2) := by
  have htail : ∀ᶠ η in Filter.atTop, (1 : ℝ) ≤ η := Filter.eventually_ge_atTop 1
  have hle : ∀ᶠ η in Filter.atTop, g η ≤ f η := by
    filter_upwards [htail] with η hη
    exact hbelow η (by linarith)
  have hup : ∀ᶠ η in Filter.atTop, f η ≤ (fun _ : ℝ => (2 : ℝ)) η := by
    filter_upwards [htail] with η hη
    exact hceil η (by linarith)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hbranch tendsto_const_nhds hle hup

/-- A constant strictly below `2` is eventually beaten by any branch whose excess tends to `2`. -/
theorem constant_below_two_fails {g : ℝ → ℝ} {C : ℝ}
    (hC : C < 2) (hbranch : Filter.Tendsto g Filter.atTop (nhds 2)) :
    ∃ η, 0 < η ∧ C < g η := by
  have hev : ∀ᶠ η in Filter.atTop, C < g η := hbranch.eventually (Ioi_mem_nhds hC)
  have hpos : ∀ᶠ η in Filter.atTop, (0 : ℝ) < η := Filter.eventually_gt_atTop 0
  obtain ⟨η, hη⟩ := (hev.and hpos).exists
  exact ⟨η, hη.2, hη.1⟩

/-- The exhibited branch excess `2 - 4√2/η` tends to `2`. It is not claimed as the next term of the supremum. -/
theorem branch_excess_tendsto :
    Filter.Tendsto (fun η : ℝ => 2 - 4 * Real.sqrt 2 / η) Filter.atTop (nhds 2) := by
  have hid : Filter.Tendsto (fun η : ℝ => η) Filter.atTop Filter.atTop := Filter.tendsto_id
  have hdiv : Filter.Tendsto (fun η : ℝ => 4 * Real.sqrt 2 / η) Filter.atTop (nhds 0) :=
    hid.const_div_atTop (4 * Real.sqrt 2)
  simpa using tendsto_const_nhds.sub hdiv

/-- `(η² + 2) / η²` tends to `1`: the quadratic cost stays, and its leading coefficient is `1`. -/
theorem quadratic_cost_tendsto :
    Filter.Tendsto (fun η : ℝ => (η ^ 2 + 2) / η ^ 2) Filter.atTop (nhds 1) := by
  have hrew : ∀ η : ℝ, η ≠ 0 → (η ^ 2 + 2) / η ^ 2 = 1 + 2 / η ^ 2 := by
    intro η hη
    field_simp [pow_ne_zero 2 hη]
  have htail : ∀ᶠ η in Filter.atTop, η ≠ (0 : ℝ) := by
    filter_upwards [Filter.eventually_ge_atTop 1] with η hη
    exact ne_of_gt (by linarith)
  have hform : (fun η : ℝ => (η ^ 2 + 2) / η ^ 2) =ᶠ[Filter.atTop] fun η => 1 + 2 / η ^ 2 := by
    filter_upwards [htail] with η hη
    exact hrew η hη
  have hsq : Filter.Tendsto (fun η : ℝ => η ^ 2) Filter.atTop Filter.atTop :=
    Filter.tendsto_pow_atTop (by decide : (2 : ℕ) ≠ 0)
  have hinv : Filter.Tendsto (fun η : ℝ => (2 : ℝ) / η ^ 2) Filter.atTop (nhds 0) :=
    (tendsto_const_nhds (x := (2 : ℝ))).div_atTop hsq
  have hone : Filter.Tendsto (fun _ : ℝ => (1 : ℝ)) Filter.atTop (nhds 1) := tendsto_const_nhds
  have hsum : Filter.Tendsto (fun η : ℝ => 1 + 2 / η ^ 2) Filter.atTop (nhds (1 + 0)) :=
    hone.add hinv
  simpa using hsum.congr' hform.symm

/-! ## Three-mode scalar certificates

Algebra of `theory/acquisition/three-mode-threshold.md`. The matrix norm bound stays in the note.
These are the polynomial comparisons it feeds.
-/

theorem three_mode_trace_gap (r : ℝ) :
    let a := 1 + r
    let b := 2 - r
    let c := 1 - 2 * r
    let B := (1 - r) * b ^ 2
    B - r * a ^ 2 - 2 * c ^ 2 = (1 + r) * (2 + r) * c := by
  intro a b c B
  dsimp [a, b, c, B]
  ring

theorem three_mode_det_gap (r : ℝ) :
    let a := 1 + r
    let b := 2 - r
    let c := 1 - 2 * r
    let B := (1 - r) * b ^ 2
    (B - r * a ^ 2) * (B - 2 * c ^ 2) - 2 * a ^ 2 * b ^ 2 * c ^ 2
      = 3 * r * (1 - r) * (1 + r) * c * (2 + 4 * r - r ^ 2) := by
  intro a b c B
  dsimp [a, b, c, B]
  ring

theorem three_mode_overhead_gap (r : ℝ) :
    let b := 2 - r
    let p := r * (1 - r)
    let l := 1 - p
    let B := (1 - r) * b ^ 2
    4 * l ^ 2 - B = r ^ 2 * (4 * r ^ 2 - 7 * r + 7) := by
  intro b p l B
  dsimp [b, p, l, B]
  ring

theorem three_mode_l_minus_p (r : ℝ) :
    let p := r * (1 - r)
    let l := 1 - p
    l - p = l ^ 2 - p ^ 2 := by
  intro p l
  dsimp [p, l]
  ring

theorem three_mode_quad_pos (r : ℝ) : 0 < 4 * r ^ 2 - 7 * r + 7 := by
  have : 4 * r ^ 2 - 7 * r + 7 = (2 * r - 7 / 4) ^ 2 + 63 / 16 := by ring
  linarith [sq_nonneg (2 * r - 7 / 4)]

theorem three_mode_signs {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1 / 2) :
    0 ≤ 1 - 2 * r ∧ 0 ≤ r * (1 - r) ∧ 0 < 1 - r * (1 - r) := by
  refine ⟨by linarith, by nlinarith, ?_⟩
  nlinarith

/-- If `Q + p ≤ B h²`, the coactivity ratio sits under `1 + 4 h²` by the displayed deficit. -/
theorem three_mode_deficit {l p B Q h : ℝ} (hl : 0 < l) (hQ : Q + p ≤ B * h ^ 2)
    (hid : l - p = l ^ 2 - p ^ 2) :
    (1 + 4 * h ^ 2) - (l + Q) / l ^ 2
      ≥ (p ^ 2 + h ^ 2 * (4 * l ^ 2 - B)) / l ^ 2 := by
  have hl2 : 0 < l ^ 2 := by positivity
  have hclear :
      p ^ 2 + h ^ 2 * (4 * l ^ 2 - B) ≤ (1 + 4 * h ^ 2) * l ^ 2 - (l + Q) := by
    have : l + Q ≤ l - p + B * h ^ 2 := by linarith
    linarith [hid]
  have hrewrite :
      1 + 4 * h ^ 2 - (l + Q) / l ^ 2
        = ((1 + 4 * h ^ 2) * l ^ 2 - (l + Q)) / l ^ 2 := by
    field_simp [hl.ne']
  rw [ge_iff_le, hrewrite]
  exact (div_le_div_iff_of_pos_right hl2).mpr hclear

/-! ## Three-mode norm bound

The scalar gaps above are not the comparison `Q + p ≤ B h²`. That comparison is the
trace of two real symmetric 2×2 matrices: `M` under `B I`, and `K` under `(h² − y²) I`.
-/

theorem quadForm_nonneg {x z k a b : ℝ} (hx : 0 ≤ x) (hz : 0 ≤ z) (hdet : k ^ 2 ≤ x * z) :
    0 ≤ x * a ^ 2 + 2 * k * a * b + z * b ^ 2 := by
  by_cases hx0 : x = 0
  · have hk : k = 0 := by nlinarith
    rw [hx0, hk]
    nlinarith
  · have hxpos : 0 < x := lt_of_le_of_ne hx (Ne.symm hx0)
    have hrew : x * a ^ 2 + 2 * k * a * b + z * b ^ 2
        = x * (a + k * b / x) ^ 2 + (z - k ^ 2 / x) * b ^ 2 := by
      field_simp [hxpos.ne']
      ring
    have hrest : 0 ≤ z - k ^ 2 / x := by
      rw [sub_nonneg, div_le_iff₀ hxpos]
      nlinarith
    nlinarith [sq_nonneg (a + k * b / x), hrest]

theorem quadForm_le {σ x z k a b : ℝ} (hx : x ≤ σ) (hz : z ≤ σ)
    (hdet : k ^ 2 ≤ (σ - x) * (σ - z)) :
    x * a ^ 2 + 2 * k * a * b + z * b ^ 2 ≤ σ * (a ^ 2 + b ^ 2) := by
  have hcomp := quadForm_nonneg (x := σ - x) (z := σ - z) (k := -k)
      (a := a) (b := b) (by linarith) (by linarith) (by simpa [sq] using hdet)
  linarith

theorem eigen_trace_split {d1 d2 q x z k lam1 : ℝ}
    (hchar : lam1 ^ 2 - (d1 + d2) * lam1 + d1 * d2 - q ^ 2 = 0) (hq : q ≠ 0) :
    let lam2 := d1 + d2 - lam1
    let nsq := q ^ 2 + (lam1 - d1) ^ 2
    d1 * x + d2 * z + 2 * q * k
      = (lam1 * (x * q ^ 2 + 2 * k * q * (lam1 - d1) + z * (lam1 - d1) ^ 2)
          + lam2 * (x * (lam1 - d1) ^ 2 - 2 * k * q * (lam1 - d1) + z * q ^ 2)) / nsq := by
  intro lam2 nsq
  have hnsq : nsq ≠ 0 := by
    dsimp [nsq]
    nlinarith [sq_nonneg (lam1 - d1), sq_pos_of_ne_zero hq]
  rw [eq_comm, div_eq_iff hnsq]
  dsimp [lam2, nsq]
  linear_combination (lam1 * (z - x) + d1 * (x - z) + 2 * k * q) * hchar

theorem weighted_eigen_le {lam1 lam2 t1 t2 B σ : ℝ}
    (htr : lam1 + lam2 ≤ B) (hord : lam2 ≤ lam1) (hB : lam1 ≤ B) (hB0 : 0 ≤ B)
    (ht1 : 0 ≤ t1) (ht2 : 0 ≤ t2) (hs1 : t1 ≤ σ) (hs2 : t2 ≤ σ) (hσ : 0 ≤ σ) :
    lam1 * t1 + lam2 * t2 ≤ B * σ := by
  by_cases hlam : 0 ≤ lam2
  · have h1 : lam1 * t1 ≤ lam1 * σ := mul_le_mul_of_nonneg_left hs1 (by linarith)
    have h2 : lam2 * t2 ≤ lam2 * σ := mul_le_mul_of_nonneg_left hs2 hlam
    have hsum : lam1 * t1 + lam2 * t2 ≤ (lam1 + lam2) * σ := by
      linarith
    exact le_trans hsum (mul_le_mul_of_nonneg_right htr hσ)
  · have hneg : lam2 ≤ 0 := le_of_not_ge hlam
    have h2 : lam2 * t2 ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hneg ht2
    by_cases hpos : 0 ≤ lam1
    · have h1 : lam1 * t1 ≤ lam1 * σ := mul_le_mul_of_nonneg_left hs1 hpos
      have hsum : lam1 * t1 + lam2 * t2 ≤ lam1 * σ := by linarith
      exact le_trans hsum (mul_le_mul_of_nonneg_right hB hσ)
    · have h1 : lam1 * t1 ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge hpos) ht1
      have hsum : lam1 * t1 + lam2 * t2 ≤ 0 := by linarith
      exact le_trans hsum (mul_nonneg hB0 hσ)

/-! ## Scalar steps of the dimension-free small-gap ratio theorem

The trace inequality for Hermitian matrices has a separate integer Gram certificate.
-/

/-- A quadratic plus a cubic interpolates between its signed endpoint values. -/
theorem small_gap_cubic_interpolation (t u v : ℝ) :
    t ^ 2 * u + t ^ 3 * v =
      t ^ 2 / 2 * ((1 + t) * (u + v) + (1 - t) * (u - v)) := by ring

/-- The tail with squared norm z² supplies the required cubic trace deficit. -/
theorem small_gap_tail_deficit {z : ℝ} (hz : 0 ≤ z) :
    3 * (1 + z ^ 2) * (1 - z ^ 2) ≤ 4 * (1 - z ^ 3) := by
  have h : 0 ≤ (1 - z) ^ 2 * (3 * z ^ 2 + 2 * z + 1) := by positivity
  linarith only [show 4 * (1 - z ^ 3) - 3 * (1 + z ^ 2) * (1 - z ^ 2) =
    (1 - z) ^ 2 * (3 * z ^ 2 + 2 * z + 1) by ring, h]

/-! ## Three-mode cycle determinant

`D = diag(1, -r, r-1)` and the rephased coupling with `G₁₃ = i y`. The commutator
matrix `D + i[G, D]` has real determinant `Q + p - (B y² + Tr(M K))`.
-/

/-- Real and imaginary parts of a product of two complex numbers. -/
def mulRe (a b c d : ℝ) : ℝ := a * c - b * d

def mulIm (a b c d : ℝ) : ℝ := a * d + b * c

theorem three_mode_cycle_det (r xr xi zr zi y : ℝ) :
    let a : ℝ := 1 + r
    let b : ℝ := 2 - r
    let c : ℝ := 1 - 2 * r
    let p : ℝ := r * (1 - r)
    let x2 : ℝ := xr ^ 2 + xi ^ 2
    let z2 : ℝ := zr ^ 2 + zi ^ 2
    let kk : ℝ := xr * zr - xi * zi
    let Q : ℝ := a ^ 2 * x2 + b ^ 2 * y ^ 2 + c ^ 2 * z2
    let rhs : ℝ := (1 - r) * b ^ 2 * y ^ 2 + r * a ^ 2 * x2 + 2 * c ^ 2 * z2
        + 2 * a * b * c * y * kk
    -- Entries of `D + i[G, D]`, written as real and imaginary parts.
    -- `T₀₁ = -i a u`, `T₁₀ = i a conj(u)`, `T₁₂ = -i c v`, `T₂₁ = i c conj(v)`,
    -- `T₀₂ = T₂₀ = b y`.
    let t01r := a * xi
    let t01i := -(a * xr)
    let t10r := a * xi
    let t10i := a * xr
    let t12r := c * zi
    let t12i := -(c * zr)
    let t21r := c * zi
    let t21i := c * zr
    let t02 := b * y
    let minor00 := (-r) * (r - 1) - mulRe t12r t12i t21r t21i
    let minor00i := -mulIm t12r t12i t21r t21i
    let inner10 := mulRe t10r t10i (r - 1) 0 - mulRe t12r t12i t02 0
    let inner10i := mulIm t10r t10i (r - 1) 0 - mulIm t12r t12i t02 0
    let inner20 := mulRe t10r t10i t21r t21i - (-r) * t02
    let inner20i := mulIm t10r t10i t21r t21i
    let detRe := minor00 - mulRe t01r t01i inner10 inner10i + t02 * inner20
    let detIm := minor00i - mulIm t01r t01i inner10 inner10i + t02 * inner20i
    detRe = Q + p - rhs ∧ detIm = 0 := by
  intro a b c p x2 z2 kk Q rhs t01r t01i t10r t10i t12r t12i t21r t21i t02
    minor00 minor00i inner10 inner10i inner20 inner20i detRe detIm
  have h12 : mulRe t12r t12i t21r t21i = c ^ 2 * z2 ∧ mulIm t12r t12i t21r t21i = 0 := by
    dsimp [t12r, t12i, t21r, t21i, mulRe, mulIm, z2, c]
    constructor <;> ring
  have h01 : t01r = a * xi ∧ t01i = -(a * xr) ∧ t10r = a * xi ∧ t10i = a * xr := by
    dsimp [t01r, t01i, t10r, t10i]
    exact ⟨rfl, rfl, rfl, rfl⟩
  have h02 : t02 = b * y := by dsimp [t02]
  have hminor : minor00 = (-r) * (r - 1) - c ^ 2 * z2 ∧ minor00i = 0 := by
    dsimp [minor00, minor00i]
    constructor
    · rw [h12.1]
    · rw [h12.2]; ring
  have hinner10 : inner10 = a * xi * (r - 1) - c * zi * (b * y)
      ∧ inner10i = a * xr * (r - 1) + c * zr * (b * y) := by
    dsimp [inner10, inner10i, mulRe, mulIm, t10r, t10i, t12r, t12i, t02, a, b, c]
    constructor <;> ring
  have hinner20 : inner20 = a * c * (xi * zi - xr * zr) + r * b * y
      ∧ inner20i = a * c * (xi * zr + xr * zi) := by
    dsimp [inner20, inner20i, mulRe, mulIm, t10r, t10i, t21r, t21i, t02, a, b, c]
    constructor <;> ring
  have hRe : detRe = Q + p - rhs := by
    dsimp [detRe, mulRe, Q, rhs, p, x2, kk]
    rw [hminor.1, h01.1, h01.2.1, hinner10.1, hinner10.2, hinner20.1, h02]
    ring
  have hIm : detIm = 0 := by
    dsimp [detIm, mulIm]
    rw [hminor.2, h01.1, h01.2.1, hinner10.1, hinner10.2, hinner20.2, h02]
    ring
  exact ⟨hRe, hIm⟩

/-! ## Pure-state spectral gap for the negative-eigenvalue floor

The compression of the centered Hamiltonian supplies the budget below.
The operator compression and the choice of readout are proved in the floor note.
-/

/-- From the compression budget, the two largest eigenvalues differ by at least
the trace divided by σ. The top eigenvalue is scaled to one. -/
theorem pure_state_gap_of_budget {r tail h σ : ℝ} (hr : 0 < r) (hr1 : r < 1)
    (ht : 0 ≤ tail) (hh : h ^ 2 ≤ 2) (hs : σ ^ 2 = 1 + 4 * h ^ 2)
    (hs0 : 0 ≤ σ)
    (budget : r / (1 - r) ^ 2 + (1 + r) / r * tail ≤ h ^ 2) :
    1 + r + tail ≤ σ * (1 - r) := by
  have hd : 0 < (1 - r) ^ 2 := sq_pos_of_pos (sub_pos.mpr hr1)
  have hbase : r ≤ 2 * (1 - r) ^ 2 := by
    have hratio : r / (1 - r) ^ 2 ≤ 2 := by
      have htail : 0 ≤ (1 + r) / r * tail := by positivity
      linarith
    exact (div_le_iff₀ hd).mp hratio
  have hhalf : 0 ≤ 1 - 2 * r := by
    have hprod : 0 ≤ (1 - 2 * r) * (2 - r) := by nlinarith
    exact nonneg_of_mul_nonneg_left hprod (by linarith : 0 < 2 - r)
  have hs3 : σ ≤ 3 := by nlinarith
  have hcoef : r * (σ * (1 - r) + (1 + r)) ≤ 4 * (1 - r) ^ 2 * (1 + r) := by
    have h1 := mul_le_mul_of_nonneg_right hs3 (sub_nonneg.mpr hr1.le)
    have h2 := mul_le_mul_of_nonneg_left (add_le_add_right h1 (1 + r)) hr.le
    have h3 : 0 ≤ (1 - 2 * r) * (4 - 2 * r ^ 2) :=
      mul_nonneg hhalf (by nlinarith [mul_nonneg hr.le (sub_nonneg.mpr hr1.le)])
    linarith only [h2, show 4 * (1-r)^2 * (1+r) - r * (3*(1-r)+(1+r))
      = (1-2*r)*(4-2*r^2) by ring, h3]
  have hb : r ^ 2 + (1 - r) ^ 2 * (1 + r) * tail ≤ r * h ^ 2 * (1 - r) ^ 2 := by
    apply (div_le_iff₀ hd).mp
    calc
      _ = r * (r / (1 - r) ^ 2 + (1 + r) / r * tail) := by
        field_simp [sub_ne_zero.mpr hr1.ne', hr.ne']
      _ ≤ r * h ^ 2 := mul_le_mul_of_nonneg_left budget hr.le
  have hdiff : 4 * (1 - r) ^ 2 * (1 + r) * tail ≤
      r * ((σ * (1 - r)) ^ 2 - (1 + r) ^ 2) := by
    linear_combination 4 * hb + r * (1 - r)^2 * hs.symm
  have hend := (mul_le_mul_of_nonneg_right hcoef ht).trans hdiff
  have hf : 0 ≤ (σ * (1 - r) - (1 + r) - tail) * (r * (σ * (1 - r) + (1 + r))) := by
    linarith only [hend, show
      (σ * (1-r) - (1+r) - tail) * (r * (σ*(1-r)+(1+r))) =
      r * ((σ*(1-r))^2-(1+r)^2) - r*(σ*(1-r)+(1+r))*tail by ring]
  have hpos : 0 < r * (σ * (1 - r) + (1 + r)) := by
    have hnon : 0 ≤ σ * (1-r) := mul_nonneg hs0 (sub_nonneg.mpr hr1.le)
    exact mul_pos hr (by linarith)
  linarith [nonneg_of_mul_nonneg_left hf hpos]

/-! ## The off-diagonal block of `G`

The second component of `G (s, 0, t)` is the quadratic form of `K = [[x², k], [k, z²]]`.
The `y` coupling on the other two components costs `y² (s² + t²)`. Whatever the operator
norm leaves is the budget for `K`.
-/

theorem psd_entries_of_form {x2 z2 k : ℝ}
    (hQ : ∀ s t : ℝ, 0 ≤ x2 * s ^ 2 + 2 * k * s * t + z2 * t ^ 2) :
    0 ≤ x2 ∧ 0 ≤ z2 ∧ k ^ 2 ≤ x2 * z2 := by
  have hx : 0 ≤ x2 := by simpa using hQ 1 0
  have hz : 0 ≤ z2 := by simpa using hQ 0 1
  refine ⟨hx, hz, ?_⟩
  by_cases hx0 : x2 = 0
  · have hk : k = 0 := by
      by_contra hk
      have hline : ∀ s : ℝ, 0 ≤ 2 * k * s + z2 := by
        intro s
        simpa [hx0] using hQ s 1
      have hbad := hline (-(z2 + 1) / (2 * k))
      have hval : 2 * k * (-(z2 + 1) / (2 * k)) + z2 = -1 := by
        field_simp [hk]
        ring
      linarith
    nlinarith
  · have hxpos : 0 < x2 := lt_of_le_of_ne hx (Ne.symm hx0)
    have hdisc := hQ (-k / x2) 1
    field_simp [hxpos.ne'] at hdisc
    nlinarith [hdisc]

/-- A nonnegative form bounded by `σ ‖(s,t)‖²` is a matrix between `0` and `σ I`. -/
theorem offdiag_block_budget {x2 z2 k σ : ℝ}
    (hQ : ∀ s t : ℝ,
      0 ≤ x2 * s ^ 2 + 2 * k * s * t + z2 * t ^ 2 ∧
        x2 * s ^ 2 + 2 * k * s * t + z2 * t ^ 2 ≤ σ * (s ^ 2 + t ^ 2)) :
    0 ≤ x2 ∧ x2 ≤ σ ∧ 0 ≤ z2 ∧ z2 ≤ σ ∧ k ^ 2 ≤ x2 * z2 ∧
      k ^ 2 ≤ (σ - x2) * (σ - z2) := by
  have hpos : ∀ s t : ℝ, 0 ≤ x2 * s ^ 2 + 2 * k * s * t + z2 * t ^ 2 :=
    fun s t => (hQ s t).1
  have hK := psd_entries_of_form hpos
  have hx := hQ 1 0
  have hz := hQ 0 1
  have hσx : x2 ≤ σ := by simpa using hx.2
  have hσz : z2 ≤ σ := by simpa using hz.2
  have hslack : ∀ s t : ℝ,
      0 ≤ (σ - x2) * s ^ 2 + 2 * (-k) * s * t + (σ - z2) * t ^ 2 := by
    intro s t
    have := (hQ s t).2
    linarith
  have hσK := psd_entries_of_form hslack
  have hsq : (-k) ^ 2 = k ^ 2 := by ring
  exact ⟨hK.1, hσx, hK.2.1, hσz, hK.2.2, hsq ▸ hσK.2.2⟩

/-- The `y` coupling spends `y²` of the operator-norm budget before `K` is tested. -/
theorem diameter_leaves_room {x2 z2 k y2 h2 s t : ℝ}
    (hbound : x2 * s ^ 2 + 2 * k * s * t + z2 * t ^ 2 + y2 * (s ^ 2 + t ^ 2)
        ≤ h2 * (s ^ 2 + t ^ 2)) :
    x2 * s ^ 2 + 2 * k * s * t + z2 * t ^ 2 ≤ (h2 - y2) * (s ^ 2 + t ^ 2) := by
  linarith

/-! ## Reading `G(s, 0, t)` -/

/-- The middle component of the rephased coupling, squared, is the form of `K`. -/
theorem middle_component_sq (xr xi zr zi s t : ℝ) :
    let x2 := xr ^ 2 + xi ^ 2
    let z2 := zr ^ 2 + zi ^ 2
    let kk := xr * zr - xi * zi
    (xr * s + zr * t) ^ 2 + (-(xi * s) + zi * t) ^ 2
      = x2 * s ^ 2 + z2 * t ^ 2 + 2 * kk * s * t := by
  intro x2 z2 kk
  dsimp [x2, z2, kk]
  ring

/-- The imaginary parts on the outer components cost `y² (s² + t²)`, and the real
diagonal entries can only add to that cost. -/
theorem outer_components_cost (g0 g2 y s t : ℝ) :
    (g0 * s) ^ 2 + (y * t) ^ 2 + (g2 * t) ^ 2 + (y * s) ^ 2
      ≥ y ^ 2 * (s ^ 2 + t ^ 2) := by
  nlinarith [sq_nonneg (g0 * s), sq_nonneg (g2 * t)]

/-- Once the whole vector is inside the operator-norm ball, the middle component
keeps only what the outer cost did not spend. -/
theorem norm_budget_for_block {mid outer y2 h2 norm2 : ℝ}
    (hsum : mid + outer ≤ h2 * norm2) (hcost : y2 * norm2 ≤ outer) :
    mid ≤ (h2 - y2) * norm2 := by
  linarith

/-! ## Damping wall soft-mode identity (Theorem 4l) -/

/-- Completing the square on `μ² + σ² ≤ η σ` gives `μ ≤ η / 2`. -/
theorem soft_mode_inverse_mean_le {μ σ η : ℝ} (hη : 0 ≤ η) (h : μ ^ 2 + σ ^ 2 ≤ η * σ) :
    μ ≤ η / 2 := by
  have hsq : μ ^ 2 ≤ (η / 2) ^ 2 := by
    nlinarith [sq_nonneg (σ - η / 2)]
  nlinarith [sq_nonneg (μ - η / 2)]

/-- Exact forward-and-inverse moment identity on the soft direction (Theorem 4l). -/
theorem soft_mode_moment_identity {ι : Type*} [Fintype ι]
    (w c : ι → ℝ) (cmax η : ℝ)
    (hw1 : ∑ i, w i = 1) (hcpos : ∀ i, c i ≠ 0) (hη : η ≠ 0) :
    let a : ℝ := 1 / η
    let d : ℝ := ∑ i, w i * c i
    let μ : ℝ := ∑ i, w i / c i
    let varC : ℝ := ∑ i, w i * (c i - d) ^ 2
    cmax ^ 2 / 4 - cmax / (2 * η) - 1 / η ^ 2
      = (∑ i, w i * ((cmax - c i) * (c i - a) ^ 2 / c i))
        + (d - cmax / 2 - a) ^ 2
        + cmax * a ^ 2 * (η / 2 - μ)
        + (varC - 1 / η ^ 2) := by
  intro a d μ varC
  have hterm :
      ∀ i, w i * ((cmax - c i) * (c i - a) ^ 2 / c i)
        = cmax * (w i * c i) - 2 * a * cmax * w i + cmax * a ^ 2 * (w i / c i)
          - w i * c i ^ 2 + 2 * a * (w i * c i) - a ^ 2 * w i := by
    intro i
    have hci : c i ≠ 0 := hcpos i
    field_simp [hci]
    ring
  have hsum1 :
      ∑ i, w i * ((cmax - c i) * (c i - a) ^ 2 / c i)
        = cmax * d - 2 * a * cmax + cmax * a ^ 2 * μ
          - (∑ i, w i * c i ^ 2) + 2 * a * d - a ^ 2 := by
    calc
      ∑ i, w i * ((cmax - c i) * (c i - a) ^ 2 / c i)
          = ∑ i, (cmax * (w i * c i) - 2 * a * cmax * w i + cmax * a ^ 2 * (w i / c i)
              - w i * c i ^ 2 + 2 * a * (w i * c i) - a ^ 2 * w i) :=
            Finset.sum_congr rfl (fun i _ => hterm i)
      _ = cmax * (∑ i, w i * c i) - 2 * a * cmax * (∑ i, w i)
            + cmax * a ^ 2 * (∑ i, w i / c i) - (∑ i, w i * c i ^ 2)
            + 2 * a * (∑ i, w i * c i) - a ^ 2 * (∑ i, w i) := by
            simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
      _ = cmax * d - 2 * a * cmax + cmax * a ^ 2 * μ
            - (∑ i, w i * c i ^ 2) + 2 * a * d - a ^ 2 := by
            rw [hw1]
            ring
  have hvar : varC = (∑ i, w i * c i ^ 2) - d ^ 2 := by
    have hpt : ∀ i, w i * (c i - d) ^ 2 = w i * c i ^ 2 - 2 * d * (w i * c i) + d ^ 2 * w i := by
      intro i; ring
    calc
      varC = ∑ i, (w i * c i ^ 2 - 2 * d * (w i * c i) + d ^ 2 * w i) :=
            Finset.sum_congr rfl (fun i _ => hpt i)
      _ = (∑ i, w i * c i ^ 2) - 2 * d * (∑ i, w i * c i) + d ^ 2 * (∑ i, w i) := by
            simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
      _ = (∑ i, w i * c i ^ 2) - d ^ 2 := by
            rw [hw1]
            change (∑ i, w i * c i ^ 2) - 2 * d * d + d ^ 2 * 1 = (∑ i, w i * c i ^ 2) - d ^ 2
            ring
  rw [hsum1, hvar]
  dsimp [a]
  field_simp [hη]
  ring

/-- Every stable physical damping wall satisfies `(η c_max - 1)² ≥ 5` and `η c_max ≥ 1 + √5`. -/
theorem soft_mode_eta_cmax_ge {ι : Type*} [Fintype ι]
    (w c : ι → ℝ) (cmax η : ℝ)
    (hw0 : ∀ i, 0 ≤ w i) (hw1 : ∑ i, w i = 1)
    (hcpos : ∀ i, 0 < c i) (hcle : ∀ i, c i ≤ cmax)
    (hcmax : 0 ≤ cmax) (hη : 0 < η)
    (hvar : 1 / η ^ 2 ≤ ∑ i, w i * (c i - ∑ j, w j * c j) ^ 2)
    (hμ : ∑ i, w i / c i ≤ η / 2) :
    5 ≤ (η * cmax - 1) ^ 2 ∧ 1 + Real.sqrt 5 ≤ η * cmax := by
  have hid := soft_mode_moment_identity w c cmax η hw1 (fun i => (hcpos i).ne') hη.ne'
  dsimp only at hid
  have h1 : 0 ≤ ∑ i, w i * ((cmax - c i) * (c i - 1 / η) ^ 2 / c i) := by
    refine Finset.sum_nonneg (fun i _ => ?_)
    have hci : 0 < c i := hcpos i
    have hdiff : 0 ≤ cmax - c i := sub_nonneg.mpr (hcle i)
    exact mul_nonneg (hw0 i) (div_nonneg (mul_nonneg hdiff (sq_nonneg _)) hci.le)
  have h2 : 0 ≤ ((∑ i, w i * c i) - cmax / 2 - 1 / η) ^ 2 := sq_nonneg _
  have h3 : 0 ≤ cmax * (1 / η) ^ 2 * (η / 2 - ∑ i, w i / c i) :=
    mul_nonneg (mul_nonneg hcmax (sq_nonneg _)) (sub_nonneg.mpr hμ)
  have h4 : 0 ≤ (∑ i, w i * (c i - ∑ j, w j * c j) ^ 2) - 1 / η ^ 2 := sub_nonneg.mpr hvar
  have hquad : 0 ≤ cmax ^ 2 / 4 - cmax / (2 * η) - 1 / η ^ 2 := by linarith
  have hsq : 5 ≤ (η * cmax - 1) ^ 2 := by
    have hmul : 0 ≤ 4 * η ^ 2 * (cmax ^ 2 / 4 - cmax / (2 * η) - 1 / η ^ 2) :=
      mul_nonneg (by positivity) hquad
    have heq : 4 * η ^ 2 * (cmax ^ 2 / 4 - cmax / (2 * η) - 1 / η ^ 2)
        = (η * cmax - 1) ^ 2 - 5 := by
      field_simp [hη.ne']
      ring
    linarith
  have hge1 : 1 ≤ η * cmax := by
    by_contra hlt
    have hlt' : η * cmax < 1 := lt_of_not_ge hlt
    have hpos : 0 ≤ η * cmax := mul_nonneg hη.le hcmax
    have : (η * cmax - 1) ^ 2 ≤ 1 := by nlinarith
    linarith
  have hroot : Real.sqrt 5 ≤ η * cmax - 1 := by
    rw [Real.sqrt_le_left (by linarith)]
    exact hsq
  exact ⟨hsq, by linarith⟩

/-- The relaxed 4k witness with `η c_max = 3` violates the physical bound `η c_max ≥ 1 + √5`. -/
theorem relaxed_witness_below_soft_mode_floor : (3 : ℝ) < 1 + Real.sqrt 5 := by
  have h : (2 : ℝ) < Real.sqrt 5 := by
    rw [Real.lt_sqrt (by norm_num)]
    norm_num
  linarith

/-! ## Finite-dimensional operator steps for the calibrated threshold (`small-gap-ratio.md`) -/

/-- In an eigenbasis of `G` with spectral diameter `|g_j − g_k| ≤ η`, the complex resolvent
map `H_{jk} = (1 + i(g_j − g_k)) D_{jk}` satisfies `‖H‖_F² ≤ (1 + η²) ‖D‖_F²`. -/
theorem small_gap_resolvent_frobenius_le {ι : Type*} [Fintype ι]
    (g : ι → ℝ) (D : Matrix ι ι ℂ) (η : ℝ)
    (hdiam : ∀ j k, |g j - g k| ≤ η) :
    ∑ j, ∑ k, ‖((1 : ℂ) + Complex.I * ↑(g j - g k)) * D j k‖ ^ 2
      ≤ (1 + η ^ 2) * ∑ j, ∑ k, ‖D j k‖ ^ 2 := by
  have hpt : ∀ j k,
      ‖((1 : ℂ) + Complex.I * ↑(g j - g k)) * D j k‖ ^ 2
        ≤ (1 + η ^ 2) * ‖D j k‖ ^ 2 := by
    intro j k
    rw [norm_mul, mul_pow]
    have hcoeff : ‖(1 : ℂ) + Complex.I * ↑(g j - g k)‖ ^ 2 = 1 + (g j - g k) ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      simp [sq]
    rw [hcoeff]
    have hsq : (g j - g k) ^ 2 ≤ η ^ 2 := by
      have h1 : |g j - g k| ^ 2 ≤ η ^ 2 := by
        have h0 : 0 ≤ |g j - g k| := abs_nonneg _
        nlinarith [hdiam j k]
      simpa [sq_abs] using h1
    exact mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
  calc
    ∑ j, ∑ k, ‖((1 : ℂ) + Complex.I * ↑(g j - g k)) * D j k‖ ^ 2
        ≤ ∑ j, ∑ k, (1 + η ^ 2) * ‖D j k‖ ^ 2 :=
          Finset.sum_le_sum (fun j _ => Finset.sum_le_sum (fun k _ => hpt j k))
    _ = (1 + η ^ 2) * ∑ j, ∑ k, ‖D j k‖ ^ 2 := by
          simp only [← Finset.mul_sum]

/-- Tail-cube lower bound for any finite spectrum containing `L`:
`∑ λ_i³ ≥ L³ − (t − L²)^(3/2)` where `t = ∑ λ_i²`. -/
theorem spectral_cube_tail_lower {ι : Type*} [Fintype ι] [DecidableEq ι]
    (lam : ι → ℝ) (i0 : ι) (L : ℝ) (hi0 : lam i0 = L) :
    let t : ℝ := ∑ i, lam i ^ 2
    let z : ℝ := Real.sqrt (t - L ^ 2)
    L ^ 3 - z ^ 3 ≤ ∑ i, lam i ^ 3 := by
  intro t z
  have hsplit2 : ∑ i ∈ Finset.univ.erase i0, lam i ^ 2 = t - L ^ 2 := by
    have h := Finset.add_sum_erase Finset.univ (fun i => lam i ^ 2) (Finset.mem_univ i0)
    rw [hi0] at h
    linarith
  have hrem_nonneg : 0 ≤ t - L ^ 2 := by
    rw [← hsplit2]
    exact Finset.sum_nonneg (fun i _ => sq_nonneg _)
  have hz_sq : z ^ 2 = t - L ^ 2 := Real.sq_sqrt hrem_nonneg
  have hz_nonneg : 0 ≤ z := Real.sqrt_nonneg _
  have hterm : ∀ i ∈ Finset.univ.erase i0, -(z * lam i ^ 2) ≤ lam i ^ 3 := by
    intro i hi
    have hle : lam i ^ 2 ≤ z ^ 2 := by
      rw [hz_sq, ← hsplit2]
      exact Finset.single_le_sum (fun j _ => sq_nonneg (lam j)) hi
    have habs : |lam i| ≤ z := by
      have : |lam i| ^ 2 ≤ z ^ 2 := by simpa [sq_abs] using hle
      nlinarith [abs_nonneg (lam i), hz_nonneg]
    have hneg : -z ≤ lam i := (abs_le.mp habs).1
    nlinarith [sq_nonneg (lam i)]
  have hsum3 : -(z ^ 3) ≤ ∑ i ∈ Finset.univ.erase i0, lam i ^ 3 := by
    calc
      -(z ^ 3) = -(z * (t - L ^ 2)) := by rw [← hz_sq]; ring
      _ = -(z * ∑ i ∈ Finset.univ.erase i0, lam i ^ 2) := by rw [hsplit2]
      _ = ∑ i ∈ Finset.univ.erase i0, -(z * lam i ^ 2) := by
            rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
      _ ≤ ∑ i ∈ Finset.univ.erase i0, lam i ^ 3 := Finset.sum_le_sum hterm
  have hsplit3 := Finset.add_sum_erase Finset.univ (fun i => lam i ^ 3) (Finset.mem_univ i0)
  rw [hi0] at hsplit3
  linarith

/-- For any finite spectrum `d` containing `1` with `l = ∑ d_i²`,
`∑ d_i³ ≥ 3 l (2 − l) / 4`. -/
theorem spectral_trace_cube_ge_quad {ι : Type*} [Fintype ι] [DecidableEq ι]
    (d : ι → ℝ) (i0 : ι) (hi0 : d i0 = 1) :
    let l : ℝ := ∑ i, d i ^ 2
    3 * l * (2 - l) / 4 ≤ ∑ i, d i ^ 3 := by
  intro l
  have htail := spectral_cube_tail_lower d i0 1 hi0
  dsimp only at htail
  have hl1 : 1 ≤ l := by
    have h := Finset.single_le_sum (f := fun i => d i ^ 2) (fun i _ => sq_nonneg _) (Finset.mem_univ i0)
    rw [hi0] at h
    simpa [l] using h
  set z : ℝ := Real.sqrt (l - 1)
  have hz0 : 0 ≤ z := Real.sqrt_nonneg _
  have hzsq : z ^ 2 = l - 1 := Real.sq_sqrt (by linarith)
  have hdef := small_gap_tail_deficit hz0
  have hl_eq : l = 1 + z ^ 2 := by linarith
  have h1 : 1 - z ^ 3 ≤ ∑ i, d i ^ 3 := by simpa [l, z] using htail
  rw [hl_eq]
  have h2 : 3 * (1 + z ^ 2) * (2 - (1 + z ^ 2)) = 3 * (1 + z ^ 2) * (1 - z ^ 2) := by ring
  linarith

/-- From the cubic trace inequality `(3/2)(s l − trH2) ≥ s Tr(D³)` and the resolvent bound
`trH2 ≤ s l`, every finite spectrum with `d i0 = 1` satisfies `R ≤ R_q ≤ s` (where `s = 1 + η²`). -/
theorem small_gap_ratio_of_cubic_trace {ι : Type*} [Fintype ι] [DecidableEq ι]
    (d : ι → ℝ) (i0 : ι) (hi0 : d i0 = 1)
    {s trH2 csq : ℝ} (hs : 0 < s) (htrH2 : 0 ≤ trH2) (hcsq : 0 ≤ csq)
    (hres : trH2 ≤ s * ∑ i, d i ^ 2)
    (hcubic : s * (∑ i, d i ^ 3) ≤ (3 / 2 : ℝ) * (s * (∑ i, d i ^ 2) - trH2)) :
    let l : ℝ := ∑ i, d i ^ 2
    2 * trH2 / (l ^ 2 + csq) ≤ 2 * trH2 / l ^ 2 ∧ 2 * trH2 / l ^ 2 ≤ s := by
  intro l
  have hl1 : 1 ≤ l := by
    have h := Finset.single_le_sum (f := fun i => d i ^ 2) (fun i _ => sq_nonneg _) (Finset.mem_univ i0)
    rw [hi0] at h
    simpa [l] using h
  have hlpos : 0 < l := by linarith
  have hl2pos : 0 < l ^ 2 := sq_pos_of_pos hlpos
  have hkey : 2 * trH2 ≤ s * l ^ 2 := by
    by_cases hbig : 2 ≤ l
    · nlinarith
    · have hcube := spectral_trace_cube_ge_quad d i0 hi0
      dsimp only at hcube
      have hscube : s * (3 * l * (2 - l) / 4) ≤ s * ∑ i, d i ^ 3 :=
        mul_le_mul_of_nonneg_left hcube hs.le
      nlinarith
  refine ⟨?_, ?_⟩
  · exact div_le_div_of_nonneg_left (by linarith) hl2pos (by linarith)
  · rw [div_le_iff₀ hl2pos]
    exact hkey

/-! ## Finite-dimensional operator steps for the full-pair ceiling (`full-pair-ceiling.md`) -/

/-- Pointwise pair inequality on `[-L, L]`:
`½ (x + y)(x − y)² ≥ (L/3)(x − y)² − (2/3)[x²(L − x) + y²(L − y)]`. -/
theorem full_pair_pair_ineq {L x y : ℝ} (hx : x ≤ L) (hy : y ≤ L) :
    (L / 3) * (x - y) ^ 2 - (2 / 3) * (x ^ 2 * (L - x) + y ^ 2 * (L - y))
      ≤ ((x + y) / 2) * (x - y) ^ 2 := by
  have hdiff :
      ((x + y) / 2) * (x - y) ^ 2
        - ((L / 3) * (x - y) ^ 2 - (2 / 3) * (x ^ 2 * (L - x) + y ^ 2 * (L - y)))
      = (x + y) ^ 2 * (2 * L - (x + y)) / 6 := by
    ring
  have hnonneg : 0 ≤ (x + y) ^ 2 * (2 * L - (x + y)) / 6 := by
    have h2 : 0 ≤ 2 * L - (x + y) := by linarith
    exact div_nonneg (mul_nonneg (sq_nonneg _) h2) (by norm_num)
  linarith

/-- Finite-dimensional common-power trace lower bound (`full-pair-ceiling.md`):
in an eigenbasis of `X` with eigenvalues `λ_j ≤ L` and symmetric off-diagonal coupling weights
`g2 j k ≥ 0` obeying `∑_k g2 j k ≤ η² / 4` and `t + ∑_{j,k} (λ_j − λ_k)² g2 j k = 2`,
the common-power trace `c = Tr(X³) + ∑_{j,k} λ_j (λ_j − λ_k)² g2 j k` satisfies
`c ≥ ((K + 2) / 3) Tr(X³) + (L / 3)(2 − K t)` where `K = 1 + η²`. -/
theorem full_pair_common_power_lower {ι : Type*} [Fintype ι]
    (lam : ι → ℝ) (g2 : ι → ι → ℝ) (L η : ℝ)
    (hlam : ∀ j, lam j ≤ L)
    (hg0 : ∀ j k, 0 ≤ g2 j k)
    (hgsym : ∀ j k, g2 j k = g2 k j)
    (hgrow : ∀ j, ∑ k, g2 j k ≤ η ^ 2 / 4)
    (hnorm : (∑ j, lam j ^ 2) + ∑ j, ∑ k, (lam j - lam k) ^ 2 * g2 j k = 2) :
    let t : ℝ := ∑ j, lam j ^ 2
    let tr3 : ℝ := ∑ j, lam j ^ 3
    let c : ℝ := tr3 + ∑ j, ∑ k, lam j * (lam j - lam k) ^ 2 * g2 j k
    let K : ℝ := 1 + η ^ 2
    ((K + 2) / 3) * tr3 + (L / 3) * (2 - K * t) ≤ c := by
  intro t tr3 c K
  set S : ℝ := ∑ j, ∑ k, (lam j - lam k) ^ 2 * g2 j k
  -- Symmetrize the off-diagonal sum using g2 j k = g2 k j
  have hsym_sum :
      ∑ j, ∑ k, lam j * (lam j - lam k) ^ 2 * g2 j k
        = ∑ j, ∑ k, ((lam j + lam k) / 2) * (lam j - lam k) ^ 2 * g2 j k := by
    have hswap :
        ∑ j, ∑ k, lam k * (lam j - lam k) ^ 2 * g2 j k
          = ∑ j, ∑ k, lam j * (lam j - lam k) ^ 2 * g2 j k := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun j _ => Finset.sum_congr rfl (fun k _ => ?_))
      rw [hgsym k j]
      ring
    have havg :
        ∑ j, ∑ k, ((lam j + lam k) / 2) * (lam j - lam k) ^ 2 * g2 j k
          = (∑ j, ∑ k, lam j * (lam j - lam k) ^ 2 * g2 j k
              + ∑ j, ∑ k, lam k * (lam j - lam k) ^ 2 * g2 j k) / 2 := by
      have hpt : ∀ j k,
          ((lam j + lam k) / 2) * (lam j - lam k) ^ 2 * g2 j k
            = (lam j * (lam j - lam k) ^ 2 * g2 j k + lam k * (lam j - lam k) ^ 2 * g2 j k) / 2 := by
        intro j k; ring
      simp_rw [hpt, ← Finset.sum_div, Finset.sum_add_distrib]
    rw [havg, hswap]
    ring
  -- Symmetrize the remainder sum
  have hrem_sym :
      ∑ j, ∑ k, (lam j ^ 2 * (L - lam j) + lam k ^ 2 * (L - lam k)) * g2 j k
        = 2 * ∑ j, lam j ^ 2 * (L - lam j) * (∑ k, g2 j k) := by
    have hsplit :
        ∑ j, ∑ k, (lam j ^ 2 * (L - lam j) + lam k ^ 2 * (L - lam k)) * g2 j k
          = (∑ j, ∑ k, lam j ^ 2 * (L - lam j) * g2 j k)
            + (∑ j, ∑ k, lam k ^ 2 * (L - lam k) * g2 j k) := by
      simp_rw [add_mul, Finset.sum_add_distrib]
    have hswap2 :
        ∑ j, ∑ k, lam k ^ 2 * (L - lam k) * g2 j k
          = ∑ j, ∑ k, lam j ^ 2 * (L - lam j) * g2 j k := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun j _ => Finset.sum_congr rfl (fun k _ => ?_))
      rw [hgsym k j]
    rw [hsplit, hswap2]
    have hfac :
        ∑ j, ∑ k, lam j ^ 2 * (L - lam j) * g2 j k
          = ∑ j, lam j ^ 2 * (L - lam j) * (∑ k, g2 j k) := by
      refine Finset.sum_congr rfl (fun j _ => ?_)
      rw [← Finset.mul_sum]
    rw [hfac]
    ring
  -- Bound the remainder sum using row budget ∑_k g2 j k ≤ η² / 4
  have hrem_bound :
      ∑ j, lam j ^ 2 * (L - lam j) * (∑ k, g2 j k)
        ≤ (η ^ 2 / 4) * (L * t - tr3) := by
    have hpt : ∀ j,
        lam j ^ 2 * (L - lam j) * (∑ k, g2 j k)
          ≤ lam j ^ 2 * (L - lam j) * (η ^ 2 / 4) := by
      intro j
      have hnonneg : 0 ≤ lam j ^ 2 * (L - lam j) :=
        mul_nonneg (sq_nonneg _) (sub_nonneg.mpr (hlam j))
      exact mul_le_mul_of_nonneg_left (hgrow j) hnonneg
    calc
      ∑ j, lam j ^ 2 * (L - lam j) * (∑ k, g2 j k)
          ≤ ∑ j, lam j ^ 2 * (L - lam j) * (η ^ 2 / 4) := Finset.sum_le_sum (fun j _ => hpt j)
      _ = (η ^ 2 / 4) * ∑ j, (L * lam j ^ 2 - lam j ^ 3) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl (fun j _ => ?_)
            ring
      _ = (η ^ 2 / 4) * (L * t - tr3) := by
            simp only [Finset.sum_sub_distrib, ← Finset.mul_sum]
            rfl
  -- Apply pointwise pair inequality
  have hmain :
      (L / 3) * S - (2 / 3) * (2 * ∑ j, lam j ^ 2 * (L - lam j) * (∑ k, g2 j k))
        ≤ ∑ j, ∑ k, lam j * (lam j - lam k) ^ 2 * g2 j k := by
    rw [hsym_sum, ← hrem_sym]
    have hpt : ∀ j k,
        ((L / 3) * (lam j - lam k) ^ 2
          - (2 / 3) * (lam j ^ 2 * (L - lam j) + lam k ^ 2 * (L - lam k))) * g2 j k
        ≤ ((lam j + lam k) / 2) * (lam j - lam k) ^ 2 * g2 j k :=
      fun j k => mul_le_mul_of_nonneg_right (full_pair_pair_ineq (hlam j) (hlam k)) (hg0 j k)
    have hsum :
        (∑ j : ι, ∑ k : ι,
          ((L / 3) * (lam j - lam k) ^ 2
            - (2 / 3) * (lam j ^ 2 * (L - lam j) + lam k ^ 2 * (L - lam k))) * g2 j k)
        ≤ ∑ j : ι, ∑ k : ι, ((lam j + lam k) / 2) * (lam j - lam k) ^ 2 * g2 j k :=
      Finset.sum_le_sum (fun j _ => Finset.sum_le_sum (fun k _ => hpt j k))
    have hlhs :
        ∑ j, ∑ k,
          ((L / 3) * (lam j - lam k) ^ 2
            - (2 / 3) * (lam j ^ 2 * (L - lam j) + lam k ^ 2 * (L - lam k))) * g2 j k
        = (L / 3) * S
          - (2 / 3) * ∑ j, ∑ k, (lam j ^ 2 * (L - lam j) + lam k ^ 2 * (L - lam k)) * g2 j k := by
      have hrew : ∀ j k,
          ((L / 3) * (lam j - lam k) ^ 2
            - (2 / 3) * (lam j ^ 2 * (L - lam j) + lam k ^ 2 * (L - lam k))) * g2 j k
          = (L / 3) * ((lam j - lam k) ^ 2 * g2 j k)
            - (2 / 3) * ((lam j ^ 2 * (L - lam j) + lam k ^ 2 * (L - lam k)) * g2 j k) := by
        intro j k; ring
      simp_rw [hrew, Finset.sum_sub_distrib, ← Finset.mul_sum]
      rfl
    linarith
  have hS : S = 2 - t := by
    have : t + S = 2 := hnorm
    linarith
  have hcomb :
      ((1 + η ^ 2 + 2) / 3) * tr3 + (L / 3) * (2 - (1 + η ^ 2) * t)
        = tr3 + (L / 3) * (2 - t) - (4 / 3) * ((η ^ 2 / 4) * (L * t - tr3)) := by
    ring
  change ((1 + η ^ 2 + 2) / 3) * tr3 + (L / 3) * (2 - (1 + η ^ 2) * t)
    ≤ tr3 + ∑ j, ∑ k, lam j * (lam j - lam k) ^ 2 * g2 j k
  rw [hS] at hmain
  linarith

/-- Theorem 11 of `coactivity-overhead-bound.md`: at `η = 2√2` with levels `{−√2, 0, √2}` and
positive port supported on the endpoints, the witness polynomial
`Q(q, s) = 9(q−2)³(q−1)s² + (q−1)(34q³−86q²+39q−9)s + q(20q³+12q²+19q+3)` is nonnegative
on `q ∈ [0, 1]`, `s ≥ 0`. -/
theorem theorem_11_witness_nonneg {q s : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hs0 : 0 ≤ s) :
    0 ≤ 9 * (q - 2) ^ 3 * (q - 1) * s ^ 2
      + (q - 1) * (34 * q ^ 3 - 86 * q ^ 2 + 39 * q - 9) * s
      + q * (20 * q ^ 3 + 12 * q ^ 2 + 19 * q + 3) := by
  have h1q : 0 ≤ 1 - q := by linarith
  have h2q : 0 ≤ 2 - q := by linarith
  have hA : 0 ≤ 9 * (q - 2) ^ 3 * (q - 1) := by
    have : 9 * (q - 2) ^ 3 * (q - 1) = 9 * (2 - q) ^ 3 * (1 - q) := by ring
    rw [this]; positivity
  have hB : 0 ≤ (q - 1) * (34 * q ^ 3 - 86 * q ^ 2 + 39 * q - 9) := by
    have hcub : 0 ≤ -(34 * q ^ 3 - 86 * q ^ 2 + 39 * q - 9) := by
      have : -(34 * q ^ 3 - 86 * q ^ 2 + 39 * q - 9)
          = 52 * (q - 39 / 104) ^ 2 + 351 / 208 + 34 * q ^ 2 * (1 - q) := by
        ring
      rw [this]; positivity
    have : (q - 1) * (34 * q ^ 3 - 86 * q ^ 2 + 39 * q - 9)
        = (1 - q) * (-(34 * q ^ 3 - 86 * q ^ 2 + 39 * q - 9)) := by ring
    rw [this]; exact mul_nonneg h1q hcub
  have hC : 0 ≤ q * (20 * q ^ 3 + 12 * q ^ 2 + 19 * q + 3) := by positivity
  have h1 : 0 ≤ 9 * (q - 2) ^ 3 * (q - 1) * s ^ 2 := mul_nonneg hA (sq_nonneg s)
  have h2 : 0 ≤ (q - 1) * (34 * q ^ 3 - 86 * q ^ 2 + 39 * q - 9) * s := mul_nonneg hB hs0
  linarith

/-- Theorem 12b of `coactivity-overhead-bound.md`: at `η = 2√2` with levels `{−√2, 0, √2}`,
arbitrary endpoint imbalance `s ∈ [0, 1]`, and cross-product positive port `u ∝ v × n₁`,
the witness polynomial `R(q, s)` satisfies `R(q, s) ≥ 12 / 5` on `[0, 1]²` by its exact
degree-`(6, 4)` Bernstein decomposition. -/
theorem theorem_12b_cross_product_ge {q s : ℝ}
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    (12 / 5 : ℝ) ≤ (72 * q ^ 4 - 180 * q ^ 3 + 162 * q ^ 2 - 63 * q + 9) * s ^ 2
      + (272 * q ^ 4 - 660 * q ^ 3 + 625 * q ^ 2 - 291 * q + 54) * s
      + (160 * q ^ 4 - 240 * q ^ 3 + 194 * q ^ 2 - 78 * q + 18) := by
  have h1q : 0 ≤ 1 - q := by linarith
  have h1s : 0 ≤ 1 - s := by linarith
  have hdiff :
      (72 * q ^ 4 - 180 * q ^ 3 + 162 * q ^ 2 - 63 * q + 9) * s ^ 2
        + (272 * q ^ 4 - 660 * q ^ 3 + 625 * q ^ 2 - 291 * q + 54) * s
        + (160 * q ^ 4 - 240 * q ^ 3 + 194 * q ^ 2 - 78 * q + 18) - (12 / 5 : ℝ)
      = (78 / 5 : ℝ) * (1 - q) ^ 6 * (1 - s) ^ 4 +
        (582 / 5 : ℝ) * (1 - q) ^ 6 * s * (1 - s) ^ 3 +
        (1323 / 5 : ℝ) * (1 - q) ^ 6 * s ^ 2 * (1 - s) ^ 2 +
        (1212 / 5 : ℝ) * (1 - q) ^ 6 * s ^ 3 * (1 - s) +
        (393 / 5 : ℝ) * (1 - q) ^ 6 * s ^ 4 +
        (78 / 5 : ℝ) * q * (1 - q) ^ 5 * (1 - s) ^ 4 +
        (477 / 5 : ℝ) * q * (1 - q) ^ 5 * s * (1 - s) ^ 3 +
        (918 / 5 : ℝ) * q * (1 - q) ^ 5 * s ^ 2 * (1 - s) ^ 2 +
        (717 / 5 : ℝ) * q * (1 - q) ^ 5 * s ^ 3 * (1 - s) +
        (198 / 5 : ℝ) * q * (1 - q) ^ 5 * s ^ 4 +
        (38 : ℝ) * q ^ 2 * (1 - q) ^ 4 * (1 - s) ^ 4 +
        (132 : ℝ) * q ^ 2 * (1 - q) ^ 4 * s * (1 - s) ^ 3 +
        (150 : ℝ) * q ^ 2 * (1 - q) ^ 4 * s ^ 2 * (1 - s) ^ 2 +
        (56 : ℝ) * q ^ 2 * (1 - q) ^ 4 * s ^ 3 * (1 - s) +
        (68 : ℝ) * q ^ 3 * (1 - q) ^ 3 * (1 - s) ^ 4 +
        (282 : ℝ) * q ^ 3 * (1 - q) ^ 3 * s * (1 - s) ^ 3 +
        (456 : ℝ) * q ^ 3 * (1 - q) ^ 3 * s ^ 2 * (1 - s) ^ 2 +
        (338 : ℝ) * q ^ 3 * (1 - q) ^ 3 * s ^ 3 * (1 - s) +
        (96 : ℝ) * q ^ 3 * (1 - q) ^ 3 * s ^ 4 +
        (58 : ℝ) * q ^ 4 * (1 - q) ^ 2 * (1 - s) ^ 4 +
        (174 : ℝ) * q ^ 4 * (1 - q) ^ 2 * s * (1 - s) ^ 3 +
        (183 : ℝ) * q ^ 4 * (1 - q) ^ 2 * s ^ 2 * (1 - s) ^ 2 +
        (76 : ℝ) * q ^ 4 * (1 - q) ^ 2 * s ^ 3 * (1 - s) +
        (9 : ℝ) * q ^ 4 * (1 - q) ^ 2 * s ^ 4 +
        (398 / 5 : ℝ) * q ^ 5 * (1 - q) * (1 - s) ^ 4 +
        (1257 / 5 : ℝ) * q ^ 5 * (1 - q) * s * (1 - s) ^ 3 +
        (1338 / 5 : ℝ) * q ^ 5 * (1 - q) * s ^ 2 * (1 - s) ^ 2 +
        (497 / 5 : ℝ) * q ^ 5 * (1 - q) * s ^ 3 * (1 - s) +
        (18 / 5 : ℝ) * q ^ 5 * (1 - q) * s ^ 4 +
        (258 / 5 : ℝ) * q ^ 6 * (1 - s) ^ 4 +
        (1032 / 5 : ℝ) * q ^ 6 * s * (1 - s) ^ 3 +
        (1548 / 5 : ℝ) * q ^ 6 * s ^ 2 * (1 - s) ^ 2 +
        (1032 / 5 : ℝ) * q ^ 6 * s ^ 3 * (1 - s) +
        (258 / 5 : ℝ) * q ^ 6 * s ^ 4 := by
    ring
  have hnn :
      0 ≤ (72 * q ^ 4 - 180 * q ^ 3 + 162 * q ^ 2 - 63 * q + 9) * s ^ 2
        + (272 * q ^ 4 - 660 * q ^ 3 + 625 * q ^ 2 - 291 * q + 54) * s
        + (160 * q ^ 4 - 240 * q ^ 3 + 194 * q ^ 2 - 78 * q + 18) - (12 / 5 : ℝ) := by
    rw [hdiff]
    positivity
  linarith

/-- Directional quarter-cap scalar finish (`coactivity-overhead-bound.md` §5, Codex `01a20c18`):
for `g ≥ 0`, `|τ| ≤ 1` (trace of `T` on an orthonormal pair `{w, x}`), and `u² ≤ 1`,
`|−(g / 2) τ u² / (1 + u²)| ≤ g / 4`. -/
theorem directional_quarter_cap_scalar {g τ u2 : ℝ}
    (hg : 0 ≤ g) (hτ : |τ| ≤ 1) (hu0 : 0 ≤ u2) (hu1 : u2 ≤ 1) :
    |(-(g / 2) * τ * u2) / (1 + u2)| ≤ g / 4 := by
  have hden : 0 < 1 + u2 := by linarith
  have hfrac : u2 / (1 + u2) ≤ 1 / 2 := by
    rw [div_le_div_iff₀ hden (by norm_num : (0 : ℝ) < 2)]
    linarith
  have hrew : |(-(g / 2) * τ * u2) / (1 + u2)| = (g / 2) * |τ| * (u2 / (1 + u2)) := by
    rw [abs_div, abs_of_pos hden, abs_mul, abs_mul, abs_neg,
        abs_of_nonneg (by linarith : 0 ≤ g / 2), abs_of_nonneg hu0]
    ring
  rw [hrew]
  have h1 : (g / 2) * |τ| ≤ g / 2 := by
    have := mul_le_mul_of_nonneg_left hτ (by linarith : 0 ≤ g / 2)
    linarith
  have h2 : (g / 2) * |τ| * (u2 / (1 + u2)) ≤ (g / 2) * (1 / 2) :=
    mul_le_mul h1 hfrac (div_nonneg hu0 hden.le) (by linarith)
  linarith

/-- Exact rational counterexample killing the ancilla cap `g² / (4(2 − g))` at `g = 1/5`
(`coactivity-overhead-bound.md` §5): at `s = 1/25`, `⟨w, D w⟩ = 1372525 / 242206969
= 1/180 + 4847531 / 43597254420 > (1/5)² / (4(2 − 1/5))`. -/
theorem middle_factor_counterexample_exceeds :
    let g : ℝ := 1 / 5
    let s : ℝ := g ^ 2
    7 * s * (5 - s) * (3 * s + 10) / (s ^ 2 - 5 * s + 50) ^ 2
      = g ^ 2 / (4 * (2 - g)) + 4847531 / 43597254420 := by
  norm_num

set_option maxHeartbeats 800000 in
/-- Theorem 12 of `coactivity-overhead-bound.md`: at `η = 2√2` with levels `{−√2, 0, √2}`,
equal endpoint masses of `v`, and any real positive port `u ⊥ v`, the witness polynomial
`P(q, z)` is nonnegative on `[0, 1]²` by its exact integer degree-`(8, 6)` Bernstein
decomposition. -/
theorem theorem_12_symmetric_endpoints_nonneg {q z : ℝ}
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hz0 : 0 ≤ z) (hz1 : z ≤ 1) :
    0 ≤ (20 * q ^ 4 - 130 * q ^ 3 + 226 * q ^ 2 - 122 * q + 6) * z ^ 3
      + (60 * q ^ 4 - 132 * q ^ 3 - 30 * q ^ 2 + 96 * q + 6) * z ^ 2
      + (60 * q ^ 4 + 10 * q ^ 3 - 21 * q ^ 2 - 55 * q + 6) * z
      + q * (20 * q ^ 3 + 12 * q ^ 2 + 19 * q + 3) := by
  have h1q : 0 ≤ 1 - q := by linarith
  have h1z : 0 ≤ 1 - z := by linarith
  set u := 1 - q
  set w := 1 - z
  have hbern :
      (20 * q ^ 4 - 130 * q ^ 3 + 226 * q ^ 2 - 122 * q + 6) * z ^ 3
        + (60 * q ^ 4 - 132 * q ^ 3 - 30 * q ^ 2 + 96 * q + 6) * z ^ 2
        + (60 * q ^ 4 + 10 * q ^ 3 - 21 * q ^ 2 - 55 * q + 6) * z
        + q * (20 * q ^ 3 + 12 * q ^ 2 + 19 * q + 3)
      = u ^ 8 * (6 * z * w ^ 5 + 36 * z ^ 2 * w ^ 4 + 90 * z ^ 3 * w ^ 3
          + 114 * z ^ 4 * w ^ 2 + 72 * z ^ 5 * w + 18 * z ^ 6)
        + q * u ^ 7 * (3 * w ^ 6 + 11 * z * w ^ 5 + 154 * z ^ 2 * w ^ 4 + 492 * z ^ 3 * w ^ 3
          + 617 * z ^ 4 * w ^ 2 + 337 * z ^ 5 * w + 66 * z ^ 6)
        + q ^ 2 * u ^ 6 * (40 * w ^ 6 + 2 * z * w ^ 5 + 220 * z ^ 2 * w ^ 4 + 1200 * z ^ 3 * w ^ 3
          + 1700 * z ^ 4 * w ^ 2 + 910 * z ^ 5 * w + 152 * z ^ 6)
        + q ^ 3 * u ^ 5 * (189 * w ^ 6 + 199 * z * w ^ 5 + 200 * z ^ 2 * w ^ 4 + 1590 * z ^ 3 * w ^ 3
          + 2725 * z ^ 4 * w ^ 2 + 1619 * z ^ 5 * w + 294 * z ^ 6)
        + q ^ 4 * u ^ 4 * (470 * w ^ 6 + 1110 * z * w ^ 5 + 1230 * z ^ 2 * w ^ 4 + 2130 * z ^ 3 * w ^ 3
          + 3060 * z ^ 4 * w ^ 2 + 1920 * z ^ 5 * w + 400 * z ^ 6)
        + q ^ 5 * u ^ 3 * (685 * w ^ 6 + 2441 * z * w ^ 5 + 3946 * z ^ 2 * w ^ 4 + 4440 * z ^ 3 * w ^ 3
          + 3779 * z ^ 4 * w ^ 2 + 1927 * z ^ 5 * w + 398 * z ^ 6)
        + q ^ 6 * u ^ 2 * (588 * w ^ 6 + 2686 * z * w ^ 5 + 5384 * z ^ 2 * w ^ 4 + 6252 * z ^ 3 * w ^ 3
          + 4492 * z ^ 4 * w ^ 2 + 1862 * z ^ 5 * w + 336 * z ^ 6)
        + q ^ 7 * u * (275 * w ^ 6 + 1477 * z * w ^ 5 + 3380 * z ^ 2 * w ^ 4 + 4230 * z ^ 3 * w ^ 3
          + 3055 * z ^ 4 * w ^ 2 + 1205 * z ^ 5 * w + 202 * z ^ 6)
        + q ^ 8 * (54 * w ^ 6 + 324 * z * w ^ 5 + 810 * z ^ 2 * w ^ 4 + 1080 * z ^ 3 * w ^ 3
          + 810 * z ^ 4 * w ^ 2 + 324 * z ^ 5 * w + 54 * z ^ 6) := by
    dsimp only [u, w]
    ring
  rw [hbern]
  positivity

/-- Theorem 13 of `coactivity-overhead-bound.md`: at `η = 2√2` with free middle level `s`
(`s² = 2v ∈ [0, 2]`), equal endpoint masses of `v`, and `u = (1, 0, −1)/√2`, the witness
polynomial `P(q, 2v)` is nonnegative on `[0, 1]²` by its exact integer degree-`(4, 4)`
Bernstein decomposition. -/
theorem theorem_13_off_center_nonneg {q v : ℝ}
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hv0 : 0 ≤ v) (hv1 : v ≤ 1) :
    0 ≤ (16 * q ^ 3 - 32 * q ^ 2 + 20 * q - 4) * (2 * v) ^ 4
      + (-79 * q ^ 3 + 245 * q ^ 2 - 140 * q + 28) * (2 * v) ^ 3
      + (313 * q ^ 3 - 551 * q ^ 2 + 410 * q - 64) * (2 * v) ^ 2
      + (-636 * q ^ 3 + 648 * q ^ 2 - 114 * q + 156) * (2 * v)
      + (720 * q ^ 3 + 432 * q ^ 2 + 684 * q + 108) := by
  have h1q : 0 ≤ 1 - q := by linarith
  have h1v : 0 ≤ 1 - v := by linarith
  have hbern :
      (16 * q ^ 3 - 32 * q ^ 2 + 20 * q - 4) * (2 * v) ^ 4
        + (-79 * q ^ 3 + 245 * q ^ 2 - 140 * q + 28) * (2 * v) ^ 3
        + (313 * q ^ 3 - 551 * q ^ 2 + 410 * q - 64) * (2 * v) ^ 2
        + (-636 * q ^ 3 + 648 * q ^ 2 - 114 * q + 156) * (2 * v)
        + (720 * q ^ 3 + 432 * q ^ 2 + 684 * q + 108)
      = (108 : ℝ) * (1 - q) ^ 4 * (1 - v) ^ 4 +
        (744 : ℝ) * (1 - q) ^ 4 * v * (1 - v) ^ 3 +
        (1328 : ℝ) * (1 - q) ^ 4 * v ^ 2 * (1 - v) ^ 2 +
        (1080 : ℝ) * (1 - q) ^ 4 * v ^ 3 * (1 - v) +
        (324 : ℝ) * (1 - q) ^ 4 * v ^ 4 +
        (1116 : ℝ) * q * (1 - q) ^ 3 * (1 - v) ^ 4 +
        (5484 : ℝ) * q * (1 - q) ^ 3 * v * (1 - v) ^ 3 +
        (10372 : ℝ) * q * (1 - q) ^ 3 * v ^ 2 * (1 - v) ^ 2 +
        (8532 : ℝ) * q * (1 - q) ^ 3 * v ^ 3 * (1 - v) +
        (2592 : ℝ) * q * (1 - q) ^ 3 * v ^ 4 +
        (3132 : ℝ) * q ^ 2 * (1 - q) ^ 2 * (1 - v) ^ 4 +
        (15012 : ℝ) * q ^ 2 * (1 - q) ^ 2 * v * (1 - v) ^ 3 +
        (27424 : ℝ) * q ^ 2 * (1 - q) ^ 2 * v ^ 2 * (1 - v) ^ 2 +
        (22284 : ℝ) * q ^ 2 * (1 - q) ^ 2 * v ^ 3 * (1 - v) +
        (6804 : ℝ) * q ^ 2 * (1 - q) ^ 2 * v ^ 4 +
        (4068 : ℝ) * q ^ 3 * (1 - q) * (1 - v) ^ 4 +
        (18156 : ℝ) * q ^ 3 * (1 - q) * v * (1 - v) ^ 3 +
        (30800 : ℝ) * q ^ 3 * (1 - q) * v ^ 2 * (1 - v) ^ 2 +
        (24228 : ℝ) * q ^ 3 * (1 - q) * v ^ 3 * (1 - v) +
        (7452 : ℝ) * q ^ 3 * (1 - q) * v ^ 4 +
        (1944 : ℝ) * q ^ 4 * (1 - v) ^ 4 +
        (7884 : ℝ) * q ^ 4 * v * (1 - v) ^ 3 +
        (12420 : ℝ) * q ^ 4 * v ^ 2 * (1 - v) ^ 2 +
        (9396 : ℝ) * q ^ 4 * v ^ 3 * (1 - v) +
        (2916 : ℝ) * q ^ 4 * v ^ 4 := by
    ring
  rw [hbern]
  positivity

/-- Sharp unrestricted onset (`sharp-unrestricted-onset.md` §3, `[R-047]`): exact identity
rewriting the contrast ratio `Rq = (2m / s)²` (with `s = m² + n² + W₂`) in terms of the
endpoint asymmetry `m − n` and weak-tail power `W₂`. -/
theorem sharp_onset_ratio_identity {m n W₂ : ℝ} (hm : 0 < m) (hn : 0 < n) (hW : 0 ≤ W₂) :
    (2 * m / (m ^ 2 + n ^ 2 + W₂)) ^ 2
      = n⁻¹ ^ 2 * (1 + ((m - n) ^ 2 + W₂) / (2 * m * n))⁻¹ ^ 2 := by
  have hs : 0 < m ^ 2 + n ^ 2 + W₂ := by positivity
  have h2mn : 0 < 2 * m * n := by positivity
  have hbr : 1 + ((m - n) ^ 2 + W₂) / (2 * m * n) = (m ^ 2 + n ^ 2 + W₂) / (2 * m * n) := by
    field_simp
    ring
  rw [hbr]
  field_simp

/-- Sharp unrestricted onset (`sharp-unrestricted-onset.md` §3, `[R-047]`): maximizing the
contrast-only quadratic `(9/2) ε d − 54 d²` yields `(3/32) ε²`, so dividing by `(6 ε)²`
gives the sharp leading coefficient `1 / 384`. -/
theorem sharp_onset_contrast_quad_le (ε d : ℝ) :
    (9 / 2 : ℝ) * ε * d - 54 * d ^ 2 ≤ (3 / 32 : ℝ) * ε ^ 2 := by
  have h : (3 / 32 : ℝ) * ε ^ 2 - ((9 / 2 : ℝ) * ε * d - 54 * d ^ 2)
      = 54 * (d - ε / 24) ^ 2 := by
    ring
  nlinarith [sq_nonneg (d - ε / 24)]

/-- Sharp unrestricted onset (`sharp-unrestricted-onset.md` §3, `[R-047]`): maximizing the
full-pair quadratic `(9/2) ε d − (441/4) d²` yields `(9/196) ε²`, so dividing by `(6 ε)²`
gives the sharp leading coefficient `1 / 784`. -/
theorem sharp_onset_full_pair_quad_le (ε d : ℝ) :
    (9 / 2 : ℝ) * ε * d - (441 / 4 : ℝ) * d ^ 2 ≤ (9 / 196 : ℝ) * ε ^ 2 := by
  have h : (9 / 196 : ℝ) * ε ^ 2 - ((9 / 2 : ℝ) * ε * d - (441 / 4 : ℝ) * d ^ 2)
      = (441 / 4 : ℝ) * (d - ε / 49) ^ 2 := by
    ring
  nlinarith [sq_nonneg (d - ε / 49)]

/-- Sharp unrestricted onset (`sharp-unrestricted-onset.md` §2, `[R-047]`): exact leading
2×2 anchor Schur cancellation at `η = 2√2`. With `V = (1, i√2)`, `A₀ = [[−1/9, −2i√2/9],
[2i√2/9, 1/9]]` (so `A₀⁻¹ = 9 A₀`), and `b = (i/9, −2√2/9)`, we have
`D = −i(V b† − b V†) = −10/9` and `D − b A₀⁻¹ b† = −1`. -/
theorem sharp_onset_schur_cancellation :
    let r2 : ℂ := (Real.sqrt 2 : ℂ)
    let V0 : ℂ := 1
    let V1 : ℂ := Complex.I * r2
    let b0 : ℂ := Complex.I / 9
    let b1 : ℂ := -(2 : ℂ) * r2 / 9
    let D : ℂ := -Complex.I * (V0 * starRingEnd ℂ b0 + V1 * starRingEnd ℂ b1
      - (b0 * starRingEnd ℂ V0 + b1 * starRingEnd ℂ V1))
    let inv00 : ℂ := -1
    let inv01 : ℂ := -(2 : ℂ) * Complex.I * r2
    let inv10 : ℂ := (2 : ℂ) * Complex.I * r2
    let inv11 : ℂ := 1
    let quad : ℂ := b0 * (inv00 * starRingEnd ℂ b0 + inv01 * starRingEnd ℂ b1)
      + b1 * (inv10 * starRingEnd ℂ b0 + inv11 * starRingEnd ℂ b1)
    D = -(10 / 9 : ℂ) ∧ D - quad = -1 := by
  have hr2 : ((Real.sqrt 2 : ℂ)) ^ 2 = 2 := by
    exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  have hconj : starRingEnd ℂ (Real.sqrt 2 : ℂ) = (Real.sqrt 2 : ℂ) := Complex.conj_ofReal _
  dsimp only
  simp only [map_div₀, map_neg, map_mul, map_ofNat, map_one, Complex.conj_I, hconj]
  constructor
  · ring_nf; rw [Complex.I_sq, hr2]; norm_num
  · ring_nf; rw [Complex.I_sq, hr2]; norm_num

/-- Damping wall Theorem 4j (`coactivity-overhead-bound.md`, `[R-047]`): soft-flux coupling
factor `(1 − p / 2)² (1 + p) ≤ 1` for `0 ≤ p ≤ 3` (used on `p ∈ [0, 1]`). -/
theorem damping_wall_soft_flux_factor {p : ℝ} (hp : p ≤ 3) :
    (1 - p / 2) ^ 2 * (1 + p) ≤ 1 := by
  have h : 1 - (1 - p / 2) ^ 2 * (1 + p) = p ^ 2 * (3 - p) / 4 := by ring
  have h3p : 0 ≤ 3 - p := by linarith
  have hnn : 0 ≤ p ^ 2 * (3 - p) / 4 := by positivity
  linarith

/-- Damping wall Theorem 4i (`coactivity-overhead-bound.md`, `[R-047]`): exact quadratic
maximum `(c − d)(d − l) · 4(2c − 1)(2l − 1) ≤ (c − l)² (2d − 1)²` underlying the second
fast-port bandwidth exclusion `η²(y + b)² ≥ 4(1 + 2y)(1 − 2b)`. -/
theorem damping_wall_fast_bandwidth_max (c l d : ℝ) :
    4 * (c - d) * (d - l) * (2 * c - 1) * (2 * l - 1) ≤ (c - l) ^ 2 * (2 * d - 1) ^ 2 := by
  have h : (c - l) ^ 2 * (2 * d - 1) ^ 2 - 4 * (c - d) * (d - l) * (2 * c - 1) * (2 * l - 1)
      = (2 * c * d - 4 * c * l + c + 2 * d * l - 2 * d + l) ^ 2 := by ring
  nlinarith [sq_nonneg (2 * c * d - 4 * c * l + c + 2 * d * l - 2 * d + l)]

/-- Damping wall Theorem 4j (`coactivity-overhead-bound.md`, `[R-047]`): exact chord upper
bound for the convex map `z ↦ z / (t z − 1/2)` on `[a, b]` whenever `t > 0` and
`t a > 1/2`. -/
theorem damping_wall_chord_convexity {t a b z : ℝ}
    (ht : 0 < t) (ha : 1 / 2 < t * a) (haz : a ≤ z) (hzb : z ≤ b) :
    (b - a) * (z / (t * z - 1 / 2))
      ≤ (b - z) * (a / (t * a - 1 / 2)) + (z - a) * (b / (t * b - 1 / 2)) := by
  set da : ℝ := t * a - 1 / 2
  set db : ℝ := t * b - 1 / 2
  set dz : ℝ := t * z - 1 / 2
  have hda : 0 < da := by dsimp [da]; linarith
  have hdz : 0 < dz := by dsimp [dz]; nlinarith
  have hdb : 0 < db := by dsimp [db]; nlinarith
  have hdiff :
      ((b - z) * (a / da) + (z - a) * (b / db)) - (b - a) * (z / dz)
      = (t / 2) * (b - a) * (z - a) * (b - z) / (da * db * dz) := by
    have hda' : da ≠ 0 := hda.ne'
    have hdb' : db ≠ 0 := hdb.ne'
    have hdz' : dz ≠ 0 := hdz.ne'
    field_simp
    dsimp only [da, db, dz]
    ring
  have hba : 0 ≤ b - a := by linarith
  have hza : 0 ≤ z - a := by linarith
  have hbz : 0 ≤ b - z := by linarith
  have hnn : 0 ≤ (t / 2) * (b - a) * (z - a) * (b - z) / (da * db * dz) := by
    positivity
  linarith

/-- Damping wall Theorem 4k (`coactivity-overhead-bound.md`, `[R-047]`): exact rational
excess `780228893461 / 30198366052416` above `5(1 + η²) = 125/16` for the relaxed
non-realizable pair `C = diag(4, 4/7)`, `W = [[181/80, 1/2], [1/2, 11/80]]` at `η = 3/4`
on readout `(20, 1)`. -/
theorem damping_wall_false_obstruction_excess :
    let c1 : ℝ := 4
    let c2 : ℝ := 4 / 7
    let d11 : ℝ := (c1 ^ 2 - 1) / 2 + 181 / 80
    let d12 : ℝ := 1 / 2
    let d22 : ℝ := (c2 ^ 2 - 1) / 2 + 11 / 80
    let bDb : ℝ := 400 * d11 + 40 * d12 + d22
    let q' : ℝ := 1713 / 490
    (bDb / (q' * 401)) ^ 2 = 125 / 16 + 780228893461 / 30198366052416 := by
  norm_num

/-- Theorem R1 (`mediated-relations-and-reflection-memory.md`): linear involution block
factorization `I - Q² = U * V`. -/
theorem involution_block_factorization {R : Type*} [Ring R] (Q U V : R)
    (h : Q ^ 2 + U * V = 1) : 1 - Q ^ 2 = U * V := by
  rw [← h]
  noncomm_ring

/-- Theorem R1 attainment: the map `(q, z) ↦ (Q q + z, (1 - Q²) q - Q z)` on `E ⊕ H`
satisfies `R² = I`. -/
theorem involution_attainment_identity {R : Type*} [Ring R] (Q q z : R) :
    let D := 1 - Q ^ 2
    Q * (Q * q + z) + (D * q - Q * z) = q ∧
    D * (Q * q + z) - Q * (D * q - Q * z) = z := by
  intro D
  dsimp [D]
  refine ⟨by noncomm_ring, by noncomm_ring⟩

/-- Theorem A3 (`mediated-relations-and-reflection-memory.md`): if `z₀ ≥ -1`, `η > 0`, and
the hold lasts `T ≥ 1 / η`, the clamped coordinate reaches `z₀ + η * T ≥ 0`. -/
theorem clamped_coordinate_arrival (z₀ η T : ℝ) (hz₀ : -1 ≤ z₀) (hη : 0 < η) (hT : 1 / η ≤ T) :
    0 ≤ z₀ + η * T := by
  have h1 : 1 ≤ η * T := by
    have h : η * (1 / η) ≤ η * T := mul_le_mul_of_nonneg_left hT (le_of_lt hη)
    rw [mul_one_div_cancel (ne_of_gt hη)] at h
    exact h
  linarith

/-- Stationary identifiability (`stationary-identifiability-and-loop-sign.md`):
the Lyapunov map `X ↦ 𝒦 X + X 𝒦†` has eigenvalues `λ + conj(μ)`. When `λ, μ` have strictly
positive real parts, their sum has strictly positive real part, so `λ + conj(μ) ≠ 0`, ensuring
uniqueness of the stationary covariance `C`. -/
theorem lyapunov_eigenvalue_sum_re_pos (lam μ : ℂ) (hlam : 0 < lam.re) (hμ : 0 < μ.re) :
    0 < (lam + star μ).re := by
  simp only [Complex.add_re, Complex.star_def, Complex.conj_re]
  linarith

theorem lyapunov_eigenvalue_ne_zero (lam μ : ℂ) (hlam : 0 < lam.re) (hμ : 0 < μ.re) :
    lam + star μ ≠ 0 := by
  intro h
  have hre : (lam + star μ).re = 0 := by rw [h, Complex.zero_re]
  have hpos := lyapunov_eigenvalue_sum_re_pos lam μ hlam hμ
  linarith

/-- Universal middle-factor defect state-independent lower bound shift identity:
for `c(g) = (1 - √(1 - g²)) / 2`, `c(1 - c) = g² / 4`. -/
theorem middle_factor_c_quad_prod (g : ℝ) (hg : g ^ 2 ≤ 1) :
    let c := (1 - Real.sqrt (1 - g ^ 2)) / 2
    c * (1 - c) = g ^ 2 / 4 := by
  intro c
  dsimp [c]
  have hpos : 0 ≤ 1 - g ^ 2 := by linarith
  have hsq : (Real.sqrt (1 - g ^ 2)) ^ 2 = 1 - g ^ 2 := Real.sq_sqrt hpos
  calc
    (1 - Real.sqrt (1 - g ^ 2)) / 2 * (1 - (1 - Real.sqrt (1 - g ^ 2)) / 2)
      = (1 - Real.sqrt (1 - g ^ 2)) / 2 * ((1 + Real.sqrt (1 - g ^ 2)) / 2) := by ring
    _ = (1 - (Real.sqrt (1 - g ^ 2)) ^ 2) / 4 := by ring
    _ = (1 - (1 - g ^ 2)) / 4 := by rw [hsq]
    _ = g ^ 2 / 4 := by ring

/-- Exact shift at `g = 4/5`: `c(4/5) = 1/5 = g/4`. -/
theorem middle_factor_c_at_four_fifths :
    (1 - Real.sqrt (1 - (4 / 5 : ℝ) ^ 2)) / 2 = 1 / 5 := by
  have h : (4 / 5 : ℝ) ^ 2 = 16 / 25 := by norm_num
  rw [h]
  have hsub : (1 : ℝ) - 16 / 25 = 9 / 25 := by norm_num
  rw [hsub]
  have hsq : Real.sqrt (9 / 25) = 3 / 5 := by
    rw [show (9 / 25 : ℝ) = (3 / 5) ^ 2 by norm_num]
    exact Real.sqrt_sq (by norm_num)
  rw [hsq]
  norm_num

/-- Exact shift at `g = √3 / 2`: `c(√3 / 2) = 1/4`. -/
theorem middle_factor_c_at_sqrt_three_halves :
    (1 - Real.sqrt (1 - (Real.sqrt 3 / 2) ^ 2)) / 2 = 1 / 4 := by
  have hpos : (0 : ℝ) ≤ 3 := by norm_num
  have hsq : (Real.sqrt 3 / 2) ^ 2 = 3 / 4 := by
    have h3 : (Real.sqrt 3) ^ 2 = 3 := Real.sq_sqrt hpos
    calc
      (Real.sqrt 3 / 2) ^ 2 = (Real.sqrt 3) ^ 2 / 4 := by ring
      _ = 3 / 4 := by rw [h3]
  rw [hsq]
  have hsub : (1 : ℝ) - 3 / 4 = 1 / 4 := by norm_num
  rw [hsub]
  have hsq2 : Real.sqrt (1 / 4) = 1 / 2 := by
    rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num]
    exact Real.sqrt_sq (by norm_num)
  rw [hsq2]
  norm_num

/-- State-independent operator square identity on an arbitrary unit vector:
for `Q_c = Op - (1 - c)I`, `‖Op v‖² - (1 - c)(2⟨Op⟩ - 1) = ‖Q_c v‖² + c(1 - c)`. -/
theorem middle_factor_op_square_identity (op_sq x c : ℝ) :
    op_sq - (1 - c) * (2 * x - 1) = (op_sq - 2 * (1 - c) * x + (1 - c) ^ 2) + c * (1 - c) := by
  ring

/-- Exterior volume element factorizes under `u = D / r`: `r * (r * u) = r^2 * u`. -/
theorem exterior_volume_factorization_algebra (r u : ℝ) :
    r * (r * u) = r ^ 2 * u := by
  ring

/-- Interior volume element quadratic factor: `(D * e) * (D * e) = D^2 * e^2`. -/
theorem interior_volume_factorization_algebra (D e : ℝ) :
    (D * e) * (D * e) = D ^ 2 * e ^ 2 := by
  ring

/-- Optimal Bayes classification accuracy with equal priors:
`1/2 * (1/2) + 1/2 * (3/4) = 5/8`. -/
theorem bayes_classification_accuracy_rational :
    (1 / 2 : ℚ) * (1 / 2) + (1 / 2) * (3 / 4) = 5 / 8 := by
  norm_num

end ObeliskV3M.Acquisition
