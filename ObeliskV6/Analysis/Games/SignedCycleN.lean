import ObeliskV6.Analysis.Games.Rigidity

/-!
# Games — the signed cycle of `n` ports: the bound `n cos(π/n)` for every `n`

Mathlib. Ports `x 0, …, x (n − 1)` (`n = m + 2`) in any real algebra `R`, a linear functional `φ`
that is nonnegative on the squares of a submodule `S` holding the ports (for matrices: real symmetric
matrices and `φ = tr(ρ ·)` with `ρ` positive semidefinite). The signed cycle, with its one negative
edge closing the loop, is

  `cyc = Σ_{j ≤ m} (x_j x_{j+1} + x_{j+1} x_j) − (x_{m+1} x_0 + x_0 x_{m+1})`,

twice the signed sum of sequential correlations `C₀₁ + C₁₂ + ⋯ + C_{m,m+1} − C_{m+1,0}`.

* `cycle_bound`: `φ(cyc) ≤ 2cos(π/n) Σ_j φ(x_j²)`.
* `cycle_bound_involutions`: for involutions and `φ 1 = 1`, the signed cycle value `φ(cyc)/2` is
  at most **`n cos(π/n)`**, for every `n ≥ 2` (`n = 3`: `3/2`; `n = 4`: `2√2`, as in
  `Forms.SignedCycle` and `Rigidity`).
* `cycle_bound_matrix`: the same for real symmetric involutions and any state `ρ`.
* `cycle_attained`: with `X Z` anticommuting involutions and `x_j = cos(jπ/n) X + sin(jπ/n) Z`,
  `cyc = 2n cos(π/n)`: the bound is the maximum, reached with the step `π/n` between neighbours.
* **Saturation** (`saturated_form`, `saturated_rigid`, `saturated_pairs`, `saturated_pairs_matrix`):
  if a faithful functional (`φ(v²) = 0 ⇒ v = 0` on `S`; for matrices a positive definite state)
  attains the bound, every square of the sum of squares vanishes, so the ports lie on one circle,
  `x_j = sin((j+½)π/n) P + cos((j+½)π/n) Q`; for involutions and `n ≥ 3`, `P, Q` are anticommuting
  involutions, and every pair of ports, tested or not, has `x_j x_k + x_k x_j = 2cos((j − k)π/n)`.
  The step `π/n` and the round cone are forced; none is among the premises.
* **Near the bound** (`deficit_eq`, `deficit_term_le`): the deficit `Δ = n cos(π/n) − φ(cyc)/2`
  is half the sum of squares, so each square is at most `2Δ/(s_j s_{j+1})`.

How it goes. With `θ = π/n` and `s_j = sin((j + ½)θ) > 0` (so `s_{j−1} + s_{j+1} = 2cos θ s_j`,
`s_{n−1} = s_0`, `s_n = −s_0`), put `z_j = x_j/s_j`, `d_j = z_j − z_{j+1}`, `D = Σ d_j = z_0 − z_{n−1}`.
Then `2cos θ Σ φ(x_j²) − φ(cyc) = Σ_j s_j s_{j+1} φ(d_j²) − s_0² φ(D²)` (`gap_eq`): the frustrated
edge enters with a minus sign. The weights telescope, `Σ_j s_0²/(s_j s_{j+1}) = 1` (`telescope`,
from `sin θ/(s_j s_{j+1}) = cot((j+½)θ) − cot((j+3/2)θ)`), and that is exactly what makes
`Σ_j s_j s_{j+1} φ((d_j − c_j D)²)`, with `c_j = s_0²/(s_j s_{j+1})`, equal to the gap (`gap_sos`). So
the gap is a sum of squares and the bound holds; the equality in Cauchy–Schwarz is why the bound is
reached.

Prior work: chained Bell inequalities (Braunstein–Caves), and Wehner's tight bound for them (S.
Wehner, *Phys. Rev. A* 73 (2006) 022110); this module proves the sequential (one-system) form in any
real algebra, with an explicit sum of squares.
-/

namespace ObeliskV6.Analysis.Games.SignedCycleN

open Finset Real Matrix

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

/-- The step `θ = π/(m+2)`. -/
noncomputable def θ (m : ℕ) : ℝ := π / (m + 2)

/-- The angle `(j + ½)θ`. -/
noncomputable def ang (m j : ℕ) : ℝ := ((j : ℝ) + 1 / 2) * θ m

/-- The weight `s_j = sin((j + ½)θ)`. -/
noncomputable def s (m j : ℕ) : ℝ := Real.sin (ang m j)

theorem θ_pos (m : ℕ) : 0 < θ m := div_pos pi_pos (by positivity)

theorem θ_mul (m : ℕ) : ((m : ℝ) + 2) * θ m = π := by
  unfold θ; field_simp

theorem θ_lt_pi (m : ℕ) : θ m < π := by
  have h := θ_mul m; have := θ_pos m
  nlinarith

theorem s_pos (m j : ℕ) (hj : j < m + 2) : 0 < s m j := by
  unfold s ang
  apply Real.sin_pos_of_pos_of_lt_pi
  · have := θ_pos m; positivity
  · have h := θ_mul m; have := θ_pos m
    have hj' : (j : ℝ) + 1 ≤ m + 2 := by exact_mod_cast hj
    nlinarith

/-- `s_j + s_{j+2} = 2cos θ s_{j+1}`. -/
theorem s_rec (m j : ℕ) : s m j + s m (j + 2) = 2 * Real.cos (θ m) * s m (j + 1) := by
  unfold s
  have e1 : ang m j = ang m (j + 1) - θ m := by unfold ang; push_cast; ring
  have e2 : ang m (j + 2) = ang m (j + 1) + θ m := by unfold ang; push_cast; ring
  rw [e1, e2, Real.sin_sub, Real.sin_add]; ring

/-- `s_1 − s_0 = 2cos θ s_0`. -/
theorem s_start (m : ℕ) : s m 1 - s m 0 = 2 * Real.cos (θ m) * s m 0 := by
  unfold s
  have e1 : ang m 1 = ang m 0 + θ m := by unfold ang; push_cast; ring
  have e2 : θ m = 2 * ang m 0 := by unfold ang; push_cast; ring
  rw [e1, Real.sin_add, e2, Real.sin_two_mul, Real.cos_two_mul]; ring

/-- `s_{m+1} = s_0`. -/
theorem s_last (m : ℕ) : s m (m + 1) = s m 0 := by
  unfold s
  have : ang m (m + 1) = π - ang m 0 := by
    unfold ang; have h := θ_mul m; push_cast; linarith
  rw [this, Real.sin_pi_sub]

/-- `s_{m+2} = −s_0`. -/
theorem s_end (m : ℕ) : s m (m + 2) = -s m 0 := by
  unfold s
  have : ang m (m + 2) = ang m 0 + π := by
    unfold ang; have h := θ_mul m; push_cast; linarith
  rw [this, Real.sin_add_pi]

theorem cos_last (m : ℕ) : Real.cos (ang m (m + 1)) = -Real.cos (ang m 0) := by
  have : ang m (m + 1) = π - ang m 0 := by
    unfold ang; have h := θ_mul m; push_cast; linarith
  rw [this, Real.cos_pi_sub]

/-- **The weights telescope**: `Σ_{j ≤ m} s_0²/(s_j s_{j+1}) = 1`. -/
theorem telescope (m : ℕ) :
    ∑ j ∈ range (m + 1), s m 0 ^ 2 / (s m j * s m (j + 1)) = 1 := by
  have hθ : 0 < Real.sin (θ m) := Real.sin_pos_of_pos_of_lt_pi (θ_pos m) (θ_lt_pi m)
  have key : ∀ j ∈ range (m + 1), s m 0 ^ 2 / (s m j * s m (j + 1)) =
      s m 0 ^ 2 / Real.sin (θ m) *
        (Real.cos (ang m j) / s m j - Real.cos (ang m (j + 1)) / s m (j + 1)) := by
    intro j hj
    have hj' := mem_range.1 hj
    have h1 := s_pos m j (by omega); have h2 := s_pos m (j + 1) (by omega)
    have e : Real.sin (θ m) = s m (j + 1) * Real.cos (ang m j) - Real.cos (ang m (j + 1)) * s m j := by
      unfold s
      have : θ m = ang m (j + 1) - ang m j := by unfold ang; push_cast; ring
      rw [this, Real.sin_sub]
    field_simp
    rw [e]; ring
  rw [sum_congr rfl key, ← mul_sum, sum_range_sub' (fun j => Real.cos (ang m j) / s m j),
    cos_last, s_last]
  have h0 := s_pos m 0 (by omega)
  have e2 : Real.sin (θ m) = 2 * s m 0 * Real.cos (ang m 0) := by
    unfold s
    have : θ m = 2 * ang m 0 := by unfold ang; push_cast; ring
    rw [this, Real.sin_two_mul]
  rw [e2]
  have hc : Real.cos (ang m 0) ≠ 0 := by
    intro hc; rw [hc] at e2; linarith
  field_simp
  ring

/-! ## The bound in any real algebra -/

variable {R : Type*} [Ring R] [Algebra ℝ R]

/-- The signed cycle `Σ_{j ≤ m} (x_j x_{j+1} + x_{j+1} x_j) − (x_{m+1} x_0 + x_0 x_{m+1})`. -/
def cyc (m : ℕ) (x : ℕ → R) : R :=
  ∑ j ∈ range (m + 1), (x j * x (j + 1) + x (j + 1) * x j) - (x (m + 1) * x 0 + x 0 * x (m + 1))

/-- The scalar bookkeeping: `Σ_j [(s_{j+1}/s_j) p_j + (s_j/s_{j+1}) p_{j+1}] − p_0 − p_{m+1}
= 2cos θ Σ_j p_j`. -/
theorem weights_sum (m : ℕ) (p : ℕ → ℝ) :
    ∑ j ∈ range (m + 1), (s m (j + 1) / s m j * p j + s m j / s m (j + 1) * p (j + 1))
      - p 0 - p (m + 1) = 2 * Real.cos (θ m) * ∑ j ∈ range (m + 2), p j := by
  set c := 2 * Real.cos (θ m)
  have hs : ∀ j, j < m + 2 → s m j ≠ 0 := fun j hj => (s_pos m j hj).ne'
  have hrec : ∀ j ∈ range (m + 1), c * p (j + 1) =
      s m (j + 2) / s m (j + 1) * p (j + 1) + s m j / s m (j + 1) * p (j + 1) := by
    intro j hj
    have hj' := mem_range.1 hj
    have h1 := hs (j + 1) (by omega)
    have := s_rec m j
    field_simp
    linear_combination (-p (j + 1)) * this
  have hshift : ∑ j ∈ range (m + 1), s m (j + 2) / s m (j + 1) * p (j + 1) =
      ∑ j ∈ range (m + 1), s m (j + 1) / s m j * p j
        + s m (m + 2) / s m (m + 1) * p (m + 1) - s m 1 / s m 0 * p 0 := by
    have h1 := sum_range_succ' (fun j => s m (j + 1) / s m j * p j) (m + 1)
    have h2 := sum_range_succ (fun j => s m (j + 1) / s m j * p j) (m + 1)
    simp only [add_assoc, Nat.reduceAdd, zero_add] at h1 h2
    linarith
  have hL : ∑ j ∈ range (m + 1), (s m (j + 1) / s m j * p j + s m j / s m (j + 1) * p (j + 1)) =
      ∑ j ∈ range (m + 1), s m (j + 1) / s m j * p j
        + ∑ j ∈ range (m + 1), s m j / s m (j + 1) * p (j + 1) := sum_add_distrib
  have hR : ∑ j ∈ range (m + 2), p j = ∑ j ∈ range (m + 1), p (j + 1) + p 0 :=
    sum_range_succ' p (m + 1)
  have hR2 : c * ∑ j ∈ range (m + 1), p (j + 1) =
      ∑ j ∈ range (m + 1), s m (j + 2) / s m (j + 1) * p (j + 1)
        + ∑ j ∈ range (m + 1), s m j / s m (j + 1) * p (j + 1) := by
    rw [mul_sum, sum_congr rfl hrec, sum_add_distrib]
  rw [hR, mul_add, hR2, hshift, hL, s_end, s_last]
  have h0 := hs 0 (by omega)
  have hst := s_start m
  have e1 : -s m 0 / s m 0 * p (m + 1) = -p (m + 1) := by field_simp
  have e2 : c * p 0 - s m 1 / s m 0 * p 0 = -p 0 := by
    field_simp; linear_combination (-p 0) * hst
  linarith [e1, e2]

variable (φ : R →ₗ[ℝ] ℝ) (S : Submodule ℝ R) (x : ℕ → R)

/-- `z_j = x_j / s_j`. -/
noncomputable def z (m : ℕ) (j : ℕ) : R := (s m j)⁻¹ • x j

/-- `d_j = z_j − z_{j+1}`. -/
noncomputable def d (m : ℕ) (j : ℕ) : R := z x m j - z x m (j + 1)

/-- `D = z_0 − z_{m+1} = Σ_{j ≤ m} d_j`. -/
noncomputable def D (m : ℕ) : R := z x m 0 - z x m (m + 1)

theorem sum_d (m : ℕ) : ∑ j ∈ range (m + 1), d x m j = D x m := by
  unfold d D; exact sum_range_sub' _ _

/-- **The gap**: `2cos θ Σ φ(x_j²) − φ(cyc) = Σ_j s_j s_{j+1} φ(d_j²) − s_0² φ(D²)`. -/
theorem gap_eq (m : ℕ) :
    2 * Real.cos (θ m) * ∑ j ∈ range (m + 2), φ (x j * x j) - φ (cyc m x) =
      ∑ j ∈ range (m + 1), s m j * s m (j + 1) * φ (d x m j * d x m j)
        - s m 0 ^ 2 * φ (D x m * D x m) := by
  have hs : ∀ j, j < m + 2 → s m j ≠ 0 := fun j hj => (s_pos m j hj).ne'
  have term : ∀ j ∈ range (m + 1), s m j * s m (j + 1) * φ (d x m j * d x m j) =
      (s m (j + 1) / s m j * φ (x j * x j) + s m j / s m (j + 1) * φ (x (j + 1) * x (j + 1)))
        - φ (x j * x (j + 1) + x (j + 1) * x j) := by
    intro j hj
    have hj' := mem_range.1 hj
    have h1 := hs j (by omega); have h2 := hs (j + 1) (by omega)
    unfold d z
    simp only [sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, smul_smul, map_sub, map_smul,
      map_add, smul_eq_mul]
    field_simp
    ring
  have last : s m 0 ^ 2 * φ (D x m * D x m) =
      φ (x 0 * x 0) + φ (x (m + 1) * x (m + 1)) - φ (x (m + 1) * x 0 + x 0 * x (m + 1)) := by
    have h0 := hs 0 (by omega)
    unfold D z
    rw [s_last]
    simp only [sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, smul_smul, map_sub, map_smul,
      map_add, smul_eq_mul]
    field_simp
    ring
  rw [sum_congr rfl term, last, sum_sub_distrib, ← weights_sum m (fun j => φ (x j * x j))]
  unfold cyc
  rw [map_sub, map_sum]
  ring

/-- **The gap is a sum of squares**: with `c_j = s_0²/(s_j s_{j+1})`,
`Σ_j s_j s_{j+1} φ((d_j − c_j D)²) = Σ_j s_j s_{j+1} φ(d_j²) − s_0² φ(D²)`. -/
theorem gap_sos (m : ℕ) :
    ∑ j ∈ range (m + 1), s m j * s m (j + 1) *
        φ ((d x m j - (s m 0 ^ 2 / (s m j * s m (j + 1))) • D x m) *
          (d x m j - (s m 0 ^ 2 / (s m j * s m (j + 1))) • D x m)) =
      ∑ j ∈ range (m + 1), s m j * s m (j + 1) * φ (d x m j * d x m j)
        - s m 0 ^ 2 * φ (D x m * D x m) := by
  have hs : ∀ j, j < m + 2 → s m j ≠ 0 := fun j hj => (s_pos m j hj).ne'
  have term : ∀ j ∈ range (m + 1), s m j * s m (j + 1) *
        φ ((d x m j - (s m 0 ^ 2 / (s m j * s m (j + 1))) • D x m) *
          (d x m j - (s m 0 ^ 2 / (s m j * s m (j + 1))) • D x m)) =
      s m j * s m (j + 1) * φ (d x m j * d x m j)
        - s m 0 ^ 2 * (φ (d x m j * D x m) + φ (D x m * d x m j))
        + s m 0 ^ 2 * (s m 0 ^ 2 / (s m j * s m (j + 1))) * φ (D x m * D x m) := by
    intro j hj
    have hj' := mem_range.1 hj
    have h1 := hs j (by omega); have h2 := hs (j + 1) (by omega)
    simp only [sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, smul_smul, map_sub, map_smul,
      smul_eq_mul]
    field_simp
    ring
  rw [sum_congr rfl term, sum_add_distrib, sum_sub_distrib, ← mul_sum, ← sum_mul, ← mul_sum,
    telescope, sum_add_distrib, ← map_sum, ← map_sum, ← sum_mul, ← mul_sum, sum_d]
  ring

variable {φ S x}

/-- **The bound**: `φ(cyc) ≤ 2cos(π/n) Σ_j φ(x_j²)`, with `n = m + 2`. -/
theorem cycle_bound (m : ℕ) (hx : ∀ j, x j ∈ S) (hpos : ∀ v ∈ S, 0 ≤ φ (v * v)) :
    φ (cyc m x) ≤ 2 * Real.cos (π / (m + 2)) * ∑ j ∈ range (m + 2), φ (x j * x j) := by
  have hz : ∀ j, z x m j ∈ S := fun j => S.smul_mem _ (hx j)
  have hd : ∀ j, d x m j ∈ S := fun j => S.sub_mem (hz j) (hz (j + 1))
  have hD : D x m ∈ S := S.sub_mem (hz 0) (hz (m + 1))
  have hnn : 0 ≤ ∑ j ∈ range (m + 1), s m j * s m (j + 1) *
        φ ((d x m j - (s m 0 ^ 2 / (s m j * s m (j + 1))) • D x m) *
          (d x m j - (s m 0 ^ 2 / (s m j * s m (j + 1))) • D x m)) := by
    apply sum_nonneg
    intro j hj
    have hj' := mem_range.1 hj
    have h1 := s_pos m j (by omega); have h2 := s_pos m (j + 1) (by omega)
    exact mul_nonneg (by positivity) (hpos _ (S.sub_mem (hd j) (S.smul_mem _ hD)))
  rw [gap_sos, ← gap_eq] at hnn
  have : θ m = π / (m + 2) := rfl
  rw [← this]
  linarith

/-- **`n cos(π/n)` for every `n`**: for involutions and `φ 1 = 1`, the signed cycle value
`φ(cyc)/2` is at most `n cos(π/n)`. -/
theorem cycle_bound_involutions (m : ℕ) (hx : ∀ j, x j ∈ S) (hpos : ∀ v ∈ S, 0 ≤ φ (v * v))
    (hU : ∀ j, x j * x j = 1) (h1 : φ 1 = 1) :
    φ (cyc m x) / 2 ≤ ((m : ℝ) + 2) * Real.cos (π / (m + 2)) := by
  have := cycle_bound m hx hpos
  simp only [hU, h1, sum_const, card_range, nsmul_eq_mul, mul_one] at this
  push_cast at this
  linarith

/-! ## Matrices -/

/-- Real symmetric matrices as a submodule. -/
def symm (ι : Type*) [Fintype ι] : Submodule ℝ (Matrix ι ι ℝ) where
  carrier := {X | Xᵀ = X}
  add_mem' := by intro a b ha hb; simp_all [Set.mem_ofPred_eq, Matrix.transpose_add]
  zero_mem' := by simp
  smul_mem' := by intro c a ha; simp_all [Set.mem_ofPred_eq, Matrix.transpose_smul]

/-- **Matrices**: for real symmetric involutions `U_j` and any state `ρ`, the signed cycle value
`tr(ρ cyc)/2` is at most `n cos(π/n)`. -/
theorem cycle_bound_matrix {ι : Type*} [Fintype ι] [DecidableEq ι] (m : ℕ)
    {ρ : Matrix ι ι ℝ} (hρ : ρ.PosSemidef) (htr : ρ.trace = 1) (U : ℕ → Matrix ι ι ℝ)
    (hs : ∀ j, (U j)ᵀ = U j) (hU : ∀ j, U j * U j = 1) :
    (ρ * cyc m U).trace / 2 ≤ ((m : ℝ) + 2) * Real.cos (π / (m + 2)) := by
  have := cycle_bound_involutions (φ := (Matrix.traceLinearMap ι ℝ ℝ).comp (LinearMap.mulLeft ℝ ρ))
    (S := symm ι) (x := U) m hs
    (fun v hv => ObeliskV6.Analysis.Games.Rigidity.trace_sq_nonneg hρ hv) hU (by simpa using htr)
  simpa using this

/-! ## The bound is reached -/

theorem pair (X Z : R) (hX : X * X = 1) (hZ : Z * Z = 1) (hXZ : X * Z + Z * X = 0)
    (a b c e : ℝ) :
    (a • X + b • Z) * (c • X + e • Z) + (c • X + e • Z) * (a • X + b • Z) =
      (2 * (a * c + b * e)) • (1 : R) := by
  have hZX : Z * X = -(X * Z) := eq_neg_of_add_eq_zero_right hXZ
  simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, smul_smul, hX, hZ, hZX, smul_neg]
  module

/-- **Attained**: with anticommuting involutions `X, Z` and `x_j = cos(jθ) X + sin(jθ) Z`,
`cyc = 2n cos(π/n)`. -/
theorem cycle_attained (m : ℕ) (X Z : R) (hX : X * X = 1) (hZ : Z * Z = 1)
    (hXZ : X * Z + Z * X = 0) :
    cyc m (fun j => Real.cos (j * θ m) • X + Real.sin (j * θ m) • Z) =
      (2 * ((m : ℝ) + 2) * Real.cos (π / (m + 2))) • (1 : R) := by
  have e1 : ∀ j : ℕ, Real.cos ((j : ℝ) * θ m) * Real.cos (((j + 1 : ℕ) : ℝ) * θ m)
      + Real.sin ((j : ℝ) * θ m) * Real.sin (((j + 1 : ℕ) : ℝ) * θ m) = Real.cos (θ m) := by
    intro j
    rw [← Real.cos_sub]
    push_cast
    rw [show (j : ℝ) * θ m - (j + 1) * θ m = -θ m by ring, Real.cos_neg]
  have e2 : Real.cos (((m + 1 : ℕ) : ℝ) * θ m) * Real.cos (((0 : ℕ) : ℝ) * θ m)
      + Real.sin (((m + 1 : ℕ) : ℝ) * θ m) * Real.sin (((0 : ℕ) : ℝ) * θ m) = -Real.cos (θ m) := by
    rw [← Real.cos_sub]
    push_cast
    rw [show ((m : ℝ) + 1) * θ m - 0 * θ m = π - θ m by have := θ_mul m; linarith, Real.cos_pi_sub]
  unfold cyc
  simp only [pair X Z hX hZ hXZ, e1, e2, sum_const, card_range]
  rw [← Nat.cast_smul_eq_nsmul ℝ, smul_smul, ← sub_smul]
  have e3 : ((m + 1 : ℕ) : ℝ) * (2 * Real.cos (θ m)) - 2 * -Real.cos (θ m) =
      2 * ((m : ℝ) + 2) * Real.cos (π / (m + 2)) := by
    unfold θ; push_cast; ring
  rw [e3]

/-! ## Near the bound: the deficit controls every square -/

/-- **The deficit is the sum of squares**: for involutions and `φ 1 = 1`, with
`Δ = n cos(π/n) − φ(cyc)/2`, `Σ_j s_j s_{j+1} φ((d_j − c_j D)²) = 2Δ`. -/
theorem deficit_eq (m : ℕ) (hU : ∀ j, x j * x j = 1) (h1 : φ 1 = 1) :
    ∑ j ∈ range (m + 1), s m j * s m (j + 1) *
        φ ((d x m j - (s m 0 ^ 2 / (s m j * s m (j + 1))) • D x m) *
          (d x m j - (s m 0 ^ 2 / (s m j * s m (j + 1))) • D x m)) =
      2 * (((m : ℝ) + 2) * Real.cos (π / (m + 2)) - φ (cyc m x) / 2) := by
  rw [gap_sos, ← gap_eq]
  simp only [hU, h1, sum_const, card_range, nsmul_eq_mul, mul_one]
  have : θ m = π / (m + 2) := rfl
  rw [this]; push_cast; ring

/-- **Robustness**: each square is at most `2Δ/(s_j s_{j+1})`: a small deficit puts every
port near the circle of the saturated form. -/
theorem deficit_term_le (m : ℕ) (hx : ∀ j, x j ∈ S) (hpos : ∀ v ∈ S, 0 ≤ φ (v * v))
    (hU : ∀ j, x j * x j = 1) (h1 : φ 1 = 1) (j : ℕ) (hj : j < m + 1) :
    φ ((d x m j - (s m 0 ^ 2 / (s m j * s m (j + 1))) • D x m) *
        (d x m j - (s m 0 ^ 2 / (s m j * s m (j + 1))) • D x m)) ≤
      2 * (((m : ℝ) + 2) * Real.cos (π / (m + 2)) - φ (cyc m x) / 2) /
        (s m j * s m (j + 1)) := by
  have hz : ∀ j, z x m j ∈ S := fun j => S.smul_mem _ (hx j)
  have hd : ∀ j, d x m j ∈ S := fun j => S.sub_mem (hz j) (hz (j + 1))
  have hD : D x m ∈ S := S.sub_mem (hz 0) (hz (m + 1))
  have hnn : ∀ i ∈ range (m + 1), 0 ≤ s m i * s m (i + 1) *
        φ ((d x m i - (s m 0 ^ 2 / (s m i * s m (i + 1))) • D x m) *
          (d x m i - (s m 0 ^ 2 / (s m i * s m (i + 1))) • D x m)) := by
    intro i hi
    have hi' := mem_range.1 hi
    have h1 := s_pos m i (by omega); have h2 := s_pos m (i + 1) (by omega)
    exact mul_nonneg (by positivity) (hpos _ (S.sub_mem (hd i) (S.smul_mem _ hD)))
  have hle := single_le_sum hnn (mem_range.2 hj)
  rw [deficit_eq m hU h1] at hle
  have h1 := s_pos m j (by omega); have h2 := s_pos m (j + 1) (by omega)
  rw [le_div_iff₀ (by positivity)]
  linarith

/-! ## Saturation on a faithful state forces the step `π/n` -/

/-- `s_0²/(s_j s_{j+1}) = κ (cot a_j − cot a_{j+1})` with `κ = s_0²/sin θ`. -/
theorem weight_cot (m j : ℕ) (hj : j < m + 1) :
    s m 0 ^ 2 / (s m j * s m (j + 1)) = s m 0 ^ 2 / Real.sin (θ m) *
      (Real.cos (ang m j) / s m j - Real.cos (ang m (j + 1)) / s m (j + 1)) := by
  have hθ : 0 < Real.sin (θ m) := Real.sin_pos_of_pos_of_lt_pi (θ_pos m) (θ_lt_pi m)
  have h1 := s_pos m j (by omega); have h2 := s_pos m (j + 1) (by omega)
  have e : Real.sin (θ m) = s m (j + 1) * Real.cos (ang m j) - Real.cos (ang m (j + 1)) * s m j := by
    unfold s
    have : θ m = ang m (j + 1) - ang m j := by unfold ang; push_cast; ring
    rw [this, Real.sin_sub]
  field_simp
  rw [e]; ring

/-- At the bound, on a faithful functional, every square of the sum of squares vanishes:
`d_j = c_j D`. -/
theorem saturated_d (m : ℕ) (hx : ∀ j, x j ∈ S) (hpos : ∀ v ∈ S, 0 ≤ φ (v * v))
    (hfaith : ∀ v ∈ S, φ (v * v) = 0 → v = 0)
    (heq : φ (cyc m x) = 2 * Real.cos (π / (m + 2)) * ∑ j ∈ range (m + 2), φ (x j * x j)) :
    ∀ j < m + 1, d x m j = (s m 0 ^ 2 / (s m j * s m (j + 1))) • D x m := by
  have hz : ∀ j, z x m j ∈ S := fun j => S.smul_mem _ (hx j)
  have hd : ∀ j, d x m j ∈ S := fun j => S.sub_mem (hz j) (hz (j + 1))
  have hD : D x m ∈ S := S.sub_mem (hz 0) (hz (m + 1))
  have hzero : ∑ j ∈ range (m + 1), s m j * s m (j + 1) *
        φ ((d x m j - (s m 0 ^ 2 / (s m j * s m (j + 1))) • D x m) *
          (d x m j - (s m 0 ^ 2 / (s m j * s m (j + 1))) • D x m)) = 0 := by
    rw [gap_sos, ← gap_eq]
    have : θ m = π / (m + 2) := rfl
    rw [this, heq]; ring
  intro j hj
  have hnn : ∀ i ∈ range (m + 1), 0 ≤ s m i * s m (i + 1) *
        φ ((d x m i - (s m 0 ^ 2 / (s m i * s m (i + 1))) • D x m) *
          (d x m i - (s m 0 ^ 2 / (s m i * s m (i + 1))) • D x m)) := by
    intro i hi
    have hi' := mem_range.1 hi
    have h1 := s_pos m i (by omega); have h2 := s_pos m (i + 1) (by omega)
    exact mul_nonneg (by positivity) (hpos _ (S.sub_mem (hd i) (S.smul_mem _ hD)))
  have h0 := (sum_eq_zero_iff_of_nonneg hnn).1 hzero j (mem_range.2 hj)
  have h1 := s_pos m j (by omega); have h2 := s_pos m (j + 1) (by omega)
  have hw : s m j * s m (j + 1) ≠ 0 := by positivity
  rcases mul_eq_zero.1 h0 with h | h
  · exact absurd h hw
  · exact sub_eq_zero.1 (hfaith _ (S.sub_mem (hd j) (S.smul_mem _ hD)) h)

/-- **The saturated form**: at the bound, on a faithful functional, the ports lie on one circle:
`x_j = sin((j+½)θ) P + cos((j+½)θ) Q` for two fixed elements `P, Q`. -/
theorem saturated_form (m : ℕ) (hx : ∀ j, x j ∈ S) (hpos : ∀ v ∈ S, 0 ≤ φ (v * v))
    (hfaith : ∀ v ∈ S, φ (v * v) = 0 → v = 0)
    (heq : φ (cyc m x) = 2 * Real.cos (π / (m + 2)) * ∑ j ∈ range (m + 2), φ (x j * x j)) :
    ∃ P Q : R, ∀ j ≤ m + 1, x j = Real.sin (ang m j) • P + Real.cos (ang m j) • Q := by
  have hdj := saturated_d m hx hpos hfaith heq
  set κ := s m 0 ^ 2 / Real.sin (θ m)
  set u : ℕ → ℝ := fun j => Real.cos (ang m j) / s m j
  have hzj : ∀ j ≤ m + 1, z x m j = z x m 0 - (κ * (u 0 - u j)) • D x m := by
    intro j
    induction j with
    | zero => intro _; simp
    | succ j ih =>
      intro hj
      have e := hdj j (by omega)
      rw [weight_cot m j (by omega)] at e
      unfold d at e
      have : z x m (j + 1) = z x m j - (κ * (u j - u (j + 1))) • D x m := by
        rw [← e]; abel
      rw [this, ih (by omega), sub_sub, ← add_smul]
      congr 2; ring
  refine ⟨z x m 0 - (κ * u 0) • D x m, κ • D x m, fun j hj => ?_⟩
  have hs := (s_pos m j (by omega)).ne'
  have hxz : x j = s m j • z x m j := by
    unfold z; rw [smul_smul, mul_inv_cancel₀ hs, one_smul]
  rw [hxz, hzj j hj]
  have : s m j * u j = Real.cos (ang m j) := by
    simp only [u]; field_simp
  unfold s at this ⊢
  rw [smul_sub, smul_smul, smul_sub, smul_smul, smul_smul,
    show Real.sin (ang m j) * (κ * (u 0 - u j)) = Real.sin (ang m j) * (κ * u 0)
      - Real.cos (ang m j) * κ by rw [← this]; ring, sub_smul]
  abel

/-- **Rigidity**: for involutions, `n ≥ 3`, a faithful functional attaining `n cos(π/n)` forces two
anticommuting involutions `P, Q` with `x_j = sin((j+½)π/n) P + cos((j+½)π/n) Q`. -/
theorem saturated_rigid (m : ℕ) (hm : 1 ≤ m) (hx : ∀ j, x j ∈ S)
    (hpos : ∀ v ∈ S, 0 ≤ φ (v * v)) (hfaith : ∀ v ∈ S, φ (v * v) = 0 → v = 0)
    (hU : ∀ j, x j * x j = 1)
    (heq : φ (cyc m x) = 2 * Real.cos (π / (m + 2)) * ∑ j ∈ range (m + 2), φ (x j * x j)) :
    ∃ P Q : R, P * P = 1 ∧ Q * Q = 1 ∧ P * Q + Q * P = 0 ∧
      ∀ j ≤ m + 1, x j = Real.sin (ang m j) • P + Real.cos (ang m j) • Q := by
  obtain ⟨P, Q, hPQ⟩ := saturated_form m hx hpos hfaith heq
  refine ⟨P, Q, ?_, ?_, ?_, hPQ⟩ <;>
  · have sq : ∀ j ≤ m + 1, (Real.sin (ang m j) ^ 2) • (P * P - 1) + (Real.cos (ang m j) ^ 2) •
        (Q * Q - 1) + (Real.sin (ang m j) * Real.cos (ang m j)) • (P * Q + Q * P) = 0 := by
      intro j hj
      have h := hU j
      rw [hPQ j hj] at h
      have hsc := Real.sin_sq_add_cos_sq (ang m j)
      simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, smul_smul] at h
      linear_combination (norm := module) h - hsc • (1 : R)
    have e0 := sq 0 (by omega)
    have el := sq (m + 1) le_rfl
    have e1 := sq 1 (by omega)
    have sl : Real.sin (ang m (m + 1)) = Real.sin (ang m 0) := s_last m
    have cl : Real.cos (ang m (m + 1)) = -Real.cos (ang m 0) := cos_last m
    rw [sl, cl] at el
    have hs0 := s_pos m 0 (by omega)
    have hc0 : 0 < Real.cos (ang m 0) := by
      apply Real.cos_pos_of_mem_Ioo
      constructor
      · have := θ_pos m; unfold ang; nlinarith [Real.pi_pos]
      · unfold ang
        have h := θ_mul m; have := θ_pos m
        have : (m : ℝ) + 2 ≥ 3 := by have : (1 : ℝ) ≤ m := by exact_mod_cast hm
                                     linarith
        nlinarith
    unfold s at hs0
    have hC : P * Q + Q * P = 0 := by
      have : (2 * (Real.sin (ang m 0) * Real.cos (ang m 0))) • (P * Q + Q * P) = 0 := by
        linear_combination (norm := module) e0 - el
      rcases smul_eq_zero.1 this with h | h
      · exfalso; have : 0 < Real.sin (ang m 0) * Real.cos (ang m 0) := mul_pos hs0 hc0; linarith
      · exact h
    rw [hC, smul_zero, add_zero] at e0 e1
    have hdet : Real.sin (ang m 0) ^ 2 * Real.cos (ang m 1) ^ 2
        - Real.sin (ang m 1) ^ 2 * Real.cos (ang m 0) ^ 2 ≠ 0 := by
      have e : Real.sin (ang m 0) ^ 2 * Real.cos (ang m 1) ^ 2
          - Real.sin (ang m 1) ^ 2 * Real.cos (ang m 0) ^ 2 =
          Real.sin (ang m 0 - ang m 1) * Real.sin (ang m 0 + ang m 1) := by
        rw [Real.sin_sub, Real.sin_add]; ring
      have a1 : ang m 0 - ang m 1 = -θ m := by unfold ang; push_cast; ring
      have a2 : ang m 0 + ang m 1 = 2 * θ m := by unfold ang; push_cast; ring
      rw [e, a1, a2, Real.sin_neg]
      have hθ : 0 < Real.sin (θ m) := Real.sin_pos_of_pos_of_lt_pi (θ_pos m) (θ_lt_pi m)
      have h2 : 0 < Real.sin (2 * θ m) := by
        apply Real.sin_pos_of_pos_of_lt_pi
        · have := θ_pos m; linarith
        · have h := θ_mul m; have := θ_pos m
          have : (m : ℝ) + 2 ≥ 3 := by have : (1 : ℝ) ≤ m := by exact_mod_cast hm
                                       linarith
          nlinarith
      have := mul_pos hθ h2
      intro h; linarith
    have hA : P * P - 1 = 0 := by
      have : (Real.sin (ang m 0) ^ 2 * Real.cos (ang m 1) ^ 2
          - Real.sin (ang m 1) ^ 2 * Real.cos (ang m 0) ^ 2) • (P * P - 1) = 0 := by
        linear_combination (norm := module) (Real.cos (ang m 1) ^ 2) • e0
          - (Real.cos (ang m 0) ^ 2) • e1
      exact (smul_eq_zero.1 this).resolve_left hdet
    have hB : Q * Q - 1 = 0 := by
      have : (Real.sin (ang m 0) ^ 2 * Real.cos (ang m 1) ^ 2
          - Real.sin (ang m 1) ^ 2 * Real.cos (ang m 0) ^ 2) • (Q * Q - 1) = 0 := by
        linear_combination (norm := module) (Real.sin (ang m 0) ^ 2) • e1
          - (Real.sin (ang m 1) ^ 2) • e0
      exact (smul_eq_zero.1 this).resolve_left hdet
    first
      | exact sub_eq_zero.1 hA
      | exact sub_eq_zero.1 hB
      | exact hC

/-- **The untested pairs**: at the bound on a faithful functional (`n ≥ 3`, involutions), every
pair of ports, tested or not, has `x_j x_k + x_k x_j = 2cos((j − k)π/n)`. -/
theorem saturated_pairs (m : ℕ) (hm : 1 ≤ m) (hx : ∀ j, x j ∈ S)
    (hpos : ∀ v ∈ S, 0 ≤ φ (v * v)) (hfaith : ∀ v ∈ S, φ (v * v) = 0 → v = 0)
    (hU : ∀ j, x j * x j = 1)
    (heq : φ (cyc m x) = 2 * Real.cos (π / (m + 2)) * ∑ j ∈ range (m + 2), φ (x j * x j))
    (j k : ℕ) (hj : j ≤ m + 1) (hk : k ≤ m + 1) :
    x j * x k + x k * x j = (2 * Real.cos (((j : ℝ) - k) * (π / (m + 2)))) • (1 : R) := by
  obtain ⟨P, Q, hP, hQ, hPQ, hx'⟩ := saturated_rigid m hm hx hpos hfaith hU heq
  rw [hx' j hj, hx' k hk, pair P Q hP hQ hPQ]
  congr 2
  rw [show Real.sin (ang m j) * Real.sin (ang m k) + Real.cos (ang m j) * Real.cos (ang m k)
      = Real.cos (ang m j - ang m k) by rw [Real.cos_sub]; ring]
  congr 1
  unfold ang θ; ring

/-- **Matrices**: for real symmetric involutions and a faithful (positive definite) state attaining
`n cos(π/n)` (`n ≥ 3`), every pair of ports has `U_j U_k + U_k U_j = 2cos((j − k)π/n)`. -/
theorem saturated_pairs_matrix {ι : Type*} [Fintype ι] [DecidableEq ι] (m : ℕ) (hm : 1 ≤ m)
    {ρ : Matrix ι ι ℝ} (hρ : ρ.PosDef) (htr : ρ.trace = 1) (U : ℕ → Matrix ι ι ℝ)
    (hs : ∀ j, (U j)ᵀ = U j) (hU : ∀ j, U j * U j = 1)
    (heq : (ρ * cyc m U).trace / 2 = ((m : ℝ) + 2) * Real.cos (π / (m + 2)))
    (j k : ℕ) (hj : j ≤ m + 1) (hk : k ≤ m + 1) :
    U j * U k + U k * U j = (2 * Real.cos (((j : ℝ) - k) * (π / (m + 2)))) • (1 : Matrix ι ι ℝ) := by
  refine saturated_pairs (φ := (Matrix.traceLinearMap ι ℝ ℝ).comp (LinearMap.mulLeft ℝ ρ))
    (S := symm ι) m hm hs
    (fun v hv => ObeliskV6.Analysis.Games.Rigidity.trace_sq_nonneg hρ.posSemidef hv)
    (fun v hv h => ObeliskV6.Analysis.Games.Rigidity.zero_of_trace hρ hv h) hU ?_ j k hj hk
  simp only [LinearMap.comp_apply, LinearMap.mulLeft_apply, Matrix.traceLinearMap_apply, hU,
    Matrix.mul_one, htr, sum_const, card_range, nsmul_eq_mul, mul_one]
  push_cast
  linarith

end ObeliskV6.Analysis.Games.SignedCycleN
