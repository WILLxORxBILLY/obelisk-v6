import Mathlib

/-!
# Games — rigidity: every optimal strategy of the signed square is the derivation's

Mathlib. Real symmetric involutions `U₁, U₂, U₃, U₄` on `ℝ^ι` (ports: `Uᵢᵀ = Uᵢ`, `Uᵢ² = 1`), a
state `ρ` (positive semidefinite, trace `1`). The signed square is read through
`A_{ij} = UᵢUⱼ + UⱼUᵢ` (twice the sequential correlation), `S_A = A₁₂ + A₂₃ + A₃₄ − A₁₄`, and its
value is `S = tr(ρ S_A)/2`.

* `square_sos`: with `L₁ = U₁ + U₃ − √2 U₂`, `L₂ = U₁ − U₃ + √2 U₄`: `L₁² + L₂² = 8 − √2 S_A`
  (`ObeliskV6.Forms.SignedCycle.square_sos`, here over the real matrices).
* `trace_sq_nonneg`: `tr(ρ L²) ≥ 0` for symmetric `L` and positive semidefinite `ρ`.
* `square_bound`: `tr(ρ S_A) ≤ 4√2`, i.e. **`S ≤ 2√2`** for every state.
* `zero_of_trace`: if `ρ` is positive definite (faithful) and `tr(ρ L²) = 0` for symmetric `L`, then
  `L = 0`.
* **`square_rigid`**: if a **faithful** (`ρ.PosDef`, hence strictly mixed — excluding all pure
  states) state attains `S = 2√2`, then `√2 U₂ = U₁ + U₃`, `√2 U₄ = U₃ − U₁`, and
  `U₁U₃ + U₃U₁ = 0`: the optimal observables on the full space are forced up to the choice of an
  anticommuting pair `Γ₀ = U₁`, `Γ₁ = U₃`, with the other two ports at `±45°` between them.
* `chsh_rigid`: **given** the maximally entangled real state of two cells `ℝ^ι ⊗ ℝ^ι` (fixed in
  advance — this does not self-test the state itself from CHSH statistics), `⟨A ⊗ B⟩ = tr(AB)/|ι|`,
  which is the sequential correlation on the faithful state `I/|ι|`; so every real strategy
  reaching Tsirelson's `2√2` on that state has anticommuting settings on each side, the
  derivation's `X`, `Z`, `(X ± Z)/√2` up to the choice of the pair. The rational-unit statement
  `CHSH.optimum_anticommute` is not this case: its hypothesis `S² = 8` has no instance over `ℚ`
  (`CHSHDefect.optimum_hyp_empty`). With Bob's vectors of square `2`, expression `±8` forces the
  two dots to vanish (`CHSHDefect.optimum_at_eight`).
* `triangle_rigid`: likewise the triangle: `S₃ = 3/2` on a faithful state forces `U₂ = U₁ + U₃` and
  `U₁U₃ + U₃U₁ = −1`: the untested pair at `120°`.
-/

namespace ObeliskV6.Analysis.Games.Rigidity

open Matrix

set_option linter.unusedSectionVars false

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- `tr(ρ L²) ≥ 0` for symmetric `L` and positive semidefinite `ρ`. -/
theorem trace_sq_nonneg {ρ : Matrix ι ι ℝ} (hρ : ρ.PosSemidef) {L : Matrix ι ι ℝ} (hL : Lᵀ = L) :
    0 ≤ (ρ * (L * L)).trace := by
  have : (ρ * (L * L)).trace = (Lᵀ * ρ * L).trace := by
    rw [hL, ← Matrix.mul_assoc, Matrix.trace_mul_comm, Matrix.mul_assoc]
  rw [this]
  have := hρ.conjTranspose_mul_mul_same L
  simp only [conjTranspose_eq_transpose_of_trivial] at this
  exact this.trace_nonneg

/-- **A faithful state sees every nonzero square**: `tr(ρ L²) = 0` forces `L = 0`. -/
theorem zero_of_trace {ρ : Matrix ι ι ℝ} (hρ : ρ.PosDef) {L : Matrix ι ι ℝ} (hL : Lᵀ = L)
    (h : (ρ * (L * L)).trace = 0) : L = 0 := by
  have hsym : ∀ j k, L j k = L k j := fun j k => by
    have := congrFun (congrFun hL k) j; simpa [transpose_apply] using this
  have e : (ρ * (L * L)).trace = ∑ j, (fun k => L k j) ⬝ᵥ (ρ *ᵥ fun k => L k j) := by
    rw [← Matrix.mul_assoc, Matrix.trace_mul_comm]
    simp only [trace, diag, dotProduct, mulVec]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
    show L j k * (ρ * L) k j = _
    rw [Matrix.mul_apply, hsym j k]
  rw [e] at h
  have hnn : ∀ j, 0 ≤ (fun k => L k j) ⬝ᵥ (ρ *ᵥ fun k => L k j) := fun j => by
    simpa using hρ.posSemidef.dotProduct_mulVec_nonneg (fun k => L k j)
  have hz := (Finset.sum_eq_zero_iff_of_nonneg fun j _ => hnn j).1 h
  ext i j
  by_contra hne
  have hv : (fun k => L k j) ≠ 0 := fun h0 => hne (by simpa using congrFun h0 i)
  have := hρ.dotProduct_mulVec_pos hv
  simp only [star_trivial] at this
  linarith [hz j (Finset.mem_univ j)]

variable (U₁ U₂ U₃ U₄ : Matrix ι ι ℝ)

/-- `A = XY + YX`. -/
def anti (X Y : Matrix ι ι ℝ) : Matrix ι ι ℝ := X * Y + Y * X

/-- `S_A = A₁₂ + A₂₃ + A₃₄ − A₁₄`. -/
def SA : Matrix ι ι ℝ := anti U₁ U₂ + anti U₂ U₃ + anti U₃ U₄ - anti U₁ U₄

/-- `L₁ = U₁ + U₃ − √2 U₂`. -/
noncomputable def L1 : Matrix ι ι ℝ := U₁ + U₃ - Real.sqrt 2 • U₂

/-- `L₂ = U₁ − U₃ + √2 U₄`. -/
noncomputable def L2 : Matrix ι ι ℝ := U₁ - U₃ + Real.sqrt 2 • U₄

variable {U₁ U₂ U₃ U₄}

theorem sqrt2_sq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)

/-- **The sum of squares**: `L₁² + L₂² = 8 − √2 S_A`. -/
theorem square_sos (h1 : U₁ * U₁ = 1) (h2 : U₂ * U₂ = 1) (h3 : U₃ * U₃ = 1) (h4 : U₄ * U₄ = 1) :
    L1 U₁ U₂ U₃ * L1 U₁ U₂ U₃ + L2 U₁ U₃ U₄ * L2 U₁ U₃ U₄ =
      (8 : ℝ) • (1 : Matrix ι ι ℝ) - Real.sqrt 2 • SA U₁ U₂ U₃ U₄ := by
  unfold L1 L2 SA anti
  simp only [add_mul, mul_add, sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm,
    h1, h2, h3, h4]
  have hs : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  match_scalars <;> ring_nf
  linear_combination 2 * hs

theorem symm_L1 (s1 : U₁ᵀ = U₁) (s2 : U₂ᵀ = U₂) (s3 : U₃ᵀ = U₃) : (L1 U₁ U₂ U₃)ᵀ = L1 U₁ U₂ U₃ := by
  unfold L1; simp [transpose_add, transpose_sub, transpose_smul, s1, s2, s3]

theorem symm_L2 (s1 : U₁ᵀ = U₁) (s3 : U₃ᵀ = U₃) (s4 : U₄ᵀ = U₄) : (L2 U₁ U₃ U₄)ᵀ = L2 U₁ U₃ U₄ := by
  unfold L2; simp [transpose_add, transpose_sub, transpose_smul, s1, s3, s4]

theorem trace_identity {ρ : Matrix ι ι ℝ} (h1 : U₁ * U₁ = 1) (h2 : U₂ * U₂ = 1) (h3 : U₃ * U₃ = 1)
    (h4 : U₄ * U₄ = 1) :
    (ρ * (L1 U₁ U₂ U₃ * L1 U₁ U₂ U₃)).trace + (ρ * (L2 U₁ U₃ U₄ * L2 U₁ U₃ U₄)).trace =
      8 * ρ.trace - Real.sqrt 2 * (ρ * SA U₁ U₂ U₃ U₄).trace := by
  rw [← trace_add, ← Matrix.mul_add, square_sos h1 h2 h3 h4, Matrix.mul_sub, trace_sub,
    Matrix.mul_smul, Matrix.mul_smul, Matrix.mul_one, trace_smul, trace_smul, smul_eq_mul, smul_eq_mul]

/-- **The bound**: `tr(ρ S_A) ≤ 4√2` (`S ≤ 2√2`) for every state. -/
theorem square_bound {ρ : Matrix ι ι ℝ} (hρ : ρ.PosSemidef) (htr : ρ.trace = 1)
    (s1 : U₁ᵀ = U₁) (s2 : U₂ᵀ = U₂) (s3 : U₃ᵀ = U₃) (s4 : U₄ᵀ = U₄)
    (h1 : U₁ * U₁ = 1) (h2 : U₂ * U₂ = 1) (h3 : U₃ * U₃ = 1) (h4 : U₄ * U₄ = 1) :
    Real.sqrt 2 * (ρ * SA U₁ U₂ U₃ U₄).trace ≤ 8 := by
  have e := trace_identity (ρ := ρ) h1 h2 h3 h4
  have a := trace_sq_nonneg hρ (symm_L1 s1 s2 s3)
  have b := trace_sq_nonneg hρ (symm_L2 s1 s3 s4)
  rw [htr] at e
  linarith

/-- **Rigidity**: a faithful state attaining `S = 2√2` forces `√2 U₂ = U₁ + U₃`,
`√2 U₄ = U₃ − U₁` and `U₁U₃ + U₃U₁ = 0`. -/
theorem square_rigid {ρ : Matrix ι ι ℝ} (hρ : ρ.PosDef) (htr : ρ.trace = 1)
    (s1 : U₁ᵀ = U₁) (s2 : U₂ᵀ = U₂) (s3 : U₃ᵀ = U₃) (s4 : U₄ᵀ = U₄)
    (h1 : U₁ * U₁ = 1) (h2 : U₂ * U₂ = 1) (h3 : U₃ * U₃ = 1) (h4 : U₄ * U₄ = 1)
    (hopt : Real.sqrt 2 * (ρ * SA U₁ U₂ U₃ U₄).trace = 8) :
    Real.sqrt 2 • U₂ = U₁ + U₃ ∧ Real.sqrt 2 • U₄ = U₃ - U₁ ∧ U₁ * U₃ + U₃ * U₁ = 0 := by
  have e := trace_identity (ρ := ρ) h1 h2 h3 h4
  have a := trace_sq_nonneg hρ.posSemidef (symm_L1 s1 s2 s3)
  have b := trace_sq_nonneg hρ.posSemidef (symm_L2 s1 s3 s4)
  rw [htr, hopt] at e
  have za : (ρ * (L1 U₁ U₂ U₃ * L1 U₁ U₂ U₃)).trace = 0 := by linarith
  have zb : (ρ * (L2 U₁ U₃ U₄ * L2 U₁ U₃ U₄)).trace = 0 := by linarith
  have l1 := zero_of_trace hρ (symm_L1 s1 s2 s3) za
  have l2 := zero_of_trace hρ (symm_L2 s1 s3 s4) zb
  unfold L1 at l1; unfold L2 at l2
  have e1 : Real.sqrt 2 • U₂ = U₁ + U₃ := by rw [sub_eq_zero] at l1; exact l1.symm
  have e2 : Real.sqrt 2 • U₄ = U₃ - U₁ := by
    have : Real.sqrt 2 • U₄ = -(U₁ - U₃) := eq_neg_of_add_eq_zero_right l2
    rw [this]; abel
  refine ⟨e1, e2, ?_⟩
  -- `(U₁ + U₃)² = 2 U₂² = 2`
  have hsq : (U₁ + U₃) * (U₁ + U₃) = (2 : ℝ) • (1 : Matrix ι ι ℝ) := by
    rw [← e1, smul_mul_smul_comm, sqrt2_sq, h2]
  simp only [add_mul, mul_add, h1, h3] at hsq
  have : U₁ * U₃ + U₃ * U₁ = (2 : ℝ) • (1 : Matrix ι ι ℝ) - (1 + 1) := by
    rw [← hsq]; abel
  rw [this, two_smul]; abel

/-- `S₃`: the triangle `A₁₂ + A₂₃ − A₁₃`. -/
def S3 : Matrix ι ι ℝ := anti U₁ U₂ + anti U₂ U₃ - anti U₁ U₃

/-- **Triangle rigidity**: `S₃ = 3/2` (`tr(ρ S₃) = 3`) on a faithful state forces `U₂ = U₁ + U₃`
and `U₁U₃ + U₃U₁ = −1`. -/
theorem triangle_rigid {ρ : Matrix ι ι ℝ} (hρ : ρ.PosDef) (htr : ρ.trace = 1)
    (s1 : U₁ᵀ = U₁) (s2 : U₂ᵀ = U₂) (s3 : U₃ᵀ = U₃)
    (h1 : U₁ * U₁ = 1) (h2 : U₂ * U₂ = 1) (h3 : U₃ * U₃ = 1)
    (hopt : (ρ * S3 (U₁ := U₁) (U₂ := U₂) (U₃ := U₃)).trace = 3) :
    U₂ = U₁ + U₃ ∧ U₁ * U₃ + U₃ * U₁ = -1 := by
  set L := U₁ - U₂ + U₃
  have hL : Lᵀ = L := by simp [L, transpose_add, transpose_sub, s1, s2, s3]
  have sos : L * L = (3 : ℝ) • (1 : Matrix ι ι ℝ) - S3 (U₁ := U₁) (U₂ := U₂) (U₃ := U₃) := by
    simp only [L, S3, anti, add_mul, mul_add, sub_mul, mul_sub, h1, h2, h3]
    module
  have z : (ρ * (L * L)).trace = 0 := by
    rw [sos, Matrix.mul_sub, trace_sub, Matrix.mul_smul, Matrix.mul_one, trace_smul, smul_eq_mul,
      htr, hopt]; norm_num
  have l := zero_of_trace hρ hL z
  have e : U₂ = U₁ + U₃ := by
    have h0 : U₁ - U₂ + U₃ = 0 := l
    calc U₂ = U₂ + (U₁ - U₂ + U₃) := by rw [h0, add_zero]
      _ = U₁ + U₃ := by abel
  refine ⟨e, ?_⟩
  have hsq : (U₁ + U₃) * (U₁ + U₃) = 1 := by rw [← e, h2]
  simp only [add_mul, mul_add, h1, h3] at hsq
  have h' : U₁ * U₃ + U₃ * U₁ + 1 = 0 := by
    calc U₁ * U₃ + U₃ * U₁ + 1 = (1 + U₃ * U₁ + (U₁ * U₃ + 1)) - 1 := by abel
      _ = 0 := by rw [hsq, sub_self]
  exact eq_neg_of_add_eq_zero_left h'

/-! ## CHSH on the maximally entangled real state -/

/-- On `ℝ^ι ⊗ ℝ^ι` with the maximally entangled state `Φ = Σᵢ eᵢ ⊗ eᵢ / √|ι|`,
`⟨Φ| A ⊗ B |Φ⟩ = Σᵢⱼ AᵢⱼBᵢⱼ/|ι| = tr(A B)/|ι|` for symmetric `B`: the correlation of two cells is the
sequential correlation `tr(ρ (AB + BA))/2` on the faithful state `ρ = I/|ι|`. -/
theorem bell_is_sequential (A B : Matrix ι ι ℝ) (sB : Bᵀ = B) :
    (∑ i, ∑ j, A i j * B i j) = (A * B).trace ∧ (B * A).trace = (A * B).trace := by
  refine ⟨?_, Matrix.trace_mul_comm B A⟩
  simp only [trace, diag]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  have := congrFun (congrFun sB i) j
  simp [transpose_apply] at this
  show A i j * B i j = A i j * B j i
  rw [this]

/-- **CHSH rigidity**: the state `I/|ι|` is faithful, so a real strategy reaching `2√2` on the
maximally entangled state (the square with ports `A₀, B₀, A₁, B₁`) has anticommuting settings. -/
theorem chsh_rigid [Nonempty ι] (A₀ B₀ A₁ B₁ : Matrix ι ι ℝ)
    (s1 : A₀ᵀ = A₀) (s2 : B₀ᵀ = B₀) (s3 : A₁ᵀ = A₁) (s4 : B₁ᵀ = B₁)
    (h1 : A₀ * A₀ = 1) (h2 : B₀ * B₀ = 1) (h3 : A₁ * A₁ = 1) (h4 : B₁ * B₁ = 1)
    (hopt : Real.sqrt 2 * (((Fintype.card ι : ℝ)⁻¹ • (1 : Matrix ι ι ℝ)) * SA A₀ B₀ A₁ B₁).trace = 8) :
    A₀ * A₁ + A₁ * A₀ = 0 ∧ Real.sqrt 2 • B₀ = A₀ + A₁ ∧ Real.sqrt 2 • B₁ = A₁ - A₀ := by
  have hc : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
  have hρ : ((Fintype.card ι : ℝ)⁻¹ • (1 : Matrix ι ι ℝ)).PosDef :=
    PosDef.one.smul (inv_pos.mpr hc)
  have htr : ((Fintype.card ι : ℝ)⁻¹ • (1 : Matrix ι ι ℝ)).trace = 1 := by
    rw [trace_smul, trace_one, smul_eq_mul, inv_mul_cancel₀ hc.ne']
  obtain ⟨e1, e2, e3⟩ := square_rigid hρ htr s1 s2 s3 s4 h1 h2 h3 h4 hopt
  exact ⟨e3, e1, e2⟩

end ObeliskV6.Analysis.Games.Rigidity
