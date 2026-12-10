import Mathlib
import ObeliskV6.Analysis.Information.CrossRatioInfo

/-!
# The interior's own distance: the Hilbert distance of positive forms, and max-relative entropy

Mathlib. Real symmetric 2 × 2 forms `Q = tI + xX + zZ` (as in `Forms.BinaryForm`), value
`q(u, v) = (t + z)u² + 2xuv + (t − z)v²`, `det Q = t² − x² − z²`. The interior is the positive
definite forms (`t > 0`, `det > 0`); up to scale a disk, whose edge (rank one, `det = 0`) is the
boundary.

For two interior forms `A`, `B` the pencil `A − λB` meets the boundary where
`det(A − λB) = det B · λ² − 2⟨A, B⟩ λ + det A = 0` (`pencil_det`), with the Lorentz pairing
`⟨A, B⟩ = t_A t_B − x_A x_B − z_A z_B`. Proved:
* `disc_nonneg`, `lor_pos`: the two boundary points are real (`⟨A,B⟩² ≥ det A det B`, because the
  quadratic is `≤ 0` at `λ = t_A/t_B`) and both on the positive side; `lamLo_pos`, `lamLo_le_lamHi`.
  `disc_eq_zero_of_prop`: they coincide when `A ∝ B`.
* `hilbert A B = log(λ₊/λ₋)`, the log cross-ratio of `A`, `B` with the two boundary points of their
  pencil (on the pencil's line, the cross-ratio of `0, ∞, λ₋, λ₊` is `λ₋/λ₊`,
  `Bridges.Information.CrossRatioOdds`); `hilbert_nonneg`.
* **Max-relative entropy.** `le_lamHi`: `A ≤ λ₊ B` (every value); `lamHi_attained`: with equality
  at some nonzero `v`; so `lamHi_isLeast`: `λ₊ = min {λ : A ≤ λB}`, i.e.
  `log λ₊ = D_max(A ‖ B)`. `lamLo_mul_lamHi_swap`: `λ₋(A, B) · λ₊(B, A) = 1`. Hence
  **`hilbert_eq_dmax`: `hilbert A B = D_max(A ‖ B) + D_max(B ‖ A)`**, with
  `D_max(A ‖ B) = log λ₊(A, B)` the least `log λ` with `A ≤ λB`.
* **States and the fold.** For `ρ = ½(I + xX + zZ)` with `r < 1` and `ω = ½I`: `λ₊ = 1 + r`,
  `λ₋ = 1 − r = h_max` (`state_lam`), so `hilbert ρ ω = log((2 − h_max)/h_max)`, the log-odds
  `ℓ(r)` (`hilbert_state_omega`): the same function as `|log χ|` on the axis
  (`CrossRatioInfo.log_crossRatio_axis`), and `D_max(ω ‖ ρ) = −log h_max`.
* **The boundary is at infinite distance and finite `h_max`.** `no_dmax_to_boundary`: for interior
  `A` and a nonzero boundary form `B` (`det B = 0`, `t_B > 0`), no `λ` has `A ≤ λB`:
  `D_max(A ‖ B) = ∞`. On the states, `hilbert ρ ω = ℓ(r) → ∞` as `r → 1`
  (`CrossRatioInfo.logOdds_tendsto_atTop`) while `h_max = 1 − r → 0` and the fold's cost tends to one
  bit (`CrossRatioInfo.foldCost_tendsto`).

Reading: inside, the boundary is infinitely far; from the exterior it is reached at finite
`h_max` and finite fold cost. A reading taken from the exterior therefore sees the boundary as an
ordinary place (one bit, `h_max = 0`), and only the interior's own distance puts it at infinity.
-/

namespace ObeliskV6.Analysis.Information.HilbertDisk

open Real

noncomputable section

/-- A real symmetric 2 × 2 form `tI + xX + zZ`. -/
structure F where
  t : ℝ
  x : ℝ
  z : ℝ

namespace F

def val (Q : F) (u v : ℝ) : ℝ := (Q.t + Q.z) * u ^ 2 + 2 * Q.x * u * v + (Q.t - Q.z) * v ^ 2

def det (Q : F) : ℝ := Q.t ^ 2 - Q.x ^ 2 - Q.z ^ 2

/-- Interior: positive definite. -/
def Interior (Q : F) : Prop := 0 < Q.t ∧ 0 < Q.det

/-- `A − λB`. -/
def sub (A : F) (l : ℝ) (B : F) : F := ⟨A.t - l * B.t, A.x - l * B.x, A.z - l * B.z⟩

end F

open F

/-- The Lorentz pairing. -/
def lor (A B : F) : ℝ := A.t * B.t - A.x * B.x - A.z * B.z

theorem pencil_det (A B : F) (l : ℝ) :
    (A.sub l B).det = B.det * l ^ 2 - 2 * lor A B * l + A.det := by
  simp only [F.det, F.sub, lor]; ring

theorem val_sub (A B : F) (l u v : ℝ) : (A.sub l B).val u v = A.val u v - l * B.val u v := by
  simp only [F.val, F.sub]; ring

/-- `(t + z) q(u, v) = ((t + z)u + xv)² + det · v²`. -/
theorem complete (Q : F) (u v : ℝ) :
    (Q.t + Q.z) * Q.val u v = ((Q.t + Q.z) * u + Q.x * v) ^ 2 + Q.det * v ^ 2 := by
  simp only [F.val, F.det]; ring

theorem tz_pos {Q : F} (h : Q.Interior) : 0 < Q.t + Q.z := by
  obtain ⟨ht, hd⟩ := h
  unfold F.det at hd
  nlinarith [sq_nonneg Q.x, sq_nonneg (Q.t + Q.z)]

/-- An interior form is positive off zero. -/
theorem val_pos {Q : F} (h : Q.Interior) {u v : ℝ} (huv : u ≠ 0 ∨ v ≠ 0) : 0 < Q.val u v := by
  have htz := tz_pos h
  have hc := complete Q u v
  rcases huv with hu | hv
  · by_cases hv : v = 0
    · subst hv
      have : 0 < (Q.t + Q.z) * Q.val u 0 := by
        rw [hc]; simp; positivity
      exact pos_of_mul_pos_right this htz.le
    · have : 0 < (Q.t + Q.z) * Q.val u v := by
        rw [hc]; have := h.2; positivity
      exact pos_of_mul_pos_right this htz.le
  · have : 0 < (Q.t + Q.z) * Q.val u v := by
      rw [hc]; have := h.2; positivity
    exact pos_of_mul_pos_right this htz.le

/-! ## The two boundary points of a pencil -/

def disc (A B : F) : ℝ := lor A B ^ 2 - A.det * B.det

theorem quad_nonpos_root {a b c l : ℝ} (hc : 0 < c) (h : c * l ^ 2 - 2 * b * l + a ≤ 0) :
    a * c ≤ b ^ 2 := by
  nlinarith [sq_nonneg (c * l - b)]

/-- The pencil's quadratic is `≤ 0` at `λ = t_A / t_B`. -/
theorem quad_at_ratio (A B : F) (hB : 0 < B.t) :
    (A.sub (A.t / B.t) B).det ≤ 0 := by
  simp only [F.det, F.sub]
  have : A.t - A.t / B.t * B.t = 0 := by field_simp; ring
  rw [this]
  nlinarith [sq_nonneg (A.x - A.t / B.t * B.x), sq_nonneg (A.z - A.t / B.t * B.z)]

theorem disc_nonneg {A B : F} (hB : B.Interior) : 0 ≤ disc A B := by
  have h := quad_at_ratio A B hB.1
  rw [pencil_det] at h
  have := quad_nonpos_root hB.2 h
  unfold disc; linarith

theorem lor_pos {A B : F} (hA : A.Interior) (hB : B.Interior) : 0 < lor A B := by
  obtain ⟨ha, hda⟩ := hA
  obtain ⟨hb, hdb⟩ := hB
  unfold F.det at hda hdb
  unfold lor
  nlinarith [sq_nonneg (A.x * B.z - A.z * B.x), sq_nonneg (A.x * B.x + A.z * B.z),
    mul_pos ha hb, sq_nonneg (A.t * B.t - A.x * B.x - A.z * B.z)]

/-- The lower boundary parameter. -/
def lamLo (A B : F) : ℝ := (lor A B - Real.sqrt (disc A B)) / B.det

/-- The upper boundary parameter. -/
def lamHi (A B : F) : ℝ := (lor A B + Real.sqrt (disc A B)) / B.det

theorem sqrt_disc_lt_lor {A B : F} (hA : A.Interior) (hB : B.Interior) :
    Real.sqrt (disc A B) < lor A B := by
  have hl := lor_pos hA hB
  rw [Real.sqrt_lt' hl]
  unfold disc
  nlinarith [mul_pos hA.2 hB.2]

theorem lamLo_pos {A B : F} (hA : A.Interior) (hB : B.Interior) : 0 < lamLo A B :=
  div_pos (by linarith [sqrt_disc_lt_lor hA hB]) hB.2

theorem lamLo_le_lamHi {A B : F} (hB : B.Interior) : lamLo A B ≤ lamHi A B := by
  unfold lamLo lamHi
  apply div_le_div_of_nonneg_right _ hB.2.le
  linarith [Real.sqrt_nonneg (disc A B)]

theorem lamHi_pos {A B : F} (hA : A.Interior) (hB : B.Interior) : 0 < lamHi A B :=
  lt_of_lt_of_le (lamLo_pos hA hB) (lamLo_le_lamHi hB)

/-- The pencil's quadratic factors through the two parameters. -/
theorem pencil_factor {A B : F} (hB : B.Interior) (l : ℝ) :
    (A.sub l B).det = B.det * (l - lamHi A B) * (l - lamLo A B) := by
  rw [pencil_det]
  have hs := Real.sq_sqrt (disc_nonneg (A := A) hB)
  have hd := hB.2.ne'
  unfold lamHi lamLo
  set L := lor A B
  set q := Real.sqrt (disc A B)
  have key : B.det * (l - (L + q) / B.det) * (l - (L - q) / B.det) =
      ((B.det * l - (L + q)) * (B.det * l - (L - q))) / B.det := by
    field_simp
  rw [key, eq_div_iff hd]
  unfold disc at hs
  linear_combination hs

theorem det_at_lamHi {A B : F} (hB : B.Interior) : (A.sub (lamHi A B) B).det = 0 := by
  rw [pencil_factor hB]; ring

theorem det_at_lamLo {A B : F} (hB : B.Interior) : (A.sub (lamLo A B) B).det = 0 := by
  rw [pencil_factor hB]; ring

/-- `λ₋ ≤ t_A/t_B ≤ λ₊`. -/
theorem ratio_between {A B : F} (hB : B.Interior) :
    lamLo A B ≤ A.t / B.t ∧ A.t / B.t ≤ lamHi A B := by
  have h := quad_at_ratio A B hB.1
  rw [pencil_factor hB] at h
  have hle := lamLo_le_lamHi (A := A) hB
  have hdb := hB.2
  constructor
  · by_contra hc
    push Not at hc
    have h1 : 0 < A.t / B.t - lamHi A B ∨ A.t / B.t - lamHi A B ≤ 0 := lt_or_ge _ _
    rcases h1 with h1 | h1
    · nlinarith [mul_pos (mul_pos hdb h1) (by linarith : (0 : ℝ) < lamLo A B - A.t / B.t)]
    · nlinarith [mul_pos hdb (by linarith : (0 : ℝ) < lamLo A B - A.t / B.t)]
  · by_contra hc
    push Not at hc
    nlinarith [mul_pos (mul_pos hdb (by linarith : (0 : ℝ) < A.t / B.t - lamHi A B))
      (by linarith : (0 : ℝ) < A.t / B.t - lamLo A B)]

/-! ## Max-relative entropy -/

/-- A form with `t + z ≤ 0`... : a form with determinant zero and `t ≤ 0` is `≤ 0` everywhere. -/
theorem nonpos_of_det_zero {C : F} (hd : C.det = 0) (ht : C.t ≤ 0) (u v : ℝ) : C.val u v ≤ 0 := by
  have hc := complete C u v
  rw [hd, zero_mul, add_zero] at hc
  unfold F.det at hd
  rcases lt_or_eq_of_le (show C.t + C.z ≤ 0 by nlinarith [sq_nonneg C.x, sq_nonneg (C.t - C.z)])
    with h | h
  · by_contra hp
    push Not at hp
    nlinarith [sq_nonneg ((C.t + C.z) * u + C.x * v)]
  · have hx : C.x = 0 := by nlinarith [sq_nonneg C.x, sq_nonneg (C.t - C.z)]
    simp only [F.val, h, hx]
    nlinarith [sq_nonneg v]

/-- **`A ≤ λ₊ B` everywhere.** -/
theorem le_lamHi {A B : F} (hB : B.Interior) (u v : ℝ) :
    A.val u v ≤ lamHi A B * B.val u v := by
  have hn := nonpos_of_det_zero (C := A.sub (lamHi A B) B) (det_at_lamHi hB) (by
    simp only [F.sub]
    have := (ratio_between (A := A) hB).2
    have hb := hB.1
    have : A.t ≤ lamHi A B * B.t := by rwa [div_le_iff₀ hb] at this
    linarith) u v
  rw [val_sub] at hn; linarith

/-- A rank-one form has a nonzero root. -/
theorem exists_root (C : F) (hd : C.det = 0) : ∃ u v : ℝ, (u ≠ 0 ∨ v ≠ 0) ∧ C.val u v = 0 := by
  by_cases h : C.t + C.z = 0
  · refine ⟨1, 0, Or.inl one_ne_zero, ?_⟩
    simp only [F.val]; rw [h]; ring
  · refine ⟨C.x, -(C.t + C.z), Or.inr (neg_ne_zero.mpr h), ?_⟩
    have hc := complete C C.x (-(C.t + C.z))
    rw [hd] at hc
    have : (C.t + C.z) * C.val C.x (-(C.t + C.z)) = 0 := by rw [hc]; ring
    rcases mul_eq_zero.mp this with h' | h'
    · exact absurd h' h
    · exact h'

/-- The bound `λ₊` is attained. -/
theorem lamHi_attained {A B : F} (hB : B.Interior) :
    ∃ u v : ℝ, (u ≠ 0 ∨ v ≠ 0) ∧ A.val u v = lamHi A B * B.val u v := by
  obtain ⟨u, v, huv, h⟩ := exists_root _ (det_at_lamHi (A := A) hB)
  refine ⟨u, v, huv, ?_⟩
  rw [val_sub] at h; linarith

/-- **`λ₊` is the least `λ` with `A ≤ λB`: `log λ₊ = D_max(A ‖ B)`.** -/
theorem lamHi_isLeast {A B : F} (hB : B.Interior) :
    IsLeast {l : ℝ | ∀ u v, A.val u v ≤ l * B.val u v} (lamHi A B) := by
  refine ⟨fun u v => le_lamHi hB u v, fun l hl => ?_⟩
  obtain ⟨u, v, huv, h⟩ := lamHi_attained (A := A) hB
  have hpos := val_pos hB huv
  have := hl u v
  rw [h] at this
  exact le_of_mul_le_mul_right this hpos

/-- `D_max(A ‖ B) = log λ₊(A, B)`. -/
def dmax (A B : F) : ℝ := Real.log (lamHi A B)

theorem lor_comm (A B : F) : lor B A = lor A B := by unfold lor; ring

theorem disc_comm (A B : F) : disc B A = disc A B := by unfold disc; rw [lor_comm]; ring

theorem lamLo_mul_lamHi_swap {A B : F} (hA : A.Interior) (hB : B.Interior) :
    lamLo A B * lamHi B A = 1 := by
  unfold lamLo lamHi
  rw [lor_comm A B, disc_comm A B]
  have hs := Real.sq_sqrt (disc_nonneg (A := A) hB)
  rw [div_mul_div_comm]
  rw [div_eq_one_iff_eq (mul_pos hB.2 hA.2).ne']
  have : (lor A B - √(disc A B)) * (lor A B + √(disc A B)) = lor A B ^ 2 - √(disc A B) ^ 2 := by
    ring
  rw [this, hs]; unfold disc; ring

/-- The Hilbert distance: the log cross-ratio of `A`, `B` and the two boundary points of their
pencil. -/
def hilbert (A B : F) : ℝ := Real.log (lamHi A B / lamLo A B)

theorem hilbert_nonneg {A B : F} (hA : A.Interior) (hB : B.Interior) : 0 ≤ hilbert A B := by
  unfold hilbert
  apply Real.log_nonneg
  rw [le_div_iff₀ (lamLo_pos hA hB)]
  simpa using lamLo_le_lamHi (A := A) hB

/-- **`hilbert A B = D_max(A ‖ B) + D_max(B ‖ A)`.** -/
theorem hilbert_eq_dmax {A B : F} (hA : A.Interior) (hB : B.Interior) :
    hilbert A B = dmax A B + dmax B A := by
  unfold hilbert dmax
  have h := lamLo_mul_lamHi_swap hA hB
  have hlo : lamLo A B = (lamHi B A)⁻¹ := eq_inv_of_mul_eq_one_left h
  rw [hlo, div_inv_eq_mul, Real.log_mul (lamHi_pos hA hB).ne' (lamHi_pos hB hA).ne']

/-! ## States, `h_max` and the boundary -/

/-- `ρ = ½(I + xX + zZ)`. -/
def state (x z : ℝ) : F := ⟨1 / 2, x / 2, z / 2⟩

/-- `ω = ½ I`. -/
def omega : F := ⟨1 / 2, 0, 0⟩

theorem omega_interior : omega.Interior := by
  constructor <;> norm_num [omega, F.det]

theorem state_interior {x z r : ℝ} (hr : r ^ 2 = x ^ 2 + z ^ 2) (h0 : 0 ≤ r) (h1 : r < 1) :
    (state x z).Interior := by
  constructor
  · simp [state]
  · simp only [state, F.det]; nlinarith

theorem state_lam {x z r : ℝ} (hr : r ^ 2 = x ^ 2 + z ^ 2) (h0 : 0 ≤ r) (h1 : r < 1) :
    lamHi (state x z) omega = 1 + r ∧ lamLo (state x z) omega = 1 - r := by
  have hdisc : disc (state x z) omega = (r / 4) ^ 2 := by
    simp only [disc, lor, state, omega, F.det]; rw [show (r / 4) ^ 2 = r ^ 2 / 16 by ring, hr]; ring
  have hs : Real.sqrt (disc (state x z) omega) = r / 4 := by
    rw [hdisc, Real.sqrt_sq (by linarith)]
  have hl : lor (state x z) omega = 1 / 4 := by simp [lor, state, omega]; norm_num
  have hd : omega.det = 1 / 4 := by simp [omega, F.det]; norm_num
  unfold lamHi lamLo
  rw [hs, hl, hd]
  constructor <;> ring

/-- **The distance from a state to `ω` is `log((2 − h_max)/h_max)`, the log-odds of `r`.** -/
theorem hilbert_state_omega {x z r : ℝ} (hr : r ^ 2 = x ^ 2 + z ^ 2) (h0 : 0 ≤ r) (h1 : r < 1) :
    hilbert (state x z) omega = Real.log ((2 - (1 - r)) / (1 - r)) ∧
      hilbert (state x z) omega = CrossRatioInfo.logOdds r := by
  obtain ⟨hh, hl⟩ := state_lam hr h0 h1
  unfold hilbert CrossRatioInfo.logOdds
  rw [hh, hl]
  constructor
  · congr 2; ring
  · rfl

/-- `D_max(ω ‖ ρ) = −log h_max`. -/
theorem dmax_omega_state {x z r : ℝ} (hr : r ^ 2 = x ^ 2 + z ^ 2) (h0 : 0 ≤ r) (h1 : r < 1) :
    dmax omega (state x z) = -Real.log (1 - r) := by
  have h := lamLo_mul_lamHi_swap (state_interior hr h0 h1) omega_interior
  rw [(state_lam hr h0 h1).2] at h
  unfold dmax
  have : lamHi omega (state x z) = (1 - r)⁻¹ := eq_inv_of_mul_eq_one_right h
  rw [this, Real.log_inv]

/-- **The boundary is at infinite distance from inside:** no `λ` has `A ≤ λB` when `B` is a
nonzero boundary form. -/
theorem no_dmax_to_boundary {A B : F} (hA : A.Interior) (hd : B.det = 0) (l : ℝ) :
    ¬ ∀ u v, A.val u v ≤ l * B.val u v := by
  intro h
  obtain ⟨u, v, huv, hv⟩ := exists_root B hd
  have := h u v
  rw [hv, mul_zero] at this
  exact absurd this (not_le.mpr (val_pos hA huv))

/-- On the states: the distance to `ω` diverges as `r → 1`. -/
theorem hilbert_tendsto_boundary :
    Filter.Tendsto CrossRatioInfo.logOdds (nhdsWithin 1 (Set.Iio 1)) Filter.atTop :=
  CrossRatioInfo.logOdds_tendsto_atTop

end

end ObeliskV6.Analysis.Information.HilbertDisk
