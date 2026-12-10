import ObeliskV6.Analysis.Substrate.PairingInvariants
import ObeliskV6.Analysis.Substrate.Harmonic
import ObeliskV6.Forms.BinaryForm

/-!
# The two channel signs of a line with two fusion channels obey the law `XZ + ZX = 2c`

Follows `PairingInvariants` and builds on the core modules `Forms.HarmonicQuadruple` and
`Forms.BinaryForm`; nothing of theirs is proved again. No new structure on the invariants.

`Forms.HarmonicQuadruple` has the family of laws `X² = Z² = 1`, `XZ + ZX = 2c` (`CliffordC`,
`mulC c`), and proves that the square `(aX + bZ)² = (a² + 2cab + b²)·1` is round exactly when
`c = 0` (`round_iff`). This file shows where that family lives on the pairing space: for a line
with two fusion channels and quantum dimension `d`, `Z` is the channel sign of one pairing, `X`
is the channel sign of the other pairing, and `c = 2/d² − 1`.

Proved
- `chanSign_sq`, `chanSign_anticomm`: for a unit axis `(u, v)`, `A = axisOp u v` has `A² = 1`
  and `A Z + Z A = 2u · 1`.
- `cliffRep`, `cliffRep_mul`, `cliffRep_one`: the map `e₀ + e₁X + e₂Z + e₃XZ ↦ e₀ + e₁A + e₂Z +
  e₃AZ` carries the product `mulC c` to the matrix product, when `c = u`. `cliffRep_square`:
  `(aA + bZ)² = qc c a b · 1`, from `square_c`.
- `cliffRep_injective_iff`: for a unit axis the map is injective exactly when `v ≠ 0`.
- `twoChanC`, `twoChan_second_sign`, `twoChan_cliffRep_mul`: for a line with quantum dimension
  `d` (`s² = d² − 1`), the second channel sign is `recouplingOf d s * Z * recouplingOf d s`, and
  the law holds with `c = 2/d² − 1`. `twoChanC_zero_iff`: `c = 0` exactly when `d² = 2`. So, by
  `round_iff`, the square of the two channel signs is round exactly for the Ising line.
- The family `d = 2cos(π/n)`: `twoChanC_three`, `twoChanC_four`, `twoChanC_six`: `c = 1, 0,
  −1/3` at `n = 3, 4, 6`. `twoChanC_rational_iff`: for `n ≥ 3`, `c` is rational exactly at
  `n = 3, 4, 6` (Niven's theorem). So the law of the two channel signs is one of the rational
  laws `mulC c` of the core module at exactly these three levels. `twoChanC_lt`: `c` decreases
  from `1` and stays above `−1/2`.
- `twoChan_three_degenerate`: at `n = 3` (`d = 1`, `s = 0`) the two channel signs are equal.
- The product of the two channel signs as a matrix: `pairingOp_pairRotation`,
  `pairingOp_pairRotation_iterate`, on the law it acts as `pairRotation`, by conjugation.
  `chanSign_prod_ising`: at `n = 4` its square is `−1`, so its order is 4.
  `twoChan_chanSign_prod_pow_ne_one`: in the family, for every `n ≥ 5`, no positive power of it
  is the identity (from `PairingInfinite`). So the two channel signs generate a finite group of
  matrices only at `n = 3` and `n = 4`.
- Join to `Forms.BinaryForm`: `formElt Q` is the form `Q = tI + xX + zZ` as an element of the
  law. `pairingOp_formElt`: its operator is the matrix of `Q`. `norm_formElt`: the norm of the
  law is `Q.det`. `trace_formElt`: the trace of the law is `Q.t`. `portForm_formElt`: the port
  form of `Harmonic` is `Q.val`. `repair_formElt`: the Ising change of pairing exchanges the
  `x` and `z` coordinates of `Q` (it exchanges the two swaps `X` and `Z`), and
  `repair_formElt_det` keeps the determinant.

Taken from the literature, as in `PairingInvariants`: the pairing space has dimension 2, the
recoupling matrix is `recouplingOf d s`, and the lines with `d = 2cos(π/n)` exist.

Next to build: the invariant symmetric form of the law `mulC c` for `c ≠ 0` and its ports; the
group of order 8 at `n = 4` as the `Word` group of `Forms.HarmonicQuadruple` in one statement.
-/

namespace Obelisk.Substrate

open Matrix ObeliskV6.Forms ObeliskV6.Forms.HarmonicQuadruple

noncomputable section

/-! ### The law `XZ + ZX = 2c` on the pairing space -/

/-- A channel sign with unit axis squares to the identity. -/
theorem chanSign_sq (u v : ℝ) (h : u ^ 2 + v ^ 2 = 1) : axisOp u v * axisOp u v = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [axisOp, Matrix.mul_apply, Fin.sum_univ_two] <;> linarith

/-- **The two channel signs obey `A Z + Z A = 2u`.** -/
theorem chanSign_anticomm (u v : ℝ) :
    axisOp u v * axisOp 1 0 + axisOp 1 0 * axisOp u v = (2 * u) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [axisOp] <;> ring

/-- An element `e₀ + e₁X + e₂Z + e₃XZ` of the core algebra as an operator on the pairing space,
with `X ↦ axisOp u v` and `Z ↦ axisOp 1 0`. -/
def cliffRep (u v : ℝ) (p : CliffordC) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![(p.e0 : ℝ) + p.e1 * u + p.e2 + p.e3 * u, p.e1 * v - p.e3 * v;
     p.e1 * v + p.e3 * v, (p.e0 : ℝ) - p.e1 * u - p.e2 + p.e3 * u]

theorem cliffRep_eq (u v : ℝ) (p : CliffordC) :
    cliffRep u v p = (p.e0 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) + (p.e1 : ℝ) • axisOp u v +
      (p.e2 : ℝ) • axisOp 1 0 + (p.e3 : ℝ) • (axisOp u v * axisOp 1 0) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [cliffRep, axisOp] <;> ring

theorem cliffRep_one (u v : ℝ) : cliffRep u v ⟨1, 0, 0, 0⟩ = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [cliffRep]

/-- **The core law `mulC c` is the matrix product of the two channel signs, with `c = u`.** -/
theorem cliffRep_mul (c : ℚ) (u v : ℝ) (hc : (c : ℝ) = u) (h : u ^ 2 + v ^ 2 = 1)
    (p q : CliffordC) : cliffRep u v (mulC c p q) = cliffRep u v p * cliffRep u v q := by
  subst hc
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [cliffRep, mulC, Matrix.mul_apply, Fin.sum_univ_two]
  · linear_combination (-(((p.e1 : ℝ) - p.e3) * (q.e1 + q.e3))) * h
  · ring
  · ring
  · linear_combination (-(((p.e1 : ℝ) + p.e3) * (q.e1 - q.e3))) * h

/-- `(aA + bZ)² = (a² + 2cab + b²) · 1`, from `square_c` of the core module. -/
theorem cliffRep_square (c : ℚ) (u v : ℝ) (hc : (c : ℝ) = u) (h : u ^ 2 + v ^ 2 = 1) (a b : ℚ) :
    cliffRep u v ⟨0, a, b, 0⟩ * cliffRep u v ⟨0, a, b, 0⟩ =
      ((qc c a b : ℚ) : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  rw [← cliffRep_mul c u v hc h, square_c]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [cliffRep, qc]

/-- For a unit axis, the map is injective exactly when the two channel signs are different
lines (`v ≠ 0`). -/
theorem cliffRep_injective_iff (u v : ℝ) (h : u ^ 2 + v ^ 2 = 1) :
    Function.Injective (cliffRep u v) ↔ v ≠ 0 := by
  constructor
  · intro hinj hv
    subst hv
    have hu : (u - 1) * (u + 1) = 0 := by linarith
    rcases mul_eq_zero.mp hu with h1 | h1
    · have hu1 : u = 1 := by linarith
      subst hu1
      have hne : cliffRep 1 0 ⟨0, 1, -1, 0⟩ = cliffRep 1 0 ⟨0, 0, 0, 0⟩ := by
        ext i j
        fin_cases i <;> fin_cases j <;> simp [cliffRep]
      have := hinj hne
      simp at this
    · have hu1 : u = -1 := by linarith
      subst hu1
      have hne : cliffRep (-1) 0 ⟨0, 1, 1, 0⟩ = cliffRep (-1) 0 ⟨0, 0, 0, 0⟩ := by
        ext i j
        fin_cases i <;> fin_cases j <;> simp [cliffRep]
      have := hinj hne
      simp at this
  · intro hv p q hpq
    have h00 := congrFun (congrFun hpq 0) 0
    have h01 := congrFun (congrFun hpq 0) 1
    have h10 := congrFun (congrFun hpq 1) 0
    have h11 := congrFun (congrFun hpq 1) 1
    simp [cliffRep] at h00 h01 h10 h11
    have e1 : (p.e1 : ℝ) = q.e1 := by
      have : ((p.e1 : ℝ) - q.e1) * v = 0 := by linarith
      rcases mul_eq_zero.mp this with h | h
      · linarith
      · exact absurd h hv
    have e3 : (p.e3 : ℝ) = q.e3 := by
      have : ((p.e3 : ℝ) - q.e3) * v = 0 := by linarith
      rcases mul_eq_zero.mp this with h | h
      · linarith
      · exact absurd h hv
    have e0 : (p.e0 : ℝ) = q.e0 := by
      rw [e1, e3] at h00 h11
      linarith
    have e2 : (p.e2 : ℝ) = q.e2 := by
      rw [e1, e3, e0] at h00
      linarith
    cases p
    cases q
    simp only [CliffordC.mk.injEq]
    exact ⟨by exact_mod_cast e0, by exact_mod_cast e1, by exact_mod_cast e2, by exact_mod_cast e3⟩

/-! ### The parameter of the law is `c = 2/d² − 1` -/

/-- The parameter of the law of the two channel signs of a line with quantum dimension `d`. -/
def twoChanC (d : ℝ) : ℝ := 2 / d ^ 2 - 1

/-- The channel sign of the second pairing is the channel sign of the first, carried over by the
recoupling matrix. -/
theorem twoChan_second_sign (d s : ℝ) (hd : d ≠ 0) (hs : s ^ 2 = d ^ 2 - 1) :
    recouplingOf d s * axisOp 1 0 * recouplingOf d s = axisOp (twoChanC d) (2 * s / d ^ 2) :=
  recouplingOf_conj d s hd hs

/-- **The two channel signs of a line with quantum dimension `d` obey the core law `mulC c`
with `c = 2/d² − 1`.** -/
theorem twoChan_cliffRep_mul (c : ℚ) (d s : ℝ) (hd : d ≠ 0) (hs : s ^ 2 = d ^ 2 - 1)
    (hc : (c : ℝ) = twoChanC d) (p q : CliffordC) :
    cliffRep (twoChanC d) (2 * s / d ^ 2) (mulC c p q) =
      cliffRep (twoChanC d) (2 * s / d ^ 2) p * cliffRep (twoChanC d) (2 * s / d ^ 2) q :=
  cliffRep_mul c _ _ hc (twoChan_axis_unit d s hd hs) p q

/-- The anticommutator of the two channel signs, for every real `d`. -/
theorem twoChan_anticomm (d s : ℝ) (hd : d ≠ 0) (hs : s ^ 2 = d ^ 2 - 1) :
    (recouplingOf d s * axisOp 1 0 * recouplingOf d s) * axisOp 1 0 +
        axisOp 1 0 * (recouplingOf d s * axisOp 1 0 * recouplingOf d s) =
      (2 * twoChanC d) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  rw [twoChan_second_sign d s hd hs, chanSign_anticomm]

/-- **`c = 0` exactly for the Ising line.** With `round_iff`: the square of the two channel
signs is round exactly when `d² = 2`. -/
theorem twoChanC_zero_iff (d : ℝ) (hd : d ≠ 0) : twoChanC d = 0 ↔ d ^ 2 = 2 := by
  have hd2 : d ^ 2 ≠ 0 := pow_ne_zero 2 hd
  rw [twoChanC]
  constructor
  · intro h
    field_simp at h
    linarith
  · intro h
    rw [h]
    norm_num

/-! ### The family `d = 2cos(π/n)` -/

theorem twoChanC_eq (n : ℕ) (hn : 3 ≤ n) :
    twoChanC (twoChanDim n) * (1 + Real.cos (2 * Real.pi / n)) = -Real.cos (2 * Real.pi / n) :=
  twoChanAxis_cos n hn

theorem one_add_cos_pos (n : ℕ) (hn : 3 ≤ n) : 0 < 1 + Real.cos (2 * Real.pi / n) := by
  have h := twoChanDim_sq n
  have hp := twoChanDim_pos n hn
  nlinarith

/-- `n = 3`: `d = 1`, `c = 1`. -/
theorem twoChanC_three : twoChanC (twoChanDim 3) = 1 := by
  have hc : Real.cos (2 * Real.pi / ((3 : ℕ) : ℝ)) = -1 / 2 := by
    have e : 2 * Real.pi / ((3 : ℕ) : ℝ) = Real.pi - Real.pi / 3 := by
      push_cast
      ring
    rw [e, Real.cos_pi_sub, Real.cos_pi_div_three]
    norm_num
  have h := twoChanC_eq 3 le_rfl
  rw [hc] at h
  linarith

/-- `n = 4`, the Ising line: `c = 0`. -/
theorem twoChanC_four : twoChanC (twoChanDim 4) = 0 :=
  (twoChanC_zero_iff _ (twoChanDim_pos 4 (by norm_num)).ne').mpr twoChanDim_four

/-- `n = 6`: `d² = 3`, `c = −1/3`. -/
theorem twoChanC_six : twoChanC (twoChanDim 6) = -1 / 3 := by
  have hc : Real.cos (2 * Real.pi / ((6 : ℕ) : ℝ)) = 1 / 2 := by
    have e : 2 * Real.pi / ((6 : ℕ) : ℝ) = Real.pi / 3 := by
      push_cast
      ring
    rw [e, Real.cos_pi_div_three]
  have h := twoChanC_eq 6 (by norm_num)
  rw [hc] at h
  linarith

/-- In the family, `c` stays strictly between `−1/2` and `1`, except `c = 1` at `n = 3`. -/
theorem twoChanC_lt (n : ℕ) (hn : 3 ≤ n) :
    -1 / 2 < twoChanC (twoChanDim n) ∧ twoChanC (twoChanDim n) ≤ 1 := by
  have h := twoChanC_eq n hn
  have hp := one_add_cos_pos n hn
  have hle := Real.cos_le_one (2 * Real.pi / n)
  obtain ⟨s, _, hs⟩ := twoChanDim_exists_s n hn
  have hsq := twoChanDim_sq n
  have hc : -1 / 2 ≤ Real.cos (2 * Real.pi / n) := by nlinarith [sq_nonneg s]
  have hlt : Real.cos (2 * Real.pi / n) < 1 := by
    have hnR : (3 : ℝ) ≤ n := by exact_mod_cast hn
    have hpos : (0 : ℝ) < n := by linarith
    have hang : 0 < 2 * Real.pi / n := by positivity
    have hang2 : 2 * Real.pi / n ≤ Real.pi := by
      rw [div_le_iff₀ hpos]
      nlinarith [Real.pi_pos]
    have := Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl hang2 hang
    rwa [Real.cos_zero] at this
  constructor
  · by_contra hcon
    push Not at hcon
    nlinarith
  · by_contra hcon
    push Not at hcon
    nlinarith

/-- **In the family, `c` is rational exactly at `n = 3, 4, 6`.** So the law of the two channel
signs is one of the rational laws `mulC c` of `Forms.HarmonicQuadruple` at exactly these levels,
with `c = 1, 0, −1/3`. -/
theorem twoChanC_rational_iff (n : ℕ) (hn : 3 ≤ n) :
    (∃ q : ℚ, twoChanC (twoChanDim n) = q) ↔ n = 3 ∨ n = 4 ∨ n = 6 := by
  have hnR : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hpos : (0 : ℝ) < n := by linarith
  constructor
  · rintro ⟨q, hq⟩
    have h := twoChanC_eq n hn
    have hp := one_add_cos_pos n hn
    rw [hq] at h
    have hq1 : (1 : ℝ) + q ≠ 0 := by
      intro h0
      have : (q : ℝ) = -1 := by linarith
      rw [this] at h
      linarith
    have hcos : Real.cos (2 * Real.pi / n) = ((-q / (1 + q) : ℚ) : ℝ) := by
      push_cast
      field_simp
      linarith
    have hmem := _root_.niven (θ := 2 * Real.pi / n) ⟨(2 : ℚ) / n, by push_cast; ring⟩ ⟨_, hcos⟩
    have hang0 : 0 ≤ 2 * Real.pi / n := by positivity
    have hangpi : 2 * Real.pi / n ≤ Real.pi := by
      rw [div_le_iff₀ hpos]
      nlinarith [Real.pi_pos]
    have hinj := Real.injOn_cos
    have hmemA : 2 * Real.pi / n ∈ Set.Icc 0 Real.pi := ⟨hang0, hangpi⟩
    have key : ∀ m : ℕ, 3 ≤ m → Real.cos (2 * Real.pi / n) = Real.cos (2 * Real.pi / m) →
        n = m := by
      intro m hm hcm
      have hmR : (3 : ℝ) ≤ m := by exact_mod_cast hm
      have hmpos : (0 : ℝ) < m := by linarith
      have hmemB : 2 * Real.pi / m ∈ Set.Icc 0 Real.pi :=
        ⟨by positivity, by rw [div_le_iff₀ hmpos]; nlinarith [Real.pi_pos]⟩
      have e := hinj hmemA hmemB hcm
      have hpi := Real.pi_pos
      have e2 : (n : ℝ) = m := by
        field_simp at e
        nlinarith
      exact_mod_cast e2
    have h3 : Real.cos (2 * Real.pi / ((3 : ℕ) : ℝ)) = -1 / 2 := by
      have e : 2 * Real.pi / ((3 : ℕ) : ℝ) = Real.pi - Real.pi / 3 := by
        push_cast
        ring
      rw [e, Real.cos_pi_sub, Real.cos_pi_div_three]
      norm_num
    have h4 : Real.cos (2 * Real.pi / ((4 : ℕ) : ℝ)) = 0 := by
      have e : 2 * Real.pi / ((4 : ℕ) : ℝ) = Real.pi / 2 := by
        push_cast
        ring
      rw [e, Real.cos_pi_div_two]
    have h6 : Real.cos (2 * Real.pi / ((6 : ℕ) : ℝ)) = 1 / 2 := by
      have e : 2 * Real.pi / ((6 : ℕ) : ℝ) = Real.pi / 3 := by
        push_cast
        ring
      rw [e, Real.cos_pi_div_three]
    have hlt := (twoChanC_lt n hn)
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hmem
    rcases hmem with hm | hm | hm | hm | hm
    · rw [hm] at hp
      linarith
    · exact Or.inl (key 3 le_rfl (by rw [hm, h3]))
    · exact Or.inr (Or.inl (key 4 (by norm_num) (by rw [hm, h4])))
    · exact Or.inr (Or.inr (key 6 (by norm_num) (by rw [hm, h6])))
    · exfalso
      have hang : 0 < 2 * Real.pi / n := by positivity
      have := Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl hangpi hang
      rw [Real.cos_zero] at this
      linarith
  · rintro (rfl | rfl | rfl)
    · exact ⟨1, by rw [twoChanC_three]; norm_num⟩
    · exact ⟨0, by rw [twoChanC_four]; norm_num⟩
    · exact ⟨-1 / 3, by rw [twoChanC_six]; norm_num⟩

/-- At `n = 3` (`d = 1`, `s = 0`) the two channel signs are equal: the recoupling matrix is `Z`. -/
theorem twoChan_three_degenerate :
    recouplingOf 1 0 * axisOp 1 0 * recouplingOf 1 0 = axisOp 1 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [recouplingOf, axisOp, Matrix.mul_apply, Fin.sum_univ_two]

/-! ### The product of the two channel signs -/

/-- On the law, conjugation by the product of the two channel signs is `pairRotation`. -/
theorem pairingOp_pairRotation (u v : ℝ) (h : u ^ 2 + v ^ 2 = 1) (x : Spin3) :
    pairingOp (pairRotation u v x) =
      (axisOp u v * axisOp 1 0) * pairingOp x * (axisOp 1 0 * axisOp u v) := by
  rw [pairRotation, pairingOp_mirrorAxis u v h, pairingOp_mirrorOne]
  simp only [Matrix.mul_assoc]

theorem pairingOp_pairRotation_iterate (u v : ℝ) (h : u ^ 2 + v ^ 2 = 1) (k : ℕ) (x : Spin3) :
    pairingOp ((pairRotation u v)^[k] x) =
      (axisOp u v * axisOp 1 0) ^ k * pairingOp x * (axisOp 1 0 * axisOp u v) ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', pairingOp_pairRotation u v h, ih, pow_succ', pow_succ]
    simp only [Matrix.mul_assoc]

/-- At `n = 4` (the Ising line) the product of the two channel signs squares to `−1`. -/
theorem chanSign_prod_ising :
    (axisOp 0 1 * axisOp 1 0) ^ 2 = -(1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  rw [pow_two]
  exact Harmonic.XZ_sq

/-- **In the family `d = 2cos(π/n)`, for every `n ≥ 5`, no positive power of the product of the
two channel signs is the identity matrix.** -/
theorem twoChan_chanSign_prod_pow_ne_one (n : ℕ) (hn : 5 ≤ n) (s : ℝ)
    (hs : s ^ 2 = twoChanDim n ^ 2 - 1) (k : ℕ) (hk : 0 < k) :
    (axisOp (twoChanC (twoChanDim n)) (2 * s / twoChanDim n ^ 2) * axisOp 1 0) ^ k ≠ 1 := by
  intro hone
  have hd : twoChanDim n ≠ 0 := (twoChanDim_pos n (by omega)).ne'
  have hunit := twoChan_axis_unit (twoChanDim n) s hd hs
  have hAA : axisOp (twoChanC (twoChanDim n)) (2 * s / twoChanDim n ^ 2) *
      axisOp (twoChanC (twoChanDim n)) (2 * s / twoChanDim n ^ 2) = 1 := chanSign_sq _ _ hunit
  have hZZ := chanSign_sq 1 0 (by norm_num)
  have hinv : (axisOp 1 0 * axisOp (twoChanC (twoChanDim n)) (2 * s / twoChanDim n ^ 2)) *
      (axisOp (twoChanC (twoChanDim n)) (2 * s / twoChanDim n ^ 2) * axisOp 1 0) = 1 := by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc (axisOp _ _) (axisOp _ _) (axisOp 1 0), hAA,
      Matrix.one_mul, hZZ]
  have hinv' : (axisOp (twoChanC (twoChanDim n)) (2 * s / twoChanDim n ^ 2) * axisOp 1 0) *
      (axisOp 1 0 * axisOp (twoChanC (twoChanDim n)) (2 * s / twoChanDim n ^ 2)) = 1 := by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc (axisOp 1 0) (axisOp 1 0) (axisOp _ _), hZZ,
      Matrix.one_mul, hAA]
  have hcomm : Commute
      (axisOp 1 0 * axisOp (twoChanC (twoChanDim n)) (2 * s / twoChanDim n ^ 2))
      (axisOp (twoChanC (twoChanDim n)) (2 * s / twoChanDim n ^ 2) * axisOp 1 0) := by
    rw [Commute, SemiconjBy, hinv, hinv']
  have hone' : (axisOp 1 0 * axisOp (twoChanC (twoChanDim n)) (2 * s / twoChanDim n ^ 2)) ^ k =
      1 := by
    have h1 := hcomm.mul_pow k
    rw [hinv, one_pow, hone, mul_one] at h1
    exact h1.symm
  apply twoChanDim_pairRotation_iterate_ne_id n hn s hs k hk
  funext x
  apply pairingOp_injective
  have h := pairingOp_pairRotation_iterate _ _ hunit k x
  rw [twoChanC] at hone hone'
  rw [h, hone, hone']
  simp

/-! ### The one binary form of the core module, as an element of the law -/

/-- The form `Q = tI + xX + zZ` of `Forms.BinaryForm` as an element of the law. -/
def formElt (Q : BinaryForm.Form) : Spin3 := ((Q.t : ℝ), (Q.z : ℝ), (Q.x : ℝ))

/-- Its operator on the pairing space is the matrix of `Q`. -/
theorem pairingOp_formElt (Q : BinaryForm.Form) :
    pairingOp (formElt Q) =
      !![((Q.matrix.a : ℚ) : ℝ), ((Q.matrix.b : ℚ) : ℝ); ((Q.matrix.c : ℚ) : ℝ),
        ((Q.matrix.d : ℚ) : ℝ)] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [pairingOp, formElt, BinaryForm.Form.matrix]

/-- The norm of the law is the determinant of the form. -/
theorem norm_formElt (Q : BinaryForm.Form) : spin3Law.norm (formElt Q) = ((Q.det : ℚ) : ℝ) := by
  simp [spin3Law, formElt, BinaryForm.Form.det]
  ring

/-- The trace of the law is the coefficient `t`. -/
theorem trace_formElt (Q : BinaryForm.Form) : spin3Law.trace (formElt Q) = (Q.t : ℝ) := by
  simp [spin3Law, formElt]

/-- The port form of `Harmonic` is the value of the form. -/
theorem portForm_formElt (Q : BinaryForm.Form) (u v : ℚ) :
    Harmonic.portForm (Q.t : ℝ) (Q.z : ℝ) (Q.x : ℝ) u v = ((Q.val u v : ℚ) : ℝ) := by
  simp [Harmonic.portForm, BinaryForm.Form.val]
  ring

/-- **The Ising change of pairing exchanges the two swaps**: it exchanges the `x` and `z`
coordinates of the form. -/
theorem repair_formElt (Q : BinaryForm.Form) : repair (formElt Q) = formElt ⟨Q.t, Q.z, Q.x⟩ := by
  simp [formElt]

/-- It keeps the determinant. -/
theorem repair_formElt_det (Q : BinaryForm.Form) :
    (BinaryForm.Form.det ⟨Q.t, Q.z, Q.x⟩) = Q.det := by
  simp only [BinaryForm.Form.det]
  grind

end

end Obelisk.Substrate
