import Mathlib

/-!
# The parallelogram defect as hidden predictive variation: what the boundary bit leaves out

Mathlib. Two sharp binary ports are involutions `U, V` (`U² = V² = 1`); `C = (UV + VU)/2`;
`P_a = (1 + aU)/2` is the outcome projection for `a = ±1`. The quadratic-form lane proves the
geometric side: the parallelogram defect `‖U + V‖² + ‖U − V‖² − 4` is `4Δ` with
`Δ = (max spec C − min spec C)/2`. This module proves the information side for the within-sector spread
`Δ_a ≤ Δ`: `Δ_a` is the largest change in the next response between internal states carrying the
same current outcome `a`, and it forces that much information about which state it was into the
next outcome. `Δ_a = Δ` for both sectors when every extreme block of `C` is two-dimensional, in
particular when `spec C ⊂ (−1, 1)`.

**The next response sees only `C`.**
* `compress_plus`, `compress_minus`: `P_a V P_a = a P_a C P_a`, in any ring (written without the
  halves).
* `C_comm_U`: `C` commutes with `U`, so `C` keeps each outcome sector.
So in sector `a` the next response is `Pr(B = b) = (1 + ab⟨C⟩)/2`: the current outcome fixes the
next response when `C` is a scalar (`Δ = 0`), the case in which the cone is quadratic; conversely
it fixes it exactly when `C` is constant on the blocks meeting each sector. A one-dimensional
block lies in one sector only: `U = diag(1, −1)`, `V = I` has `C` not scalar, yet each sector holds
one state and the response is fixed.

**The variation is `Δ_a`.** By Jordan's lemma on two projections (C. Jordan, Bull. Soc. Math. France 3
(1875) 103; P. R. Halmos, "Two subspaces", Trans. Amer. Math. Soc. 144 (1969) 381) the pair splits into blocks on which `C` is a scalar `cₖ`. A two-dimensional block gives one
state in each sector; a one-dimensional block gives a state in one sector only. So a state in
sector `a` is a weight vector `w` on the blocks meeting sector `a`, with `⟨C⟩ = Σ wₖ cₖ`. The
reduction is cited prose, not a Lean step: the Lean starts from the weight vectors. With `M_a`,
`m_a` the extreme `cₖ` over the blocks meeting sector `a` and `Δ_a = (M_a − m_a)/2`:
* `variation_le`: two states in sector `a` have next responses differing by at most `Δ_a` in total
  variation;
* `variation_attained`: the point masses on the extreme blocks differ by exactly `Δ_a`.
`Δ_a ≤ Δ`. Witness that it can be smaller: the block `U = Z, V = X` (`c = 0`) plus the
one-dimensional blocks `(U, V) = (1, 1)` (`c = 1`) and `(−1, 1)` (`c = −1`) has `Δ = 1` and
`Δ_± = ½`.

**The witness.** A fair hidden label `Z` chooses between two states of the same sector with next
responses `p, q` (`0 < p, q < 1`); `I(Z; B) = log 2 − H(Z | B)`.
* `condEnt_le`: `H(Z | B) ≤ h((1 + |p − q|)/2)`. The proof is concavity of `h` and the fact that the
  best guess of `Z` from `B` succeeds with probability `(1 + |p − q|)/2`.
* `condEnt_centred`: equality at `p, q = ½ ± δ/2`.
`condEnt` is the formula for `H(Z | B)`, and `I = log 2 − H(Z | B)` is the definition of mutual
information with a fair `Z`, in prose. So at the extreme states of sector `a`,
`I(Z; B | A = a) ≥ log 2 − h(½ + Δ_a/2)` for `0 ≤ Δ_a < 1`, sharp; it is `log 2 − h(½ + D/8)` with
`D` the parallelogram defect when `Δ_a = Δ`. At `Δ_a = 1` (`p = 1, q = 0`) `I = log 2` by direct
computation; that case is outside the lemmas' hypotheses `0 < p, q < 1`.
-/

namespace ObeliskV6.Analysis.Information.HiddenVariation

open Real

noncomputable section

section Algebra

variable {R : Type*} [Ring R]

/-- **`P₊ V P₊ = P₊ C P₊`**, without the halves: `(1 + U)(UV + VU)(1 + U) = 2 (1 + U)V(1 + U)`. -/
theorem compress_plus (U V : R) (hU : U * U = 1) :
    (1 + U) * (U * V + V * U) * (1 + U) = (1 + U) * V * (1 + U) + (1 + U) * V * (1 + U) := by
  have e1 : (1 + U) * U = 1 + U := by rw [add_mul, one_mul, hU, add_comm]
  have e2 : U * (1 + U) = 1 + U := by rw [mul_add, mul_one, hU, add_comm]
  calc (1 + U) * (U * V + V * U) * (1 + U)
      = ((1 + U) * U) * V * (1 + U) + (1 + U) * V * (U * (1 + U)) := by noncomm_ring
    _ = _ := by rw [e1, e2]

/-- **`P₋ V P₋ = −P₋ C P₋`**: `(1 − U)(UV + VU)(1 − U) = −2 (1 − U)V(1 − U)`. -/
theorem compress_minus (U V : R) (hU : U * U = 1) :
    (1 - U) * (U * V + V * U) * (1 - U) = -((1 - U) * V * (1 - U) + (1 - U) * V * (1 - U)) := by
  have e1 : (1 - U) * U = -(1 - U) := by rw [sub_mul, one_mul, hU]; abel
  have e2 : U * (1 - U) = -(1 - U) := by rw [mul_sub, mul_one, hU]; abel
  calc (1 - U) * (U * V + V * U) * (1 - U)
      = ((1 - U) * U) * V * (1 - U) + (1 - U) * V * (U * (1 - U)) := by noncomm_ring
    _ = _ := by rw [e1, e2]; noncomm_ring

/-- **`C` commutes with `U`.** -/
theorem C_comm_U (U V : R) (hU : U * U = 1) :
    U * (U * V + V * U) = (U * V + V * U) * U := by
  rw [mul_add, add_mul, ← mul_assoc, hU, mul_assoc, mul_assoc V, hU, one_mul, mul_one, add_comm]

end Algebra

/-! ## The variation within a sector -/

variable {κ : Type*} [Fintype κ]

/-- The next response `Pr(B = +)` in sector `a` for block weights `w`. -/
def resp (a : ℝ) (c w : κ → ℝ) : ℝ := (1 + a * ∑ k, w k * c k) / 2

/-- **Two states of one sector differ in next response by at most `(M − m)/2`.** -/
theorem variation_le {a M m : ℝ} (ha : |a| = 1) {c w w' : κ → ℝ} (hc : ∀ k, m ≤ c k ∧ c k ≤ M)
    (hw : ∀ k, 0 ≤ w k) (hw' : ∀ k, 0 ≤ w' k) (hs : ∑ k, w k = 1) (hs' : ∑ k, w' k = 1) :
    |resp a c w - resp a c w'| ≤ (M - m) / 2 := by
  have up : ∀ v : κ → ℝ, (∀ k, 0 ≤ v k) → ∑ k, v k = 1 → ∑ k, v k * c k ≤ M := by
    intro v hv h1
    calc ∑ k, v k * c k ≤ ∑ k, v k * M :=
          Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (hc k).2 (hv k)
      _ = M := by rw [← Finset.sum_mul, h1, one_mul]
  have lo : ∀ v : κ → ℝ, (∀ k, 0 ≤ v k) → ∑ k, v k = 1 → m ≤ ∑ k, v k * c k := by
    intro v hv h1
    calc m = ∑ k, v k * m := by rw [← Finset.sum_mul, h1, one_mul]
      _ ≤ ∑ k, v k * c k :=
          Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (hc k).1 (hv k)
  have d : resp a c w - resp a c w' = a * (∑ k, w k * c k - ∑ k, w' k * c k) / 2 := by
    unfold resp; ring
  rw [d, abs_div, abs_mul, ha, one_mul, abs_two]
  apply div_le_div_of_nonneg_right _ (by norm_num)
  rw [abs_le]
  constructor <;> linarith [up w hw hs, lo w hw hs, up w' hw' hs', lo w' hw' hs']

/-- **The extreme blocks attain it.** -/
theorem variation_attained [DecidableEq κ] {a : ℝ} (ha : |a| = 1) (c : κ → ℝ) (i j : κ) :
    |resp a c (Pi.single i 1) - resp a c (Pi.single j 1)| = |c i - c j| / 2 := by
  unfold resp
  simp only [Pi.single_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ,
    if_true]
  rw [show (1 + a * c i) / 2 - (1 + a * c j) / 2 = a * (c i - c j) / 2 by ring, abs_div,
    abs_mul, ha, one_mul, abs_two]

/-! ## The information witness -/

/-- `H(Z | B)` for a fair `Z` and `Pr(B = + | Z) = p, q`: the posterior of `Z` given each `B`. -/
def condEnt (p q : ℝ) : ℝ :=
  (p + q) / 2 * binEntropy (p / (p + q)) + (2 - p - q) / 2 * binEntropy ((1 - p) / (2 - p - q))

theorem binEntropy_max (x : ℝ) : binEntropy x = binEntropy (max x (1 - x)) := by
  rcases le_total x (1 - x) with h | h
  · rw [max_eq_right h, binEntropy_one_sub]
  · rw [max_eq_left h]

/-- **`H(Z | B) ≤ h((1 + |p − q|)/2)`.** -/
theorem condEnt_le {p q : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (hq0 : 0 < q) (hq1 : q < 1) :
    condEnt p q ≤ binEntropy ((1 + |p - q|) / 2) := by
  set s := (p + q) / 2
  have hs0 : 0 < s := by positivity
  have hs1 : 0 < 1 - s := by simp only [s]; linarith
  have hpq : 0 < p + q := by linarith
  have hpq' : 0 < 2 - p - q := by linarith
  set x := p / (p + q)
  set y := (1 - p) / (2 - p - q)
  have hx : 0 ≤ x ∧ x ≤ 1 := ⟨by positivity, by rw [div_le_one hpq]; linarith⟩
  have hy : 0 ≤ y ∧ y ≤ 1 := ⟨div_nonneg (by linarith) hpq'.le, by rw [div_le_one hpq']; linarith⟩
  have mx : max x (1 - x) ∈ Set.Icc (0 : ℝ) 1 := ⟨by
    exact le_trans hx.1 (le_max_left _ _), max_le hx.2 (by linarith)⟩
  have my : max y (1 - y) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_trans hy.1 (le_max_left _ _),
    max_le hy.2 (by linarith)⟩
  have jensen := strictConcave_binEntropy.concaveOn.2 mx my hs0.le hs1.le (by ring)
  have key : s * max x (1 - x) + (1 - s) * max y (1 - y) = (1 + |p - q|) / 2 := by
    have e1 : s * max x (1 - x) = max (p / 2) (q / 2) := by
      rw [mul_max_of_nonneg _ _ hs0.le]
      congr 1
      · simp only [s, x]; field_simp
      · simp only [s, x]; field_simp; ring
    have e2 : (1 - s) * max y (1 - y) = max ((1 - p) / 2) ((1 - q) / 2) := by
      rw [mul_max_of_nonneg _ _ hs1.le]
      congr 1
      · simp only [s, y]; field_simp; ring
      · simp only [s, y]; field_simp; ring
    rw [e1, e2]
    rcases le_total p q with h | h
    · rw [max_eq_right (by linarith), max_eq_left (by linarith), abs_of_nonpos (by linarith)]; ring
    · rw [max_eq_left (by linarith), max_eq_right (by linarith), abs_of_nonneg (by linarith)]; ring
  unfold condEnt
  rw [binEntropy_max x, binEntropy_max y, ← key]
  simp only [smul_eq_mul] at jensen
  have e : (2 - p - q) / 2 = 1 - s := by simp only [s]; ring
  rw [e]
  exact jensen

/-- **Equality at the centred pair `½ ± δ/2`.** -/
theorem condEnt_centred {δ : ℝ} (h0 : 0 ≤ δ) (h1 : δ < 1) :
    condEnt (1 / 2 + δ / 2) (1 / 2 - δ / 2) =
      binEntropy ((1 + |(1 / 2 + δ / 2) - (1 / 2 - δ / 2)|) / 2) := by
  unfold condEnt
  rw [show (1 / 2 + δ / 2) - (1 / 2 - δ / 2) = δ by ring, abs_of_nonneg h0]
  have a1 : (1 / 2 + δ / 2) / ((1 / 2 + δ / 2) + (1 / 2 - δ / 2)) = (1 + δ) / 2 := by ring
  have a2 : (1 - (1 / 2 + δ / 2)) / (2 - (1 / 2 + δ / 2) - (1 / 2 - δ / 2)) = 1 - (1 + δ) / 2 := by
    ring
  rw [a1, a2, binEntropy_one_sub]
  ring

end

end ObeliskV6.Analysis.Information.HiddenVariation
