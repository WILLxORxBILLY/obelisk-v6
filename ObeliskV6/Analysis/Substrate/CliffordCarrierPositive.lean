import ObeliskV6.Analysis.Substrate.CliffordSharpProtocol

/-!
# Positivity and valid effects of the balanced Clifford carrier

Mathlib (`ObeliskV6.Analysis.Substrate`).

Characterizes the positive cone and `[0, 1]` operator-effect interval of `BalancedData d ι`
directly from the square law `γ x * γ x = dot x x • 1`, with no eigenvalue or trigonometric
calculus:
* Forward certificate (`positive_certificate`): for `M = t • 1 + γ x`,
  `(2 * t) • M = Mᴴ * M + (t ^ 2 - dot x x) • 1`, giving `unnorm_psd_of_cone`.
* Reverse congruence (`congruence_trace`, `q_cone`): for `A.PosSemidef`, positivity of
  `(s • 1 - γ z) * A * (s • 1 - γ z)` at `z = (q A).2` gives `0 ≤ (s ^ 2 + w) * t - 2 * s * w`
  (`t = tr A`, `w = dot z z`), evaluated at `s = t` (`t > 0`) and `s = 1` (`t = 0`).

Proves `(D.Phi z).PosSemidef ↔ Cone z` (`Phi_psd_iff`), `validEffect_iff`, preservation of
positivity under `luders` and `T` (`luders_psd`, `T_cone`), and state separation by valid
effects (`valid_effects_separate`).
-/

namespace Obelisk.Substrate.CliffordCarrier

open Matrix
open scoped BigOperators ComplexOrder

noncomputable section

def Cone {d : Nat} (z : Boundary d) : Prop :=
  0 ≤ z.1 ∧ dot z.2 z.2 ≤ z.1 ^ 2

def ValidEffect {d : Nat} (e : Boundary d) : Prop :=
  0 ≤ e.1 ∧ e.1 ≤ 1 ∧ dot e.2 e.2 ≤ e.1 ^ 2 ∧
    dot e.2 e.2 ≤ (1 - e.1) ^ 2

variable {d : Nat} {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem tr_nonneg_of_psd {A : Mat ι} (hA : A.PosSemidef) : 0 ≤ tr A :=
  (Complex.nonneg_iff.mp hA.trace_nonneg).1

namespace BalancedData
variable (D : BalancedData d ι)

def unnorm (t : ℝ) (x : Contrast d) : Mat ι := t • (1 : Mat ι) + D.gamma x

theorem unnorm_hermitian (t : ℝ) (x : Contrast d) :
    (D.unnorm t x)ᴴ = D.unnorm t x := by
  simp [unnorm, Matrix.conjTranspose_add, Matrix.conjTranspose_smul, D.hermitian]

theorem unnorm_square (t : ℝ) (x : Contrast d) :
    D.unnorm t x * D.unnorm t x =
      (t ^ 2 + dot x x) • (1 : Mat ι) + (2*t) • D.gamma x := by
  unfold unnorm
  simp only [add_mul, mul_add, smul_mul_smul_comm, smul_mul_assoc, mul_smul_comm,
    one_mul, mul_one, D.square]
  module

/-- The explicit positive sum-of-squares identity. -/
theorem positive_certificate (t : ℝ) (x : Contrast d) :
    (2*t) • D.unnorm t x =
      (D.unnorm t x)ᴴ * D.unnorm t x +
        (t^2-dot x x) • (1 : Mat ι) := by
  rw [D.unnorm_hermitian, D.unnorm_square]
  unfold unnorm
  module

theorem unnorm_psd_of_cone (t : ℝ) (x : Contrast d)
    (ht : 0 ≤ t) (hx : dot x x ≤ t ^ 2) : (D.unnorm t x).PosSemidef := by
  by_cases hz : t = 0
  · subst t
    have hxx : dot x x = 0 := le_antisymm (by simpa using hx) (dot_self_nonneg x)
    rw [dot_self_eq_zero hxx]
    simpa [unnorm] using (Matrix.PosSemidef.zero : (0 : Mat ι).PosSemidef)
  · have htp : 0 < 2*t := by positivity
    have hsum :
        ((D.unnorm t x)ᴴ * D.unnorm t x +
          (t^2-dot x x) • (1 : Mat ι)).PosSemidef :=
      (Matrix.posSemidef_conjTranspose_mul_self _).add
        (Matrix.PosSemidef.one.smul (sub_nonneg.mpr hx))
    rw [← D.positive_certificate] at hsum
    have h := hsum.smul (inv_nonneg.mpr htp.le)
    rw [smul_smul, inv_mul_cancel₀ (ne_of_gt htp), one_smul] at h
    exact h

/-- The square of the complementary probe, written separately to avoid rewrite loops. -/
theorem minus_square (s : ℝ) (x : Contrast d) :
    (s • (1 : Mat ι) - D.gamma x) * (s • (1 : Mat ι) - D.gamma x) =
      (s^2 + dot x x) • (1 : Mat ι) - (2*s) • D.gamma x := by
  simp only [sub_mul, mul_sub, smul_mul_smul_comm, smul_mul_assoc,
    mul_smul_comm, one_mul, mul_one, D.square]
  module

theorem congruence_trace (A : Mat ι) (s : ℝ) (x : Contrast d) :
    tr ((s • (1 : Mat ι) - D.gamma x) * A *
        (s • (1 : Mat ι) - D.gamma x)) =
      (s^2 + dot x x) * tr A - 2*s * D.moment A x := by
  let B : Mat ι := s • 1 - D.gamma x
  change tr (B * A * B) = _
  have hc : tr (B * A * B) = tr (A * (B * B)) := by
    rw [tr_mul_cycle, tr_mul_comm (B*B) A]
  rw [hc]
  dsimp [B]
  rw [D.minus_square, mul_sub, mul_smul_comm, mul_smul_comm, mul_one,
    tr_sub, tr_smul, tr_smul]
  rfl

/-- Every positive carrier state reduces to a point of the reconstructed cone. -/
theorem q_cone {A : Mat ι} (hA : A.PosSemidef) : Cone (D.q A) := by
  let t : ℝ := tr A
  let z : Contrast d := (D.q A).2
  let w : ℝ := dot z z
  have ht : 0 ≤ t := tr_nonneg_of_psd hA
  have hw : 0 ≤ w := dot_self_nonneg z
  have hineq (s : ℝ) : 0 ≤ (s^2+w)*t - 2*s*w := by
    let B : Mat ι := s • 1 - D.gamma z
    have hB : Bᴴ = B := by
      simp [B, Matrix.conjTranspose_sub, Matrix.conjTranspose_smul, D.hermitian]
    have hc := hA.conjTranspose_mul_mul_same B
    rw [hB] at hc
    have hh := tr_nonneg_of_psd hc
    change 0 ≤ tr ((s • (1 : Mat ι) - D.gamma z) * A *
      (s • (1 : Mat ι) - D.gamma z)) at hh
    rw [D.congruence_trace, D.moment_eq_dot] at hh
    exact hh
  change 0 ≤ t ∧ w ≤ t^2
  refine ⟨ht, ?_⟩
  by_cases hz : t = 0
  · have hh := hineq 1
    rw [hz] at hh ⊢
    linarith
  · have hpos : 0 < t := lt_of_le_of_ne ht (Ne.symm hz)
    have hh := hineq t
    by_contra hn
    have hneg := mul_neg_of_pos_of_neg hpos (sub_neg.mpr (lt_of_not_ge hn))
    nlinarith only [hh, hneg]

variable [Nonempty ι]

/-- Encoding is positive exactly on the operational cone. -/
theorem Phi_psd_iff (z : Boundary d) : (D.Phi z).PosSemidef ↔ Cone z := by
  constructor
  · intro h
    simpa only [D.q_Phi] using D.q_cone h
  · rintro ⟨ht, hx⟩
    exact (D.unnorm_psd_of_cone z.1 z.2 ht hx).smul
      (inv_nonneg.mpr (card_pos (ι := ι)).le)

theorem unnorm_psd_iff (t : ℝ) (x : Contrast d) :
    (D.unnorm t x).PosSemidef ↔ Cone (t,x) := by
  constructor
  · intro h
    apply (D.Phi_psd_iff (t,x)).mp
    exact h.smul (inv_nonneg.mpr (card_pos (ι := ι)).le)
  · rintro ⟨ht,hx⟩
    exact D.unnorm_psd_of_cone t x ht hx

/-- The valid affine effects are precisely the operator effects in [0,I] within the span. -/
theorem validEffect_iff (e : Boundary d) :
    ValidEffect e ↔ (D.effectMatrix e).PosSemidef ∧
      ((1 : Mat ι) - D.effectMatrix e).PosSemidef := by
  have hE : D.effectMatrix e = D.unnorm e.1 e.2 := rfl
  have hC : (1 : Mat ι) - D.effectMatrix e = D.unnorm (1-e.1) (-e.2) := by
    unfold effectMatrix unnorm
    rw [map_neg]
    module
  rw [hC, hE, D.unnorm_psd_iff, D.unnorm_psd_iff]
  unfold ValidEffect Cone
  simp only [dot_neg_neg]
  constructor <;> intro h
  · exact ⟨⟨h.1,h.2.2.1⟩,⟨sub_nonneg.mpr h.2.1,h.2.2.2⟩⟩
  · exact ⟨h.1.1,sub_nonneg.mp h.2.1,h.1.2,h.2.2⟩

theorem luders_psd (v : Contrast d) {A : Mat ι} (hA : A.PosSemidef) :
    (D.luders v A).PosSemidef := by
  unfold luders
  simpa only [D.proj_hermitian] using hA.conjTranspose_mul_mul_same (D.proj v)

include D in
theorem T_cone (v : Contrast d) (hv : dot v v = 1) (z : Boundary d)
    (hz : Cone z) : Cone (T v z) := by
  have h := D.luders_psd v ((D.Phi_psd_iff z).mpr hz)
  have h' := D.q_cone h
  rw [D.q_luders v hv, D.q_Phi] at h'
  exact h'

include D in
theorem weight_nonneg (v : Contrast d) (hv : dot v v = 1) (z : Boundary d)
    (hz : Cone z) : 0 ≤ weight v z :=
  (D.T_cone v hv z hz).1

theorem binary_weight_sum (v : Contrast d) (z : Boundary d) :
    weight v z + weight (-v) z = z.1 := by
  simp [weight, dot]
  ring

end BalancedData

/-- A mass effect and the coordinate half-effects already separate the states.
No assertion about positivity of arbitrary terminal effect labels is needed for the
algebraic protocol theorem; this lemma identifies a separating valid subset. -/
theorem valid_effects_separate {d : Nat} (z w : Boundary d)
    (h : ∀ e : Boundary d, ValidEffect e → BalancedData.boundaryObserve e z =
      BalancedData.boundaryObserve e w) : z = w := by
  have hm := h (1, 0) (by simp [ValidEffect, dot])
  have hmass : z.1 = w.1 := by simpa [BalancedData.boundaryObserve] using hm
  apply Prod.ext hmass
  funext i
  have he : ValidEffect ((1 / 2 : ℝ), (1 / 2 : ℝ) • axis i) := by
    unfold ValidEffect
    rw [dot_smul_left, dot_smul_right, dot_axis_right]
    simp [axis, Pi.single_apply]
    <;> norm_num
  have hh := h ((1 / 2 : ℝ), (1 / 2 : ℝ) • axis i) he
  simp only [BalancedData.boundaryObserve, dot_smul_right, dot_axis_right, hmass] at hh
  linarith

end
end Obelisk.Substrate.CliffordCarrier
