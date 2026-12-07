import Obelisk.Deep.Breakthrough

/-!
# W4 attack scratch on D01 (G3.lean). PROPOSED research audit, NOT Obelisk theory.

G3 has no built .olean (and `lake build` is forbidden), so the needed G3 definitions are
restated here verbatim (`carve`, `Couple`, `lor`).

1. The strict "beyond the surface" hypothesis of `couple_iff_lorentz` is necessary: a surface place
   satisfies the Lorentz inequality with a beyond-surface place on its own ray, yet carves nothing.
   So the dossier's unrestricted plain sentence "couple exactly when Δθ < ψ₁ + ψ₂" fails at ψ = 0.
2. Non-vacuity of the nested regime (same direction, two departures): they couple.
3. Masked-motion invariance is a one-line set identity (tautology check).
-/

namespace Obelisk.Deep2.D01Attack

open MeasureTheory Real Obelisk Obelisk.Research Obelisk.Deep.Breakthrough

noncomputable section

def carve (p : Point) : Set Point := cone \ exprInterior {p}
def Couple (p q : Point) : Prop := (carve p ∩ carve q).Nonempty
def lor (p : Point) : ℝ := Real.sqrt (‖p.1‖ ^ 2 - (1 - p.2) ^ 2)

def pS : Point := (e0, 0)            -- on the surface at the base
def pB : Point := ((2 : ℝ) • e0, 0)  -- beyond the surface on the same ray
def qN : Point := ((6 / 5 : ℝ) • e0, 0)

lemma pS_cone : pS ∈ cone := by
  refine ⟨le_refl _, zero_le_one, ?_⟩
  show ‖e0‖ ≤ 1 - 0
  rw [norm_e0]; norm_num

/-- 1. The Lorentz inequality holds, yet the two do not couple (the surface place carves nothing). -/
theorem surface_breaks_plain_law :
    (1 - pS.2) * (1 - pB.2) - inner ℝ pS.1 pB.1 < lor pS * lor pB ∧ ¬ Couple pS pB := by
  refine ⟨?_, ?_⟩
  · have h0 : 0 ≤ lor pS * lor pB := mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    have hi : inner ℝ pS.1 pB.1 = 2 := by
      show inner ℝ e0 ((2 : ℝ) • e0) = 2
      rw [real_inner_smul_right, real_inner_self_eq_norm_sq, norm_e0]; norm_num
    rw [hi]
    show (1 - (0:ℝ)) * (1 - 0) - 2 < _
    linarith
  · rintro ⟨w, hw, -⟩
    rw [carve, mem_carved_single] at hw
    exact absurd (cone_accepts hw.1 pS_cone) (not_le.mpr hw.2)

/-- 2. Nested regime instance: same direction, both beyond the surface; the rim point opposite
their direction is opposed by both. -/
theorem nested_instance : Couple pB qN := by
  have hc : (((-1 : ℝ) • e0, (0 : ℝ)) : Point) ∈ cone := by
    refine ⟨le_refl _, zero_le_one, ?_⟩
    show ‖(-1 : ℝ) • e0‖ ≤ 1 - 0
    rw [norm_smul, norm_e0]; norm_num
  refine ⟨((-1 : ℝ) • e0, 0), ?_, ?_⟩
  · rw [carve, mem_carved_single]
    refine ⟨hc, ?_⟩
    show inner ℝ ((-1 : ℝ) • e0) ((2 : ℝ) • e0) + (1 - 0) * (1 - 0) < 0
    rw [real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq, norm_e0]; norm_num
  · rw [carve, mem_carved_single]
    refine ⟨hc, ?_⟩
    show inner ℝ ((-1 : ℝ) • e0) ((6 / 5 : ℝ) • e0) + (1 - 0) * (1 - 0) < 0
    rw [real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq, norm_e0]; norm_num

/-- 3. Masking invariance is immediate from the definition (`Masked p q := carve p ⊆ carve q`). -/
example {p q : Point} (h : carve p ⊆ carve q) : carve p ∪ carve q = carve q :=
  Set.union_eq_right.mpr h

end

end Obelisk.Deep2.D01Attack

#print axioms Obelisk.Deep2.D01Attack.surface_breaks_plain_law
#print axioms Obelisk.Deep2.D01Attack.nested_instance
