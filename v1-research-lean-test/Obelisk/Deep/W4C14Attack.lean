import Obelisk.Research

/-!
# Wave 4 attack on finalist C14 (file F6). PROPOSED research audit, NOT Obelisk theory.

F6.lean is not a built module, so the definitions used here are copied verbatim from
`Obelisk/Deep/F6.lean` (namespace `Obelisk.Deep.F6`) into the namespace `Obelisk.Deep.W4C14`.
Nothing in F6.lean is edited.

Checks:
1. `refState_no_turn`: on a reference state (period 1, the only attractor S48 rules), the total
   turn is 0 for every law and every aggregate direction. So `curie_circulation` has content only
   for period > 1, i.e. only under E1/Q1 (pending).
2. `continuous_turn_symmetry_four_poles`: under C14's own ADDED-5 definition of a symmetry
   (surjective isometry of configurations, commuting with the law, `v (R x) = c * v x`), a law
   whose aggregate directions are all non-negative mixes of the FOUR pole rays commutes with EVERY
   turn. So `finite_turn_symmetries` does not by itself show that "a finite agent's law cannot
   commute with every turn"; that reading needs an unlabelled assumption (symmetries act by
   permuting contents).
3. `chi_reflect_GL`: χ flips under the global/local mirror too, so χ distinguishes the
   orientation of the placement, not input from output in particular.
4. (not formalized here) "at least three locked RAYS" (distinct directions) needs
   `three_le_card_of_posSpans` applied to the image set; F6 states only distinct contents.
5. `records_bound_any_sequence`: the records bound is a property of the ADDED principal-argument
   total turn of ANY sequence, with no system content.
-/

namespace Obelisk.Deep.W4C14

open Complex Real Filter Topology Obelisk
open scoped ComplexConjugate

noncomputable section

/-! Verbatim copies from F6.lean -/

def totalTurn (p : ℕ) (v : ℕ → ℂ) : ℝ := ∑ k ∈ Finset.range p, arg (v (k + 1) / v k)

def SmallSteps (p : ℕ) (v : ℕ → ℂ) : Prop := ∀ k < p, arg (v (k + 1) / v k) ≠ π

def chi (p : ℕ) (v : ℕ → ℂ) : ℤ :=
  if 0 < totalTurn p v then 1 else if totalTurn p v < 0 then -1 else 0

def InConicHull {ι : Type*} (s : Finset ι) (u : ι → ℂ) (z : ℂ) : Prop :=
  ∃ c : ι → ℝ, (∀ i ∈ s, 0 ≤ c i) ∧ z = ∑ i ∈ s, (c i : ℂ) * u i

def PosSpans {ι : Type*} (s : Finset ι) (u : ι → ℂ) : Prop :=
  ∀ a : ℂ, a ≠ 0 → ∃ i ∈ s, (conj a * u i).re < 0

def orbitLoop {X : Type*} (F : X → X) (v : X → ℂ) (x : X) : ℕ → ℂ := fun k => v (F^[k] x)

def pole : Fin 4 → ℂ := ![1, I, -1, -I]

/-! ## 1. A reference state never turns (period 1) -/

theorem refState_no_turn {X : Type*} (F : X → X) (v : X → ℂ) (x : X) (hfix : F x = x) (p : ℕ) :
    totalTurn p (orbitLoop F v x) = 0 := by
  unfold totalTurn orbitLoop
  refine Finset.sum_eq_zero (fun k _ => ?_)
  rw [Function.iterate_fixed hfix, Function.iterate_fixed hfix]
  by_cases h : v x = 0
  · simp [h]
  · rw [div_self h, arg_one]

/-! ## 2. Four locked rays, yet a law commuting with every turn (ADDED-5 symmetries) -/

/-- Every point of the plane is a non-negative mix of the four pole directions. -/
theorem every_point_mix_of_poles (z : ℂ) : InConicHull Finset.univ pole z := by
  refine ⟨![max z.re 0, max z.im 0, max (-z.re) 0, max (-z.im) 0], ?_, ?_⟩
  · intro i _
    fin_cases i <;> simp
  · simp only [Fin.sum_univ_four, pole]
    apply Complex.ext
    · simp
      rcases le_total 0 z.re with h | h
      · rw [max_eq_left h, max_eq_right (by linarith)]; ring
      · rw [max_eq_right h, max_eq_left (by linarith)]; ring
    · simp
      rcases le_total 0 z.im with h | h
      · rw [max_eq_left h, max_eq_right (by linarith)]; ring
      · rw [max_eq_right h, max_eq_left (by linarith)]; ring

/-- Configurations `X = ℂ` (each read as the four-pole weights above), law `z ↦ z / 2`, aggregate
direction `id`. Every turn `z ↦ a z` (|a| = 1) is a surjective isometry commuting with the law and
equivariant on the aggregate direction; the configuration `0` is a unique attracting reference
state. All aggregate directions are mixes of only four locked rays. -/
theorem continuous_turn_symmetry_four_poles (a : Circle) :
    Function.Commute (fun z : ℂ => z / 2) (fun z => (a : ℂ) * z) ∧
    Function.Surjective (fun z : ℂ => (a : ℂ) * z) ∧
    Isometry (fun z : ℂ => (a : ℂ) * z) ∧
    (∀ z : ℂ, id ((a : ℂ) * z) = (a : ℂ) * id z) ∧
    (∀ z : ℂ, InConicHull Finset.univ pole (id z)) := by
  have ha : (a : ℂ) ≠ 0 := Circle.coe_ne_zero a
  refine ⟨fun z => by simp only; ring, fun w => ⟨w / a, by field_simp⟩, ?_,
    fun z => rfl, every_point_mix_of_poles⟩
  refine Isometry.of_dist_eq (fun x y => ?_)
  rw [Complex.dist_eq, Complex.dist_eq, ← mul_sub, norm_mul, Circle.norm_coe, one_mul]

/-! ## 3. χ flips under the global/local mirror as well -/

theorem chi_reflect_GL (p : ℕ) (v : ℕ → ℂ) (hs : SmallSteps p v) :
    chi p (fun k => - conj (v k)) = - chi p v := by
  have hT : totalTurn p (fun k => - conj (v k)) = - totalTurn p v := by
    unfold totalTurn
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl (fun k hk => ?_)
    rw [neg_div_neg_eq, ← map_div₀, arg_conj, if_neg (hs k (Finset.mem_range.mp hk))]
  unfold chi
  rw [hT]
  split_ifs <;> first | rfl | (exfalso; linarith)

/-! ## 5. The records bound holds for any sequence with SmallSteps -/

theorem records_bound_any_sequence (p : ℕ) (v : ℕ → ℂ) (hs : SmallSteps p v) (hp : 0 < p) :
    |totalTurn p v| < p * π := by
  unfold totalTurn
  calc |∑ k ∈ Finset.range p, arg (v (k + 1) / v k)|
      ≤ ∑ k ∈ Finset.range p, |arg (v (k + 1) / v k)| := Finset.abs_sum_le_sum_abs _ _
    _ < ∑ k ∈ Finset.range p, π := by
        apply Finset.sum_lt_sum_of_nonempty
        · exact ⟨0, Finset.mem_range.mpr hp⟩
        · intro k hk
          exact abs_lt.mpr ⟨neg_pi_lt_arg _,
            lt_of_le_of_ne (arg_le_pi _) (hs k (Finset.mem_range.mp hk))⟩
    _ = p * π := by simp

end

end Obelisk.Deep.W4C14

#print axioms Obelisk.Deep.W4C14.refState_no_turn
#print axioms Obelisk.Deep.W4C14.every_point_mix_of_poles
#print axioms Obelisk.Deep.W4C14.continuous_turn_symmetry_four_poles
#print axioms Obelisk.Deep.W4C14.chi_reflect_GL
#print axioms Obelisk.Deep.W4C14.records_bound_any_sequence
