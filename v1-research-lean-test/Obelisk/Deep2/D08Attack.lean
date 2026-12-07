import Obelisk.Deep.Breakthrough
import Obelisk.Core

/-!
# PASS 2, wave 4: attack on finalist D08 (scratch). NOT Obelisk theory.

Two counter-checks against D08's framing.

1. `void_space_positive_gap`, `H1_without_any_expression`: in the APPROVED encoding (Residual.lean
   `StateSpace`, A5–A8; drawing rule open), a moment with nothing expressed may carry a state space
   with a strictly positive gap (the cylinder; A6 is vacuous for the empty configuration). So
   Core.lean's `H1_SurfaceAsymptoticLimit` over all moments does NOT force "no void moment"; the
   collapse `gap(∅) = 0` and D08's `H1_all = H1_E ∧ NoVoid` are properties of the hull/shadow
   CANDIDATES, not of the encoding.

2. `carry_forward_neutral`: a void-record convention that depends on the previous record
   ("show the last gap") meets the neutrality test used in `EC_unique` (every cessation window
   reads L3 ∈ {none, 0}); it reads a measured zero. `EC_unique` is unique only among
   conventions that are a single constant `c : Option ℝ`.
-/

namespace Obelisk.Deep2.D08Attack

open MeasureTheory Real Obelisk

noncomputable section

/-- The cylinder as a state space: admissible under A5, A7, A8 (and A6 vacuously for ∅). -/
def cylSpace : StateSpace where
  carrier := cylinder
  measurable := cylinder_isClosed.measurableSet
  cone_subset := cone_subset_cylinder
  slab := fun p hp => ⟨hp.1, hp.2.1⟩
  finite := by rw [volume_cylinder]; exact ENNReal.ofReal_ne_top

theorem void_space_positive_gap : 0 < cylSpace.residualVolume := by
  unfold StateSpace.residualVolume
  show 0 < (volume cylinder).toReal - π / 3
  rw [volume_cylinder, ENNReal.toReal_ofReal Real.pi_pos.le]
  linarith [Real.pi_pos]

/-- With every moment void (config constantly ∅, so A6 holds vacuously) and the cylinder as the
state space at every moment, Core.lean's H1 holds. H1 over all moments does not force expression
unless a candidate drawing rule is imposed. -/
theorem H1_without_any_expression {M Ex : Type*} :
    (∀ (s : M), ∀ e ∈ (fun _ => (∅ : Set Ex)) s, False) ∧
    H1_SurfaceAsymptoticLimit (fun (_ : M) => cylSpace.residualVolume) :=
  ⟨fun _ _ he => he, fun _ => void_space_positive_gap⟩

/-- A history-dependent void record ("show the previous gap") makes every cessation window read
L3 = 0 under every normalization: it passes the neutrality test of `EC_unique` without being
`none`. -/
theorem carry_forward_neutral {M Ax : Type*} [LinearOrder M] (n : Normalization)
    (W : WindowData M Ax) (g : ℝ) (h0 : W.gapStart = some g) (h1 : W.gapStop = W.gapStart) :
    W.L3 n = some 0 := by
  rw [WindowData.L3_eq_zero_iff]
  unfold WindowData.rawChange
  rw [h1, h0]; simp

end

end Obelisk.Deep2.D08Attack

#print axioms Obelisk.Deep2.D08Attack.void_space_positive_gap
#print axioms Obelisk.Deep2.D08Attack.H1_without_any_expression
#print axioms Obelisk.Deep2.D08Attack.carry_forward_neutral
