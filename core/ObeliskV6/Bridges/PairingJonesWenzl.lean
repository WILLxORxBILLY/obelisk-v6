import Obelisk.Readings.Pairing.PairingIsingDiagramAction

/-!
# The exact three-strand Jones-Wenzl kernel

Lean core only. **Forced kernel identity at the stated Ising parameter `δ² = 2`:** the five-term three-strand Jones–Wenzl combination vanishes on every `A₃` charge-sector path space.

The generators are actual cup-cap terms in the independent planar presentation.
Their five-term span acts with a one-dimensional kernel in every A3 charge
sector. The kernel generator is I-delta*(e1+e2)+e1*e2+e2*e1.
Its vanishing action does not by itself assert nonzero abstract diagram class.
-/

namespace ObeliskV6.Bridges.PairingJonesWenzl

open Obelisk.Readings.Pairing.PairingIsing
open Obelisk.Readings.Pairing.PairingIsing.Scalar
open Obelisk.Readings.Pairing.PairingIsing.Charges
open Obelisk.Readings.Pairing.PairingIsing.PathMaps
open Obelisk.Readings.Pairing.PairingIsing.Diagrams

def e1Term : Term 3 3 := .comp (.cup 1 0) (.cap 1 0)
def e2Term : Term 3 3 :=
  .comp (.cup 1 (0 : Fin 1).succ) (.cap 1 (0 : Fin 1).succ)

def f3Term : Term 3 3 :=
  .add (.add (.identity 3) (.scale (-delta) (.add e1Term e2Term)))
    (.add (.comp e1Term e2Term) (.comp e2Term e1Term))

def f3Diagram : Diagram 3 3 := ofTerm f3Term

theorem eval_f3 {a b : Charge} (f : Vec 3 a b) : eval f3Term f = zeroVec := by
  funext p
  cases p with
  | cons h₁ p =>
    cases p with
    | cons h₂ p =>
      cases p with
      | cons h₃ p =>
        cases p
        cases h₁ <;> cases h₂ <;> cases h₃
        all_goals
          simp only [f3Term, e1Term, e2Term, eval, cup_zero, cap_zero, cup_succ, cap_succ,
            cupHead_cons2, capHead_apply, neighborSum, cupWeight, capWeight,
            addVec, scaleVec, zeroVec, dite_true, dite_false, reduceCtorEq]
          have hd := delta_inv
          have hs := delta_sq
          have ht := twice_invDelta
          grind

theorem act_f3 {a b : Charge} (f : Vec 3 a b) : act f3Diagram f = zeroVec :=
  eval_f3 f

@[ext] structure Coefficients where
  unitCoeff : Scalar
  first : Scalar
  second : Scalar
  forward : Scalar
  backward : Scalar
  deriving DecidableEq, Repr

def kernelCoefficients (t : Scalar) : Coefficients :=
  ⟨t, -delta * t, -delta * t, t, t⟩

def combinationTerm (c : Coefficients) : Term 3 3 :=
  .add (.scale c.unitCoeff (.identity 3))
    (.add (.scale c.first e1Term)
      (.add (.scale c.second e2Term)
        (.add (.scale c.forward (.comp e1Term e2Term))
          (.scale c.backward (.comp e2Term e1Term)))))

def combinationDiagram (c : Coefficients) : Diagram 3 3 := ofTerm (combinationTerm c)

/-- Kernel coefficients are scalar multiples of f3 already in the syntactic category. -/
theorem kernelCoefficients_related (t : Scalar) :
    Related (combinationTerm (kernelCoefficients t)) (.scale t f3Term) := by
  apply Related.symm
  have hc : t * (-delta) = -delta * t := by grind
  have hleft :
      Related (.scale t (.add (.identity 3) (.scale (-delta) (.add e1Term e2Term))))
        (.add (.scale t (.identity 3))
          (.add (.scale (-delta * t) e1Term) (.scale (-delta * t) e2Term))) := by
    apply Related.trans (Related.scale_add t _ _)
    apply Related.add_congr (Related.refl _)
    apply Related.trans (Related.scale_scale t (-delta) _)
    rw [hc]
    exact Related.scale_add (-delta * t) _ _
  have hright := Related.scale_add t (.comp e1Term e2Term) (.comp e2Term e1Term)
  apply Related.trans (Related.scale_add t _ _)
  apply Related.trans (Related.add_congr hleft hright)
  apply Related.trans (Related.add_assoc _ _ _)
  exact Related.add_congr (Related.refl _) (Related.add_assoc _ _ _)

theorem kernelCoefficients_diagram (t : Scalar) :
    combinationDiagram (kernelCoefficients t) = scaleDiagram t f3Diagram :=
  Quotient.sound (kernelCoefficients_related t)

theorem eval_kernelCoefficients {a b : Charge} (t : Scalar) (f : Vec 3 a b) :
    eval (combinationTerm (kernelCoefficients t)) f = scaleVec t (eval f3Term f) := by
  funext p
  simp only [combinationTerm, kernelCoefficients, f3Term, eval, addVec, scaleVec]
  grind

theorem kernelCoefficients_vanish {a b : Charge} (t : Scalar) (f : Vec 3 a b) :
    eval (combinationTerm (kernelCoefficients t)) f = zeroVec := by
  rw [eval_kernelCoefficients, eval_f3]
  funext p
  simp only [scaleVec, zeroVec]
  grind

def firstPath : Path 3 .one .sigma :=
  .cons .one_sigma (.cons .sigma_one (.cons .one_sigma (.nil .sigma)))

def secondPath : Path 3 .one .sigma :=
  .cons .one_sigma (.cons .sigma_psi (.cons .psi_sigma (.nil .sigma)))

def firstProbe : Vec 3 .one .sigma :=
  fun
  | .cons _ (.cons (b := c) _ _) => if c = .one then 1 else 0

def secondProbe : Vec 3 .one .sigma :=
  fun
  | .cons _ (.cons (b := c) _ _) => if c = .psi then 1 else 0

theorem combination_firstPath (c : Coefficients) (f : Vec 3 .one .sigma) :
    eval (combinationTerm c) f firstPath =
      (c.unitCoeff + delta * c.first + invDelta * c.second + c.forward + c.backward) *
          f firstPath +
        (invDelta * c.second + c.forward) * f secondPath := by
  simp only [combinationTerm, e1Term, e2Term, eval, firstPath, secondPath,
    cup_zero, cap_zero, cup_succ, cap_succ, cupHead_cons2, capHead_apply,
    neighborSum, cupWeight, capWeight, addVec, scaleVec, dite_true, dite_false, reduceCtorEq]
  have hd := delta_inv
  have hs := delta_sq
  have ht := twice_invDelta
  grind

theorem combination_secondPath (c : Coefficients) (f : Vec 3 .one .sigma) :
    eval (combinationTerm c) f secondPath =
      (invDelta * c.second + c.backward) * f firstPath +
        (c.unitCoeff + invDelta * c.second) * f secondPath := by
  simp only [combinationTerm, e1Term, e2Term, eval, firstPath, secondPath,
    cup_zero, cap_zero, cup_succ, cap_succ, cupHead_cons2, capHead_apply,
    neighborSum, cupWeight, capWeight, addVec, scaleVec, dite_true, dite_false, reduceCtorEq]
  have hd := delta_inv
  have hs := delta_sq
  have ht := twice_invDelta
  grind

/-- The one-to-sigma sector already detects the entire five-coefficient kernel. -/
theorem one_sigma_kernel (c : Coefficients) :
    (∀ f : Vec 3 .one .sigma, eval (combinationTerm c) f = zeroVec) ↔
      c = kernelCoefficients c.unitCoeff := by
  constructor
  · intro h
    have h00 := congrFun (h firstProbe) firstPath
    have h01 := congrFun (h secondProbe) firstPath
    have h10 := congrFun (h firstProbe) secondPath
    have h11 := congrFun (h secondProbe) secondPath
    rw [combination_firstPath] at h00 h01
    rw [combination_secondPath] at h10 h11
    simp only [firstProbe, secondProbe, firstPath, secondPath,
      reduceCtorEq, ite_true, ite_false, zeroVec] at h00 h01 h10 h11
    have hd := delta_inv
    have hs := delta_sq
    have ht := twice_invDelta
    apply Coefficients.ext
    · rfl
    · change c.first = -delta * c.unitCoeff
      grind
    · change c.second = -delta * c.unitCoeff
      grind
    · change c.forward = c.unitCoeff
      grind
    · change c.backward = c.unitCoeff
      grind
  · intro h f
    rw [h]
    exact kernelCoefficients_vanish c.unitCoeff f

/-- Exact local kernel across all charges; the scalar multiple is uniquely fixed. -/
theorem exact_local_kernel (c : Coefficients) :
    (∀ (a b : Charge) (f : Vec 3 a b), eval (combinationTerm c) f = zeroVec) ↔
      c = kernelCoefficients c.unitCoeff := by
  constructor
  · intro h
    exact (one_sigma_kernel c).mp (h .one .sigma)
  · intro h a b f
    rw [h]
    exact kernelCoefficients_vanish c.unitCoeff f

theorem exact_local_kernel_exists (c : Coefficients) :
    (∀ (a b : Charge) (f : Vec 3 a b), eval (combinationTerm c) f = zeroVec) ↔
      ∃ t : Scalar, c = kernelCoefficients t := by
  rw [exact_local_kernel]
  constructor
  · intro h
    exact ⟨c.unitCoeff, h⟩
  · rintro ⟨t, rfl⟩
    rfl

/-- The same exact kernel statement for the well-defined quotient diagram action. -/
theorem exact_local_diagram_kernel (c : Coefficients) :
    (∀ (a b : Charge) (f : Vec 3 a b), act (combinationDiagram c) f = zeroVec) ↔
      c = kernelCoefficients c.unitCoeff :=
  exact_local_kernel c

end ObeliskV6.Bridges.PairingJonesWenzl
