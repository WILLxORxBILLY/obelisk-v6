import ObeliskV6.Bridges.PairingIntervalReduction
import ObeliskV6.Bridges.PairingDiagramBending
import ObeliskV6.Bridges.PairingPlanarUniversal

/-!
# All-size planar completeness of the Ising path action

Lean core only. **Forced completeness theorem (no new choice beyond `PairingIsingDiagramAction` and `PairingPlanarIdeal`):** kernel of the all-sector `A₃` path action equals the `f₃` planar ideal.

For every pair of endpoint counts, two diagrams have the same action in all
charge sectors exactly when their difference belongs to the independently
generated planar f3 ideal. The vacuum kernel theorem is proved by syntactic
cup normalization, the bent local f3 relation, and interval independence.
Syntactic bending supplies the passage to arbitrary rectangular morphisms.

The scalars, path action, and planar presentation are the existing exact
core-only ones. No completeness hypothesis or extra axiom is assumed here.
-/

namespace ObeliskV6.Bridges.PairingPlanarCompleteness

open Obelisk.Readings.Pairing.PairingIsing
open Obelisk.Readings.Pairing.PairingIsing.Charges
open Obelisk.Readings.Pairing.PairingIsing.PathMaps
open Obelisk.Readings.Pairing.PairingIsing.Diagrams
open ObeliskV6.Bridges.PairingDiagramState
open ObeliskV6.Bridges.PairingDiagramBending
open ObeliskV6.Bridges.PairingPlanarIdeal

/-- The kernel of the concrete action is the planar ideal, for every rectangular size. -/
theorem kernel_iff_planar_ideal {n m : Nat} (d : Term n m) :
    ActsZero d ↔ InIdeal d := by
  constructor
  · intro h
    apply kernel_from_vacuum (fun k t ht => ?_) d h
    exact (PairingIntervalReduction.vacuum_kernel k t).mpr
      (ht .one .one initialState)
  · intro h a b f
    exact ideal_acts_zero h f

def differenceTerm {n m : Nat} (d e : Term n m) : Term n m :=
  .add d (.scale (-1) e)

theorem difference_actsZero_iff {n m : Nat} (d e : Term n m) :
    ActsZero (differenceTerm d e) ↔
      ∀ (a b : Charge) (f : Vec n a b), eval d f = eval e f := by
  constructor
  · intro h a b f
    funext p
    have hp := congrFun (h a b f) p
    change eval d f p + (-1 : Scalar) * eval e f p = 0 at hp
    grind
  · intro h a b f
    funext p
    change eval d f p + (-1 : Scalar) * eval e f p = 0
    rw [h a b f]
    grind

/-- Equality of the actual operators is precisely the independently generated congruence. -/
theorem eval_eq_iff_EqMod {n m : Nat} (d e : Term n m) :
    (∀ (a b : Charge) (f : Vec n a b), eval d f = eval e f) ↔ EqMod d e := by
  rw [eqMod_iff_difference_ideal]
  exact (difference_actsZero_iff d e).symm.trans
    (kernel_iff_planar_ideal (differenceTerm d e))

/-- The requested difference-ideal criterion on arbitrary cup-cap expressions. -/
theorem term_planar_completeness {n m : Nat} (d e : Term n m) :
    (∀ (a b : Charge) (f : Vec n a b), eval d f = eval e f) ↔
      InIdeal (differenceTerm d e) :=
  (difference_actsZero_iff d e).symm.trans
    (kernel_iff_planar_ideal (differenceTerm d e))

/-- Ideal membership is independent of the chosen representative in the base diagram quotient. -/
def DiagramInIdeal {n m : Nat} (d : Diagram n m) : Prop :=
  Quotient.liftOn d InIdeal (fun _ _ h => propext
    ⟨fun hd => EqMod.trans (EqMod.symm (EqMod.ofRelated h)) hd,
      fun he => EqMod.trans (EqMod.ofRelated h) he⟩)

theorem diagramInIdeal_ofTerm {n m : Nat} (d : Term n m) :
    DiagramInIdeal (ofTerm d) ↔ InIdeal d := Iff.rfl

def differenceDiagram {n m : Nat} (d e : Diagram n m) : Diagram n m :=
  addDiagram d (scaleDiagram (-1) e)

theorem differenceDiagram_ofTerm {n m : Nat} (d e : Term n m) :
    differenceDiagram (ofTerm d) (ofTerm e) = ofTerm (differenceTerm d e) := rfl

/-- All-size planar completeness, on the original diagram quotient and all charge sectors. -/
theorem planar_completeness {n m : Nat} (d e : Diagram n m) :
    (∀ (a b : Charge) (f : Vec n a b), act d f = act e f) ↔
      DiagramInIdeal (differenceDiagram d e) := by
  refine Quotient.inductionOn₂ d e ?_
  intro d e
  exact term_planar_completeness d e

theorem diagram_kernel_iff {n m : Nat} (d : Diagram n m) :
    (∀ (a b : Charge) (f : Vec n a b), act d f = zeroVec) ↔ DiagramInIdeal d := by
  refine Quotient.inductionOn d ?_
  intro d
  exact kernel_iff_planar_ideal d

/-- The generated planar ideal is proper: it does not contain the empty identity. -/
theorem identity_zero_not_inIdeal : ¬ InIdeal (.identity 0) := by
  intro h
  have hz := congrFun (ideal_acts_zero h initialState) (Path.nil .one)
  change (1 : Scalar) = 0 at hz
  exact (by decide +kernel : (1 : Scalar) ≠ 0) hz

end ObeliskV6.Bridges.PairingPlanarCompleteness
