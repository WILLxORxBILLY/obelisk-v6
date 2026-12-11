import ObeliskV6.Bridges.PairingPlanarIdeal

/-!
# Universal characterization of the planar Jones-Wenzl ideal

Lean core only. **Forced universal property (no new choice):** any monoidal linear quotient of `PairingIsingDiagramSyntax` killing the single three-strand `f₃` element kills `PairingPlanarIdeal`.

Every placed local generator follows from the single three-strand f3 relation
by exterior identity padding. Consequently EqMod is the least linear planar
congruence extending Related and imposing f3 = 0. This characterization is
independent of every path action and makes no assumption about kernel completeness.
-/

namespace ObeliskV6.Bridges.PairingPlanarUniversal

open Obelisk.Readings.Pairing.PairingIsing
open Obelisk.Readings.Pairing.PairingIsing.Diagrams
open ObeliskV6.Bridges.PairingJonesWenzl
open ObeliskV6.Bridges.PairingDiagramShift
open ObeliskV6.Bridges.PairingPlanarIdeal

/-- An arbitrary candidate congruence with the required planar and linear closures. -/
structure PlanarCongruence where
  rel : {n m : Nat} → Term n m → Term n m → Prop
  ofRelated {n m : Nat} {d e : Term n m} : Related d e → rel d e
  refl {n m : Nat} (d : Term n m) : rel d d
  symm {n m : Nat} {d e : Term n m} : rel d e → rel e d
  trans {n m : Nat} {d e f : Term n m} : rel d e → rel e f → rel d f
  comp_congr {n m k : Nat} {d d' : Term m k} {e e' : Term n m} :
    rel d d' → rel e e' → rel (.comp d e) (.comp d' e')
  add_congr {n m : Nat} {d d' e e' : Term n m} :
    rel d d' → rel e e' → rel (.add d e) (.add d' e')
  scale_congr {n m : Nat} (z : Scalar) {d e : Term n m} :
    rel d e → rel (.scale z d) (.scale z e)
  shift_congr {n m : Nat} {d e : Term n m} : rel d e → rel (shift d) (shift e)
  rightShift_congr {n m : Nat} {d e : Term n m} :
    rel d e → rel (rightShift d) (rightShift e)
  f3_zero : rel f3Term (.zero 3 3)

/-- One generator and exterior padding imply every consecutive f3 placement. -/
theorem contains_localF3 (R : PlanarCongruence) (n : Nat) (i : Fin (n + 1)) :
    R.rel (localF3 n i) (.zero (n + 3) (n + 3)) := by
  induction n with
  | zero =>
    have hi : i = 0 := Fin.fin_one_eq_zero i
    subst i
    exact R.f3_zero
  | succ n ih =>
    refine Fin.cases ?_ (fun i => ?_) i
    · have h := R.rightShift_congr (ih 0)
      simpa only [rightShift_localF3, Fin.castSucc_zero, rightShift] using h
    · exact R.shift_congr (ih i)

/-- Minimality: no further relation is imposed beyond the stated planar ideal. -/
theorem eqMod_minimal (R : PlanarCongruence) {n m : Nat} {d e : Term n m}
    (h : EqMod d e) : R.rel d e := by
  induction h with
  | ofRelated h => exact R.ofRelated h
  | refl d => exact R.refl d
  | symm h ih => exact R.symm ih
  | trans h₁ h₂ ih₁ ih₂ => exact R.trans ih₁ ih₂
  | comp_congr hd he ihd ihe => exact R.comp_congr ihd ihe
  | add_congr hd he ihd ihe => exact R.add_congr ihd ihe
  | scale_congr z h ih => exact R.scale_congr z ih
  | local_f3 n i => exact contains_localF3 R n i

/-- EqMod itself satisfies every closure used in its universal description. -/
def generatedCongruence : PlanarCongruence where
  rel := EqMod
  ofRelated := EqMod.ofRelated
  refl := EqMod.refl
  symm := EqMod.symm
  trans := EqMod.trans
  comp_congr := EqMod.comp_congr
  add_congr := EqMod.add_congr
  scale_congr := EqMod.scale_congr
  shift_congr := shift_EqMod
  rightShift_congr := rightShift_EqMod
  f3_zero := EqMod.local_f3 0 0

/-- Equality modulo f3 is exactly what every such planar congruence must identify. -/
theorem eqMod_iff_every_planar_congruence {n m : Nat} (d e : Term n m) :
    EqMod d e ↔ ∀ R : PlanarCongruence, R.rel d e := by
  constructor
  · intro h R
    exact eqMod_minimal R h
  · intro h
    exact h generatedCongruence

/-- In particular, ideal membership is forced by precisely those closures and f3=0. -/
theorem ideal_iff_every_planar_congruence {n m : Nat} (d : Term n m) :
    InIdeal d ↔ ∀ R : PlanarCongruence, R.rel d (.zero n m) :=
  eqMod_iff_every_planar_congruence d (.zero n m)

end ObeliskV6.Bridges.PairingPlanarUniversal
