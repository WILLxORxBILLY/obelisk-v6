import Obelisk.Readings.Pairing.PairingIsingPathMaps
import Obelisk.Readings.Pairing.PairingIsingEndpoints
import Obelisk.Readings.Pairing.PairingIsingPathCoordinates
import Obelisk.Readings.Pairing.PairingIsingDiagramAction

/-!
# The vacuum coordinate model inside the endpoint-charge path model

The all-charge maps retain the nonvacuum sectors lost by a fixed-vacuum
restriction. At two endpoints the normalized complementary cup-cap map
vanishes in the vacuum sector and acts as the identity in the psi sector.
Lean core only. **Stated choice:** embeds the vacuum Boolean-cube coordinates of
`PairingIsingEndpoints` into the `(1, σ)` / `(1, 1)` `A₃` endpoint-charge sectors of
`PairingIsingPathMaps`. The coordinate joins below identify the original leading-bit operators with
the new maps after retaining both endpoint charges.
-/

namespace ObeliskV6.Bridges.PairingIsingSectorJoin

open Obelisk.Readings.Pairing.PairingIsing
open Obelisk.Readings.Pairing.PairingIsing.Scalar
open Obelisk.Readings.Pairing.PairingIsing.Charges
open Obelisk.Readings.Pairing.PairingIsing.PathMaps

def vacuumPath : Path 2 .one .one :=
  .cons .one_sigma (.cons .sigma_one (.nil .one))

def psiPath : Path 2 .one .psi :=
  .cons .one_sigma (.cons .sigma_psi (.nil .psi))

theorem vacuumPath_unique (p : Path 2 .one .one) : p = vacuumPath := by
  cases p with
  | cons h p =>
    cases h
    cases p with
    | cons k q =>
      cases q
      rfl

theorem psiPath_unique (p : Path 2 .one .psi) : p = psiPath := by
  cases p with
  | cons h p =>
    cases h
    cases p with
    | cons k q =>
      cases q
      rfl

def twoCupCap {a b : Charge} (f : Vec 2 a b) : Vec 2 a b :=
  cup (0 : Fin 1) (cap (0 : Fin 1) f)

def twoComplement {a b : Charge} (f : Vec 2 a b) : Vec 2 a b :=
  fun p => f p - invDelta * twoCupCap f p

theorem twoCupCap_vacuum (f : Vec 2 .one .one) :
    twoCupCap f = scaleVec delta f := by
  funext p
  rw [vacuumPath_unique p]
  simp only [twoCupCap, cup_zero, cap_zero, vacuumPath, cupHead_return,
    capHead, neighborSum, capWeight, cupWeight, scaleVec]
  grind

theorem twoCupCap_psi (f : Vec 2 .one .psi) :
    twoCupCap f = zeroVec := by
  funext p
  rw [psiPath_unique p]
  simp [twoCupCap, psiPath, cupHead, zeroVec]

/-- The old two-endpoint vacuum restriction loses this complementary map. -/
theorem twoComplement_vacuum (f : Vec 2 .one .one) :
    twoComplement f = zeroVec := by
  funext p
  unfold twoComplement
  rw [twoCupCap_vacuum]
  simp only [scaleVec, zeroVec]
  have h := inv_delta
  grind

/-- Retaining the psi endpoint sector makes the same map the identity. -/
theorem twoComplement_psi (f : Vec 2 .one .psi) :
    twoComplement f = f := by
  funext p
  unfold twoComplement
  rw [twoCupCap_psi]
  simp only [zeroVec]
  grind

def psiOne : Vec 2 .one .psi := fun _ => 1

/-- A concrete state witnesses that the recovered action is nonzero. -/
theorem twoComplement_psi_nonzero : twoComplement psiOne ≠ zeroVec := by
  intro h
  rw [twoComplement_psi] at h
  have he := congrArg Scalar.rat (congrFun h psiPath)
  simp [psiOne, zeroVec] at he

/-- Read a vacuum-sector path vector in the original Boolean coordinates. -/
def readVacuum (n : Nat) (f : Vec (2 * (n + 1)) .one .one) : Endpoint.QState n :=
  fun x => f (PathCoordinates.vacuumPath n x)

/-- Interpret the old Boolean vector as a vector in the full path model. -/
def liftVacuum (n : Nat) (f : Endpoint.QState n) : Vec (2 * (n + 1)) .one .one :=
  fun p => f (PathCoordinates.vacuumCube n p)

theorem readVacuum_liftVacuum (n : Nat) (f : Endpoint.QState n) :
    readVacuum n (liftVacuum n f) = f := by
  funext x
  simp only [readVacuum, liftVacuum, PathCoordinates.vacuumCube_vacuumPath]

theorem liftVacuum_readVacuum (n : Nat) (f : Vec (2 * (n + 1)) .one .one) :
    liftVacuum n (readVacuum n f) = f := by
  funext p
  simp only [readVacuum, liftVacuum, PathCoordinates.vacuumPath_vacuumCube]

/-- Leading insertion at the outer charge is exactly the old even cup. -/
theorem cup_zero_vacuum (n : Nat) (f : Vec (2 * (n + 1)) .one .one) :
    readVacuum (n + 1) (cup (0 : Fin (2 * (n + 1) + 1)) f) =
      Endpoint.evenCup (readVacuum n f) := by
  funext y
  have hp := Endpoint.prepend_head_tail y
  rw [← hp]
  unfold readVacuum
  rw [PathCoordinates.vacuumPath_prepend, cup_zero]
  cases Endpoint.head y <;> rfl

/-- Leading deletion at the outer charge is exactly the old even cap. -/
theorem cap_zero_vacuum (n : Nat) (f : Vec (2 * (n + 2)) .one .one) :
    readVacuum n (cap (0 : Fin (2 * (n + 1) + 1)) f) =
      Endpoint.evenCap (readVacuum (n + 1) f) := by
  funext x
  change capHead f (PathCoordinates.vacuumPath n x) =
    f (PathCoordinates.vacuumPath (n + 1) (Endpoint.prepend false x))
  rw [PathCoordinates.vacuumPath_prepend]
  change 1 * f (Path.cons Edge.one_sigma
    (Path.cons Edge.sigma_one (PathCoordinates.vacuumPath n x))) =
    f (Path.cons Edge.one_sigma
      (Path.cons Edge.sigma_one (PathCoordinates.vacuumPath n x)))
  grind

/-- Insertion after the first edge is exactly the old odd cup. -/
theorem cup_one_vacuum (n : Nat) (f : Vec (2 * (n + 1)) .one .one) :
    readVacuum (n + 1) (cup (⟨1, by omega⟩ : Fin (2 * (n + 1) + 1)) f) =
      Endpoint.oddCup (readVacuum n f) := by
  funext y
  have hp := Endpoint.prepend_head_tail y
  rw [← hp]
  unfold readVacuum
  rw [PathCoordinates.vacuumPath_prepend]
  rw [PathCoordinates.evenFrom_eq_cons]
  change cupHead (fun p => f (Path.cons Edge.one_sigma p))
      (Path.cons (PathCoordinates.sigmaOuter (Endpoint.head y))
        (Path.cons (PathCoordinates.outerSigma (Endpoint.head y))
          (PathCoordinates.evenTail n false (Basis.ofCube n (Endpoint.tail y))))) =
    f (PathCoordinates.evenFrom n false false (Basis.ofCube n (Endpoint.tail y)))
  change 1 * f (Path.cons Edge.one_sigma
      (PathCoordinates.evenTail n false (Basis.ofCube n (Endpoint.tail y)))) =
    f (PathCoordinates.evenFrom n false false (Basis.ofCube n (Endpoint.tail y)))
  have hf := congrArg f
    (PathCoordinates.evenFrom_eq_cons n false false (Basis.ofCube n (Endpoint.tail y)))
  rw [hf]
  change 1 * f (Path.cons Edge.one_sigma
      (PathCoordinates.evenTail n false (Basis.ofCube n (Endpoint.tail y)))) =
    f (Path.cons Edge.one_sigma
      (PathCoordinates.evenTail n false (Basis.ofCube n (Endpoint.tail y))))
  grind

/-- Deletion after the first edge is exactly the old odd cap. -/
theorem cap_one_vacuum (n : Nat) (f : Vec (2 * (n + 2)) .one .one) :
    readVacuum n (cap (⟨1, by omega⟩ : Fin (2 * (n + 1) + 1)) f) =
      Endpoint.oddCap (readVacuum (n + 1) f) := by
  funext x
  change cap (⟨1, by omega⟩ : Fin (2 * (n + 1) + 1)) f
    (PathCoordinates.evenFrom n false false (Basis.ofCube n x)) =
    invDelta * (f (PathCoordinates.vacuumPath (n + 1) (Endpoint.prepend false x)) +
      f (PathCoordinates.vacuumPath (n + 1) (Endpoint.prepend true x)))
  rw [PathCoordinates.evenFrom_eq_cons n false false (Basis.ofCube n x),
    PathCoordinates.vacuumPath_prepend, PathCoordinates.vacuumPath_prepend,
    PathCoordinates.evenFrom_eq_cons n false false (Basis.ofCube n x),
    PathCoordinates.evenFrom_eq_cons n true false (Basis.ofCube n x)]
  rfl

/-- The concrete diagram expression I - delta^{-1} Cup_0 Cap_0. -/
def complementTerm : Diagrams.Term 2 2 :=
  .add (.identity 2) (.scale (-invDelta) (.comp (.cup 0 0) (.cap 0 0)))

def complementDiagram : Diagrams.Diagram 2 2 := Diagrams.ofTerm complementTerm

/-- The recovered map is the action of an actual composed diagram class. -/
theorem act_complementDiagram {a b : Charge} (f : Vec 2 a b) :
    Diagrams.act complementDiagram f = twoComplement f := by
  change Diagrams.eval complementTerm f = twoComplement f
  funext p
  simp only [complementTerm, Diagrams.eval, addVec, scaleVec, twoComplement, twoCupCap]
  grind

theorem complementDiagram_vacuum (f : Vec 2 .one .one) :
    Diagrams.act complementDiagram f = zeroVec := by
  rw [act_complementDiagram, twoComplement_vacuum]

theorem complementDiagram_psi (f : Vec 2 .one .psi) :
    Diagrams.act complementDiagram f = f := by
  rw [act_complementDiagram, twoComplement_psi]

theorem complementDiagram_psi_nonzero :
    Diagrams.act complementDiagram psiOne ≠ zeroVec := by
  rw [act_complementDiagram]
  exact twoComplement_psi_nonzero

/-- The diagram class is nonzero although its vacuum action is zero. -/
theorem complementDiagram_nonzero :
    complementDiagram ≠ Diagrams.ofTerm (.zero 2 2) := by
  intro h
  apply complementDiagram_psi_nonzero
  rw [h]
  rfl

end ObeliskV6.Bridges.PairingIsingSectorJoin
