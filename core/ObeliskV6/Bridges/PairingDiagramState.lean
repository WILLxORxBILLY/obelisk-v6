import Obelisk.Readings.Pairing.PairingIsingPathCupCoordinates
import Obelisk.Readings.Pairing.PairingIsingDiagramEvaluation
import ObeliskV6.Bridges.PairingDiagramNormalForm
import ObeliskV6.Bridges.PairingPathInsertion
import ObeliskV6.Bridges.PairingCapWeights

/-!
# Cup diagrams produce the existing raw-pairing vectors

Every cup position is matched to the actual Boolean path coordinates and to
the actual raw insertCup operation. Induction on cup words then identifies
their vacuum action with PairingOperationalJoin.pairingState. Neither a Gram
identity nor a choice-independence hypothesis is used in this identification.
-/

namespace ObeliskV6.Bridges.PairingDiagramState

open Obelisk.Readings.Pairing.PairingIsing
open Obelisk.Readings.Pairing.PairingIsing.Scalar
open Obelisk.Readings.Pairing.PairingIsing.Charges
open Obelisk.Readings.Pairing.PairingIsing.PathMaps
open Obelisk.Readings.Pairing.PairingIsing.PathCoordinates
open Obelisk.Readings.Pairing.PairingIsing.PathCupCoordinates
open Obelisk.Readings.Pairing.PairingIsing.Coordinates
open ObeliskV6.Bridges.PairingGram
open ObeliskV6.Bridges.PairingOperationalJoin
open ObeliskV6.Bridges.PairingCapSurgery
open ObeliskV6.Bridges.PairingPathEvaluation
open ObeliskV6.Bridges.PairingPathInsertion
open ObeliskV6.Bridges.PairingCapWeights
open ObeliskV6.Bridges.PairingIntervalLists
open ObeliskV6.Bridges.PairingDiagramNormalForm

theorem anchor_vacuum (n : Nat) (x : Cube n) (i : Fin (n + 1)) :
    anchor false x i = evenBit (n + 1) x i.val := by
  refine Fin.cases ?_ (fun j => ?_) i
  · simp [anchor, evenBit]
  · have h : 0 < j.val + 1 ∧ j.val + 1 < n + 1 := by
      have hj := j.isLt
      omega
    simp only [anchor, Fin.cases_succ, Fin.val_succ, evenBit, dite_eq_left h,
      Nat.add_sub_cancel]
    rfl

theorem pairingState_shared_odd (n : Nat) (p : Pairing) (hp : isPairing p = true)
    (i : Fin (n + 1)) (hr : 2 * i.val + 2 < p.length)
    (hcup : partner p (2 * i.val + 1) = 2 * i.val + 2) (b : Bool) (x : Cube n) :
    pairingState (n + 2) p (insert i b x) =
      pairingState (n + 1) (cap p (2 * i.val + 1)) x := by
  have hc := compatible_odd_shared p hp i hr hcup b x
  have he := evenLeftCount_cap_shared p hp hr hcup
  have hodd : (2 * i.val + 1) % 2 ≠ 0 := by omega
  simp only [ite_eq_right hodd, Nat.add_zero] at he
  by_cases h : compatible (n + 1) (cap p (2 * i.val + 1)) x = true
  · have h' := hc.mpr h
    simp only [pairingState, h, h', he, ite_true]
  · have h' : ¬ compatible (n + 2) p (insert i b x) = true :=
      fun h' => h (hc.mp h')
    simp only [pairingState, ite_eq_right h, ite_eq_right h']

theorem pairingState_shared_even (n : Nat) (p : Pairing) (hp : isPairing p = true)
    (i : Fin (n + 1)) (hr : 2 * i.val + 1 < p.length)
    (hcup : partner p (2 * i.val) = 2 * i.val + 1) (b : Bool) (x : Cube n) :
    pairingState (n + 2) p (insert i b x) =
      if b = evenBit (n + 1) x i.val then
        delta * pairingState (n + 1) (cap p (2 * i.val)) x else 0 := by
  have hc := compatible_even_shared p hp i hr hcup b x
  have he := evenLeftCount_cap_shared p hp hr hcup
  have heven : (2 * i.val) % 2 = 0 := by omega
  simp only [heven, ite_true] at he
  by_cases hb : b = evenBit (n + 1) x i.val
  · rw [ite_eq_left hb]
    by_cases h : compatible (n + 1) (cap p (2 * i.val)) x = true
    · have h' := hc.mpr ⟨hb, h⟩
      simp only [pairingState, h, h', he, ite_true, Scalar.pow_succ]
      grind
    · have h' : ¬ compatible (n + 2) p (insert i b x) = true :=
        fun h' => h (hc.mp h').2
      simp only [pairingState, ite_eq_right h, ite_eq_right h']
      grind
  · rw [ite_eq_right hb]
    have h' : ¬ compatible (n + 2) p (insert i b x) = true :=
      fun h' => hb (hc.mp h').1
    simp only [pairingState, ite_eq_right h']

theorem pairingState_shared_last (n : Nat) (p : Pairing) (hp : isPairing p = true)
    (hr : 2 * (n + 1) + 1 < p.length)
    (hcup : partner p (2 * (n + 1)) = 2 * (n + 1) + 1) (b : Bool) (x : Cube n) :
    pairingState (n + 2) p (insert (⟨n, by omega⟩ : Fin (n + 1)) b x) =
      if b = false then delta * pairingState (n + 1) (cap p (2 * (n + 1))) x else 0 := by
  have hc := compatible_last_shared p hp hr hcup b x
  have he := evenLeftCount_cap_shared p hp hr hcup
  have heven : (2 * (n + 1)) % 2 = 0 := by omega
  simp only [heven, ite_true] at he
  by_cases hb : b = false
  · rw [ite_eq_left hb]
    by_cases h : compatible (n + 1) (cap p (2 * (n + 1))) x = true
    · have h' := hc.mpr ⟨hb, h⟩
      simp only [pairingState, h, h', he, ite_true, Scalar.pow_succ]
      grind
    · have h' : ¬ compatible (n + 2) p
          (insert (⟨n, by omega⟩ : Fin (n + 1)) b x) = true :=
        fun h' => h (hc.mp h').2
      simp only [pairingState, ite_eq_right h, ite_eq_right h']
      grind
  · rw [ite_eq_right hb]
    have h' : ¬ compatible (n + 2) p
        (insert (⟨n, by omega⟩ : Fin (n + 1)) b x) = true :=
      fun h' => hb (hc.mp h').1
    simp only [pairingState, ite_eq_right h']

/-- One arbitrary cup insertion agrees in the path and raw-list realizations. -/
theorem cup_insert_state (n : Nat) (p : Pairing) (hp : isPairing p = true)
    (hlen : p.length = 2 * (n + 1)) (r : Fin (2 * (n + 1) + 1))
    (f : Vec (2 * (n + 1)) .one .one)
    (hf : ∀ x : Cube n, f (vacuumPath n x) = pairingState (n + 1) p x)
    (y : Cube (n + 1)) :
    cup r f (vacuumPath (n + 1) y) =
      pairingState (n + 2) (insertCup p r.val) y := by
  have hr : r.val ≤ p.length := by have hr' := r.isLt; omega
  have hvalid := insertCup_isPairing p hp r.val hr
  have hnewlen := insertCup_length p r.val
  have hcup := partner_insertCup_left p r.val hr
  have hcap := cap_insertCup p r.val hr
  by_cases hlast : r.val = 2 * (n + 1)
  · let i : Fin (n + 1) := ⟨n, by omega⟩
    let x := remove i y
    let b := read i y
    have hy : insert i b x = y := insert_read_remove i y
    have hrEq : r = (⟨2 * (n + 1), by omega⟩ : Fin (2 * (n + 1) + 1)) := Fin.ext hlast
    have hc := cup_last_insert n false b false x f
    change cup (⟨2 * (n + 1), by omega⟩ : Fin (2 * (n + 1) + 1)) f
      (vacuumPath (n + 1) (insert i b x)) =
      (if b = false then delta * f (vacuumPath n x) else 0) at hc
    rw [← hrEq, hy, hf] at hc
    have hs := pairingState_shared_last n (insertCup p r.val) hvalid
      (by omega) (by simpa only [hlast] using hcup) b x
    have hcap' : PairingCapSurgery.cap (insertCup p r.val) (2 * (n + 1)) = p :=
      (congrArg (PairingCapSurgery.cap (insertCup p r.val)) hlast.symm).trans hcap
    rw [hcap'] at hs
    change pairingState (n + 2) (insertCup p r.val) (insert i b x) = _ at hs
    rw [hy] at hs
    exact hc.trans hs.symm
  · by_cases heven : r.val % 2 = 0
    · let i : Fin (n + 1) := ⟨r.val / 2, by have hr' := r.isLt; omega⟩
      have hri : r.val = 2 * i.val := by dsimp [i]; omega
      let x := remove i y
      let b := read i y
      have hy : insert i b x = y := insert_read_remove i y
      have hrEq : r = (⟨2 * i.val, by have hi := i.isLt; omega⟩ :
          Fin (2 * (n + 1) + 1)) := Fin.ext hri
      have hc := cup_even_insert n false false i b x f
      change cup (⟨2 * i.val, by have hi := i.isLt; omega⟩ :
        Fin (2 * (n + 1) + 1)) f
        (vacuumPath (n + 1) (insert i b x)) =
        (if b = anchor false x i then delta * f (vacuumPath n x) else 0) at hc
      rw [← hrEq, hy, anchor_vacuum, hf] at hc
      have hs := pairingState_shared_even n (insertCup p r.val) hvalid i
        (by omega) (by simpa only [hri] using hcup) b x
      rw [← hri, hcap, hy] at hs
      exact hc.trans hs.symm
    · let i : Fin (n + 1) := ⟨r.val / 2, by have hr' := r.isLt; omega⟩
      have hri : r.val = 2 * i.val + 1 := by dsimp [i]; omega
      let x := remove i y
      let b := read i y
      have hy : insert i b x = y := insert_read_remove i y
      have hrEq : r = (⟨2 * i.val + 1, by have hi := i.isLt; omega⟩ :
          Fin (2 * (n + 1) + 1)) := Fin.ext hri
      have hc := cup_odd_insert n false false i b x f
      change cup (⟨2 * i.val + 1, by have hi := i.isLt; omega⟩ :
        Fin (2 * (n + 1) + 1)) f
        (vacuumPath (n + 1) (insert i b x)) = f (vacuumPath n x) at hc
      rw [← hrEq, hy, hf] at hc
      have hs := pairingState_shared_odd n (insertCup p r.val) hvalid i
        (by omega) (by simpa only [hri, Nat.add_assoc] using hcup) b x
      rw [← hri, hcap, hy] at hs
      exact hc.trans hs.symm

/-- The empty vacuum path carries coefficient one. -/
def initialState : Vec 0 .one .one := fun _ => 1

def cupWordState {m : Nat} (w : CupWord m) : Vec (2 * m) .one .one :=
  Diagrams.eval (term w) initialState

/-- The raw state on paths, including the separately normalized empty vacuum. -/
def pairingPathState : (m : Nat) → Pairing → Vec (2 * m) .one .one
  | 0, p, _ => pairingState 0 p (fun i => Fin.elim0 i)
  | n + 1, p, q => pairingState (n + 1) p (vacuumCube n q)

/-- Every actual cup word produces exactly its raw-list state. -/
theorem cupWordState_eq {m : Nat} (w : CupWord m) :
    cupWordState w = pairingPathState m (decode w) := by
  induction w with
  | empty => rfl
  | @insert m i w ih =>
    cases m with
    | zero =>
      cases w
      have hi : i = 0 := by apply Fin.ext; have hi := i.isLt; omega
      subst i
      funext q
      cases q with
      | cons h q =>
        cases h
        cases q with
        | cons k p =>
          cases p
          cases k
          decide +kernel
    | succ n =>
      funext q
      change cup i (cupWordState w) q =
        pairingState (n + 2) (insertCup (decode w) i.val) (vacuumCube (n + 1) q)
      have hf : ∀ x : Cube n,
          cupWordState w (vacuumPath n x) = pairingState (n + 1) (decode w) x := by
        intro x
        have h := congrFun ih (vacuumPath n x)
        simpa only [pairingPathState, vacuumCube_vacuumPath] using h
      have hs := cup_insert_state n (decode w) (decode_valid w) (decode_length w)
        i (cupWordState w) hf (vacuumCube (n + 1) q)
      simpa only [vacuumPath_vacuumCube] using hs

/-- The nonempty vacuum coordinates are precisely the existing pairingState. -/
theorem cupWord_pairingState (n : Nat) (w : CupWord (n + 1)) (x : Cube n) :
    Diagrams.eval (term w) initialState (vacuumPath n x) =
      pairingState (n + 1) (decode w) x := by
  have h := congrFun (cupWordState_eq w) (vacuumPath n x)
  simpa only [cupWordState, pairingPathState, vacuumCube_vacuumPath] using h

/-- The cap-recursive encoder acts as the original raw pairing vector. -/
theorem eval_encode_pairingState (n : Nat) (p : Pairing)
    (hp : isPairing p = true) (hnc : nonCrossing p = true)
    (hlen : p.length = 2 * (n + 1)) (x : Cube n) :
    Diagrams.eval (term (encode (n + 1) p hp hnc hlen)) initialState
      (vacuumPath n x) = pairingState (n + 1) p x := by
  rw [cupWord_pairingState, decode_encode]

/-- Empty-word action agrees with the independent zero-cell normalization. -/
theorem cupWord_vacuum :
    Diagrams.eval (term CupWord.empty) initialState (Path.nil .one) =
      pairingState 0 [] (fun i => Fin.elim0 i) := rfl

end ObeliskV6.Bridges.PairingDiagramState
