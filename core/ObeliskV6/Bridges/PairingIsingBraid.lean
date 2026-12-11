import ObeliskV6.Bridges.PairingTemperleyLieb
import ObeliskV6.Bridges.PairingCyclotomicAction
import ObeliskV6.Bridges.PairingPlanarIdeal

/-!
# All-size Ising Kauffman braiding

Lean core only. **Stated choice:** Kauffman bracket crossing `σ_i = a I + a⁻¹ e_i` at `a² = ζ₈³` (`−a² − a⁻² = δ`) acting on all `A₃` charge-sector path spaces.

The exact bracket generators act on every A3 charge-sector path space after
the proved cyclotomic scalar extension. Reidemeister II, distant commutation,
and Reidemeister III follow algebraically from the actual all-size TL laws.
All final braid laws use the explicitly constructed bracket unit and have no
additional algebraic or representation hypotheses.
-/

namespace ObeliskV6.Bridges.PairingIsingBraid

open Obelisk.Readings.Pairing.PairingIsing
open Obelisk.Readings.Pairing.PairingIsing.Cyclotomic
open Obelisk.Readings.Pairing.PairingIsing.Charges
open Obelisk.Readings.Pairing.PairingIsing.Diagrams
open ObeliskV6.Bridges.PairingTemperleyLieb
open ObeliskV6.Bridges.PairingCyclotomicAction

/-- The independently generated planar Ising relations survive scalar extension. -/
theorem evalC_EqMod {n m : Nat} {d e : Term n m}
    (h : PairingPlanarIdeal.EqMod d e) {s t : Charge} (f : VecC n s t) :
    evalC d f = evalC e f :=
  evalC_congr (fun _ _ v => PairingPlanarIdeal.eval_eq_of_EqMod h v) f

theorem evalC_ideal_zero {n m : Nat} {d : Term n m}
    (h : PairingPlanarIdeal.InIdeal d) {s t : Charge} (f : VecC n s t) :
    evalC d f = zeroC := evalC_EqMod h f

/-- Every positioned f3 relation acts as zero on every extended charge-sector space. -/
theorem local_f3_zero (n : Nat) (i : Fin (n + 1)) {s t : Charge}
    (f : VecC (n + 3) s t) : evalC (PairingPlanarIdeal.localF3 n i) f = zeroC :=
  evalC_ideal_zero (PairingPlanarIdeal.EqMod.local_f3 n i) f

/-- The positioned cup-cap generator with extended coefficients. -/
def eC {n : Nat} {s t : Charge} (i : Fin (n + 1)) (f : VecC (n + 2) s t) :
    VecC (n + 2) s t := evalC (eTerm n i) f

theorem eC_add {n : Nat} {s t : Charge} (i : Fin (n + 1))
    (f g : VecC (n + 2) s t) : eC i (addC f g) = addC (eC i f) (eC i g) :=
  evalC_add (eTerm n i) f g

theorem eC_scale {n : Nat} {s t : Charge} (i : Fin (n + 1))
    (z : Coeff) (f : VecC (n + 2) s t) : eC i (scaleC z f) = scaleC z (eC i f) :=
  evalC_scale (eTerm n i) z f

theorem eC_embed {n : Nat} {s t : Charge} (i : Fin (n + 1))
    (f : Vec (n + 2) s t) : eC i (embedVec f) = embedVec (e i f) :=
  evalC_embed (eTerm n i) f

theorem eC_square {n : Nat} {s t : Charge} (i : Fin (n + 1))
    (f : VecC (n + 2) s t) :
    eC i (eC i f) = scaleC (ofScalar Scalar.delta) (eC i f) := by
  have h := evalC_congr
    (d := .comp (eTerm n i) (eTerm n i)) (e := .scale Scalar.delta (eTerm n i))
    (fun _ _ v => e_square i v) f
  rw [evalC_comp, evalC_scale_term] at h
  exact h

theorem eC_adjacent_left {n : Nat} {s t : Charge} (i : Fin (n + 1))
    (f : VecC (n + 3) s t) :
    eC i.castSucc (eC i.succ (eC i.castSucc f)) = eC i.castSucc f :=
  evalC_congr
    (d := .comp (eTerm (n + 1) i.castSucc)
      (.comp (eTerm (n + 1) i.succ) (eTerm (n + 1) i.castSucc)))
    (e := eTerm (n + 1) i.castSucc) (fun _ _ v => e_adjacent_left i v) f

theorem eC_adjacent_right {n : Nat} {s t : Charge} (i : Fin (n + 1))
    (f : VecC (n + 3) s t) :
    eC i.succ (eC i.castSucc (eC i.succ f)) = eC i.succ f :=
  evalC_congr
    (d := .comp (eTerm (n + 1) i.succ)
      (.comp (eTerm (n + 1) i.castSucc) (eTerm (n + 1) i.succ)))
    (e := eTerm (n + 1) i.succ) (fun _ _ v => e_adjacent_right i v) f

theorem eC_distant {n : Nat} {s t : Charge} (i j : Fin (n + 1))
    (hij : i.val + 2 ≤ j.val) (f : VecC (n + 2) s t) :
    eC i (eC j f) = eC j (eC i f) :=
  evalC_congr (d := .comp (eTerm n i) (eTerm n j))
    (e := .comp (eTerm n j) (eTerm n i)) (fun _ _ v => e_distant i j hij v) f

def crossing {n : Nat} {s t : Charge} (u v : Coeff) (i : Fin (n + 1))
    (f : VecC (n + 2) s t) : VecC (n + 2) s t :=
  addC (scaleC u f) (scaleC v (eC i f))

/-- The all-size positive crossing a I + aInv e_i. -/
def R {n : Nat} {s t : Charge} (i : Fin (n + 1))
    (f : VecC (n + 2) s t) : VecC (n + 2) s t :=
  crossing Cyclotomic.a Cyclotomic.aInv i f

/-- Its explicit inverse aInv I + a e_i. -/
def Rinv {n : Nat} {s t : Charge} (i : Fin (n + 1))
    (f : VecC (n + 2) s t) : VecC (n + 2) s t :=
  crossing Cyclotomic.aInv Cyclotomic.a i f

theorem crossing_inverse {n : Nat} {s t : Charge} (u v : Coeff)
    (huv : u * v = 1) (hloop : u * u + v * v + ofScalar Scalar.delta = 0)
    (i : Fin (n + 1)) (f : VecC (n + 2) s t) :
    crossing u v i (crossing v u i f) = f := by
  simp only [crossing, eC_add, eC_scale, eC_square]
  funext p
  simp only [addC, scaleC]
  grind

theorem crossing_distant {n : Nat} {s t : Charge} (u v x y : Coeff)
    (i j : Fin (n + 1)) (hij : i.val + 2 ≤ j.val) (f : VecC (n + 2) s t) :
    crossing u v i (crossing x y j f) = crossing x y j (crossing u v i f) := by
  simp only [crossing, eC_add, eC_scale]
  rw [eC_distant i j hij f]
  funext p
  simp only [addC, scaleC]
  grind

theorem crossing_braid {n : Nat} {s t : Charge} (u v : Coeff)
    (huv : u * v = 1) (hloop : u * u + v * v + ofScalar Scalar.delta = 0)
    (i : Fin (n + 1)) (f : VecC (n + 3) s t) :
    crossing u v i.castSucc (crossing u v i.succ (crossing u v i.castSucc f)) =
      crossing u v i.succ (crossing u v i.castSucc (crossing u v i.succ f)) := by
  simp only [crossing, eC_add, eC_scale, eC_square,
    eC_adjacent_left, eC_adjacent_right]
  funext p
  simp only [addC, scaleC]
  grind

/-- Reidemeister II, at every position and in every external charge sector. -/
theorem reidemeisterII {n : Nat} {s t : Charge} (i : Fin (n + 1))
    (f : VecC (n + 2) s t) : R i (Rinv i f) = f :=
  crossing_inverse Cyclotomic.a Cyclotomic.aInv a_mul_aInv bracket_relation i f

theorem reidemeisterII_reverse {n : Nat} {s t : Charge} (i : Fin (n + 1))
    (f : VecC (n + 2) s t) : Rinv i (R i f) = f := by
  apply crossing_inverse Cyclotomic.aInv Cyclotomic.a aInv_mul_a
  have h := bracket_relation
  grind

theorem distant_braid_commutation {n : Nat} {s t : Charge} (i j : Fin (n + 1))
    (hij : i.val + 2 ≤ j.val) (f : VecC (n + 2) s t) : R i (R j f) = R j (R i f) :=
  crossing_distant Cyclotomic.a Cyclotomic.aInv Cyclotomic.a Cyclotomic.aInv i j hij f

theorem distant_braid_commutation_of_separated {n : Nat} {s t : Charge}
    (i j : Fin (n + 1)) (hij : i.val + 2 ≤ j.val ∨ j.val + 2 ≤ i.val)
    (f : VecC (n + 2) s t) : R i (R j f) = R j (R i f) := by
  rcases hij with h | h
  · exact distant_braid_commutation i j h f
  · exact (distant_braid_commutation j i h f).symm

/-- Reidemeister III on every adjacent pair, at every strand count. -/
theorem reidemeisterIII {n : Nat} {s t : Charge} (i : Fin (n + 1))
    (f : VecC (n + 3) s t) :
    R i.castSucc (R i.succ (R i.castSucc f)) =
      R i.succ (R i.castSucc (R i.succ f)) :=
  crossing_braid Cyclotomic.a Cyclotomic.aInv a_mul_aInv bracket_relation i f

theorem reidemeisterIII_inverse {n : Nat} {s t : Charge} (i : Fin (n + 1))
    (f : VecC (n + 3) s t) :
    Rinv i.castSucc (Rinv i.succ (Rinv i.castSucc f)) =
      Rinv i.succ (Rinv i.castSucc (Rinv i.succ f)) := by
  apply crossing_braid Cyclotomic.aInv Cyclotomic.a aInv_mul_a
  have h := bracket_relation
  grind

end ObeliskV6.Bridges.PairingIsingBraid
