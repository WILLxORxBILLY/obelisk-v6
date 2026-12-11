import ObeliskV6.Bridges.PairingDiagramShift
import ObeliskV6.Bridges.PairingDiagramLinear
import ObeliskV6.Bridges.PairingPlanarIdeal

/-!
# Bending arbitrary rectangular morphisms to vacuum morphisms

Lean core only. **Stated choice:** left-cup bending bijection between rectangular `(n, m)` planar diagrams and vacuum `(0, n + m)` diagrams in the presentation of `PairingIsingDiagramSyntax`.

One leading input can be moved to the output by adding a cup. The inverse
uses a cap. Their identities follow from syntactic naturality and snakes,
independently of the path action. Induction on the input count then transports
a proved vacuum kernel criterion to arbitrary rectangular morphisms.
-/

namespace ObeliskV6.Bridges.PairingDiagramBending

open Obelisk.Readings.Pairing.PairingIsing
open Obelisk.Readings.Pairing.PairingIsing.Charges
open Obelisk.Readings.Pairing.PairingIsing.PathMaps
open Obelisk.Readings.Pairing.PairingIsing.Diagrams
open ObeliskV6.Bridges.PairingDiagramLinear
open ObeliskV6.Bridges.PairingDiagramShift
open ObeliskV6.Bridges.PairingPlanarIdeal

local infix:50 " ≈ₚ " => Related

theorem cup_natural {n m : Nat} (d : Term n m) :
    Related (.comp (shift (shift d)) (.cup n 0)) (.comp (.cup m 0) d) := by
  induction d with
  | identity n =>
    exact Related.trans (Related.identity_left _) (Related.symm (Related.identity_right _))
  | cup n i => exact Related.symm (Related.cup_cup n 0 i (Nat.zero_le _))
  | cap n i => exact Related.mixed_right n 0 i (Nat.zero_le _)
  | comp d e ihd ihe =>
    exact Related.trans (Related.comp_assoc _ _ _)
      (Related.trans (Related.comp_congr (Related.refl _) ihe)
        (Related.trans (Related.symm (Related.comp_assoc _ _ _))
          (Related.trans (Related.comp_congr ihd (Related.refl _))
            (Related.comp_assoc _ _ _))))
  | zero n m =>
    exact Related.trans (Related.comp_zero_left _) (Related.symm (Related.comp_zero_right _))
  | add d e ihd ihe =>
    exact Related.trans (Related.comp_add_left _ _ _)
      (Related.trans (Related.add_congr ihd ihe) (Related.symm (Related.comp_add_right _ _ _)))
  | scale z d ih =>
    exact Related.trans (Related.comp_scale_left _ _ _)
      (Related.trans (Related.scale_congr z ih) (Related.symm (Related.comp_scale_right _ _ _)))

theorem cap_natural {n m : Nat} (d : Term n m) :
    Related (.comp (.cap m 0) (shift (shift d))) (.comp d (.cap n 0)) := by
  induction d with
  | identity n =>
    exact Related.trans (Related.identity_right _) (Related.symm (Related.identity_left _))
  | cup n i => exact Related.mixed_left n 0 i (Nat.zero_le _)
  | cap n i => exact Related.symm (Related.cap_cap n 0 i (Nat.zero_le _))
  | comp d e ihd ihe =>
    exact Related.trans (Related.symm (Related.comp_assoc _ _ _))
      (Related.trans (Related.comp_congr ihd (Related.refl _))
        (Related.trans (Related.comp_assoc _ _ _)
          (Related.trans (Related.comp_congr (Related.refl _) ihe)
            (Related.symm (Related.comp_assoc _ _ _)))))
  | zero n m =>
    exact Related.trans (Related.comp_zero_right _) (Related.symm (Related.comp_zero_left _))
  | add d e ihd ihe =>
    exact Related.trans (Related.comp_add_right _ _ _)
      (Related.trans (Related.add_congr ihd ihe) (Related.symm (Related.comp_add_left _ _ _)))
  | scale z d ih =>
    exact Related.trans (Related.comp_scale_right _ _ _)
      (Related.trans (Related.scale_congr z ih) (Related.symm (Related.comp_scale_left _ _ _)))

def bendOne {n m : Nat} (d : Term (n + 1) m) : Term n (m + 1) :=
  .comp (shift d) (.cup n 0)

def unbendOne {n m : Nat} (u : Term n (m + 1)) : Term (n + 1) m :=
  .comp (.cap m 0) (shift u)

theorem unbendOne_bendOne {n m : Nat} (d : Term (n + 1) m) :
    Related (unbendOne (bendOne d)) d := by
  calc
    unbendOne (bendOne d)
        ≈ₚ .comp (.comp (.cap m 0) (shift (shift d))) (.cup (n + 1) 1) :=
          Related.symm (Related.comp_assoc _ _ _)
    _ ≈ₚ .comp (.comp d (.cap (n + 1) 0)) (.cup (n + 1) 1) :=
      Related.comp_congr (cap_natural d) (Related.refl _)
    _ ≈ₚ .comp d (.comp (.cap (n + 1) 0) (.cup (n + 1) 1)) :=
      Related.comp_assoc _ _ _
    _ ≈ₚ .comp d (.identity (n + 1)) :=
      Related.comp_congr (Related.refl _) (Related.snake_left n 0)
    _ ≈ₚ d := Related.identity_right _

theorem bendOne_unbendOne {n m : Nat} (u : Term n (m + 1)) :
    Related (bendOne (unbendOne u)) u := by
  calc
    bendOne (unbendOne u)
        ≈ₚ .comp (.cap (m + 1) 1) (.comp (shift (shift u)) (.cup n 0)) :=
          Related.comp_assoc _ _ _
    _ ≈ₚ .comp (.cap (m + 1) 1) (.comp (.cup (m + 1) 0) u) :=
      Related.comp_congr (Related.refl _) (cup_natural u)
    _ ≈ₚ .comp (.comp (.cap (m + 1) 1) (.cup (m + 1) 0)) u :=
      Related.symm (Related.comp_assoc _ _ _)
    _ ≈ₚ .comp (.identity (m + 1)) u :=
      Related.comp_congr (Related.snake_right m 0) (Related.refl _)
    _ ≈ₚ u := Related.identity_left _

theorem bendOne_related {n m : Nat} {d e : Term (n + 1) m}
    (h : Related d e) : Related (bendOne d) (bendOne e) :=
  Related.comp_congr (shift_related h) (Related.refl _)

theorem unbendOne_related {n m : Nat} {u v : Term n (m + 1)}
    (h : Related u v) : Related (unbendOne u) (unbendOne v) :=
  Related.comp_congr (Related.refl _) (shift_related h)

theorem bendOne_zero (n m : Nat) :
    Related (bendOne (.zero (n + 1) m)) (.zero n (m + 1)) :=
  Related.comp_zero_left _

theorem unbendOne_zero (n m : Nat) :
    Related (unbendOne (.zero n (m + 1))) (.zero (n + 1) m) :=
  Related.comp_zero_right _

theorem bendOne_EqMod {n m : Nat} {d e : Term (n + 1) m}
    (h : EqMod d e) : EqMod (bendOne d) (bendOne e) :=
  EqMod.comp_congr (shift_EqMod h) (EqMod.refl _)

theorem unbendOne_EqMod {n m : Nat} {u v : Term n (m + 1)}
    (h : EqMod u v) : EqMod (unbendOne u) (unbendOne v) :=
  EqMod.comp_congr (EqMod.refl _) (shift_EqMod h)

theorem bendOne_inIdeal_iff {n m : Nat} (d : Term (n + 1) m) :
    InIdeal (bendOne d) ↔ InIdeal d := by
  constructor
  · intro h
    exact EqMod.trans (EqMod.symm (EqMod.ofRelated (unbendOne_bendOne d)))
      (EqMod.trans (unbendOne_EqMod h) (EqMod.ofRelated (unbendOne_zero n m)))
  · intro h
    exact EqMod.trans (bendOne_EqMod h) (EqMod.ofRelated (bendOne_zero n m))

def ActsZero {n m : Nat} (d : Term n m) : Prop :=
  ∀ (a b : Charge) (f : Vec n a b), eval d f = zeroVec

theorem actsZero_shift {n m : Nat} {d : Term n m} (h : ActsZero d) :
    ActsZero (shift d) := by
  intro a b f
  exact shift_eval_zero d h f

theorem actsZero_bendOne {n m : Nat} {d : Term (n + 1) m} (h : ActsZero d) :
    ActsZero (bendOne d) := by
  intro a b f
  exact shift_eval_zero d h (eval (.cup n 0) f)

theorem actsZero_unbendOne {n m : Nat} {u : Term n (m + 1)} (h : ActsZero u) :
    ActsZero (unbendOne u) := by
  intro a b f
  change eval (.cap m 0) (eval (shift u) f) = zeroVec
  rw [shift_eval_zero u h f]
  exact eval_zeroVec (.cap m 0)

theorem actsZero_bendOne_iff {n m : Nat} (d : Term (n + 1) m) :
    ActsZero (bendOne d) ↔ ActsZero d := by
  constructor
  · intro h a b f
    have hz := actsZero_unbendOne h a b f
    rw [eval_related (unbendOne_bendOne d) f] at hz
    exact hz
  · exact actsZero_bendOne

/-- A proved vacuum criterion suffices for all rectangular objects. -/
theorem kernel_from_vacuum
    (hvacuum : ∀ (m : Nat) (t : Term 0 m), ActsZero t → InIdeal t)
    {n m : Nat} (d : Term n m) (hzero : ActsZero d) : InIdeal d := by
  induction n generalizing m with
  | zero => exact hvacuum m d hzero
  | succ n ih =>
    have hb : InIdeal (bendOne d) := ih (bendOne d) (actsZero_bendOne hzero)
    exact (bendOne_inIdeal_iff d).mp hb

end ObeliskV6.Bridges.PairingDiagramBending
