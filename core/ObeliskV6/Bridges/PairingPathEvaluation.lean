import ObeliskV6.Bridges.PairingOperationalJoin
import ObeliskV6.Bridges.PairingCapSurgery

/-!
# Coordinate evaluation of the concrete pairing paths

Lean core only. Join from the Boolean path coordinates to the height constraints
used by raw matching surgery. The normalization and path choice are those in
PairingOperationalJoin; no Gram identity is assumed here.
-/

namespace ObeliskV6.Bridges.PairingPathEvaluation

open Obelisk.Readings.Pairing.PairingIsing
open ObeliskV6.Bridges.PairingGram
open ObeliskV6.Bridges.PairingOperationalJoin
open ObeliskV6.Bridges.PairingCapSurgery

def bitHeight (b : Bool) : Nat := if b then 2 else 0

theorem bitHeight_injective : Function.Injective bitHeight := by
  intro a b h
  cases a <;> cases b <;> simp [bitHeight] at h ⊢

def evenBit (m : Nat) (x : Cube (m - 1)) (v : Nat) : Bool :=
  if h : 0 < v ∧ v < m then x ⟨v - 1, by omega⟩ else false

theorem evenHeight_eq_bit (m : Nat) (x : Cube (m - 1)) (v : Nat) :
    evenHeight m x v = bitHeight (evenBit m x v) := by
  by_cases h : 0 < v ∧ v < m <;>
    simp only [evenHeight, evenBit, bitHeight, h, dite_false] <;> rfl

@[simp] theorem evenHeight_zero (m : Nat) (x : Cube (m - 1)) :
    evenHeight m x 0 = 0 := by
  simp [evenHeight]

theorem evenHeight_outside (m : Nat) (x : Cube (m - 1))
    (v : Nat) (h : m ≤ v) : evenHeight m x v = 0 := by
  have hv : ¬ (0 < v ∧ v < m) := by omega
  simp [evenHeight, hv]

theorem pathHeight_even (m : Nat) (x : Cube (m - 1)) (v : Nat) :
    pathHeight m x (2 * v) = evenHeight m x v := by
  have hmod : (2 * v) % 2 = 0 := by omega
  have hdiv : (2 * v) / 2 = v := by omega
  simp only [pathHeight, hmod, ite_true, hdiv]

theorem pathHeight_odd (m : Nat) (x : Cube (m - 1)) (v : Nat) :
    pathHeight m x (2 * v + 1) = 1 := by
  have hmod : (2 * v + 1) % 2 ≠ 0 := by omega
  simp only [pathHeight, ite_eq_right hmod]

theorem pathHeight_of_odd (m : Nat) (x : Cube (m - 1))
    (j : Nat) (hj : j % 2 = 1) : pathHeight m x j = 1 := by
  have hmod : j % 2 ≠ 0 := by omega
  simp only [pathHeight, ite_eq_right hmod]

theorem compatible_iff_heights (m : Nat) (p : Pairing) (x : Cube (m - 1)) :
    compatible m p x = true ↔ HeightCompatible p (pathHeight m x) := by
  simp [compatible, arcCompatible, HeightCompatible] <;> grind

theorem compatible_cup (m : Nat) (p : Pairing) (x : Cube (m - 1))
    (h : compatible m p x = true) (r : Nat) (hr : r < p.length)
    (hcup : partner p r = r + 1) :
    pathHeight m x r = pathHeight m x (r + 2) := by
  have hc := (compatible_iff_heights m p x).mp h r hr (by omega)
  simpa only [hcup, Nat.add_assoc] using hc.1

end ObeliskV6.Bridges.PairingPathEvaluation
