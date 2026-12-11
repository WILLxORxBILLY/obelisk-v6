import ObeliskV6.Bridges.PairingOperationalJoin
import ObeliskV6.Bridges.PairingCapSurgery

/-!
# The zero/one-cell bases and structural cap induction

Lean core only. **Forced given the stated coordinate choice of `PairingOperationalJoin`:** this
module checks the coordinate Gram identity at zero and one cell.
It also supplies a generic two-base-case induction principle on pairs of valid
noncrossing raw partner lists. The induction property F is arbitrary, and the
step is an explicit structural induction hypothesis.

The generic helper does not itself prove the all-size Gram identity. Its
instantiation in PairingIsingGram supplies the actual weighted-coordinate
cap step proved in PairingGramStep.
-/

namespace ObeliskV6.Bridges.PairingGramRecursion

open Obelisk.Readings.Pairing.PairingIsing
open Obelisk.Readings.Pairing.PairingIsing.Scalar
open ObeliskV6.Bridges.PairingGram
open ObeliskV6.Bridges.PairingLoopSemantics
open ObeliskV6.Bridges.PairingCapSurgery
open ObeliskV6.Bridges.PairingOperationalJoin

/-- No matching hypothesis is needed at length zero. -/
theorem eq_nil_of_length_zero (p : Pairing) (hlen : p.length = 0) : p = [] :=
  List.eq_nil_of_length_eq_zero hlen

/-- The original validity check forces the unique two-endpoint matching. -/
theorem eq_cup_of_valid_length_two (p : Pairing)
    (hp : isPairing p = true) (hlen : p.length = 2) : p = [1, 0] := by
  have h0 := (isPairing_true_iff p).mp hp 0 (by omega)
  have h1 := (isPairing_true_iff p).mp hp 1 (by omega)
  have e0 : partner p 0 = 1 := by omega
  have e1 : partner p 1 = 0 := by omega
  apply List.ext_getElem
  · simpa only [List.length_cons, List.length_nil] using hlen
  · intro i hi hj
    have hi' : i < 2 := by omega
    have hiCases : i = 0 ∨ i = 1 := by omega
    rcases hiCases with rfl | rfl
    · exact (List.getElem_eq_getD (l := p) (i := 0) (h := hi) 0).trans e0
    · exact (List.getElem_eq_getD (l := p) (i := 1) (h := hi) 1).trans e1

theorem loops_zero : loops [] [] = 0 := by rfl

theorem loops_one : loops [1, 0] [1, 0] = 1 := by decide +kernel

/-- Actual vacuum coordinate Gram value against the existing loop counter. -/
theorem gram_zero : pairingGram 0 [] [] = delta ^ loops [] [] := by
  decide +kernel

/-- Actual one-cell coordinate Gram value against the existing loop counter. -/
theorem gram_one : pairingGram 1 [1, 0] [1, 0] = delta ^ loops [1, 0] [1, 0] := by
  decide +kernel

theorem gram_base_zero (p q : Pairing)
    (hpLen : p.length = 0) (hqLen : q.length = 0) :
    pairingGram 0 p q = delta ^ loops p q := by
  have hp := eq_nil_of_length_zero p hpLen
  have hq := eq_nil_of_length_zero q hqLen
  subst p
  subst q
  exact gram_zero

theorem gram_base_one (p q : Pairing)
    (hp : isPairing p = true) (hq : isPairing q = true)
    (hpLen : p.length = 2) (hqLen : q.length = 2) :
    pairingGram 1 p q = delta ^ loops p q := by
  have hp' := eq_cup_of_valid_length_two p hp hpLen
  have hq' := eq_cup_of_valid_length_two q hq hqLen
  subst p
  subst q
  exact gram_one

/-- Deleting two endpoints reduces n+2 cells to n+1 cells. -/
theorem cap_length_cells (p : Pairing) (n r : Nat)
    (hlen : p.length = 2 * (n + 2)) :
    (cap p r).length = 2 * (n + 1) := by
  rw [cap_length, hlen]
  omega

theorem cap_valid_nc_size (p : Pairing) (n r : Nat)
    (hp : isPairing p = true) (hnc : nonCrossing p = true)
    (hlen : p.length = 2 * (n + 2)) (hr : r + 1 < p.length) :
    isPairing (cap p r) = true ∧
      nonCrossing (cap p r) = true ∧
      (cap p r).length = 2 * (n + 1) :=
  ⟨cap_isPairing p hp hr, cap_nonCrossing p hp hnc hr,
    cap_length_cells p n r hlen⟩

/--
Generic structural induction through the actual raw-list cap.

There are two bases because the one-cell vacuum fiber has no internal bit.
The supplied step begins at n+2 cells and invokes the property at n+1 cells.
All reduced-list matching, noncrossing, and size obligations are discharged
by this helper. F remains arbitrary; this is not an assumed Gram theorem.
-/
theorem nc_cap_induction
    (F : Nat → Pairing → Pairing → Prop)
    (baseZero : F 0 [] [])
    (baseOne : F 1 [1, 0] [1, 0])
    (step : ∀ (n : Nat) (p q : Pairing),
      isPairing p = true →
      isPairing q = true →
      nonCrossing p = true →
      nonCrossing q = true →
      p.length = 2 * (n + 2) →
      q.length = 2 * (n + 2) →
      ∀ (r : Nat), r + 1 < p.length → partner p r = r + 1 →
        F (n + 1) (cap p r) (cap q r) → F (n + 2) p q) :
    ∀ (m : Nat) (p q : Pairing),
      isPairing p = true →
      isPairing q = true →
      nonCrossing p = true →
      nonCrossing q = true →
      p.length = 2 * m →
      q.length = 2 * m →
      F m p q := by
  intro m
  induction m using Nat.strongRecOn with
  | ind m ih =>
    intro p q hp hq hpNC hqNC hpLen hqLen
    cases m with
    | zero =>
      have hp' := eq_nil_of_length_zero p (by omega)
      have hq' := eq_nil_of_length_zero q (by omega)
      subst p
      subst q
      exact baseZero
    | succ m =>
      cases m with
      | zero =>
        have hp' := eq_cup_of_valid_length_two p hp (by omega)
        have hq' := eq_cup_of_valid_length_two q hq (by omega)
        subst p
        subst q
        exact baseOne
      | succ n =>
        obtain ⟨r, hr, hcup⟩ := exists_adjacent_cup p hp hpNC (by omega)
        have hrq : r + 1 < q.length := by omega
        have hpCap := cap_valid_nc_size p n r hp hpNC hpLen hr
        have hqCap := cap_valid_nc_size q n r hq hqNC hqLen hrq
        have hrec := ih (n + 1) (by omega) (cap p r) (cap q r)
          hpCap.1 hqCap.1 hpCap.2.1 hqCap.2.1 hpCap.2.2 hqCap.2.2
        exact step n p q hp hq hpNC hqNC hpLen hqLen r hr hcup hrec

end ObeliskV6.Bridges.PairingGramRecursion
