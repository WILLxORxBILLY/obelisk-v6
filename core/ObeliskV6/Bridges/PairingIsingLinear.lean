import Obelisk.Readings.Pairing.PairingIsingDuality
import ObeliskV6.Bridges.PairingIsingGram

/-!
# Finite linear combinations of actual loop pairings

Lean core only. **Forced bilinear extension of the stated `PairingOperationalJoin` choice:** finite
lists represent formal `Scalar`-linear combinations of valid noncrossing partner lists. The
loop form is defined directly from the executable loop count and then proved
equal to the coordinate form by bilinearity. No realization-kernel quotient
or nondegeneracy conclusion is built into either definition.
-/

namespace ObeliskV6.Bridges.PairingIsingLinear

open Obelisk.Readings.Pairing.PairingIsing
open Obelisk.Readings.Pairing.PairingIsing.Scalar
open ObeliskV6.Bridges.PairingGram
open ObeliskV6.Bridges.PairingOperationalJoin

structure Matching (n : Nat) where
  raw : Pairing
  valid : isPairing raw = true
  nc : nonCrossing raw = true
  size : raw.length = 2 * (n + 1)

def state (n : Nat) (p : Matching n) : Duality.Vector n :=
  pairingState (n + 1) p.raw

abbrev FormalSum (n : Nat) := List (Scalar × Matching n)

def realize (n : Nat) : FormalSum n → Duality.Vector n
  | [], _ => 0
  | (a, p) :: c, x => a * state n p x + realize n c x

def scale (n : Nat) (a : Scalar) (c : FormalSum n) : FormalSum n :=
  c.map (fun (b, p) => (a * b, p))

def loopEval (n : Nat) : FormalSum n → Matching n → Scalar
  | [], _ => 0
  | (a, p) :: c, q => a * delta ^ loops p.raw q.raw + loopEval n c q

def loopGram (n : Nat) (c : FormalSum n) : FormalSum n → Scalar
  | [] => 0
  | (b, q) :: d => b * loopEval n c q + loopGram n c d

theorem realize_nil (n : Nat) : realize n [] = fun _ => 0 := rfl

theorem realize_cons (n : Nat) (a : Scalar) (p : Matching n) (c : FormalSum n) :
    realize n ((a, p) :: c) = fun x => a * state n p x + realize n c x := rfl

theorem realize_single (n : Nat) (a : Scalar) (p : Matching n) :
    realize n [(a, p)] = fun x => a * state n p x := by
  funext x
  change a * state n p x + 0 = a * state n p x
  grind

theorem realize_append (n : Nat) (c d : FormalSum n) :
    realize n (c ++ d) = fun x => realize n c x + realize n d x := by
  induction c with
  | nil =>
    funext x
    change realize n d x = 0 + realize n d x
    grind
  | cons ap c ih =>
    rcases ap with ⟨a, p⟩
    funext x
    change a * state n p x + realize n (c ++ d) x =
      (a * state n p x + realize n c x) + realize n d x
    rw [ih]
    grind

theorem realize_scale (n : Nat) (a : Scalar) (c : FormalSum n) :
    realize n (scale n a c) = fun x => a * realize n c x := by
  induction c with
  | nil =>
    funext x
    change (0 : Scalar) = a * 0
    grind
  | cons bp c ih =>
    rcases bp with ⟨b, p⟩
    funext x
    change (a * b) * state n p x + realize n (scale n a c) x =
      a * (b * state n p x + realize n c x)
    rw [ih]
    grind

theorem realize_sub (n : Nat) (c d : FormalSum n) :
    realize n (c ++ scale n (-1) d) =
      fun x => realize n c x - realize n d x := by
  rw [realize_append, realize_scale]
  funext x
  grind

theorem state_form (n : Nat) (p q : Matching n) :
    Duality.form n (state n p) (state n q) = delta ^ loops p.raw q.raw := by
  exact PairingIsingGram.pairingGram_eq_loop_power (n + 1) p.raw q.raw
    p.valid q.valid p.nc q.nc p.size q.size

theorem loopEval_eq_form (n : Nat) (c : FormalSum n) (q : Matching n) :
    loopEval n c q = Duality.form n (realize n c) (state n q) := by
  induction c with
  | nil => exact (Duality.form_zero_left n (state n q)).symm
  | cons ap c ih =>
    rcases ap with ⟨a, p⟩
    change a * delta ^ loops p.raw q.raw + loopEval n c q =
      Duality.form n (fun x => a * state n p x + realize n c x) (state n q)
    rw [Duality.form_add_left, Duality.form_smul_left, state_form, ih]

theorem loopGram_eq_form (n : Nat) (c d : FormalSum n) :
    loopGram n c d = Duality.form n (realize n c) (realize n d) := by
  induction d with
  | nil => exact (Duality.form_zero_right n (realize n c)).symm
  | cons bq d ih =>
    rcases bq with ⟨b, q⟩
    change b * loopEval n c q + loopGram n c d =
      Duality.form n (realize n c) (fun x => b * state n q x + realize n d x)
    rw [Duality.form_add_right, Duality.form_smul_right, loopEval_eq_form, ih]

theorem loopEval_append (n : Nat) (c d : FormalSum n) (q : Matching n) :
    loopEval n (c ++ d) q = loopEval n c q + loopEval n d q := by
  rw [loopEval_eq_form, realize_append, Duality.form_add_left,
    ← loopEval_eq_form, ← loopEval_eq_form]

theorem loopEval_scale (n : Nat) (a : Scalar) (c : FormalSum n) (q : Matching n) :
    loopEval n (scale n a c) q = a * loopEval n c q := by
  rw [loopEval_eq_form, realize_scale, Duality.form_smul_left, ← loopEval_eq_form]

theorem loopGram_symm (n : Nat) (c d : FormalSum n) :
    loopGram n c d = loopGram n d c := by
  rw [loopGram_eq_form, loopGram_eq_form, Duality.form_symm]

theorem loopGram_single_right (n : Nat) (c : FormalSum n) (q : Matching n) :
    loopGram n c [(1, q)] = loopEval n c q := by
  change 1 * loopEval n c q + 0 = loopEval n c q
  grind

theorem loopGram_single (n : Nat) (p q : Matching n) :
    loopGram n [(1, p)] [(1, q)] = delta ^ loops p.raw q.raw := by
  rw [loopGram_single_right]
  change 1 * delta ^ loops p.raw q.raw + 0 = delta ^ loops p.raw q.raw
  grind

end ObeliskV6.Bridges.PairingIsingLinear
