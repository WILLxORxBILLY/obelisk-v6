import Obelisk.Distinctions
import ObeliskV6.Bridges.RefinementTable
import ObeliskV6.Cocycles.Z2xZ2

/-!
# Join: the four distinctions are the Klein four-group

Lean core only. Joins `Obelisk.Distinctions` (the four ports `is`, `isNot`, `both`, `neither`,
and the exchanges `exchIs`, `exchBoth`) to `Cocycles.Z2xZ2` (the group `G = ℤ/2 × ℤ/2`).

**The stated choice:** `neither = 0`, `is = Z = (1, 0)`, `isNot = X = (0, 1)`, `both = XZ`.
This is the labelling `Bridges.FourStates` uses for the same four names. `exchIs` is the
automorphism that swaps the two rails. `exchBoth` is that automorphism followed by translation
by `XZ`.

**Proved.**
* `labels`: the four names are the four elements of `G`, and they are `Z`, `X`, `XZ`, `0`.
* `exchange_matches`: on each of the four ports, `exchIs` and `exchBoth` act as `dIs` and
  `dBoth` act on the labels. Two ports the same up to sign count as the same direction.
* `dIs_hom`: `dIs` is a group automorphism. `dBoth_affine`: `dBoth g = dIs g + XZ`.
* `commutator_sign`: `chiB(X, Z) = 1`, and on every port the two exchanges in the two orders
  differ by the sign `opp`.

Not built here: the merge of `FourStates`, and a port of `tX` fixed by one exchange.
-/

namespace ObeliskV6.Bridges.DistinctionGroup

open Obelisk.Distinctions
open Obelisk.ExteriorField
open ObeliskV6.Cocycles.Z2xZ2
open ObeliskV6.Bridges.RefinementTable

inductive Name
  | is
  | isNot
  | both
  | neither
  deriving DecidableEq

def toG : Name → G
  | .is => (true, false)
  | .isNot => (false, true)
  | .both => (true, true)
  | .neither => (false, false)

def toPort : Name → Port Rat
  | .is => is
  | .isNot => isNot
  | .both => both
  | .neither => neither

def onIs : Name → Name
  | .is => .isNot
  | .isNot => .is
  | .both => .both
  | .neither => .neither

def onBoth : Name → Name
  | .is => .is
  | .isNot => .isNot
  | .both => .neither
  | .neither => .both

/-- Swap the two rails. -/
def dIs (g : G) : G := (g.2, g.1)

/-- Swap the rails and translate by `XZ`. -/
def dBoth (g : G) : G := (!(g.2), !(g.1))

theorem labels :
    toG .is = gZ ∧ toG .isNot = gX ∧ toG .both = gXZ ∧ toG .neither = zero ∧
      (toG .is ≠ toG .isNot ∧ toG .is ≠ toG .both ∧ toG .is ≠ toG .neither ∧
        toG .isNot ≠ toG .both ∧ toG .isNot ≠ toG .neither ∧ toG .both ≠ toG .neither) := by
  decide

theorem exchange_matches (n : Name) :
    Coincide (exchIs (toPort n)) (toPort (onIs n)) ∧ dIs (toG n) = toG (onIs n) ∧
      Coincide (exchBoth (toPort n)) (toPort (onBoth n)) ∧ dBoth (toG n) = toG (onBoth n) := by
  cases n <;>
    simp only [Coincide, bracket, exchIs, exchBoth, toPort, onIs, onBoth, is, isNot, both,
      neither, dIs, dBoth, toG] <;>
    grind

theorem dIs_hom (a b c d : Bool) :
    dIs (add (a, b) (c, d)) = add (dIs (a, b)) (dIs (c, d)) := by
  decide +revert

theorem dBoth_affine (g : G) : dBoth g = add (dIs g) (toG .both) := by
  cases g with
  | mk a b => cases a <;> cases b <;> rfl

/-- **The sign by which the exchanges fail to commute is `chiB(X, Z)`.** -/
theorem commutator_sign (p : Port Rat) :
    chiB (toG .isNot) (toG .is) = true ∧
      exchIs (exchBoth p) = opp (exchBoth (exchIs p)) :=
  ⟨by decide, exch_anticommute p⟩

end ObeliskV6.Bridges.DistinctionGroup
