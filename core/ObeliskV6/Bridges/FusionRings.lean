import Obelisk.Readings.NonInvertibility
import ObeliskV6.Fusion.Rings

/-!
# Join: every `Fusion.FusionRing` is a `FusionRules` of the non-invertibility theorem

Lean core only. Joins `ObeliskV6.Fusion.Rings` to `Obelisk.Sandwich.FusionRules`
(`Obelisk/Readings/NonInvertibility.lean`), which assumes only that the unit occurs once in
`a ⊗ ā`.

**Proved:**
* `toRules`: a fusion ring gives fusion rules on the same labels (`rank = size − 1`); the unit
  axiom follows from `based`.
* `pairingDim_eq_one_iff_invertible`: for every fusion ring and label, the pairing space of
  `a, ā, a, ā` (as counted in `NonInvertibility`) is one-dimensional exactly when `a` is
  invertible in the sense of `Fusion.Rings`. The two definitions of "invertible" agree.
* `ising_two_encodings`: `NonInvertibility.ising` (labels `1, σ, ψ`) is `Fusion.ising`
  (labels `1, η, N`, which is `Fusion.Ising.fus`, `Fusion.ising_agrees`) with `σ = N` and
  `ψ = η`. One Ising ring, three encodings, now identified.
-/
namespace ObeliskV6.Bridges.FusionRings

open ObeliskV6.Fusion

/-- A fusion ring as fusion rules on `0, …, size − 1`. -/
def toRules (F : FusionRing) : Obelisk.Sandwich.FusionRules where
  rank := F.size - 1
  N := F.N
  dual := F.dual
  unit_once := fun a ha => F.unit_once (by have := F.size_pos; omega)

theorem sumBelow_eq_sumTo (g : Nat → Nat) : ∀ m, Obelisk.Sandwich.sumBelow g m = sumTo g m
  | 0 => rfl
  | m + 1 => by
      show Obelisk.Sandwich.sumBelow g m + g m = sumTo g m + g m
      rw [sumBelow_eq_sumTo g m]

/-- The two notions of invertible agree on every fusion ring. -/
theorem pairingDim_eq_one_iff_invertible (F : FusionRing) {a : Nat} (ha : a < F.size) :
    (toRules F).pairingDim a = 1 ↔ F.Invertible a := by
  rw [Obelisk.Sandwich.pairingDim_eq_one_iff (toRules F) a (by show a ≤ F.size - 1; omega),
    F.invertible_iff ha]
  show (∀ c, 0 < c → c ≤ F.size - 1 → F.N a (F.dual a) c = 0) ↔ _
  constructor
  · intro h c hc hcs; exact h c hc (by omega)
  · intro h c hc hcs; exact h c hc (by have := F.size_pos; omega)

/-- `σ ↦ N`, `ψ ↦ η`: the relabelling between `NonInvertibility` and `Fusion.Rings`. -/
def swapLabel : Nat → Nat
  | 1 => 2
  | 2 => 1
  | a => a

theorem ising_two_encodings :
    ∀ a, a < 3 → ∀ b, b < 3 → ∀ c, c < 3 →
      Obelisk.Sandwich.ising.N a b c = ising.N (swapLabel a) (swapLabel b) (swapLabel c) := by
  decide

end ObeliskV6.Bridges.FusionRings
