import Obelisk.Geometry

/-! **Carried into v6** from obelisk-v5 `Obelisk/Hierarchy.lean` (main `cfbdb4f`). Proofs unchanged; only imports changed, and names that v6 had already defined are taken from v6. Adds a declared weight (the ring weight `r`) to classes of hosts; the invariants give no weight. -/

/-!
# Layers

Three nested classes, so that a theorem's signature shows what it needs.

1. `PairSpace`: sites with two depths `(x, y)` (`x` the radial setpoint's depth `1 - h`, `y` the
   vertical setpoint's depth `r`) and a notion of admissible site, on which `x ≤ y`.
2. `Meridional2D`: adds a partner map that exchanges the two depths and undoes itself.
3. `WeightedHost`: adds a measure factor `weight` on sites, with no condition on it.

Two weightings are named. `RingWeighted`: `weight = depthY`, the factor `r` that revolution about
the axis puts on a meridional area. `UniformWeighted`: `weight` is constant. The round host `Pt` is
ring-weighted. The flat slice `FlatMeridianPt` is uniform and is not ring-weighted
(`flat_not_ringWeighted`).

What the third layer does and does not do. The ring weight is a function of the depths, so any
host with a mirror can be given it; no host is "more round" than another at this level. A
theorem about the ring weight takes `RingWeighted` as a hypothesis, and the flat slice is a host of
the same class on which that hypothesis and its conclusions fail (`Obstructions.lean`).
-/
namespace Obelisk

open Lean.Grind

/-- Layer 1: sites with two boundary depths and a notion of admissible site. -/
class PairSpace (H : Type) (α : outParam Type) [CommRing α] [LE α] where
  depthX : H → α
  depthY : H → α
  Admissible : H → Prop
  admissible_ordered : ∀ p, Admissible p → depthX p ≤ depthY p

/-- Layer 2: adds a partner map that exchanges the two depths and is its own inverse. -/
class Meridional2D (H : Type) (α : outParam Type) [CommRing α] [LE α] extends PairSpace H α where
  partner : H → H
  partner_involutive : ∀ p, partner (partner p) = p
  partner_swaps_depths : ∀ p, depthX (partner p) = depthY p ∧ depthY (partner p) = depthX p

/-- Layer 3: adds a measure factor on sites. Nothing is assumed about it. -/
class WeightedHost (H : Type) (α : outParam Type) [CommRing α] [LE α]
    extends Meridional2D H α where
  weight : H → α

/-- The weight is the vertical setpoint's depth `y = r`: the factor of revolution about the axis. -/
def RingWeighted (H : Type) {α : Type} [CommRing α] [LE α] [WeightedHost H α] : Prop :=
  ∀ p : H, WeightedHost.weight p = PairSpace.depthY (α := α) p

/-- The weight is the same at every site. -/
def UniformWeighted (H : Type) {α : Type} [CommRing α] [LE α] [WeightedHost H α] : Prop :=
  ∀ p q : H, WeightedHost.weight p = (WeightedHost.weight q : α)

/-- Signed separation of the two depths, `y - x`, on any `PairSpace`. -/
def pairDeparture {H α : Type} [CommRing α] [LE α] [PairSpace H α] (p : H) : α :=
  PairSpace.depthY p - PairSpace.depthX p

/-- On any host with a mirror, the partner map negates the signed separation. -/
theorem meridional_partner_departure {H α : Type} [CommRing α] [LE α] [Meridional2D H α] (p : H) :
    pairDeparture (Meridional2D.partner p) = -pairDeparture p := by
  unfold pairDeparture
  have ⟨hx, hy⟩ := Meridional2D.partner_swaps_depths p
  rw [hx, hy]; grind

/-- On any table of pairs, an admissible site has nonnegative signed separation. -/
theorem pairDeparture_nonneg {H α : Type} [CommRing α] [LE α] [LT α] [Std.IsLinearOrder α]
    [Std.LawfulOrderLT α] [OrderedRing α] [PairSpace H α] (p : H)
    (hp : PairSpace.Admissible (α := α) p) : 0 ≤ pairDeparture (α := α) p := by
  have := PairSpace.admissible_ordered (α := α) p hp
  unfold pairDeparture; grind

section Instances
variable {α : Type} {Θ : Type}
  [CommRing α] [LE α] [LT α] [Std.IsLinearOrder α] [Std.LawfulOrderLT α] [OrderedRing α]

instance : PairSpace (Pt α Θ) α where
  depthX p := 1 - p.h
  depthY p := p.r
  Admissible := IsCell
  admissible_ordered p hp := by
    rw [isCell_iff_inCellDomain] at hp
    simp only [InCellDomain] at hp; grind

instance : Meridional2D (Pt α Θ) α where
  partner := swap
  partner_involutive := swap_involutive
  partner_swaps_depths p := by
    simp only [PairSpace.depthX, PairSpace.depthY, swap]; grind

/-- The round host `Pt`: sites weighted by their radius. -/
instance : WeightedHost (Pt α Θ) α where
  weight p := p.r

theorem pt_ringWeighted : RingWeighted (Pt α Θ) := fun _ => rfl

end Instances

/-- The flat slice: the same pairs `(x, y)` and the same mirror, drawn in a plane. -/
structure FlatMeridianPt (α : Type) where
  x : α
  y : α
  deriving DecidableEq, Repr

section FlatRival
variable {α : Type} [CommRing α] [LE α] [LT α]

/-- Admissible sites are the same pairs as the round host's cells: `0 < x ≤ y ≤ 1`
(`isCell_ofPair_iff`). -/
instance : PairSpace (FlatMeridianPt α) α where
  depthX p := p.x
  depthY p := p.y
  Admissible p := 0 < p.x ∧ p.x ≤ p.y ∧ p.y ≤ 1
  admissible_ordered _ hp := hp.2.1

instance : Meridional2D (FlatMeridianPt α) α where
  partner p := ⟨p.y, p.x⟩
  partner_involutive p := by cases p; rfl
  partner_swaps_depths _ := ⟨rfl, rfl⟩

/-- The flat slice: every site weighs `1`. -/
instance : WeightedHost (FlatMeridianPt α) α where
  weight _ := 1

theorem flat_uniformWeighted : UniformWeighted (FlatMeridianPt α) := fun _ _ => rfl

end FlatRival

/-- The flat slice is not ring-weighted: the site `(1/2, 1/2)` weighs `1`, not `1/2`. -/
theorem flat_not_ringWeighted : ¬ RingWeighted (FlatMeridianPt Rat) := by
  intro h
  have := h ⟨1 / 2, 1 / 2⟩
  simp only [WeightedHost.weight, PairSpace.depthY] at this
  grind

end Obelisk
