import ObeliskV6.Bridges.KleinFluxProbes
import ObeliskV6.Bridges.ConeBoundaryGroup

/-! # The ordered Klein probes read the commutator of cone lifts

Use the signed quaternion lift `ConeBoundaryGroup.toQ`, with the same ordered
Klein coordinates as the mirror cocycle. For either coordinate generator, the
probe gives exactly the central sign relating the two orders of multiplication.
This is not an identity for an arbitrary probe direction: XZ is blind.
-/
namespace ObeliskV6.Bridges.ConeFluxProbes
open ObeliskV6.Cocycles.Z2xZ2 (G)
open ObeliskV6.Bridges.KleinFluxProbes
open ObeliskV6.Bridges.QuaternionClass (mul)
open ObeliskV6.Bridges.ConeBoundaryGroup (toQ)

/-- First generator for false, second for true. -/
def axis (b : Bool) : G := (!b,b)

/-- The sign from either ordered probe reorders the product of the signed cone lifts. -/
theorem probe_reorders (g : G) (b s t : Bool) :
    mul (toQ (s,g)) (toQ (t,axis b)) =
      mul (toQ (probe (F g) (axis b) == 1, (false,false))) (mul (toQ (t,axis b)) (toQ (s,g))) := by
  obtain ⟨p,q⟩ := g; cases p <;> cases q <;> cases b <;> cases s <;> cases t <;> decide

/-- Every cohomologous half-unit representative gives the same two multiplication signs. -/
theorem class_reorders (g : G) (f : Co) (h : same f (F g)) (b s t : Bool) :
    mul (toQ (s,g)) (toQ (t,axis b)) =
      mul (toQ (probe f (axis b) == 1, (false,false))) (mul (toQ (t,axis b)) (toQ (s,g))) := by
  rw [probe_invariant h]; exact probe_reorders g b s t

/-- Equal flux classes mean equal cone lifts up to the free choice of central sign. -/
theorem class_iff_lift (g h : G) (s : Bool) : same (F g) (F h) ↔ ∃ t, toQ (s,g) = toQ (t,h) := by
  constructor
  · intro e; rw [injective_classes e]; exact ⟨s,rfl⟩
  · rintro ⟨t,e⟩
    obtain ⟨p,q⟩ := g; obtain ⟨r,v⟩ := h
    obtain ⟨_,hp,hq⟩ := (ConeBoundaryGroup.toQ_injective s p q t r v).mp e
    subst r; subst v
    refine ⟨fun _ _ => 0, ?_⟩
    intro a b c
    refine ⟨0, ?_⟩
    push_cast
    grind

/-- The direct diagonal probe vanishes, even though X and XZ anticommute. -/
theorem diagonal_limit : (∀ g : G, probe (F g) (true,true) = 0) ∧
    mul (toQ (false,axis false)) (toQ (false,(true,true))) ≠
      mul (toQ (false,(true,true))) (toQ (false,axis false)) := by
  constructor
  · rintro ⟨p,q⟩; cases p <;> cases q <;> decide
  · decide

end ObeliskV6.Bridges.ConeFluxProbes
