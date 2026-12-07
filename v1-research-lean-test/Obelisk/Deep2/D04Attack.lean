import Obelisk.Deep.Breakthrough

/-!
# Wave 4 attack scratch on finalist D04 (G4.lean). PROPOSED research checks, NOT Obelisk theory.

Two checks against D04's rule R-a ("every content ray has height < 1"):

1. Under the approved encoding (A12, A13, `Place.Outside`, `CompatFn`), an expression at A's level
   always has positive departure, so no compatibility measure ever reaches 1 there. The A-level
   split D04 finds in the interior is already visible in the ruled exterior: content at A's level
   can never be fully compatible, yet its departure has infimum 0.
2. The approved theorem `applicable_of_height` makes every ray at height 1 applicable
   (S51 / D10, G24 Q20c line 5). R-a would therefore change which contents can be compatible with A
   at all, not only A13.
Nothing here is a ruling; nothing selects a law, a drawing rule or a measurement; nothing sets A.
-/

namespace Obelisk.Deep2.D04Attack

open Obelisk

/-- At A's level every expression has strictly positive departure (A13 / review item 3). -/
theorem top_departure_pos (p : Place) (h : p.Outside) (h1 : p.height = 1) : 0 < p.departure := by
  have := Place.not_apex p h h1
  unfold Place.departure coneRadius
  rw [h1]; linarith

/-- Hence no compatibility measure is ever full at A's level (A12 with A13). -/
theorem top_never_full (c : CompatFn) (p : Place) (h : p.Outside) (h1 : p.height = 1) :
    c.f p.departure < 1 := by
  have h0 := top_departure_pos p h h1
  have := c.anti (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr h0.le) h0
  rw [c.at_zero] at this
  exact this

/-- But departure at A's level comes arbitrarily close to 0: for every `ε > 0` there is an
admissible A-level expression with departure below `ε` (in every direction). -/
theorem top_departure_inf (θ : Real.Angle) {ε : ℝ} (hε : 0 < ε) :
    ∃ p : Place, p.Outside ∧ p.height = 1 ∧ p.direction = θ ∧ p.departure < ε := by
  refine ⟨⟨1, θ, ε / 2, ⟨by norm_num, le_rfl⟩, by positivity⟩, ⟨?_, ?_⟩, rfl, rfl, ?_⟩
  · show coneRadius 1 ≤ ε / 2
    unfold coneRadius; linarith
  · rintro ⟨-, h⟩
    have : (ε / 2 : ℝ) = 0 := h
    linarith
  · show ε / 2 - coneRadius 1 < ε
    unfold coneRadius; linarith

/-- The approved encoding makes A-level rays applicable (compatible with A in S51's sense).
Rule R-a would have to change this, which D04 does not list among its costs. -/
theorem top_ray_applicable (θ : Real.Angle) : Applicable (1, θ) :=
  applicable_of_height 1 θ ⟨by norm_num, le_rfl⟩

#print axioms top_departure_pos
#print axioms top_never_full
#print axioms top_departure_inf
#print axioms top_ray_applicable

end Obelisk.Deep2.D04Attack
