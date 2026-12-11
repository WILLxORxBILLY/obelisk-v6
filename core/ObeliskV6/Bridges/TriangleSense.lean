import ObeliskV6.Bridges.PortTransport

/-!
# Bridges — the game and the holonomy turn the same way on a triangle

Lean core only. Join of the games triple number (C55) and the cell transport (C67). A transport squared is minus the product of the two agents' reflections (`transport_sq`: T² = −R_bc R_ab), so tr(R_X R_Y) = −2 for agents sharing a port gives both the triple number −8 and the quarter turn. The triangle holonomy is a combination of its three agents (`triangle_span`: 2H = 2R_ab + R_bc + R_ca), and `triangle_sense`: ω · [a, H a] = −8([a,b][c,a])², so the definite form v ↦ [v, Hv] has the sign of −ω: the rock–paper–scissors direction of the game is the rotation direction of the holonomy. The game is zero on chordless cycles of length ≥ 4, where the transport is a quarter turn (odd) or a boost by the alternating bracket product (even), `CycleHolonomy`.

**Relation to what is proved.** `PortTransport.star_triangle_games` already pairs the two facts
side by side (a star is flat with triple number `0`; a triangle has `H² = −1` with triple number
`−8[a,b][b,c][c,a]`). This module joins them: the two constants have one source
(`transport_sq`), the holonomy is a combination of the three agents (`triangle_span`), and the
sign of the triple number is the sense of the quarter turn (`triangle_sense`). Longer cycles:
`CycleHolonomy`. -/
namespace ObeliskV6.Bridges.TriangleSense
open Obelisk.ExteriorField Obelisk.Games ObeliskV6.Bridges.PortTransport

variable {α : Type} [Lean.Grind.Field α]

/-- A traceless element `[[a, b], [c, −a]]` acting on a port vector. -/
def act (A : TL α) (v : Port α) : Port α := ⟨A.a * v.u + A.b * v.v, A.c * v.u - A.a * v.v⟩

/-- The agent `{p, q}` scaled by `1/[p, q]`: the reflection fixing the lines `p` and `q`. -/
def refl (p q : Port α) (v : Port α) : Port α := smulP (bracket p q)⁻¹ (act (el ⟨p, q⟩) v)

theorem refl_sq (p q : Port α) (h : bracket p q ≠ 0) (v : Port α) : refl p q (refl p q v) = v := by
  have e : bracket p q * (bracket p q)⁻¹ = 1 := Lean.Grind.Field.mul_inv_cancel h
  cases p; cases q; cases v
  simp only [refl, act, el, smulP, bracket, Port.mk.injEq] at *
  constructor <;> grind

/-- **A transport is a square root of minus the product of the two agents' reflections.** -/
theorem transport_sq (a b c : Port α) (hab : bracket a b ≠ 0) (hbc : bracket b c ≠ 0) (v : Port α) :
    transport a b c (transport a b c v) = negP (refl b c (refl a b v)) := by
  have hcb : bracket c b ≠ 0 := fun h => hbc (by simp only [bracket] at h ⊢; grind)
  have e1 : bracket a b * (bracket a b)⁻¹ = 1 := Lean.Grind.Field.mul_inv_cancel hab
  have e2 : bracket b c * (bracket b c)⁻¹ = 1 := Lean.Grind.Field.mul_inv_cancel hbc
  have e3 : bracket c b * (bracket c b)⁻¹ = 1 := Lean.Grind.Field.mul_inv_cancel hcb
  cases a; cases b; cases c; cases v
  simp only [transport, refl, act, el, addP, smulP, negP, bracket, Port.mk.injEq] at *
  constructor <;> grind

/-- **The triangle holonomy is a combination of its three agents:**
`2 H = 2 R_{ab} + R_{bc} + R_{ca}`. -/
theorem triangle_span (a b c : Port α) (hab : bracket a b ≠ 0) (hbc : bracket b c ≠ 0)
    (hca : bracket c a ≠ 0) (v : Port α) :
    addP (triangleHol a b c v) (triangleHol a b c v) =
      addP (addP (refl a b v) (refl a b v)) (addP (refl b c v) (refl c a v)) := by
  have hba : bracket b a ≠ 0 := fun h => hab (by simp only [bracket] at h ⊢; grind)
  have hcb : bracket c b ≠ 0 := fun h => hbc (by simp only [bracket] at h ⊢; grind)
  have hac : bracket a c ≠ 0 := fun h => hca (by simp only [bracket] at h ⊢; grind)
  have e1 : bracket a b * (bracket a b)⁻¹ = 1 := Lean.Grind.Field.mul_inv_cancel hab
  have e2 : bracket b c * (bracket b c)⁻¹ = 1 := Lean.Grind.Field.mul_inv_cancel hbc
  have e3 : bracket c a * (bracket c a)⁻¹ = 1 := Lean.Grind.Field.mul_inv_cancel hca
  have e4 : bracket b a * (bracket b a)⁻¹ = 1 := Lean.Grind.Field.mul_inv_cancel hba
  have e5 : bracket c b * (bracket c b)⁻¹ = 1 := Lean.Grind.Field.mul_inv_cancel hcb
  have e6 : bracket a c * (bracket a c)⁻¹ = 1 := Lean.Grind.Field.mul_inv_cancel hac
  cases a; cases b; cases c; cases v
  simp only [triangleHol, transport, refl, act, el, addP, smulP, bracket, Port.mk.injEq] at *
  constructor <;> grind

/-- **The game's curl turns the way the holonomy turns:**
`ω(ab, bc, ca) · [a, H a] = −8 ([a,b][c,a])²`, so `[a, H a]` has the sign of `−ω`. -/
theorem triangle_sense (a b c : Port α) (hab : bracket a b ≠ 0) (hbc : bracket b c ≠ 0)
    (hca : bracket c a ≠ 0) :
    triple (el ⟨a, b⟩) (el ⟨b, c⟩) (el ⟨c, a⟩) * bracket a (triangleHol a b c a) =
      -8 * ((bracket a b * bracket c a) * (bracket a b * bracket c a)) := by
  have hba : bracket b a ≠ 0 := fun h => hab (by simp only [bracket] at h ⊢; grind)
  have hcb : bracket c b ≠ 0 := fun h => hbc (by simp only [bracket] at h ⊢; grind)
  have hac : bracket a c ≠ 0 := fun h => hca (by simp only [bracket] at h ⊢; grind)
  have e1 : bracket a b * (bracket a b)⁻¹ = 1 := Lean.Grind.Field.mul_inv_cancel hab
  have e2 : bracket b c * (bracket b c)⁻¹ = 1 := Lean.Grind.Field.mul_inv_cancel hbc
  have e3 : bracket c a * (bracket c a)⁻¹ = 1 := Lean.Grind.Field.mul_inv_cancel hca
  have e4 : bracket b a * (bracket b a)⁻¹ = 1 := Lean.Grind.Field.mul_inv_cancel hba
  have e5 : bracket c b * (bracket c b)⁻¹ = 1 := Lean.Grind.Field.mul_inv_cancel hcb
  have e6 : bracket a c * (bracket a c)⁻¹ = 1 := Lean.Grind.Field.mul_inv_cancel hac
  cases a; cases b; cases c
  simp only [triple, trMul, comm, el, triangleHol, transport, addP, smulP, bracket] at *
  grind

end ObeliskV6.Bridges.TriangleSense
