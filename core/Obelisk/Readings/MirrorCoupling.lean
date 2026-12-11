
/-! **Carried into v6** from obelisk-v5 `Obelisk/Bridges/MirrorCoupling.lean` (main `cfbdb4f`). Proofs unchanged; only imports changed, and names that v6 had already defined are taken from v6. Adds second-order radial-angular differential symbols and boundary Cauchy-flux shears at radial distance `ρ` from `A` (not a touching ratio). -/
/-! Core-Lean certificates for the mirror-as-unitary computation (no Mathlib).

1. Monomial certificate of  U Δ_E U* = Δ_I + (X⁻² − Y⁻²)(∂θ² + 1/4).
   On X^a Y^b e^{imθ} both sides produce c₁ X^{a-2} Y^b + c₂ X^a Y^{b-2}.
   Left: X^{1/2}Y^{-1/2}(∂XX+∂YY+X⁻¹∂X−m²X⁻²)(X^{a-1/2}Y^{b+1/2}).
   Right: (∂XX+∂YY+Y⁻¹∂Y−m²Y⁻²)(X^aY^b) + (X⁻²−Y⁻²)(1/4−m²)X^aY^b.
   A second-order operator with these coefficient types is determined by its
   action on all such monomials (its symbol is a polynomial in a,b).
2. The defect never vanishes on an angular mode: 4m² ≠ 1 for integer m.
3. The action of the mirror at the boundary on Cauchy data (γI,νI,γE,νE) at
   distance ρ from A is an involution; in sheared fluxes it is the plain swap;
   it preserves value-continuous (δ) conditions and breaks δ′ and sealed Neumann.
-/

namespace Obelisk.MirrorCoupling

theorem defect_coeff_X (a m : Rat) :
    (a - 1/2)*(a - 3/2) + (a - 1/2) - m*m = a*(a-1) + (1/4 - m*m) := by
  grind

theorem defect_coeff_Y (b m : Rat) :
    (b + 1/2)*(b - 1/2) = (b*(b-1) + b - m*m) - (1/4 - m*m) := by
  grind

theorem angular_factor_ne_zero (m : Int) : 4*(m*m) ≠ 1 := by
  omega

/-- Mirror action on Cauchy data at Γ (outward normal derivatives on each side). -/
def tau (ρ : Rat) (c : Rat × Rat × Rat × Rat) : Rat × Rat × Rat × Rat :=
  let (gI, nI, gE, nE) := c
  (gE, nE - gE/ρ, gI, nI + gI/ρ)

theorem tau_involutive (ρ : Rat) (c : Rat × Rat × Rat × Rat) :
    tau ρ (tau ρ c) = c := by
  obtain ⟨gI, nI, gE, nE⟩ := c
  simp only [tau]
  have h1 : nI + gI/ρ - gI/ρ = nI := by grind
  have h2 : nE - gE/ρ + gE/ρ = nE := by grind
  rw [h1, h2]

/-- Sheared fluxes: ν̂I = νI + γI/(2ρ), ν̂E = νE − γE/(2ρ). -/
def shear (ρ : Rat) (c : Rat × Rat × Rat × Rat) : Rat × Rat × Rat × Rat :=
  let (gI, nI, gE, nE) := c
  (gI, nI + gI/(2*ρ), gE, nE - gE/(2*ρ))

def swap (c : Rat × Rat × Rat × Rat) : Rat × Rat × Rat × Rat :=
  let (gI, nI, gE, nE) := c
  (gE, nE, gI, nI)

theorem tau_is_swap_after_shear (ρ : Rat) (hρ : ρ ≠ 0) (c : Rat × Rat × Rat × Rat) :
    shear ρ (tau ρ c) = swap (shear ρ c) := by
  obtain ⟨gI, nI, gE, nE⟩ := c
  simp only [shear, tau, swap]
  have h1 : nE - gE/ρ + gE/(2*ρ) = nE - gE/(2*ρ) := by grind
  have h2 : nI + gI/ρ - gI/(2*ρ) = nI + gI/(2*ρ) := by grind
  rw [h1, h2]

/-- Value-continuous δ condition of strength σ (σ = 0 is transmission). -/
def IsDelta (σ : Rat) (c : Rat × Rat × Rat × Rat) : Prop :=
  c.1 = c.2.2.1 ∧ c.2.1 + c.2.2.2 = σ * c.1

theorem delta_tau_invariant (ρ σ : Rat) (c : Rat × Rat × Rat × Rat)
    (h : IsDelta σ c) : IsDelta σ (tau ρ c) := by
  obtain ⟨gI, nI, gE, nE⟩ := c
  simp only [IsDelta, tau] at h ⊢
  obtain ⟨h1, h2⟩ := h
  constructor
  · exact h1.symm
  · subst h1; grind

/-- Sealed Neumann on both sides is not mirror-compatible: (1,0,1,0) maps out. -/
theorem sealed_neumann_not_tau_invariant (ρ : Rat) (hρ : ρ ≠ 0) :
    ¬ ((tau ρ (1, 0, 1, 0)).2.1 = 0) := by
  simp only [tau]
  intro h
  have : (1:Rat)/ρ ≠ 0 := by
    intro h0
    have := Rat.div_mul_cancel (a := 1) hρ
    grind
  grind

/-- δ′ condition: flux continuity, value jump β·νI. -/
def IsDeltaPrime (β : Rat) (c : Rat × Rat × Rat × Rat) : Prop :=
  c.2.1 + c.2.2.2 = 0 ∧ c.1 - c.2.2.1 = β * c.2.1

theorem deltaPrime_not_tau_invariant (ρ β : Rat) (hρ : ρ ≠ 0) (hβ : β ≠ 0) :
    IsDeltaPrime β (β, 1, 0, -1) ∧ ¬ IsDeltaPrime β (tau ρ (β, 1, 0, -1)) := by
  constructor
  · simp only [IsDeltaPrime]; constructor <;> grind
  · simp only [IsDeltaPrime, tau]
    intro ⟨h1, _⟩
    -- new fluxes: (-1 - 0/ρ) + (1 + β/ρ) = β/ρ ≠ 0
    have hb : β/ρ ≠ 0 := by
      intro h0
      have e : β/ρ * ρ = β := Rat.div_mul_cancel hρ
      rw [h0] at e
      grind
    grind

end Obelisk.MirrorCoupling