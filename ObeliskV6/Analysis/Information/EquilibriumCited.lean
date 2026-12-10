import Mathlib

/-!
# Cited — the modular flow of the vacuum on a wedge, and entanglement equilibrium

Mathlib (real numbers only). Unproved field-theoretic and gravitational facts, stated as `Prop`
hypotheses with their sources, never as axioms. The papers were not re-read for this module; the
statements below are the standard statements of the results named, written as the finite
hypotheses `Analysis.Information.EntanglementEquilibrium` uses, not quotations.

## The sources

* **Bisognano–Wichmann.** J. J. Bisognano and E. H. Wichmann, "On the duality condition for a
  Hermitian scalar field", J. Math. Phys. 16 (1975) 985–1007, and "On the duality condition for
  quantum fields", J. Math. Phys. 17 (1976) 303–321. For the vacuum of a Wightman field restricted
  to a Rindler wedge, the modular operator is `Δ^{is} = U(Λ(−2πs))`, the boost: the reduced state is
  thermal at inverse temperature `2π` against the boost generator.
* **Entanglement equilibrium.** T. Jacobson, "Entanglement equilibrium and the Einstein equation",
  Phys. Rev. Lett. 116 (2016) 201101, arXiv:1505.04753. Hypothesis: the vacuum entanglement entropy
  of a small geodesic ball is maximal at fixed volume, so its generalised entropy (an area term
  `η δA` plus the matter term) is stationary under first-order variations at fixed volume; with
  `δS_matter = 2π δ⟨K⟩` this is equivalent to the Einstein equation.
* **The linearised version.** T. Faulkner, M. Guica, T. Hartman, R. C. Myers and M. Van Raamsdonk,
  "Gravitation from entanglement in holographic CFTs", JHEP 03 (2014) 051, arXiv:1312.7856: the first
  law `δS = δ⟨K⟩` for all ball-shaped regions is equivalent to the linearised Einstein equation
  around the vacuum. Named for the comparison in the header of `EntanglementEquilibrium`; nothing is
  stated from it.

## What is stated

* `ModularAtTwoPi p H`: the finite rendering of Bisognano–Wichmann at one cut: the reduced law `p`
  is the Gibbs law of the boost generator `H` at inverse temperature `2π`.
* `MaxVacuumEntanglement Sgen`: Jacobson's hypothesis, for a one-parameter variation `ε ↦ Sgen ε`
  of the generalised entropy at fixed volume: its first variation at the vacuum is zero.
-/
namespace ObeliskV6.Analysis.Information.EquilibriumCited

/-- Bisognano–Wichmann (J. Math. Phys. 16 (1975) 985; 17 (1976) 303), at one cut: the vacuum's
reduced law is `e^{−2πH}/Z` for the boost generator `H`. -/
def ModularAtTwoPi {ι : Type*} [Fintype ι] (p H : ι → ℝ) : Prop :=
  ∃ Z : ℝ, 0 < Z ∧ ∀ i, p i = Real.exp (-(2 * Real.pi) * H i) / Z

/-- Jacobson (Phys. Rev. Lett. 116 (2016) 201101): the vacuum entanglement of a small region is
maximal at fixed volume, so the first variation of the generalised entropy vanishes. -/
def MaxVacuumEntanglement (Sgen : ℝ → ℝ) : Prop :=
  HasDerivAt Sgen 0 0

end ObeliskV6.Analysis.Information.EquilibriumCited
