import Mathlib

/-!
# Cited — the modular flow of the vacuum on a wedge, and entanglement equilibrium

Mathlib (real numbers only). Unproved field-theoretic and gravitational facts, stated as `Prop`
hypotheses with their sources, never as axioms. The sentences quoted below were read from the
papers (arXiv texts named with each); the `Prop`s are the finite hypotheses
`Analysis.Information.EntanglementEquilibrium` uses, and each scope note says what the rendering
keeps and what it drops.

## The sources, quoted

* **Brunetti–Guido–Longo.** R. Brunetti, D. Guido and R. Longo, "Modular structure and duality in
  conformal quantum field theory", Commun. Math. Phys. 156 (1993) 201–219, arXiv:funct-an/9302008.
  Section 1, the wedge `W₁ = {x ∈ M : x¹ > |x⁰|}`: "The group `Λ^{W₁}_t` is the one-parameter group
  of pure Lorentz transformations (boosts) along the `x¹` axis; its action on `(x⁰, x¹)` is given
  by the matrices `( cosh 2πt  −sinh 2πt ; −sinh 2πt  cosh 2πt )`". Theorem 2.3 (ii): "If `O` is a
  region in `K̃`, `Δ_O` the modular operator for `(R(O), Ω)` and `U_O(t)` the unitary associated
  with `Λ^O_t`, then `Δ^{it}_O = U_O(t)`." Theorem 3.3 (ii), for Poincaré covariant nets with
  geometric wedge modular groups and the distal split property, `d > 2`: "`Δ^{it}_W = U_W(t)` where
  `Δ_W` is the modular operator for `(R(W), Ω)` and `U_W(t)` is the unitary representation of the
  boosts which preserve `W`."
  *Scope.* The algebraic form of Bisognano–Wichmann (J. J. Bisognano and E. H. Wichmann, J. Math.
  Phys. 16 (1975) 985–1007; 17 (1976) 303–321, the Wightman-field original). The modular group at
  parameter `t` is the boost at rapidity `2πt`; the vacuum is KMS at inverse temperature `1` for
  the modular group, hence at inverse temperature `2π` against the boost generator at unit
  rapidity. That last step is the reading `ModularAtTwoPi` renders.

* **Jacobson, entanglement equilibrium.** T. Jacobson, "Entanglement equilibrium and the Einstein
  equation", Phys. Rev. Lett. 116 (2016) 201101, arXiv:1505.04753 (v4). The hypothesis (MVEH):
  "When the geometry and quantum fields are simultaneously varied from maximal symmetry, the
  entanglement entropy in a small geodesic ball is maximal at fixed volume." The period, eq. (14):
  "The vacuum state of any QFT, restricted to the diamond, can be expressed (formally) as a thermal
  density matrix, `ρ = Z⁻¹ exp(−K/T)`, `T = ℏ/2π`, (14) where `K` is the "modular Hamiltonian". The
  temperature `T = ℏ/2π` is factored out here so that `K` will be the generator of Lorentz boosts,
  i.e. hyperbolic angle shifts, at the edge of the diamond." Its first-law consequence, eq. (16):
  "`δS = (2π/ℏ) δ⟨K⟩`". The balance, eqs. (12)–(13): "`δS_UV = η δA`", "`δS_tot = η δA + δS_IR`", and
  "The MVEH implies that the total entropy variation (13) is zero at first order, and negative for
  finite variations, when comparing to a maximally symmetric spacetime with the volume of `Σ` held
  fixed." With eq. (27), "`G = 1/(4ℏη)`".
  *Scope.* Eq. (14) is "formal" in the paper; `K` is the boost generator (a local operator) only for
  a CFT on the diamond, or any Poincaré invariant QFT on the Rindler wedge (its refs. [29], [30]).
  `ℏ = 1` here, so `exp(−K/T) = exp(−2πK)`.

* **The linearised version.** T. Faulkner, M. Guica, T. Hartman, R. C. Myers and M. Van Raamsdonk,
  "Gravitation from entanglement in holographic CFTs", JHEP 03 (2014) 051, arXiv:1312.7856: the first
  law `δS = δ⟨K⟩` for all ball-shaped regions is equivalent to the linearised Einstein equation
  around the vacuum. Named for the comparison in the header of `EntanglementEquilibrium`; nothing is
  stated from it, and it was not re-read for this module.

## What is stated

* `ModularAtTwoPi p H`: Jacobson eq. (14) with `ℏ = 1`, equivalently Brunetti–Guido–Longo
  Theorem 2.3 (ii) read at unit rapidity, at one cut: the reduced law `p` is the Gibbs law of the
  boost generator `H` at inverse temperature `2π`.
* `MaxVacuumEntanglement Sgen`: the first-order half of the MVEH, for a one-parameter variation
  `ε ↦ Sgen ε` of `δS_tot` at fixed volume: its first variation at the vacuum is zero.
-/
namespace ObeliskV6.Analysis.Information.EquilibriumCited

/-- Jacobson, PRL 116 (2016) 201101, eq. (14): "`ρ = Z⁻¹ exp(−K/T)`, `T = ℏ/2π`", `K` the boost
generator; with Brunetti–Guido–Longo, CMP 156 (1993), Theorem 2.3 (ii), "`Δ^{it}_O = U_O(t)`", the
boost at rapidity `2πt`. At one cut, `ℏ = 1`: the vacuum's reduced law is `e^{−2πH}/Z`. -/
def ModularAtTwoPi {ι : Type*} [Fintype ι] (p H : ι → ℝ) : Prop :=
  ∃ Z : ℝ, 0 < Z ∧ ∀ i, p i = Real.exp (-(2 * Real.pi) * H i) / Z

/-- Jacobson, PRL 116 (2016) 201101: "the entanglement entropy in a small geodesic ball is maximal
at fixed volume"; "the total entropy variation (13) is zero at first order". -/
def MaxVacuumEntanglement (Sgen : ℝ → ℝ) : Prop :=
  HasDerivAt Sgen 0 0

end ObeliskV6.Analysis.Information.EquilibriumCited
