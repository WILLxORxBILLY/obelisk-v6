import Mathlib
import ObeliskV6.Analysis.Information.EntanglementEquilibrium

/-!
# Entanglement equilibrium to the nonlinear null equation, and exactly at second order

Mathlib. A reading: it takes the metric of the cells' cones in the conformally flat form `η / f²`
(`Bridges.ConeField`, `Bridges.NullVacuum`: `f > 0` the conformal factor) and declares the area
element of a cut to scale as `f⁻²`. With that, entanglement equilibrium along every null direction
gives the **nonlinear** null–null Einstein equation in this sector, and the generalised entropy is
known exactly at second order.

**1. Raychaudhuri for a conformal factor** (`area_second_variation`). Along a null line, with
`A(λ) = f(λ)⁻²` and a stationary cut (`f'(0) = 0`, zero expansion): `A''(0) = −2 f''(0)/f(0)³`, so
`A''/A = −2 f''/f = −R_kk` with `R_kk = 2 (k·∂)² f / f` for `g = η/f²` (`NullVacuum`'s header; that
formula for the Ricci tensor of a conformally flat metric is classical and used, not proved, here).
This is the Raychaudhuri equation at zero expansion and shear, exact (not linearised) in this sector.

**2. Equilibrium on every null direction gives the nonlinear null equation**
(`nonlinear_null_equation`). Jacobson's Clausius relation along a null generator, in its pointwise
form `−η A'' = (2π/ħ) T_kk A` (`EquilibriumCited`-style hypothesis `clausius`: the entropy change
`η δA` balances the boost energy flux `2π/ħ · T_kk` at `β = 2π`; Jacobson, Phys. Rev. Lett. 75 (1995)
1260), turns with §1 into `f'' = (π/(ħη)) T_kk f`. With `η = 1/(4Għ)` this is **`f'' = 4πG T_kk f`**,
`NullVacuum`'s equation, which is the exact null–null Einstein equation `R_kk = 8πG T_kk` for
`g = η/f²`. Nothing is linearised: `f` enters exactly.

**3. From null–null to the tensor equation.** `NullVacuum.null_forces_eta` proves the algebraic half:
a symmetric form vanishing on the null cone is a multiple of `η`, so `R_ab − 8πG T_ab = Φ g_ab` at
each point. That `Φ` is `½R − Λ` with `Λ` constant is the contracted Bianchi identity with
`∇ᵃT_ab = 0` (Jacobson 1995; Jacobson, Phys. Rev. Lett. 116 (2016) 201101): cited, the one
differential step. `NullVacuum.quadratic_vacua` exhibits the free `Λ`.

**4. Second order, exactly** (`sgen_second_order`). For any perturbed law `σ` of the same total,
`S_gen(σ) − S_gen(p) = η ΔN + Δ⟨K⟩ − D(σ ‖ p)` (from `FirstLaw.first_law_exact`): the generalised
entropy is known to all orders, and `sgen_max_iff`: when the first-order balance holds
(`η ΔN + Δ⟨K⟩ = 0` at linear order), the vacuum is a maximum of `S_gen` exactly when the
second-order area term `η ΔN₂` does not exceed the relative entropy. On the gravity side the
second-order term is the canonical energy (Hollands–Wald, Commun. Math. Phys. 321 (2013) 629;
Lashkari–Van Raamsdonk, JHEP 04 (2016) 153), cited, not stated.

**Outside this sector.** With Weyl curvature the step is that the Lorentz parts of loop holonomies
(`Bridges.SelfDualHolonomy`) converge to the Riemann tensor (Regge, Nuovo Cimento 19 (1961) 558;
Cheeger–Müller–Schrader, Commun. Math. Phys. 92 (1984) 405), or the self-dual Plebański form: cited.

**The area per crossing, scanned against the holonomy** (a boundary, recorded in `OPEN.md`). With
Regge's action per hinge `A ε/(8πGħ)` set to one bit per crossing cell, `A/(Għ) = 8π ln 2/ε`; the
entropy side gives `4 ln 2`, so they agree only at `ε = 2π`. The triangle's quarter turn as a deficit
`π/2` gives `16 ln 2` (factor 4 off); its rotation on the forms, `π` (`H² = −1`), gives `8 ln 2`
(factor 2); two triangles per crossing cell (two crossing words, `AreaLawN.area_law_half`) give
`2π` and `4 ln 2`: the conical (Euclidean) form of the same entropy, whose period `2π` is
Bisognano–Wichmann's `β`. So the holonomy is consistent with the `2π` but supplies no second,
independent `G`.
-/
namespace ObeliskV6.Analysis.NonlinearEquilibrium

open Real ObeliskV6.Analysis.Information.Shannon ObeliskV6.Analysis.Information.FirstLaw

/-! ## 1. Raychaudhuri for a conformal factor -/

/-- **`(f⁻²)'' = −2 f''/f³` at a stationary point.** -/
theorem area_second_variation {f f' : ℝ → ℝ} {f2 : ℝ} (hpos : ∀ t, 0 < f t)
    (hf : ∀ t, HasDerivAt f (f' t) t) (hf' : HasDerivAt f' f2 0) (h0 : f' 0 = 0) :
    HasDerivAt (fun t => -2 * f' t * (f t)⁻¹ ^ 3) (-2 * f2 / f 0 ^ 3) 0 ∧
      ∀ t, HasDerivAt (fun s => (f s)⁻¹ ^ 2) (-2 * f' t * (f t)⁻¹ ^ 3) t := by
  constructor
  · have hinv := ((hf 0).inv (hpos 0).ne').pow 3
    have := (hf'.const_mul (-2)).mul hinv
    convert this using 1
    have : f 0 ≠ 0 := (hpos 0).ne'
    simp only [Pi.inv_apply, Pi.pow_apply, h0]; field_simp; ring
  · intro t
    have h2 := ((hf t).inv (hpos t).ne').pow 2
    convert h2 using 1
    have : f t ≠ 0 := (hpos t).ne'
    simp only [Pi.inv_apply, Nat.cast_ofNat, show (2 - 1 : ℕ) = 1 from rfl, pow_one]
    field_simp

/-! ## 2. Equilibrium on every null direction gives the nonlinear null equation -/

/-- **The nonlinear null equation.** From `A = f⁻²`, `A''(0) = −2 f''(0)/f(0)³` and Jacobson's
pointwise Clausius relation `−η A'' = (2π/ħ) T A`: `f'' = (π/(ħη)) T f`. -/
theorem nonlinear_null_equation {f0 f2 A0 A2 η ħ T : ℝ} (hf0 : 0 < f0) (hη : η ≠ 0) (hħ : ħ ≠ 0)
    (hA0 : A0 = (f0⁻¹) ^ 2) (hA2 : A2 = -2 * f2 / f0 ^ 3)
    (clausius : -η * A2 = 2 * π / ħ * T * A0) :
    f2 = π / (ħ * η) * T * f0 := by
  rw [hA0, hA2] at clausius
  have hf : f0 ≠ 0 := hf0.ne'
  field_simp at clausius ⊢
  linarith [clausius]

/-- With `η = 1/(4Għ)`: `f'' = 4πG T f`, the null–null Einstein equation for `g = η/f²`. -/
theorem einstein_null {f0 f2 G ħ T : ℝ} (hG : G ≠ 0) (hħ : ħ ≠ 0)
    (h : f2 = π / (ħ * (1 / (4 * G * ħ))) * T * f0) : f2 = 4 * π * G * T * f0 := by
  rw [h]; field_simp

/-! ## 4. Second order, exactly -/

variable {ι : Type*} [Fintype ι]

/-- **The generalised entropy to all orders:** `ΔS_gen = η ΔN + Δ⟨K⟩ − D(σ ‖ p)`. -/
theorem sgen_second_order {p σ : ι → ℝ} (hp : ∀ i, 0 < p i) (hσ : ∀ i, 0 ≤ σ i)
    (η N0 N1 : ℝ) :
    (η * N1 + ent σ) - (η * N0 + ent p) =
      η * (N1 - N0) + (energy p σ - energy p p) - relEnt σ p := by
  have h := first_law_exact hp hσ
  linarith

/-- **When the linear balance holds, the vacuum is a maximum exactly when the second-order area
term does not exceed the relative entropy.** -/
theorem sgen_max_iff {p σ : ι → ℝ} (hp : ∀ i, 0 < p i) (hσ : ∀ i, 0 ≤ σ i)
    (η N0 N1 N2 : ℝ) (hbal : η * (N1 - N0 - N2) + (energy p σ - energy p p) = 0) :
    (η * N1 + ent σ) - (η * N0 + ent p) ≤ 0 ↔ η * N2 ≤ relEnt σ p := by
  rw [sgen_second_order hp hσ]
  constructor <;> intro h <;> linarith

end ObeliskV6.Analysis.NonlinearEquilibrium
