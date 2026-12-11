import Mathlib
import ObeliskV6.Analysis.TunnellingHolonomy
import ObeliskV6.Analysis.Information.FormTemperature
import ObeliskV6.Analysis.Information.EntanglementEquilibrium

/-!
# The holonomy of a square fixes a temperature, not an area

Mathlib. The hand-off from the transport route to entanglement equilibrium (`DRAFT.md` T3(iii),
`Bridges.CutHolonomy`). **Reading** (declared): the reduced state of a cell crossed by a square of
cells is the square's holonomy, normalised; this joins `Analysis.TunnellingHolonomy` (a real square
with cross-ratio `x > 0` has `tr H/2 = −cosh(log x)`, `square_rapidity`: a boost of rapidity
`2|log x|`, the tunnelling rate per loop) to `Information.FormTemperature` (distance from the centre,
boost rapidity and inverse temperature are one quantity, the log-odds `ℓ`).

**1. A square is a cell state with odds `x²` (declared reading).** In its eigenbasis the square
holonomy is `−diag(x, 1/x)` (trace `−(x + 1/x)`, `PortTransport.square_trace`). Dropping the
overall sign `−1` to obtain the positive operator `diag(x, 1/x)` is part of the declared reading;
normalised, `diag(x, 1/x)` has eigenvalues `p = x²/(1 + x²)` and `1 − p` (`square_state`), so odds
`p/(1 − p) = x²` (`square_odds`) and log-odds `ℓ = 2 log x` (`square_logOdds`): **the square's
tunnelling rate is this positive reading's inverse temperature** against the boost generator
`−Z/2`, and its Bloch length is `r = (x² − 1)/(x² + 1)` (`square_bloch`).

**2. The `2π` as a cross-ratio.** `bw_iff_cross_ratio`: for `x ≥ 1`, `ℓ = 2π` exactly when
`x = e^π` (equivalently `r = tanh π`, `FormTemperature.at_two_pi`), i.e. the algebraic equivalence
`2 log x = 2π ↔ x = e^π` in this reading. Bisognano–Wichmann's inverse temperature is not derived
here; matching `ℓ = 2π` picks the cross-ratio `e^π`.

**3. Equilibrium at the square's temperature.** `equilibrium_square`: with the reduced law the
Gibbs law at `β = 2 log x` (`EntanglementEquilibrium.equilibrium_iff`), the generalised entropy of
a varied cut is stationary exactly when `η δN = −2 log x · δ⟨H⟩`; at `x = e^π` this is
`η δN = −2π δ⟨H⟩`, Jacobson's balance.

**4. What this decides.** The holonomy on loops crossing a cut fixes the **temperature** side of
Jacobson's balance: `β = 2|log x|`, a dimensionless rapidity. It does not fix the **area** side:
every holonomy invariant is unchanged by rescaling ports and cells (`CutHolonomy.cross_scale`,
`hol_commutes_scale`), so the entropy per unit area `η_A`, hence `G`, and the `2 log 2` Planck
areas per crossing word of `EntanglementEquilibrium`'s matching, stay a match, not a prediction
(the closed route in `OPEN.md`). Loop size gives a length only in the hyperbolic disc of forms, a
count of e-folds, not a unit of area.
-/
namespace ObeliskV6.Analysis.HolonomyTemperature

open Real

/-! ## 1. A square is a cell state with odds `x²` -/

/-- The larger eigenvalue of `diag(x, 1/x)` normalised. -/
noncomputable def sqP (x : ℝ) : ℝ := x / (x + 1 / x)

theorem square_state {x : ℝ} (hx : 0 < x) :
    sqP x = x ^ 2 / (1 + x ^ 2) ∧ 1 - sqP x = 1 / (1 + x ^ 2) := by
  unfold sqP
  have h1 : 0 < 1 + x ^ 2 := by positivity
  constructor <;> field_simp <;> ring

theorem square_odds {x : ℝ} (hx : 0 < x) : sqP x / (1 - sqP x) = x ^ 2 := by
  obtain ⟨_, h2⟩ := square_state hx
  rw [h2, (square_state hx).1]
  have : 0 < 1 + x ^ 2 := by positivity
  field_simp

/-- The Bloch length of the square's state along its axis. -/
theorem square_bloch {x : ℝ} (hx : 0 < x) : 2 * sqP x - 1 = (x ^ 2 - 1) / (x ^ 2 + 1) := by
  rw [(square_state hx).1]
  have : 0 < 1 + x ^ 2 := by positivity
  field_simp; ring

/-- **The log-odds of the square's state is `2 log x`, its tunnelling rate.** -/
theorem square_logOdds {x : ℝ} (hx : 0 < x) :
    ObeliskV6.Analysis.Information.CrossRatioInfo.logOdds (2 * sqP x - 1) = 2 * log x := by
  unfold ObeliskV6.Analysis.Information.CrossRatioInfo.logOdds
  rw [square_bloch hx]
  have h1 : 0 < x ^ 2 + 1 := by positivity
  have e : (1 + (x ^ 2 - 1) / (x ^ 2 + 1)) / (1 - (x ^ 2 - 1) / (x ^ 2 + 1)) = x ^ 2 := by
    field_simp; ring
  rw [e, Real.log_pow]; push_cast; ring

/-! ## 2. The `2π` as a cross-ratio -/

/-- **Bisognano–Wichmann's `2π` is the cross-ratio `e^π`.** -/
theorem bw_iff_cross_ratio {x : ℝ} (hx : 1 ≤ x) :
    ObeliskV6.Analysis.Information.CrossRatioInfo.logOdds (2 * sqP x - 1) = 2 * π ↔ x = exp π := by
  have hx0 : 0 < x := by linarith
  rw [square_logOdds hx0]
  constructor
  · intro h
    have : log x = π := by linarith
    rw [← this, exp_log hx0]
  · intro h; rw [h, log_exp]

/-! ## 3. Equilibrium at the square's temperature -/

open ObeliskV6.Analysis.Information.EntanglementEquilibrium in
/-- **Equilibrium at the temperature of a crossing square.** -/
theorem equilibrium_square {ι : Type*} [Fintype ι] {p H q : ι → ℝ} {x Z η δN : ℝ} {N : ℝ → ℝ}
    (hZ : 0 < Z) (hp : ∀ i, p i = exp (-(2 * log x) * H i) / Z) (hq : ∑ i, q i = 0)
    (hN : HasDerivAt N δN 0) :
    HasDerivAt (sgen η N p q) 0 0 ↔ η * δN = -(2 * log x * ∑ i, q i * H i) :=
  equilibrium_iff hZ hp hq hN

/-- At `x = e^π` the balance is Jacobson's, `η δN = −2π δ⟨H⟩`. -/
theorem equilibrium_square_bw {ι : Type*} [Fintype ι] {p H q : ι → ℝ} {Z η δN : ℝ} {N : ℝ → ℝ}
    (hZ : 0 < Z) (hp : ∀ i, p i = exp (-(2 * log (exp π)) * H i) / Z) (hq : ∑ i, q i = 0)
    (hN : HasDerivAt N δN 0)
    (h0 : HasDerivAt (ObeliskV6.Analysis.Information.EntanglementEquilibrium.sgen η N p q) 0 0) :
    η * δN = -(2 * π * ∑ i, q i * H i) := by
  have := (equilibrium_square hZ hp hq hN).1 h0
  rwa [log_exp] at this

end ObeliskV6.Analysis.HolonomyTemperature
