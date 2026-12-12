import Mathlib
import ObeliskV6.Analysis.Information.FirstLaw
import ObeliskV6.Analysis.Information.AreaLawN
import ObeliskV6.Analysis.Information.EquilibriumCited
import ObeliskV6.Analysis.Information.CutBits

/-!
# Entanglement equilibrium across a cut: the vacuum is stationary, and at `β = 2π` a change of the
# crossing count is balanced by the boost charge

Mathlib. A reading (it declares one structure, a variation of a cut's crossing content, below). It
puts together `AreaLawN` (the entropy of a cut is half its crossing words), `FirstLaw`
(`δS = δ⟨K⟩`) and the thermal form of a reduced law (`BoostTemperature`, `FormTemperature`), with
Bisognano–Wichmann and Jacobson's entanglement-equilibrium hypothesis as cited hypotheses
(`EquilibriumCited`). This is `DRAFT.md` T3(iii): stationarity of the entropy under variations
gives a field equation.

**1. The vacuum is stationary on its support across every cut** (`vacuum_stationary`). For a
Lagrangian `L` of the `n`-cell words and any cut `A`, with `k = |A| − dim L_A`: `2k` is the number
of independent words of `L` crossing the cut (`AreaLawN.area_law_half`); the flat law on `2^k`
directions — the reduced state of `L`'s joint fixed direction on its support (the standard
stabiliser reduction, as in `AreaLawN`, not formalised) — has entropy `k log 2`; and its first
variation vanishes under every **support-preserving** perturbation of total `0`. (Perturbations that
move weight off the support of a pure reduced state, e.g. `|00⟩` with `k = 0` perturbed to
`diag(1 − ε, ε)`, have `dS/dε → +∞` as `ε ↓ 0` and are not stationary; see `FirstLaw`.) This holds
in particular for the duality-symmetric vacua of `VacuumWords`.

**2. The first law against a generator.** `gibbs_modH`: for `p = e^{−βH}/Z` the modular
Hamiltonian is `K = βH + log Z`; `first_law_gibbs`: so `δS = β δ⟨H⟩` to first order, with
`δ⟨H⟩ = Σ q H` the change of the charge of `H`.

**3. Equilibrium (the declared structure).** A *variation of a cut's crossing content* is a
one-parameter family `ε ↦ (N ε, p + ε q)`: `N : ℝ → ℝ` is a declared real-valued smooth crossing
measure with derivative `δN` at `0`, and `p + ε q` is the reduced law, at a fixed number of cells
(the volume, held fixed as in Jacobson's argument). **Discrete-to-smooth caveat:** an actual
integer-valued crossing count `N(ε) ∈ ℤ` on a finite cut that is differentiable at `0` is locally
constant there and therefore has `δN = 0`; joining the integer count of `AreaLawN` to a
real-valued differentiable `N` (via coarse-graining, an expectation over cuts as in
`ExpectedCrossingCount`, or a continuum limit) is separate from this module. The generalised
entropy is `S_gen = η N + S(p + ε q)`, with `η` the entropy per crossing word. `sgen_deriv`: its
first variation is `η δN + β δ⟨H⟩`; `equilibrium_iff`: it is stationary (`0`) **if and only if**
`η δN = −β δ⟨H⟩` (so `EquilibriumCited.MaxVacuumEntanglement` is equivalent to the balance
conclusion through `equilibrium_iff`).
* `equilibrium_relation`: under `EquilibriumCited.ModularAtTwoPi` (Bisognano–Wichmann) and
  `EquilibriumCited.MaxVacuumEntanglement` (Jacobson 2016), `η δN = −2π δ⟨H⟩`.
* `equilibrium_bits`: with `η = ½ log 2` per crossing word (one bit per two crossing words,
  `AreaLawN.area_law_half`, in nats): **`½ log 2 · δN = −2π δ⟨H⟩`**: a change in the number of
  words crossing the cut is balanced by the change in boost charge crossing it.
* `equilibrium_area`: with the area of `CutBits` (`cutArea u k = u k` for `k` crossed cells, two
  crossing words per saturated cell, `u` free by `CutBits.eta_rescale`), `A ε = u N ε / 2`, and
  `η_A = CutBits.eta u = log 2 / u` per unit area: **`η_A δA = −2π δ⟨H⟩`**, Jacobson's equilibrium
  term for term, with the area of one cell `u` left free. `cutArea_matches`: at `N = 2k` this `A` is
  `cutArea u k`.
* `flat_rigid`: at `β = 0` (the derivation's own vacuum, flat, `FiniteWedge.half_flat`),
  stationarity forces `δN = 0`: with no temperature there is no charge to balance a change of the
  cut. The `2π` is what lets the cut's shape respond.

**Where the thermal state at `β = 2π` comes from.** Not from the Lagrangian vacuum. A Lagrangian
(stabiliser) state has a flat entanglement spectrum *on its support* across every cut (§1): for an
entangled cut (`k ≥ 1`) its inverse temperature on its support against any generator is `0`
(`flat_rigid`; `FiniteWedge.half_flat`), while for a product cut (`k = 0`, such as `|00⟩`) the
reduced state is pure (Bloch radius `r = 1`, sitting on the boundary with `β → ∞`); in neither case
can `β = 2π` be read off it. The state of §3 is a separate one: a reduced law `p` that is Gibbs at
`2π` against
the boost generator, which is the hypothesis `EquilibriumCited.ModularAtTwoPi` (Bisognano–Wichmann,
a continuum statement, cited). On finitely many cells the matching state is the `FiniteWedge` family
`ψ_p` at `p = e^{2π}/(1 + e^{2π})` (`FiniteWedge.bw_iff`), which is not a stabiliser state
(`FiniteWedge.bw_strict`). So §1 is about the Lagrangian vacuum, and §3 is about the `2π` state;
the module does not identify them, and nothing here derives the second from the first (`DRAFT.md`
T3(a)–(b)).

**Prior work.** Jacobson, Phys. Rev. Lett. 116 (2016) 201101 (entanglement equilibrium gives the
Einstein equation); Lashkari–McDermott–Van Raamsdonk, JHEP 04 (2014) 195, and
Faulkner–Guica–Hartman–Myers–Van Raamsdonk, JHEP 03 (2014) 051 (the first law for all balls gives
linearised Einstein); Cao–Carroll–Michalakis, Phys. Rev. D 95 (2017) 024031, and Cao–Carroll,
Phys. Rev. D 97 (2018) 086003 (linearised Einstein from entanglement equilibrium in a factored
Hilbert space, with the factorisation and a distance chosen); Düll–Schuller–Stritzelberger–Wolz,
Phys. Rev. D 97 (2018) 084036 (gravitational closure: the light cone and the gravitational field
equations from one constitutive object on a smooth manifold, the closest match to the premetric
route of `Bridges.DualityResponse`). The equilibrium relation itself is theirs. What the finite
source adds: the cone (`Bridges.LorentzCone`), the area law (`AreaLawN`) and the entropy per crossing
word all come from one finite algebraic datum, two anticommuting dualities with their Lagrangian
boundaries, kernel-checked, with no factorisation, distance or smooth constitutive tensor put in;
the `2π` state and the tensor equation are still cited.

**Comparison with linearised Einstein (not a theorem here).** Jacobson's equilibrium for a small
ball at fixed volume reads `η_A δA + 2π δ⟨K⟩/ħ = 0` with `η_A = 1/(4Għ)` per unit area, and is
equivalent to `G_ab + Λ g_ab = 8πG T_ab` (Jacobson 2016); the first law for all balls is equivalent
to the linearised Einstein equation around the vacuum (Faulkner–Guica–Hartman–Myers–Van Raamsdonk
2014). The relation above has the same form with the crossing count `N` in place of the area `A`.
Matching the two coefficients would give one crossing word the area `2 log 2 · Għ`, twice `log 2`
Planck areas; that matching is the entropy-per-area normalisation the Information lane is fixing
(`OPEN.md` target (ii)), and it is not assumed here. Nothing here derives the tensor equation: the
step from the balance on every cut to `G_ab = 8πG T_ab` is Jacobson's, cited.
-/
namespace ObeliskV6.Analysis.Information.EntanglementEquilibrium

open Real ObeliskV6.Analysis.Information.Shannon ObeliskV6.Analysis.Information.FirstLaw
open ObeliskV6.Analysis.Information.EquilibriumCited

noncomputable section

variable {ι : Type*} [Fintype ι]

/-! ## 1. The vacuum is stationary across every cut -/

theorem ent_flat (N : ℕ) (hN : 0 < N) :
    ent (fun _ : Fin N => (1 : ℝ) / N) = Real.log N := by
  unfold ent
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, negMulLog]
  have hN' : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  rw [one_div, Real.log_inv]; field_simp

/-- **The vacuum is stationary across every cut.** -/
theorem vacuum_stationary {n : ℕ} {L : Submodule (ZMod 2) (ObeliskV6.Analysis.Information.AreaLawN.V n)}
    (hiso : ∀ v ∈ L, ∀ w ∈ L, ObeliskV6.Analysis.Information.AreaLawN.omega n v w = 0)
    (hdim : Module.finrank (ZMod 2) L = n) (A : Finset (Fin n)) (k : ℕ)
    (hk : (k : ℤ) = A.card - Module.finrank (ZMod 2)
      (L ⊓ ObeliskV6.Analysis.Information.AreaLawN.U n A :
        Submodule (ZMod 2) (ObeliskV6.Analysis.Information.AreaLawN.V n))) :
    2 * (k : ℤ) = (Module.finrank (ZMod 2) L : ℤ)
        - Module.finrank (ZMod 2) (L ⊓ ObeliskV6.Analysis.Information.AreaLawN.U n A :
            Submodule (ZMod 2) (ObeliskV6.Analysis.Information.AreaLawN.V n))
        - Module.finrank (ZMod 2) (L ⊓ ObeliskV6.Analysis.Information.AreaLawN.U n Aᶜ :
            Submodule (ZMod 2) (ObeliskV6.Analysis.Information.AreaLawN.V n)) ∧
      ent (fun _ : Fin (2 ^ k) => (1 : ℝ) / (2 ^ k : ℕ)) = k * Real.log 2 ∧
      ∀ q : Fin (2 ^ k) → ℝ, ∑ i, q i = 0 →
        HasDerivAt (fun ε => ent (fun i => (1 : ℝ) / (2 ^ k : ℕ) + ε * q i)) 0 0 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [hk]; exact ObeliskV6.Analysis.Information.AreaLawN.area_law_half hiso hdim A
  · rw [ent_flat _ (by positivity)]; push_cast; rw [Real.log_pow]
  · intro q hq
    have hp : ∀ _ : Fin (2 ^ k), (0 : ℝ) < 1 / (2 ^ k : ℕ) := fun _ => by positivity
    have h := (first_law hp hq).1
    have h0 := flat_stationary (N := ((2 ^ k : ℕ) : ℝ)) (by positivity) hq
    rw [h0] at h
    exact h

/-! ## 2. The first law against a generator -/

theorem gibbs_modH {p H : ι → ℝ} {β Z : ℝ} (hZ : 0 < Z) (hp : ∀ i, p i = Real.exp (-β * H i) / Z)
    (i : ι) : modH p i = β * H i + Real.log Z := by
  unfold modH
  rw [hp i, Real.log_div (Real.exp_pos _).ne' hZ.ne', Real.log_exp]; ring

theorem gibbs_pos {p H : ι → ℝ} {β Z : ℝ} (hZ : 0 < Z) (hp : ∀ i, p i = Real.exp (-β * H i) / Z)
    (i : ι) : 0 < p i := by
  rw [hp i]; exact div_pos (Real.exp_pos _) hZ

/-- **`δS = β δ⟨H⟩`.** -/
theorem first_law_gibbs {p H q : ι → ℝ} {β Z : ℝ} (hZ : 0 < Z)
    (hp : ∀ i, p i = Real.exp (-β * H i) / Z) (hq : ∑ i, q i = 0) :
    HasDerivAt (fun ε => ent (fun i => p i + ε * q i)) (β * ∑ i, q i * H i) 0 := by
  have h := (first_law (gibbs_pos hZ hp) hq).1
  refine h.congr_deriv ?_
  simp only [gibbs_modH hZ hp, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hq, zero_mul,
    add_zero, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring

/-! ## 3. Equilibrium -/

/-- The generalised entropy of a variation of a cut's crossing content: `η N + S`. -/
def sgen (η : ℝ) (N : ℝ → ℝ) (p q : ι → ℝ) (ε : ℝ) : ℝ := η * N ε + ent (fun i => p i + ε * q i)

theorem sgen_deriv {p H q : ι → ℝ} {β Z η δN : ℝ} {N : ℝ → ℝ} (hZ : 0 < Z)
    (hp : ∀ i, p i = Real.exp (-β * H i) / Z) (hq : ∑ i, q i = 0) (hN : HasDerivAt N δN 0) :
    HasDerivAt (sgen η N p q) (η * δN + β * ∑ i, q i * H i) 0 :=
  (hN.const_mul η).add (first_law_gibbs hZ hp hq)

/-- **Equilibrium:** the generalised entropy is stationary exactly when `η δN = −β δ⟨H⟩`. -/
theorem equilibrium_iff {p H q : ι → ℝ} {β Z η δN : ℝ} {N : ℝ → ℝ} (hZ : 0 < Z)
    (hp : ∀ i, p i = Real.exp (-β * H i) / Z) (hq : ∑ i, q i = 0) (hN : HasDerivAt N δN 0) :
    HasDerivAt (sgen η N p q) 0 0 ↔ η * δN = -(β * ∑ i, q i * H i) := by
  have h := sgen_deriv (η := η) hZ hp hq hN
  constructor
  · intro h0
    have := h.unique h0
    linarith
  · intro he
    have : η * δN + β * ∑ i, q i * H i = 0 := by linarith
    rw [this] at h; exact h

/-- **Under Bisognano–Wichmann and Jacobson's hypothesis, `η δN = −2π δ⟨H⟩`.** -/
theorem equilibrium_relation {p H q : ι → ℝ} {η δN : ℝ} {N : ℝ → ℝ}
    (hbw : ModularAtTwoPi p H) (hq : ∑ i, q i = 0) (hN : HasDerivAt N δN 0)
    (hmax : MaxVacuumEntanglement (sgen η N p q)) :
    η * δN = -(2 * Real.pi * ∑ i, q i * H i) := by
  obtain ⟨Z, hZ, _hsum, hp⟩ := hbw
  exact (equilibrium_iff (β := 2 * Real.pi) hZ hp hq hN).1 hmax

/-- With one bit per two crossing words (`η = ½ log 2`): `½ log 2 · δN = −2π δ⟨H⟩`. -/
theorem equilibrium_bits {p H q : ι → ℝ} {δN : ℝ} {N : ℝ → ℝ}
    (hbw : ModularAtTwoPi p H) (hq : ∑ i, q i = 0) (hN : HasDerivAt N δN 0)
    (hmax : MaxVacuumEntanglement (sgen (Real.log 2 / 2) N p q)) :
    Real.log 2 / 2 * δN = -(2 * Real.pi * ∑ i, q i * H i) :=
  equilibrium_relation hbw hq hN hmax

/-- At `N = 2k` crossing words the area `u N / 2` is `CutBits.cutArea u k`. -/
theorem cutArea_matches (u : ℝ) (k : ℕ) :
    u * ((2 * k : ℕ) : ℝ) / 2 = ObeliskV6.Analysis.Information.CutBits.cutArea u k := by
  unfold ObeliskV6.Analysis.Information.CutBits.cutArea; push_cast; ring

/-- **Jacobson's equilibrium, term for term:** with `A = u N / 2` and `η_A = log 2 / u`,
`η_A δA = −2π δ⟨H⟩`. -/
theorem equilibrium_area {p H q : ι → ℝ} {δN u : ℝ} {N : ℝ → ℝ} (hu : u ≠ 0)
    (hbw : ModularAtTwoPi p H) (hq : ∑ i, q i = 0) (hN : HasDerivAt N δN 0)
    (hmax : MaxVacuumEntanglement (sgen (Real.log 2 / 2) N p q)) :
    HasDerivAt (fun ε => u * N ε / 2) (u * δN / 2) 0 ∧
      ObeliskV6.Analysis.Information.CutBits.eta u * (u * δN / 2) =
        -(2 * Real.pi * ∑ i, q i * H i) := by
  refine ⟨(hN.const_mul u).div_const 2, ?_⟩
  have h := equilibrium_bits hbw hq hN hmax
  unfold ObeliskV6.Analysis.Information.CutBits.eta
  rw [← h]; field_simp
  simp only [ObeliskV6.Analysis.Information.CutBits.one_bit_nats]; ring

/-- **At `β = 0` the cut is rigid:** stationarity forces `δN = 0`. -/
theorem flat_rigid {p H q : ι → ℝ} {Z η δN : ℝ} {N : ℝ → ℝ} (hZ : 0 < Z)
    (hp : ∀ i, p i = Real.exp (-0 * H i) / Z) (hq : ∑ i, q i = 0) (hN : HasDerivAt N δN 0)
    (hη : η ≠ 0) (h0 : HasDerivAt (sgen η N p q) 0 0) : δN = 0 := by
  have := (equilibrium_iff (β := 0) hZ hp hq hN).1 h0
  simp at this
  rcases this with h | h
  · exact absurd h hη
  · exact h

end

end ObeliskV6.Analysis.Information.EntanglementEquilibrium
