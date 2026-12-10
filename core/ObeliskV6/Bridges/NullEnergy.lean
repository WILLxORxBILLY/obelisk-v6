import ObeliskV6.Bridges.EnergyOrientation

/-!
# Join: the positivity that picks `J₋` is the positivity of the null generators along the boost axis

Lean core only, over `ℚ`, order and no metric. `Bridges.EnergyOrientation` showed that the energy
density of the response `αI + λJ₋` is `½ λ Σ Fₖ²`, so positive energy picks `λ > 0`, hence the
root `J₋` and the orientation. The Information lane (`Analysis.Information.FiniteWedge`) located
what would force `2π`: a positive generator of translations along the boost axis whose ground state
restricts to the cell's state (the spectrum condition). This module shows that the two positivity
data have one sign, and says exactly where they differ.

**1. The boost along the axis.** With `a > 0`, `a · a' = 1`, `c = (a + a')/2`, `s = (a − a')/2`,
the boost `t ↦ ct + sz`, `z ↦ st + cz` acts on 2-forms in `DualityResponse`'s basis by
`boostF` (`e₀₁ ↦ c e₀₁ + s e₃₁`, `e₀₂ ↦ c e₀₂ − s e₂₃`, `e₂₃ ↦ −s e₀₂ + c e₂₃`,
`e₃₁ ↦ s e₀₁ + c e₃₁`, `e₀₃`, `e₁₂` fixed). `boost_commutes_J`: it commutes with `J₋`: the
response is boost-invariant.

**2. The energy in the boosted frame splits into the two null generators.**
`boosted_energy`: `2 · energy (αI + λJ₋) (boost F) = λ (a² P₊ F + a'² P₋ F + 2 P₀ F)`, with
`P₊ = (F₀ + F₄)² + (F₁ − F₃)²`, `P₋ = (F₀ − F₄)² + (F₁ + F₃)²`, `P₀ = F₂² + F₅²`. As `a → ∞` the
energy is dominated by `λ P₊`, the generator of translations along the null direction `t + z`;
as `a → 0` by `λ P₋`, along `t − z`. `plus_boost`, `minus_boost`: the boost scales them,
`P₊ ↦ a² P₊`, `P₋ ↦ a'² P₋`: the commutation of the boost with the null translations
(`[K, P±] = ±P±` up to normalisation) on which the Bisognano–Wichmann argument rests.

**3. One sign.** `null_nonneg_iff`: `λ P₊ ≥ 0` on every 2-form exactly when `λ ≥ 0` (and likewise
`λ P₋`). `one_sign`: positive energy (`λ > 0`) makes both null generators along the boost axis
nonnegative and the energy positive in every boosted frame. `wrong_root`: for the root `−J₋`,
`P₊`-energy is negative on `e₀₁`. So the positivity that picks `J₋` over `−J₋` is, restricted along
the boost axis, the positivity of the null translation generators: the same datum.
`one_datum`: under `Cited.EnergySign.PositiveEnergy`, a physical response `αI + λJ₋` has `λ > 0`
(orientation fixed), `λ P± ≥ 0` (the classical spectrum condition along the boost axis), and
`P± ↦ a^{±2} P±` under the boost.

**4. Where the two data differ.** What is proved here is the classical form: `λ P±` are
nonnegative quadratic forms on field configurations. The Information lane needs the quantum form:
a translation generator with nonnegative spectrum on a Hilbert space, whose ground state restricted
to one side of the cut is the cell's state. Two steps join them, neither built here:
* positive-frequency quantization: for a linear field, a positive classical energy and the
  symplectic form `ω` of `DualityResponse` §2 give the one-particle complex structure and a ground
  state with nonnegative spectrum of the translations (a standard construction, not quoted in this
  repository);
* the restriction of that ground state to the cell: the finite cells carry no translations, so
  the field's vacuum and the cell's state are not yet the same object (`OPEN.md`, target (ii)).
Given both, the Bisognano–Wichmann theorem (not quoted here; named in
`Analysis.Information.FiniteWedge`) makes the modular flow of the wedge the boost with parameter
`2π`. So one positivity datum fixes the orientation (proved) and, through those two steps and the
cited theorem, the `2π`; the scale left free by the response is fixed by the same `2π`.

**Prior work.** Splitting the boosted Maxwell energy into the null components `T₀₀ ± T₀₃` is
the standard light-cone decomposition; the response `α + λ #` is premetric electrodynamics (Obukhov–Hehl, arXiv:gr-qc/9904067 (Phys. Lett. B 458 (1999) 466); Rubilar–Obukhov–Hehl, arXiv:gr-qc/0109012; Hehl–Obukhov, arXiv:physics/0404101 (Found. Phys. 35 (2005) 2007–2025)).
So the split is classical; this module adds that the positivity picking the root is the positivity of
the null generators along the boost axis, and records how it differs from the spectrum condition.
-/
namespace ObeliskV6.Bridges.NullEnergy

open ObeliskV6.Bridges.EnergyOrientation

/-- The boost along `z` on 2-forms, with `c = (a + a')/2`, `s = (a − a')/2`. -/
def boostF (a a' : Rat) (F : F6) : F6 := fun k =>
  let c := (a + a') / 2
  let s := (a - a') / 2
  if k = 0 then c * F 0 + s * F 4 else if k = 1 then c * F 1 - s * F 3
  else if k = 2 then F 2 else if k = 3 then -s * F 1 + c * F 3
  else if k = 4 then s * F 0 + c * F 4 else if k = 5 then F 5 else 0

theorem boost_commutes_J (a a' : Rat) (F : F6) (k : Nat) (hk : k < 6) :
    boostF a a' (jm F) k = jm (boostF a a' F) k := by
  have : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [boostF, jm] <;> grind

def Pplus (F : F6) : Rat := (F 0 + F 4) * (F 0 + F 4) + (F 1 - F 3) * (F 1 - F 3)

def Pminus (F : F6) : Rat := (F 0 - F 4) * (F 0 - F 4) + (F 1 + F 3) * (F 1 + F 3)

def P0 (F : F6) : Rat := F 2 * F 2 + F 5 * F 5

theorem boosted_energy (α l a a' : Rat) (h : a * a' = 1) (F : F6) :
    2 * energy (resp α l) (boostF a a' F) =
      l * (a * a * Pplus F + a' * a' * Pminus F + 2 * P0 F) := by
  rw [energy_resp]
  simp only [sumSq, boostF, Pplus, Pminus, P0]; simp; grind

theorem plus_boost (a a' : Rat) (h : a * a' = 1) (F : F6) :
    Pplus (boostF a a' F) = a * a * Pplus F := by
  simp only [Pplus, boostF]; simp; grind

theorem minus_boost (a a' : Rat) (h : a * a' = 1) (F : F6) :
    Pminus (boostF a a' F) = a' * a' * Pminus F := by
  simp only [Pminus, boostF]; simp; grind

theorem Pplus_nn (F : F6) : 0 ≤ Pplus F := by
  have := sq_nn (F 0 + F 4); have := sq_nn (F 1 - F 3)
  simp only [Pplus]; grind

theorem Pminus_nn (F : F6) : 0 ≤ Pminus F := by
  have := sq_nn (F 0 - F 4); have := sq_nn (F 1 + F 3)
  simp only [Pminus]; grind

theorem Pplus_e01 : Pplus e01 = 1 := by simp [Pplus, e01]; grind

theorem null_nonneg_iff (l : Rat) : (∀ F, 0 ≤ l * Pplus F) ↔ 0 ≤ l := by
  constructor
  · intro h; have := h e01; rw [Pplus_e01] at this; grind
  · intro hl F
    have := Pplus_nn F
    rcases Rat.le_iff_lt_or_eq.mp hl with hl | hl
    · rcases Rat.le_iff_lt_or_eq.mp this with hp | hp
      · exact Rat.le_of_lt (Rat.mul_pos hl hp)
      · rw [← hp]; grind
    · rw [← hl]; grind

/-- Positive energy makes both null generators nonnegative and the energy positive in every
boosted frame. -/
theorem one_sign (α l : Rat) (hpos : PositiveOn (resp α l)) :
    (∀ F, 0 ≤ l * Pplus F) ∧ (∀ F, 0 ≤ l * Pminus F) ∧
      ∀ a a', a * a' = 1 → ∀ F, (∃ k, k < 6 ∧ boostF a a' F k ≠ 0) →
        0 < energy (resp α l) (boostF a a' F) := by
  have hl := (positive_iff α l).mp hpos
  refine ⟨(null_nonneg_iff l).mpr (Rat.le_of_lt hl), fun F => ?_, fun a a' _ F hF => hpos _ hF⟩
  have := Pminus_nn F
  rcases Rat.le_iff_lt_or_eq.mp this with hp | hp
  · exact Rat.le_of_lt (Rat.mul_pos hl hp)
  · rw [← hp]; grind

/-- For the root `−J₋` the null generator along `t + z` is negative on `e₀₁`. -/
theorem wrong_root : (-1 : Rat) * Pplus e01 < 0 := by rw [Pplus_e01]; grind

/-- **One datum.** Under the cited sign of the energy, a physical response has `λ > 0`, both null
generators along the boost axis are nonnegative, and the boost scales them by `a^{±2}`. -/
theorem one_datum (physical : (F6 → F6) → Prop)
    (hcite : ObeliskV6.Cited.EnergySign.PositiveEnergy physical PositiveOn)
    (α l : Rat) (hphys : physical (resp α l)) :
    0 < l ∧ (∀ F, 0 ≤ l * Pplus F) ∧ (∀ F, 0 ≤ l * Pminus F) ∧
      ∀ a a', a * a' = 1 → ∀ F, Pplus (boostF a a' F) = a * a * Pplus F ∧
        Pminus (boostF a a' F) = a' * a' * Pminus F := by
  have hpos := hcite _ hphys
  obtain ⟨h1, h2, _⟩ := one_sign α l hpos
  exact ⟨(positive_iff α l).mp hpos, h1, h2,
    fun a a' h F => ⟨plus_boost a a' h F, minus_boost a a' h F⟩⟩

end ObeliskV6.Bridges.NullEnergy
