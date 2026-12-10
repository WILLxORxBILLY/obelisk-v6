import Mathlib
import ObeliskV6.Analysis.Information.AreaLawN
import ObeliskV6.Analysis.Information.ScaleAndArea

/-!
# Entropy per crossing cell is forced at one bit; entropy per unit area needs one declared unit

Mathlib. The entropy side of a cut is `AreaLawN`: for a joint fixed direction of `n` cells
(a Lagrangian `L` of the words) and a cut `A | Aᶜ`, the entropy in bits is
`S = |A| − dim L_A = |Aᶜ| − dim L_{Aᶜ}`, half the crossing words (`area_law_half`).

**What is forced.**
* `bits_le_cells`: `S ≤ |A|` and `S ≤ |Aᶜ|`. So the entropy of a cut is at most one bit per cell
  on the smaller side.
* The bound is attained. On two cells the entangled Lagrangians have one bit across the one-cell
  cut (`Bridges.Information.AreaLaw.cell_purity`: purity `½`, and `ScaleAndArea.purity_half_entropy`:
  entropy `log 2`). The vacuum the derivation's symmetries select is one of them
  (`Bridges.Information.VacuumWords.invariant_states`).
* `nats_per_cell`: one bit is `log 2` nats, the number `one_bit_nats`.
So the ratio of two counts that the theory forces is **entropy per crossing cell, at most
`log 2`, with equality for the selected vacuum**. No unit enters it.

**What is not forced: the area of one cell.** With no metric put in, the area of a cut is a count
of the faces it crosses, weighted by `Ω²`. Here `Ω` is the conformal factor, fixed by the cone
field up to one overall constant (`Bridges.ConeField.potential_unique`). That
constant is the unit of area. `cutArea u k = u·k` is that reading; `eta_mul_cutArea`: at
saturation `η·A = k log 2`, the entropy; `cutArea_rescale`: `A` scales by `c²`. `eta_def`: with `u > 0` the area of one crossing cell,
`η = log 2 / u` per unit area at saturation. `eta_rescale`: rescaling the free constant by `c`
multiplies `u` by `c²` and divides `η` by `c²`. Every positive `η` is reached
(`eta_onto`), so no invariant fixes it.

**Comparison, not a target.** Bekenstein–Hawking's `η = ¼` (Planck units) holds exactly when one
crossing cell has area `u = 4 log 2` Planck areas (`quarter_iff`): one bit per `4 log 2` Planck
areas. Nothing here selects that `u`. The first law at the one-cell temperature `β = 2π`
(`FormTemperature`, `FiniteWedge`) converts `η` into `G` (Jacobson: `G = 1/(4ħη)`) once `u` is
declared; it does not fix `u`.
-/

namespace ObeliskV6.Analysis.Information.CutBits

open Module AreaLawN Real

variable {n : ℕ}

/-- **At most one bit per cell on either side of the cut.** -/
theorem bits_le_cells {L : Submodule (ZMod 2) (V n)} (hiso : ∀ v ∈ L, ∀ w ∈ L, omega n v w = 0)
    (hdim : finrank (ZMod 2) L = n) (A : Finset (Fin n)) :
    (A.card : ℤ) - finrank (ZMod 2) (L ⊓ U n A : Submodule (ZMod 2) (V n)) ≤ A.card ∧
      (A.card : ℤ) - finrank (ZMod 2) (L ⊓ U n A : Submodule (ZMod 2) (V n)) ≤ (Aᶜ).card := by
  have h := area_law hiso hdim A
  constructor
  · have : (0 : ℤ) ≤ finrank (ZMod 2) (L ⊓ U n A : Submodule (ZMod 2) (V n)) := by positivity
    linarith
  · have : (0 : ℤ) ≤ finrank (ZMod 2) (L ⊓ U n Aᶜ : Submodule (ZMod 2) (V n)) := by positivity
    linarith

/-- One bit in nats. -/
noncomputable def one_bit_nats : ℝ := log 2

/-- **The forced number:** a cut of entropy `S` bits across `k ≥ 1` cells carries at most `log 2`
nats per cell, with equality exactly at `S = k`. -/
theorem nats_per_cell {S k : ℕ} (hk : 0 < k) (hS : S ≤ k) :
    (S : ℝ) * one_bit_nats / k ≤ one_bit_nats ∧
      ((S : ℝ) * one_bit_nats / k = one_bit_nats ↔ S = k) := by
  have hl : 0 < one_bit_nats := log_pos (by norm_num)
  have hkr : (0 : ℝ) < k := by exact_mod_cast hk
  have hSk : (S : ℝ) ≤ k := by exact_mod_cast hS
  constructor
  · rw [div_le_iff₀ hkr]; nlinarith
  · rw [div_eq_iff hkr.ne']
    constructor
    · intro h
      have : (S : ℝ) = k := by
        have := mul_right_cancel₀ hl.ne' (show (S : ℝ) * one_bit_nats = k * one_bit_nats by
          linarith)
        exact this
      exact_mod_cast this
    · intro h; subst h; ring

/-- Entropy per unit area at saturation, with `u` the declared area of one crossing cell. -/
noncomputable def eta (u : ℝ) : ℝ := one_bit_nats / u

theorem eta_def (u : ℝ) : eta u = log 2 / u := rfl

/-- **Rescaling the free constant by `c` divides `η` by `c²`.** -/
theorem eta_rescale {u c : ℝ} (hu : u ≠ 0) (hc : c ≠ 0) : eta (c ^ 2 * u) = eta u / c ^ 2 := by
  unfold eta; field_simp

/-- **Every positive `η` is reached by some unit:** nothing fixes it. -/
theorem eta_onto {η : ℝ} (hη : 0 < η) : ∃ u, 0 < u ∧ eta u = η := by
  have hl : 0 < one_bit_nats := log_pos (by norm_num)
  refine ⟨one_bit_nats / η, div_pos hl hη, ?_⟩
  unfold eta; field_simp

/-- The area of a cut crossing `k` cells, `A = u · k`, with `u` the declared area of one crossing
cell: a declared reading, not forced (`eta_rescale`). -/
noncomputable def cutArea (u : ℝ) (k : ℕ) : ℝ := u * k

/-- **At saturation the entropy is `η A`:** `eta u · cutArea u k = k log 2`, for every `u ≠ 0`. -/
theorem eta_mul_cutArea {u : ℝ} (hu : u ≠ 0) (k : ℕ) : eta u * cutArea u k = k * log 2 := by
  unfold eta cutArea one_bit_nats; field_simp

/-- **The area rescales with the free constant:** `cutArea (c² u) k = c² · cutArea u k`. -/
theorem cutArea_rescale (u c : ℝ) (k : ℕ) : cutArea (c ^ 2 * u) k = c ^ 2 * cutArea u k := by
  unfold cutArea; ring

/-- **`η = ¼` exactly when one crossing cell has area `4 log 2`.** -/
theorem quarter_iff {u : ℝ} (hu : 0 < u) : eta u = 1 / 4 ↔ u = 4 * log 2 := by
  unfold eta one_bit_nats
  rw [div_eq_iff hu.ne']
  constructor <;> intro h <;> linarith

end ObeliskV6.Analysis.Information.CutBits
