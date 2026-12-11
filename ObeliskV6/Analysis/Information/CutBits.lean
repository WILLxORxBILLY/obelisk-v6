import Mathlib
import ObeliskV6.Analysis.Information.AreaLawN
import ObeliskV6.Analysis.Information.ScaleAndArea

/-!
# At most one bit per crossing cell, attained for every number of crossing cells; entropy per unit
# area needs one declared unit

Mathlib. The entropy side of a cut is `AreaLawN`: for a joint fixed direction of `n` cells
(a Lagrangian `L` of the words) and a cut `A | Aᶜ`, the entropy in bits (multiply by `log 2` for
nats) is
`S = |A| − dim L_A = |Aᶜ| − dim L_{Aᶜ}`, half the crossing words (`area_law_half`).

**What is forced.**
* `bits_le_cells`: `S ≤ |A|` and `S ≤ |Aᶜ|`. So the entropy of a cut is at most one bit per cell
  on the smaller side.
* The bound is attained for every number `k` of crossing cells. `pairs k` is `k` copies of the
  selected two-cell vacuum (`⟨XX, ZZ⟩`, `Bridges.Information.VacuumWords.invariant_states`), each
  joining cell `i` of side `A` to cell `k + i` of the other side. `pairs_iso` and `pairs_dim` show
  it is a Lagrangian; `pairs_inf_U` shows no word lives on side `A` alone; so `bits_eq`: the
  entropy of the cut is exactly `k` bits.
* `nats_per_cell`: one bit is `log 2` nats (`one_bit_nats`), and `S` bits across `k` cells give at
  most `log 2` per cell, with equality exactly at `S = k`.
So the ratio of two counts that the theory gives is **at most one bit, `log 2` nats, per crossing
cell, attained for every `k` by `k` copies of the selected two-cell vacuum**. No unit enters it.
The joint state of `pairs k` is invariant under the swap within each pair, but not under every
permutation of the `2k` cells; it is the selected vacuum cell pair by cell pair, not a symmetric
vacuum of all `2k` cells (`VacuumWords`: at three cells the only symmetric Lagrangian is a
product).

**What is not forced: the area of one cell.** Reading (prose, not in Lean): with no metric put in,
the area of a cut is a count of the faces it crosses, weighted by `Ω²`, where `Ω` is the conformal
factor fixed up to one overall constant (`Bridges.ConeField.potential_unique`). That
constant is the unit of area. `cutArea u k = u·k` is that declared reading; `eta_mul_cutArea`: at
saturation `η·A = k log 2`, the entropy; `cutArea_rescale`: `A` scales by `c²`. `eta_def`: with `u > 0` the area of one crossing cell,
`η = log 2 / u` per unit area at saturation. `eta_rescale`: rescaling the free constant by `c`
multiplies `u` by `c²` and divides `η` by `c²`. Every positive `η` is reached
(`eta_onto`), so no invariant fixes it.

**Reading against `S = A/4ℓ_p²` (prose, not in Lean).** In Jacobson's route the `¼` is automatic, not a prediction:
`¼ = 2π/8π`, and `G` is defined by `η = 1/(4Għ)`. What matching `S = A/4ℓ_p²` gives here is the
area of one crossing. One crossing cell (one bit) occupies `u = 4 log 2` Planck areas (`quarter_iff`),
Bekenstein's area per bit; one crossing word (half a bit) occupies `2 log 2`. This is a consequence
of the match, not of the cells. It becomes a prediction only if the area of a crossing is fixed by
something other than that match; nothing on main fixes it (`eta_onto`).

**Where a temperature would come from.** The first law at `β = 2π` (`FormTemperature`,
`FiniteWedge`) needs a non-flat cell, the `ψ_p` family at `p = e^{2π}/(1 + e^{2π})`. The
Lagrangian states counted here, `pairs k` included, have flat cells (`β = 0`), so they carry the
entropy but not the `2π`. That the cut of a field's vacuum sits at `2π` is Bisognano–Wichmann, a
cited field-theory statement, not assumed here. Once `u` is declared, the first law turns `η` into
`G`; it does not fix `u`.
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

/-! ## Attained for every number of crossing cells -/

section Pairs

variable (k : ℕ)

/-- Cell `j` of `k + k` and its partner: `i` and `k + i` both go to `i`. -/
def pairIdx : Fin (k + k) → Fin k := Fin.addCases (motive := fun _ => Fin k) id id

theorem pairIdx_surj : Function.Surjective (pairIdx k) := fun i =>
  ⟨Fin.castAdd k i, by simp [pairIdx]⟩

/-- Copy a word on `k` cells to both halves. -/
def pairMap : V k →ₗ[ZMod 2] V (k + k) := LinearMap.funLeft (ZMod 2) (ZMod 2 × ZMod 2) (pairIdx k)

/-- The joint fixed direction of `k` Bell pairs across the cut. -/
def pairs : Submodule (ZMod 2) (V (k + k)) := LinearMap.range (pairMap k)

theorem pairs_iso : ∀ v ∈ pairs k, ∀ w ∈ pairs k, omega (k + k) v w = 0 := by
  rintro _ ⟨u, rfl⟩ _ ⟨u', rfl⟩
  rw [omega_apply, Fin.sum_univ_add]
  simp only [pairMap, LinearMap.funLeft_apply, Function.comp, pairIdx, Fin.addCases_left,
    Fin.addCases_right, id]
  rw [← two_mul]
  exact mul_eq_zero_of_left (by decide) _

theorem pairs_dim : finrank (ZMod 2) (pairs k) = k + k := by
  rw [pairs, pairMap, LinearMap.finrank_range_of_inj
    (LinearMap.funLeft_injective_of_surjective _ _ _ (pairIdx_surj k)), finrank_V]
  ring

/-- Side `A`: the first `k` cells. -/
def sideA : Finset (Fin (k + k)) := Finset.univ.map (Fin.castAddEmb k)

theorem sideA_card : (sideA k).card = k := by simp [sideA]

theorem pairs_inf_U : pairs k ⊓ U (k + k) (sideA k) = ⊥ := by
  rw [eq_bot_iff]
  rintro v ⟨⟨u, rfl⟩, hU⟩
  rw [Submodule.mem_bot]
  have hu : u = 0 := by
    funext i
    have hn : Fin.natAdd k i ∉ sideA k := by
      simp only [sideA, Finset.mem_map, Finset.mem_univ, true_and, not_exists]
      intro x h
      have := congrArg Fin.val h
      simp [Fin.castAddEmb] at this
      omega
    have e : pairIdx k (Fin.natAdd k i) = i := by simp only [pairIdx, Fin.addCases_right, id]
    have := hU (Fin.natAdd k i) hn
    simp only [pairMap, LinearMap.funLeft_apply, Function.comp_apply, e] at this
    simpa using this
  rw [hu, map_zero]

theorem bits_eq : ((sideA k).card : ℤ) -
    finrank (ZMod 2) (pairs k ⊓ U (k + k) (sideA k) : Submodule (ZMod 2) (V (k + k))) = k := by
  rw [pairs_inf_U, finrank_bot, sideA_card]; simp

end Pairs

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
