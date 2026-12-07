import Mathlib
import ObeliskV6.Analysis.V1.ConeWithStores
import ObeliskV6.Analysis.V1.RoundTheAxis

/-! **Carried into v6** from obelisk v1 (GitHub `obelisk-theory`), `theory/proofs/lean/Obelisk/StoresRoundTheAxis.lean` at main `3a067ad6` (contained in obelisk-theory main `6eb1683`); Lean 4.34. Namespace `Obelisk` is renamed `ObeliskV1`; imports point here. Proofs unchanged except local fixes for Lean 4.36 and the Physlib Mathlib. Quotations of the owner inside comments are replaced by a marker; the words stay in the source repository. v1 has its own geometry; nothing here is stated on the primitives of `Obelisk/Primitives.lean`. Record labels (W-, TC-, R-, S-) are v1's. -/


/-!
# Stores round the axis: does a store beneath every band bring a threshold back?
# (ADDED candidate encoding, adopts nothing)

Agent-written (Claude Code subagent alpha-trion for the session `e13cf057`, 2026-11-12),
**tracker #175**. Brief and results: `records/runs/20261112-stores-round-the-axis/brief.md`,
`records/runs/20261112-stores-round-the-axis/RESULTS.md`. Outside the build root (not brought in
by `Obelisk.lean`): build it with `lake build ObeliskV1.StoresRoundTheAxis`; axioms in
`check/StoresRoundTheAxisAxioms.lean`. It uses `Obelisk.ConeWithStores` (C-058, and through it
C-052's `WholeSystem`, C-056's `WholeSystemRuns` and C-057's `ConeSwitch`) and
`Obelisk.RoundTheAxis` (C-059: `vol`, `volP`, `area`, `wA`, `axisT`, `axisTcut`), and changes none.

**ADDED candidate encoding, adopts nothing.** Every definition below is an agent's encoding and
every theorem a research consequence with proof status only. Standing assumptions, each chosen to
isolate the geometry and none a claim of the theory: C-059's lattice round the axis (`n` bands,
places weighted by `volP`, bands by `area`, sharp casting `coneK p`); every patch the same patch;
every place the same answer; no drive. The store law (C-045's family: uptake `κ`, loss `λ`, share
equal to the store) and the answer law (C-049's `γ b / (1 + b)`) are unapproved laws used as
hypotheses. Two ways for a store to count what arrives are encoded side by side, and neither is
chosen: **density** (what arrives at a band divided by the band's area, times a scale `sc`) and
**total** (what arrives at the band, times `sc`). Nothing here is read as, or measures,
activation. No meaning is proposed for any held item, for the 45° angle or for A. No law is
chosen. No definition is motivated by Canonicle or any other application.

## The tables

`K z k = sc · volP z · coneK p z k · ω k` (what place `z` sends, as the store at band `k` counts
it) and `R k z = χ k · coneK p z k · wA k / (sc · ω k)` (what band `k` sends back, as place `z`
receives it). `ω = wA` is the density count, `ω = 1` the total count; `χ = 1` keeps every band,
`χ = cutχ δ` leaves out the bands within `δ` of A. With every patch sending back the same share the
return is C-059's `axisT` (or `axisTcut`) for every `sc > 0` and every `ω > 0`
(`returnAt_uniform`, `sendMap_uniform`, `sendMap_uniform_cut`).

## What is proved (plain words)

* **Silence rests at every gain** (`silence_rest`), for every patch and every count, and **nothing
  small rests** (`small_rest_zero`, `small_rest_zero_axis`): for the memory family, a resting state
  with every place below `λ / (γ κ sc n²)` is silence.
* **Density count: for every gain a lit resting state once the bands are fine enough**
  (`lit_dens`, `lit_dens_eventually`, `memory_dens`). With `C = 1 + 2 √((1 − p) λ / (κ sc))`, a lit
  resting state exists as soon as `γ (1 − p)² (n − 1/(2n)) ≥ C`, in particular for
  `n ≥ C / (γ (1 − p)²) + 1`; then the cone has more than one resting state, and its greatest
  resting state sends at least `(γ A − 1)/(2A)`, `A = (1 − p)² (n − 1/(2n))`, from every place
  casting across onto the band nearest A (where it sits elsewhere is not proved).
* **Density count: and none below a gain proportional to `1/n`** (`no_lit_axis`, `no_lit_dens`):
  no lit resting state while `γ (p + (1 − p)(n − 1/(2n))) < 1 + 2 √(λ / (κ sc))`.
* **A cut-off near A** (`no_lit_cut`): with the bands within `δ` of A left out, no lit resting state
  while `γ (p + (1 − p)/(2δ)) < 1 + 2 √(λ / (κ sc))`, for every lattice.
* **Total count: a threshold that does not fall with `n`** (`no_lit_total`, `lit_total`): no lit
  resting state while `γ² (1 + p) κ sc < 8 λ`, for every lattice; a lit one once
  `γ (1 − p)² (n − 1/(2n)) ≥ 1 + 2 √(2 n² (1 − p) λ / (κ sc))`.
* **Flat slice, two cells, even split** (`flat2_*`): a resting state that is the same at the two
  corner places is level; a resting state that is not level has its three sendings strictly
  ordered along the slice.
-/

namespace ObeliskV1.StoresRoundTheAxis

open Finset Filter Topology
open ObeliskV1.ConeSwitch ObeliskV1.RoundTheAxis ObeliskV1.WholeSystem ObeliskV1.WholeSystemRuns
  ObeliskV1.InteriorStore ObeliskV1.CoupledMemory ObeliskV1.SurfaceLoop

set_option linter.unusedSectionVars false

noncomputable section

variable {n : ℕ}

/-! ## 1. The cone round the axis as a joined system -/

/-- ADDED candidate encoding, adopts nothing. **The cone round the axis as a whole system**
(C-052's `System`): places are C-057's lattice places weighted by volume (`volP`), patches the `n`
bands; what place `z` sends counts at band `k`'s store as `sc · volP z · coneK p z k · ω k`; what
band `k` sends back reaches place `z` with weight `χ k · coneK p z k · wA k / (sc · ω k)`. Every
patch is `P`, every place answers `g`, no drive. -/
def axisSys (n : ℕ) (p sc : ℝ) (ω χ : Fin n → ℝ) (P : Patch) (g : ℝ → ℝ) :
    System (ConeSwitch.Place n) (Fin n) where
  K z k := sc * volP z * coneK p z k * ω k
  R k z := χ k * coneK p z k * wA n k / (sc * ω k)
  P _ := P
  g _ := g
  f _ := 0

/-- ADDED candidate encoding, adopts nothing. The density count: a store counts what arrives at
its band per unit of the band's area. -/
def dens (n : ℕ) : Fin n → ℝ := wA n

/-- ADDED candidate encoding, adopts nothing. The total count: a store counts all that arrives at
its band. -/
def total (n : ℕ) : Fin n → ℝ := fun _ => 1

/-- Every band kept. -/
def keep (n : ℕ) : Fin n → ℝ := fun _ => 1

/-- ADDED candidate encoding, adopts nothing. The bands within `δ` of A left out: they send nothing
back (C-059's `cutW` is `cutχ δ · wA`). -/
def cutχ (n : ℕ) (δ : ℝ) : Fin n → ℝ := fun k => if δ ≤ mid n k then 1 else 0

theorem wA_pos (k : Fin n) : 0 < wA n k := one_div_pos.mpr (area_pos k)

theorem dens_pos (k : Fin n) : 0 < dens n k := wA_pos k

theorem wA_area (k : Fin n) : wA n k * area n k = 1 := by
  have := (area_pos k).ne'; unfold wA; field_simp

theorem area_le_one (k : Fin n) : area n k ≤ 1 := by
  have hn := n_pos_of k
  have hm := (mid_mem (by exact_mod_cast hn) k).2
  unfold area
  rw [div_le_one hn]
  have : (1 : ℝ) ≤ n := by
    have : 0 < n := by have := k.isLt; omega
    exact_mod_cast this
  linarith

theorem dens_area (k : Fin n) : dens n k * area n k ≤ 1 := (wA_area k).le

theorem total_area (k : Fin n) : total n k * area n k ≤ 1 := by
  unfold total; rw [one_mul]; exact area_le_one k

/-- What arrives at band `k`, as its store counts it. -/
theorem arrivals_eq (p sc : ℝ) (ω χ : Fin n → ℝ) (P : Patch) (g : ℝ → ℝ)
    (e : ConeSwitch.Place n → ℝ) (k : Fin n) :
    (axisSys n p sc ω χ P g).arrivals e k = sc * ω k * ∑ y, volP y * coneK p y k * e y := by
  simp only [System.arrivals, axisSys, Finset.mul_sum]
  exact Finset.sum_congr rfl fun y _ => by ring

/-- **Statement 1: with a uniform share the system's return is C-044's overlap round trip with
patch weight `χ · wA`**, for every scale `sc > 0` and every count `ω > 0`. -/
theorem returnAt_uniform {p sc σ : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hsc : 0 < sc)
    {ω χ : Fin n → ℝ} (hω : ∀ k, 0 < ω k) (h0 : 0 ≤ σ) (h1 : σ ≤ 1) (g : ℝ → ℝ)
    {e : ConeSwitch.Place n → ℝ} (he : 0 ≤ e) (z : ConeSwitch.Place n) :
    (axisSys n p sc ω χ (ConeWithStores.shareP σ h0 h1) g).returnAt e z =
      ∑ y, loopM (coneK p) (fun k => χ k * wA n k) (fun _ => σ) z y * volP y * e y := by
  have harr : ∀ k, 0 ≤ (axisSys n p sc ω χ (ConeWithStores.shareP σ h0 h1) g).arrivals e k :=
    fun k => by
      rw [arrivals_eq]
      exact mul_nonneg (mul_nonneg hsc.le (hω k).le) (Finset.sum_nonneg fun y _ =>
        mul_nonneg (mul_nonneg (volP_pos y).le (castK_nonneg hp0 hp1 _ _)) (he y))
  unfold System.returnAt
  have hsb : ∀ k, ((axisSys n p sc ω χ (ConeWithStores.shareP σ h0 h1) g).P k).sentBack
      ((axisSys n p sc ω χ (ConeWithStores.shareP σ h0 h1) g).arrivals e k) =
        σ * (axisSys n p sc ω χ (ConeWithStores.shareP σ h0 h1) g).arrivals e k := fun k =>
    (ConeWithStores.shareP σ h0 h1).sentBack_of_nonneg (harr k)
  rw [Finset.sum_congr rfl fun k _ => by rw [hsb k]]
  simp only [arrivals_eq]
  simp only [loopM, axisSys, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun k _ => ?_
  have := (hω k).ne'
  have := hsc.ne'
  field_simp

/-- **Statement 1 for the map, every band kept**: on non-negative sendings the system's map is
C-059's loop map `loopMap (axisT n p σ) 0 g`, for both counts and every scale. -/
theorem sendMap_uniform {p sc σ : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hsc : 0 < sc)
    {ω : Fin n → ℝ} (hω : ∀ k, 0 < ω k) (h0 : 0 ≤ σ) (h1 : σ ≤ 1) (g : ℝ → ℝ)
    {e : ConeSwitch.Place n → ℝ} (he : 0 ≤ e) :
    (axisSys n p sc ω (keep n) (ConeWithStores.shareP σ h0 h1) g).sendMap e =
      loopMap (axisT n p σ) 0 g e := by
  funext z
  simp only [System.sendMap, loopMap, returnAt_uniform hp0 hp1 hsc hω h0 h1 g he]
  simp only [keep, one_mul, axisT, axisSys, Pi.zero_apply]

/-- **Statement 1 for the map with the cut-off**: the system with the bands within `δ` of A left
out is C-059's `loopMap (axisTcut n p σ δ) 0 g`. -/
theorem sendMap_uniform_cut {p sc σ δ : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hsc : 0 < sc)
    {ω : Fin n → ℝ} (hω : ∀ k, 0 < ω k) (h0 : 0 ≤ σ) (h1 : σ ≤ 1) (g : ℝ → ℝ)
    {e : ConeSwitch.Place n → ℝ} (he : 0 ≤ e) :
    (axisSys n p sc ω (cutχ n δ) (ConeWithStores.shareP σ h0 h1) g).sendMap e =
      loopMap (axisTcut n p σ δ) 0 g e := by
  funext z
  simp only [System.sendMap, loopMap, returnAt_uniform hp0 hp1 hsc hω h0 h1 g he]
  have hw : (fun k => cutχ n δ k * wA n k) = cutW n δ := by
    funext k; unfold cutχ cutW; split_ifs <;> ring
  simp only [hw, axisTcut, axisSys, Pi.zero_apply]

/-! ## 2. The memory family's patch; silence and nothing small -/

variable {κ lam γ : ℝ}

/-- What the family patch sends back at rest under arrivals `I ≥ 0`: `κ I / (κ I + λ) · I`. -/
theorem fam_sentBack (hκ : 0 < κ) (hl : 0 < lam) {I : ℝ} (hI : 0 ≤ I) :
    (famPatch hκ hl).sentBack I = κ * I / (κ * I + lam) * I := by
  rw [(famPatch hκ hl).sentBack_of_nonneg hI, famPatch_restStore hκ hl hI]
  obtain ⟨h0, h1⟩ := plainRest_mem' hκ hl hI
  show clamp01 (plainRest κ I lam) * I = _
  rw [clamp01_of_mem h0 h1]; rfl

/-- **Statement 2: silence is at rest at every gain**, for every patch, every count and every scale,
as long as the answer is silent at zero. (A store that is empty sends nothing back; in the encoding
this is `Patch.sentBack_zero`.) -/
theorem silence_rest (p sc : ℝ) (ω χ : Fin n → ℝ) (P : Patch) {g : ℝ → ℝ} (hg : g 0 = 0) :
    (axisSys n p sc ω χ P g).sendMap 0 = 0 := by
  funext z
  simp [System.sendMap, System.returnAt_zero, axisSys, hg]

/-- The cast onto band `k` of a level unit sending, weighted by volume. -/
def S (n : ℕ) (p : ℝ) (k : Fin n) : ℝ := ∑ y : ConeSwitch.Place n, volP y * coneK p y k

theorem S_eq (p : ℝ) (k : Fin n) : S n p k =
    (p * (mid n k * hq k) + (1 - p) * (((n:ℝ) ^ 2 - hq k ^ 2 - 1/4) / (2 * n))) / (n:ℝ) ^ 2 := by
  have e1 : S n p k = ∑ z, vol n z * castK p z k :=
    sum_place (fun z => vol n z * castK p z k) fun z h => by rw [vol_out z h]; ring
  have e2 : ∑ z, vol n z * castK p z k =
      (∑ z : Fin n × Fin n, tri z * mid n z.1 * castK p z k) / (n:ℝ) ^ 2 := by
    unfold vol; rw [Finset.sum_div]; exact Finset.sum_congr rfl fun z _ => by ring
  rw [e1, e2]
  congr 1
  rw [Fintype.sum_prod_type]
  simp only [castK, mul_add, Finset.sum_add_distrib, mul_ite, mul_zero]
  rw [Finset.sum_comm (f := fun x y => if y = k then tri (x, y) * mid n x * (1 - p) else 0)]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Finset.sum_ite_irrel,
    Finset.sum_const_zero]
  rw [← Finset.sum_mul, ← Finset.sum_mul, row_sum]
  have hc : ∑ x : Fin n, tri (x, k) * mid n x * (1 - p) =
      (1 - p) * (((n:ℝ) ^ 2 - hq k ^ 2 - 1/4) / (2 * n)) := by
    rw [← Finset.sum_mul, col_mid]; ring
  rw [hc]; unfold hq; ring

theorem S_nonneg {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (k : Fin n) : 0 ≤ S n p k :=
  Finset.sum_nonneg fun y _ => mul_nonneg (volP_pos y).le (castK_nonneg hp0 hp1 _ _)

/-- **The density a level unit sending brings to band `k`**: at most `p · ρ_k + (1 − p)(n − 1/(2n))`
(the largest at the band nearest A). -/
theorem wA_S_le {p : ℝ} (hp1 : p ≤ 1) (k : Fin n) :
    wA n k * S n p k ≤ p * mid n k + (1 - p) * ((n:ℝ) - 1 / (2 * n)) := by
  have hn := n_pos_of k
  have hqk := hq_pos k
  have hge := hq_ge k
  rw [S_eq]
  unfold wA area
  rw [mid_eq]
  have e : 1 / (hq k / n / n) * ((p * (hq k / n * hq k) +
      (1 - p) * (((n:ℝ) ^ 2 - hq k ^ 2 - 1 / 4) / (2 * n))) / (n:ℝ) ^ 2) =
      p * (hq k / n) + (1 - p) * (((n:ℝ) ^ 2 - hq k ^ 2 - 1 / 4) / (2 * n * hq k)) := by
    field_simp
  rw [e]
  have key : ((n:ℝ) ^ 2 - hq k ^ 2 - 1 / 4) / (2 * n * hq k) ≤ (n:ℝ) - 1 / (2 * n) := by
    rw [div_le_iff₀ (by positivity)]
    have : ((n:ℝ) - 1 / (2 * n)) * (2 * n * hq k) = (2 * (n:ℝ) ^ 2 - 1) * hq k := by
      field_simp
    rw [this]
    nlinarith [mul_nonneg (sub_nonneg.2 hge) (by nlinarith : (0:ℝ) ≤ hq k + 2 * (n:ℝ) ^ 2 - 1/2)]
  have h1p : 0 ≤ 1 - p := by linarith
  nlinarith [mul_le_mul_of_nonneg_left key h1p]

/-- The same density, at a band at distance at least `δ` from A: at most `p + (1 − p)/(2δ)`. -/
theorem wA_S_le_cut {p δ : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hδ : 0 < δ) (k : Fin n)
    (hk : δ ≤ mid n k) : wA n k * S n p k ≤ p + (1 - p) / (2 * δ) := by
  have hn := n_pos_of k
  have hqk := hq_pos k
  have hm := (mid_mem (by exact_mod_cast hn) k).2
  rw [S_eq]
  unfold wA area
  rw [mid_eq] at hk hm ⊢
  have e : 1 / (hq k / n / n) * ((p * (hq k / n * hq k) +
      (1 - p) * (((n:ℝ) ^ 2 - hq k ^ 2 - 1 / 4) / (2 * n))) / (n:ℝ) ^ 2) =
      p * (hq k / n) + (1 - p) * (((n:ℝ) ^ 2 - hq k ^ 2 - 1 / 4) / (2 * n * hq k)) := by
    field_simp
  rw [e]
  have hdn : δ * n ≤ hq k := by rw [le_div_iff₀ hn] at hk; linarith
  have key : ((n:ℝ) ^ 2 - hq k ^ 2 - 1 / 4) / (2 * n * hq k) ≤ 1 / (2 * δ) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [sq_nonneg (hq k)]
  have h1p : 0 ≤ 1 - p := by linarith
  have : p * (hq k / n) ≤ p := by
    have : hq k / n ≤ 1 := hm.le
    nlinarith
  have h2 := mul_le_mul_of_nonneg_left key h1p
  have h3 : (1 - p) * (1 / (2 * δ)) = (1 - p) / (2 * δ) := by ring
  linarith

/-- The total a level unit sending brings to band `k`: at most `(1 + p)/(2n)`. -/
theorem S_le_total {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (k : Fin n) :
    S n p k ≤ (1 + p) / (2 * n) := by
  have hn := n_pos_of k
  have hqk := hq_pos k
  have hle := hq_le k
  rw [S_eq, mid_eq]
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have h1 : hq k / n * hq k ≤ n := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hn]; nlinarith
  have h2 : ((n:ℝ) ^ 2 - hq k ^ 2 - 1 / 4) / (2 * n) ≤ n / 2 := by
    rw [div_le_iff₀ (by positivity)]; nlinarith [sq_nonneg (hq k)]
  have h1p : 0 ≤ 1 - p := by linarith
  have := mul_le_mul_of_nonneg_left h1 hp0
  have := mul_le_mul_of_nonneg_left h2 h1p
  have e : (1 + p) * (n:ℝ) ^ 2 = 2 * n * (p * n + (1 - p) * (n / 2)) := by ring
  nlinarith

/-- `t / (t + λ)` does not fall as `t ≥ 0` rises. -/
theorem frac_mono {a b lam : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hl : 0 < lam) :
    a / (a + lam) ≤ b / (b + lam) := by
  rw [div_le_div_iff₀ (by linarith) (by linarith)]; nlinarith

/-- **The return bound.** For the family patch, any count `ω > 0`, any `χ ∈ [0, 1]`: if every kept
band receives density at most `M` per unit level sending and `κ sc ω_k S_k ≤ κe` there, then a
sending between `0` and `m` returns at most `M m · κe m / (κe m + λ)` to every place. -/
theorem returnAt_le {p sc : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hsc : 0 < sc) (hκ : 0 < κ)
    (hl : 0 < lam) {ω χ : Fin n → ℝ} (hω : ∀ k, 0 < ω k) (hχ0 : ∀ k, 0 ≤ χ k)
    (hχ1 : ∀ k, χ k ≤ 1) {M κe : ℝ} (hM0 : 0 ≤ M) (hκe : 0 ≤ κe)
    (hM : ∀ k, χ k ≠ 0 → wA n k * S n p k ≤ M)
    (hK : ∀ k, χ k ≠ 0 → κ * (sc * ω k * S n p k) ≤ κe) (g : ℝ → ℝ)
    {e : ConeSwitch.Place n → ℝ} {m : ℝ} (he : 0 ≤ e) (hm : ∀ y, e y ≤ m)
    (z : ConeSwitch.Place n) :
    (axisSys n p sc ω χ (famPatch hκ hl) g).returnAt e z ≤ M * m * (κe * m / (κe * m + lam)) := by
  have hm0 : 0 ≤ m := (he z).trans (hm z)
  set B := M * m * (κe * m / (κe * m + lam)) with hB
  have hB0 : 0 ≤ B := by positivity
  have hterm : ∀ k, (axisSys n p sc ω χ (famPatch hκ hl) g).R k z *
      ((axisSys n p sc ω χ (famPatch hκ hl) g).P k).sentBack
        ((axisSys n p sc ω χ (famPatch hκ hl) g).arrivals e k) ≤ coneK p z k * B := by
    intro k
    have hωk := hω k
    have hck := castK_nonneg hp0 hp1 z.1 k
    have hSk := S_nonneg hp0 hp1 k
    set I := (axisSys n p sc ω χ (famPatch hκ hl) g).arrivals e k with hI
    have hI0 : 0 ≤ I := by
      rw [hI, arrivals_eq]
      exact mul_nonneg (mul_nonneg hsc.le hωk.le) (Finset.sum_nonneg fun y _ =>
        mul_nonneg (mul_nonneg (volP_pos y).le (castK_nonneg hp0 hp1 _ _)) (he y))
    set J := sc * ω k * S n p k * m with hJ
    have hIJ : I ≤ J := by
      rw [hI, arrivals_eq, hJ, mul_assoc (sc * ω k)]
      refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg hsc.le hωk.le)
      unfold S; rw [Finset.sum_mul]
      exact Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (hm y)
        (mul_nonneg (volP_pos y).le (castK_nonneg hp0 hp1 _ _))
    have hsb : ((axisSys n p sc ω χ (famPatch hκ hl) g).P k).sentBack I ≤
        κ * J / (κ * J + lam) * J := by
      show (famPatch hκ hl).sentBack I ≤ _
      rw [← fam_sentBack hκ hl (hI0.trans hIJ)]
      exact (famPatch hκ hl).sentBack_mono clamp01_monotone hIJ
    have hR : (axisSys n p sc ω χ (famPatch hκ hl) g).R k z =
        χ k * coneK p z k * wA n k / (sc * ω k) := rfl
    rw [hR]
    have hRnn : 0 ≤ χ k * coneK p z k * wA n k / (sc * ω k) :=
      div_nonneg (mul_nonneg (mul_nonneg (hχ0 k) hck) (wA_pos k).le) (by positivity)
    refine (mul_le_mul_of_nonneg_left hsb hRnn).trans ?_
    by_cases hχ : χ k = 0
    · rw [hχ]; simp only [zero_mul, zero_div]; exact mul_nonneg hck hB0
    · have hJ0 : 0 ≤ J := by positivity
      have e1 : χ k * coneK p z k * wA n k / (sc * ω k) * (κ * J / (κ * J + lam) * J) =
          χ k * coneK p z k * ((wA n k * S n p k) * m * (κ * J / (κ * J + lam))) := by
        rw [hJ]; field_simp
      rw [e1]
      have hfr : κ * J / (κ * J + lam) ≤ κe * m / (κe * m + lam) := by
        refine frac_mono (by positivity) ?_ hl
        rw [hJ, show κ * (sc * ω k * S n p k * m) = κ * (sc * ω k * S n p k) * m by ring]
        exact mul_le_mul_of_nonneg_right (hK k hχ) hm0
      have hfr0 : 0 ≤ κ * J / (κ * J + lam) := by positivity
      have hin : (wA n k * S n p k) * m * (κ * J / (κ * J + lam)) ≤ B := by
        rw [hB]
        exact mul_le_mul (mul_le_mul_of_nonneg_right (hM k hχ) hm0) hfr hfr0 (by positivity)
      have hin0 : 0 ≤ (wA n k * S n p k) * m * (κ * J / (κ * J + lam)) :=
        mul_nonneg (mul_nonneg (mul_nonneg (wA_pos k).le hSk) hm0) hfr0
      calc χ k * coneK p z k * ((wA n k * S n p k) * m * (κ * J / (κ * J + lam)))
          ≤ 1 * coneK p z k * ((wA n k * S n p k) * m * (κ * J / (κ * J + lam))) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hχ1 k) hck) hin0
        _ ≤ coneK p z k * B := by rw [one_mul]; exact mul_le_mul_of_nonneg_left hin hck
  unfold System.returnAt
  refine (Finset.sum_le_sum fun k _ => hterm k).trans (le_of_eq ?_)
  rw [← Finset.sum_mul]
  have := ConeWithStores.coneK_apply p z (fun _ => (1 : ℝ))
  simp only [mul_one] at this
  rw [this]; ring

/-- The standing hypotheses of C-052 for the cone round the axis with the family's patch and
answer. -/
theorem axisHyp {p sc : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hsc : 0 < sc) {ω χ : Fin n → ℝ}
    (hω : ∀ k, 0 < ω k) (hχ0 : ∀ k, 0 ≤ χ k) (hκ : 0 < κ) (hl : 0 < lam) (hγ : 0 < γ) :
    (axisSys n p sc ω χ (famPatch hκ hl) (answer γ)).Hyp (fun _ => γ) where
  K_nonneg z k := mul_nonneg (mul_nonneg (mul_nonneg hsc.le (volP_pos z).le)
    (castK_nonneg hp0 hp1 _ _)) (hω k).le
  R_nonneg k _ := div_nonneg (mul_nonneg (mul_nonneg (hχ0 k) (castK_nonneg hp0 hp1 _ _))
    (wA_pos k).le) (mul_nonneg hsc.le (hω k).le)
  hardens _ := clamp01_monotone
  g_mono _ := answer_mono hγ.le
  g_nonneg _ y := answer_nonneg hγ.le y
  g_le _ y := (answer_lt hγ y).le

/-- A resting state's largest sending, with the return bound, satisfies `m ≤ answer γ (M m ρ)`. -/
theorem rest_max {p sc : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hsc : 0 < sc) (hκ : 0 < κ)
    (hl : 0 < lam) (hγ : 0 < γ) {ω χ : Fin n → ℝ} (hω : ∀ k, 0 < ω k) (hχ0 : ∀ k, 0 ≤ χ k)
    (hχ1 : ∀ k, χ k ≤ 1) {M κe : ℝ} (hM0 : 0 ≤ M) (hκe : 0 ≤ κe)
    (hM : ∀ k, χ k ≠ 0 → wA n k * S n p k ≤ M)
    (hK : ∀ k, χ k ≠ 0 → κ * (sc * ω k * S n p k) ≤ κe)
    {e : ConeSwitch.Place n → ℝ} (hfix : (axisSys n p sc ω χ (famPatch hκ hl) (answer γ)).sendMap e = e)
    (z0 : ConeSwitch.Place n) (hz0 : ∀ y, e y ≤ e z0) :
    0 ≤ e ∧ e z0 ≤ answer γ (M * e z0 * (κe * e z0 / (κe * e z0 + lam))) := by
  have H := axisHyp hp0 hp1 hsc hω hχ0 hκ hl hγ
  have he0 : 0 ≤ e := (System.fixed_in_box H hfix).1
  refine ⟨he0, ?_⟩
  have h1 : e z0 = answer γ ((axisSys n p sc ω χ (famPatch hκ hl) (answer γ)).returnAt e z0 + 0) :=
    (congrFun hfix z0).symm
  rw [add_zero] at h1
  calc e z0 = _ := h1
    _ ≤ _ := answer_mono hγ.le
      (returnAt_le hp0 hp1 hsc hκ hl hω hχ0 hχ1 hM0 hκe hM hK _ he0 hz0 z0)

/-- The arithmetic of the fold: `m ≤ answer γ (M m · κe m/(κe m + λ))` with `m > 0` forces
`γ M > 1` and `4 M λ ≤ κe (γ M − 1)²`. -/
theorem fold_arith {M κe m : ℝ} (hM0 : 0 ≤ M) (hκe : 0 < κe) (hl : 0 < lam) (hγ : 0 < γ)
    (hm : 0 < m) (h : m ≤ answer γ (M * m * (κe * m / (κe * m + lam)))) :
    1 < γ * M ∧ 4 * M * lam ≤ κe * (γ * M - 1) ^ 2 := by
  have ht : 0 < κe * m + lam := by positivity
  set b := M * m * (κe * m / (κe * m + lam)) with hb
  have hb0 : 0 ≤ b := by positivity
  rw [answer_of_pos hb0, le_div_iff₀ (by linarith)] at h
  have hbt : b * (κe * m + lam) = M * κe * m ^ 2 := by rw [hb]; field_simp
  -- `m (b + 1) ≤ γ b`, times `κe m + λ`, over `m`:
  have h2 : m * (M * κe * m ^ 2 + (κe * m + lam)) ≤ γ * (M * κe * m ^ 2) := by
    have := mul_le_mul_of_nonneg_right h ht.le
    nlinarith
  have h3 : M * κe * m ^ 2 + κe * m + lam ≤ γ * M * κe * m := by
    have : m * (M * κe * m ^ 2 + κe * m + lam) ≤ m * (γ * M * κe * m) := by nlinarith
    exact le_of_mul_le_mul_left this hm
  have hγM : 1 < γ * M := by
    by_contra hc; push Not at hc
    have : γ * M * κe * m ≤ κe * m := by
      have := mul_le_mul_of_nonneg_right hc (by positivity : (0:ℝ) ≤ κe * m); nlinarith
    nlinarith [mul_nonneg (mul_nonneg hM0 hκe.le) (sq_nonneg m)]
  refine ⟨hγM, ?_⟩
  nlinarith [sq_nonneg (2 * M * m - (γ * M - 1)), mul_le_mul_of_nonneg_left h3
    (by positivity : (0:ℝ) ≤ 4 * M), hκe]

/-- **No lit resting state below the bound** (general form). With the return bound of
`returnAt_le`, if `γ M ≤ 1` or `κe (γ M − 1)² < 4 M λ`, silence is the only resting state. -/
theorem no_lit_axis {p sc : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hsc : 0 < sc) (hκ : 0 < κ)
    (hl : 0 < lam) (hγ : 0 < γ) {ω χ : Fin n → ℝ} (hω : ∀ k, 0 < ω k) (hχ0 : ∀ k, 0 ≤ χ k)
    (hχ1 : ∀ k, χ k ≤ 1) {M κe : ℝ} (hM0 : 0 ≤ M) (hκe : 0 < κe)
    (hM : ∀ k, χ k ≠ 0 → wA n k * S n p k ≤ M)
    (hK : ∀ k, χ k ≠ 0 → κ * (sc * ω k * S n p k) ≤ κe)
    (hsmall : γ * M ≤ 1 ∨ κe * (γ * M - 1) ^ 2 < 4 * M * lam)
    (e : ConeSwitch.Place n → ℝ) :
    (axisSys n p sc ω χ (famPatch hκ hl) (answer γ)).sendMap e = e ↔ e = 0 := by
  constructor
  · intro hfix
    rcases isEmpty_or_nonempty (ConeSwitch.Place n) with hE | hE
    · funext y; exact (IsEmpty.false y).elim
    obtain ⟨z0, -, hz0⟩ := Finset.exists_max_image Finset.univ e Finset.univ_nonempty
    have hz0' : ∀ y, e y ≤ e z0 := fun y => hz0 y (Finset.mem_univ y)
    obtain ⟨he0, hle⟩ := rest_max hp0 hp1 hsc hκ hl hγ hω hχ0 hχ1 hM0 hκe.le hM hK hfix z0 hz0'
    rcases (he0 z0).lt_or_eq with hpos | hzero
    · obtain ⟨h1, h2⟩ := fold_arith hM0 hκe hl hγ hpos hle
      rcases hsmall with h | h
      · linarith
      · linarith
    · funext y; exact le_antisymm (hzero ▸ hz0' y) (he0 y)
  · rintro rfl
    exact silence_rest p sc ω χ _ (answer_of_nonpos le_rfl)

/-- **Statement 2: nothing small rests** (general form): a resting state whose every sending is
below `λ / (γ M κe)` is silence. -/
theorem small_rest_zero {p sc : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hsc : 0 < sc) (hκ : 0 < κ)
    (hl : 0 < lam) (hγ : 0 < γ) {ω χ : Fin n → ℝ} (hω : ∀ k, 0 < ω k) (hχ0 : ∀ k, 0 ≤ χ k)
    (hχ1 : ∀ k, χ k ≤ 1) {M κe : ℝ} (hM0 : 0 < M) (hκe : 0 < κe)
    (hM : ∀ k, χ k ≠ 0 → wA n k * S n p k ≤ M)
    (hK : ∀ k, χ k ≠ 0 → κ * (sc * ω k * S n p k) ≤ κe)
    {e : ConeSwitch.Place n → ℝ} (hfix : (axisSys n p sc ω χ (famPatch hκ hl) (answer γ)).sendMap e = e)
    (hsm : ∀ y, e y < lam / (γ * M * κe)) : e = 0 := by
  rcases isEmpty_or_nonempty (ConeSwitch.Place n) with hE | hE
  · funext y; exact (IsEmpty.false y).elim
  obtain ⟨z0, -, hz0⟩ := Finset.exists_max_image Finset.univ e Finset.univ_nonempty
  have hz0' : ∀ y, e y ≤ e z0 := fun y => hz0 y (Finset.mem_univ y)
  obtain ⟨he0, hle⟩ := rest_max hp0 hp1 hsc hκ hl hγ hω hχ0 hχ1 hM0.le hκe.le hM hK hfix z0 hz0'
  rcases (he0 z0).lt_or_eq with hpos | hzero
  · exfalso
    set m := e z0
    have hpos' : 0 < m := hpos
    have hb : answer γ (M * m * (κe * m / (κe * m + lam))) ≤ γ * (M * κe * m ^ 2 / lam) := by
      refine (answer_le_mul hγ.le _).trans ?_
      rw [abs_of_nonneg (by positivity)]
      refine mul_le_mul_of_nonneg_left ?_ hγ.le
      have hfr : κe * m / (κe * m + lam) ≤ κe * m / lam :=
        div_le_div_of_nonneg_left (by positivity) hl (by linarith [mul_pos hκe hpos'])
      calc M * m * (κe * m / (κe * m + lam)) ≤ M * m * (κe * m / lam) :=
            mul_le_mul_of_nonneg_left hfr (by positivity)
        _ = M * κe * m ^ 2 / lam := by ring
    have h1 : m ≤ γ * (M * κe * m ^ 2 / lam) := hle.trans hb
    have h2 : m < lam / (γ * M * κe) := hsm z0
    rw [lt_div_iff₀ (by positivity)] at h2
    rw [mul_div_assoc', le_div_iff₀ hl] at h1
    nlinarith [mul_lt_mul_of_pos_left h2 hpos']
  · funext y; exact le_antisymm (hzero ▸ hz0' y) (he0 y)

/-! ## 3. Lower bounds on the gain needed: a threshold per lattice, and with a cut-off near A -/

/-- `p + (1 − p)(n − 1/(2n))`: the largest density a level unit sending brings to a band. -/
def Mbar (n : ℕ) (p : ℝ) : ℝ := p + (1 - p) * ((n:ℝ) - 1 / (2 * n))

theorem cn_ge (hn : 0 < n) : (n:ℝ) - 1 / (2 * n) ≥ 1 / 2 := by
  have h1 : (1:ℝ) ≤ n := by exact_mod_cast hn
  have : 1 / (2 * (n:ℝ)) ≤ 1 / 2 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  linarith

theorem cn_le (hn : 0 < n) : (n:ℝ) - 1 / (2 * n) ≤ n := by
  have : 0 ≤ 1 / (2 * (n:ℝ)) := by positivity
  linarith

theorem Mbar_pos (hn : 0 < n) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) : 0 < Mbar n p := by
  unfold Mbar; have := cn_ge hn; nlinarith

theorem Mbar_le (hn : 0 < n) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) : Mbar n p ≤ n := by
  unfold Mbar
  have h1 : (1:ℝ) ≤ n := by exact_mod_cast hn
  have := cn_le hn
  nlinarith

theorem wA_S_le_Mbar {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (k : Fin n) :
    wA n k * S n p k ≤ Mbar n p := by
  have hm := (mid_mem (by have := k.isLt; omega) k).2
  have := wA_S_le hp1 k
  unfold Mbar; nlinarith

/-- A count with `ω · area ≤ 1` sees at most what the density count sees. -/
theorem omega_S_le {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) {ω : Fin n → ℝ}
    (hωa : ∀ k, ω k * area n k ≤ 1) {M : ℝ} (k : Fin n) (h : wA n k * S n p k ≤ M) :
    ω k * S n p k ≤ M := by
  have e : ω k * S n p k = (ω k * area n k) * (wA n k * S n p k) := by
    have := wA_area k
    calc ω k * S n p k = ω k * (wA n k * area n k) * S n p k := by rw [this]; ring
      _ = _ := by ring
  have h0 : 0 ≤ wA n k * S n p k := mul_nonneg (wA_pos k).le (S_nonneg hp0 hp1 k)
  rw [e]
  calc ω k * area n k * (wA n k * S n p k) ≤ 1 * (wA n k * S n p k) :=
        mul_le_mul_of_nonneg_right (hωa k) h0
    _ ≤ M := by rw [one_mul]; exact h

/-- From `γ M < 1 + 2 √(λ / (κ sc))` to the form used by `no_lit_axis`, with `κe = κ sc M`. -/
theorem sqrt_small {M sc : ℝ} (hM : 0 < M) (hsc : 0 < sc) (hκ : 0 < κ) (hl : 0 < lam)
    (h : γ * M < 1 + 2 * Real.sqrt (lam / (κ * sc))) :
    γ * M ≤ 1 ∨ κ * sc * M * (γ * M - 1) ^ 2 < 4 * M * lam := by
  by_cases h1 : γ * M ≤ 1
  · exact Or.inl h1
  · right
    push Not at h1
    have hq : 0 ≤ lam / (κ * sc) := by positivity
    have hs := Real.sq_sqrt hq
    have ht : (γ * M - 1) ^ 2 < 4 * (lam / (κ * sc)) := by
      have h0 : 0 < γ * M - 1 := by linarith
      have h2 : γ * M - 1 < 2 * Real.sqrt (lam / (κ * sc)) := by linarith
      nlinarith [Real.sqrt_nonneg (lam / (κ * sc))]
    have hk : 0 < κ * sc * M := by positivity
    have := mul_lt_mul_of_pos_left ht hk
    have e : κ * sc * M * (4 * (lam / (κ * sc))) = 4 * M * lam := by field_simp
    linarith

/-- **Statement 4: on every lattice a gain below which silence is the only resting state**, for the
density count, and for any count that sees no more than it (`ω · area ≤ 1`, the total count
included): no lit resting state while `γ (p + (1 − p)(n − 1/(2n))) < 1 + 2 √(λ / (κ sc))`. The
bound falls in proportion to `1/n`. -/
theorem no_lit_dens (hn : 0 < n) {p sc : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hsc : 0 < sc)
    (hκ : 0 < κ) (hl : 0 < lam) (hγ : 0 < γ) {ω : Fin n → ℝ} (hω : ∀ k, 0 < ω k)
    (hωa : ∀ k, ω k * area n k ≤ 1)
    (h : γ * Mbar n p < 1 + 2 * Real.sqrt (lam / (κ * sc))) (e : ConeSwitch.Place n → ℝ) :
    (axisSys n p sc ω (keep n) (famPatch hκ hl) (answer γ)).sendMap e = e ↔ e = 0 := by
  have hM := Mbar_pos hn hp0 hp1
  refine no_lit_axis (M := Mbar n p) (κe := κ * sc * Mbar n p) hp0 hp1 hsc hκ hl hγ hω
    (fun _ => zero_le_one) (fun _ => le_rfl) hM.le (by positivity)
    (fun k _ => wA_S_le_Mbar hp0 hp1 k) (fun k _ => ?_) (sqrt_small hM hsc hκ hl h) e
  have := omega_S_le hp0 hp1 hωa k (wA_S_le_Mbar hp0 hp1 k)
  have e1 : κ * (sc * ω k * S n p k) = κ * sc * (ω k * S n p k) := by ring
  rw [e1]
  exact mul_le_mul_of_nonneg_left this (by positivity)

/-- **Statement 6: a cut-off near A brings back a threshold that does not depend on the lattice.**
With the bands within `δ` of A sending nothing back, for the density count and any count that sees
no more than it: no lit resting state while `γ (p + (1 − p)/(2δ)) < 1 + 2 √(λ / (κ sc))`, on every
lattice. -/
theorem no_lit_cut {p sc δ : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hsc : 0 < sc) (hδ : 0 < δ)
    (hκ : 0 < κ) (hl : 0 < lam) (hγ : 0 < γ) {ω : Fin n → ℝ} (hω : ∀ k, 0 < ω k)
    (hωa : ∀ k, ω k * area n k ≤ 1)
    (h : γ * (p + (1 - p) / (2 * δ)) < 1 + 2 * Real.sqrt (lam / (κ * sc)))
    (e : ConeSwitch.Place n → ℝ) :
    (axisSys n p sc ω (cutχ n δ) (famPatch hκ hl) (answer γ)).sendMap e = e ↔ e = 0 := by
  have hM : 0 < p + (1 - p) / (2 * δ) := by
    rcases hp0.lt_or_eq with h0 | h0
    · have : 0 ≤ (1 - p) / (2 * δ) := div_nonneg (by linarith) (by positivity)
      linarith
    · rw [← h0]; simp; positivity
  have hcut : ∀ k, cutχ n δ k ≠ 0 → δ ≤ mid n k := fun k hk => by
    unfold cutχ at hk; split_ifs at hk with h'
    · exact h'
    · exact absurd rfl hk
  refine no_lit_axis (M := p + (1 - p) / (2 * δ)) (κe := κ * sc * (p + (1 - p) / (2 * δ)))
    hp0 hp1 hsc hκ hl hγ hω (fun k => by unfold cutχ; split_ifs <;> norm_num)
    (fun k => by unfold cutχ; split_ifs <;> norm_num) hM.le (by positivity)
    (fun k hk => wA_S_le_cut hp0 hp1 hδ k (hcut k hk)) (fun k hk => ?_)
    (sqrt_small hM hsc hκ hl h) e
  have := omega_S_le hp0 hp1 hωa k (wA_S_le_cut hp0 hp1 hδ k (hcut k hk))
  have e1 : κ * (sc * ω k * S n p k) = κ * sc * (ω k * S n p k) := by ring
  rw [e1]
  exact mul_le_mul_of_nonneg_left this (by positivity)

/-- **Statement 2, explicit: nothing small rests.** For the density count and any count that sees
no more than it, a resting state with every place below `λ / (γ κ sc n²)` is silence. -/
theorem small_rest_zero_axis (hn : 0 < n) {p sc : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hsc : 0 < sc)
    (hκ : 0 < κ) (hl : 0 < lam) (hγ : 0 < γ) {ω : Fin n → ℝ} (hω : ∀ k, 0 < ω k)
    (hωa : ∀ k, ω k * area n k ≤ 1) {e : ConeSwitch.Place n → ℝ}
    (hfix : (axisSys n p sc ω (keep n) (famPatch hκ hl) (answer γ)).sendMap e = e)
    (hsm : ∀ y, e y < lam / (γ * κ * sc * (n:ℝ) ^ 2)) : e = 0 := by
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hMn : ∀ k, wA n k * S n p k ≤ n := fun k =>
    (wA_S_le_Mbar hp0 hp1 k).trans (Mbar_le hn hp0 hp1)
  refine small_rest_zero (M := n) (κe := κ * sc * n) hp0 hp1 hsc hκ hl hγ hω
    (fun _ => zero_le_one) (fun _ => le_rfl) hn' (by positivity) (fun k _ => hMn k)
    (fun k _ => ?_) hfix fun y => ?_
  · have := omega_S_le hp0 hp1 hωa k (hMn k)
    have e1 : κ * (sc * ω k * S n p k) = κ * sc * (ω k * S n p k) := by ring
    rw [e1]
    exact mul_le_mul_of_nonneg_left this (by positivity)
  · have e2 : γ * (n:ℝ) * (κ * sc * n) = γ * κ * sc * (n:ℝ) ^ 2 := by ring
    rw [e2]; exact hsm y

/-- **The total count: a threshold that does not fall as the surface is divided.** With stores
counting all that arrives at their band (not per unit area): no lit resting state while
`γ² (1 + p) κ sc < 8 λ`, on every lattice. -/
theorem no_lit_total (hn : 0 < n) {p sc : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hsc : 0 < sc)
    (hκ : 0 < κ) (hl : 0 < lam) (hγ : 0 < γ) (h : γ ^ 2 * (1 + p) * κ * sc < 8 * lam)
    (e : ConeSwitch.Place n → ℝ) :
    (axisSys n p sc (total n) (keep n) (famPatch hκ hl) (answer γ)).sendMap e = e ↔ e = 0 := by
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hMn : ∀ k, wA n k * S n p k ≤ n := fun k =>
    (wA_S_le_Mbar hp0 hp1 k).trans (Mbar_le hn hp0 hp1)
  refine no_lit_axis (M := n) (κe := κ * sc * ((1 + p) / (2 * n))) hp0 hp1 hsc hκ hl hγ
    (fun _ => one_pos) (fun _ => zero_le_one) (fun _ => le_rfl) hn'.le (by positivity)
    (fun k _ => hMn k) (fun k _ => ?_) ?_ e
  · have := S_le_total hp0 hp1 k
    have e1 : κ * (sc * 1 * S n p k) = κ * sc * S n p k := by ring
    rw [e1]
    exact mul_le_mul_of_nonneg_left this (by positivity)
  · by_cases h1 : γ * n ≤ 1
    · exact Or.inl h1
    · right
      push Not at h1
      have h2 : (γ * n - 1) ^ 2 < (γ * n) ^ 2 := by nlinarith
      have hk : 0 < κ * sc * ((1 + p) / (2 * n)) := by positivity
      have h3 := mul_lt_mul_of_pos_left h2 hk
      have e3 : κ * sc * ((1 + p) / (2 * n)) * (γ * n) ^ 2 = (γ ^ 2 * (1 + p) * κ * sc) * n / 2 := by
        field_simp
      have h4 : (γ ^ 2 * (1 + p) * κ * sc) * n / 2 < 4 * n * lam := by nlinarith
      linarith

/-! ## 4. A lit resting state once the bands are fine enough -/

/-- ADDED candidate encoding, adopts nothing (a test pattern, not a state of the theory). The
pattern that sends `x` from every place casting across onto the band nearest A, nothing elsewhere. -/
def colPat (hn : 0 < n) (x : ℝ) : ConeSwitch.Place n → ℝ :=
  fun y => if y.1.2 = (⟨0, hn⟩ : Fin n) then x else 0

/-- The volume of the places casting across onto the band nearest A (C-059's `col0_vol`). -/
def Vcol (n : ℕ) : ℝ := ((n:ℝ) ^ 2 - 1/2) / (2 * (n:ℝ) ^ 3)

theorem wA_zero (hn : 0 < n) : wA n ⟨0, hn⟩ = 2 * (n:ℝ) ^ 2 := by
  have hn' : (n:ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  unfold wA area; rw [mid_eq]; simp [hq]; field_simp

theorem wA_Vcol (hn : 0 < n) : wA n ⟨0, hn⟩ * Vcol n = (n:ℝ) - 1 / (2 * n) := by
  have hn' : (n:ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  rw [wA_zero hn]; unfold Vcol; field_simp

theorem Vcol_pos (hn : 0 < n) : 0 < Vcol n := by
  have h1 : (1:ℝ) ≤ n := by exact_mod_cast hn
  unfold Vcol; apply div_pos _ (by positivity); nlinarith

/-- The arithmetic of the loop at A: with `x = (γ A − 1)/(2A)`, `γ A > 1` and
`4 A λ ≤ κ a (γ A − 1)²`, the answer to `A x · κ a x / (κ a x + λ)` is at least `x`. -/
theorem key_ineq {A a x : ℝ} (hA : 0 < A) (ha : 0 < a) (hκ : 0 < κ) (hl : 0 < lam)
    (hx : x = (γ * A - 1) / (2 * A)) (hγA : 1 < γ * A)
    (hD : 4 * A * lam ≤ κ * a * (γ * A - 1) ^ 2) :
    x ≤ answer γ (A * x * (κ * a * x / (κ * a * x + lam))) := by
  have h2Ax : 2 * A * x = γ * A - 1 := by rw [hx]; field_simp
  have hx0 : 0 < x := by rw [hx]; apply div_pos (by linarith) (by positivity)
  have hden : 0 < κ * a * x + lam := by positivity
  set ρ := κ * a * x / (κ * a * x + lam) with hρ
  have hρd : ρ * (κ * a * x + lam) = κ * a * x := by rw [hρ]; field_simp
  have hρ0 : 0 ≤ ρ := by positivity
  have hq : 0 ≤ A * x * ρ := by positivity
  rw [answer_of_pos hq, le_div_iff₀ (by linarith)]
  -- `κ a x (γ A − 1) ≥ 2 λ`
  have hk : 2 * lam ≤ κ * a * x * (γ * A - 1) := by
    have : κ * a * (γ * A - 1) ^ 2 = 2 * A * (κ * a * x * (γ * A - 1)) := by
      rw [← h2Ax]; ring
    rw [this] at hD
    nlinarith
  -- so `ρ (γ A + 1) ≥ 2`
  have hρ2 : 2 ≤ ρ * (γ * A + 1) := by
    have : 2 * (κ * a * x + lam) ≤ ρ * (γ * A + 1) * (κ * a * x + lam) := by
      rw [show ρ * (γ * A + 1) * (κ * a * x + lam) = (ρ * (κ * a * x + lam)) * (γ * A + 1) by ring,
        hρd]
      nlinarith
    exact le_of_mul_le_mul_right this hden
  nlinarith [mul_nonneg hx0.le hρ0]

/-- **The loop at A pushes the column pattern up.** For the family patch, any count `ω > 0`, every
band kept, `p < 1`: with `A = (1 − p)² (n − 1/(2n))` and `a = sc · ω₀ · (1 − p) · Vcol n` (what a
unit sending on the column brings, at least, to the store at the band nearest A), if `γ A > 1` and
`4 A λ ≤ κ a (γ A − 1)²`, the column pattern with `x = (γ A − 1)/(2A)` is returned at least as
large as itself. -/
theorem colPat_le (hn : 0 < n) {p sc : ℝ} (hp0 : 0 ≤ p) (hp1 : p < 1) (hsc : 0 < sc)
    (hκ : 0 < κ) (hl : 0 < lam) (hγ : 0 < γ) {ω : Fin n → ℝ} (hω : ∀ k, 0 < ω k)
    (hγA : 1 < γ * ((1 - p) ^ 2 * ((n:ℝ) - 1 / (2 * n))))
    (hD : 4 * ((1 - p) ^ 2 * ((n:ℝ) - 1 / (2 * n))) * lam ≤
      κ * (sc * ω ⟨0, hn⟩ * (1 - p) * Vcol n) * (γ * ((1 - p) ^ 2 * ((n:ℝ) - 1 / (2 * n))) - 1) ^ 2) :
    colPat hn ((γ * ((1 - p) ^ 2 * ((n:ℝ) - 1 / (2 * n))) - 1) / (2 * ((1 - p) ^ 2 * ((n:ℝ) - 1 / (2 * n))))) ≤
      (axisSys n p sc ω (keep n) (famPatch hκ hl) (answer γ)).sendMap
        (colPat hn ((γ * ((1 - p) ^ 2 * ((n:ℝ) - 1 / (2 * n))) - 1) / (2 * ((1 - p) ^ 2 * ((n:ℝ) - 1 / (2 * n)))))) := by
  set A := (1 - p) ^ 2 * ((n:ℝ) - 1 / (2 * n)) with hA
  set a := sc * ω ⟨0, hn⟩ * (1 - p) * Vcol n with ha
  set x := (γ * A - 1) / (2 * A) with hx
  set c0 : Fin n := ⟨0, hn⟩ with hc0
  have h1p : 0 < 1 - p := by linarith
  have hA0 : 0 < A := by have := cn_ge hn; positivity
  have hV := Vcol_pos hn
  have hω0 := hω c0
  have ha0 : 0 < a := by positivity
  have hx0 : 0 < x := by rw [hx]; apply div_pos (by linarith) (by positivity)
  set W := axisSys n p sc ω (keep n) (famPatch hκ hl) (answer γ) with hW
  have H := axisHyp (n := n) hp0 hp1.le hsc hω (fun _ => zero_le_one) hκ hl hγ
  have he0 : 0 ≤ colPat hn x := fun y => by simp only [colPat, Pi.zero_apply]; split_ifs <;> linarith
  intro y
  by_cases hy : y.1.2 = c0
  · have hey : colPat hn x y = x := by simp [colPat, hy, hc0]
    rw [hey]
    -- what arrives at the band nearest A
    have harr : a * x ≤ W.arrivals (colPat hn x) c0 := by
      rw [hW, arrivals_eq]
      have hcol : (1 - p) * x * Vcol n ≤ ∑ y, volP y * coneK p y c0 * colPat hn x y := by
        rw [Vcol, ← col0_vol hn, Finset.mul_sum]
        refine Finset.sum_le_sum fun z _ => ?_
        by_cases hz : z.1.2 = c0
        · have hz' : z.1.2 = ⟨0, hn⟩ := hz
          have hK : 1 - p ≤ coneK p z c0 := by
            unfold coneK castK; rw [ite_t hz]; split_ifs <;> linarith
          simp only [colPat, hz', ↓reduceIte, mul_one]
          have := (volP_pos z).le
          nlinarith [mul_nonneg (mul_nonneg this (sub_nonneg.2 hK)) hx0.le]
        · have hz' : ¬ z.1.2 = ⟨0, hn⟩ := hz
          simp [colPat, hz']
      have : a * x = sc * ω c0 * ((1 - p) * x * Vcol n) := by rw [ha]; ring
      rw [this]
      exact mul_le_mul_of_nonneg_left hcol (by positivity)
    have hsb : κ * (a * x) / (κ * (a * x) + lam) * (a * x) ≤
        (W.P c0).sentBack (W.arrivals (colPat hn x) c0) := by
      rw [← fam_sentBack hκ hl (by positivity : 0 ≤ a * x)]
      exact (famPatch hκ hl).sentBack_mono clamp01_monotone harr
    -- what returns to `y` from the band nearest A
    have hR : (1 - p) * wA n c0 / (sc * ω c0) ≤ W.R c0 y := by
      show (1 - p) * wA n c0 / (sc * ω c0) ≤ keep n c0 * coneK p y c0 * wA n c0 / (sc * ω c0)
      apply div_le_div_of_nonneg_right _ (by positivity)
      have hK : 1 - p ≤ coneK p y c0 := by
        unfold coneK castK; rw [ite_t hy]; split_ifs <;> linarith
      unfold keep; rw [one_mul]
      exact mul_le_mul_of_nonneg_right hK (wA_pos c0).le
    have hret : A * x * (κ * a * x / (κ * a * x + lam)) ≤ W.returnAt (colPat hn x) y := by
      have hterm : ∀ k, 0 ≤ W.R k y * (W.P k).sentBack (W.arrivals (colPat hn x) k) := fun k =>
        mul_nonneg (H.R_nonneg k y) ((W.P k).sentBack_nonneg _)
      refine le_trans ?_ (Finset.single_le_sum (f := fun k => W.R k y *
        (W.P k).sentBack (W.arrivals (colPat hn x) k)) (fun k _ => hterm k) (Finset.mem_univ c0))
      have e1 : A * x * (κ * a * x / (κ * a * x + lam)) = (1 - p) * wA n c0 / (sc * ω c0) *
          (κ * (a * x) / (κ * (a * x) + lam) * (a * x)) := by
        have hw := wA_Vcol hn
        rw [hA, ha, ← hw, hc0]
        field_simp
      rw [e1]
      exact mul_le_mul hR hsb (by positivity) (H.R_nonneg c0 y)
    have := key_ineq hA0 ha0 hκ hl hx hγA hD
    refine this.trans ?_
    show answer γ _ ≤ answer γ (W.returnAt (colPat hn x) y + 0)
    rw [add_zero]
    exact answer_mono hγ.le hret
  · have hy' : ¬ y.1.2 = (⟨0, hn⟩ : Fin n) := hy
    have hey : colPat hn x y = 0 := by simp [colPat, hy']
    rw [hey]
    exact H.g_nonneg y _

/-- **The greatest resting state lies above the column pattern**, and so is not silence. -/
theorem lit_core (hn : 0 < n) {p sc : ℝ} (hp0 : 0 ≤ p) (hp1 : p < 1) (hsc : 0 < sc)
    (hκ : 0 < κ) (hl : 0 < lam) (hγ : 0 < γ) {ω : Fin n → ℝ} (hω : ∀ k, 0 < ω k)
    (hγA : 1 < γ * ((1 - p) ^ 2 * ((n:ℝ) - 1 / (2 * n))))
    (hD : 4 * ((1 - p) ^ 2 * ((n:ℝ) - 1 / (2 * n))) * lam ≤
      κ * (sc * ω ⟨0, hn⟩ * (1 - p) * Vcol n) * (γ * ((1 - p) ^ 2 * ((n:ℝ) - 1 / (2 * n))) - 1) ^ 2) :
    colPat hn ((γ * ((1 - p) ^ 2 * ((n:ℝ) - 1 / (2 * n))) - 1) / (2 * ((1 - p) ^ 2 * ((n:ℝ) - 1 / (2 * n))))) ≤
      (axisSys n p sc ω (keep n) (famPatch hκ hl) (answer γ)).greatest (fun _ => γ) ∧
    (axisSys n p sc ω (keep n) (famPatch hκ hl) (answer γ)).greatest (fun _ => γ) ≠ 0 := by
  set A := (1 - p) ^ 2 * ((n:ℝ) - 1 / (2 * n)) with hA
  set x := (γ * A - 1) / (2 * A) with hx
  have hA0 : 0 < A := by have := cn_ge hn; have : 0 < 1 - p := by linarith
                         positivity
  have hx0 : 0 < x := by rw [hx]; apply div_pos (by linarith) (by positivity)
  have H := axisHyp (n := n) hp0 hp1.le hsc hω (fun _ => zero_le_one) hκ hl hγ
  have hup := colPat_le hn hp0 hp1 hsc hκ hl hγ hω hγA hD
  have he0 : 0 ≤ colPat hn x := fun y => by simp only [colPat, Pi.zero_apply]; split_ifs <;> linarith
  have hne : colPat hn x ≠ 0 := by
    intro h
    have := congrFun h ⟨(⟨0, hn⟩, ⟨0, hn⟩), le_rfl⟩
    simp [colPat] at this
    linarith
  have hG : colPat hn x ≤ fun _ => γ := hup.trans fun y => H.g_le y _
  refine ⟨(gfpBox_spec H.mono (System.bot_le_map H) (System.map_le_top H)
    (System.bot_le_top H)).2.2.2 _ he0 hG hup, ?_⟩
  exact (System.greatest_ne_zero_iff H).2 ⟨_, hne, he0, hup⟩

/-- From `1 + 2 √Q ≤ γ A` with `A λ ≤ κ a Q` to the conditions of `lit_core`. -/
theorem sqrt_big {A a Q : ℝ} (hQ : 0 < Q) (ha : 0 ≤ a) (hκ : 0 < κ)
    (h : 1 + 2 * Real.sqrt Q ≤ γ * A) (hAQ : A * lam ≤ κ * a * Q) :
    1 < γ * A ∧ 4 * A * lam ≤ κ * a * (γ * A - 1) ^ 2 := by
  have hs := Real.sqrt_pos.2 hQ
  have hsq := Real.sq_sqrt hQ.le
  refine ⟨by linarith, ?_⟩
  have h2 : 4 * Q ≤ (γ * A - 1) ^ 2 := by nlinarith
  have := mul_le_mul_of_nonneg_left h2 (by positivity : (0:ℝ) ≤ κ * a)
  nlinarith

/-- **Statement 3, density count: for every gain a lit resting state once the bands are fine
enough.** With `C = 1 + 2 √((1 − p) λ / (κ sc))`, whenever `γ (1 − p)² (n − 1/(2n)) ≥ C` the
greatest resting state is at least `x = (γ A − 1)/(2A)` on every place casting across onto the band
nearest A, so it is not silence. So the least gain with a lit resting state is at most
`C / ((1 − p)² (n − 1/(2n)))`. -/
theorem lit_dens (hn : 0 < n) {p sc : ℝ} (hp0 : 0 ≤ p) (hp1 : p < 1) (hsc : 0 < sc)
    (hκ : 0 < κ) (hl : 0 < lam) (hγ : 0 < γ)
    (h : 1 + 2 * Real.sqrt ((1 - p) * lam / (κ * sc)) ≤ γ * ((1 - p) ^ 2 * ((n:ℝ) - 1 / (2 * n)))) :
    colPat hn ((γ * ((1 - p) ^ 2 * ((n:ℝ) - 1 / (2 * n))) - 1) / (2 * ((1 - p) ^ 2 * ((n:ℝ) - 1 / (2 * n))))) ≤
      (axisSys n p sc (dens n) (keep n) (famPatch hκ hl) (answer γ)).greatest (fun _ => γ) ∧
    (axisSys n p sc (dens n) (keep n) (famPatch hκ hl) (answer γ)).greatest (fun _ => γ) ≠ 0 := by
  have h1p : 0 < 1 - p := by linarith
  have hAQ : (1 - p) ^ 2 * ((n:ℝ) - 1 / (2 * n)) * lam ≤
      κ * (sc * dens n ⟨0, hn⟩ * (1 - p) * Vcol n) * ((1 - p) * lam / (κ * sc)) := by
    have hw := wA_Vcol hn
    unfold dens
    apply le_of_eq
    have e : κ * (sc * wA n ⟨0, hn⟩ * (1 - p) * Vcol n) * ((1 - p) * lam / (κ * sc)) =
        (1 - p) ^ 2 * (wA n ⟨0, hn⟩ * Vcol n) * lam := by field_simp
    rw [e, hw]
  obtain ⟨h1, h2⟩ := sqrt_big (a := sc * dens n ⟨0, hn⟩ * (1 - p) * Vcol n)
    (by positivity : 0 < (1 - p) * lam / (κ * sc))
    (by have := Vcol_pos hn; have := dens_pos (⟨0, hn⟩ : Fin n); positivity) hκ h hAQ
  exact lit_core hn hp0 hp1 hsc hκ hl hγ dens_pos h1 h2

/-- **Statement 3 with an explicit number of bands**: for `n ≥ C/(γ (1 − p)²) + 1`. -/
theorem lit_dens_eventually {p sc : ℝ} (hp0 : 0 ≤ p) (hp1 : p < 1) (hsc : 0 < sc)
    (hκ : 0 < κ) (hl : 0 < lam) (hγ : 0 < γ) (n : ℕ)
    (hN : (1 + 2 * Real.sqrt ((1 - p) * lam / (κ * sc))) / (γ * (1 - p) ^ 2) + 1 ≤ n) :
    ∃ _ : 0 < n,
      (axisSys n p sc (dens n) (keep n) (famPatch hκ hl) (answer γ)).greatest (fun _ => γ) ≠ 0 := by
  have h1p : 0 < 1 - p := by linarith
  set C := 1 + 2 * Real.sqrt ((1 - p) * lam / (κ * sc)) with hC
  have hC0 : 0 < C := by have := Real.sqrt_nonneg ((1 - p) * lam / (κ * sc)); linarith
  have hk : 0 < γ * (1 - p) ^ 2 := by positivity
  have hpos : (1:ℝ) ≤ n := by have : 0 < C / (γ * (1 - p) ^ 2) := by positivity
                              linarith
  have hn : 0 < n := by exact_mod_cast (lt_of_lt_of_le one_pos hpos)
  refine ⟨hn, (lit_dens hn hp0 hp1 hsc hκ hl hγ ?_).2⟩
  have hc : (n:ℝ) - 1 ≤ (n:ℝ) - 1 / (2 * n) := by
    have : 1 / (2 * (n:ℝ)) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
    linarith
  have h2 : C / (γ * (1 - p) ^ 2) ≤ (n:ℝ) - 1 := by linarith
  rw [div_le_iff₀ hk] at h2
  nlinarith

/-- **Statement 3: so the cone round the axis has more than one resting state** (C-052's least,
silence, and its greatest differ). -/
theorem memory_dens (hn : 0 < n) {p sc : ℝ} (hp0 : 0 ≤ p) (hp1 : p < 1) (hsc : 0 < sc)
    (hκ : 0 < κ) (hl : 0 < lam) (hγ : 0 < γ)
    (h : 1 + 2 * Real.sqrt ((1 - p) * lam / (κ * sc)) ≤ γ * ((1 - p) ^ 2 * ((n:ℝ) - 1 / (2 * n)))) :
    (axisSys n p sc (dens n) (keep n) (famPatch hκ hl) (answer γ)).least (fun _ => γ) = 0 ∧
    ∃ e e', (axisSys n p sc (dens n) (keep n) (famPatch hκ hl) (answer γ)).sendMap e = e ∧
      (axisSys n p sc (dens n) (keep n) (famPatch hκ hl) (answer γ)).sendMap e' = e' ∧ e ≠ e' := by
  have H := axisHyp (n := n) hp0 hp1.le hsc dens_pos (fun _ => zero_le_one) hκ hl hγ
  have hl0 := System.least_eq_zero H rfl fun _ => answer_of_nonpos le_rfl
  refine ⟨hl0, (System.memory_iff H).2 ?_⟩
  rw [hl0]
  exact fun h' => (lit_dens hn hp0 hp1 hsc hκ hl hγ h).2 h'.symm

/-- **The total count, a lit resting state**: once
`γ (1 − p)² (n − 1/(2n)) ≥ 1 + 2 √(2 n² (1 − p) λ / (κ sc))`. The right side over `(1 − p)² n`
tends to a positive constant as `n` grows: under this count the least gain does not fall to zero. -/
theorem lit_total (hn : 0 < n) {p sc : ℝ} (hp0 : 0 ≤ p) (hp1 : p < 1) (hsc : 0 < sc)
    (hκ : 0 < κ) (hl : 0 < lam) (hγ : 0 < γ)
    (h : 1 + 2 * Real.sqrt (2 * (n:ℝ) ^ 2 * (1 - p) * lam / (κ * sc)) ≤
      γ * ((1 - p) ^ 2 * ((n:ℝ) - 1 / (2 * n)))) :
    (axisSys n p sc (total n) (keep n) (famPatch hκ hl) (answer γ)).greatest (fun _ => γ) ≠ 0 := by
  have h1p : 0 < 1 - p := by linarith
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hAQ : (1 - p) ^ 2 * ((n:ℝ) - 1 / (2 * n)) * lam ≤
      κ * (sc * total n ⟨0, hn⟩ * (1 - p) * Vcol n) * (2 * (n:ℝ) ^ 2 * (1 - p) * lam / (κ * sc)) := by
    have hw := wA_Vcol hn
    rw [wA_zero hn] at hw
    unfold total
    apply le_of_eq
    have e : κ * (sc * 1 * (1 - p) * Vcol n) * (2 * (n:ℝ) ^ 2 * (1 - p) * lam / (κ * sc)) =
        (1 - p) ^ 2 * (2 * (n:ℝ) ^ 2 * Vcol n) * lam := by field_simp
    rw [e, hw]
  obtain ⟨h1, h2⟩ := sqrt_big (a := sc * total n ⟨0, hn⟩ * (1 - p) * Vcol n)
    (by positivity : 0 < 2 * (n:ℝ) ^ 2 * (1 - p) * lam / (κ * sc))
    (by have := Vcol_pos hn; unfold total; positivity) hκ h hAQ
  exact (lit_core hn hp0 hp1 hsc hκ hl hγ (fun _ => one_pos) h1 h2).2

/-! ## 5. Flat slice, even split, two cells: C-058's first limit, the exact small case

C-058's cone in a flat slice (`ConeWithStores.coneSys`) on the lattice of two cells: three places,
`(0,0)` casting both arms onto cell `0`, `(1,0)` casting down onto cell `1` and across onto cell
`0`, `(1,1)` casting both arms onto cell `1`. -/

/-- The place casting both arms onto cell `0`. -/
def z00 : ConeSwitch.Place 2 := ⟨(0, 0), le_rfl⟩
/-- The place casting down onto cell `1` and across onto cell `0`. -/
def z10 : ConeSwitch.Place 2 := ⟨(1, 0), by decide⟩
/-- The place casting both arms onto cell `1`. -/
def z11 : ConeSwitch.Place 2 := ⟨(1, 1), le_rfl⟩

theorem univ2 : (Finset.univ : Finset (ConeSwitch.Place 2)) = {z00, z10, z11} := by decide

theorem sum2 (F : ConeSwitch.Place 2 → ℝ) : ∑ y, F y = F z00 + F z10 + F z11 := by
  rw [univ2, Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
  ring

/-- In the flat slice, what returns to place `z` is the two cast points' patches' returns, read
with the shares `p` and `1 − p`, over `sc n`. -/
theorem flat_returnAt (p sc : ℝ) (P : Patch) (g : ℝ → ℝ) (e : ConeSwitch.Place n → ℝ)
    (z : ConeSwitch.Place n) :
    (ConeWithStores.coneSys n p sc P g).returnAt e z =
      (p * P.sentBack ((ConeWithStores.coneSys n p sc P g).arrivals e z.1.1) +
        (1 - p) * P.sentBack ((ConeWithStores.coneSys n p sc P g).arrivals e z.1.2)) / (sc * n) := by
  set W := ConeWithStores.coneSys n p sc P g with hW
  unfold System.returnAt
  have hR : ∀ k, W.R k z = coneK p z k / (sc * n) := fun k => rfl
  have hP : ∀ k, W.P k = P := fun k => rfl
  simp only [hR, hP]
  rw [← ConeWithStores.coneK_apply p z (fun k => P.sentBack (W.arrivals e k)), Finset.sum_div]
  exact Finset.sum_congr rfl fun k _ => by ring

theorem flat2_arr0 (sc : ℝ) (P : Patch) (g : ℝ → ℝ) (e : ConeSwitch.Place 2 → ℝ) :
    (ConeWithStores.coneSys 2 (1 / 2) sc P g).arrivals e 0 = sc * (e z00 + e z10) / 2 := by
  simp only [System.arrivals, ConeWithStores.coneSys]
  rw [sum2]
  simp [coneA, coneK, castK, tri, z00, z10, z11]
  ring

theorem flat2_arr1 (sc : ℝ) (P : Patch) (g : ℝ → ℝ) (e : ConeSwitch.Place 2 → ℝ) :
    (ConeWithStores.coneSys 2 (1 / 2) sc P g).arrivals e 1 = sc * (e z10 + e z11) / 2 := by
  simp only [System.arrivals, ConeWithStores.coneSys]
  rw [sum2]
  simp [coneA, coneK, castK, tri, z00, z10, z11]
  ring

/-- The family patch sends back strictly more under strictly more arrivals, from zero up. -/
theorem fam_sentBack_strict (hκ : 0 < κ) (hl : 0 < lam) {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) :
    (famPatch hκ hl).sentBack a < (famPatch hκ hl).sentBack b := by
  rcases ha.lt_or_eq with ha' | ha'
  · exact ConeWithStores.sentBack_strict _ clamp01_monotone
      (ConeWithStores.famPatch_pos hκ hl) ha' hab
  · subst ha'
    rw [Patch.sentBack_zero, fam_sentBack hκ hl hab.le]
    have hb : 0 < b := hab
    positivity

/-- The three sendings of a resting state of the two-cell flat slice, at an even split, in terms of
what the two cells send back. -/
theorem flat2_fixed (hκ : 0 < κ) (hl : 0 < lam) (sc : ℝ) {e : ConeSwitch.Place 2 → ℝ}
    (hfix : (ConeWithStores.coneSys 2 (1 / 2) sc (famPatch hκ hl) (answer γ)).sendMap e = e) :
    e z00 = answer γ ((famPatch hκ hl).sentBack (sc * (e z00 + e z10) / 2) / (sc * 2)) ∧
    e z10 = answer γ (((famPatch hκ hl).sentBack (sc * (e z10 + e z11) / 2) +
      (famPatch hκ hl).sentBack (sc * (e z00 + e z10) / 2)) / 2 / (sc * 2)) ∧
    e z11 = answer γ ((famPatch hκ hl).sentBack (sc * (e z10 + e z11) / 2) / (sc * 2)) := by
  have h : ∀ z, e z = answer γ
      ((ConeWithStores.coneSys 2 (1 / 2) sc (famPatch hκ hl) (answer γ)).returnAt e z + 0) :=
    fun z => (congrFun hfix z).symm
  refine ⟨?_, ?_, ?_⟩
  · refine (h z00).trans ?_
    rw [flat_returnAt]
    have e1 : (z00.1.1 : Fin 2) = 0 := rfl
    have e2 : (z00.1.2 : Fin 2) = 0 := rfl
    rw [e1, e2, flat2_arr0]
    congr 1; push_cast; ring
  · refine (h z10).trans ?_
    rw [flat_returnAt]
    have e1 : (z10.1.1 : Fin 2) = 1 := rfl
    have e2 : (z10.1.2 : Fin 2) = 0 := rfl
    rw [e1, e2, flat2_arr0, flat2_arr1]
    congr 1; push_cast; ring
  · refine (h z11).trans ?_
    rw [flat_returnAt]
    have e1 : (z11.1.1 : Fin 2) = 1 := rfl
    have e2 : (z11.1.2 : Fin 2) = 1 := rfl
    rw [e1, e2, flat2_arr1]
    congr 1; push_cast; ring

/-- **Statement 7, two cells: a resting state that is the same at the two corner places is
level.** -/
theorem flat2_sym_level (hκ : 0 < κ) (hl : 0 < lam) (sc : ℝ) {e : ConeSwitch.Place 2 → ℝ}
    (hfix : (ConeWithStores.coneSys 2 (1 / 2) sc (famPatch hκ hl) (answer γ)).sendMap e = e)
    (hsym : e z00 = e z11) : e z10 = e z00 := by
  obtain ⟨h0, h1, -⟩ := flat2_fixed hκ hl sc hfix
  have harg : ((famPatch hκ hl).sentBack (sc * (e z10 + e z11) / 2) +
      (famPatch hκ hl).sentBack (sc * (e z00 + e z10) / 2)) / 2 / (sc * 2) =
      (famPatch hκ hl).sentBack (sc * (e z00 + e z10) / 2) / (sc * 2) := by
    rw [← hsym, show e z10 + e z00 = e z00 + e z10 by ring]; ring
  rw [h1, harg, ← h0]

/-- **Statement 7, two cells: a resting state is ordered along the slice.** If the corner place
casting onto cell `0` sends less than the corner place casting onto cell `1`, the middle place
sends strictly between them (gain `γ > 0`, scale `sc > 0`). -/
theorem flat2_ordered (hκ : 0 < κ) (hl : 0 < lam) (hγ : 0 < γ) {sc : ℝ} (hsc : 0 < sc)
    {e : ConeSwitch.Place 2 → ℝ}
    (hfix : (ConeWithStores.coneSys 2 (1 / 2) sc (famPatch hκ hl) (answer γ)).sendMap e = e)
    (hlt : e z00 < e z11) : e z00 < e z10 ∧ e z10 < e z11 := by
  have H := ConeWithStores.coneHyp (n := 2) hsc (p := 1 / 2) (by norm_num) (by norm_num) hκ hl hγ
  have he0 := (System.fixed_in_box H hfix).1
  obtain ⟨h0, h1, h2⟩ := flat2_fixed hκ hl sc hfix
  set I0 := sc * (e z00 + e z10) / 2 with hI0
  set I1 := sc * (e z10 + e z11) / 2 with hI1
  have hI0n : 0 ≤ I0 := by
    have a0 : 0 ≤ e z00 := he0 z00
    have a1 : 0 ≤ e z10 := he0 z10
    positivity
  have hI : I0 < I1 := by rw [hI0, hI1]; nlinarith
  set S0 := (famPatch hκ hl).sentBack I0
  set S1 := (famPatch hκ hl).sentBack I1
  have hS : S0 < S1 := fam_sentBack_strict hκ hl hI0n hI
  have hS0 : 0 ≤ S0 := (famPatch hκ hl).sentBack_nonneg _
  have hd : 0 < sc * 2 := by positivity
  have hA := ConeWithStores.answer_strictMonoOn (γ := γ) hγ
  constructor
  · rw [h0, h1]
    refine hA (div_nonneg hS0 hd.le) (div_nonneg (by linarith) hd.le) ?_
    exact div_lt_div_of_pos_right (by linarith) hd
  · rw [h1, h2]
    refine hA (div_nonneg (by linarith) hd.le) (div_nonneg (by linarith) hd.le) ?_
    exact div_lt_div_of_pos_right (by linarith) hd

/-- **Statement 7, two cells: a resting state that is not level has its three sendings strictly
ordered along the slice**, one way or the other. -/
theorem flat2_not_level (hκ : 0 < κ) (hl : 0 < lam) (hγ : 0 < γ) {sc : ℝ} (hsc : 0 < sc)
    {e : ConeSwitch.Place 2 → ℝ}
    (hfix : (ConeWithStores.coneSys 2 (1 / 2) sc (famPatch hκ hl) (answer γ)).sendMap e = e)
    (hnl : ¬ (e z10 = e z00 ∧ e z11 = e z00)) :
    (e z00 < e z10 ∧ e z10 < e z11) ∨ (e z11 < e z10 ∧ e z10 < e z00) := by
  rcases lt_trichotomy (e z00) (e z11) with h | h | h
  · exact Or.inl (flat2_ordered hκ hl hγ hsc hfix h)
  · exact absurd ⟨flat2_sym_level hκ hl sc hfix h, h.symm⟩ hnl
  · -- the reflection of the slice exchanges the two cells
    right
    -- argue directly: the same computation with the roles of the cells exchanged
    have H := ConeWithStores.coneHyp (n := 2) hsc (p := 1 / 2) (by norm_num) (by norm_num) hκ hl hγ
    have he0 := (System.fixed_in_box H hfix).1
    obtain ⟨h0, h1, h2⟩ := flat2_fixed hκ hl sc hfix
    set I0 := sc * (e z00 + e z10) / 2 with hI0
    set I1 := sc * (e z10 + e z11) / 2 with hI1
    have hI1n : 0 ≤ I1 := by
      have a0 : 0 ≤ e z11 := he0 z11
      have a1 : 0 ≤ e z10 := he0 z10
      positivity
    have hI : I1 < I0 := by rw [hI0, hI1]; nlinarith
    set S0 := (famPatch hκ hl).sentBack I0
    set S1 := (famPatch hκ hl).sentBack I1
    have hS : S1 < S0 := fam_sentBack_strict hκ hl hI1n hI
    have hS1 : 0 ≤ S1 := (famPatch hκ hl).sentBack_nonneg _
    have hd : 0 < sc * 2 := by positivity
    have hA := ConeWithStores.answer_strictMonoOn (γ := γ) hγ
    constructor
    · rw [h2, h1]
      refine hA (div_nonneg hS1 hd.le) (div_nonneg (by linarith) hd.le) ?_
      exact div_lt_div_of_pos_right (by linarith) hd
    · rw [h1, h0]
      refine hA (div_nonneg (by linarith) hd.le) (div_nonneg (by linarith) hd.le) ?_
      exact div_lt_div_of_pos_right (by linarith) hd

end

end ObeliskV1.StoresRoundTheAxis
