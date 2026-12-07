import ObeliskV6.Analysis.V1.CastGeometry
import ObeliskV6.Analysis.V1.InteriorStore
import ObeliskV6.Analysis.V1.MediumWalk

/-! **Carried into v6** from obelisk v1 (GitHub `obelisk-theory`), `theory/proofs/lean/Obelisk/ArrivalProfile.lean` at main `3a067ad6` (contained in obelisk-theory main `6eb1683`); Lean 4.34. Namespace `Obelisk` is renamed `ObeliskV1`; imports point here. Proofs unchanged except local fixes for Lean 4.36 and the Physlib Mathlib. Quotations of the owner inside comments are replaced by a marker; the words stay in the source repository. v1 has its own geometry; nothing here is stated on the primitives of `Obelisk/Primitives.lean`. Record labels (W-, TC-, R-, S-) are v1's. -/


/-!
# Where on the surface the cast lands, and the resting hardness that follows
# (ADDED candidate encoding, adopts nothing)

Agent-written (Claude Code subagent alpha-trion for the session e13cf057, 2026-11-12),
**tracker #167**. Brief and results: `records/runs/20261112-arrival-profile/brief.md`,
`records/runs/20261112-arrival-profile/RESULTS.md`. In the build root since 2026-11-13 (imported by
`Obelisk.lean` as a module the trunk uses, tracker #211; outside it before): `lake build` builds it,
as does `lake build ObeliskV1.ArrivalProfile`; axioms in
`check/ArrivalProfileAxioms.lean`. No existing module is changed.

**ADDED candidate encoding, adopts nothing.** Every definition below is an agent's encoding. The
cast geometry is C-041's (`Obelisk.CastGeometry`, `Obelisk.RightAngleLaw`), the two-heading walk is
C-042's (`Obelisk.MediumWalk`), the resting hardness `κI/(κI + λ)` is C-045 item 1's
(`Obelisk.InteriorStore.plainRest`). None of those is adopted, and nothing here adopts them.

Standing assumptions of the whole module, each an example chosen to isolate the geometry and not a
claim of the theory:

* one half-plane of one direction round the axis, coordinates `(r, h)` (distance from the axis,
  height); the surface is `r = 1 − h`; a surface point is named by its radius `ρ ∈ [0, 1]`, `ρ = 0`
  at A and `ρ = 1` at the rim;
* the places are those whose two arms both land (`region`; `law_iff_region` ties it to
  `RightAngleLaw.Law`), spread uniformly over the half-plane (area measure), each sending the same
  amount, taken as `1`. *Uniform sending is not a claim about expression.*
* "sharp casting": a share `p` of what a place sends lands at its down cast point (radius `r`), the
  rest at its across cast point (radius `1 − h`);
* "full smearing": what a place sends is spread evenly, per unit of radius, over its strip
  `[1 − h, r]`, of length `d = r + h − 1`. This medium is stipulated; it is *not* a member of C-042's
  walk family (see `RESULTS.md`).

Nothing here is read as, or measures, activation. No meaning is proposed for any held item or for
the 45° angle. No law is chosen. No definition is motivated by Canonicle or any other application.
-/

namespace ObeliskV1.ArrivalProfile

open ObeliskV1 ObeliskV1.RightAngleLaw ObeliskV1.InteriorStore ObeliskV1.MediumWalk
open MeasureTheory Real Set intervalIntegral Filter Topology

noncomputable section

/-! ## 0. The places whose two arms both land -/

/-- ADDED candidate encoding, adopts nothing. The places, in one half-plane, whose arm straight
down and arm straight across both land on the cone: `r ≤ 1`, `h ≤ 1`, `r + h ≥ 1` (on or outside
the cone). A triangle with corners `(1, 0)`, `(0, 1)`, `(1, 1)`; `r, h ≥ 0` follow. -/
def region : Set (ℝ × ℝ) := {q | q.1 ≤ 1 ∧ q.2 ≤ 1 ∧ 1 ≤ q.1 + q.2}

/-- **The places used are exactly C-041's.** A point satisfies `RightAngleLaw.Law` (both arms land)
iff its (radius, height) lies in `region`. -/
theorem law_iff_region (p : Point) : Law p ↔ (‖p.1‖, p.2) ∈ region := by
  unfold Law region
  rw [dropMeets_iff, acrossMeets_iff]
  simp only [mem_ofPred_eq]
  constructor
  · rintro ⟨⟨h1, h2⟩, -, h3, -⟩; exact ⟨h1, h3, by linarith⟩
  · rintro ⟨h1, h3, h4⟩; exact ⟨⟨h1, by linarith⟩, by linarith, h3, by linarith⟩

theorem measurableSet_region : MeasurableSet region :=
  (measurableSet_le measurable_fst measurable_const).inter
    ((measurableSet_le measurable_snd measurable_const).inter
      (measurableSet_le measurable_const (measurable_fst.add measurable_snd)))

/-! ## 1. Sharp casting: a straight line -/

/-- ADDED candidate encoding, adopts nothing. The places whose down cast point (radius `r`) lies in
a set `S` of surface radii. -/
def downSet (S : Set ℝ) : Set (ℝ × ℝ) := region ∩ Prod.fst ⁻¹' S

/-- ADDED candidate encoding, adopts nothing. The places whose across cast point (radius `1 − h`)
lies in `S`. -/
def acrossSet (S : Set ℝ) : Set (ℝ × ℝ) := region ∩ {q | 1 - q.2 ∈ S}

open Classical in
/-- The places at radius `x` whose down point is in `S`: heights `1 − x` to `1`, if `x ∈ S ∩ [0, 1]`. -/
theorem down_section (S : Set ℝ) (x : ℝ) :
    Prod.mk x ⁻¹' downSet S = if x ∈ S ∩ Icc 0 1 then Icc (1 - x) 1 else ∅ := by
  ext h
  simp only [downSet, region, mem_preimage, mem_inter_iff, mem_ofPred_eq]
  split_ifs with hx
  · simp only [mem_Icc]
    constructor
    · rintro ⟨⟨-, h2, h3⟩, -⟩; exact ⟨by linarith, h2⟩
    · rintro ⟨h1, h2⟩; exact ⟨⟨hx.2.2, h2, by linarith⟩, hx.1⟩
  · simp only [mem_empty_iff_false, iff_false, not_and]
    intro ⟨h1, h2, h3⟩ hS
    exact hx ⟨hS, by linarith, h1⟩

open Classical in
/-- The places at height `y` whose across point is in `S`: radii `1 − y` to `1`, if
`1 − y ∈ S ∩ [0, 1]`. -/
theorem across_section (S : Set ℝ) (y : ℝ) :
    (fun x => (x, y)) ⁻¹' acrossSet S =
      if 1 - y ∈ S ∩ Icc 0 1 then Icc (1 - y) 1 else ∅ := by
  ext r
  simp only [acrossSet, region, mem_preimage, mem_inter_iff, mem_ofPred_eq]
  split_ifs with hy
  · simp only [mem_Icc]
    constructor
    · rintro ⟨⟨h1, -, h3⟩, -⟩; exact ⟨by linarith, h1⟩
    · rintro ⟨h1, h2⟩; exact ⟨⟨h2, by linarith [hy.2.1], by linarith⟩, hy.1⟩
  · simp only [mem_empty_iff_false, iff_false, not_and]
    intro ⟨h1, h2, h3⟩ hS
    exact hy ⟨hS, by linarith, by linarith⟩

theorem measurableSet_downSet {S : Set ℝ} (hS : MeasurableSet S) : MeasurableSet (downSet S) :=
  measurableSet_region.inter (measurable_fst hS)

theorem measurableSet_acrossSet {S : Set ℝ} (hS : MeasurableSet S) :
    MeasurableSet (acrossSet S) :=
  measurableSet_region.inter ((measurable_const.sub measurable_snd) hS)

/-- **Down casts, per unit radius: `ρ`.** The area of places whose down point lies in any
measurable set `S` of radii is `∫_{S ∩ [0,1]} ρ dρ`: the down casts arrive with density `ρ`. -/
theorem volume_down {S : Set ℝ} (hS : MeasurableSet S) :
    volume (downSet S) = ∫⁻ ρ in S ∩ Icc 0 1, ENNReal.ofReal ρ := by
  rw [Measure.volume_eq_prod, Measure.prod_apply (measurableSet_downSet hS),
    ← lintegral_indicator (hS.inter measurableSet_Icc)]
  congr 1; ext x
  rw [down_section]
  split_ifs with hx
  · rw [indicator_of_mem hx, Real.volume_Icc]; congr 1; ring
  · rw [indicator_of_notMem hx, measure_empty]

/-- **Across casts, per unit radius: `1 − ρ`.** The area of places whose across point lies in `S` is
`∫_{S ∩ [0,1]} (1 − ρ) dρ`. -/
theorem volume_across {S : Set ℝ} (hS : MeasurableSet S) :
    volume (acrossSet S) = ∫⁻ ρ in S ∩ Icc 0 1, ENNReal.ofReal (1 - ρ) := by
  rw [Measure.volume_eq_prod, Measure.prod_apply_symm (measurableSet_acrossSet hS),
    ← lintegral_indicator (hS.inter measurableSet_Icc)]
  have key : ∀ y, volume ((fun x => (x, y)) ⁻¹' acrossSet S) =
      (S ∩ Icc 0 1).indicator (fun ρ => ENNReal.ofReal (1 - ρ)) (1 - y) := by
    intro y
    rw [across_section]
    split_ifs with hy
    · rw [indicator_of_mem hy, Real.volume_Icc]
    · rw [indicator_of_notMem hy, measure_empty]
  simp_rw [key]
  exact lintegral_sub_left_eq_self _ 1

/-- ADDED candidate encoding, adopts nothing. The sharp-casting arrival density per unit radius,
`p ρ + (1 − p)(1 − ρ)`. -/
def sharpDensity (p ρ : ℝ) : ℝ := p * ρ + (1 - p) * (1 - ρ)

/-- ADDED candidate encoding, adopts nothing. The amount arriving in a set `S` of surface radii
under sharp casting with share `p` down: `p` times the area of places whose down point is in `S`,
plus `1 − p` times the area of those whose across point is. -/
def sharpArrival (p : ℝ) (S : Set ℝ) : ENNReal :=
  ENNReal.ofReal p * volume (downSet S) + ENNReal.ofReal (1 - p) * volume (acrossSet S)

/-- **Statement 1 (sharp casting).** For `0 ≤ p ≤ 1` and every measurable `S`, the amount arriving
in `S` is `∫_{S ∩ [0,1]} (p ρ + (1 − p)(1 − ρ)) dρ`: the arrival per unit radius is the straight
line `p ρ + (1 − p)(1 − ρ)`. Continuous version (no lattice). -/
theorem sharp_arrival {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) {S : Set ℝ} (hS : MeasurableSet S) :
    sharpArrival p S = ∫⁻ ρ in S ∩ Icc 0 1, ENNReal.ofReal (sharpDensity p ρ) := by
  unfold sharpArrival
  rw [volume_down hS, volume_across hS, ← lintegral_const_mul _ (by fun_prop),
    ← lintegral_const_mul _ (by fun_prop), ← lintegral_add_left (by fun_prop)]
  refine setLIntegral_congr_fun (hS.inter measurableSet_Icc) (fun ρ hρ => ?_)
  obtain ⟨h0, h1⟩ := hρ.2
  unfold sharpDensity
  rw [← ENNReal.ofReal_mul hp0, ← ENNReal.ofReal_mul (by linarith),
    ← ENNReal.ofReal_add (by positivity) (mul_nonneg (by linarith) (by linarith))]

/-- **Statement 1, flat for an even split.** -/
theorem sharpDensity_even (ρ : ℝ) : sharpDensity (1 / 2) ρ = 1 / 2 := by
  unfold sharpDensity; ring

/-- **Statement 1, a straight line**: intercept `1 − p`, slope `2p − 1`. -/
theorem sharpDensity_affine (p ρ : ℝ) : sharpDensity p ρ = (1 - p) + (2 * p - 1) * ρ := by
  unfold sharpDensity; ring

/-! ## 2. Full smearing: the binary entropy function -/

/-- The inner integral: `∫_0^Y db / (a + b) = log (a + Y) − log a` for `a > 0`, `Y ≥ 0`. -/
theorem inner_log {a Y : ℝ} (ha : 0 < a) (hY : 0 ≤ Y) :
    ∫ b in (0:ℝ)..Y, 1 / (a + b) = log (a + Y) - log a := by
  have h1 : ∫ b in (0:ℝ)..Y, 1 / (a + b) = ∫ b in (0:ℝ)..Y, (b + a)⁻¹ := by
    congr 1; ext b; rw [one_div, add_comm]
  rw [h1, intervalIntegral.integral_comp_add_right (fun x => x⁻¹) a, zero_add,
    integral_inv_of_pos ha (by linarith), log_div (by linarith) ha.ne', add_comm]

/-- **The rectangle integral.** For `X, Y ≥ 0`, the iterated integral of `1/(a + b)` over
`a ∈ [0, X]`, `b ∈ [0, Y]` is `(X + Y) log (X + Y) − X log X − Y log Y` (with `0 log 0 = 0`). The
integrand is singular only at the corner `a = b = 0`; the inner integral at `a = 0` is a single
point of the outer integral and does not count. -/
theorem rect_integral {X Y : ℝ} (hX : 0 ≤ X) (hY : 0 ≤ Y) :
    ∫ a in (0:ℝ)..X, ∫ b in (0:ℝ)..Y, 1 / (a + b) =
      (X + Y) * log (X + Y) - X * log X - Y * log Y := by
  have hcongr : ∫ a in (0:ℝ)..X, ∫ b in (0:ℝ)..Y, 1 / (a + b) =
      ∫ a in (0:ℝ)..X, (log (a + Y) - log a) := by
    apply intervalIntegral.integral_congr_ae
    refine Filter.Eventually.of_forall (fun a ha => ?_)
    rw [Set.uIoc_of_le hX] at ha
    exact inner_log ha.1 hY
  rw [hcongr, intervalIntegral.integral_sub]
  · rw [intervalIntegral.integral_comp_add_right (fun x => log x) Y, integral_log, integral_log]
    simp
    ring
  · simpa using (intervalIntegrable_log' (a := Y) (b := X + Y)).comp_add_right Y
  · exact intervalIntegrable_log'

/-- Mathlib's `binEntropy ρ = ρ log ρ⁻¹ + (1 − ρ) log (1 − ρ)⁻¹` is `−ρ ln ρ − (1 − ρ) ln (1 − ρ)`. -/
theorem binEntropy_eq_neg (ρ : ℝ) :
    binEntropy ρ = -(ρ * log ρ) - (1 - ρ) * log (1 - ρ) := by
  unfold binEntropy; rw [log_inv, log_inv]; ring

/-- **Statement 2, in the brief's form.** For `0 ≤ ρ ≤ 1`,
`∫_0^{1−ρ} ∫_0^ρ db da / (a + b) = −ρ ln ρ − (1 − ρ) ln (1 − ρ)`, the binary entropy function. -/
theorem smear_rect {ρ : ℝ} (h0 : 0 ≤ ρ) (h1 : ρ ≤ 1) :
    ∫ a in (0:ℝ)..(1 - ρ), ∫ b in (0:ℝ)..ρ, 1 / (a + b) = binEntropy ρ := by
  rw [rect_integral (by linarith) h0, binEntropy_eq_neg]
  simp; ring

/-- Each place's smeared density `1/d` on its strip `[1 − h, r]` carries exactly what it sends. -/
theorem smear_kernel_mass {r h : ℝ} (hd : 0 < r + h - 1) :
    ∫ _ in (1 - h)..r, 1 / (r + h - 1) = 1 := by
  rw [intervalIntegral.integral_const, smul_eq_mul]
  field_simp; ring

/-- ADDED candidate encoding, adopts nothing. The arrival per unit radius at `ρ` under full
smearing, summed over the places that light `ρ`: by C-041 item 4 (`CastGeometry.mem_strip_and_law_iff`)
those are the rectangle `ρ ≤ r ≤ 1`, `1 − ρ ≤ h ≤ 1`, and each contributes its density
`1/(r + h − 1)` (`smear_kernel_mass`). -/
def smearArrival (ρ : ℝ) : ℝ := ∫ r in ρ..1, ∫ h in (1 - ρ)..1, 1 / (r + h - 1)

/-- **Statement 2.** For `0 ≤ ρ ≤ 1` the full-smearing arrival is the binary entropy function. -/
theorem smearArrival_eq {ρ : ℝ} (h0 : 0 ≤ ρ) (h1 : ρ ≤ 1) : smearArrival ρ = binEntropy ρ := by
  rw [← smear_rect h0 h1]
  unfold smearArrival
  have : ∀ r : ℝ, ∫ h in (1 - ρ)..1, 1 / (r + h - 1) = ∫ b in (0:ℝ)..ρ, 1 / ((r - ρ) + b) := by
    intro r
    have := intervalIntegral.integral_comp_add_right (fun h => 1 / (r + h - 1)) (1 - ρ)
      (a := 0) (b := ρ)
    simp only [zero_add, show ρ + (1 - ρ) = 1 by ring] at this
    rw [← this]; congr 1; ext b; congr 1; ring
  simp_rw [this]
  have := intervalIntegral.integral_comp_add_right
    (fun r => ∫ b in (0:ℝ)..ρ, 1 / ((r - ρ) + b)) ρ (a := 0) (b := 1 - ρ)
  simp only [zero_add, show 1 - ρ + ρ = 1 by ring, add_sub_cancel_right] at this
  rw [← this]

/-- **Statement 2, zero at A and at the rim.** -/
theorem smear_ends : smearArrival 0 = 0 ∧ smearArrival 1 = 0 := by
  rw [smearArrival_eq le_rfl zero_le_one, smearArrival_eq zero_le_one le_rfl]
  simp

/-- **Statement 2, symmetric under `ρ ↦ 1 − ρ`.** -/
theorem smear_symm {ρ : ℝ} (h0 : 0 ≤ ρ) (h1 : ρ ≤ 1) : smearArrival (1 - ρ) = smearArrival ρ := by
  rw [smearArrival_eq (by linarith) (by linarith), smearArrival_eq h0 h1, binEntropy_one_sub]

/-- **Statement 2, strictly concave on `[0, 1]`.** -/
theorem smear_strictConcave : StrictConcaveOn ℝ (Icc 0 1) smearArrival :=
  strictConcave_binEntropy.congr (fun _ hρ => (smearArrival_eq hρ.1 hρ.2).symm)

/-- **Statement 2, greatest exactly at mid-height, with value `ln 2`.** -/
theorem smear_max {ρ : ℝ} (h0 : 0 ≤ ρ) (h1 : ρ ≤ 1) :
    smearArrival ρ ≤ log 2 ∧ (smearArrival ρ = log 2 ↔ ρ = 1 / 2) := by
  rw [smearArrival_eq h0 h1, show (1 / 2 : ℝ) = 2⁻¹ by norm_num]
  exact ⟨binEntropy_le_log_two, binEntropy_eq_log_two⟩

theorem smear_mid : smearArrival (1 / 2) = log 2 := by
  rw [smearArrival_eq (by norm_num) (by norm_num), show (1 / 2 : ℝ) = 2⁻¹ by norm_num,
    binEntropy_two_inv]

/-- Strictly positive strictly between A and the rim. -/
theorem smear_pos {ρ : ℝ} (h0 : 0 < ρ) (h1 : ρ < 1) : 0 < smearArrival ρ := by
  rw [smearArrival_eq h0.le h1.le]; exact binEntropy_pos h0 h1

/-! ## 3. The contrast at A and at the rim -/

/-- **Statement 3, sharp casting at the two ends.** At A (`ρ = 0`) the arrival per unit radius is
`1 − p`; at the rim (`ρ = 1`) it is `p`. -/
theorem sharpDensity_ends (p : ℝ) : sharpDensity p 0 = 1 - p ∧ sharpDensity p 1 = p := by
  unfold sharpDensity; constructor <;> ring

/-- **Statement 3, the contrast as stated.** Sharp casting vanishes at A only if `p = 1` and at the
rim only if `p = 0`, so never at both; full smearing vanishes at both. -/
theorem contrast (p : ℝ) :
    (sharpDensity p 0 = 0 ↔ p = 1) ∧ (sharpDensity p 1 = 0 ↔ p = 0) ∧
      ¬ (sharpDensity p 0 = 0 ∧ sharpDensity p 1 = 0) ∧
      smearArrival 0 = 0 ∧ smearArrival 1 = 0 := by
  obtain ⟨e0, e1⟩ := sharpDensity_ends p
  refine ⟨by rw [e0]; constructor <;> intro h <;> linarith, by rw [e1], ?_, smear_ends⟩
  rintro ⟨h0, h1⟩; rw [e0] at h0; rw [e1] at h1; linarith

/-! ### The two-heading walk (C-042) on a lattice: the end sites

Places on the lattice `(i, j)`, `0 ≤ i, j ≤ n` (radius `i/n`, height `j/n`), strictly outside the
cone (`i + j ≥ n + 1`), each at departure `d = i + j − n` steps, each sending one walk of C-042
(`MediumWalk.walk a pD pX (d − 1)`, landing index `k` = number of down steps, `k = 0` the across
point at radius index `n − j`). Surface site `s` (radius `s/n`) receives index `k = s − (n − j)`. -/

/-- ADDED candidate encoding, adopts nothing. What surface site `s` receives on the lattice. -/
def latticeArrival (n : ℕ) (a pD pX : ℝ) (s : ℕ) : ℝ :=
  ∑ i ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (n + 1),
    if n + 1 ≤ i + j ∧ n ≤ s + j then tot (walk a pD pX (i + j - n - 1)) (s + j - n) else 0

theorem tot_walk_zero (a pD pX : ℝ) (t : ℕ) : tot (walk a pD pX t) 0 = pX * (1 - a) ^ t := by
  unfold tot; rw [(walk_ends_zero a pD pX t).1, (cast_points a pD pX t).2]; ring

theorem tot_walk_end (a pD pX : ℝ) (t : ℕ) :
    tot (walk a pD pX t) (t + 1) = pD * (1 - a) ^ t := by
  unfold tot; rw [(walk_ends_zero a pD pX t).2, (cast_points a pD pX t).1]; ring

/-- **At A, exactly.** Site `0` receives only the all-across walks of the top row:
`pX Σ_{i<n} (1 − a)^i`. -/
theorem latticeArrival_A (n : ℕ) (a pD pX : ℝ) :
    latticeArrival n a pD pX 0 = pX * ∑ i ∈ Finset.range n, (1 - a) ^ i := by
  unfold latticeArrival
  have inner : ∀ i ∈ Finset.range (n + 1), (∑ j ∈ Finset.range (n + 1),
      (if n + 1 ≤ i + j ∧ n ≤ 0 + j then tot (walk a pD pX (i + j - n - 1)) (0 + j - n) else 0)) =
      if 1 ≤ i then pX * (1 - a) ^ (i - 1) else 0 := by
    intro i _
    rw [Finset.sum_eq_single n]
    · split_ifs with h1 h2 h2
      · rw [show i + n - n - 1 = i - 1 by omega, show 0 + n - n = 0 by omega, tot_walk_zero]
      · omega
      · omega
      · rfl
    · intro j hj hjn
      rw [Finset.mem_range] at hj
      split_ifs with h1
      · omega
      · rfl
    · intro h; exact absurd (Finset.mem_range.2 (by omega)) h
  rw [Finset.sum_congr rfl inner, Finset.sum_range_succ', Finset.mul_sum]
  simp

/-- **At the rim, exactly.** Site `n` receives only the all-down walks of the outer column:
`pD Σ_{j<n} (1 − a)^j`. -/
theorem latticeArrival_rim (n : ℕ) (a pD pX : ℝ) :
    latticeArrival n a pD pX n = pD * ∑ j ∈ Finset.range n, (1 - a) ^ j := by
  unfold latticeArrival
  rw [Finset.sum_eq_single n]
  · have inner : ∀ j ∈ Finset.range (n + 1), (if n + 1 ≤ n + j ∧ n ≤ n + j then
        tot (walk a pD pX (n + j - n - 1)) (n + j - n) else 0) =
        if 1 ≤ j then pD * (1 - a) ^ (j - 1) else 0 := by
      intro j _
      split_ifs with h1 h2 h2
      · rw [show n + j - n - 1 = j - 1 by omega, show n + j - n = j - 1 + 1 by omega,
          tot_walk_end]
      · omega
      · omega
      · rfl
    rw [Finset.sum_congr rfl inner, Finset.sum_range_succ', Finset.mul_sum]
    simp
  · intro i hi hin
    rw [Finset.mem_range] at hi
    refine Finset.sum_eq_zero (fun j _ => ?_)
    split_ifs with h
    · have e := walk_support a pD pX (i + j - n - 1) j (by omega)
      rw [show n + j - n = j by omega]
      simp [tot, e]
    · rfl
  · intro h; exact absurd (Finset.mem_range.2 (by omega)) h

theorem geom_le_inv {a : ℝ} (ha0 : 0 < a) (ha1 : a ≤ 1) (n : ℕ) :
    ∑ i ∈ Finset.range n, (1 - a) ^ i ≤ 1 / a := by
  have hx : (1 - a) ≠ 1 := by linarith
  have hp : 0 ≤ (1 - a) ^ n := pow_nonneg (by linarith) n
  rw [geom_sum_eq hx, show (1 - a) - 1 = -a by ring, div_neg, ← neg_div, neg_sub]
  exact div_le_div_of_nonneg_right (by linarith) ha0.le

/-- **Statement 3, the walk, at A.** With any switching chance `0 < a ≤ 1`, what reaches A stays
below `pX / a` however fine the lattice: it does not grow with `n`. -/
theorem latticeArrival_A_bounded {a : ℝ} (ha0 : 0 < a) (ha1 : a ≤ 1) {pX : ℝ} (hX : 0 ≤ pX)
    (n : ℕ) (pD : ℝ) : latticeArrival n a pD pX 0 ≤ pX / a := by
  rw [latticeArrival_A, div_eq_mul_one_div]
  exact mul_le_mul_of_nonneg_left (geom_le_inv ha0 ha1 n) hX

/-- **Statement 3, the walk, at the rim.** The same bound, `pD / a`. -/
theorem latticeArrival_rim_bounded {a : ℝ} (ha0 : 0 < a) (ha1 : a ≤ 1) {pD : ℝ} (hD : 0 ≤ pD)
    (n : ℕ) (pX : ℝ) : latticeArrival n a pD pX n ≤ pD / a := by
  rw [latticeArrival_rim, div_eq_mul_one_div]
  exact mul_le_mul_of_nonneg_left (geom_le_inv ha0 ha1 n) hD

/-- **Without switching (`a = 0`, sharp casting) A receives `pX n`**, growing with the lattice. -/
theorem latticeArrival_A_sharp (n : ℕ) (pD pX : ℝ) : latticeArrival n 0 pD pX 0 = pX * n := by
  rw [latticeArrival_A]; simp

theorem latticeArrival_rim_sharp (n : ℕ) (pD pX : ℝ) : latticeArrival n 0 pD pX n = pD * n := by
  rw [latticeArrival_rim]; simp

/-! ## 4. Totals agree -/

theorem downSet_univ : downSet univ = region := by simp [downSet]

theorem acrossSet_univ : acrossSet univ = region := by
  ext q; simp [acrossSet]

/-- **Statement 4, sharp, without computing.** For any split, the total arriving over the whole
surface is the area of the places: the split only says where. -/
theorem sharp_total_eq_region {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    sharpArrival p univ = volume region := by
  unfold sharpArrival
  rw [downSet_univ, acrossSet_univ, ← add_mul, ← ENNReal.ofReal_add hp0 (by linarith)]
  simp

theorem lintegral_Icc_ofReal {f : ℝ → ℝ} (hf : Continuous f) (hnn : ∀ x ∈ Icc (0:ℝ) 1, 0 ≤ f x) :
    ∫⁻ x in Icc (0:ℝ) 1, ENNReal.ofReal (f x) = ENNReal.ofReal (∫ x in (0:ℝ)..1, f x) := by
  rw [intervalIntegral.integral_of_le zero_le_one, ← integral_Icc_eq_integral_Ioc,
    ofReal_integral_eq_lintegral_ofReal]
  · exact hf.integrableOn_Icc
  · exact (ae_restrict_iff' measurableSet_Icc).2 (Filter.Eventually.of_forall hnn)

/-- **The places have area `1/2`.** -/
theorem volume_region : volume region = ENNReal.ofReal (1 / 2) := by
  rw [← downSet_univ, volume_down MeasurableSet.univ, univ_inter,
    lintegral_Icc_ofReal (f := fun x => x) continuous_id (fun x hx => hx.1)]
  simp [integral_id]

theorem sharp_total {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    sharpArrival p univ = ENNReal.ofReal (1 / 2) := by
  rw [sharp_total_eq_region hp0 hp1, volume_region]

/-- **Statement 4, the straight line integrates to `1/2` for every `p`.** -/
theorem integral_sharpDensity (p : ℝ) : ∫ ρ in (0:ℝ)..1, sharpDensity p ρ = 1 / 2 := by
  simp_rw [sharpDensity_affine]
  rw [intervalIntegral.integral_add (by simp) (by
    exact (continuous_const.mul continuous_id).intervalIntegrable 0 1),
    intervalIntegral.integral_const, intervalIntegral.integral_const_mul, integral_id]
  simp; ring

/-- `∫_0^1 x ln x dx = −1/4`. -/
theorem integral_mul_log_01 : ∫ x in (0:ℝ)..1, x * log x = -1 / 4 := by
  have hcont : ContinuousOn (fun x : ℝ => x / 2 * (x * log x) - x ^ 2 / 4) (Icc 0 1) := by
    have := Real.continuous_mul_log
    fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one hcont]
  · simp; norm_num
  · intro x hx
    have hx0 : x ≠ 0 := hx.1.ne'
    have h1 : HasDerivAt (fun x : ℝ => x / 2 * (x * log x))
        (1 / 2 * (x * log x) + x / 2 * (log x + 1)) x := by
      exact (((hasDerivAt_id' x).div_const 2).mul (hasDerivAt_mul_log hx0)).congr_deriv
        (by ring)
    have h2 : HasDerivAt (fun x : ℝ => x ^ 2 / 4) (2 * x / 4) x := by
      simpa using (hasDerivAt_pow 2 x).div_const 4
    refine (h1.sub h2).congr_deriv ?_
    ring
  · exact (Real.continuous_mul_log.intervalIntegrable 0 1)

/-- **Statement 4, the entropy profile integrates to `1/2`.** -/
theorem integral_binEntropy : ∫ ρ in (0:ℝ)..1, binEntropy ρ = 1 / 2 := by
  simp_rw [binEntropy_eq_neg]
  have hc : Continuous (fun x : ℝ => x * log x) := Real.continuous_mul_log
  have hc' : Continuous (fun x : ℝ => (1 - x) * log (1 - x)) :=
    hc.comp (continuous_const.sub continuous_id)
  rw [intervalIntegral.integral_sub (f := fun x => -(x * log x))
    (g := fun x => (1 - x) * log (1 - x)) (hc.neg.intervalIntegrable 0 1)
    (hc'.intervalIntegrable 0 1), intervalIntegral.integral_neg, integral_mul_log_01]
  have := intervalIntegral.integral_comp_sub_left (fun x : ℝ => x * log x) (1 : ℝ) (a := 0) (b := 1)
  simp only [sub_zero, sub_self] at this
  rw [this, integral_mul_log_01]
  norm_num

theorem integral_smearArrival : ∫ ρ in (0:ℝ)..1, smearArrival ρ = 1 / 2 := by
  rw [← integral_binEntropy]
  refine intervalIntegral.integral_congr (fun ρ hρ => ?_)
  rw [Set.uIcc_of_le zero_le_one] at hρ
  exact smearArrival_eq hρ.1 hρ.2

/-! ## 5. What the surface does with it: C-045 item 1's resting hardness along the surface -/

theorem plainRest_zero (κ lam : ℝ) : plainRest κ 0 lam = 0 := by simp [plainRest]

/-- The amount per place can be absorbed into the uptake constant. -/
theorem plainRest_scale (κ c I lam : ℝ) : plainRest κ (c * I) lam = plainRest (κ * c) I lam := by
  unfold plainRest; ring_nf

/-- The resting hardness `κI/(κI + λ)` is strictly increasing in the light `I ≥ 0`. -/
theorem plainRest_strictMonoOn {κ lam : ℝ} (hκ : 0 < κ) (hl : 0 < lam) :
    StrictMonoOn (fun I => plainRest κ I lam) (Ici 0) := by
  intro I hI J hJ hIJ
  simp only [mem_Ici] at hI hJ
  unfold plainRest
  have h1 : 0 < κ * I + lam := by positivity
  have h2 : 0 < κ * J + lam := by positivity
  rw [div_lt_div_iff₀ h1 h2]
  nlinarith [mul_lt_mul_of_pos_left hIJ (mul_pos hκ hl)]

/-- ... and concave in `I ≥ 0`. -/
theorem plainRest_concaveOn {κ lam : ℝ} (hκ : 0 < κ) (hl : 0 < lam) :
    ConcaveOn ℝ (Ici 0) (fun I => plainRest κ I lam) := by
  refine ⟨convex_Ici 0, fun x hx y hy a b ha hb hab => ?_⟩
  simp only [mem_Ici] at hx hy
  simp only [smul_eq_mul, plainRest]
  have hu : 0 < κ * x + lam := by positivity
  have hv : 0 < κ * y + lam := by positivity
  have hw : 0 < κ * (a * x + b * y) + lam := by positivity
  rw [mul_div_assoc', mul_div_assoc', div_add_div _ _ hu.ne' hv.ne',
    div_le_div_iff₀ (mul_pos hu hv) hw]
  have hb' : b = 1 - a := by linarith
  subst hb'
  nlinarith [mul_nonneg (mul_nonneg (mul_nonneg ha hb) (sq_nonneg (κ * x - κ * y))) hl.le]

/-- ADDED candidate encoding, adopts nothing. The resting hardness along the surface when the
steady light at radius `ρ` is `f ρ` (the amount per place is absorbed into `κ`,
`plainRest_scale`). -/
def restAlong (κ lam : ℝ) (f : ℝ → ℝ) (ρ : ℝ) : ℝ := plainRest κ (f ρ) lam

/-- **Statement 5, full smearing: soft at A and at the rim.** -/
theorem restSmear_ends (κ lam : ℝ) :
    restAlong κ lam smearArrival 0 = 0 ∧ restAlong κ lam smearArrival 1 = 0 := by
  unfold restAlong; rw [smear_ends.1, smear_ends.2]; simp [plainRest_zero]

theorem restSmear_symm (κ lam : ℝ) {ρ : ℝ} (h0 : 0 ≤ ρ) (h1 : ρ ≤ 1) :
    restAlong κ lam smearArrival (1 - ρ) = restAlong κ lam smearArrival ρ := by
  unfold restAlong; rw [smear_symm h0 h1]

/-- **Statement 5, full smearing: hardest exactly at mid-height.** -/
theorem restSmear_lt_mid {κ lam : ℝ} (hκ : 0 < κ) (hl : 0 < lam) {ρ : ℝ} (h0 : 0 ≤ ρ) (h1 : ρ ≤ 1)
    (hne : ρ ≠ 1 / 2) : restAlong κ lam smearArrival ρ < restAlong κ lam smearArrival (1 / 2) := by
  unfold restAlong
  rw [smear_mid, smearArrival_eq h0 h1]
  have hh : (1 / 2 : ℝ) = 2⁻¹ := by norm_num
  refine plainRest_strictMonoOn hκ hl (binEntropy_nonneg h0 h1) (log_nonneg (by norm_num)) ?_
  exact binEntropy_lt_log_two.2 (by rw [← hh]; exact hne)

theorem restSmear_pos {κ lam : ℝ} (hκ : 0 < κ) (hl : 0 < lam) {ρ : ℝ} (h0 : 0 < ρ) (h1 : ρ < 1) :
    0 < restAlong κ lam smearArrival ρ := by
  have := plainRest_strictMonoOn hκ hl (le_refl (0:ℝ)) (smear_pos h0 h1).le (smear_pos h0 h1)
  simpa [plainRest_zero, restAlong] using this

/-- **Statement 5, full smearing: the hardness profile is strictly concave** (a concave increasing
image of a strictly concave profile). -/
theorem restSmear_strictConcave {κ lam : ℝ} (hκ : 0 < κ) (hl : 0 < lam) :
    StrictConcaveOn ℝ (Icc 0 1) (restAlong κ lam smearArrival) := by
  have himg : binEntropy '' Icc 0 1 ⊆ Ici 0 := by
    rintro _ ⟨ρ, hρ, rfl⟩; exact binEntropy_nonneg hρ.1 hρ.2
  have hg := (plainRest_concaveOn (lam := lam) hκ hl).subset himg
    (isPreconnected_iff_ordConnected.1
      (isPreconnected_Icc.image _ binEntropy_continuous.continuousOn)).convex
  have := hg.comp_strictConcaveOn strictConcave_binEntropy
    ((plainRest_strictMonoOn hκ hl).mono himg)
  refine this.congr (fun ρ hρ => ?_)
  simp only [Function.comp, restAlong, smearArrival_eq hρ.1 hρ.2]

/-- **Statement 5, sharp casting with an even split: the same hardness at every height.** -/
theorem restSharp_even (κ lam ρ : ℝ) :
    restAlong κ lam (sharpDensity (1 / 2)) ρ = plainRest κ (1 / 2) lam := by
  unfold restAlong; rw [sharpDensity_even]

/-- Sharp casting with more sent down than across: hardness strictly increases toward the rim. -/
theorem restSharp_strictMono {κ lam p : ℝ} (hκ : 0 < κ) (hl : 0 < lam) (hp1 : p ≤ 1)
    (hp : 1 / 2 < p) : StrictMonoOn (restAlong κ lam (sharpDensity p)) (Icc 0 1) := by
  intro x hx y hy hxy
  refine plainRest_strictMonoOn hκ hl ?_ ?_ ?_
  · show 0 ≤ p * x + (1 - p) * (1 - x); nlinarith [hx.1, hx.2]
  · show 0 ≤ p * y + (1 - p) * (1 - y); nlinarith [hy.1, hy.2]
  · show p * x + (1 - p) * (1 - x) < p * y + (1 - p) * (1 - y); nlinarith

/-! ## 6. Round the axis: places uniform in volume -/

/-- **Statement 6, down casts round the axis.** With places uniform in volume (weight `r` per unit
angle), the down casts arriving in `S` total `∫_{S ∩ [0,1]} ρ² dρ` per unit angle. -/
theorem lintegral_section_down {S : Set ℝ} (hS : MeasurableSet S) :
    ∫⁻ q in downSet S, ENNReal.ofReal q.1 = ∫⁻ ρ in S ∩ Icc 0 1, ENNReal.ofReal (ρ * ρ) := by
  rw [← lintegral_indicator (measurableSet_downSet hS), Measure.volume_eq_prod,
    lintegral_prod _ ((measurable_fst.ennreal_ofReal).indicator
      (measurableSet_downSet hS)).aemeasurable,
    ← lintegral_indicator (hS.inter measurableSet_Icc)]
  congr 1; ext x
  have : (fun y => (downSet S).indicator (fun q : ℝ × ℝ => ENNReal.ofReal q.1) (x, y)) =
      (Prod.mk x ⁻¹' downSet S).indicator (fun _ => ENNReal.ofReal x) := by
    ext y; rfl
  rw [this, lintegral_indicator_const (measurable_prodMk_left (measurableSet_downSet hS)),
    down_section]
  split_ifs with hx
  · rw [indicator_of_mem hx, Real.volume_Icc, ← ENNReal.ofReal_mul hx.2.1]; congr 1; ring
  · rw [indicator_of_notMem hx, measure_empty, mul_zero]

theorem lintegral_Icc_id {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    ∫⁻ x in Icc a b, ENNReal.ofReal x = ENNReal.ofReal ((b ^ 2 - a ^ 2) / 2) := by
  rw [← ofReal_integral_eq_lintegral_ofReal, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le hab, integral_id]
  · exact continuous_id.integrableOn_Icc
  · exact (ae_restrict_iff' measurableSet_Icc).2
      (Eventually.of_forall (fun x hx => le_trans ha hx.1))

/-- **Statement 6, across casts round the axis.** With the same weight, the across casts arriving
in `S` total `∫_{S ∩ [0,1]} (1 − ρ²)/2 dρ` per unit angle: the places at height `1 − ρ` spread out
to radius `1` all send to the one ring at radius `ρ`. -/
theorem lintegral_section_across {S : Set ℝ} (hS : MeasurableSet S) :
    ∫⁻ q in acrossSet S, ENNReal.ofReal q.1 =
      ∫⁻ ρ in S ∩ Icc 0 1, ENNReal.ofReal ((1 - ρ ^ 2) / 2) := by
  rw [← lintegral_indicator (measurableSet_acrossSet hS), Measure.volume_eq_prod,
    lintegral_prod_symm _ ((measurable_fst.ennreal_ofReal).indicator
      (measurableSet_acrossSet hS)).aemeasurable,
    ← lintegral_indicator (hS.inter measurableSet_Icc)]
  have key : ∀ y, ∫⁻ x, (acrossSet S).indicator (fun q : ℝ × ℝ => ENNReal.ofReal q.1) (x, y) =
      (S ∩ Icc 0 1).indicator (fun ρ => ENNReal.ofReal ((1 - ρ ^ 2) / 2)) (1 - y) := by
    intro y
    have : (fun x => (acrossSet S).indicator (fun q : ℝ × ℝ => ENNReal.ofReal q.1) (x, y)) =
        ((fun x => (x, y)) ⁻¹' acrossSet S).indicator (fun x => ENNReal.ofReal x) := by
      ext x; rfl
    rw [this, lintegral_indicator (measurable_prodMk_right (measurableSet_acrossSet hS)),
      across_section]
    split_ifs with hy
    · rw [indicator_of_mem hy, lintegral_Icc_id hy.2.1 hy.2.2]; congr 1; ring
    · rw [indicator_of_notMem hy, Measure.restrict_empty, lintegral_zero_measure]
  simp_rw [key]
  exact lintegral_sub_left_eq_self _ 1

/-- ADDED candidate encoding, adopts nothing. Per unit angle round the axis and per unit of
radius, the ring of surface at radius `ρ` has area `√2 ρ` (slant `√2` per unit radius). -/
def ringArea (ρ : ℝ) : ℝ := √2 * ρ

/-- **Statement 6, the down factor cancels.** Per unit area of surface the down casts arrive at
`p ρ / √2`: the half-plane line's down part, up to the constant `1/√2`. -/
theorem down_perArea {ρ : ℝ} (hρ : 0 < ρ) (p : ℝ) : p * (ρ * ρ) / ringArea ρ = p * ρ / √2 := by
  unfold ringArea
  have : (0:ℝ) < √2 := by positivity
  field_simp

/-- **Statement 6, the across part does not cancel.** Per unit area, the across casts grow
without bound toward A whenever `p < 1`. -/
theorem across_perArea_unbounded {p : ℝ} (hp : p < 1) :
    Tendsto (fun ρ => (1 - p) * ((1 - ρ ^ 2) / 2) / ringArea ρ) (𝓝[>] 0) atTop := by
  have h2 : (0:ℝ) < √2 := by positivity
  have hf : Tendsto (fun ρ : ℝ => (1 - p) * ((1 - ρ ^ 2) / 2) / √2) (𝓝[>] 0)
      (𝓝 ((1 - p) * ((1 - 0 ^ 2) / 2) / √2)) := by
    apply tendsto_nhdsWithin_of_tendsto_nhds
    exact ((continuous_const.mul ((continuous_const.sub (continuous_pow 2)).div_const 2)).div_const
      _).tendsto 0
  have hC : 0 < (1 - p) * ((1 - 0 ^ 2) / 2) / √2 := by
    have : 0 < 1 - p := by linarith
    positivity
  have := hf.pos_mul_atTop hC tendsto_inv_nhdsGT_zero
  refine this.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ρ hρ
  simp only [ringArea]
  have : (ρ:ℝ) ≠ 0 := (mem_Ioi.1 hρ).ne'
  field_simp

/-- An antiderivative of `x ln x` (a tool only). -/
def antiF (x : ℝ) : ℝ := x / 2 * (x * log x) - x ^ 2 / 4

theorem integral_mul_log {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    ∫ x in a..b, x * log x = antiF b - antiF a := by
  have hcont : ContinuousOn antiF (Icc a b) := by
    have := Real.continuous_mul_log
    unfold antiF; fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab hcont]
  · intro x hx
    have hx0 : x ≠ 0 := (lt_of_le_of_lt ha hx.1).ne'
    have h1 : HasDerivAt (fun x : ℝ => x / 2 * (x * log x))
        (1 / 2 * (x * log x) + x / 2 * (log x + 1)) x := by
      exact (((hasDerivAt_id' x).div_const 2).mul (hasDerivAt_mul_log hx0)).congr_deriv
        (by ring)
    have h2 : HasDerivAt (fun x : ℝ => x ^ 2 / 4) (2 * x / 4) x := by
      simpa using (hasDerivAt_pow 2 x).div_const 4
    exact (h1.sub h2).congr_deriv (by ring)
  · exact (Real.continuous_mul_log.intervalIntegrable a b)

/-- ADDED candidate encoding, adopts nothing. Full smearing with places uniform in volume: the
arrival per unit angle and per unit radius at `ρ` (weight `r` on the receiving rectangle). -/
def smearArrival3 (ρ : ℝ) : ℝ := ∫ r in ρ..1, ∫ h in (1 - ρ)..1, r / (r + h - 1)

/-- The closed form `−(ρ²/2) ln ρ − ((1 − ρ²)/2) ln (1 − ρ) + ρ(1 − ρ)/2`. -/
def smear3Closed (ρ : ℝ) : ℝ :=
  -(ρ ^ 2 / 2 * log ρ) - (1 - ρ ^ 2) / 2 * log (1 - ρ) + ρ * (1 - ρ) / 2

theorem rect_integral_weighted {X Y : ℝ} (hX : 0 ≤ X) (hY : 0 ≤ Y) :
    ∫ a in (0:ℝ)..X, ∫ b in (0:ℝ)..Y, (a + Y) / (a + b) =
      (antiF (X + Y) - antiF Y) - ((antiF X - antiF 0) + Y * (X * log X - X)) := by
  have hcongr : ∫ a in (0:ℝ)..X, ∫ b in (0:ℝ)..Y, (a + Y) / (a + b) =
      ∫ a in (0:ℝ)..X, ((a + Y) * log (a + Y) - ((a * log a) + Y * log a)) := by
    apply intervalIntegral.integral_congr_ae
    refine Eventually.of_forall (fun a ha => ?_)
    rw [Set.uIoc_of_le hX] at ha
    have : ∫ b in (0:ℝ)..Y, (a + Y) / (a + b) = (a + Y) * ∫ b in (0:ℝ)..Y, 1 / (a + b) := by
      rw [← intervalIntegral.integral_const_mul]; congr 1; ext b; ring
    rw [this, inner_log ha.1 hY]; ring
  have hc : Continuous (fun x : ℝ => x * log x) := Real.continuous_mul_log
  rw [hcongr, intervalIntegral.integral_sub, intervalIntegral.integral_add,
    intervalIntegral.integral_const_mul, integral_log]
  · rw [intervalIntegral.integral_comp_add_right (fun x => x * log x) Y, zero_add,
      integral_mul_log hY (by linarith), integral_mul_log le_rfl hX]
    simp
  · exact hc.intervalIntegrable 0 X
  · exact (intervalIntegrable_log').const_mul Y
  · exact (hc.comp (continuous_id.add continuous_const)).intervalIntegrable 0 X
  · exact (hc.intervalIntegrable 0 X).add ((intervalIntegrable_log').const_mul Y)

/-- **Statement 6, smearing round the axis, closed form.** -/
theorem smearArrival3_eq {ρ : ℝ} (h0 : 0 ≤ ρ) (h1 : ρ ≤ 1) :
    smearArrival3 ρ = smear3Closed ρ := by
  have hr : smearArrival3 ρ = ∫ a in (0:ℝ)..(1 - ρ), ∫ b in (0:ℝ)..ρ, (a + ρ) / (a + b) := by
    unfold smearArrival3
    have : ∀ r : ℝ, ∫ h in (1 - ρ)..1, r / (r + h - 1) = ∫ b in (0:ℝ)..ρ, r / ((r - ρ) + b) := by
      intro r
      have := intervalIntegral.integral_comp_add_right (fun h => r / (r + h - 1)) (1 - ρ)
        (a := 0) (b := ρ)
      simp only [zero_add, show ρ + (1 - ρ) = 1 by ring] at this
      rw [← this]; congr 1; ext b; congr 1; ring
    simp_rw [this]
    have := intervalIntegral.integral_comp_add_right
      (fun r => ∫ b in (0:ℝ)..ρ, r / ((r - ρ) + b)) ρ (a := 0) (b := 1 - ρ)
    simp only [zero_add, show 1 - ρ + ρ = 1 by ring, add_sub_cancel_right] at this
    rw [← this]
  rw [hr, rect_integral_weighted (by linarith) h0, show 1 - ρ + ρ = 1 by ring]
  unfold antiF smear3Closed
  simp
  ring

theorem tendsto_log_one_sub_div : Tendsto (fun t : ℝ => log (1 - t) / t) (𝓝[>] 0) (𝓝 (-1)) := by
  have hd : HasDerivAt (fun x : ℝ => log (1 - x)) (-1) 0 := by
    have := ((hasDerivAt_id (0:ℝ)).const_sub 1).log (by norm_num)
    simpa using this
  have := hasDerivAt_iff_tendsto_slope_zero.1 hd
  have h2 := tendsto_nhdsWithin_mono_left (s := Ioi (0:ℝ))
    (fun x hx => by simp only [mem_compl_iff, mem_singleton_iff]; exact ne_of_gt hx) this
  refine h2.congr' (Eventually.of_forall (fun t => ?_))
  simp [div_eq_inv_mul]

theorem tendsto_mul_log_zero : Tendsto (fun t : ℝ => t * log t) (𝓝[>] 0) (𝓝 0) := by
  have := (Real.continuous_mul_log.tendsto 0)
  simp only [zero_mul] at this
  exact tendsto_nhdsWithin_of_tendsto_nhds this

theorem smear3_div_tendsto : Tendsto (fun ρ => smearArrival3 ρ / ρ) (𝓝[>] 0) (𝓝 1) := by
  have hlim : Tendsto (fun ρ : ℝ => -(1 / 2 * (ρ * log ρ)) - (1 - ρ ^ 2) / 2 * (log (1 - ρ) / ρ)
      + (1 - ρ) / 2) (𝓝[>] 0) (𝓝 (-(1 / 2 * 0) - (1 - 0 ^ 2) / 2 * (-1) + (1 - 0) / 2)) := by
    have hid : Tendsto (fun ρ : ℝ => ρ) (𝓝[>] 0) (𝓝 0) := tendsto_nhdsWithin_of_tendsto_nhds
      (continuous_id.tendsto 0)
    refine ((tendsto_mul_log_zero.const_mul (1 / 2)).neg.sub
      ((((tendsto_const_nhds.sub (hid.pow 2)).div_const 2)).mul tendsto_log_one_sub_div)).add
      ((tendsto_const_nhds.sub hid).div_const 2)
  have hv : (-(1 / 2 * 0) - (1 - 0 ^ 2) / 2 * (-1) + (1 - 0) / 2 : ℝ) = 1 := by norm_num
  rw [hv] at hlim
  refine hlim.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ) < 1 by norm_num)] with ρ hρ
  rw [smearArrival3_eq hρ.1.le hρ.2.le]
  unfold smear3Closed
  have : ρ ≠ 0 := hρ.1.ne'
  field_simp

/-- **Statement 6, smearing round the axis does not vanish at A.** Per unit area of surface the
smeared arrival tends to `1/√2` as `ρ → 0⁺`, not to zero. -/
theorem smear3_perArea_at_A :
    Tendsto (fun ρ => smearArrival3 ρ / ringArea ρ) (𝓝[>] 0) (𝓝 (1 / √2)) := by
  have := smear3_div_tendsto.div_const (√2)
  refine this.congr' (Eventually.of_forall (fun ρ => ?_))
  unfold ringArea; rw [div_div, mul_comm]

/-- ... but it still vanishes at the rim. -/
theorem smear3_at_rim : smearArrival3 1 = 0 := by
  rw [smearArrival3_eq zero_le_one le_rfl]; unfold smear3Closed; simp

/-- **Statement 6, totals.** Places uniform in volume weigh `1/3` per unit angle; the down casts
carry all of it, and so do the across casts. -/
theorem total3_down : ∫⁻ q in region, ENNReal.ofReal q.1 = ENNReal.ofReal (1 / 3) := by
  rw [← downSet_univ, lintegral_section_down MeasurableSet.univ, univ_inter,
    lintegral_Icc_ofReal (f := fun x => x * x) (continuous_id.mul continuous_id)
      (fun x hx => mul_nonneg hx.1 hx.1)]
  congr 1
  simp_rw [← sq]; rw [integral_pow]; norm_num

theorem total3_across : ∫⁻ q in region, ENNReal.ofReal q.1 =
    ∫⁻ ρ in Icc (0:ℝ) 1, ENNReal.ofReal ((1 - ρ ^ 2) / 2) := by
  rw [← acrossSet_univ, lintegral_section_across MeasurableSet.univ, univ_inter]

theorem total3_across_value :
    ∫⁻ ρ in Icc (0:ℝ) 1, ENNReal.ofReal ((1 - ρ ^ 2) / 2) = ENNReal.ofReal (1 / 3) := by
  rw [lintegral_Icc_ofReal (f := fun x => (1 - x ^ 2) / 2) (by fun_prop)
    (fun x hx => by nlinarith [hx.1, hx.2])]
  congr 1
  rw [intervalIntegral.integral_div, intervalIntegral.integral_sub (by simp)
    ((continuous_pow 2).intervalIntegrable 0 1), integral_pow]
  norm_num

end

end ObeliskV1.ArrivalProfile
