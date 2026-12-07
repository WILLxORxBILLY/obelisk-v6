import ObeliskV6.Analysis.V1.RelDeparture

/-! **Carried into v6** from obelisk v1 (GitHub `obelisk-theory`), `theory/proofs/lean/Obelisk/Boundary.lean` at main `3a067ad6` (contained in obelisk-theory main `6eb1683`); Lean 4.34. Namespace `Obelisk` is renamed `ObeliskV1`; imports point here. Proofs unchanged except local fixes for Lean 4.36 and the Physlib Mathlib. Quotations of the owner inside comments are replaced by a marker; the words stay in the source repository. v1 has its own geometry; nothing here is stated on the primitives of `Obelisk/Primitives.lean`. Record labels (W-, TC-, R-, S-) are v1's. -/


/-!
# Boundary behaviour of the single-expression interior share

**Note, 2026-11-10 (agent-written; Claude Code session 62d1a55c; TC-036, W-091).** The angle test
from A (the pairing measured from A, `Interior.pair` on `Interior.fromA`; "opposes", `Interior.Opp`;
the dual interior, `Interior.exprInterior` and `Interior.dual`; and what is built on them) left the
theory on 2026-11-10. Will: [the owner's words; kept in the source repository] (W-091; `theory/changes/TC-036-angle-test-from-a-out.md`; history:
`theory/history/CURRENT-POSITION-superseded.md`). The results in this file stand
as mathematics and as history, not as theory; this note changes no statement, definition or proof.

*Rest on the angle test:* `carved_top_eq`, `iotaE_top_half`, `interior_share_top`, `F_tendsto_half`,
`relDep_formula_degenerate_at_top` and `interior_share_boundary`. *Do not rest on it:* `plane_null`,
`departure_top`, `Outside_of_top`, `aOf_tendsto_zero`, `continuous_g`, `g_zero` and `G_tendsto_half`
(the limit of the analytic `G`).

Where text below calls any of this ruled, approved, adopted, core or theory, it records the status
before 2026-11-10.

Two exact boundary facts about the interior share of one expression, and their juxtaposition.

1. **At the top.** An expression at height `1` with positive departure carves exactly `1/2`
   of the interior (`interior_share_top`; point form `iotaE_top_half`).
2. **At infinite relative departure.** The canonical share `F ρ = iotaE {toPoint (relDepPlace ρ)}`
   (`Obelisk.Lipschitz`) satisfies `Tendsto F atTop (𝓝 (1 / 2))` (`F_tendsto_half`).
3. **Juxtaposition.** `interior_share_boundary` conjoins the exact statements of
   `interior_share_relDep` (height `< 1`), `F_tendsto_half`, and `interior_share_top`
   (height `= 1`). The hypotheses of the two height clauses are disjoint; nothing is stated
   about `iotaE {toPoint p}` as `p.height → 1`, and no continuous extension through A is
   claimed. `relDep_formula_degenerate_at_top` records formally that the relative-departure
   expression is *not* an instance at height `1` (Lean's `d / 0 = 0` gives `F 0 = 0`, not `1/2`).

Provenance. The point-form theorem `iotaE_top_half` (and the null-plane lemma `plane_null`
and the identity `carved_top_eq`) is re-declared, with the same statement and proof, from the
research archive `oversight/records/obelisk/research-20261012/lean-test/Obelisk/Deep2/G4.lean`
(lines 867–929). That archive is a separate Lake package whose `iotaE` is a different constant
(`Obelisk.Deep.Breakthrough.iotaE`), so it cannot be imported here; the re-declaration is
needed to connect the top-height fact to `F`, which is defined on `Obelisk.Interior.iotaE`.

Status: proved consequences of the existing geometry; nothing here is a reading, a claim, or
a State Law quantity. No existing file is edited.
-/

namespace ObeliskV1.Interior

open MeasureTheory Real ObeliskV1 Filter

open scoped Pointwise Topology

noncomputable section

/-! ## 1. A plane through the axis is null -/

/-- The set of points whose horizontal part is orthogonal to a fixed nonzero `n` has measure
zero (it lies in a proper subspace times the height line). -/
lemma plane_null {n : Plane} (hn : n ≠ 0) : volume {q : Point | inner ℝ q.1 n = 0} = 0 := by
  set S : Submodule ℝ Plane := LinearMap.ker (innerₛₗ ℝ n) with hS
  have hne : S ≠ ⊤ := by
    intro h
    have hmem : n ∈ S := by rw [h]; exact Submodule.mem_top
    rw [hS, LinearMap.mem_ker, innerₛₗ_apply_apply, real_inner_self_eq_norm_sq] at hmem
    have := norm_pos_iff.2 hn
    nlinarith
  have h0 : volume (S : Set Plane) = 0 := Measure.addHaar_submodule volume S hne
  have hsub : {q : Point | inner ℝ q.1 n = 0} ⊆ (S : Set Plane) ×ˢ (Set.univ : Set ℝ) := by
    intro q hq
    refine ⟨?_, Set.mem_univ _⟩
    show q.1 ∈ S
    rw [hS, LinearMap.mem_ker, innerₛₗ_apply_apply, real_inner_comm]
    exact hq
  refine measure_mono_null hsub ?_
  rw [Measure.volume_eq_prod, Measure.prod_prod, h0, zero_mul]

/-! ## 2. The carved region of a top-height point is a half-cone -/

/-- For a point at height `1`, the pairing loses its vertical term, so the carved region is
the part of the cone on the far side of the vertical plane orthogonal to `p.1`. -/
theorem carved_top_eq {p : Point} (hp : p.2 = 1) :
    cone \ exprInterior {p} = {q | q ∈ cone ∧ inner ℝ q.1 p.1 < 0} := by
  ext q
  rw [mem_carved_single]
  have e : pair (fromA q) (fromA p) = inner ℝ q.1 p.1 := by
    change inner ℝ q.1 p.1 + (1 - q.2) * (1 - p.2) = inner ℝ q.1 p.1
    rw [hp]; ring
  rw [e]; rfl

/-! ## 3. At height `1`, one expression carves exactly half (point form) -/

/-- **At height `1`, one off-axis point carves exactly half of the interior.** Re-declared
from the research archive (`lean-test/Obelisk/Deep2/G4.lean:895`) against this tree's `iotaE`.
The carved region and its mirror image across the axis are disjoint, have equal volume, and
together with a null plane cover the cone; `carved_single_le_half` gives the other half. -/
theorem iotaE_top_half {p : Point} (hp : p.2 = 1) (hr : p.1 ≠ 0) : iotaE {p} = 1 / 2 := by
  have hK : MeasurableSet (cone \ exprInterior {p}) :=
    cone_isClosed.measurableSet.diff
      (by rw [exprInterior_eq_dualIn]; exact (dualIn_isClosed _).measurableSet)
  have hpre : volume (mirror ⁻¹' (cone \ exprInterior {p})) = volume (cone \ exprInterior {p}) :=
    mirror_measurePreserving.measure_preimage hK.nullMeasurableSet
  have hcover : cone ⊆ (cone \ exprInterior {p}) ∪ (mirror ⁻¹' (cone \ exprInterior {p})) ∪
      {q : Point | inner ℝ q.1 p.1 = 0} := by
    intro q hq
    rcases lt_trichotomy (inner ℝ q.1 p.1) 0 with h | h | h
    · left; left; rw [carved_top_eq hp]; exact ⟨hq, h⟩
    · right; exact h
    · left; right
      rw [Set.mem_preimage, carved_top_eq hp]
      refine ⟨?_, ?_⟩
      · obtain ⟨a, b, c⟩ := hq
        refine ⟨a, b, ?_⟩
        show ‖-q.1‖ ≤ 1 - q.2
        rw [norm_neg]; exact c
      · show inner ℝ (-q.1) p.1 < 0
        rw [inner_neg_left]; linarith
  have hle : volume cone ≤ 2 * volume (cone \ exprInterior {p}) := by
    calc volume cone ≤ volume ((cone \ exprInterior {p}) ∪ (mirror ⁻¹' (cone \ exprInterior {p}))
          ∪ {q : Point | inner ℝ q.1 p.1 = 0}) := measure_mono hcover
      _ ≤ volume (cone \ exprInterior {p}) + volume (mirror ⁻¹' (cone \ exprInterior {p})) +
          volume {q : Point | inner ℝ q.1 p.1 = 0} :=
          (measure_union_le _ _).trans (add_le_add_left (measure_union_le _ _) _)
      _ = 2 * volume (cone \ exprInterior {p}) := by rw [hpre, plane_null hr, add_zero, two_mul]
  have hge := carved_single_le_half p (show p ∈ slab from ⟨by rw [hp]; norm_num, le_of_eq hp⟩)
  have heq : 2 * volume (cone \ exprInterior {p}) = volume cone := le_antisymm hge hle
  have hreal := congrArg ENNReal.toReal heq
  rw [ENNReal.toReal_mul, volume_cone, ENNReal.toReal_ofReal (by positivity)] at hreal
  have h2 : (2 : ENNReal).toReal = 2 := by norm_num
  rw [h2] at hreal
  unfold iotaE irv
  rw [div_eq_iff (by positivity)]
  linarith

/-! ## 4. Deliverable 1: an expression at height `1` with positive departure has share `1/2` -/

/-- At height `1` the cone radius is `0`, so departure is the axis distance itself. -/
lemma departure_top (p : Place) (h1 : p.height = 1) : p.departure = p.axisDist := by
  unfold Place.departure coneRadius
  rw [h1]; ring

/-- A height-`1` place with positive departure is a legitimate expression position: on or
beyond the surface and not at the apex. -/
lemma Outside_of_top (p : Place) (h1 : p.height = 1) (hd : 0 < p.departure) : p.Outside := by
  rw [departure_top p h1] at hd
  unfold Place.Outside coneRadius
  rw [h1]
  exact ⟨by linarith, fun h => by linarith [h.2]⟩

/-- **An expression at height `1` with positive departure has interior share exactly `1/2`**,
in every direction and for every positive departure. -/
theorem interior_share_top (p : Place) (h1 : p.height = 1) (hd : 0 < p.departure) :
    iotaE {toPoint p} = 1 / 2 := by
  apply iotaE_top_half
  · show p.height = 1
    exact h1
  · show p.axisDist • dirVec p.direction ≠ 0
    have hr : p.axisDist ≠ 0 := by
      rw [departure_top p h1] at hd
      exact hd.ne'
    have hv : dirVec p.direction ≠ 0 := by
      intro h0
      have hn := norm_dirVec p.direction
      rw [h0, norm_zero] at hn
      norm_num at hn
    exact smul_ne_zero hr hv

/-! ## 5. Deliverable 2: `F ρ → 1/2` as `ρ → ∞` -/

/-- The reduced parameter `aOf ρ = 1 / (1 + ρ)` tends to `0` at infinity. -/
lemma aOf_tendsto_zero : Tendsto aOf atTop (𝓝 0) := by
  have h1 : Tendsto (fun ρ : ℝ => 1 + ρ) atTop atTop :=
    tendsto_atTop_add_const_left atTop (1 : ℝ) tendsto_id
  have h2 := h1.inv_tendsto_atTop
  refine h2.congr (fun ρ => ?_)
  show (1 + ρ)⁻¹ = aOf ρ
  rw [aOf, one_div]

/-- The segment-area term is continuous. -/
lemma continuous_g : Continuous g := by
  unfold g
  fun_prop

/-- `g 0 = π / 2`: a half disc. -/
lemma g_zero : g 0 = π / 2 := by
  unfold g
  simp [Real.arccos_zero]

/-- The analytic share `G` tends to `1/2` at infinity. -/
lemma G_tendsto_half : Tendsto G atTop (𝓝 (1 / 2)) := by
  have hg0π : g 0 / π = 1 / 2 := by
    rw [g_zero, div_eq_iff Real.pi_ne_zero]
    ring
  have h := ((continuous_g.tendsto 0).comp aOf_tendsto_zero).div_const π
  rw [hg0π] at h
  exact h

/-- **The canonical interior share tends to `1/2` as the relative departure tends to
infinity**: `lim_{ρ → ∞} F ρ = 1 / 2`. -/
theorem F_tendsto_half : Tendsto F atTop (𝓝 (1 / 2)) := by
  have hGF : G =ᶠ[atTop] F :=
    (eventually_ge_atTop (0 : ℝ)).mono (fun ρ hρ => (F_eq_G' ρ hρ).symm)
  exact G_tendsto_half.congr' hGF

/-! ## 6. Deliverable 3: the two results side by side, connected only by their statements -/

/-- The relative-departure expression is **not** an instance at height `1`: there the quotient
`departure / (1 - height)` is `d / 0`, which Lean evaluates to `0`, so the literal expression
`F (departure / (1 - height))` is `F 0 = 0`, not the share `1/2` of `interior_share_top`. This
is a remark about the formula's domain (the hypothesis `height < 1` of
`interior_share_relDep`), not a statement about any interior share. -/
lemma relDep_formula_degenerate_at_top (p : Place) (h1 : p.height = 1) :
    F (p.departure / (1 - p.height)) = 0 := by
  rw [h1, sub_self, div_zero, F_zero]

/-- **Boundary behaviour of the single-expression interior share, both sides stated exactly.**
(i) Below the top (`height < 1`, `departure ≥ 0`) the share is `F` of the relative departure
(`interior_share_relDep`); (ii) `F` tends to `1/2` as the relative departure tends to infinity
(`F_tendsto_half`); (iii) at the top (`height = 1`, `departure > 0`) the share is exactly `1/2`
(`interior_share_top`). The height hypotheses of (i) and (iii) are disjoint; nothing is stated
about `iotaE {toPoint p}` as `p.height → 1`, and no continuous extension through A is claimed. -/
theorem interior_share_boundary :
    (∀ p : Place, p.Outside → p.height < 1 → 0 ≤ p.departure →
        iotaE {toPoint p} = F (p.departure / (1 - p.height))) ∧
    Tendsto F atTop (𝓝 (1 / 2)) ∧
    (∀ p : Place, p.height = 1 → 0 < p.departure → iotaE {toPoint p} = 1 / 2) :=
  ⟨interior_share_relDep, F_tendsto_half, interior_share_top⟩

end

end ObeliskV1.Interior
