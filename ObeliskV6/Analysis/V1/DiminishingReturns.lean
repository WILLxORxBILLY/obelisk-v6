import ObeliskV6.Analysis.V1.RelDeparture

/-! **Carried into v6** from obelisk v1 (GitHub `obelisk-theory`), `theory/proofs/lean/Obelisk/DiminishingReturns.lean` at main `3a067ad6` (contained in obelisk-theory main `6eb1683`); Lean 4.34. Namespace `Obelisk` is renamed `ObeliskV1`; imports point here. Proofs unchanged except local fixes for Lean 4.36 and the Physlib Mathlib. Quotations of the owner inside comments are replaced by a marker; the words stay in the source repository. v1 has its own geometry; nothing here is stated on the primitives of `Obelisk/Primitives.lean`. Record labels (W-, TC-, R-, S-) are v1's. -/


/-!
# Diminishing returns of the interior share (monotone and submodular `iotaE`)

**Note, 2026-11-10 (agent-written; Claude Code session 62d1a55c; TC-036, W-091).** The angle test
from A (the pairing measured from A, `Interior.pair` on `Interior.fromA`; "opposes", `Interior.Opp`;
the dual interior, `Interior.exprInterior` and `Interior.dual`; and what is built on them) left the
theory on 2026-11-10. Will: [the owner's words; kept in the source repository] (W-091; `theory/changes/TC-036-angle-test-from-a-out.md`). The results in this file stand
as mathematics and as history, not as theory; this note changes no statement, definition or proof.

*Rest on the angle test:* 29 of its 31 declarations: `exprInterior_union`, the carved-region lemmas
(`carved_*`, `volume_carved_*`) and every `irv_*` and `iotaE_*` result (monotone, submodular, the
marginal bounds, `iotaE_single_le_half`, `iotaE_placesOf_*`). *Do not rest on it:* `placesOf_mono`
and `placesOf_union_singleton`.

Where text below calls any of this ruled, approved, adopted, core or theory, it records the status
before 2026-11-10.

The carved region of a set of expression places `X` is `cone \ exprInterior X`: the part of the
cone that some expression opposes (W3, W4 in `Obelisk.Interior`). Its volume is the interior
residual `irv X`, and `iotaE X = irv X / (π / 3)` is the share.

This file proves, with no drawing rule and no finiteness assumption on `X`:

1. **Monotone.** Adding expression places cannot shrink the carved region, the interior
   residual, or the share (`carved_mono`, `irv_mono`, `iotaE_mono`).
2. **Submodular.** `iotaE (X ∪ Y) + iotaE (X ∩ Y) ≤ iotaE X + iotaE Y` (`iotaE_submodular`),
   from the carved-volume inequality `volume_carved_submodular`.
3. **Diminishing returns.** For `S ⊆ T` and a place `e`,
   `iotaE (T ∪ {e}) - iotaE T ≤ iotaE (S ∪ {e}) - iotaE S` (`iotaE_marginal_antitone`),
   together with the bounds `0 ≤ marginal ≤ iotaE {e} ≤ 1/2`, the redundancy of a repeated
   place (`iotaE_marginal_eq_zero_of_mem`), and the relative-departure cap
   `marginal ≤ F (d / (1 - h))` from `interior_share_relDep`.
4. The same statements on expressions of a `Placement` through `placesOf`, and the `Finset`
   form (`iotaE_marginal_antitone_finset`).

Why no measure-theory burden arises: the carved region of a union is the union of the carved
regions (`carved_union`), the carved region of an intersection sits inside the intersection
(`carved_inter_subset`), and every carved region is measurable because the interior is closed
(`dualIn_isClosed`). Submodularity of `volume` on measurable sets (`measure_union_add_inter`)
then gives the volume inequality; every volume involved is finite (`carved_finite`), so
`ENNReal.toReal` and the division by `π / 3` carry it to the real-valued share.

No existing file is edited. Nothing here selects a drawing rule, a normalization or a driving
law.
-/

namespace ObeliskV1.Interior

open MeasureTheory Real ObeliskV1

noncomputable section

/-! ## 1. The carved region: unions, intersections, monotonicity, measurability -/

/-- The interior of a union of place sets is the intersection of the interiors. -/
theorem exprInterior_union (X Y : Set Point) :
    exprInterior (X ∪ Y) = exprInterior X ∩ exprInterior Y := by
  ext q
  constructor
  · rintro ⟨hq, hall⟩
    exact ⟨⟨hq, fun p hp => hall p (Or.inl hp)⟩, ⟨hq, fun p hp => hall p (Or.inr hp)⟩⟩
  · rintro ⟨⟨hq, hX⟩, ⟨-, hY⟩⟩
    refine ⟨hq, fun p hp => ?_⟩
    rcases hp with hp | hp
    · exact hX p hp
    · exact hY p hp

/-- The carved region of a union is the union of the carved regions. -/
theorem carved_union (X Y : Set Point) :
    cone \ exprInterior (X ∪ Y) = (cone \ exprInterior X) ∪ (cone \ exprInterior Y) := by
  rw [exprInterior_union, Set.sdiff_inter]

/-- **Monotone, set form.** Adding expression places cannot shrink the carved region. -/
theorem carved_mono {X Y : Set Point} (h : X ⊆ Y) :
    cone \ exprInterior X ⊆ cone \ exprInterior Y :=
  Set.sdiff_subset_sdiff_right (exprInterior_anti h)

/-- The carved region of an intersection lies in the intersection of the carved regions. -/
theorem carved_inter_subset (X Y : Set Point) :
    cone \ exprInterior (X ∩ Y) ⊆ (cone \ exprInterior X) ∩ (cone \ exprInterior Y) :=
  Set.subset_inter (carved_mono Set.inter_subset_left) (carved_mono Set.inter_subset_right)

/-- Every carved region is measurable: the cone is closed and so is the interior. -/
theorem carved_measurableSet (X : Set Point) : MeasurableSet (cone \ exprInterior X) :=
  cone_isClosed.measurableSet.diff
    (by rw [exprInterior_eq_dualIn]; exact (dualIn_isClosed _).measurableSet)

/-- With no expression, nothing is carved. -/
theorem carved_empty : cone \ exprInterior (∅ : Set Point) = ∅ := by
  rw [exprInterior_eq_cone_of_subset (Set.empty_subset _), Set.sdiff_self]

/-! ## 2. Monotone: carved volume, interior residual, share -/

/-- Adding expression places cannot decrease the carved volume. -/
theorem volume_carved_mono {X Y : Set Point} (h : X ⊆ Y) :
    volume (cone \ exprInterior X) ≤ volume (cone \ exprInterior Y) :=
  measure_mono (carved_mono h)

/-- Adding expression places cannot decrease the interior residual. -/
theorem irv_mono {X Y : Set Point} (h : X ⊆ Y) : irv X ≤ irv Y :=
  irv_le_of_subset (exprInterior_anti h)

/-- **Monotone, share form.** Adding expression places cannot decrease the share. -/
theorem iotaE_mono {X Y : Set Point} (h : X ⊆ Y) : iotaE X ≤ iotaE Y :=
  div_le_div_of_nonneg_right (irv_mono h) (by positivity)

theorem irv_empty : irv (∅ : Set Point) = 0 := by
  unfold irv; rw [carved_empty, measure_empty, ENNReal.toReal_zero]

theorem iotaE_empty : iotaE (∅ : Set Point) = 0 := by
  unfold iotaE; rw [irv_empty, zero_div]

/-! ## 3. Submodular: carved volume, interior residual, share -/

/-- **Submodular, carved-volume form.** The volume of the carved region is a submodular function
of the expression places. -/
theorem volume_carved_submodular (X Y : Set Point) :
    volume (cone \ exprInterior (X ∪ Y)) + volume (cone \ exprInterior (X ∩ Y)) ≤
      volume (cone \ exprInterior X) + volume (cone \ exprInterior Y) :=
  calc volume (cone \ exprInterior (X ∪ Y)) + volume (cone \ exprInterior (X ∩ Y))
      = volume ((cone \ exprInterior X) ∪ (cone \ exprInterior Y)) +
          volume (cone \ exprInterior (X ∩ Y)) := by rw [carved_union]
    _ ≤ volume ((cone \ exprInterior X) ∪ (cone \ exprInterior Y)) +
          volume ((cone \ exprInterior X) ∩ (cone \ exprInterior Y)) :=
        add_le_add le_rfl (measure_mono (carved_inter_subset X Y))
    _ = volume (cone \ exprInterior X) + volume (cone \ exprInterior Y) :=
        measure_union_add_inter _ (carved_measurableSet Y)

/-- **Submodular, interior-residual form** (real-valued). -/
theorem irv_submodular (X Y : Set Point) :
    irv (X ∪ Y) + irv (X ∩ Y) ≤ irv X + irv Y := by
  have h := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨carved_finite X, carved_finite Y⟩)
    (volume_carved_submodular X Y)
  rw [ENNReal.toReal_add (carved_finite _) (carved_finite _),
    ENNReal.toReal_add (carved_finite _) (carved_finite _)] at h
  exact h

/-- **Submodular, share form.** -/
theorem iotaE_submodular (X Y : Set Point) :
    iotaE (X ∪ Y) + iotaE (X ∩ Y) ≤ iotaE X + iotaE Y := by
  unfold iotaE
  rw [← add_div, ← add_div]
  exact div_le_div_of_nonneg_right (irv_submodular X Y) (by positivity)

/-! ## 4. Diminishing returns: the marginal contribution falls as the set grows -/

/-- Diminishing returns for an arbitrary added set `U` (interior residual). -/
theorem irv_marginal_antitone_set {S T : Set Point} (h : S ⊆ T) (U : Set Point) :
    irv (T ∪ U) - irv T ≤ irv (S ∪ U) - irv S := by
  have h1 := irv_submodular (S ∪ U) T
  have h2 : (S ∪ U) ∪ T = T ∪ U := by
    rw [Set.union_right_comm, Set.union_eq_right.mpr h]
  have h3 : irv S ≤ irv ((S ∪ U) ∩ T) :=
    irv_mono (Set.subset_inter Set.subset_union_left h)
  rw [h2] at h1
  linarith

/-- Diminishing returns for an arbitrary added set `U` (share). -/
theorem iotaE_marginal_antitone_set {S T : Set Point} (h : S ⊆ T) (U : Set Point) :
    iotaE (T ∪ U) - iotaE T ≤ iotaE (S ∪ U) - iotaE S := by
  unfold iotaE
  rw [← sub_div, ← sub_div]
  exact div_le_div_of_nonneg_right (irv_marginal_antitone_set h U) (by positivity)

/-- Diminishing returns for one added place (interior residual). -/
theorem irv_marginal_antitone {S T : Set Point} (h : S ⊆ T) (e : Point) :
    irv (T ∪ {e}) - irv T ≤ irv (S ∪ {e}) - irv S :=
  irv_marginal_antitone_set h {e}

/-- **Diminishing returns, point form.** For expression places `S ⊆ T` and a place `e`, the
marginal share of `e` on top of `T` is at most its marginal share on top of `S`. -/
theorem iotaE_marginal_antitone {S T : Set Point} (h : S ⊆ T) (e : Point) :
    iotaE (T ∪ {e}) - iotaE T ≤ iotaE (S ∪ {e}) - iotaE S :=
  iotaE_marginal_antitone_set h {e}

/-- The marginal share of a place is never negative. -/
theorem iotaE_marginal_nonneg (S : Set Point) (e : Point) :
    0 ≤ iotaE (S ∪ {e}) - iotaE S :=
  sub_nonneg.mpr (iotaE_mono Set.subset_union_left)

/-- **Redundancy.** The marginal share of a place never exceeds its share on its own. -/
theorem iotaE_marginal_le_single (S : Set Point) (e : Point) :
    iotaE (S ∪ {e}) - iotaE S ≤ iotaE {e} := by
  have h := iotaE_marginal_antitone (Set.empty_subset S) e
  rwa [Set.empty_union, iotaE_empty, sub_zero] at h

/-- **Redundancy.** A place already present contributes nothing. -/
theorem iotaE_marginal_eq_zero_of_mem {S : Set Point} {e : Point} (he : e ∈ S) :
    iotaE (S ∪ {e}) - iotaE S = 0 := by
  rw [Set.union_singleton, Set.insert_eq_of_mem he, sub_self]

/-- One expression's share is at most ½ (the share form of `carved_single_le_half`). -/
theorem iotaE_single_le_half {p : Point} (hp : p ∈ slab) : iotaE {p} ≤ 1 / 2 := by
  have h := carved_single_le_half p hp
  rw [volume_cone] at h
  have h' := ENNReal.toReal_mono ENNReal.ofReal_ne_top h
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_ofNat] at h'
  unfold iotaE irv
  rw [div_le_iff₀ (by positivity)]
  linarith

/-- The marginal share of a place of the slab is at most ½. -/
theorem iotaE_marginal_le_half (S : Set Point) {e : Point} (he : e ∈ slab) :
    iotaE (S ∪ {e}) - iotaE S ≤ 1 / 2 :=
  (iotaE_marginal_le_single S e).trans (iotaE_single_le_half he)

/-- **Redundancy against relative departure.** The marginal share of an expression at height
`h < 1` with departure `d ≥ 0` is at most `F (d / (1 - h))`, its own share (`interior_share_relDep`). -/
theorem iotaE_marginal_le_relDep (S : Set Point) (p : Place) (hp : p.Outside) (hh : p.height < 1)
    (hd : 0 ≤ p.departure) :
    iotaE (S ∪ {toPoint p}) - iotaE S ≤ F (p.departure / (1 - p.height)) := by
  rw [← interior_share_relDep p hp hh hd]
  exact iotaE_marginal_le_single S (toPoint p)

/-! ## 5. The same on expressions of a `Placement`, and on finite sets of places -/

variable {Ct Ex : Type*}

theorem placesOf_mono (P : Placement Ct Ex) {S T : Set Ex} (h : S ⊆ T) :
    placesOf P S ⊆ placesOf P T :=
  Set.image_mono h

theorem placesOf_union_singleton (P : Placement Ct Ex) (S : Set Ex) (e : Ex) :
    placesOf P (S ∪ {e}) = placesOf P S ∪ {pt P e} := by
  unfold placesOf; rw [Set.image_union, Set.image_singleton]

/-- **Monotone, expression form.** Adding expressions to a state cannot decrease the share. -/
theorem iotaE_placesOf_mono (P : Placement Ct Ex) {S T : Set Ex} (h : S ⊆ T) :
    iotaE (placesOf P S) ≤ iotaE (placesOf P T) :=
  iotaE_mono (placesOf_mono P h)

/-- **Submodular, expression form.** -/
theorem iotaE_placesOf_submodular (P : Placement Ct Ex) (S T : Set Ex) :
    iotaE (placesOf P (S ∪ T)) + iotaE (placesOf P (S ∩ T)) ≤
      iotaE (placesOf P S) + iotaE (placesOf P T) := by
  have h1 : placesOf P (S ∪ T) = placesOf P S ∪ placesOf P T := Set.image_union _ _ _
  have h2 : placesOf P (S ∩ T) ⊆ placesOf P S ∩ placesOf P T :=
    Set.image_inter_subset _ _ _
  rw [h1]
  linarith [iotaE_submodular (placesOf P S) (placesOf P T), iotaE_mono h2]

/-- **Diminishing returns, expression form.** For states `S ⊆ T` of a `Placement` and an
expression `e`, the marginal share of `e` on top of `T` is at most its marginal share on top
of `S`. -/
theorem iotaE_placesOf_marginal_antitone (P : Placement Ct Ex) {S T : Set Ex} (h : S ⊆ T)
    (e : Ex) :
    iotaE (placesOf P (T ∪ {e})) - iotaE (placesOf P T) ≤
      iotaE (placesOf P (S ∪ {e})) - iotaE (placesOf P S) := by
  rw [placesOf_union_singleton, placesOf_union_singleton]
  exact iotaE_marginal_antitone (placesOf_mono P h) (pt P e)

/-- **Redundancy, expression form.** The marginal share of an expression below A is at most
`F` of its relative departure. -/
theorem iotaE_placesOf_marginal_le_relDep (P : Placement Ct Ex) (S : Set Ex) (e : Ex)
    (hh : (P.place e).height < 1) :
    iotaE (placesOf P (S ∪ {e})) - iotaE (placesOf P S) ≤
      F ((P.place e).departure / (1 - (P.place e).height)) := by
  rw [placesOf_union_singleton]
  exact iotaE_marginal_le_relDep _ (P.place e) (P.outside e) hh
    ((P.place e).departure_nonneg (P.outside e))

/-- **Diminishing returns, `Finset` form.** -/
theorem iotaE_marginal_antitone_finset {S T : Finset Point} (h : S ⊆ T) (e : Point) :
    iotaE ↑(insert e T) - iotaE ↑T ≤ iotaE ↑(insert e S) - iotaE ↑S := by
  rw [Finset.coe_insert, Finset.coe_insert, ← Set.union_singleton, ← Set.union_singleton]
  exact iotaE_marginal_antitone (Finset.coe_subset.mpr h) e

end

end ObeliskV1.Interior
