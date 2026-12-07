import ObeliskV6.Analysis.V1.Arrangement
import ObeliskV6.Analysis.V1.DiminishingReturns
import ObeliskV6.Analysis.V1.RelDepartureRecovery

/-! **Carried into v6** from obelisk v1 (GitHub `obelisk-theory`), `theory/proofs/lean/Obelisk/Cells.lean` at main `3a067ad6` (contained in obelisk-theory main `6eb1683`); Lean 4.34. Namespace `Obelisk` is renamed `ObeliskV1`; imports point here. Proofs unchanged except local fixes for Lean 4.36 and the Physlib Mathlib. Quotations of the owner inside comments are replaced by a marker; the words stay in the source repository. v1 has its own geometry; nothing here is stated on the primitives of `Obelisk/Primitives.lean`. Record labels (W-, TC-, R-, S-) are v1's. -/


/-!
# Cells: the unit after TC-020 (Will, 2026-10-22)

**Note 2026-11-11 (agent-written, seal, tracker #132).** Will, 2026-11-10: [the owner's words; kept in the source repository] (W-090; `theory/changes/TC-035-a-cell-is-a-fixed-place.md`, applied as TC-035). It
withdraws three of his answers of 2026-10-22 that the text below gives as his rulings: [the owner's words; kept in the source repository]
(W-024, a cell's azimuth may change between moments), [the owner's words; kept in the source repository]
(W-025, a reading of W-017) and [the owner's words; kept in the source repository] (W-026, a turned cell is the same cell, identity by
label); W-093 confirms it. Their rows stay in `theory/APPROVALS.jsonl` as the record that he said
them. The `Cells` structure lets a cell's place change between moments (`place : Label → M →
Place`), and the turn bookkeeping (`Turned`) and the witnesses `moveModel` and `turnModel` move or
turn a labelled cell between moments. So the results stated over cells that change place describe a
basis since withdrawn; they stand as mathematics under that assumption, not as theory. Whether any of
them can be re-read as a change in what fixed places carry is not decided here (see `FixedCells`).
This note changes no statement, definition or proof.

**Note 2026-11-11 (agent-written, seal, MUST-DO item 17, tracker #132).** TC-032
(`theory/changes/TC-032-archive-tent-and-envelope-measure.md`, applied 2026-11-10) archived the tent
and the drawing rules that had been landed on as the basis for drawing the envelope: they are no
longer part of the theory and are kept as a historical artifact. Will: [the owner's words; kept in the source repository] (W-086); and, on the scope, [the owner's words; kept in the source repository] (W-087). Here the drawings enter as the hull
and the shadow in the restated outside links (`zero_sets_agree_hull`, `zero_sets_agree_shadow`,
`gap_pos_iff_irv_pos_hull`, `totalGap_hull`, `totalGap_shadow`, `H1_iff_interior_hull`), in the hull
gap facts (`gap_eq_zero_iff_hull`, `hull_gap_cellP_ge`) and in the hull gap of the witness
`moveModel` (`moveModel_gap_falls`, `cell_move_share_rises_hull_gap_falls`): those rest on the
archived drawings. The `Cells` structure and the bookkeeping do not. L3, V, the State Law and the
residual volume are not touched by TC-032 (W-087). The results in this file stand as mathematics and
as history, not as theory; this note changes no statement, definition or proof.

**Note, 2026-11-10 (agent-written; Claude Code session 62d1a55c; TC-036, W-091).** The angle test
from A (the pairing measured from A, `Interior.pair` on `Interior.fromA`; "opposes", `Interior.Opp`;
the dual interior, `Interior.exprInterior` and `Interior.dual`; and what is built on them) left the
theory on 2026-11-10. Will: [the owner's words; kept in the source repository] (W-091; `theory/changes/TC-036-angle-test-from-a-out.md`; history:
`theory/history/CURRENT-POSITION-superseded.md`). The results in this file stand
as mathematics and as history, not as theory; this note changes no statement, definition or proof.

*Rest on the angle test:* tilt dominance under the pairing (`pair_tiltDom`, `exprInterior_tiltDom`,
`exprInterior_tiltDominated`); the interior residual and share on cells (`iotaE_mem`,
`irv_eq_zero_iff`, `irv_pos_iff`, `share_single_le_half`, `share_single_eq_F`, `iotaE_mono_at`,
`iotaE_submodular_at`, `iotaE_marginal_le_relDep_at`, `irv_lt_of_iotaE_lt`, `share_cellP`,
`share_cellP'`, `share_rises`); the certificates (`irv_certificate`, `irv_le_of_tiltDominated`); the
interior sides of the links (`zero_sets_agree_hull`, `zero_sets_agree_shadow`,
`gap_pos_iff_irv_pos_hull`, `totalGap_hull`, `totalGap_shadow`, `H1_iff_interior_hull`); and the
interior parts of the witnesses (`cell_move_share_rises_hull_gap_falls`, `moveModel_share_start`,
`moveModel_share_end`, `moveModel_irv_pos`, `moveModel_irv_rises`,
`cell_departure_bookkeeping_fails`, `cell_residuals_oppose_single`, `turnModel_irv_rises`,
`cell_turn_raises_irv`). `moveModel_gap_falls` uses it in its proof only. *Do not rest on it:* the
`Cells` structure with `pt`, `placesAt`, `placesOfAt` and their facts; `departure_nonneg`; the
relations `TiltDom` and `TiltDominated` (comparisons of tilt, no pairing) and `tiltDom_of_rayDom`;
`tanTilt`; the bookkeeping (`Ceased`, `Appeared`, `Persists`, `DrewIn`, `DrewOut`, `TiltRose`,
`TiltFell`, `Turned` and the event predicates); the gap and hull facts (`gap_eq_zero_iff_hull`,
`coneTube`, `obliqueCone`, `hull_gap_cellP_ge`, ...); and the gap and bookkeeping parts of
`moveModel` and `turnModel`.

Items 1 and 3 of the list below (tilt dominance; zero at the surface T20, the half bound and the
circle-segment share T21, the certificate T25, the tilt certificate, T29 to T31) are among the
results that rest on the angle test.

Measures along lines from A used here (`tanTilt`) are kept as quantities only: no meaning and no
constraint is attached to them (Will, 2026-11-10, ledger
`dec-20261110-measures-from-a-kept-no-meaning`).

Where text below calls any of this ruled, approved, adopted, core or theory, it records the status
before 2026-11-10.

Will's rulings of 2026-10-22 (`theory/changes/TC-020-cells-are-the-fundamental-units.md`;
APPROVALS W-016 to W-029): [the owner's words; kept in the source repository]; [the owner's words; kept in the source repository]; azimuth [the owner's words; kept in the source repository]; a cell
level with A is not an occupant ([the owner's words; kept in the source repository]);
a turned cell is the [the owner's words; kept in the source repository].

(Note 2026-11-11 (agent-written, seal, tracker #132): [the owner's words; kept in the source repository]
(W-025), [the owner's words; kept in the source repository] (W-026) are withdrawn by W-090, [the owner's words; kept in the source repository] (TC-035); see the header note. W-017 itself is not withdrawn by it.)

This file adds, beside the existing `Placement` encoding and deleting nothing:

1. **Tilt dominance** (`TiltDom`, `pair_tiltDom`, `exprInterior_tiltDom`,
   `exprInterior_tiltDominated`): same azimuth and larger tilt from A opposes everything the
   smaller tilt opposes. Ray dominance (`RayDom`) is the fixed-height case (`tiltDom_of_rayDom`).
   `exprInterior_ray` (Interior.lean) already proves that only the direction from A matters for
   one point; it is cited, not re-proved.
2. **The cell placement** `Cells Label M`: a `Place` per label and moment, the labels present at
   each moment, every place outside the cone (`outside`) and below A's level
   (`height_lt_one`). There is no `on_ray` field (A10 is withdrawn) and no azimuth field (azimuth
   is free; an `azimuth_const` assumption can only be a hypothesis of a conditional theorem).
3. **Restatements** of the positional results on `Cells`: zero exactly at the surface (T20), the
   half bound and the circle-segment share (T21), the certificate (T25), the tilt certificate, the
   hull and shadow zero-set agreements (T29), the total gap (T30), H1's interior form (T31), and
   the diminishing-returns bounds. Each is a wrapper around the existing `Set Point` theorem.
4. **Witnesses** that the A10-based claims fail for cells. One cell moving from `(3,0,0)` to
   `(0.05,0,0.99)` (`moveModel`): the interior share rises (`F 2 < F 4`) while the hull gap falls
   (at least `4π/75` before, at most `26π/625` after). Two cells at one tilt whose azimuths turn
   from equal to opposite (`turnModel`, from Arrangement.lean's `witness_joint_same` and
   `witness_joint_opp`): the share doubles with no appearance, cessation or tilt change.

**Status.** Encoding choices (ADDED): `TiltDom`, `Cells`, the bookkeeping names `Ceased`,
`Appeared`, `Persists`, `DrewIn`, `DrewOut`, `TiltRose`, `TiltFell`, `Turned`, and the witness
points. No Lean theorem elsewhere is falsified: the `Placement` theorems stand for the fixed-ray
encoding and are inapplicable to cells. A passing build adopts none of the definitions here.
Nothing selects a drawing rule (the hull is used only as the witness rule), a normalization or a
driving law; D2, D4, D5, D6, D8, D11–D15 of TC-020 stay open.
-/

namespace ObeliskV1.Interior

open MeasureTheory Real ObeliskV1

noncomputable section

/-! ## 1. Tilt dominance (replaces ray dominance for cells) -/

/-- ADDED (TC-020): `q` has the same azimuth as `p` (`q.1 = c • p.1`, `c > 0`) and at least its
tilt from A (`1 - q.2 ≤ c * (1 - p.2)`, i.e. `tan α_q ≥ tan α_p`). -/
def TiltDom (p q : Point) : Prop :=
  ∃ c : ℝ, 0 < c ∧ q.1 = c • p.1 ∧ 1 - q.2 ≤ c * (1 - p.2)

/-- ADDED: every place of `X` has a partner in `Y` at the same azimuth and at least its tilt. -/
def TiltDominated (X Y : Set Point) : Prop := ∀ p ∈ X, ∃ q ∈ Y, TiltDom p q

/-- Ray dominance (same height, further out) is the fixed-height case of tilt dominance. -/
theorem tiltDom_of_rayDom {p q : Point} (hp : p.2 ≤ 1) (h : RayDom p q) : TiltDom p q := by
  obtain ⟨hh, c, hc, hq⟩ := h
  refine ⟨c, by linarith, hq, ?_⟩
  rw [hh]
  nlinarith [mul_nonneg (sub_nonneg.mpr hc) (sub_nonneg.mpr hp)]

/-- The core inequality: if `r` is no higher than A and accepts a place at the same azimuth and
larger tilt than `p`, it accepts `p`. Two linear cases, as in `pair_rayDom`.
No longer theory (W-091, 2026-11-10): it rests on the angle test from A. -/
lemma pair_tiltDom {r p q : Point} (hr : r.2 ≤ 1) (hp : p.2 ≤ 1) (h : TiltDom p q)
    (hq : 0 ≤ pair (fromA r) (fromA q)) : 0 ≤ pair (fromA r) (fromA p) := by
  obtain ⟨c, hc, hqc, hqh⟩ := h
  change 0 ≤ inner ℝ r.1 q.1 + (1 - r.2) * (1 - q.2) at hq
  change 0 ≤ inner ℝ r.1 p.1 + (1 - r.2) * (1 - p.2)
  rw [hqc, real_inner_smul_right] at hq
  have hr' : 0 ≤ 1 - r.2 := by linarith
  have hb : 0 ≤ (1 - r.2) * (1 - p.2) := mul_nonneg hr' (by linarith)
  by_cases ha : 0 ≤ inner ℝ r.1 p.1
  · linarith
  · push_neg at ha
    have h1 : (1 - r.2) * (1 - q.2) ≤ (1 - r.2) * (c * (1 - p.2)) :=
      mul_le_mul_of_nonneg_left hqh hr'
    have h2 : 0 ≤ c * (inner ℝ r.1 p.1 + (1 - r.2) * (1 - p.2)) := by nlinarith
    exact nonneg_of_mul_nonneg_right h2 hc

/-- **Tilt dominance.** At the same azimuth, larger tilt from A opposes everything the smaller
tilt opposes: `TiltDom p p' ⇒ I({p'}) ⊆ I({p})`. -/
theorem exprInterior_tiltDom {p p' : Point} (hp : p.2 ≤ 1) (h : TiltDom p p') :
    exprInterior {p'} ⊆ exprInterior {p} := by
  rintro r ⟨hr, hall⟩
  refine ⟨hr, fun x hx => ?_⟩
  rw [Set.mem_singleton_iff] at hx
  subst hx
  exact pair_tiltDom hr.2.1 hp h (hall p' (Set.mem_singleton p'))

/-- Tilt dominance for sets: if every place of `X` is tilt-dominated by a place of `Y`, then
`I(Y) ⊆ I(X)`. -/
theorem exprInterior_tiltDominated {X Y : Set Point} (hX : ∀ p ∈ X, p.2 ≤ 1)
    (h : TiltDominated X Y) : exprInterior Y ⊆ exprInterior X := by
  rintro r ⟨hr, hall⟩
  refine ⟨hr, fun p hp => ?_⟩
  obtain ⟨q, hq, hpq⟩ := h p hp
  exact pair_tiltDom hr.2.1 (hX p hp) hpq (hall q hq)

/-! ## 2. The cell placement -/

/-- ADDED (TC-020): cells. A place per label and moment; the labels present at each moment;
every place outside the cone and below A's level. No ray field: height and direction may differ
between moments. Identity across moments is the label. -/
structure Cells (Label M : Type*) where
  place : Label → M → Place
  present : M → Set Label
  outside : ∀ l s, (place l s).Outside
  height_lt_one : ∀ l s, (place l s).height < 1

namespace Cells

variable {Label M : Type*} (C : Cells Label M)

/-- The point of cell `l` at moment `s`. -/
def pt (l : Label) (s : M) : Point := toPoint (C.place l s)

/-- The points of the cells present at moment `s`: the configuration projection. -/
def placesAt (s : M) : Set Point := (fun l => C.pt l s) '' C.present s

/-- The points of a chosen set of labels at moment `s`. -/
def placesOfAt (L : Set Label) (s : M) : Set Point := (fun l => C.pt l s) '' L

theorem departure_nonneg (l : Label) (s : M) : 0 ≤ (C.place l s).departure :=
  (C.place l s).departure_nonneg (C.outside l s)

theorem slab_placesAt (s : M) : ∀ p ∈ C.placesAt s, 0 ≤ p.2 ∧ p.2 ≤ 1 := by
  rintro _ ⟨l, -, rfl⟩
  exact (C.place l s).height_mem

theorem below_top_placesAt (s : M) : ∀ p ∈ C.placesAt s, p.2 < 1 := by
  rintro _ ⟨l, -, rfl⟩
  exact C.height_lt_one l s

theorem placesAt_finite (s : M) (h : (C.present s).Finite) : (C.placesAt s).Finite :=
  h.image _

theorem placesAt_subset_cone_iff (s : M) :
    C.placesAt s ⊆ cone ↔ ∀ l ∈ C.present s, (C.place l s).departure = 0 := by
  constructor
  · intro h l hl
    exact (toPoint_mem_cone_iff _ (C.outside l s)).1 (h ⟨l, hl, rfl⟩)
  · rintro h _ ⟨l, hl, rfl⟩
    exact (toPoint_mem_cone_iff _ (C.outside l s)).2 (h l hl)

/-- **T19 on cells.** The share is in `[0, 1]`. -/
theorem iotaE_mem (s : M) : iotaE (C.placesAt s) ∈ Set.Icc (0 : ℝ) 1 :=
  Interior.iotaE_mem _

/-- **T20 on cells.** The interior residual is zero exactly when every present cell has
departure 0. No drawing rule enters. -/
theorem irv_eq_zero_iff (s : M) :
    irv (C.placesAt s) = 0 ↔ ∀ l ∈ C.present s, (C.place l s).departure = 0 := by
  rw [irv, ENNReal.toReal_eq_zero_iff, irvVol_zero_iff _ (C.slab_placesAt s),
    placesAt_subset_cone_iff]
  constructor
  · rintro (h | h)
    · exact h
    · exact absurd h (carved_finite _)
  · intro h; exact Or.inl h

/-- **T20 on cells, positive form.** -/
theorem irv_pos_iff (s : M) :
    0 < irv (C.placesAt s) ↔ ∃ l ∈ C.present s, 0 < (C.place l s).departure := by
  constructor
  · intro h
    by_contra hno
    push_neg at hno
    have h0 : irv (C.placesAt s) = 0 :=
      (C.irv_eq_zero_iff s).2 fun l hl => le_antisymm (hno l hl) (C.departure_nonneg l s)
    rw [h0] at h
    exact lt_irrefl _ h
  · rintro ⟨l, hl, hpos⟩
    refine lt_of_le_of_ne (irv_nonneg _) fun h0 => ?_
    exact hpos.ne' ((C.irv_eq_zero_iff s).1 h0.symm l hl)

/-- **T21 on cells.** One cell carves at most half the cone. -/
theorem share_single_le_half (l : Label) (s : M) : iotaE {C.pt l s} ≤ 1 / 2 :=
  iotaE_single_le_half ⟨(C.place l s).height_mem.1, (C.place l s).height_mem.2⟩

/-- **T21 on cells, exact form.** Because every cell has height below 1, the circle-segment
formula applies on the whole cell domain: the share is `F` of the relative departure. -/
theorem share_single_eq_F (l : Label) (s : M) :
    iotaE {C.pt l s} = F ((C.place l s).departure / (1 - (C.place l s).height)) :=
  interior_share_relDep _ (C.outside l s) (C.height_lt_one l s) (C.departure_nonneg l s)

/-- **T25 on cells.** The certificate: if every cell direction at `s₁` lies in the closed cone of
directions at `s₀`, the interior residual did not rise. This is the ordering that survives with
height and azimuth free. No longer theory (W-091, 2026-11-10): it rests on the angle test from A. -/
theorem irv_certificate {s₀ s₁ : M} (h : C.placesAt s₁ ⊆ Cdir (C.placesAt s₀)) :
    irv (C.placesAt s₁) ≤ irv (C.placesAt s₀) :=
  Interior.irv_certificate h

/-- **Tilt certificate.** If every cell at `s₀` is tilt-dominated by a cell at `s₁`, the interior
residual did not fall. No longer theory (W-091, 2026-11-10): it rests on the angle test from A. -/
theorem irv_le_of_tiltDominated {s₀ s₁ : M}
    (h : TiltDominated (C.placesAt s₀) (C.placesAt s₁)) :
    irv (C.placesAt s₀) ≤ irv (C.placesAt s₁) :=
  irv_le_of_subset (exprInterior_tiltDominated (fun p hp => (C.slab_placesAt s₀ p hp).2) h)

/-- **T29, hull rule, on cells.** Gap zero ⇔ every present cell has departure 0. -/
theorem gap_eq_zero_iff_hull (s : M) (hfin : (C.present s).Finite) :
    gapOf (convexHull ℝ) (C.placesAt s) = 0 ↔
      ∀ l ∈ C.present s, (C.place l s).departure = 0 := by
  have hv := hull_volume_ne_top (C.placesAt_finite s hfin) (C.slab_placesAt s)
  have hne : volume (drawn (convexHull ℝ) (C.placesAt s) \ cone) ≠ ⊤ :=
    ne_top_of_le_ne_top hv (measure_mono Set.diff_subset)
  rw [gapOf_eq _ _ hv, ENNReal.toReal_eq_zero_iff, hull_P3, placesAt_subset_cone_iff]
  constructor
  · rintro (h | h)
    · exact h
    · exact absurd h hne
  · intro h; exact Or.inl h

/-- **T29, shadow rule, on cells.** -/
theorem gap_eq_zero_iff_shadow (s : M) (hfin : (C.present s).Finite) :
    gapOf shadowCl (C.placesAt s) = 0 ↔
      ∀ l ∈ C.present s, (C.place l s).departure = 0 := by
  have hv := shadow_volume_ne_top (C.placesAt_finite s hfin) (C.slab_placesAt s)
  have hne : volume (drawn shadowCl (C.placesAt s) \ cone) ≠ ⊤ :=
    ne_top_of_le_ne_top hv (measure_mono Set.diff_subset)
  rw [gapOf_eq _ _ hv, ENNReal.toReal_eq_zero_iff, shadow_P3, placesAt_subset_cone_iff]
  constructor
  · rintro (h | h)
    · exact h
    · exact absurd h hne
  · intro h; exact Or.inl h

theorem zero_sets_agree_hull (s : M) (hfin : (C.present s).Finite) :
    (gapOf (convexHull ℝ) (C.placesAt s) = 0 ↔ irv (C.placesAt s) = 0) ∧
    (irv (C.placesAt s) = 0 ↔ ∀ l ∈ C.present s, (C.place l s).departure = 0) :=
  ⟨(C.gap_eq_zero_iff_hull s hfin).trans (C.irv_eq_zero_iff s).symm, C.irv_eq_zero_iff s⟩

theorem zero_sets_agree_shadow (s : M) (hfin : (C.present s).Finite) :
    (gapOf shadowCl (C.placesAt s) = 0 ↔ irv (C.placesAt s) = 0) ∧
    (irv (C.placesAt s) = 0 ↔ ∀ l ∈ C.present s, (C.place l s).departure = 0) :=
  ⟨(C.gap_eq_zero_iff_shadow s hfin).trans (C.irv_eq_zero_iff s).symm, C.irv_eq_zero_iff s⟩

theorem gap_nonneg_hull (s : M) (hfin : (C.present s).Finite) :
    0 ≤ gapOf (convexHull ℝ) (C.placesAt s) := by
  rw [gapOf_eq _ _ (hull_volume_ne_top (C.placesAt_finite s hfin) (C.slab_placesAt s))]
  exact ENNReal.toReal_nonneg

/-- Hull rule on cells: the gap is positive exactly when the interior residual is. -/
theorem gap_pos_iff_irv_pos_hull (s : M) (hfin : (C.present s).Finite) :
    0 < gapOf (convexHull ℝ) (C.placesAt s) ↔ 0 < irv (C.placesAt s) := by
  constructor
  · intro h
    exact lt_of_le_of_ne (irv_nonneg _) fun h0 =>
      h.ne' ((C.gap_eq_zero_iff_hull s hfin).2 ((C.irv_eq_zero_iff s).1 h0.symm))
  · intro h
    exact lt_of_le_of_ne (C.gap_nonneg_hull s hfin) fun h0 =>
      h.ne' ((C.irv_eq_zero_iff s).2 ((C.gap_eq_zero_iff_hull s hfin).1 h0.symm))

/-- **T30, hull rule, on cells.** Total gap = outside gap + interior residual. -/
theorem totalGap_hull (s : M) (hfin : (C.present s).Finite) :
    (volume (symmDiff (drawn (convexHull ℝ) (C.placesAt s)) (exprInterior (C.placesAt s)))).toReal
      = gapOf (convexHull ℝ) (C.placesAt s) + irv (C.placesAt s) :=
  totalGap_hull_finite _ (C.placesAt_finite s hfin) (C.slab_placesAt s)

/-- **T30, shadow rule, on cells.** -/
theorem totalGap_shadow (s : M) (hfin : (C.present s).Finite) :
    (volume (symmDiff (drawn shadowCl (C.placesAt s)) (exprInterior (C.placesAt s)))).toReal
      = gapOf shadowCl (C.placesAt s) + irv (C.placesAt s) :=
  totalGap_shadow_finite _ (C.placesAt_finite s hfin) (C.slab_placesAt s)

/-- **T31, hull rule, on cells.** H1's never-zero form has an equivalent interior form. H1 stays
a hypothesis. -/
theorem H1_iff_interior_hull (hS : ∀ s, (C.present s).Finite) :
    ((∀ s, 0 < gapOf (convexHull ℝ) (C.placesAt s)) ↔ ∀ s, 0 < irv (C.placesAt s)) ∧
    ((∀ s, 0 < irv (C.placesAt s)) ↔ ∀ s, ∃ l ∈ C.present s, 0 < (C.place l s).departure) :=
  ⟨forall_congr' fun s => C.gap_pos_iff_irv_pos_hull s (hS s),
    forall_congr' fun s => C.irv_pos_iff s⟩

/-- **Monotone, cell form.** Adding cells at a moment cannot decrease the share. -/
theorem iotaE_mono_at (s : M) {L L' : Set Label} (h : L ⊆ L') :
    iotaE (C.placesOfAt L s) ≤ iotaE (C.placesOfAt L' s) :=
  iotaE_mono (Set.image_mono h)

/-- **Submodular, cell form.** -/
theorem iotaE_submodular_at (s : M) (L L' : Set Label) :
    iotaE (C.placesOfAt (L ∪ L') s) + iotaE (C.placesOfAt (L ∩ L') s) ≤
      iotaE (C.placesOfAt L s) + iotaE (C.placesOfAt L' s) := by
  have h1 : C.placesOfAt (L ∪ L') s = C.placesOfAt L s ∪ C.placesOfAt L' s :=
    Set.image_union _ _ _
  have h2 : C.placesOfAt (L ∩ L') s ⊆ C.placesOfAt L s ∩ C.placesOfAt L' s :=
    Set.image_inter_subset _ _ _
  rw [h1]
  linarith [iotaE_submodular (C.placesOfAt L s) (C.placesOfAt L' s), iotaE_mono h2]

/-- **Redundancy, cell form.** The marginal share of a cell is at most `F` of its relative
departure; the height-below-1 hypothesis is supplied by the cell domain. -/
theorem iotaE_marginal_le_relDep_at (s : M) (L : Set Label) (l : Label) :
    iotaE (C.placesOfAt (L ∪ {l}) s) - iotaE (C.placesOfAt L s) ≤
      F ((C.place l s).departure / (1 - (C.place l s).height)) := by
  have e : C.placesOfAt (L ∪ {l}) s = C.placesOfAt L s ∪ {C.pt l s} := by
    unfold placesOfAt
    rw [Set.image_union, Set.image_singleton]
  rw [e]
  exact iotaE_marginal_le_relDep _ (C.place l s) (C.outside l s) (C.height_lt_one l s)
    (C.departure_nonneg l s)

/-! ### Bookkeeping between two records (ADDED; encoding choices, not ruled) -/

def Ceased (s₀ s₁ : M) (l : Label) : Prop := l ∈ C.present s₀ ∧ l ∉ C.present s₁
def Appeared (s₀ s₁ : M) (l : Label) : Prop := l ∉ C.present s₀ ∧ l ∈ C.present s₁
def Persists (s₀ s₁ : M) (l : Label) : Prop := l ∈ C.present s₀ ∧ l ∈ C.present s₁
/-- Departure bookkeeping: the cell's departure fell. -/
def DrewIn (s₀ s₁ : M) (l : Label) : Prop :=
  (C.place l s₁).departure < (C.place l s₀).departure
def DrewOut (s₀ s₁ : M) (l : Label) : Prop := C.DrewIn s₁ s₀ l
/-- The tangent of a place's tilt from A: distance from the axis over depth below A. -/
def tanTilt (p : Place) : ℝ := p.axisDist / (1 - p.height)
/-- Tilt bookkeeping: the cell's tilt from A rose. -/
def TiltRose (s₀ s₁ : M) (l : Label) : Prop := tanTilt (C.place l s₀) < tanTilt (C.place l s₁)
def TiltFell (s₀ s₁ : M) (l : Label) : Prop := C.TiltRose s₁ s₀ l
/-- Azimuth bookkeeping: the cell's direction around the axis changed. -/
def Turned (s₀ s₁ : M) (l : Label) : Prop :=
  (C.place l s₀).direction ≠ (C.place l s₁).direction
/-- A growth event in the departure sense (the `Placement` encoding's `GrowthEvent`, on cells). -/
def GrowthEventDep (s₀ s₁ : M) : Prop :=
  (∃ l, C.Appeared s₀ s₁ l) ∨ (∃ l, C.Persists s₀ s₁ l ∧ C.DrewOut s₀ s₁ l)
/-- A shrink event in the departure sense. -/
def ShrinkEventDep (s₀ s₁ : M) : Prop :=
  (∃ l, C.Ceased s₀ s₁ l) ∨ (∃ l, C.Persists s₀ s₁ l ∧ C.DrewIn s₀ s₁ l)
/-- A growth event in the tilt sense. -/
def GrowthEventTilt (s₀ s₁ : M) : Prop :=
  (∃ l, C.Appeared s₀ s₁ l) ∨ (∃ l, C.Persists s₀ s₁ l ∧ C.TiltRose s₀ s₁ l)
/-- A shrink event in the tilt sense. -/
def ShrinkEventTilt (s₀ s₁ : M) : Prop :=
  (∃ l, C.Ceased s₀ s₁ l) ∨ (∃ l, C.Persists s₀ s₁ l ∧ C.TiltFell s₀ s₁ l)

end Cells

theorem irv_lt_of_iotaE_lt {X Y : Set Point} (h : iotaE X < iotaE Y) : irv X < irv Y := by
  unfold iotaE at h
  exact (div_lt_div_iff_of_pos_right (by positivity)).1 h

/-! ## 3. Volumes used by the witnesses -/

/-- Volume of a solid whose slice at height `z ∈ [0,1]` is the closed disc of radius `r z`
centred at `c z`. The centred case is `Obelisk.volume_slices`. -/
theorem volume_slices_shifted (r : ℝ → ℝ) (c : ℝ → Plane) (hr : Continuous r)
    (hc : Continuous c) (hr0 : ∀ z ∈ Set.Icc (0 : ℝ) 1, 0 ≤ r z) :
    volume {p : Point | 0 ≤ p.2 ∧ p.2 ≤ 1 ∧ ‖p.1 - c p.2‖ ≤ r p.2} =
      ENNReal.ofReal (∫ z in (0 : ℝ)..1, r z ^ 2 * π) := by
  have hmeas : MeasurableSet {p : Point | 0 ≤ p.2 ∧ p.2 ≤ 1 ∧ ‖p.1 - c p.2‖ ≤ r p.2} := by
    apply IsClosed.measurableSet
    simp only [Set.setOf_and]
    apply IsClosed.inter (isClosed_le continuous_const continuous_snd)
    apply IsClosed.inter (isClosed_le continuous_snd continuous_const)
    exact isClosed_le (continuous_fst.sub (hc.comp continuous_snd)).norm (hr.comp continuous_snd)
  rw [Measure.volume_eq_prod, Measure.prod_apply_symm hmeas]
  have hslice : ∀ z : ℝ, (fun x : Plane => (x, z)) ⁻¹'
      {p : Point | 0 ≤ p.2 ∧ p.2 ≤ 1 ∧ ‖p.1 - c p.2‖ ≤ r p.2} =
      if z ∈ Set.Icc (0 : ℝ) 1 then Metric.closedBall (c z) (r z) else ∅ := by
    intro z
    ext x
    by_cases hz : z ∈ Set.Icc (0 : ℝ) 1
    · simp [hz, hz.1, hz.2, dist_eq_norm]
    · simp only [Set.mem_Icc, not_and_or, not_le] at hz
      simp only [Set.mem_preimage, Set.mem_setOf_eq, Set.mem_Icc]
      rcases hz with hz | hz <;> simp [not_le.mpr hz]
  simp_rw [hslice]
  have : (fun z : ℝ => volume (if z ∈ Set.Icc (0 : ℝ) 1 then
      Metric.closedBall (c z) (r z) else ∅)) =
      Set.indicator (Set.Icc (0 : ℝ) 1) (fun z => ENNReal.ofReal (r z ^ 2 * π)) := by
    funext z
    by_cases hz : z ∈ Set.Icc (0 : ℝ) 1
    · simp only [hz, ite_true, Set.indicator_of_mem, EuclideanSpace.volume_closedBall_fin_two]
      rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (hr0 z hz)]
    · simp [hz]
  rw [this, lintegral_indicator measurableSet_Icc]
  rw [intervalIntegral.integral_of_le zero_le_one, ← integral_Icc_eq_integral_Ioc]
  rw [ofReal_integral_eq_lintegral_ofReal]
  · exact (hr.pow 2 |>.mul continuous_const).integrableOn_Icc
  · exact Filter.Eventually.of_forall fun z => by positivity

/-- The slab solid whose slice at height `z` is the disc of radius `(1 + a) - z` about the axis:
a convex tube around the cone with slack `a`. -/
def coneTube (a : ℝ) : Set Point := {p | 0 ≤ p.2 ∧ p.2 ≤ 1 ∧ ‖p.1‖ ≤ (1 + a) - p.2}

theorem convex_coneTube (a : ℝ) : Convex ℝ (coneTube a) := by
  intro p hp q hq s t hs ht hst
  obtain ⟨hp0, hp1, hpx⟩ := hp
  obtain ⟨hq0, hq1, hqx⟩ := hq
  have e2 : (s • p + t • q).2 = s * p.2 + t * q.2 := by simp
  have e1 : (s • p + t • q).1 = s • p.1 + t • q.1 := by simp
  have hn : ‖s • p.1 + t • q.1‖ ≤ s * ‖p.1‖ + t * ‖q.1‖ := by
    calc ‖s • p.1 + t • q.1‖ ≤ ‖s • p.1‖ + ‖t • q.1‖ := norm_add_le _ _
      _ = s * ‖p.1‖ + t * ‖q.1‖ := by
        rw [norm_smul, norm_smul, Real.norm_of_nonneg hs, Real.norm_of_nonneg ht]
  have h1 : s * ‖p.1‖ ≤ s * ((1 + a) - p.2) := mul_le_mul_of_nonneg_left hpx hs
  have h2 : t * ‖q.1‖ ≤ t * ((1 + a) - q.2) := mul_le_mul_of_nonneg_left hqx ht
  have h3 : s * ((1 + a) - p.2) + t * ((1 + a) - q.2) = (1 + a) - (s * p.2 + t * q.2) := by
    linear_combination (1 + a) * hst
  refine ⟨?_, ?_, ?_⟩
  · rw [e2]; positivity
  · rw [e2]; nlinarith
  · rw [e1, e2]; linarith

theorem volume_coneTube (a : ℝ) (ha : 0 ≤ a) :
    volume (coneTube a) = ENNReal.ofReal (π * (a ^ 2 + a + 1 / 3)) := by
  have hv := volume_slices (fun z => (1 + a) - z) (continuous_const.sub continuous_id) ?_
  · rw [show coneTube a =
        {p : Point | 0 ≤ p.2 ∧ p.2 ≤ 1 ∧ ‖p.1‖ ≤ (fun z => (1 + a) - z) p.2} from rfl, hv]
    congr 1
    have h := intervalIntegral.integral_comp_sub_left (fun x : ℝ => x ^ 2) (a := 0) (b := 1)
      (1 + a)
    simp only [sub_zero, add_sub_cancel_left] at h
    simp only [intervalIntegral.integral_mul_const]
    rw [h, integral_pow]
    ring
  · intro z hz; linarith [hz.2]

/-- The oblique solid cone inscribed in the hull of the cone and the point `(3, 0, 0)`: at height
`z` the disc of radius `(2/5)(1 - z)` centred at `(3/2)(1 - z)` along the global direction. -/
def obliqueCone : Set Point :=
  {p | 0 ≤ p.2 ∧ p.2 ≤ 1 ∧
    ‖p.1 - (1 - p.2) • ((3 / 2 : ℝ) • dirVec globalDir)‖ ≤ (2 / 5) * (1 - p.2)}

theorem volume_obliqueCone : volume obliqueCone = ENNReal.ofReal (4 * π / 75) := by
  have hv := volume_slices_shifted (fun z => (2 / 5) * (1 - z))
    (fun z => (1 - z) • ((3 / 2 : ℝ) • dirVec globalDir))
    (continuous_const.mul (continuous_const.sub continuous_id))
    ((continuous_const.sub continuous_id).smul continuous_const) ?_
  · rw [show obliqueCone = {p : Point | 0 ≤ p.2 ∧ p.2 ≤ 1 ∧
        ‖p.1 - (fun z => (1 - z) • ((3 / 2 : ℝ) • dirVec globalDir)) p.2‖ ≤
          (fun z => (2 / 5) * (1 - z)) p.2} from rfl, hv]
    congr 1
    have e : (fun z : ℝ => ((2 / 5) * (1 - z)) ^ 2 * π) =
        fun z => (4 / 25 * π) * (1 - z) ^ 2 := by
      funext z; ring
    rw [e, intervalIntegral.integral_const_mul]
    have h := intervalIntegral.integral_comp_sub_left (fun x : ℝ => x ^ 2) (a := 0) (b := 1) 1
    simp only [sub_zero, sub_self] at h
    rw [h, integral_pow]
    ring
  · intro z hz; nlinarith [hz.2]

/-! ## 4. The single-cell move `(3,0,0) → (0.05,0,0.99)` -/

/-- The start place: height 0, global direction, distance 3 from the axis (departure 2,
tilt `arctan 3`). -/
def cellP : Place := ⟨0, globalDir, 3, ⟨le_refl 0, zero_le_one⟩, by norm_num⟩

/-- The end place: height `99/100`, global direction, distance `1/20` from the axis
(departure `1/25`, relative departure 4, tilt `arctan 5`). -/
def cellP' : Place := ⟨99 / 100, globalDir, 1 / 20, ⟨by norm_num, by norm_num⟩, by norm_num⟩

lemma cellP_outside : cellP.Outside := by
  refine ⟨?_, ?_⟩
  · show coneRadius 0 ≤ 3
    unfold coneRadius; norm_num
  · rintro ⟨h1, -⟩
    norm_num [cellP] at h1

lemma cellP'_outside : cellP'.Outside := by
  refine ⟨?_, ?_⟩
  · show coneRadius (99 / 100) ≤ 1 / 20
    unfold coneRadius; norm_num
  · rintro ⟨h1, -⟩
    norm_num [cellP'] at h1

lemma cellP_dep : cellP.departure = 2 := by norm_num [Place.departure, coneRadius, cellP]

lemma cellP'_dep : cellP'.departure = 1 / 25 := by
  norm_num [Place.departure, coneRadius, cellP']

/-- Interior share at the start: `F 2`. -/
theorem share_cellP : iotaE {toPoint cellP} = F 2 := by
  rw [interior_share_relDep cellP cellP_outside (by norm_num [cellP])
    (by rw [cellP_dep]; norm_num), cellP_dep]
  norm_num [cellP]

/-- Interior share at the end: `F 4`. -/
theorem share_cellP' : iotaE {toPoint cellP'} = F 4 := by
  rw [interior_share_relDep cellP' cellP'_outside (by norm_num [cellP'])
    (by rw [cellP'_dep]; norm_num), cellP'_dep]
  norm_num [cellP']

/-- The share rises along the move. -/
theorem share_rises : iotaE {toPoint cellP} < iotaE {toPoint cellP'} := by
  rw [share_cellP, share_cellP']
  exact strictMonoOn_F (Set.mem_Ici.mpr (by norm_num)) (Set.mem_Ici.mpr (by norm_num))
    (by norm_num)

/-- The hull of the cone and the end point lies in the tube of slack `1/25`. -/
theorem hull_cellP'_subset : drawn (convexHull ℝ) {toPoint cellP'} ⊆ coneTube (1 / 25) := by
  unfold drawn
  apply convexHull_min _ (convex_coneTube _)
  rintro p (hp | hp)
  · rw [Set.mem_singleton_iff] at hp
    subst hp
    refine ⟨?_, ?_, ?_⟩
    · show (0 : ℝ) ≤ cellP'.height
      norm_num [cellP']
    · show cellP'.height ≤ 1
      norm_num [cellP']
    · show ‖(toPoint cellP').1‖ ≤ (1 + 1 / 25) - cellP'.height
      rw [toPoint_axisDist]
      norm_num [cellP']
  · obtain ⟨h0, h1, hx⟩ := hp
    exact ⟨h0, h1, by linarith⟩

/-- Hull gap at the end: at most `26π/625 ≈ 0.131`. -/
theorem hull_gap_cellP'_le : gapOf (convexHull ℝ) {toPoint cellP'} ≤ π * (26 / 625) := by
  unfold gapOf
  have hmono : volume (drawn (convexHull ℝ) {toPoint cellP'}) ≤ volume (coneTube (1 / 25)) :=
    measure_mono hull_cellP'_subset
  rw [volume_coneTube _ (by norm_num)] at hmono
  have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top hmono
  rw [ENNReal.toReal_ofReal (by positivity)] at h
  linarith

/-- Every point of the oblique cone is a convex combination of a cone point and the start
point, so it lies in the hull drawing of the start. -/
theorem obliqueCone_subset_hull : obliqueCone ⊆ drawn (convexHull ℝ) {toPoint cellP} := by
  rintro p ⟨h0, h1, hx⟩
  set h := p.2 with hh
  set v : Plane := (3 / 2 : ℝ) • dirVec globalDir with hv
  have ht : (0 : ℝ) < 1 - (1 - h) / 2 := by linarith
  -- the cone point
  set c : Point := ((1 / (1 - (1 - h) / 2)) • (p.1 - (1 - h) • v), h / (1 - (1 - h) / 2)) with hc
  have hc_cone : c ∈ cone := by
    refine ⟨?_, ?_, ?_⟩
    · show (0 : ℝ) ≤ h / (1 - (1 - h) / 2)
      positivity
    · show h / (1 - (1 - h) / 2) ≤ 1
      rw [div_le_one ht]; linarith
    · show ‖(1 / (1 - (1 - h) / 2)) • (p.1 - (1 - h) • v)‖ ≤ 1 - h / (1 - (1 - h) / 2)
      rw [norm_smul, Real.norm_of_nonneg (by positivity)]
      rw [show (1 : ℝ) - h / (1 - (1 - h) / 2) = ((1 - h) / 2) / (1 - (1 - h) / 2) by
        rw [eq_div_iff ht.ne', sub_mul, div_mul_cancel₀ _ ht.ne']; ring]
      rw [one_div_mul_eq_div, div_le_div_iff_of_pos_right ht]
      linarith
  have hP : toPoint cellP ∈ ({toPoint cellP} : Set Point) ∪ cone :=
    Set.mem_union_left _ (Set.mem_singleton _)
  have hcm : c ∈ ({toPoint cellP} : Set Point) ∪ cone := Set.mem_union_right _ hc_cone
  apply segment_subset_convexHull hcm hP
  refine ⟨1 - (1 - h) / 2, (1 - h) / 2, by linarith, by linarith, by ring, ?_⟩
  apply Prod.ext
  · show (1 - (1 - h) / 2) • ((1 / (1 - (1 - h) / 2)) • (p.1 - (1 - h) • v)) +
      ((1 - h) / 2) • (cellP.axisDist • dirVec cellP.direction) = p.1
    rw [smul_smul, mul_one_div_cancel ht.ne', one_smul]
    have : ((1 - h) / 2) • (cellP.axisDist • dirVec cellP.direction) = (1 - h) • v := by
      rw [hv, smul_smul, smul_smul]
      congr 1
      show (1 - h) / 2 * (3 : ℝ) = (1 - h) * (3 / 2)
      ring
    rw [this, sub_add_cancel]
  · show (1 - (1 - h) / 2) * (h / (1 - (1 - h) / 2)) + ((1 - h) / 2) * cellP.height = h
    rw [mul_div_cancel₀ _ ht.ne']
    norm_num [cellP]

/-- The oblique cone meets the cone only at the apex. -/
theorem obliqueCone_inter_cone_subset : obliqueCone ∩ cone ⊆ {apexPt} := by
  rintro p ⟨⟨-, h1, hx⟩, hpc⟩
  obtain ⟨-, -, hpx⟩ := hpc
  have hnv : ‖(1 - p.2) • ((3 / 2 : ℝ) • dirVec globalDir)‖ = (3 / 2) * (1 - p.2) := by
    rw [norm_smul, norm_smul, norm_dirVec, Real.norm_of_nonneg (by linarith),
      Real.norm_of_nonneg (by norm_num)]
    ring
  have htri := norm_sub_le_norm_sub_add_norm_sub ((1 - p.2) • ((3 / 2 : ℝ) • dirVec globalDir))
    p.1 0
  rw [sub_zero, sub_zero, norm_sub_rev] at htri
  have htop : p.2 = 1 := by
    by_contra hne
    have hlt : p.2 < 1 := lt_of_le_of_ne h1 hne
    linarith
  have hx0 : p.1 = 0 := by
    rw [htop] at hpx
    simp only [sub_self] at hpx
    exact norm_le_zero_iff.mp hpx
  rw [Set.mem_singleton_iff]
  exact Prod.ext hx0 htop

theorem obliqueCone_isClosed : IsClosed obliqueCone := by
  simp only [obliqueCone, Set.setOf_and]
  apply IsClosed.inter (isClosed_le continuous_const continuous_snd)
  apply IsClosed.inter (isClosed_le continuous_snd continuous_const)
  exact isClosed_le (continuous_fst.sub ((continuous_const.sub continuous_snd).smul
    continuous_const)).norm (continuous_const.mul (continuous_const.sub continuous_snd))

theorem volume_apex : volume ({apexPt} : Set Point) = 0 := by
  show volume ({((0 : Plane), (1 : ℝ))} : Set Point) = 0
  rw [← Set.singleton_prod_singleton, Measure.volume_eq_prod, Measure.prod_prod,
    Real.volume_singleton, mul_zero]

/-- Hull gap at the start: at least `4π/75 ≈ 0.168`. -/
theorem hull_gap_cellP_ge : 4 * π / 75 ≤ gapOf (convexHull ℝ) {toPoint cellP} := by
  have hslab : ∀ p ∈ ({toPoint cellP} : Set Point), 0 ≤ p.2 ∧ p.2 ≤ 1 := by
    intro p hp
    rw [Set.mem_singleton_iff] at hp
    subst hp
    exact cellP.height_mem
  have hfin := hull_volume_ne_top (Set.finite_singleton _) hslab
  rw [gapOf_eq _ _ hfin]
  have hsub : obliqueCone \ cone ⊆ drawn (convexHull ℝ) {toPoint cellP} \ cone :=
    Set.diff_subset_diff_left obliqueCone_subset_hull
  have hnull : volume (obliqueCone ∩ cone) = 0 :=
    measure_mono_null obliqueCone_inter_cone_subset volume_apex
  have hdiff : volume (obliqueCone \ cone) = volume obliqueCone := by
    rw [← Set.diff_self_inter, measure_diff_null hnull]
  have hle : volume obliqueCone ≤ volume (drawn (convexHull ℝ) {toPoint cellP} \ cone) := by
    rw [← hdiff]; exact measure_mono hsub
  rw [volume_obliqueCone] at hle
  have := ENNReal.toReal_mono (ne_top_of_le_ne_top hfin (measure_mono Set.diff_subset)) hle
  rwa [ENNReal.toReal_ofReal (by positivity)] at this

/-- **The T28 witness, point form.** One cell, one move, no appearance or cessation: the interior
share rises while the hull gap falls. The two residuals move strictly opposite without a mixed
window. -/
theorem cell_move_share_rises_hull_gap_falls :
    iotaE {toPoint cellP} < iotaE {toPoint cellP'} ∧
    gapOf (convexHull ℝ) {toPoint cellP'} < gapOf (convexHull ℝ) {toPoint cellP} := by
  refine ⟨share_rises, ?_⟩
  have h1 := hull_gap_cellP'_le
  have h2 := hull_gap_cellP_ge
  have hpi := Real.pi_pos
  linarith

/-- One labelled cell at two moments: `cellP` at `false`, `cellP'` at `true`. -/
def moveModel : Cells Unit Bool where
  place := fun _ s => match s with
    | false => cellP
    | true => cellP'
  present := fun _ => Set.univ
  outside := by
    intro _ s
    cases s
    · exact cellP_outside
    · exact cellP'_outside
  height_lt_one := by
    intro _ s
    cases s
    · show cellP.height < 1
      norm_num [cellP]
    · show cellP'.height < 1
      norm_num [cellP']

theorem moveModel_placesAt (s : Bool) :
    moveModel.placesAt s = {toPoint (moveModel.place () s)} := by
  ext p
  constructor
  · rintro ⟨l, -, rfl⟩
    cases l
    exact Set.mem_singleton _
  · intro hp
    rw [Set.mem_singleton_iff] at hp
    subst hp
    exact ⟨(), Set.mem_univ _, rfl⟩

theorem moveModel_share_start : iotaE (moveModel.placesAt false) = F 2 := by
  rw [moveModel_placesAt]; exact share_cellP

theorem moveModel_share_end : iotaE (moveModel.placesAt true) = F 4 := by
  rw [moveModel_placesAt]; exact share_cellP'

/-- Non-vacuity: the cell model has a positive interior residual at both moments. -/
theorem moveModel_irv_pos : 0 < irv (moveModel.placesAt false) ∧ 0 < irv (moveModel.placesAt true) := by
  constructor
  · exact (moveModel.irv_pos_iff false).2 ⟨(), Set.mem_univ _, by
      show (0 : ℝ) < cellP.departure
      rw [cellP_dep]; norm_num⟩
  · exact (moveModel.irv_pos_iff true).2 ⟨(), Set.mem_univ _, by
      show (0 : ℝ) < cellP'.departure
      rw [cellP'_dep]; norm_num⟩

theorem moveModel_irv_rises : irv (moveModel.placesAt false) < irv (moveModel.placesAt true) := by
  apply irv_lt_of_iotaE_lt
  rw [moveModel_share_start, moveModel_share_end]
  exact strictMonoOn_F (Set.mem_Ici.mpr (by norm_num)) (Set.mem_Ici.mpr (by norm_num))
    (by norm_num)

theorem moveModel_not_appeared : ¬ moveModel.Appeared false true () :=
  fun h => h.1 (Set.mem_univ _)

theorem moveModel_not_ceased : ¬ moveModel.Ceased false true () :=
  fun h => h.2 (Set.mem_univ _)

theorem moveModel_drewIn : moveModel.DrewIn false true () := by
  show cellP'.departure < cellP.departure
  rw [cellP_dep, cellP'_dep]; norm_num

theorem moveModel_not_drewOut : ¬ moveModel.DrewOut false true () := by
  show ¬ (cellP.departure < cellP'.departure)
  rw [cellP_dep, cellP'_dep]; norm_num

theorem moveModel_tiltRose : moveModel.TiltRose false true () := by
  show Cells.tanTilt cellP < Cells.tanTilt cellP'
  unfold Cells.tanTilt
  norm_num [cellP, cellP']

theorem moveModel_not_tiltFell : ¬ moveModel.TiltFell false true () := by
  show ¬ (Cells.tanTilt cellP' < Cells.tanTilt cellP)
  unfold Cells.tanTilt
  norm_num [cellP, cellP']

theorem moveModel_gap_falls :
    gapOf (convexHull ℝ) (moveModel.placesAt true) < gapOf (convexHull ℝ) (moveModel.placesAt false) := by
  rw [moveModel_placesAt, moveModel_placesAt]
  exact cell_move_share_rises_hull_gap_falls.2

/-- **T24 fails for cells under departure bookkeeping.** The interior residual rises on a window
with no appearance and no outward move: the only persisting cell drew in. -/
theorem cell_departure_bookkeeping_fails :
    ¬ moveModel.GrowthEventDep false true ∧ moveModel.DrewIn false true () ∧
    irv (moveModel.placesAt false) < irv (moveModel.placesAt true) := by
  refine ⟨?_, moveModel_drewIn, moveModel_irv_rises⟩
  rintro (⟨l, h⟩ | ⟨l, -, h⟩)
  · cases l; exact moveModel_not_appeared h
  · cases l; exact moveModel_not_drewOut h

/-- **T27 fails for cells under tilt bookkeeping (hull rule).** The hull gap falls on a window
with no cessation and no tilt fall: the only persisting cell's tilt rose. -/
theorem cell_tilt_bookkeeping_fails_hull :
    ¬ moveModel.ShrinkEventTilt false true ∧ moveModel.TiltRose false true () ∧
    gapOf (convexHull ℝ) (moveModel.placesAt true) <
      gapOf (convexHull ℝ) (moveModel.placesAt false) := by
  refine ⟨?_, moveModel_tiltRose, moveModel_gap_falls⟩
  rintro (⟨l, h⟩ | ⟨l, -, h⟩)
  · cases l; exact moveModel_not_ceased h
  · cases l; exact moveModel_not_tiltFell h

/-- **T28 fails for cells (hull rule).** The two residuals move strictly opposite on a window
that has no growth event in the departure sense and no shrink event in the tilt sense: one cell,
one move, no appearance, no cessation. -/
theorem cell_residuals_oppose_single :
    irv (moveModel.placesAt false) < irv (moveModel.placesAt true) ∧
    gapOf (convexHull ℝ) (moveModel.placesAt true) <
      gapOf (convexHull ℝ) (moveModel.placesAt false) ∧
    ¬ moveModel.GrowthEventDep false true ∧ ¬ moveModel.ShrinkEventTilt false true :=
  ⟨moveModel_irv_rises, moveModel_gap_falls, cell_departure_bookkeeping_fails.1,
    cell_tilt_bookkeeping_fails_hull.1⟩

/-! ## 5. The azimuth turn (D1: azimuth "Can change")

Note 2026-11-11 (agent-written, seal, tracker #132): "Can change" (W-024) is withdrawn by W-090,
"yes, cell is "a fixed place"." (TC-035). This section turns a cell between moments, a basis since
withdrawn; it stands as mathematics under that assumption. -/

/-- Two labelled cells at two moments. Cell `false` stays at `plA`; cell `true` turns from
`wSame` (same azimuth as `plA`) to `wOpp` (opposite azimuth), at unchanged height, distance and
departure. -/
def turnModel : Cells Bool Bool where
  place := fun l s => match l, s with
    | false, _ => plA
    | true, false => wSame
    | true, true => wOpp
  present := fun _ => Set.univ
  outside := by
    intro l s
    cases l <;> cases s
    · exact plA_outside
    · exact plA_outside
    · exact wSame_outside
    · exact wOpp_outside
  height_lt_one := by
    intro l s
    cases l <;> cases s
    · show plA.height < 1; norm_num [plA]
    · show plA.height < 1; norm_num [plA]
    · show wSame.height < 1; norm_num [wSame]
    · show wOpp.height < 1; norm_num [wOpp]

theorem turnModel_placesAt_false : turnModel.placesAt false = {toPoint plA, toPoint wSame} := by
  ext p
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨l, -, rfl⟩
    cases l
    · exact Or.inl rfl
    · exact Or.inr rfl
  · rintro (rfl | rfl)
    · exact ⟨false, Set.mem_univ _, rfl⟩
    · exact ⟨true, Set.mem_univ _, rfl⟩

theorem turnModel_placesAt_true : turnModel.placesAt true = {toPoint plA, toPoint wOpp} := by
  ext p
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨l, -, rfl⟩
    cases l
    · exact Or.inl rfl
    · exact Or.inr rfl
  · rintro (rfl | rfl)
    · exact ⟨false, Set.mem_univ _, rfl⟩
    · exact ⟨true, Set.mem_univ _, rfl⟩

theorem turnModel_irv_rises : irv (turnModel.placesAt false) < irv (turnModel.placesAt true) := by
  apply irv_lt_of_iotaE_lt
  rw [turnModel_placesAt_false, turnModel_placesAt_true, witness_joint_same, witness_joint_opp]
  linarith [F_one_pos]

theorem turnModel_turned : turnModel.Turned false true true := by
  show wSame.direction ≠ wOpp.direction
  show globalDir ≠ localDir
  unfold globalDir localDir
  rw [Real.Angle.coe_zero]
  exact Real.Angle.pi_ne_zero.symm

/-- **T24 fails for cells once azimuth is free.** The interior residual rises with no appearance,
no cessation, no change of height, departure or tilt: one cell turned. -/
theorem cell_turn_raises_irv :
    (∀ l, ¬ turnModel.Appeared false true l) ∧ (∀ l, ¬ turnModel.Ceased false true l) ∧
    (∀ l, (turnModel.place l false).height = (turnModel.place l true).height) ∧
    (∀ l, (turnModel.place l false).departure = (turnModel.place l true).departure) ∧
    (∀ l, ¬ turnModel.TiltRose false true l) ∧ (∀ l, ¬ turnModel.TiltFell false true l) ∧
    turnModel.Turned false true true ∧
    irv (turnModel.placesAt false) < irv (turnModel.placesAt true) := by
  refine ⟨fun l h => h.1 (Set.mem_univ _), fun l h => h.2 (Set.mem_univ _), ?_, ?_, ?_, ?_,
    turnModel_turned, turnModel_irv_rises⟩
  · intro l; cases l
    · rfl
    · show wSame.height = wOpp.height; norm_num [wSame, wOpp]
  · intro l; cases l
    · rfl
    · show wSame.departure = wOpp.departure; rw [wSame_dep, wOpp_dep]
  · intro l; cases l
    · show ¬ (Cells.tanTilt plA < Cells.tanTilt plA); exact lt_irrefl _
    · show ¬ (Cells.tanTilt wSame < Cells.tanTilt wOpp)
      unfold Cells.tanTilt; norm_num [wSame, wOpp]
  · intro l; cases l
    · show ¬ (Cells.tanTilt plA < Cells.tanTilt plA); exact lt_irrefl _
    · show ¬ (Cells.tanTilt wOpp < Cells.tanTilt wSame)
      unfold Cells.tanTilt; norm_num [wSame, wOpp]

end

end ObeliskV1.Interior
