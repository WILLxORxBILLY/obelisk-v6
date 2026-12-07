import ObeliskV6.Analysis.V1.NeverRaisesInstances

/-! **Carried into v6** from obelisk v1 (GitHub `obelisk-theory`), `theory/proofs/lean/Obelisk/Heredity.lean` at main `3a067ad6` (contained in obelisk-theory main `6eb1683`); Lean 4.34. Namespace `Obelisk` is renamed `ObeliskV1`; imports point here. Proofs unchanged except local fixes for Lean 4.36 and the Physlib Mathlib. Quotations of the owner inside comments are replaced by a marker; the words stay in the source repository. v1 has its own geometry; nothing here is stated on the primitives of `Obelisk/Primitives.lean`. Record labels (W-, TC-, R-, S-) are v1's. -/


/-!
# Covered cells add nothing: heredity of the tent, the sector and the sweep (tracker #51)

**Note 2026-11-11 (agent-written, seal, MUST-DO item 17, tracker #132).** TC-032
(`theory/changes/TC-032-archive-tent-and-envelope-measure.md`, applied 2026-11-10) archived the tent
and the drawing rules that had been landed on as the basis for drawing the envelope: they are no
longer part of the theory and are kept as a historical artifact. Will: [the owner's words; kept in the source repository] (W-086); and, on the scope, [the owner's words; kept in the source repository] (W-087). Its instances are for the archived
drawings (`shadowOf_*`, `Sec_*`, `sweep_*`), and `droppedAt` and `keptCells` encode the package's
covered-cell step for those drawings. The general union-rule results (`unionRule_insert_of_covered`,
`unionRule_keptCells`, `coneUnion_hereditary`) are stated for any union rule and name none. L3, V,
the State Law and the residual volume are not touched by TC-032 (W-087). The results in this file
stand as mathematics and as history, not as theory; this note changes no statement, definition or
proof.

**Note, 2026-11-10 (agent-written; Claude Code session 62d1a55c; TC-036, W-091).** The angle test
from A (the pairing measured from A, `Interior.pair` on `Interior.fromA`; "opposes", `Interior.Opp`;
the dual interior, `Interior.exprInterior` and `Interior.dual`; and what is built on them) left the
theory on 2026-11-10. Will: [the owner's words; kept in the source repository] (W-091; `theory/changes/TC-036-angle-test-from-a-out.md`). The results in this file stand
as mathematics and as history, not as theory; this note changes no statement, definition or proof.

*Rest on the angle test:* the sector results only (`Sec_cone`, `not_mem_Sec_self_of_not_mem_slab`,
`above_apex_not_self`, `Sec_insert_covered`, `volume_Sec_insert_covered`, `Sec_replace_covered`,
`volume_Sec_replace_covered`, `Sec_keptCells`, `volume_Sec_keptCells`, `Sec_towardA_subset`,
`volume_Sec_towardA_le`). *Do not rest on it:* the general union-rule results and the tent and sweep
results (`unionRule_insert_of_covered`, `droppedAt`, `keptCells`, `coneUnion_hereditary`,
`exists_kept_above`, `shadowOf_*`, `sweep_*`, `towardA_mem_of_starConvex`; 25 declarations).

The sector drawing `CellRules.Sec` is built on `Interior.Cdir`, which is defined by the pairing's
sign, so every result about `Sec` rests on the angle test even where its statement does not name the
pairing.

Where text below calls any of this ruled, approved, adopted, core or theory, it records the status
before 2026-11-10.

The package's `obelisk.regions.essential` (`package/src/obelisk/regions.py`, module docstring
[the owner's words; kept in the source repository]) drops every cell that lies in another cell's region before integrating, on the
ground that [the owner's words; kept in the source repository]. This module states in Lean what that step uses
and proves it for the three candidate drawings `WeekFacts.lean` names (tent = `shadowOf`,
sector = `Sec`, Minkowski sweep = `sweep`).

**Status.** Candidate-rule facts with proof status only. Nothing here is a Will ruling, adopts a
definition, or selects a drawing rule (the rule is not selected; the tent is a testing default
only, W-031). ADDED names (encoding choices, adopted by no build): `droppedAt`, `keptCells`,
which encode the package's `_covered_flags` / `essential` selection exactly as written there
(an application-side rule: it is motivated by the package's integrator, not by theory).

Already in Lean before this module, and **not restated** here (the brief's items 1 and 2):
`shadowOf_hereditary` (`Hereditary shadowOf`: each place lies in its own tent, and a place in a
tent has its tent inside it), `shadowOf_cone`, `Sec_hereditary` (the inclusion half only,
unconditional: no slab hypothesis), `Sec_subset_cone`, `mem_Sec_self` (the self-membership half,
needs the slab), `sweep_hereditary` (inclusion half), `sweep_cone` (all in `CellRules.lean` /
`WeekFacts.lean`), and the relative forms `shadowOf_hW`, `Sec_hW`, `sweep_hW`
(`NeverRaisesInstances.lean`). The predicate `Hereditary` (CellRules.lean) demands both halves; it
holds for the tent everywhere, and for the sector and the sweep only on the slab.

Contents:

1. Domain. `Sec_cone`, `sweep_cone'` (the brief's `∀ q ∈ cone` form, aliases). Off the slab the
   self-membership half of `Hereditary` fails for the sector and the sweep: a place off the slab is
   not in its own sector or sweep (`not_mem_Sec_self_of_not_mem_slab`,
   `not_mem_sweep_self_of_not_mem_slab`, witness `above_apex_not_self`), so `Hereditary Sec` and
   `Hereditary sweep` fail there; the inclusion half (`Sec_hereditary`, `sweep_hereditary`) holds
   for all places.
2. One covered cell. General: `unionRule_insert_of_covered` (adding a cell that lies in the cone
   or in another listed cell's region leaves the drawn region unchanged). Instances, set and
   volume: `shadowOf_insert_covered`, `Sec_insert_covered`, `sweep_insert_covered`,
   `volume_shadowOf_insert_covered`, `volume_Sec_insert_covered`, `volume_sweep_insert_covered`;
   the brief's replacement form `shadowOf_replace_covered`, `Sec_replace_covered`,
   `sweep_replace_covered` (with volume forms).
3. The package's whole selection. `unionRule_keptCells` (general: for finitely many cells indexed
   `0, …, n−1`, dropping every cell the package's `_covered_flags` marks as covered, and every
   cell in the closed cone, leaves the drawn region unchanged; the package itself refuses cells
   strictly inside the cone and leaves out cells on its surface, both covered by leaving out the
   closed cone), with instances `shadowOf_keptCells`,
   `Sec_keptCells`, `sweep_keptCells` and their volume forms. The tie rule for mutual coverage is
   encoded as the package writes it.
4. Along a ray from A (a set-level consequence only): moving a cell toward A along its ray never
   enlarges its region (`shadowOf_towardA_subset`, `Sec_towardA_subset`, `sweep_towardA_subset`),
   hence its one-cell gap is non-decreasing in the distance from A. The **strict** increase of
   the tent's and the sweep's one-cell gap (the W-021 criterion) is **not attempted**: Lean has no
   closed form for an elevated cell's one-cell gap (`CellRules.lean` §5; `WeekFacts.lean` §6).

**Encoding notes.** The package's tolerances (`tol = 1e-10` in the membership tests, `1e-12` in
`in_cone`), its snapping of near-surface places (`snap_to_surface`) and its golden-section
membership search are not in Lean: Lean uses exact membership. Cells are indexed by `Fin n` (the
package's list order). The package's list may repeat a place; Lean follows the list, as a check of
the package's selection, and takes no position on whether two cells may share a point (open in
Will's words: [the owner's words; kept in the source repository], TC-020). The drawn region is the same whichever repeat is kept.
-/

namespace ObeliskV1.Interior

open MeasureTheory ObeliskV1

noncomputable section

/-! ## 1. Domain of the heredity data -/

/-- The brief's form of `Sec_subset_cone`: a cone place's sector stays in the cone. -/
theorem Sec_cone : ∀ q ∈ cone, Sec q ⊆ cone := fun _ hq => Sec_subset_cone hq

/-- The brief's form of `sweep_cone`. -/
theorem sweep_cone' : ∀ q ∈ cone, sweep q ⊆ cone := fun _ hq => sweep_cone hq

/-- Off the slab a place is not in its own sector (the sector is cut to the slab). Heredity
(`Sec_hereditary`) still holds there; only self-membership fails. -/
theorem not_mem_Sec_self_of_not_mem_slab {p : Point} (hp : p ∉ slab) : p ∉ Sec p :=
  fun h => hp h.1

/-- Off the slab a place is not in its own sweep. -/
theorem not_mem_sweep_self_of_not_mem_slab {p : Point} (hp : p ∉ slab) : p ∉ sweep p :=
  fun h => hp h.1

/-- Explicit witness: the place one unit above A is in neither its own sector nor its own sweep. -/
theorem above_apex_not_self :
    (((0 : Plane), (2 : ℝ)) : Point) ∉ Sec ((0 : Plane), (2 : ℝ)) ∧
      (((0 : Plane), (2 : ℝ)) : Point) ∉ sweep ((0 : Plane), (2 : ℝ)) := by
  have hs : (((0 : Plane), (2 : ℝ)) : Point) ∉ slab := fun h => by
    have : (2 : ℝ) ≤ 1 := h.2
    norm_num at this
  exact ⟨not_mem_Sec_self_of_not_mem_slab hs, not_mem_sweep_self_of_not_mem_slab hs⟩

/-! ## 2. One covered cell adds nothing -/

/-- **A covered cell adds nothing.** For a union rule hereditary relative to the cone, adding a
cell `p'` that lies in the cone or in the region of a cell `p` already present leaves the drawn
region unchanged. -/
theorem unionRule_insert_of_covered {W : Point → Set Point}
    (hW : ∀ p q, q ∈ W p → W q ⊆ cone ∪ W p) (hc : ∀ q ∈ cone, W q ⊆ cone)
    {X : Set Point} {p p' : Point} (hp : p ∈ X) (h : p' ∈ cone ∪ W p) :
    unionRule W (insert p' X) = unionRule W X := by
  apply Set.Subset.antisymm _ (unionRule_mono W (Set.subset_insert p' X))
  have := unionRule_insert_subset hW hc h X
  rwa [Set.insert_eq_of_mem hp] at this

/-- Tent: a cell lying in another cell's tent (or in the cone) adds nothing to the drawn region. -/
theorem shadowOf_insert_covered {X : Set Point} {p p' : Point} (hp : p ∈ X)
    (h : p' ∈ cone ∪ shadowOf p) :
    unionRule shadowOf (insert p' X) = unionRule shadowOf X :=
  unionRule_insert_of_covered shadowOf_hW shadowOf_cone hp h

/-- Sector: a cell lying in another cell's sector (or in the cone) adds nothing. No slab
hypothesis is needed. -/
theorem Sec_insert_covered {X : Set Point} {p p' : Point} (hp : p ∈ X)
    (h : p' ∈ cone ∪ Sec p) :
    unionRule Sec (insert p' X) = unionRule Sec X :=
  unionRule_insert_of_covered Sec_hW Sec_cone hp h

/-- Sweep: a cell lying in another cell's sweep (or in the cone) adds nothing. -/
theorem sweep_insert_covered {X : Set Point} {p p' : Point} (hp : p ∈ X)
    (h : p' ∈ cone ∪ sweep p) :
    unionRule sweep (insert p' X) = unionRule sweep X :=
  unionRule_insert_of_covered sweep_hW sweep_cone' hp h

theorem volume_shadowOf_insert_covered {X : Set Point} {p p' : Point} (hp : p ∈ X)
    (h : p' ∈ cone ∪ shadowOf p) :
    volume (unionRule shadowOf (insert p' X)) = volume (unionRule shadowOf X) := by
  rw [shadowOf_insert_covered hp h]

theorem volume_Sec_insert_covered {X : Set Point} {p p' : Point} (hp : p ∈ X)
    (h : p' ∈ cone ∪ Sec p) :
    volume (unionRule Sec (insert p' X)) = volume (unionRule Sec X) := by
  rw [Sec_insert_covered hp h]

theorem volume_sweep_insert_covered {X : Set Point} {p p' : Point} (hp : p ∈ X)
    (h : p' ∈ cone ∪ sweep p) :
    volume (unionRule sweep (insert p' X)) = volume (unionRule sweep X) := by
  rw [sweep_insert_covered hp h]

/-- The brief's replacement form, tent: putting a cell `p'` from `p`'s tent in place of `p` never
enlarges the drawn region, whatever the other cells `Y`. -/
theorem shadowOf_replace_covered {p p' : Point} (h : p' ∈ cone ∪ shadowOf p) (Y : Set Point) :
    unionRule shadowOf (insert p' Y) ⊆ unionRule shadowOf (insert p Y) :=
  unionRule_insert_subset shadowOf_hW shadowOf_cone h Y

/-- The brief's replacement form, sector. -/
theorem Sec_replace_covered {p p' : Point} (h : p' ∈ cone ∪ Sec p) (Y : Set Point) :
    unionRule Sec (insert p' Y) ⊆ unionRule Sec (insert p Y) :=
  unionRule_insert_subset Sec_hW Sec_cone h Y

/-- The brief's replacement form, sweep. -/
theorem sweep_replace_covered {p p' : Point} (h : p' ∈ cone ∪ sweep p) (Y : Set Point) :
    unionRule sweep (insert p' Y) ⊆ unionRule sweep (insert p Y) :=
  unionRule_insert_subset sweep_hW sweep_cone' h Y

theorem volume_shadowOf_replace_covered {p p' : Point} (h : p' ∈ cone ∪ shadowOf p)
    (Y : Set Point) :
    volume (unionRule shadowOf (insert p' Y)) ≤ volume (unionRule shadowOf (insert p Y)) :=
  measure_mono (shadowOf_replace_covered h Y)

theorem volume_Sec_replace_covered {p p' : Point} (h : p' ∈ cone ∪ Sec p) (Y : Set Point) :
    volume (unionRule Sec (insert p' Y)) ≤ volume (unionRule Sec (insert p Y)) :=
  measure_mono (Sec_replace_covered h Y)

theorem volume_sweep_replace_covered {p p' : Point} (h : p' ∈ cone ∪ sweep p) (Y : Set Point) :
    volume (unionRule sweep (insert p' Y)) ≤ volume (unionRule sweep (insert p Y)) :=
  measure_mono (sweep_replace_covered h Y)

/-! ## 3. The package's whole selection (`_covered_flags`, `essential`)

The package walks the cells `0, …, n−1` in list order. A cell outside the cone is flagged as
covered when some other cell `j` has it in `K ∪ W(c j)`, except that a later cell `j > i` which is
itself in `K ∪ W(c i)` (mutual coverage) does not count. `essential` keeps the cells outside the
cone that are not flagged. (Cells strictly inside the cone are refused by the package's
`snap_to_surface` with `ValueError`; cells on the surface are left out. Lean's `keptCells` leaves
out every cell in the closed cone, which covers both.) -/

/-- ADDED (encoding of the package's `_covered_flags`, application-side): cell `i` is flagged as
covered. -/
def droppedAt (W : Point → Set Point) {n : ℕ} (c : Fin n → Point) (i : Fin n) : Prop :=
  ∃ j, j ≠ i ∧ c i ∈ cone ∪ W (c j) ∧ ¬ (i < j ∧ c j ∈ cone ∪ W (c i))

/-- ADDED (encoding of the package's `essential`, application-side): the kept cells, those outside
the cone and not flagged as covered. -/
def keptCells (W : Point → Set Point) {n : ℕ} (c : Fin n → Point) : Set Point :=
  {x | ∃ i, c i = x ∧ c i ∉ cone ∧ ¬ droppedAt W c i}

/-- The region together with the cone is strictly hereditary when the region is hereditary
relative to the cone. -/
lemma coneUnion_hereditary {W : Point → Set Point}
    (hW : ∀ p q, q ∈ W p → W q ⊆ cone ∪ W p) (hc : ∀ q ∈ cone, W q ⊆ cone) {p q : Point}
    (hq : q ∈ cone ∪ W p) : cone ∪ W q ⊆ cone ∪ W p := by
  rcases hq with hq | hq
  · exact Set.union_subset Set.subset_union_left ((hc q hq).trans Set.subset_union_left)
  · exact Set.union_subset Set.subset_union_left (hW p q hq)

/-- Every cell's region, with the cone, lies in the cone or in a kept cell's region with the cone.
The kept cell is found by minimising, over the cells whose region holds cell `i`'s, the pair
(number of cells whose region holds this one's, index): a flagged cell always has a cell above it
in that order. -/
lemma exists_kept_above {W : Point → Set Point}
    (hW : ∀ p q, q ∈ W p → W q ⊆ cone ∪ W p) (hc : ∀ q ∈ cone, W q ⊆ cone)
    {n : ℕ} (c : Fin n → Point) (hself : ∀ i, c i ∈ cone ∪ W (c i)) (i : Fin n) :
    cone ∪ W (c i) ⊆ cone ∨
      ∃ k, c k ∉ cone ∧ ¬ droppedAt W c k ∧ cone ∪ W (c i) ⊆ cone ∪ W (c k) := by
  classical
  set V : Fin n → Set Point := fun k => cone ∪ W (c k) with hVdef
  have hV : ∀ a b, c a ∈ V b → V a ⊆ V b := fun a b h => coneUnion_hereditary hW hc h
  set up : Fin n → ℕ := fun k => (Finset.univ.filter fun j => V k ⊆ V j).card with hup
  set S : Finset (Fin n) := Finset.univ.filter fun k => V i ⊆ V k with hS
  have hiS : i ∈ S := by simp [hS]
  obtain ⟨k, hkS, hmin⟩ := S.exists_min_image (fun k => toLex (up k, (k : ℕ))) ⟨i, hiS⟩
  have hik : V i ⊆ V k := by simpa [hS] using hkS
  by_cases hk : c k ∈ cone
  · left
    exact hik.trans (Set.union_subset le_rfl (hc _ hk))
  right
  refine ⟨k, hk, ?_, hik⟩
  rintro ⟨j, hjk, hkj, hnot⟩
  have hVkj : V k ⊆ V j := hV k j hkj
  have hjS : j ∈ S := by simp [hS]; exact hik.trans hVkj
  have hmono : (Finset.univ.filter fun m => V j ⊆ V m) ⊆
      (Finset.univ.filter fun m => V k ⊆ V m) := by
    intro m hm
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hm ⊢
    exact hVkj.trans hm
  have hle := hmin j hjS
  by_cases hjV : c j ∈ V k
  · -- mutual coverage: equal regions, and the package's tie rule forces `j < k`
    have hVjk : V j ⊆ V k := hV j k hjV
    have hjlt : j < k := by
      rcases lt_or_gt_of_ne hjk with h | h
      · exact h
      · exact absurd ⟨h, hjV⟩ hnot
    have hupeq : up j = up k := by
      simp only [hup]
      congr 1
      ext m
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun h => hVkj.trans h, fun h => hVjk.trans h⟩
    have hlt : toLex (up j, (j : ℕ)) < toLex (up k, (k : ℕ)) := by
      rw [Prod.Lex.toLex_lt_toLex]
      exact Or.inr ⟨hupeq, hjlt⟩
    exact absurd hle (not_le.2 hlt)
  · -- strict coverage: fewer cells hold `j`'s region than hold `k`'s
    have hkmem : k ∈ Finset.univ.filter fun m => V k ⊆ V m := by simp
    have hknot : k ∉ Finset.univ.filter fun m => V j ⊆ V m := by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact fun h => hjV (h (hself j))
    have hcard : up j < up k :=
      Finset.card_lt_card ⟨hmono, fun h => hknot (h hkmem)⟩
    have hlt : toLex (up j, (j : ℕ)) < toLex (up k, (k : ℕ)) := by
      rw [Prod.Lex.toLex_lt_toLex]
      exact Or.inl hcard
    exact absurd hle (not_le.2 hlt)

/-- **The package's selection is exact.** For a union rule hereditary relative to the cone and
finitely many cells each in its own region or the cone, dropping every cell the package flags as
covered, and every cell in the closed cone, leaves the drawn region unchanged. -/
theorem unionRule_keptCells {W : Point → Set Point}
    (hW : ∀ p q, q ∈ W p → W q ⊆ cone ∪ W p) (hc : ∀ q ∈ cone, W q ⊆ cone)
    {n : ℕ} (c : Fin n → Point) (hself : ∀ i, c i ∈ cone ∪ W (c i)) :
    unionRule W (keptCells W c) = unionRule W (Set.range c) := by
  apply Set.Subset.antisymm
  · exact unionRule_mono W (fun x ⟨i, hi, _⟩ => ⟨i, hi⟩)
  intro x hx
  rcases mem_unionRule.1 hx with hx | ⟨p, ⟨i, rfl⟩, hxp⟩
  · exact mem_unionRule.2 (Or.inl hx)
  rcases exists_kept_above hW hc c hself i with h | ⟨k, hk, hkd, hik⟩
  · exact mem_unionRule.2 (Or.inl (h (Or.inr hxp)))
  · rcases hik (Or.inr hxp) with h | h
    · exact mem_unionRule.2 (Or.inl h)
    · exact mem_unionRule.2 (Or.inr ⟨c k, ⟨k, rfl, hk, hkd⟩, h⟩)

/-- Tent: the package's `essential` selection leaves the drawn region unchanged. -/
theorem shadowOf_keptCells {n : ℕ} (c : Fin n → Point) :
    unionRule shadowOf (keptCells shadowOf c) = unionRule shadowOf (Set.range c) :=
  unionRule_keptCells shadowOf_hW shadowOf_cone c fun i => Or.inr (mem_shadowOf_self (c i))

/-- Sector: the same, for cells in the slab. -/
theorem Sec_keptCells {n : ℕ} (c : Fin n → Point) (hc : ∀ i, c i ∈ slab) :
    unionRule Sec (keptCells Sec c) = unionRule Sec (Set.range c) :=
  unionRule_keptCells Sec_hW Sec_cone c fun i => Or.inr (mem_Sec_self (hc i))

/-- Sweep: the same, for cells in the slab. -/
theorem sweep_keptCells {n : ℕ} (c : Fin n → Point) (hc : ∀ i, c i ∈ slab) :
    unionRule sweep (keptCells sweep c) = unionRule sweep (Set.range c) :=
  unionRule_keptCells sweep_hW sweep_cone' c fun i => Or.inr (mem_sweep_self (hc i))

theorem volume_shadowOf_keptCells {n : ℕ} (c : Fin n → Point) :
    volume (unionRule shadowOf (keptCells shadowOf c)) =
      volume (unionRule shadowOf (Set.range c)) := by
  rw [shadowOf_keptCells]

theorem volume_Sec_keptCells {n : ℕ} (c : Fin n → Point) (hc : ∀ i, c i ∈ slab) :
    volume (unionRule Sec (keptCells Sec c)) = volume (unionRule Sec (Set.range c)) := by
  rw [Sec_keptCells c hc]

theorem volume_sweep_keptCells {n : ℕ} (c : Fin n → Point) (hc : ∀ i, c i ∈ slab) :
    volume (unionRule sweep (keptCells sweep c)) = volume (unionRule sweep (Set.range c)) := by
  rw [sweep_keptCells c hc]

/-! ## 4. Along a ray from A: set-level monotonicity only -/

/-- A region star-shaped about A that holds `p` holds every point of the segment from A to `p`. -/
lemma towardA_mem_of_starConvex {S : Set Point} (hS : StarConvex ℝ apexPt S) {p : Point}
    (hp : p ∈ S) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) : towardA t p ∈ S := by
  rw [towardA_eq_lineMap, AffineMap.lineMap_apply_module]
  exact hS hp (sub_nonneg.2 ht1) ht0 (by ring)

/-- Tent: moving a cell toward A along its ray never enlarges its tent. -/
theorem shadowOf_towardA_subset (p : Point) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    shadowOf (towardA t p) ⊆ shadowOf p :=
  shadowOf_hereditary.2 p _
    (towardA_mem_of_starConvex (starConvex_shadowOf p) (mem_shadowOf_self p) ht0 ht1)

/-- Sector: moving a cell in the slab toward A along its ray never enlarges its sector. -/
theorem Sec_towardA_subset {p : Point} (hp : p ∈ slab) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    Sec (towardA t p) ⊆ Sec p :=
  Sec_hereditary (towardA_mem_of_starConvex (starConvex_Sec p) (mem_Sec_self hp) ht0 ht1)

/-- Sweep: moving a cell in the slab toward A along its ray never enlarges its sweep. -/
theorem sweep_towardA_subset {p : Point} (hp : p ∈ slab) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    sweep (towardA t p) ⊆ sweep p :=
  sweep_hereditary (towardA_mem_of_starConvex (starConvex_sweep p) (mem_sweep_self hp) ht0 ht1)

/-- Tent, one-cell volume: non-decreasing in the distance from A along the ray. -/
theorem volume_shadowOf_towardA_le (p : Point) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    volume (unionRule shadowOf {towardA t p}) ≤ volume (unionRule shadowOf {p}) := by
  rw [unionRule_singleton, unionRule_singleton]
  exact measure_mono (Set.union_subset_union_right _ (shadowOf_towardA_subset p ht0 ht1))

/-- Sector, one-cell volume: non-decreasing in the distance from A along the ray. -/
theorem volume_Sec_towardA_le {p : Point} (hp : p ∈ slab) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    volume (unionRule Sec {towardA t p}) ≤ volume (unionRule Sec {p}) := by
  rw [unionRule_singleton, unionRule_singleton]
  exact measure_mono (Set.union_subset_union_right _ (Sec_towardA_subset hp ht0 ht1))

/-- Sweep, one-cell volume: non-decreasing in the distance from A along the ray. -/
theorem volume_sweep_towardA_le {p : Point} (hp : p ∈ slab) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    volume (unionRule sweep {towardA t p}) ≤ volume (unionRule sweep {p}) := by
  rw [unionRule_singleton, unionRule_singleton]
  exact measure_mono (Set.union_subset_union_right _ (sweep_towardA_subset hp ht0 ht1))

end

end ObeliskV1.Interior
