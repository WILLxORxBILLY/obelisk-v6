import ObeliskV6.Analysis.V1.Cells

/-! **Carried into v6** from obelisk v1 (GitHub `obelisk-theory`), `theory/proofs/lean/Obelisk/CellRules.lean` at main `3a067ad6` (contained in obelisk-theory main `6eb1683`); Lean 4.34. Namespace `Obelisk` is renamed `ObeliskV1`; imports point here. Proofs unchanged except local fixes for Lean 4.36 and the Physlib Mathlib. Quotations of the owner inside comments are replaced by a marker; the words stay in the source repository. v1 has its own geometry; nothing here is stated on the primitives of `Obelisk/Primitives.lean`. Record labels (W-, TC-, R-, S-) are v1's. -/


/-!
# Drawing rules for cells with free azimuth (union rules, A-dominance, the mixed move)

**Note 2026-11-11 (agent-written, seal, tracker #132).** Will, 2026-11-10: [the owner's words; kept in the source repository] (W-090; `theory/changes/TC-035-a-cell-is-a-fixed-place.md`, applied as TC-035). It
withdraws three of his answers of 2026-10-22 that the text below gives as his rulings: [the owner's words; kept in the source repository]
(W-024, a cell's azimuth may change between moments), [the owner's words; kept in the source repository]
(W-025) and [the owner's words; kept in the source repository] (W-026, a turned cell is the same cell, identity by label); W-093 confirms
it. Their rows stay in `theory/APPROVALS.jsonl` as the record that he said them. This module works
on `Cells` (`Cells.lean`), whose places may change between moments, and its turn and draw-in
bookkeeping (`TurnedIn`, `TurnedOut`, `ADrewIn`, `ADrewOut`), the two-route results
(`interior_two_routes_cell_dir`, `interior_growth_routes_cell_dir`) and the mixed move
(`residuals_oppose_needs_mixed_cell`, `mixed_move_single`, `moveModel_mixed_move`) compare or move a
labelled cell's place between moments. So the results stated over cells that change place describe a
basis since withdrawn; they stand as mathematics under that assumption, not as theory. Results about
a fixed set of places (the union rules, heredity, `distA`, the gap facts) do not depend on it. This
note changes no statement, definition or proof.

**Note 2026-11-11 (agent-written, seal, MUST-DO item 17, tracker #132).** Two corrections to the
text below. (1) Where it says that whether R6 still stands [the owner's words; kept in the source repository], that is stale: the register (`records/runs/20261110-reconciliation/REGISTER.md`)
closed R-17 as moot on his statement of 2026-11-10 (ledger
`dec-20261110-line-from-a-not-a-question`). (2) The docstrings of
`residuals_oppose_needs_mixed_cell` and `cdirMonotone_not_strictly_radial` attribute to Will a
ruling that distance from A, or motion along a ray from A, [the owner's words; kept in the source repository]. That is an agent's
paraphrase. His words, verbatim from `theory/APPROVALS.jsonl`, are in `theory/APPROVALS.jsonl` of the
source repository (W-021, R6; W-022, R7, a message cut off). Both docstrings carry a
correction note. The archived drawings (TC-032, W-085 to W-087) are the subject of this whole
module; it stands as mathematics and as history, not as theory. This note changes no statement,
definition or proof.

**Note, 2026-11-10 (agent-written; Claude Code session 62d1a55c; TC-036, W-091).** The angle test
from A (the pairing measured from A, `Interior.pair` on `Interior.fromA`; "opposes", `Interior.Opp`;
the dual interior, `Interior.exprInterior` and `Interior.dual`; and what is built on them) left the
theory on 2026-11-10. Will: [the owner's words; kept in the source repository] (W-091; `theory/changes/TC-036-angle-test-from-a-out.md`; history:
`theory/history/CURRENT-POSITION-superseded.md`). The results in this file stand
as mathematics and as history, not as theory; this note changes no statement, definition or proof.

*Rest on the angle test:* 76 of its 155 declarations: everything on `Cdir` (`cone_subset_Cdir`,
`Cdir_eq_biInter`, `convex_Cdir`, `isClosed_Cdir`, `Cdir_ray`, `dirOnly_const_on_rays`,
`cdirMonotone_const_on_rays`, `cdirMonotone_not_strictly_radial`, `irv_Cdir`, `irv_cdirMonotone`,
`towardA_mem_Cdir`, `shadowOf_subset_Cdir`, `irv_le_of_dir`, `interior_two_routes_cell_dir`,
`interior_growth_routes_cell_dir`, `snd_le_one_of_accepts_cone`); the sector drawing and what is
built on it (`Sec`, `secW`, `sectorCl`, `sectorSpace`, `sectorSpaceAt`, `sector_*`, `Sec_*`,
`shadowOf_subset_Sec`); A-dominance and the turn bookkeeping (`ADom`, `aDom_*`, `TurnedIn`,
`TurnedOut`, `ADrewIn`, `ADrewOut`, `aDrewIn_of_turnedIn`, `aDrewOut_of_turnedOut`); and the mixed
move (`residuals_oppose_needs_mixed_cell`, `residuals_oppose_needs_mixed_cell'`,
`mixed_move_single`, `moveModel_mixed_move`, `moveModel_sector_gap_falls`). *Do not rest on it:* the
union rules and heredity (`unionRule`, `Hereditary`, `ConeHereditary`, `IsClosureRule`,
`unionRule_isClosure_iff`, `unionCl`, `exists_closure_not_hereditary`,
`exists_hereditary_not_closure`, `shadowOf_hereditary`); `distA` and its facts
(`distA_le_distA_iff`, `norm_fst_le_distA`, `convex_ballA`, `cone_distA_le`); the shadow state
spaces; `nearApex`; the ice-cream slice and the base-plane gaps (`volume_iceCream`,
`hull_gap_basePt`, `shadow_gap_basePt`); `towardA` as a homothety and the hull brackets
(`hull_gap_towardA_bracket`, `hull_gap_cellP_exact`, `hull_gap_cellQ'_exact`,
`hull_gap_cellQ_bracket`).

The sector drawing `CellRules.Sec` is built on `Interior.Cdir`, which is defined by the pairing's
sign, so every result about `Sec` rests on the angle test even where its statement does not name the
pairing.

Measures along lines from A used here (`distA`) are kept as quantities only: no meaning and no
constraint is attached to them (Will, 2026-11-10, ledger
`dec-20261110-measures-from-a-kept-no-meaning`).

Where text below calls any of this ruled, approved, adopted, core or theory, it records the status
before 2026-11-10.

Will's rulings that make these results relevant (TC-020, 2026-10-22; APPROVALS W-016 to W-029):
cells are the units; a cell's azimuth [the owner's words; kept in the source repository] and a turned cell is the [the owner's words; kept in the source repository] (identity
by label; note 2026-11-11 (agent-written, seal, tracker #132): both answers, W-024 and W-026, are
withdrawn by W-090, [the owner's words; kept in the source repository] (TC-035), see the header note); motion along a ray from A is measured change (R6, so direction-only rules are out;
2026-11-10: measures along lines from A, distance from A included, are now kept as quantities
only, with no meaning and no constraint attached, ledger
`dec-20261110-measures-from-a-kept-no-meaning`; whether R6 (W-021, Will: [the owner's words; kept in the source repository]) still stands, with cells as fixed places (W-090), L3
held and the drawings archived (W-085 to W-087), is open and is Will's, reconciliation register
R-17; nothing here retires or keeps it); the
convex hull's "bridges" between cells on opposite sides should not count as gap ([the owner's words; kept in the source repository], D16), so the hull is dropped as the L3 rule and every remaining candidate is a union
rule. The drawing rule itself is **not selected**: the shadow rule and the sector rule are the two
in front (records/runs/20261022-what-occupies, FINDINGS §11, RECORD-PROPOSAL §N–§O, and the
Letta envelope-rule report in `evidence/`). None of these rulings is an axiom here: every theorem
is stated unconditionally, and docstrings say which ruling makes it relevant.

Contents, in the brief's order:

1. **Union rules** (`unionRule W X = cone ∪ ⋃ p ∈ X, W p`). The exact characterization of when a
   union rule is a closure operator (`unionRule_isClosure_iff`, `ConeHereditary`), the brief's
   strict heredity as a sufficient condition (`coneHereditary_of_hereditary`) and two witnesses
   that the strict form is not an equivalence on its own (`exists_closure_not_hereditary`,
   `exists_hereditary_not_closure`). The shadow and sector rules are hereditary
   (`shadowOf_hereditary`, `Sec_hereditary`, `secW_hereditary`) and give admissible state spaces
   (A5–A8) on finite states (`sectorSpace`, `Cells.shadowSpaceAt`, `Cells.sectorSpaceAt`).
2. **A-dominance** (`ADom p q`: `p`'s direction from A lies in the closed cone of directions
   spanned by the cone and `q`, and `p` is no farther from A). Ray and tilt dominance imply it;
   it orders sectors; and the two-routes law holds for labelled cells with azimuth free
   (`Cells.sector_two_routes_cell`, `Cells.sector_growth_routes_cell`), with the interior's
   direction-only analogue (`Cells.interior_two_routes_cell_dir`).
3. **The mixed move** (the T28 replacement, `Cells.residuals_oppose_needs_mixed_cell`,
   `Cells.mixed_move_single`), instantiated on the existing move `(3,0,0) → (0.05,0,0.99)`
   (`moveModel_mixed_move`).
4. **Direction-only rules cannot register radial motion** (`Cdir_ray`,
   `dirOnly_const_on_rays`, `cdirMonotone_const_on_rays`, `cdirMonotone_not_strictly_radial`).
5. **One-cell closed forms, partial.** Proved: the planar slice identity (`volume_iceCream`: the
   hull of the unit disc and a point at distance `R > 1` has area `π + √(R² − 1) − arccos(1/R)`);
   the exact hull and shadow gap of a base-plane cell (`hull_gap_basePt`, `shadow_gap_basePt`:
   `(√(R² − 1) − arccos(1/R))/3`); the sector's radial factor (`sector_gap_towardA`: within
   distance 1 of A, moving a cell toward A by `t` multiplies its sector gap by `t³`), its
   positivity off the surface (`sector_gap_pos`) and strict radial decrease
   (`sector_gap_towardA_lt`); for elevated cells, the bracket `t³·g ≤ g_t ≤ g`
   (`hull_gap_towardA_bracket`). **Not proved:** the hull gap `t·E/3` of an elevated cell and the
   sector's direction factor `Ω`.
6. **T27 under departure bookkeeping: not completed.** The end cell `(1.41,0,0)` has its exact hull
   gap (`hull_gap_cellQ'_exact`) and the start `(0.5,0,0.9)` only the bracket
   (`hull_gap_cellQ_bracket`), which does not separate the two gaps.

**Encoding notes.** `Cdir` is a closure on sets of *points*; [the owner's words; kept in the source repository] is written `q ∈ Cdir {p}` (the brief's `fromA q ∈ Cdir {p}` would test the point whose
coordinates are A-relative, which is a different point). Distance from A is the Euclidean
`distA q = √(‖q.1‖² + (1 - q.2)²)`, not the `Prod` sup norm `‖fromA q‖`.

**Status.** ADDED encoding choices, proof status only: `unionRule`, `Hereditary`,
`ConeHereditary`, `IsClosureRule`, `unionCl`, `distA`, `Sec`, `secW`, `sectorCl`, `ADom`, the
bookkeeping names `TurnedIn`, `TurnedOut`, `ADrewIn`, `ADrewOut`. A passing build adopts none of
them; nothing here selects a drawing rule, a normalization or a driving law.
-/

namespace ObeliskV1.Interior

open MeasureTheory Real ObeliskV1

noncomputable section

/-! ## 1. Union rules and closure operators -/

/-- ADDED: the union rule of a per-place region `W`: the cone together with each place's region.
(The Letta report's Theorem 2.2 setting; FINDINGS §11.) -/
def unionRule (W : Point → Set Point) (X : Set Point) : Set Point := cone ∪ ⋃ p ∈ X, W p

/-- The brief's (strict) heredity: each place lies in its own region, and a place inside a region
has a region inside it. -/
def Hereditary (W : Point → Set Point) : Prop :=
  (∀ p, p ∈ W p) ∧ (∀ p q, q ∈ W p → W q ⊆ W p)

/-- Heredity relative to the cone: the exact condition for a union rule to be a closure operator
on all sets of points (`unionRule_isClosure_iff`). It differs from `Hereditary` only on the cone:
the cone is always drawn, so a cone place need not lie in its own region, but its region must stay
in the cone. -/
def ConeHereditary (W : Point → Set Point) : Prop :=
  (∀ p, p ∈ cone ∪ W p) ∧ (∀ q ∈ cone, W q ⊆ cone) ∧ (∀ p q, q ∈ W p → W q ⊆ cone ∪ W p)

/-- The closure-operator laws for a map on sets of points: extensive, monotone, idempotent. -/
def IsClosureRule (U : Set Point → Set Point) : Prop :=
  (∀ X, X ⊆ U X) ∧ Monotone U ∧ ∀ X, U (U X) = U X

lemma mem_unionRule {W : Point → Set Point} {X : Set Point} {q : Point} :
    q ∈ unionRule W X ↔ q ∈ cone ∨ ∃ p ∈ X, q ∈ W p := by
  unfold unionRule
  rw [Set.mem_union, Set.mem_iUnion₂]
  simp only [exists_prop]

theorem unionRule_mono (W : Point → Set Point) : Monotone (unionRule W) := by
  intro X Y h q hq
  rcases mem_unionRule.1 hq with hq | ⟨p, hp, hqp⟩
  · exact mem_unionRule.2 (Or.inl hq)
  · exact mem_unionRule.2 (Or.inr ⟨p, h hp, hqp⟩)

theorem unionRule_empty (W : Point → Set Point) : unionRule W ∅ = cone := by
  ext q
  rw [mem_unionRule]
  constructor
  · rintro (h | ⟨p, hp, -⟩)
    · exact h
    · exact absurd hp (Set.notMem_empty p)
  · exact Or.inl

theorem unionRule_singleton (W : Point → Set Point) (p : Point) :
    unionRule W {p} = cone ∪ W p := by
  ext q
  rw [mem_unionRule, Set.mem_union]
  constructor
  · rintro (h | ⟨p', hp', hq⟩)
    · exact Or.inl h
    · rw [Set.mem_singleton_iff] at hp'
      subst hp'
      exact Or.inr hq
  · rintro (h | h)
    · exact Or.inl h
    · exact Or.inr ⟨p, Set.mem_singleton p, h⟩

/-- **Union rules are closure operators exactly when their regions are hereditary relative to the
cone** (the Letta report's Theorem 2.2, made exact on all sets of points). -/
theorem unionRule_isClosure_iff (W : Point → Set Point) :
    IsClosureRule (unionRule W) ↔ ConeHereditary W := by
  constructor
  · rintro ⟨hext, -, hidem⟩
    refine ⟨fun p => ?_, fun q hq => ?_, fun p q hq => ?_⟩
    · have h := hext {p} (Set.mem_singleton p)
      rwa [unionRule_singleton] at h
    · intro x hx
      have hq' : q ∈ unionRule W ∅ := by rw [unionRule_empty]; exact hq
      have hx' : x ∈ unionRule W (unionRule W ∅) := mem_unionRule.2 (Or.inr ⟨q, hq', hx⟩)
      rwa [hidem, unionRule_empty] at hx'
    · intro x hx
      have hq' : q ∈ unionRule W {p} := by rw [unionRule_singleton]; exact Or.inr hq
      have hx' : x ∈ unionRule W (unionRule W {p}) := mem_unionRule.2 (Or.inr ⟨q, hq', hx⟩)
      rwa [hidem, unionRule_singleton] at hx'
  · rintro ⟨h1, h2, h3⟩
    have hext : ∀ X, X ⊆ unionRule W X := by
      intro X x hx
      rcases h1 x with hc | hw
      · exact mem_unionRule.2 (Or.inl hc)
      · exact mem_unionRule.2 (Or.inr ⟨x, hx, hw⟩)
    refine ⟨hext, unionRule_mono W, fun X => ?_⟩
    apply Set.Subset.antisymm _ (hext _)
    intro x hx
    rcases mem_unionRule.1 hx with hc | ⟨q, hq, hxq⟩
    · exact mem_unionRule.2 (Or.inl hc)
    · rcases mem_unionRule.1 hq with hqc | ⟨p, hp, hqp⟩
      · exact mem_unionRule.2 (Or.inl (h2 q hqc hxq))
      · rcases h3 p q hqp hxq with hc | hw
        · exact mem_unionRule.2 (Or.inl hc)
        · exact mem_unionRule.2 (Or.inr ⟨p, hp, hw⟩)

/-- The brief's strict heredity, together with regions of cone places staying in the cone, makes
a union rule a closure operator. -/
theorem coneHereditary_of_hereditary {W : Point → Set Point} (h : Hereditary W)
    (hc : ∀ q ∈ cone, W q ⊆ cone) : ConeHereditary W :=
  ⟨fun p => Or.inr (h.1 p), hc, fun p q hq => (h.2 p q hq).trans Set.subset_union_right⟩

/-- A closure-type union rule has strictly hereditary regions off the cone. -/
theorem hereditary_off_cone_of_isClosure {W : Point → Set Point}
    (h : IsClosureRule (unionRule W)) :
    (∀ p, p ∉ cone → p ∈ W p) ∧ (∀ p q, q ∈ W p → W q ⊆ cone ∪ W p) := by
  obtain ⟨h1, -, h3⟩ := (unionRule_isClosure_iff W).1 h
  exact ⟨fun p hp => (h1 p).resolve_left hp, h3⟩

/-- The brief's strict form is not necessary: a closure-type union rule whose cone places are
not in their own (empty) regions. -/
theorem exists_closure_not_hereditary :
    ∃ W : Point → Set Point, IsClosureRule (unionRule W) ∧ ¬ Hereditary W := by
  refine ⟨fun p => {q | q = p ∧ p ∉ cone}, (unionRule_isClosure_iff _).2 ⟨?_, ?_, ?_⟩, ?_⟩
  · intro p
    by_cases hp : p ∈ cone
    · exact Or.inl hp
    · exact Or.inr ⟨rfl, hp⟩
  · rintro q hq x ⟨-, hq'⟩
    exact absurd hq hq'
  · rintro p q ⟨rfl, -⟩
    exact Set.subset_union_right
  · rintro ⟨h, -⟩
    exact (h apexPt).2 apex_mem_cone

/-- Nor is it sufficient on its own: the region "everything" is strictly hereditary, but the union
rule is not idempotent (it draws only the cone around no places, everything around the cone). -/
theorem exists_hereditary_not_closure :
    ∃ W : Point → Set Point, Hereditary W ∧ ¬ IsClosureRule (unionRule W) := by
  refine ⟨fun _ => Set.univ, ⟨fun _ => Set.mem_univ _, fun _ _ _ => le_rfl⟩, fun h => ?_⟩
  obtain ⟨-, h2, -⟩ := (unionRule_isClosure_iff _).1 h
  have hmem := h2 apexPt apex_mem_cone (Set.mem_univ (((0 : Plane), (2 : ℝ)) : Point))
  have : (2 : ℝ) ≤ 1 := hmem.2.1
  norm_num at this

/-- The closure operator of a cone-hereditary union rule. -/
def unionCl (W : Point → Set Point) (hW : ConeHereditary W) : ClosureOperator (Set Point) :=
  ClosureOperator.mk₂ (unionRule W) (fun X => ((unionRule_isClosure_iff W).2 hW).1 X)
    (by
      intro X Y h
      have hc := (unionRule_isClosure_iff W).2 hW
      calc unionRule W X ⊆ unionRule W (unionRule W Y) := hc.2.1 h
        _ = unionRule W Y := hc.2.2 Y)

theorem unionCl_apply (W : Point → Set Point) (hW : ConeHereditary W) (X : Set Point) :
    unionCl W hW X = unionRule W X := rfl

/-- The state space drawn by a cone-hereditary union rule is the union rule of the places. -/
theorem drawn_unionCl (W : Point → Set Point) (hW : ConeHereditary W) (X : Set Point) :
    drawn (unionCl W hW) X = unionRule W X := by
  unfold drawn
  rw [unionCl_apply]
  apply Set.Subset.antisymm _ (unionRule_mono W Set.subset_union_left)
  intro x hx
  rcases mem_unionRule.1 hx with hc | ⟨p, hp, hxp⟩
  · exact mem_unionRule.2 (Or.inl hc)
  · rcases hp with hp | hp
    · exact mem_unionRule.2 (Or.inr ⟨p, hp, hxp⟩)
    · exact mem_unionRule.2 (Or.inl (hW.2.1 p hp hxp))

/-! ### The shadow rule is a hereditary union rule -/

theorem shadowOf_hereditary : Hereditary shadowOf := by
  refine ⟨fun p => subset_convexHull ℝ _ (Set.mem_union_left _ (Set.mem_singleton p)),
    fun p q hq => ?_⟩
  exact convexHull_min (Set.union_subset (Set.singleton_subset_iff.2 hq)
    (Set.subset_union_right.trans (subset_convexHull ℝ _))) (convex_convexHull ℝ _)

theorem shadowOf_cone : ∀ q ∈ cone, shadowOf q ⊆ cone := fun _ hq => hull_cone_self hq

theorem shadowOf_coneHereditary : ConeHereditary shadowOf :=
  coneHereditary_of_hereditary shadowOf_hereditary shadowOf_cone

/-- The existing shadow rule is the union rule of the per-place shadows. -/
theorem drawn_shadow_eq_unionRule (X : Set Point) : drawn shadowCl X = unionRule shadowOf X :=
  drawn_shadow_eq X

/-! ### Distance from A, the closed cone of directions, and the sector rule -/

/-- ADDED: Euclidean distance from A. -/
def distA (p : Point) : ℝ := Real.sqrt (‖p.1‖ ^ 2 + (1 - p.2) ^ 2)

lemma distA_le_distA_iff {p q : Point} :
    distA q ≤ distA p ↔ ‖q.1‖ ^ 2 + (1 - q.2) ^ 2 ≤ ‖p.1‖ ^ 2 + (1 - p.2) ^ 2 :=
  Real.sqrt_le_sqrt_iff (by positivity)

lemma norm_fst_le_distA (q : Point) : ‖q.1‖ ≤ distA q := by
  calc ‖q.1‖ = Real.sqrt (‖q.1‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
    _ ≤ distA q := Real.sqrt_le_sqrt (by nlinarith [sq_nonneg (1 - q.2)])

/-- A place accepting the cone is no higher than A (the base centre of the cone tests it). -/
lemma snd_le_one_of_accepts_cone {r : Point} {X : Set Point}
    (hr : ∀ x ∈ cone ∪ X, 0 ≤ pair (fromA r) (fromA x)) : r.2 ≤ 1 := by
  have hb : (((0 : Plane), (0 : ℝ)) : Point) ∈ cone := by
    refine ⟨le_refl _, zero_le_one, ?_⟩
    show ‖(0 : Plane)‖ ≤ 1 - 0
    simp
  have := hr ((0 : Plane), 0) (Or.inl hb)
  change 0 ≤ inner ℝ r.1 (0 : Plane) + (1 - r.2) * (1 - 0) at this
  rw [inner_zero_right] at this
  linarith

theorem cone_subset_Cdir (X : Set Point) : cone ⊆ Cdir X :=
  fun x hx _ hr => hr x (Or.inl hx)

theorem mem_Cdir_self (p : Point) : p ∈ Cdir {p} := Cdir.le_closure {p} (Set.mem_singleton p)

/-- Direction containment is transitive. -/
theorem Cdir_singleton_subset {p q : Point} (h : q ∈ Cdir {p}) : Cdir {q} ⊆ Cdir {p} :=
  (Cdir.monotone (Set.singleton_subset_iff.2 h)).trans (Cdir.idempotent {p}).le

theorem Cdir_singleton_subset_of_mem {p : Point} {X : Set Point} (hp : p ∈ X) :
    Cdir {p} ⊆ Cdir X :=
  Cdir.monotone (Set.singleton_subset_iff.2 hp)

/-- The closed cone of directions is an intersection of half-spaces, so it is convex. -/
theorem Cdir_eq_biInter (X : Set Point) :
    (Cdir X : Set Point) = ⋂ r ∈ {r : Point | ∀ x ∈ cone ∪ X, 0 ≤ pair (fromA r) (fromA x)},
      {p : Point | 0 ≤ pair (fromA r) (fromA p)} := by
  ext p
  rw [Set.mem_iInter₂]
  exact Iff.rfl

theorem convex_Cdir (X : Set Point) : Convex ℝ (Cdir X : Set Point) := by
  rw [Cdir_eq_biInter]
  exact convex_iInter₂ fun r _ => halfspace_convex r

theorem isClosed_Cdir (X : Set Point) : IsClosed (Cdir X : Set Point) := by
  rw [Cdir_eq_biInter]
  refine isClosed_biInter fun r _ => ?_
  apply isClosed_le continuous_const
  show Continuous fun q : Point => inner ℝ r.1 q.1 + (1 - r.2) * (1 - q.2)
  exact (continuous_const.inner continuous_fst).add
    (continuous_const.mul (continuous_const.sub continuous_snd))

/-- A place in the slab whose direction from A lies among the cone's own directions is in the
cone. -/
theorem mem_cone_of_mem_Cdir {q x : Point} (hq : q ∈ cone) (hx : x ∈ Cdir {q})
    (h0 : 0 ≤ x.2) : x ∈ cone := by
  have hacc : ∀ r : Point, (∀ y ∈ cone, 0 ≤ pair (fromA r) (fromA y)) →
      0 ≤ pair (fromA r) (fromA x) := by
    intro r hr
    apply hx r
    rintro y (hy | hy)
    · exact hr y hy
    · rw [Set.mem_singleton_iff] at hy
      subst hy
      exact hr _ hq
  -- height: test with the base centre `(0, 0)`, whose direction from A is straight down
  have h1 : x.2 ≤ 1 := by
    have := hacc ((0 : Plane), 0) (fun y hy => by
      change 0 ≤ inner ℝ (0 : Plane) y.1 + (1 - 0) * (1 - y.2)
      rw [inner_zero_left]
      linarith [hy.2.1])
    change 0 ≤ inner ℝ (0 : Plane) x.1 + (1 - 0) * (1 - x.2) at this
    rw [inner_zero_left] at this
    linarith
  refine ⟨h0, h1, ?_⟩
  by_contra hlt
  rw [not_le] at hlt
  have hpos : 0 < ‖x.1‖ := lt_of_le_of_lt (by linarith) hlt
  set u : Plane := ‖x.1‖⁻¹ • x.1 with hu
  have hun : ‖u‖ = 1 := by
    rw [hu, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hpos.ne']
  have hux : inner ℝ u x.1 = ‖x.1‖ := by
    rw [hu, real_inner_smul_left, real_inner_self_eq_norm_sq]
    field_simp
  have := hacc (-u, 0) (fun y hy => by
    change 0 ≤ inner ℝ (-u) y.1 + (1 - 0) * (1 - y.2)
    rw [inner_neg_left]
    have h := real_inner_le_norm u y.1
    rw [hun, one_mul] at h
    linarith [hy.2.2])
  change 0 ≤ inner ℝ (-u) x.1 + (1 - 0) * (1 - x.2) at this
  rw [inner_neg_left, hux] at this
  linarith

/-- ADDED (FINDINGS §11.2, the Letta report §4.3): the **sector** of a place: the places in the
slab whose direction from A lies in the closed cone of directions spanned by the cone and `p`,
and which are no farther from A than `p`. -/
def Sec (p : Point) : Set Point := {q | q ∈ slab ∧ q ∈ Cdir {p} ∧ distA q ≤ distA p}

theorem mem_Sec_self {p : Point} (hp : p ∈ slab) : p ∈ Sec p := ⟨hp, mem_Cdir_self p, le_rfl⟩

/-- **The sector regions are hereditary** (on the slab, where the cells are). -/
theorem Sec_hereditary {p q : Point} (hq : q ∈ Sec p) : Sec q ⊆ Sec p :=
  fun _ hx => ⟨hx.1, Cdir_singleton_subset hq.2.1 hx.2.1, hx.2.2.trans hq.2.2⟩

theorem Sec_subset_cone {q : Point} (hq : q ∈ cone) : Sec q ⊆ cone :=
  fun _ hx => mem_cone_of_mem_Cdir hq hx.2.1 hx.1.1

theorem Sec_subset_tube (p : Point) : Sec p ⊆ tube (distA p) :=
  fun _ hx => ⟨hx.1.1, hx.1.2, (norm_fst_le_distA _).trans hx.2.2⟩

theorem convex_ballA (p : Point) : Convex ℝ {q : Point | distA q ≤ distA p} := by
  intro x hx y hy a b ha hb hab
  change distA x ≤ distA p at hx
  change distA y ≤ distA p at hy
  change distA (a • x + b • y) ≤ distA p
  rw [distA_le_distA_iff] at hx hy ⊢
  have e1 : (a • x + b • y).1 = a • x.1 + b • y.1 := rfl
  have e2 : 1 - (a • x + b • y).2 = a * (1 - x.2) + b * (1 - y.2) := by
    show 1 - (a * x.2 + b * y.2) = a * (1 - x.2) + b * (1 - y.2)
    linear_combination -hab
  have hn : ‖a • x.1 + b • y.1‖ ≤ a * ‖x.1‖ + b * ‖y.1‖ := by
    calc ‖a • x.1 + b • y.1‖ ≤ ‖a • x.1‖ + ‖b • y.1‖ := norm_add_le _ _
      _ = a * ‖x.1‖ + b * ‖y.1‖ := by
        rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
  rw [e1, e2]
  set R := ‖p.1‖ ^ 2 + (1 - p.2) ^ 2
  have hsq : ‖a • x.1 + b • y.1‖ ^ 2 ≤ (a * ‖x.1‖ + b * ‖y.1‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) hn 2
  have hcross : 2 * (‖x.1‖ * ‖y.1‖ + (1 - x.2) * (1 - y.2)) ≤
      (‖x.1‖ ^ 2 + (1 - x.2) ^ 2) + (‖y.1‖ ^ 2 + (1 - y.2) ^ 2) := by
    nlinarith [sq_nonneg (‖x.1‖ - ‖y.1‖), sq_nonneg ((1 - x.2) - (1 - y.2))]
  have hab2 : (a + b) ^ 2 = 1 := by rw [hab]; norm_num
  have key : (a * ‖x.1‖ + b * ‖y.1‖) ^ 2 + (a * (1 - x.2) + b * (1 - y.2)) ^ 2 =
      a ^ 2 * (‖x.1‖ ^ 2 + (1 - x.2) ^ 2) + b ^ 2 * (‖y.1‖ ^ 2 + (1 - y.2) ^ 2) +
        a * b * (2 * (‖x.1‖ * ‖y.1‖ + (1 - x.2) * (1 - y.2))) := by ring
  have hab0 : 0 ≤ a * b := mul_nonneg ha hb
  have : (a * ‖x.1‖ + b * ‖y.1‖) ^ 2 + (a * (1 - x.2) + b * (1 - y.2)) ^ 2 ≤ R := by
    rw [key]
    have t1 : a ^ 2 * (‖x.1‖ ^ 2 + (1 - x.2) ^ 2) ≤ a ^ 2 * R :=
      mul_le_mul_of_nonneg_left hx (sq_nonneg a)
    have t2 : b ^ 2 * (‖y.1‖ ^ 2 + (1 - y.2) ^ 2) ≤ b ^ 2 * R :=
      mul_le_mul_of_nonneg_left hy (sq_nonneg b)
    have t3 : a * b * (2 * (‖x.1‖ * ‖y.1‖ + (1 - x.2) * (1 - y.2))) ≤ a * b * (2 * R) :=
      mul_le_mul_of_nonneg_left (by linarith) hab0
    nlinarith
  linarith

theorem convex_Sec (p : Point) : Convex ℝ (Sec p) := by
  intro x hx y hy a b ha hb hab
  exact ⟨convex_slab hx.1 hy.1 ha hb hab, convex_Cdir {p} hx.2.1 hy.2.1 ha hb hab,
    convex_ballA p hx.2.2 hy.2.2 ha hb hab⟩

theorem isClosed_Sec (p : Point) : IsClosed (Sec p) := by
  have hd : Continuous distA := by
    unfold distA
    exact Real.continuous_sqrt.comp ((continuous_fst.norm.pow 2).add
      ((continuous_const.sub continuous_snd).pow 2))
  have e : Sec p = slab ∩ ((Cdir {p} : Set Point) ∩ {q | distA q ≤ distA p}) := rfl
  rw [e]
  exact ((isClosed_le continuous_const continuous_snd).inter
    (isClosed_le continuous_snd continuous_const)).inter
    ((isClosed_Cdir {p}).inter (isClosed_le hd continuous_const))

/-- The sector region extended off the slab by the place itself (so that the union rule is a
closure operator on all sets of points; on the slab it is `Sec p`, `secW_of_mem_slab`). -/
def secW (p : Point) : Set Point := insert p (Sec p)

theorem secW_of_mem_slab {p : Point} (hp : p ∈ slab) : secW p = Sec p :=
  Set.insert_eq_of_mem (mem_Sec_self hp)

theorem secW_hereditary : Hereditary secW := by
  refine ⟨fun p => Set.mem_insert p _, fun p q hq => ?_⟩
  rcases hq with rfl | hq
  · exact le_rfl
  · rintro x (rfl | hx)
    · exact Or.inr hq
    · exact Or.inr (Sec_hereditary hq hx)

theorem secW_cone : ∀ q ∈ cone, secW q ⊆ cone := by
  rintro q hq x (rfl | hx)
  · exact hq
  · exact Sec_subset_cone hq hx

theorem secW_coneHereditary : ConeHereditary secW :=
  coneHereditary_of_hereditary secW_hereditary secW_cone

/-- ADDED (FINDINGS §11.2): the **sector rule** as a closure operator. A candidate, not selected. -/
def sectorCl : ClosureOperator (Set Point) := unionCl secW secW_coneHereditary

/-- On places in the slab, the sector rule draws the cone and the places' sectors. -/
theorem drawn_sector_eq {X : Set Point} (hX : X ⊆ slab) :
    drawn sectorCl X = cone ∪ ⋃ p ∈ X, Sec p := by
  rw [sectorCl, drawn_unionCl]
  unfold unionRule
  congr 1
  refine Set.iUnion₂_congr fun p hp => secW_of_mem_slab (hX hp) ▸ rfl

theorem mem_drawn_sector {X : Set Point} (hX : X ⊆ slab) {p q : Point} (hp : p ∈ X)
    (hq : q ∈ Sec p) : q ∈ drawn sectorCl X := by
  rw [drawn_sector_eq hX]
  exact Or.inr (Set.mem_iUnion₂.2 ⟨p, hp, hq⟩)

/-- **A8 for the sector rule.** Finitely many places in the slab draw a finite volume. No height
condition is needed: every sector lies within its place's distance from A. -/
theorem sector_volume_ne_top {X : Set Point} (hX : X.Finite) (hslab : X ⊆ slab) :
    volume (drawn sectorCl X) ≠ ⊤ := by
  obtain ⟨B, hB⟩ := (hX.image distA).bddAbove
  have hsub : drawn sectorCl X ⊆ tube (max B 1) := by
    rw [drawn_sector_eq hslab]
    rintro q (⟨h0, h1, hx⟩ | hq)
    · exact ⟨h0, h1, by linarith [le_max_right B 1]⟩
    · obtain ⟨p, hp, hqp⟩ := Set.mem_iUnion₂.1 hq
      have ht := Sec_subset_tube p hqp
      exact ⟨ht.1, ht.2.1, ht.2.2.trans ((hB ⟨p, hp, rfl⟩).trans (le_max_left _ _))⟩
  exact ne_top_of_le_ne_top (volume_tube_ne_top _ (le_trans zero_le_one (le_max_right _ _)))
    (measure_mono hsub)

theorem sector_isClosed {X : Set Point} (hX : X.Finite) (hslab : X ⊆ slab) :
    IsClosed (drawn sectorCl X) := by
  rw [drawn_sector_eq hslab]
  exact cone_isClosed.union (hX.isClosed_biUnion fun p _ => isClosed_Sec p)

/-- **A5–A8 for the sector rule.** The sector drawing of finitely many places in the slab is an
admissible state space: measurable (A8), contains the cone (A5), within the slab (A7), finite
volume (A8). A6 (every place drawn) is `sectorSpace_contains`. -/
def sectorSpace (X : Set Point) (hX : X.Finite) (hslab : X ⊆ slab) : StateSpace where
  carrier := drawn sectorCl X
  measurable := (sector_isClosed hX hslab).measurableSet
  cone_subset := fun p hp => sectorCl.le_closure (X ∪ cone) (Set.mem_union_right X hp)
  slab := by
    rw [drawn_sector_eq hslab]
    rintro q (hq | hq)
    · exact ⟨hq.1, hq.2.1⟩
    · obtain ⟨p, -, hqp⟩ := Set.mem_iUnion₂.1 hq
      exact hqp.1
  finite := sector_volume_ne_top hX hslab

theorem sectorSpace_contains (X : Set Point) (hX : X.Finite) (hslab : X ⊆ slab) :
    X ⊆ (sectorSpace X hX hslab).carrier :=
  fun _ hp => sectorCl.le_closure (X ∪ cone) (Set.mem_union_left cone hp)

theorem sectorSpace_gap (X : Set Point) (hX : X.Finite) (hslab : X ⊆ slab) :
    (sectorSpace X hX hslab).residualVolume = gapOf sectorCl X := rfl

theorem shadowSpace_contains (X : Set Point) (hX : X.Finite)
    (hslab : ∀ p ∈ X, 0 ≤ p.2 ∧ p.2 ≤ 1) : X ⊆ (shadowSpace X hX hslab).carrier :=
  fun _ hp => shadowCl.le_closure (X ∪ cone) (Set.mem_union_left cone hp)

/-! ## 2. A-dominance -/

/-- ADDED (FINDINGS §11.4): `q` **A-dominates** `p`: `p`'s direction from A lies in the closed
cone of directions spanned by the cone and `q`, and `p` is no farther from A than `q`. No azimuth
assumption: direction containment is azimuth-aware. -/
def ADom (p q : Point) : Prop := p ∈ Cdir {q} ∧ distA p ≤ distA q

theorem aDom_refl (p : Point) : ADom p p := ⟨mem_Cdir_self p, le_rfl⟩

theorem aDom_trans {p q r : Point} (h₁ : ADom p q) (h₂ : ADom q r) : ADom p r :=
  ⟨Cdir_singleton_subset h₂.1 h₁.1, h₁.2.trans h₂.2⟩

/-- Ray dominance (same height, farther out) implies A-dominance: the tilt and the distance from
A both rise. -/
theorem aDom_of_rayDom {p q : Point} (hp : p.2 ≤ 1) (h : RayDom p q) : ADom p q := by
  refine ⟨fun _ hr => pair_rayDom (snd_le_one_of_accepts_cone hr) hp h (hr q (Or.inr rfl)), ?_⟩
  obtain ⟨hh, c, hc, hq⟩ := h
  rw [distA_le_distA_iff, hq, hh, norm_smul, Real.norm_of_nonneg (by linarith)]
  have h1 : ‖p.1‖ ≤ c * ‖p.1‖ := le_mul_of_one_le_left (norm_nonneg _) hc
  nlinarith [norm_nonneg p.1]

/-- Tilt dominance with no loss of distance from A implies A-dominance (the direction half is the
review's F7, `pair_tiltDom`). -/
theorem aDom_of_tiltDom {p q : Point} (hp : p.2 ≤ 1) (h : TiltDom p q)
    (hd : distA p ≤ distA q) : ADom p q :=
  ⟨fun _ hr => pair_tiltDom (snd_le_one_of_accepts_cone hr) hp h (hr q (Or.inr rfl)), hd⟩

/-- **A-dominance orders sectors.** -/
theorem Sec_mono_of_aDom {p q : Point} (h : ADom p q) : Sec p ⊆ Sec q :=
  fun _ hx => ⟨hx.1, Cdir_singleton_subset h.1 hx.2.1, hx.2.2.trans h.2⟩

theorem mem_Sec_of_aDom {p q : Point} (hp : p ∈ slab) (h : ADom p q) : p ∈ Sec q :=
  Sec_mono_of_aDom h (mem_Sec_self hp)

/-- Within the slab, A-dominance is exactly membership in the sector. -/
theorem aDom_iff_mem_Sec {p q : Point} (hp : p ∈ slab) : ADom p q ↔ p ∈ Sec q :=
  ⟨mem_Sec_of_aDom hp, fun h => ⟨h.2.1, h.2.2⟩⟩

/-- Moving toward A along the ray from A is dominated by the place it started from. -/
theorem aDom_towardA {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) (p : Point) :
    ADom (towardA t p) p := by
  refine ⟨fun r hr => ?_, ?_⟩
  · rw [fromA_towardA, pair_smul_right]
    exact mul_nonneg ht.1 (hr p (Or.inr rfl))
  · rw [distA_le_distA_iff]
    show ‖t • p.1‖ ^ 2 + (1 - (1 - t * (1 - p.2))) ^ 2 ≤ ‖p.1‖ ^ 2 + (1 - p.2) ^ 2
    rw [norm_smul, Real.norm_of_nonneg ht.1]
    have ht2 : t ^ 2 ≤ 1 := by nlinarith [ht.1, ht.2]
    have e : (t * ‖p.1‖) ^ 2 + (1 - (1 - t * (1 - p.2))) ^ 2 =
        t ^ 2 * (‖p.1‖ ^ 2 + (1 - p.2) ^ 2) := by ring
    rw [e]
    have h0 : 0 ≤ ‖p.1‖ ^ 2 + (1 - p.2) ^ 2 := by positivity
    nlinarith

/-! ### Two routes for labelled cells, azimuth free -/

namespace Cells

variable {Label M : Type*} (C : Cells Label M)

/-- ADDED bookkeeping: the cell's old direction from A is not in its new fan. -/
def TurnedIn (s₀ s₁ : M) (l : Label) : Prop := C.pt l s₀ ∉ Cdir {C.pt l s₁}
/-- ADDED bookkeeping: the cell's new direction from A is not in its old fan. -/
def TurnedOut (s₀ s₁ : M) (l : Label) : Prop := C.pt l s₁ ∉ Cdir {C.pt l s₀}
/-- ADDED bookkeeping, the sector sense of "drew in": the new place does not A-dominate the old
(the old direction left the new fan, or the cell came closer to A). -/
def ADrewIn (s₀ s₁ : M) (l : Label) : Prop := ¬ ADom (C.pt l s₀) (C.pt l s₁)
/-- ADDED bookkeeping, the sector sense of "drew out". -/
def ADrewOut (s₀ s₁ : M) (l : Label) : Prop := ¬ ADom (C.pt l s₁) (C.pt l s₀)

/-- Turning in is a case of drawing in: the interior's routes are a sub-case of the sector's. -/
theorem aDrewIn_of_turnedIn {s₀ s₁ : M} {l : Label} (h : C.TurnedIn s₀ s₁ l) :
    C.ADrewIn s₀ s₁ l :=
  fun hA => h hA.1

theorem aDrewOut_of_turnedOut {s₀ s₁ : M} {l : Label} (h : C.TurnedOut s₀ s₁ l) :
    C.ADrewOut s₀ s₁ l :=
  fun hA => h hA.1

theorem pt_mem_slab (l : Label) (s : M) : C.pt l s ∈ slab :=
  ⟨(C.place l s).height_mem.1, (C.place l s).height_mem.2⟩

theorem placesAt_subset_slab (s : M) : C.placesAt s ⊆ slab := by
  rintro _ ⟨l, -, rfl⟩
  exact C.pt_mem_slab l s

/-- **A5–A8, shadow rule, on cells.** Finitely many cells at a moment draw an admissible state
space that contains every cell. Finiteness does not use the height-below-1 field. -/
def shadowSpaceAt (s : M) (hfin : (C.present s).Finite) : StateSpace :=
  shadowSpace (C.placesAt s) (C.placesAt_finite s hfin) (C.slab_placesAt s)

theorem shadowSpaceAt_contains (s : M) (hfin : (C.present s).Finite) :
    C.placesAt s ⊆ (C.shadowSpaceAt s hfin).carrier :=
  shadowSpace_contains _ _ _

/-- **A5–A8, sector rule, on cells.** As for the shadow rule; the sector needs no height-1
exclusion for finiteness (a cell at A's level would still draw a bounded sector). -/
def sectorSpaceAt (s : M) (hfin : (C.present s).Finite) : StateSpace :=
  sectorSpace (C.placesAt s) (C.placesAt_finite s hfin) (C.placesAt_subset_slab s)

theorem sectorSpaceAt_contains (s : M) (hfin : (C.present s).Finite) :
    C.placesAt s ⊆ (C.sectorSpaceAt s hfin).carrier :=
  sectorSpace_contains _ _ _

/-- If no cell ceased and every persisting cell is A-dominated by its successor, the sector drawing
at the end encloses every start cell. -/
theorem sector_encloses {s₀ s₁ : M}
    (h : ∀ l ∈ C.present s₀, l ∈ C.present s₁ ∧ ADom (C.pt l s₀) (C.pt l s₁)) :
    Encloses sectorCl (C.placesAt s₁) (C.placesAt s₀) := by
  rintro _ ⟨l, hl, rfl⟩
  obtain ⟨hl1, hA⟩ := h l hl
  exact mem_drawn_sector (C.placesAt_subset_slab s₁) ⟨l, hl1, rfl⟩
    (mem_Sec_of_aDom (C.pt_mem_slab l s₀) hA)

/-- **The sector gap does not fall** when no cell ceased and every persisting cell is A-dominated
by its successor. Azimuth is free; identity is by label (Will: a turned cell is the [the owner's words; kept in the source repository]). -/
theorem sector_gap_le {s₀ s₁ : M} (hfin : (C.present s₁).Finite)
    (h : ∀ l ∈ C.present s₀, l ∈ C.present s₁ ∧ ADom (C.pt l s₀) (C.pt l s₁)) :
    gapOf sectorCl (C.placesAt s₀) ≤ gapOf sectorCl (C.placesAt s₁) :=
  gap_le_of_encloses sectorCl (C.sector_encloses h)
    (sector_volume_ne_top (C.placesAt_finite s₁ hfin) (C.placesAt_subset_slab s₁))

/-- **Two routes for the sector gap, cells, azimuth free (falling).** The sector gap can fall only
if some cell ceased or some persisting cell drew in (its new place does not A-dominate its old
one). Replaces T27 under Will's free-azimuth answer. -/
theorem sector_two_routes_cell {s₀ s₁ : M} (hfin : (C.present s₁).Finite)
    (hfall : gapOf sectorCl (C.placesAt s₁) < gapOf sectorCl (C.placesAt s₀)) :
    (∃ l, C.Ceased s₀ s₁ l) ∨ (∃ l, C.Persists s₀ s₁ l ∧ C.ADrewIn s₀ s₁ l) := by
  by_contra hno
  refine absurd (C.sector_gap_le hfin fun l hl => ?_) (not_le.mpr hfall)
  have hl1 : l ∈ C.present s₁ := by
    by_contra h1
    exact hno (Or.inl ⟨l, hl, h1⟩)
  refine ⟨hl1, ?_⟩
  by_contra hA
  exact hno (Or.inr ⟨l, ⟨hl, hl1⟩, hA⟩)

/-- **Two routes for the sector gap, cells, azimuth free (rising).** The sector gap can rise only
if some cell appeared or some persisting cell drew out. -/
theorem sector_growth_routes_cell {s₀ s₁ : M} (hfin : (C.present s₀).Finite)
    (hrise : gapOf sectorCl (C.placesAt s₀) < gapOf sectorCl (C.placesAt s₁)) :
    (∃ l, C.Appeared s₀ s₁ l) ∨ (∃ l, C.Persists s₀ s₁ l ∧ C.ADrewOut s₀ s₁ l) := by
  rcases C.sector_two_routes_cell hfin hrise with ⟨l, h1, h2⟩ | ⟨l, ⟨h1, h2⟩, h3⟩
  · exact Or.inl ⟨l, h2, h1⟩
  · exact Or.inr ⟨l, ⟨h2, h1⟩, h3⟩

/-- If no cell ceased and every persisting cell's old direction lies in its new fan, the interior
residual did not fall (direction containment only; no distance, no azimuth hypothesis). -/
theorem irv_le_of_dir {s₀ s₁ : M}
    (h : ∀ l ∈ C.present s₀, l ∈ C.present s₁ ∧ C.pt l s₀ ∈ Cdir {C.pt l s₁}) :
    irv (C.placesAt s₀) ≤ irv (C.placesAt s₁) := by
  apply irv_certificate
  rintro _ ⟨l, hl, rfl⟩
  obtain ⟨hl1, hd⟩ := h l hl
  exact Cdir_singleton_subset_of_mem (X := C.placesAt s₁) ⟨l, hl1, rfl⟩ hd

/-- **Two routes for the interior residual, cells, azimuth free (falling).** It can fall only if
some cell ceased or some persisting cell turned in (its old direction left its new fan). No
finiteness and no drawing rule. Replaces T24 under Will's free-azimuth answer. -/
theorem interior_two_routes_cell_dir {s₀ s₁ : M}
    (hfall : irv (C.placesAt s₁) < irv (C.placesAt s₀)) :
    (∃ l, C.Ceased s₀ s₁ l) ∨ (∃ l, C.Persists s₀ s₁ l ∧ C.TurnedIn s₀ s₁ l) := by
  by_contra hno
  refine absurd (C.irv_le_of_dir fun l hl => ?_) (not_le.mpr hfall)
  have hl1 : l ∈ C.present s₁ := by
    by_contra h1
    exact hno (Or.inl ⟨l, hl, h1⟩)
  refine ⟨hl1, ?_⟩
  by_contra hA
  exact hno (Or.inr ⟨l, ⟨hl, hl1⟩, hA⟩)

/-- **Two routes for the interior residual, cells, azimuth free (rising).** -/
theorem interior_growth_routes_cell_dir {s₀ s₁ : M}
    (hrise : irv (C.placesAt s₀) < irv (C.placesAt s₁)) :
    (∃ l, C.Appeared s₀ s₁ l) ∨ (∃ l, C.Persists s₀ s₁ l ∧ C.TurnedOut s₀ s₁ l) := by
  rcases C.interior_two_routes_cell_dir hrise with ⟨l, h1, h2⟩ | ⟨l, ⟨h1, h2⟩, h3⟩
  · exact Or.inl ⟨l, h2, h1⟩
  · exact Or.inr ⟨l, ⟨h2, h1⟩, h3⟩

/-! ## 3. The mixed move (T28 replacement) -/

/-- **Opposite moves need mixed routes (cells, sector rule, azimuth free).** If the interior
residual rises while the sector gap falls, then some cell appeared or turned out, and some cell
ceased or drew in. Will's ruling that distance from A is measured change is what makes the second
half differ from the first (as of before 2026-11-10; distance from A is now a quantity only, with
no meaning or constraint attached, ledger `dec-20261110-measures-from-a-kept-no-meaning`).

Note 2026-11-11 (agent-written, seal, MUST-DO item 17, tracker #132). Correction: [the owner's words; kept in the source repository] is an agent's paraphrase, not his words, and no ruling of
his says it. His words on the two points it mixes are, verbatim from `theory/APPROVALS.jsonl`: on
motion along a ray from A (R6), [the owner's words; kept in the source repository]
(W-021, answering an agent-written question about a cell that [the owner's words; kept in the source repository]); and
on measuring, [the owner's words; kept in the source repository] (W-022, R7, a message cut off). Neither says that distance from A is measured change. R6 is
closed as moot in the reconciliation register (`records/runs/20261110-reconciliation/REGISTER.md`,
R-17, on his statement of 2026-11-10, ledger `dec-20261110-line-from-a-not-a-question`): W-021 was
approved, not ratified, is not in the approved text, and its one use has no object since the
drawings are archived. This note changes no statement, definition or proof. -/
theorem residuals_oppose_needs_mixed_cell {s₀ s₁ : M} (hfin : (C.present s₁).Finite)
    (hirv : irv (C.placesAt s₀) < irv (C.placesAt s₁))
    (hgap : gapOf sectorCl (C.placesAt s₁) < gapOf sectorCl (C.placesAt s₀)) :
    ((∃ l, C.Appeared s₀ s₁ l) ∨ (∃ l, C.Persists s₀ s₁ l ∧ C.TurnedOut s₀ s₁ l)) ∧
    ((∃ l, C.Ceased s₀ s₁ l) ∨ (∃ l, C.Persists s₀ s₁ l ∧ C.ADrewIn s₀ s₁ l)) :=
  ⟨C.interior_growth_routes_cell_dir hirv, C.sector_two_routes_cell hfin hgap⟩

/-- The mirror: the interior residual falls while the sector gap rises. -/
theorem residuals_oppose_needs_mixed_cell' {s₀ s₁ : M} (hfin : (C.present s₀).Finite)
    (hirv : irv (C.placesAt s₁) < irv (C.placesAt s₀))
    (hgap : gapOf sectorCl (C.placesAt s₀) < gapOf sectorCl (C.placesAt s₁)) :
    ((∃ l, C.Ceased s₀ s₁ l) ∨ (∃ l, C.Persists s₀ s₁ l ∧ C.TurnedIn s₀ s₁ l)) ∧
    ((∃ l, C.Appeared s₀ s₁ l) ∨ (∃ l, C.Persists s₀ s₁ l ∧ C.ADrewOut s₀ s₁ l)) :=
  ⟨C.interior_two_routes_cell_dir hirv, C.sector_growth_routes_cell hfin hgap⟩

/-- **The mixed move, one cell.** With at most one cell and no appearance or cessation, if the
interior residual rises and the sector gap falls, the cell's new direction left its old fan and
its new place does not A-dominate its old one: a turn out together with a draw in. -/
theorem mixed_move_single [Subsingleton Label] {s₀ s₁ : M} (hfin : (C.present s₁).Finite)
    (hna : ∀ l, ¬ C.Appeared s₀ s₁ l) (hnc : ∀ l, ¬ C.Ceased s₀ s₁ l)
    (hirv : irv (C.placesAt s₀) < irv (C.placesAt s₁))
    (hgap : gapOf sectorCl (C.placesAt s₁) < gapOf sectorCl (C.placesAt s₀)) :
    ∃ l, C.Persists s₀ s₁ l ∧ C.pt l s₁ ∉ Cdir {C.pt l s₀} ∧
      ¬ ADom (C.pt l s₀) (C.pt l s₁) := by
  obtain ⟨h1, h2⟩ := C.residuals_oppose_needs_mixed_cell hfin hirv hgap
  rcases h1 with ⟨l, hl⟩ | ⟨l, hp, hto⟩
  · exact absurd hl (hna l)
  rcases h2 with ⟨l', hl'⟩ | ⟨l', -, hdi⟩
  · exact absurd hl' (hnc l')
  rw [Subsingleton.elim l' l] at hdi
  exact ⟨l, hp, hto, hdi⟩

end Cells

/-! ### The witness move `(3,0,0) → (0.05,0,0.99)` under the sector rule -/

lemma cone_distA_le (x : Point) (hx : x ∈ cone) :
    ‖x.1‖ ^ 2 + (1 - x.2) ^ 2 ≤ 2 := by
  obtain ⟨h0, h1, hn⟩ := hx
  have : ‖x.1‖ ^ 2 ≤ (1 - x.2) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hn 2
  nlinarith

/-- A place in the slab at distance at least `√2` from A has its whole shadow inside its sector
(the cone lies within `√2` of A). -/
theorem shadowOf_subset_Sec {p : Point} (hp : p ∈ slab)
    (hd : 2 ≤ ‖p.1‖ ^ 2 + (1 - p.2) ^ 2) : shadowOf p ⊆ Sec p := by
  apply convexHull_min _ (convex_Sec p)
  rintro x (hx | hx)
  · rw [Set.mem_singleton_iff] at hx
    subst hx
    exact mem_Sec_self hp
  · exact ⟨⟨hx.1, hx.2.1⟩, cone_subset_Cdir {p} hx,
      distA_le_distA_iff.2 ((cone_distA_le x hx).trans hd)⟩

lemma toPoint_cellP_sq : ‖(toPoint cellP).1‖ ^ 2 + (1 - (toPoint cellP).2) ^ 2 = 10 := by
  rw [toPoint_axisDist]
  show cellP.axisDist ^ 2 + (1 - cellP.height) ^ 2 = 10
  norm_num [cellP]

lemma toPoint_cellP'_sq :
    ‖(toPoint cellP').1‖ ^ 2 + (1 - (toPoint cellP').2) ^ 2 = 26 / 10000 := by
  rw [toPoint_axisDist]
  show cellP'.axisDist ^ 2 + (1 - cellP'.height) ^ 2 = 26 / 10000
  norm_num [cellP']

lemma toPoint_mem_slab (p : Place) : toPoint p ∈ slab := ⟨p.height_mem.1, p.height_mem.2⟩

/-- Sector gap at the start: at least `4π/75`, because the hull drawing of the start lies in its
sector. -/
theorem sector_gap_cellP_ge : 4 * π / 75 ≤ gapOf sectorCl {toPoint cellP} := by
  have hslab : ({toPoint cellP} : Set Point) ⊆ slab :=
    Set.singleton_subset_iff.2 (toPoint_mem_slab cellP)
  have hsub : drawn (convexHull ℝ) {toPoint cellP} ⊆ drawn sectorCl {toPoint cellP} := by
    intro x hx
    have hx' : x ∈ shadowOf (toPoint cellP) := hx
    exact mem_drawn_sector hslab (Set.mem_singleton _)
      (shadowOf_subset_Sec (toPoint_mem_slab cellP) (by rw [toPoint_cellP_sq]; norm_num) hx')
  have hfin := sector_volume_ne_top (Set.finite_singleton (toPoint cellP)) hslab
  have hle : gapOf (convexHull ℝ) {toPoint cellP} ≤ gapOf sectorCl {toPoint cellP} := by
    unfold gapOf
    have := ENNReal.toReal_mono hfin (measure_mono hsub)
    linarith
  exact hull_gap_cellP_ge.trans hle

/-- A thin solid around A of slice radius `z²⁰/5`: it contains every place within `0.051` of A. -/
def nearApex : Set Point := {p | 0 ≤ p.2 ∧ p.2 ≤ 1 ∧ ‖p.1‖ ≤ (fun z : ℝ => z ^ 20 / 5) p.2}

theorem volume_nearApex : volume nearApex = ENNReal.ofReal (π / 1025) := by
  rw [nearApex, volume_slices (fun z : ℝ => z ^ 20 / 5) (by fun_prop)
    (fun z hz => by have := hz.1; positivity)]
  congr 1
  have e : (fun z : ℝ => (z ^ 20 / 5) ^ 2 * π) = fun z => (π / 25) * z ^ 40 := by
    funext z; ring
  rw [e, intervalIntegral.integral_const_mul, integral_pow]
  norm_num
  ring

theorem Sec_cellP'_subset : Sec (toPoint cellP') ⊆ nearApex := by
  rintro q ⟨⟨h0, h1⟩, -, hd⟩
  rw [distA_le_distA_iff, toPoint_cellP'_sq] at hd
  have hn : ‖q.1‖ ^ 2 ≤ 26 / 10000 := by nlinarith [sq_nonneg (1 - q.2)]
  have hh : (1 - q.2) ^ 2 ≤ 26 / 10000 := by nlinarith [sq_nonneg ‖q.1‖]
  have hq2 : 949 / 1000 ≤ q.2 := by nlinarith
  have hn' : ‖q.1‖ ≤ 51 / 1000 := by nlinarith [norm_nonneg q.1]
  have hp : (949 / 1000 : ℝ) ^ 20 ≤ q.2 ^ 20 := pow_le_pow_left₀ (by norm_num) hq2 20
  refine ⟨h0, h1, ?_⟩
  show ‖q.1‖ ≤ q.2 ^ 20 / 5
  have : (51 / 1000 : ℝ) * 5 ≤ (949 / 1000 : ℝ) ^ 20 := by norm_num
  linarith

/-- Sector gap at the end: at most `π/1025`. -/
theorem sector_gap_cellP'_le : gapOf sectorCl {toPoint cellP'} ≤ π / 1025 := by
  have hslab : ({toPoint cellP'} : Set Point) ⊆ slab :=
    Set.singleton_subset_iff.2 (toPoint_mem_slab cellP')
  have hsub : drawn sectorCl {toPoint cellP'} ⊆ cone ∪ nearApex := by
    rw [drawn_sector_eq hslab]
    rintro q (hq | hq)
    · exact Or.inl hq
    · obtain ⟨p, hp, hqp⟩ := Set.mem_iUnion₂.1 hq
      rw [Set.mem_singleton_iff] at hp
      subst hp
      exact Or.inr (Sec_cellP'_subset hqp)
  have hvol : volume (drawn sectorCl {toPoint cellP'}) ≤
      ENNReal.ofReal (π / 3) + ENNReal.ofReal (π / 1025) := by
    calc volume (drawn sectorCl {toPoint cellP'}) ≤ volume (cone ∪ nearApex) := measure_mono hsub
      _ ≤ volume cone + volume nearApex := measure_union_le _ _
      _ = _ := by rw [volume_cone, volume_nearApex]
  have h := ENNReal.toReal_mono (by finiteness) hvol
  rw [ENNReal.toReal_add ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_ofReal (by positivity)] at h
  unfold gapOf
  linarith

theorem moveModel_sector_gap_falls :
    gapOf sectorCl (moveModel.placesAt true) < gapOf sectorCl (moveModel.placesAt false) := by
  rw [moveModel_placesAt, moveModel_placesAt]
  have h1 := sector_gap_cellP'_le
  have h2 := sector_gap_cellP_ge
  have hpi := Real.pi_pos
  show gapOf sectorCl {toPoint cellP'} < gapOf sectorCl {toPoint cellP}
  linarith

/-- **The mixed move, instantiated.** On the one-cell move `(3,0,0) → (0.05,0,0.99)` (no
appearance, no cessation), the interior residual rises and the sector gap falls; so, by
`Cells.mixed_move_single`, the cell turned out (new direction outside the old fan) and drew in
(the new place does not A-dominate the old). -/
theorem moveModel_mixed_move :
    irv (moveModel.placesAt false) < irv (moveModel.placesAt true) ∧
    gapOf sectorCl (moveModel.placesAt true) < gapOf sectorCl (moveModel.placesAt false) ∧
    moveModel.pt () true ∉ Cdir {moveModel.pt () false} ∧
    ¬ ADom (moveModel.pt () false) (moveModel.pt () true) := by
  obtain ⟨l, -, hto, hdi⟩ := moveModel.mixed_move_single (s₀ := false) (s₁ := true)
    (Set.toFinite _) (fun _ => moveModel_not_appeared) (fun _ => moveModel_not_ceased)
    moveModel_irv_rises moveModel_sector_gap_falls
  exact ⟨moveModel_irv_rises, moveModel_sector_gap_falls, hto, hdi⟩

/-! ## 4. Direction-only rules cannot register radial motion (the Letta report's Theorem 3.1) -/

/-- Two places on one ray from A span the same closed cone of directions. -/
theorem Cdir_ray {p p' : Point} {c : ℝ} (hc : 0 < c) (h : fromA p' = c • fromA p) :
    Cdir {p'} = Cdir {p} := by
  have key : ∀ r : Point, (∀ x ∈ cone ∪ {p'}, 0 ≤ pair (fromA r) (fromA x)) ↔
      (∀ x ∈ cone ∪ {p}, 0 ≤ pair (fromA r) (fromA x)) := by
    intro r
    have hpp : 0 ≤ pair (fromA r) (fromA p') ↔ 0 ≤ pair (fromA r) (fromA p) := by
      rw [h, pair_smul_right]
      exact ⟨fun h' => nonneg_of_mul_nonneg_right h' hc, fun h' => mul_nonneg hc.le h'⟩
    constructor
    · rintro hr x (hx | hx)
      · exact hr x (Or.inl hx)
      · rw [Set.mem_singleton_iff] at hx; subst hx; exact hpp.1 (hr p' (Or.inr rfl))
    · rintro hr x (hx | hx)
      · exact hr x (Or.inl hx)
      · rw [Set.mem_singleton_iff] at hx; subst hx; exact hpp.2 (hr p (Or.inr rfl))
  ext x
  rw [mem_Cdir, mem_Cdir]
  exact forall_congr' fun r => imp_congr (key r) Iff.rfl

/-- **Any functional of the cone of directions is constant along each ray from A.** -/
theorem dirOnly_const_on_rays (G : Set Point → ℝ) {p p' : Point} {c : ℝ} (hc : 0 < c)
    (h : fromA p' = c • fromA p) : G (Cdir {p'}) = G (Cdir {p}) := by
  rw [Cdir_ray hc h]

/-- **A gap monotone in the order of direction cones is constant along each ray from A.** -/
theorem cdirMonotone_const_on_rays (g : Set Point → ℝ)
    (hg : ∀ X Y, Cdir X ⊆ Cdir Y → g X ≤ g Y) {p p' : Point} {c : ℝ} (hc : 0 < c)
    (h : fromA p' = c • fromA p) : g {p'} = g {p} := by
  have e := Cdir_ray hc h
  exact le_antisymm (hg _ _ e.le) (hg _ _ e.ge)

/-- **Theorem 3.1 (Letta), in Lean.** No gap that is monotone in the order of direction cones can
register motion along a ray from A: moving a single place toward A by any factor `t > 0` leaves it
unchanged. Will's ruling that such motion is measured change (R6) therefore excludes every
direction-only drawing rule, the fan rule of FINDINGS §10 among them. (2026-11-10, agent note:
the drawings are archived (W-085 to W-087) and cells are fixed places (W-090); whether R6 still
stands is open and is Will's, reconciliation register R-17.)

Note 2026-11-11 (agent-written, seal, MUST-DO item 17, tracker #132). Correction: [the owner's words; kept in the source repository] is an agent's paraphrase of W-021, whose words are,
verbatim from `theory/APPROVALS.jsonl`, [the owner's words; kept in the source repository], answering an agent-written question about a cell that [the owner's words; kept in the source repository]. His
words on distance from A are W-022 (R7): [the owner's words; kept in the source repository] (a message cut off); they do not say that motion along a ray from A is
measured change. The 2026-11-10 note above is stale on one point: R6 is no longer open. The
reconciliation register (`records/runs/20261110-reconciliation/REGISTER.md`, R-17) closed it as
moot on his statement of 2026-11-10 (ledger `dec-20261110-line-from-a-not-a-question`). This note
changes no statement, definition or proof. -/
theorem cdirMonotone_not_strictly_radial (g : Set Point → ℝ)
    (hg : ∀ X Y, Cdir X ⊆ Cdir Y → g X ≤ g Y) :
    ¬ ∃ p : Point, ∃ t : ℝ, 0 < t ∧ g {towardA t p} < g {p} := by
  rintro ⟨p, t, ht, hlt⟩
  rw [cdirMonotone_const_on_rays g hg ht (fromA_towardA t p)] at hlt
  exact lt_irrefl _ hlt

/-- The interior residual is itself direction-only. -/
theorem irv_Cdir (X : Set Point) : irv (Cdir X) = irv X := by
  unfold irv
  rw [exprInterior_Cdir]

theorem irv_cdirMonotone : ∀ X Y : Set Point, Cdir X ⊆ Cdir Y → irv X ≤ irv Y := by
  intro X Y h
  rw [← irv_Cdir X, ← irv_Cdir Y]
  exact irv_le_of_subset (exprInterior_anti h)

/-! ## 5. One-cell closed forms (partial) -/

/-! ### 5a. The planar slice: the hull of the unit disc and a point at distance `R` -/

/-- The hull of the unit disc and the point `R • e0`: the horizontal section of the hull drawing of
a base-plane cell (scaled by depth, of an elevated cell's top part). -/
def iceCream (R : ℝ) : Set Plane := convexHull ℝ (Metric.closedBall (0 : Plane) 1 ∪ {R • e0})

/-- Its explicit form: between the two tangent lines from `R • e0`, and either in the disc or
beyond the tangency chord `x = 1/R`. -/
def iceCreamSet (R : ℝ) : Set Plane :=
  {y | Real.sqrt (R ^ 2 - 1) * |y.ofLp 1| ≤ R - y.ofLp 0 ∧ (1 / R ≤ y.ofLp 0 ∨ ‖y‖ ≤ 1)}

section iceCream

variable {R : ℝ}

lemma sqrt_R_sq (hR : 1 < R) : Real.sqrt (R ^ 2 - 1) ^ 2 = R ^ 2 - 1 :=
  Real.sq_sqrt (by nlinarith)

lemma sqrt_R_pos (hR : 1 < R) : 0 < Real.sqrt (R ^ 2 - 1) := Real.sqrt_pos.2 (by nlinarith)

/-- The disc lies between the two tangent lines from `R • e0`. -/
lemma disc_tangent (hR : 1 < R) {y : Plane} (hy : ‖y‖ ≤ 1) :
    Real.sqrt (R ^ 2 - 1) * |y.ofLp 1| ≤ R - y.ofLp 0 := by
  set s := Real.sqrt (R ^ 2 - 1)
  have hs2 := sqrt_R_sq hR
  have hs := sqrt_R_pos hR
  have hn : y.ofLp 0 ^ 2 + |y.ofLp 1| ^ 2 ≤ 1 := by
    rw [sq_abs, ← norm_sq_ofLp]; nlinarith [norm_nonneg y]
  have hu := abs_nonneg (y.ofLp 1)
  -- Cauchy–Schwarz: (x + s u)² ≤ (x² + u²)(1 + s²) ≤ R²
  have hcs : (y.ofLp 0 + s * |y.ofLp 1|) ^ 2 ≤ R ^ 2 := by
    nlinarith [sq_nonneg (y.ofLp 0 * s - |y.ofLp 1|)]
  nlinarith

lemma iceCreamSet_left (hR : 1 < R) {y : Plane} (hx : y.ofLp 0 ≤ 1 / R)
    (hy : y ∈ iceCreamSet R) : ‖y‖ ≤ 1 := by
  rcases hy.2 with h | h
  · have hx' : y.ofLp 0 = 1 / R := le_antisymm hx h
    have hs2 := sqrt_R_sq hR
    have hs := sqrt_R_pos hR
    have hR0 : 0 < R := by linarith
    have h1 := hy.1
    rw [hx'] at h1
    -- s |v| ≤ R - 1/R gives v² ≤ (R² - 1)/R²
    have hv : Real.sqrt (R ^ 2 - 1) * |y.ofLp 1| * R ≤ R ^ 2 - 1 := by
      have := mul_le_mul_of_nonneg_right h1 hR0.le
      rwa [sub_mul, one_div, inv_mul_cancel₀ hR0.ne', ← sq] at this
    have hv2 : |y.ofLp 1| * R ≤ Real.sqrt (R ^ 2 - 1) := by
      by_contra hc
      push Not at hc
      nlinarith [abs_nonneg (y.ofLp 1)]
    have hsq : (|y.ofLp 1| * R) ^ 2 ≤ R ^ 2 - 1 := by
      rw [← hs2]; exact pow_le_pow_left₀ (by positivity) hv2 2
    have hn : ‖y‖ ^ 2 ≤ 1 := by
      rw [norm_sq_ofLp, hx', ← sq_abs (y.ofLp 1)]
      have hR2 : 0 < R ^ 2 := by positivity
      rw [mul_pow] at hsq
      have : |y.ofLp 1| ^ 2 ≤ (R ^ 2 - 1) / R ^ 2 := by rw [le_div_iff₀ hR2]; linarith
      calc (1 / R) ^ 2 + |y.ofLp 1| ^ 2 ≤ (1 / R) ^ 2 + (R ^ 2 - 1) / R ^ 2 := by linarith
        _ = 1 := by field_simp; ring
    nlinarith [norm_nonneg y]
  · exact h

lemma ofLp_comb (a b : ℝ) (y z : Plane) (i : Fin 2) :
    (a • y + b • z).ofLp i = a * y.ofLp i + b * z.ofLp i := by simp

/-- The explicit form is convex. -/
theorem convex_iceCreamSet (hR : 1 < R) : Convex ℝ (iceCreamSet R) := by
  set s := Real.sqrt (R ^ 2 - 1) with hs_def
  have hs := sqrt_R_pos hR
  have hR0 : 0 < R := by linarith
  -- the wedge between the tangent lines is convex
  have hW : ∀ y z : Plane, ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → a + b = 1 →
      s * |y.ofLp 1| ≤ R - y.ofLp 0 → s * |z.ofLp 1| ≤ R - z.ofLp 0 →
      s * |(a • y + b • z).ofLp 1| ≤ R - (a • y + b • z).ofLp 0 := by
    intro y z a b ha hb hab hy hz
    rw [ofLp_comb, ofLp_comb]
    have ht : |a * y.ofLp 1 + b * z.ofLp 1| ≤ a * |y.ofLp 1| + b * |z.ofLp 1| := by
      calc |a * y.ofLp 1 + b * z.ofLp 1| ≤ |a * y.ofLp 1| + |b * z.ofLp 1| := abs_add_le _ _
        _ = a * |y.ofLp 1| + b * |z.ofLp 1| := by
          rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
    have := mul_le_mul_of_nonneg_left ht hs.le
    have h1 := mul_le_mul_of_nonneg_left hy ha
    have h2 := mul_le_mul_of_nonneg_left hz hb
    have hR' : R = a * R + b * R := by rw [← add_mul, hab, one_mul]
    nlinarith
  -- the mixed case: a disc point and a point beyond the chord
  have hmix : ∀ y z : Plane, ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → a + b = 1 →
      ‖y‖ ≤ 1 → y.ofLp 0 < 1 / R → z ∈ iceCreamSet R → 1 / R ≤ z.ofLp 0 →
      (a • y + b • z).ofLp 0 < 1 / R → ‖a • y + b • z‖ ≤ 1 := by
    intro y z a b ha hb hab hy hya hz hza hw
    have hdz : 0 < z.ofLp 0 - y.ofLp 0 := by linarith
    set σ := (1 / R - y.ofLp 0) / (z.ofLp 0 - y.ofLp 0) with hσ
    have hσ0 : 0 < σ := div_pos (by linarith) hdz
    have hσ1 : σ ≤ 1 := (div_le_one hdz).2 (by linarith)
    set m : Plane := (1 - σ) • y + σ • z with hm
    have hm0 : m.ofLp 0 = 1 / R := by
      rw [hm, ofLp_comb, hσ]; field_simp; ring
    have hmW : s * |m.ofLp 1| ≤ R - m.ofLp 0 :=
      hW y z (1 - σ) σ (by linarith) hσ0.le (by ring) (disc_tangent hR hy) hz.1
    have hmS : m ∈ iceCreamSet R := ⟨hmW, Or.inr (by
      have : ‖m‖ ≤ 1 := iceCreamSet_left hR hm0.le ⟨hmW, Or.inl hm0.ge⟩
      exact this)⟩
    have hmn : ‖m‖ ≤ 1 := iceCreamSet_left hR hm0.le hmS
    have hw0 : (a • y + b • z).ofLp 0 = y.ofLp 0 + b * (z.ofLp 0 - y.ofLp 0) := by
      rw [ofLp_comb]; have : a = 1 - b := by linarith
      rw [this]; ring
    have hbσ : b ≤ σ := by
      rw [hσ, le_div_iff₀ hdz]; linarith
    set l := b / σ with hl
    have hl0 : 0 ≤ l := div_nonneg hb hσ0.le
    have hl1 : l ≤ 1 := (div_le_one hσ0).2 hbσ
    have hvec : a • y + b • z = (1 - l) • y + l • m := by
      have ha' : a = 1 - b := by linarith
      ext i
      simp only [ofLp_comb, hm, hl, ha']
      field_simp
      ring
    rw [hvec]
    have hy' : y ∈ Metric.closedBall (0 : Plane) 1 := by simpa using hy
    have hm' : m ∈ Metric.closedBall (0 : Plane) 1 := by simpa using hmn
    have := convex_closedBall (0 : Plane) 1 hy' hm' (by linarith) hl0 (sub_add_cancel 1 l)
    rw [Metric.mem_closedBall, dist_zero_right] at this
    exact this
  intro y hy z hz a b ha hb hab
  refine ⟨hW y z a b ha hb hab hy.1 hz.1, ?_⟩
  by_cases hw : 1 / R ≤ (a • y + b • z).ofLp 0
  · exact Or.inl hw
  · push Not at hw
    right
    by_cases hya : y.ofLp 0 < 1 / R
    · by_cases hza : z.ofLp 0 < 1 / R
      · have hy' : y ∈ Metric.closedBall (0 : Plane) 1 := by
          simpa using iceCreamSet_left hR hya.le hy
        have hz' : z ∈ Metric.closedBall (0 : Plane) 1 := by
          simpa using iceCreamSet_left hR hza.le hz
        simpa using convex_closedBall (0 : Plane) 1 hy' hz' ha hb hab
      · push Not at hza
        exact hmix y z a b ha hb hab (iceCreamSet_left hR hya.le hy) hya hz hza hw
    · push Not at hya
      by_cases hza : z.ofLp 0 < 1 / R
      · rw [add_comm] at hw ⊢
        exact hmix z y b a hb ha (by linarith) (iceCreamSet_left hR hza.le hz) hza hy hya hw
      · push Not at hza
        exfalso
        rw [ofLp_comb] at hw
        have h1 := mul_le_mul_of_nonneg_left hya ha
        have h2 := mul_le_mul_of_nonneg_left hza hb
        have : a * (1 / R) + b * (1 / R) = 1 / R := by rw [← add_mul, hab, one_mul]
        linarith

theorem iceCream_eq (hR : 1 < R) : iceCream R = iceCreamSet R := by
  set s := Real.sqrt (R ^ 2 - 1) with hs_def
  have hs := sqrt_R_pos hR
  have hs2 := sqrt_R_sq hR
  have hR0 : 0 < R := by linarith
  apply Set.Subset.antisymm
  · apply convexHull_min _ (convex_iceCreamSet hR)
    rintro y (hy | hy)
    · have hy' : ‖y‖ ≤ 1 := by simpa using hy
      exact ⟨disc_tangent hR hy', Or.inr hy'⟩
    · rw [Set.mem_singleton_iff] at hy
      subst hy
      have h0 : (R • e0).ofLp 0 = R := by simp [e0]
      have h1 : (R • e0).ofLp 1 = 0 := by simp [e0]
      refine ⟨by rw [h0, h1]; simp, Or.inl ?_⟩
      rw [h0, div_le_iff₀ hR0]; nlinarith
  · intro y hy
    by_cases hd : ‖y‖ ≤ 1
    · exact subset_convexHull ℝ _ (Or.inl (by simpa using hd))
    have hx : 1 / R ≤ y.ofLp 0 := by
      rcases hy.2 with h | h
      · exact h
      · exact absurd h hd
    have hxR : y.ofLp 0 ≤ R := by nlinarith [hy.1, abs_nonneg (y.ofLp 1)]
    have hRa : 0 < R - 1 / R := by
      rw [sub_pos, div_lt_iff₀ hR0]; nlinarith
    set μ := (R - y.ofLp 0) / (R - 1 / R) with hμ
    have hμ0 : 0 ≤ μ := div_nonneg (by linarith) hRa.le
    have hμ1 : μ ≤ 1 := (div_le_one hRa).2 (by linarith)
    by_cases hμz : μ = 0
    · -- `y` is the tip
      have hx' : y.ofLp 0 = R := by
        rw [hμ, div_eq_zero_iff] at hμz
        rcases hμz with h | h
        · linarith
        · linarith
      have hv : y.ofLp 1 = 0 := by
        have := hy.1
        rw [hx', sub_self] at this
        have : |y.ofLp 1| = 0 := le_antisymm
          (by nlinarith [abs_nonneg (y.ofLp 1)]) (abs_nonneg _)
        exact abs_eq_zero.1 this
      have : y = R • e0 := by
        ext i; fin_cases i
        · simp [e0, hx']
        · simp [e0, hv]
      exact subset_convexHull ℝ _ (Or.inr this)
    have hμpos : 0 < μ := lt_of_le_of_ne hμ0 (Ne.symm hμz)
    -- the chord point
    set c : Plane := !₂[1 / R, y.ofLp 1 / μ] with hc
    have hc0 : c.ofLp 0 = 1 / R := by simp [hc]
    have hc1 : c.ofLp 1 = y.ofLp 1 / μ := by simp [hc]
    have hcin : c ∈ iceCreamSet R := by
      refine ⟨?_, Or.inl hc0.ge⟩
      rw [hc0, hc1, abs_div, abs_of_pos hμpos]
      have h1 := hy.1
      have : s * |y.ofLp 1| ≤ (R - 1 / R) * μ := by
        rw [hμ, mul_div_cancel₀ _ hRa.ne']; exact h1
      rw [mul_div_assoc', div_le_iff₀ hμpos]
      exact this
    have hcd : c ∈ Metric.closedBall (0 : Plane) 1 := by
      simpa using iceCreamSet_left hR hc0.le hcin
    have hseg := segment_subset_convexHull (𝕜 := ℝ) (s := Metric.closedBall (0 : Plane) 1 ∪ {R • e0})
      (Or.inl hcd) (Or.inr rfl)
    apply hseg
    refine ⟨μ, 1 - μ, hμ0, by linarith, by ring, ?_⟩
    ext i; fin_cases i
    · simp only [Fin.zero_eta, Fin.isValue, ofLp_comb, hc0]
      have : (R • e0).ofLp 0 = R := by simp [e0]
      rw [this]
      calc μ * (1 / R) + (1 - μ) * R = R - μ * (R - 1 / R) := by ring
        _ = y.ofLp 0 := by rw [hμ, div_mul_cancel₀ _ hRa.ne']; ring
    · simp only [Fin.mk_one, Fin.isValue, ofLp_comb, hc1]
      have : (R • e0).ofLp 1 = 0 := by simp [e0]
      rw [this, mul_div_cancel₀ _ hμpos.ne']; ring

lemma mem_iceCreamSet_iff (hR : 1 < R) (y : Plane) :
    y ∈ iceCreamSet R ↔ (y.ofLp 0 ≤ 1 / R ∧ ‖y‖ ≤ 1) ∨
      (1 / R < y.ofLp 0 ∧ Real.sqrt (R ^ 2 - 1) * |y.ofLp 1| ≤ R - y.ofLp 0) := by
  constructor
  · intro hy
    by_cases hx : y.ofLp 0 ≤ 1 / R
    · exact Or.inl ⟨hx, iceCreamSet_left hR hx hy⟩
    · exact Or.inr ⟨lt_of_not_ge hx, hy.1⟩
  · rintro (⟨-, h⟩ | ⟨hx, h⟩)
    · exact ⟨disc_tangent hR h, Or.inr h⟩
    · exact ⟨h, Or.inl hx.le⟩

/-- The left piece (the disc up to the chord) in coordinates. -/
def icL (R : ℝ) : Set (ℝ × ℝ) :=
  {p | p.1 ∈ Set.Icc (-1 : ℝ) (1 / R) ∧
    p.2 ∈ Set.Icc (-Real.sqrt (1 - p.1 ^ 2)) (Real.sqrt (1 - p.1 ^ 2))}

/-- The right piece (the triangle beyond the chord) in coordinates. -/
def icR (R : ℝ) : Set (ℝ × ℝ) :=
  {p | p.1 ∈ Set.Ioc (1 / R) R ∧
    p.2 ∈ Set.Icc (-((R - p.1) / Real.sqrt (R ^ 2 - 1))) ((R - p.1) / Real.sqrt (R ^ 2 - 1))}

lemma iceCreamSet_preimage (hR : 1 < R) :
    iceCreamSet R = (fun y : Plane => (y.ofLp 0, y.ofLp 1)) ⁻¹' (icL R ∪ icR R) := by
  have hs := sqrt_R_pos hR
  ext y
  rw [mem_iceCreamSet_iff hR, Set.mem_preimage, Set.mem_union]
  have hn := norm_sq_ofLp y
  constructor
  · rintro (⟨hx, hd⟩ | ⟨hx, h⟩)
    · left
      have hsq : y.ofLp 0 ^ 2 + y.ofLp 1 ^ 2 ≤ 1 := by rw [← hn]; nlinarith [norm_nonneg y]
      have h1sub : 0 ≤ 1 - y.ofLp 0 ^ 2 := by nlinarith [sq_nonneg (y.ofLp 1)]
      have habs : |y.ofLp 1| ≤ Real.sqrt (1 - y.ofLp 0 ^ 2) := by
        rw [Real.le_sqrt (abs_nonneg _) h1sub, sq_abs]; linarith
      have hx1 : -1 ≤ y.ofLp 0 := by
        have : |y.ofLp 0| ≤ 1 := (sq_le_one_iff_abs_le_one _).1 (by nlinarith [sq_nonneg (y.ofLp 1)])
        exact (abs_le.1 this).1
      exact ⟨⟨hx1, hx⟩, (abs_le.1 habs).1, (abs_le.1 habs).2⟩
    · right
      have hxR : y.ofLp 0 ≤ R := by nlinarith [abs_nonneg (y.ofLp 1)]
      have habs : |y.ofLp 1| ≤ (R - y.ofLp 0) / Real.sqrt (R ^ 2 - 1) := by
        rw [le_div_iff₀ hs]; linarith
      exact ⟨⟨hx, hxR⟩, (abs_le.1 habs).1, (abs_le.1 habs).2⟩
  · rintro (⟨⟨hx1, hx⟩, hy1, hy2⟩ | ⟨⟨hx, -⟩, hy1, hy2⟩)
    · left
      refine ⟨hx, ?_⟩
      have hR0 : 0 < R := by linarith
      have hx2 : y.ofLp 0 ≤ 1 := hx.trans ((div_le_one hR0).2 hR.le)
      have h1sub : 0 ≤ 1 - y.ofLp 0 ^ 2 := by nlinarith
      have habs : |y.ofLp 1| ≤ Real.sqrt (1 - y.ofLp 0 ^ 2) := abs_le.2 ⟨hy1, hy2⟩
      have h2 : y.ofLp 1 ^ 2 ≤ 1 - y.ofLp 0 ^ 2 := by
        rw [← sq_abs, ← Real.sq_sqrt h1sub]
        exact pow_le_pow_left₀ (abs_nonneg _) habs 2
      have : ‖y‖ ^ 2 ≤ 1 := by rw [hn]; linarith
      nlinarith [norm_nonneg y]
    · right
      refine ⟨hx, ?_⟩
      have habs : |y.ofLp 1| ≤ (R - y.ofLp 0) / Real.sqrt (R ^ 2 - 1) := abs_le.2 ⟨hy1, hy2⟩
      rw [le_div_iff₀ hs] at habs; linarith

lemma integral_sqrt_to_chord (a : ℝ) (ha0 : 0 < a) (ha1 : a < 1) :
    ∫ x in (-1 : ℝ)..a, Real.sqrt (1 - x ^ 2) =
      π / 2 - (Real.arccos a - a * Real.sqrt (1 - a ^ 2)) / 2 := by
  have hc : Continuous fun x : ℝ => Real.sqrt (1 - x ^ 2) := by fun_prop
  have hadd := intervalIntegral.integral_add_adjacent_intervals
    (hc.intervalIntegrable (μ := volume) (-1) a) (hc.intervalIntegrable (μ := volume) a 1)
  have hneg := intervalIntegral.integral_comp_neg (a := a) (b := 1)
    (fun x : ℝ => Real.sqrt (1 - x ^ 2))
  simp only [neg_sq] at hneg
  rw [integral_sqrt_one_sub_sq, hneg, integral_sqrt_cap a ha0 ha1] at hadd
  linarith

theorem volume_iceCreamSet (hR : 1 < R) :
    volume (iceCreamSet R) =
      ENNReal.ofReal (π + Real.sqrt (R ^ 2 - 1) - Real.arccos (1 / R)) := by
  set s := Real.sqrt (R ^ 2 - 1) with hs_def
  have hs := sqrt_R_pos hR
  have hs2 := sqrt_R_sq hR
  have hR0 : 0 < R := by linarith
  have ha0 : 0 < 1 / R := by positivity
  have ha1 : 1 / R < 1 := by rw [div_lt_one hR0]; exact hR
  set f : ℝ → ℝ := fun x => -Real.sqrt (1 - x ^ 2) with hf
  set g : ℝ → ℝ := fun x => Real.sqrt (1 - x ^ 2) with hg
  set f' : ℝ → ℝ := fun x => -((R - x) / s) with hf'
  set g' : ℝ → ℝ := fun x => (R - x) / s with hg'
  have hmL : MeasurableSet (icL R) := measurableSet_region_between_cc
    (by fun_prop : Measurable f) (by fun_prop : Measurable g) measurableSet_Icc
  have hmR : MeasurableSet (icR R) := measurableSet_region_between_cc
    (by fun_prop : Measurable f') (by fun_prop : Measurable g') measurableSet_Ioc
  have hdisj : Disjoint (icL R) (icR R) := by
    rw [Set.disjoint_left]
    rintro p ⟨⟨-, h1⟩, -⟩ ⟨⟨h2, -⟩, -⟩
    linarith
  have htr : volume (iceCreamSet R) = (volume : Measure ℝ).prod volume (icL R ∪ icR R) := by
    rw [iceCreamSet_preimage hR]
    exact measurePreserving_plane_ofLp_finTwo.measure_preimage
      (hmL.union hmR).nullMeasurableSet
  rw [htr, measure_union hdisj hmR]
  have hL := volume_region_between_cc_eq_integral f g (Set.Icc (-1 : ℝ) (1 / R))
    (by fun_prop) (by fun_prop) ((by fun_prop : Continuous f).integrableOn_Icc (μ := volume))
    ((by fun_prop : Continuous g).integrableOn_Icc (μ := volume)) measurableSet_Icc
    (fun x _ => le_trans (neg_nonpos.mpr (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _))
  have hRt := volume_region_between_cc_eq_integral f' g' (Set.Ioc (1 / R) R)
    (by fun_prop) (by fun_prop)
    (((by fun_prop : Continuous f').integrableOn_Icc (μ := volume)).mono_set Set.Ioc_subset_Icc_self)
    (((by fun_prop : Continuous g').integrableOn_Icc (μ := volume)).mono_set Set.Ioc_subset_Icc_self)
    measurableSet_Ioc (fun x hx => by
      have : 0 ≤ (R - x) / s := div_nonneg (by linarith [hx.2]) hs.le
      simp only [hf', hg']; linarith)
  change (volume : Measure ℝ).prod volume
      {p : ℝ × ℝ | p.1 ∈ Set.Icc (-1 : ℝ) (1 / R) ∧ p.2 ∈ Set.Icc (f p.1) (g p.1)} +
    (volume : Measure ℝ).prod volume
      {p : ℝ × ℝ | p.1 ∈ Set.Ioc (1 / R) R ∧ p.2 ∈ Set.Icc (f' p.1) (g' p.1)} = _
  rw [hL, hRt]
  have iL : ∫ y in Set.Icc (-1 : ℝ) (1 / R), (g - f) y =
      π - (Real.arccos (1 / R) - 1 / R * Real.sqrt (1 - (1 / R) ^ 2)) := by
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith)]
    have : (fun y => (g - f) y) = fun y => 2 * Real.sqrt (1 - y ^ 2) := by
      funext y; simp only [Pi.sub_apply, hf, hg]; ring
    rw [this, intervalIntegral.integral_const_mul, integral_sqrt_to_chord _ ha0 ha1]
    ring
  have iR : ∫ y in Set.Ioc (1 / R) R, (g' - f') y = (R - 1 / R) ^ 2 / s := by
    rw [← intervalIntegral.integral_of_le (by linarith)]
    have : (fun y => (g' - f') y) = fun y => (2 / s) * (R - y) := by
      funext y; simp only [Pi.sub_apply, hf', hg']; ring
    rw [this, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_sub intervalIntegrable_const intervalIntegral.intervalIntegrable_id,
      intervalIntegral.integral_const, integral_id]
    simp only [smul_eq_mul]
    field_simp
    ring
  rw [iL, iR]
  have hsq : Real.sqrt (1 - (1 / R) ^ 2) = s / R := by
    have hs2' : s ^ 2 = R ^ 2 - 1 := hs2
    rw [show 1 - (1 / R) ^ 2 = (s / R) ^ 2 by
      rw [div_pow s R 2, hs2']; field_simp]
    exact Real.sqrt_sq (by positivity)
  rw [hsq]
  have hpos1 : 0 ≤ π - (Real.arccos (1 / R) - 1 / R * (s / R)) := by
    have := Real.arccos_le_pi (1 / R)
    have : 0 ≤ 1 / R * (s / R) := by positivity
    linarith
  rw [← ENNReal.ofReal_add hpos1 (by positivity)]
  congr 1
  have key : 1 / R * (s / R) + (R - 1 / R) ^ 2 / s = s := by
    have hsne : s ≠ 0 := hs.ne'
    have hs2' : s ^ 2 = R ^ 2 - 1 := hs2
    field_simp
    linear_combination (1 - R ^ 2) * hs2'
  linarith

theorem volume_iceCream (hR : 1 < R) :
    volume (iceCream R) =
      ENNReal.ofReal (π + Real.sqrt (R ^ 2 - 1) - Real.arccos (1 / R)) := by
  rw [iceCream_eq hR, volume_iceCreamSet hR]

theorem isCompact_iceCream (hR : 1 < R) : IsCompact (iceCream R) := by
  rw [iceCream_eq hR]
  have hs := sqrt_R_pos hR
  have hR0 : 0 < R := by linarith
  have hc0 : Continuous fun y : Plane => y.ofLp 0 := by fun_prop
  have hc1 : Continuous fun y : Plane => y.ofLp 1 := by fun_prop
  apply Metric.isCompact_of_isClosed_isBounded
  · exact (isClosed_le (continuous_const.mul hc1.abs) (continuous_const.sub hc0)).inter
      ((isClosed_le continuous_const hc0).union (isClosed_le continuous_norm continuous_const))
  · refine (Metric.isBounded_closedBall (x := (0 : Plane)) (r := R + R / Real.sqrt (R ^ 2 - 1) + 1)).subset ?_
    intro y hy
    rw [Metric.mem_closedBall, dist_zero_right]
    rcases (mem_iceCreamSet_iff hR y).1 hy with ⟨-, h⟩ | ⟨hx, h⟩
    · have : 0 ≤ R / Real.sqrt (R ^ 2 - 1) := by positivity
      linarith
    · have hxR : y.ofLp 0 ≤ R := by nlinarith [abs_nonneg (y.ofLp 1)]
      have hx0 : 0 ≤ y.ofLp 0 := le_trans (by positivity) hx.le
      have hv : |y.ofLp 1| ≤ R / Real.sqrt (R ^ 2 - 1) := by
        rw [le_div_iff₀ hs]; nlinarith [abs_nonneg (y.ofLp 1)]
      have hn := norm_sq_ofLp y
      have hb : ‖y‖ ^ 2 ≤ (R + R / Real.sqrt (R ^ 2 - 1)) ^ 2 := by
        rw [hn, ← sq_abs (y.ofLp 1)]
        nlinarith [abs_nonneg (y.ofLp 1)]
      have : ‖y‖ ≤ R + R / Real.sqrt (R ^ 2 - 1) :=
        (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 hb
      linarith

end iceCream

/-! ### 5b. The hull (= shadow) gap of one base-plane cell, exactly -/

variable {R : ℝ}

/-- The base-plane place at distance `R` from the axis in the global direction. -/
def basePt (R : ℝ) : Point := (R • e0, 0)

lemma dirVec_globalDir : dirVec globalDir = e0 := by
  ext i; fin_cases i <;> simp [dirVec, globalDir, e0]

lemma toPoint_base (p : Place) (hh : p.height = 0) (hd : p.direction = globalDir) :
    toPoint p = basePt p.axisDist := by
  unfold toPoint basePt; rw [hh, hd, dirVec_globalDir]

theorem convex_coneOver {B : Set Plane} (hB : Convex ℝ B) (hne : B.Nonempty) :
    Convex ℝ (coneOver B) := by
  obtain ⟨b0, hb0⟩ := hne
  rintro q ⟨hq0, hq1, y, hy, hqy⟩ q' ⟨hq0', hq1', y', hy', hqy'⟩ α β hα hβ hαβ
  have e2 : (α • q + β • q').2 = α * q.2 + β * q'.2 := rfl
  have e1 : (α • q + β • q').1 = α • q.1 + β • q'.1 := rfl
  set u := α * (1 - q.2) with hu_def
  set v := β * (1 - q'.2) with hv_def
  have hu : 0 ≤ u := mul_nonneg hα (by linarith)
  have hv : 0 ≤ v := mul_nonneg hβ (by linarith)
  have huv : u + v = 1 - (α * q.2 + β * q'.2) := by
    rw [hu_def, hv_def]; linear_combination hαβ
  refine ⟨by rw [e2]; positivity, by rw [e2]; nlinarith, ?_⟩
  rw [e1, e2, hqy, hqy', smul_smul, smul_smul, ← huv]
  by_cases h0 : u + v = 0
  · have hu0 : u = 0 := by linarith
    have hv0 : v = 0 := by linarith
    refine ⟨b0, hb0, ?_⟩
    rw [show α * (1 - q.2) = 0 from hu0, show β * (1 - q'.2) = 0 from hv0]
    simp only [zero_smul, add_zero]
    rw [h0, zero_smul]
  · have hpos : 0 < u + v := lt_of_le_of_ne (by positivity) (Ne.symm h0)
    refine ⟨(u / (u + v)) • y + (v / (u + v)) • y',
      hB hy hy' (div_nonneg hu hpos.le) (div_nonneg hv hpos.le) (by field_simp), ?_⟩
    rw [smul_add, smul_smul, smul_smul, mul_div_cancel₀ _ h0, mul_div_cancel₀ _ h0]

/-- **The hull drawing of a base-plane cell is the cone from A over the planar hull.** -/
theorem hull_basePt_eq :
    convexHull ℝ ({basePt R} ∪ cone) = coneOver (iceCream R) := by
  apply Set.Subset.antisymm
  · apply convexHull_min _ (convex_coneOver (convex_convexHull ℝ _)
      ⟨0, subset_convexHull ℝ _ (Or.inl (Metric.mem_closedBall_self zero_le_one))⟩)
    rintro q (hq | ⟨h0, h1, hx⟩)
    · rw [Set.mem_singleton_iff] at hq
      subst hq
      exact ⟨le_refl _, zero_le_one, R • e0, subset_convexHull ℝ _ (Or.inr rfl),
        by simp [basePt]⟩
    · refine ⟨h0, h1, ?_⟩
      by_cases htop : q.2 = 1
      · refine ⟨0, subset_convexHull ℝ _ (Or.inl (Metric.mem_closedBall_self zero_le_one)), ?_⟩
        rw [htop, sub_self] at hx ⊢
        rw [zero_smul]
        exact norm_le_zero_iff.1 hx
      · have hpos : 0 < 1 - q.2 := by
          have := lt_of_le_of_ne h1 htop; linarith
        refine ⟨(1 - q.2)⁻¹ • q.1, subset_convexHull ℝ _ (Or.inl ?_), ?_⟩
        · rw [Metric.mem_closedBall, dist_zero_right, norm_smul, norm_inv,
            Real.norm_of_nonneg hpos.le, inv_mul_le_iff₀ hpos]
          linarith
        · rw [smul_smul, mul_inv_cancel₀ hpos.ne', one_smul]
  · rintro q ⟨h0, h1, y, hy, hqy⟩
    set H := convexHull ℝ ({basePt R} ∪ cone)
    have hy' : ((y, (0 : ℝ)) : Point) ∈ H := by
      have hsub : iceCream R ⊆ (LinearMap.inl ℝ Plane ℝ) ⁻¹' H := by
        apply convexHull_min _ ((convex_convexHull ℝ _).linear_preimage _)
        rintro d (hd | hd)
        · apply subset_convexHull ℝ _
          refine Or.inr ⟨le_refl _, zero_le_one, ?_⟩
          show ‖d‖ ≤ 1 - 0
          simpa using hd
        · rw [Set.mem_singleton_iff] at hd
          subst hd
          exact subset_convexHull ℝ _ (Or.inl rfl)
      exact hsub hy
    have hA : apexPt ∈ H := subset_convexHull ℝ _ (Or.inr apex_mem_cone)
    have hmem := (convex_convexHull ℝ ({basePt R} ∪ cone)) hy' hA
      (sub_nonneg.2 h1) h0 (by ring)
    convert hmem using 1
    apply Prod.ext
    · show q.1 = (1 - q.2) • y + q.2 • (0 : Plane)
      rw [smul_zero, add_zero, hqy]
    · show q.2 = (1 - q.2) * 0 + q.2 * 1
      ring

/-- **The one-cell hull gap, base-plane case, exactly** (the Letta report's `t·E(θ)/3` at depth
`t = 1`; FINDINGS §10.1): a cell on the base plane at distance `R > 1` from the axis draws a hull
gap `(√(R² − 1) − arccos(1/R))/3`. The shadow rule draws the same region for one cell. -/
theorem hull_gap_basePt (hR : 1 < R) :
    gapOf (convexHull ℝ) {basePt R} = (Real.sqrt (R ^ 2 - 1) - Real.arccos (1 / R)) / 3 := by
  have harea : 0 ≤ π + Real.sqrt (R ^ 2 - 1) - Real.arccos (1 / R) := by
    have := Real.arccos_le_pi (1 / R)
    have := Real.sqrt_nonneg (R ^ 2 - 1)
    linarith
  unfold gapOf drawn
  rw [show (convexHull ℝ) ({basePt R} ∪ cone) = coneOver (iceCream R) from hull_basePt_eq,
    volume_coneOver _ (isCompact_iceCream hR), volume_iceCream hR,
    ENNReal.toReal_ofReal harea, ENNReal.toReal_ofReal (by positivity)]
  ring

theorem shadow_gap_basePt (hR : 1 < R) :
    gapOf shadowCl {basePt R} = (Real.sqrt (R ^ 2 - 1) - Real.arccos (1 / R)) / 3 := by
  rw [← hull_gap_basePt hR]
  unfold gapOf
  rw [drawn_shadow_eq]
  congr 3
  unfold drawn
  ext q
  simp only [Set.mem_union, Set.mem_iUnion, Set.mem_singleton_iff, exists_prop, exists_eq_left]
  constructor
  · rintro (h | h)
    · exact subset_convexHull ℝ _ (Or.inr h)
    · exact h
  · intro h; exact Or.inr h

/-! ### 5c. Homotheties about A: the sector's radial factor and the hull's bracket -/

theorem towardA_eq_homothety (t : ℝ) : towardA t = AffineMap.homothety apexPt t := by
  funext q
  apply Prod.ext
  · simp [towardA, AffineMap.homothety_apply, apexPt]
  · simp [towardA, AffineMap.homothety_apply, apexPt]; ring

lemma finrank_point : Module.finrank ℝ Point = 3 := by
  rw [Module.finrank_prod, finrank_euclideanSpace, Fintype.card_fin, Module.finrank_self]

/-- Moving every place toward A by the factor `t` multiplies volume by `t³`. -/
instance isAddHaarMeasure_volume_point : (volume : Measure Point).IsAddHaarMeasure := by
  rw [Measure.volume_eq_prod]; infer_instance

theorem volume_towardA_image {t : ℝ} (ht : 0 ≤ t) (S : Set Point) :
    volume (towardA t '' S) = ENNReal.ofReal (t ^ 3) * volume S := by
  rw [towardA_eq_homothety, Measure.addHaar_image_homothety, finrank_point,
    abs_of_nonneg (pow_nonneg ht 3)]

lemma towardA_comp (s t : ℝ) (q : Point) : towardA s (towardA t q) = towardA (s * t) q := by
  apply Prod.ext
  · show s • t • q.1 = (s * t) • q.1
    rw [smul_smul]
  · show 1 - s * (1 - (1 - t * (1 - q.2))) = 1 - s * t * (1 - q.2)
    ring

lemma towardA_one (q : Point) : towardA 1 q = q := by
  apply Prod.ext
  · show (1 : ℝ) • q.1 = q.1; rw [one_smul]
  · show 1 - 1 * (1 - q.2) = q.2; ring

lemma distSq_towardA {t : ℝ} (ht : 0 ≤ t) (q : Point) :
    ‖(towardA t q).1‖ ^ 2 + (1 - (towardA t q).2) ^ 2 = t ^ 2 * (‖q.1‖ ^ 2 + (1 - q.2) ^ 2) := by
  show ‖t • q.1‖ ^ 2 + (1 - (1 - t * (1 - q.2))) ^ 2 = _
  rw [norm_smul, Real.norm_of_nonneg ht]; ring

lemma towardA_mem_slab {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) {q : Point} (hq : q ∈ slab) :
    towardA t q ∈ slab := by
  obtain ⟨h0, h1⟩ := hq
  refine ⟨?_, ?_⟩
  · show 0 ≤ 1 - t * (1 - q.2)
    nlinarith [mul_le_mul_of_nonneg_left (sub_nonneg.2 h1) ht0, mul_nonneg ht0 h0]
  · show 1 - t * (1 - q.2) ≤ 1
    nlinarith [mul_nonneg ht0 (sub_nonneg.2 h1)]

lemma not_mem_cone_towardA {t : ℝ} (ht : 0 < t) {q : Point} (hq : q ∈ slab) (hqc : q ∉ cone) :
    towardA t q ∉ cone := by
  rintro ⟨-, -, hx⟩
  apply hqc
  refine ⟨hq.1, hq.2, ?_⟩
  change ‖t • q.1‖ ≤ 1 - (1 - t * (1 - q.2)) at hx
  rw [norm_smul, Real.norm_of_nonneg ht.le] at hx
  have : t * ‖q.1‖ ≤ t * (1 - q.2) := by linarith
  exact le_of_mul_le_mul_left this ht

lemma towardA_mem_Cdir {t : ℝ} (ht : 0 < t) {p q : Point} (hq : q ∈ Cdir {p}) :
    towardA t q ∈ Cdir {p} := by
  have e := Cdir_ray ht (fromA_towardA t q)
  have : towardA t q ∈ Cdir {towardA t q} := mem_Cdir_self _
  rw [e] at this
  exact Cdir_singleton_subset hq this

/-- Within distance 1 of A the sector is not cut by the base plane, so moving the cell toward A by
`t` moves its whole sector toward A by `t`. -/
theorem Sec_towardA_diff {p : Point} (hd : ‖p.1‖ ^ 2 + (1 - p.2) ^ 2 ≤ 1) {t : ℝ} (ht0 : 0 < t)
    (ht1 : t ≤ 1) : Sec (towardA t p) \ cone = towardA t '' (Sec p \ cone) := by
  have hCp : Cdir {towardA t p} = Cdir {p} := Cdir_ray ht0 (fromA_towardA t p)
  ext x
  constructor
  · rintro ⟨⟨hxs, hxC, hxd⟩, hxc⟩
    rw [hCp] at hxC
    rw [distA_le_distA_iff, distSq_towardA ht0.le] at hxd
    have htinv : 0 < t⁻¹ := inv_pos.2 ht0
    refine ⟨towardA t⁻¹ x, ⟨⟨?_, ?_, ?_⟩, ?_⟩, ?_⟩
    · -- in the slab: the depth of `x` is at most `t`
      have hdep : (1 - x.2) ^ 2 ≤ t ^ 2 := by
        nlinarith [sq_nonneg ‖x.1‖, sq_nonneg t]
      have hdep' : 1 - x.2 ≤ t := by
        nlinarith [hxs.2, sq_nonneg (1 - x.2 - t)]
      refine ⟨?_, ?_⟩
      · show 0 ≤ 1 - t⁻¹ * (1 - x.2)
        have : t⁻¹ * (1 - x.2) ≤ 1 := by
          rw [inv_mul_le_iff₀ ht0]; linarith
        linarith
      · show 1 - t⁻¹ * (1 - x.2) ≤ 1
        have := mul_nonneg htinv.le (sub_nonneg.2 hxs.2)
        linarith
    · exact towardA_mem_Cdir htinv hxC
    · rw [distA_le_distA_iff, distSq_towardA htinv.le]
      have ht2 : 0 < t ^ 2 := by positivity
      rw [inv_pow, inv_mul_le_iff₀ ht2]
      linarith
    · intro hc
      apply hxc
      have := towardA_mem_cone ⟨ht0.le, ht1⟩ hc
      rwa [towardA_comp, mul_inv_cancel₀ ht0.ne', towardA_one] at this
    · rw [towardA_comp, mul_inv_cancel₀ ht0.ne', towardA_one]
  · rintro ⟨q, ⟨⟨hqs, hqC, hqd⟩, hqc⟩, rfl⟩
    refine ⟨⟨towardA_mem_slab ht0.le ht1 hqs, ?_, ?_⟩, not_mem_cone_towardA ht0 hqs hqc⟩
    · rw [hCp]; exact towardA_mem_Cdir ht0 hqC
    · rw [distA_le_distA_iff, distSq_towardA ht0.le, distSq_towardA ht0.le]
      rw [distA_le_distA_iff] at hqd
      exact mul_le_mul_of_nonneg_left hqd (sq_nonneg t)

lemma sector_single_drawn_diff {p : Point} (hp : p ∈ slab) :
    drawn sectorCl {p} \ cone = Sec p \ cone := by
  rw [drawn_sector_eq (Set.singleton_subset_iff.2 hp), Set.biUnion_singleton, Set.union_sdiff_left]

theorem sector_gap_single {p : Point} (hp : p ∈ slab) :
    gapOf sectorCl {p} = (volume (Sec p \ cone)).toReal := by
  rw [gapOf_eq _ _ (sector_volume_ne_top (Set.finite_singleton p)
    (Set.singleton_subset_iff.2 hp)), sector_single_drawn_diff hp]

/-- **The sector rule's radial factor.** Within distance 1 of A, moving a cell toward A by the
factor `t` multiplies its sector gap by `t³` (FINDINGS §11.2's `s³` factor; the direction factor
`Ω/3` is the gap at distance 1, whose closed form is not proved here). -/
theorem sector_gap_towardA {p : Point} (hp : p ∈ slab) (hd : ‖p.1‖ ^ 2 + (1 - p.2) ^ 2 ≤ 1)
    {t : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1) :
    gapOf sectorCl {towardA t p} = t ^ 3 * gapOf sectorCl {p} := by
  rw [sector_gap_single (towardA_mem_slab ht0.le ht1 hp), sector_gap_single hp,
    Sec_towardA_diff hd ht0 ht1, volume_towardA_image ht0.le, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (by positivity)]

lemma convex_distSq (M : ℝ) : Convex ℝ {q : Point | ‖q.1‖ ^ 2 + (1 - q.2) ^ 2 ≤ M} := by
  intro x hx y hy a b ha hb hab
  change ‖x.1‖ ^ 2 + (1 - x.2) ^ 2 ≤ M at hx
  change ‖y.1‖ ^ 2 + (1 - y.2) ^ 2 ≤ M at hy
  change ‖(a • x + b • y).1‖ ^ 2 + (1 - (a • x + b • y).2) ^ 2 ≤ M
  have e1 : (a • x + b • y).1 = a • x.1 + b • y.1 := rfl
  have e2 : 1 - (a • x + b • y).2 = a * (1 - x.2) + b * (1 - y.2) := by
    show 1 - (a * x.2 + b * y.2) = a * (1 - x.2) + b * (1 - y.2)
    linear_combination -hab
  have hn : ‖a • x.1 + b • y.1‖ ≤ a * ‖x.1‖ + b * ‖y.1‖ := by
    calc ‖a • x.1 + b • y.1‖ ≤ ‖a • x.1‖ + ‖b • y.1‖ := norm_add_le _ _
      _ = a * ‖x.1‖ + b * ‖y.1‖ := by
        rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
  rw [e1, e2]
  have hsq : ‖a • x.1 + b • y.1‖ ^ 2 ≤ (a * ‖x.1‖ + b * ‖y.1‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) hn 2
  have hcross : 2 * (‖x.1‖ * ‖y.1‖ + (1 - x.2) * (1 - y.2)) ≤
      (‖x.1‖ ^ 2 + (1 - x.2) ^ 2) + (‖y.1‖ ^ 2 + (1 - y.2) ^ 2) := by
    nlinarith [sq_nonneg (‖x.1‖ - ‖y.1‖), sq_nonneg ((1 - x.2) - (1 - y.2))]
  have key : (a * ‖x.1‖ + b * ‖y.1‖) ^ 2 + (a * (1 - x.2) + b * (1 - y.2)) ^ 2 =
      a ^ 2 * (‖x.1‖ ^ 2 + (1 - x.2) ^ 2) + b ^ 2 * (‖y.1‖ ^ 2 + (1 - y.2) ^ 2) +
        a * b * (2 * (‖x.1‖ * ‖y.1‖ + (1 - x.2) * (1 - y.2))) := by ring
  have t1 := mul_le_mul_of_nonneg_left hx (sq_nonneg a)
  have t2 := mul_le_mul_of_nonneg_left hy (sq_nonneg b)
  have t3 : a * b * (2 * (‖x.1‖ * ‖y.1‖ + (1 - x.2) * (1 - y.2))) ≤ a * b * (2 * M) :=
    mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg ha hb)
  have hM : a ^ 2 * M + b ^ 2 * M + a * b * (2 * M) = M := by
    have : (a + b) ^ 2 = 1 := by rw [hab]; norm_num
    linear_combination M * this
  nlinarith

lemma shadowOf_subset_slab {p : Point} (hp : p ∈ slab) : shadowOf p ⊆ slab :=
  convexHull_min (Set.union_subset (Set.singleton_subset_iff.2 hp) fun _ hq => ⟨hq.1, hq.2.1⟩)
    convex_slab

lemma shadowOf_subset_Cdir (p : Point) : shadowOf p ⊆ Cdir {p} :=
  convexHull_min (Set.union_subset (Set.singleton_subset_iff.2 (mem_Cdir_self p))
    (cone_subset_Cdir {p})) (convex_Cdir {p})

/-- **The sector gap of a cell off the surface is positive.** -/
theorem sector_gap_pos {p : Point} (hp : p ∈ slab) (hpc : p ∉ cone) :
    0 < gapOf sectorCl {p} := by
  rw [sector_gap_single hp]
  set D := ‖p.1‖ ^ 2 + (1 - p.2) ^ 2 with hD
  have hD0 : 0 < D := by
    by_contra h0
    push Not at h0
    have h1 : ‖p.1‖ ^ 2 = 0 := by nlinarith [sq_nonneg ‖p.1‖, sq_nonneg (1 - p.2)]
    have h2 : (1 - p.2) ^ 2 = 0 := by nlinarith [sq_nonneg ‖p.1‖, sq_nonneg (1 - p.2)]
    apply hpc
    refine ⟨hp.1, hp.2, ?_⟩
    have : ‖p.1‖ = 0 := by simpa using h1
    rw [this]; linarith [hp.2]
  set k := D / (D + 2) with hk
  have hk0 : 0 < k := div_pos hD0 (by linarith)
  set s := Real.sqrt k with hs
  have hs0 : 0 < s := Real.sqrt_pos.2 hk0
  have hs2 : s ^ 2 = k := Real.sq_sqrt hk0.le
  have hk1 : k ≤ 1 := (div_le_one (by linarith)).2 (by linarith)
  have hs1 : s ≤ 1 := by rw [hs]; exact Real.sqrt_le_one.mpr hk1
  -- every point of the shadow is within `max (2 : ℝ) D` of A (squared)
  have hball : shadowOf p ⊆ {q : Point | ‖q.1‖ ^ 2 + (1 - q.2) ^ 2 ≤ max (2 : ℝ) D} := by
    apply convexHull_min _ (convex_distSq _)
    rintro q (hq | hq)
    · rw [Set.mem_singleton_iff] at hq; subst hq; exact le_max_right (2 : ℝ) D
    · exact (cone_distA_le q hq).trans (le_max_left (2 : ℝ) D)
  have hsub : towardA s '' (shadowOf p \ cone) ⊆ Sec p \ cone := by
    rintro _ ⟨x, ⟨hx, hxc⟩, rfl⟩
    have hxs := shadowOf_subset_slab hp hx
    refine ⟨⟨towardA_mem_slab hs0.le hs1 hxs,
      towardA_mem_Cdir hs0 (shadowOf_subset_Cdir p hx), ?_⟩,
      not_mem_cone_towardA hs0 hxs hxc⟩
    rw [distA_le_distA_iff, distSq_towardA hs0.le, hs2]
    have hxb : ‖x.1‖ ^ 2 + (1 - x.2) ^ 2 ≤ max (2 : ℝ) D := hball hx
    have hmax : max (2 : ℝ) D ≤ D + 2 := max_le (by linarith) (by linarith)
    calc k * (‖x.1‖ ^ 2 + (1 - x.2) ^ 2) ≤ k * (D + 2) :=
          mul_le_mul_of_nonneg_left (hxb.trans hmax) hk0.le
      _ = D := by rw [hk]; field_simp
  have hpos : 0 < volume (towardA s '' (shadowOf p \ cone)) := by
    rw [volume_towardA_image hs0.le]
    exact ENNReal.mul_pos (ENNReal.ofReal_pos.2 (pow_pos hs0 3)).ne' (vol_shadowOf_diff_pos hpc).ne'
  have hfin : volume (Sec p \ cone) ≠ ⊤ :=
    ne_top_of_le_ne_top (volume_tube_ne_top _ (by unfold distA; positivity))
      (measure_mono (Set.sdiff_subset.trans (Sec_subset_tube p)))
  exact ENNReal.toReal_pos (lt_of_lt_of_le hpos (measure_mono hsub)).ne' hfin

/-- **The sector rule registers motion along a ray from A** (R6): within distance 1 of A, moving a
cell off the surface strictly toward A strictly lowers its sector gap. Contrast
`cdirMonotone_not_strictly_radial`. (2026-11-10, agent note: the sector drawing is archived
(W-085 to W-087) and rests on the angle test (W-091); whether R6 still stands is open and is
Will's, reconciliation register R-17.) (Note 2026-11-11 (agent-written, seal, MUST-DO item 17,
tracker #132): R6 is no longer open; the register closed R-17 as moot on 2026-11-10, ledger
`dec-20261110-line-from-a-not-a-question`.) -/
theorem sector_gap_towardA_lt {p : Point} (hp : p ∈ slab) (hpc : p ∉ cone)
    (hd : ‖p.1‖ ^ 2 + (1 - p.2) ^ 2 ≤ 1) {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    gapOf sectorCl {towardA t p} < gapOf sectorCl {p} := by
  rw [sector_gap_towardA hp hd ht0 ht1.le]
  have h := sector_gap_pos hp hpc
  have : t ^ 3 < 1 := pow_lt_one₀ ht0.le ht1 (by norm_num)
  nlinarith

/-- **The hull gap of an elevated cell, bracketed** (partial result for the Letta closed form
`t·E/3`): moving a cell toward A by `t` keeps at least `t³` and at most all of its hull gap. With
`hull_gap_basePt`, a cell at depth `t` on the ray from A through the base point at distance `R`
has hull gap between `t³·E(R)/3` and `E(R)/3`, `E(R) = √(R² − 1) − arccos(1/R)`. The exact
value `t·E(R)/3` is not proved here. -/
theorem hull_gap_towardA_bracket {p : Point} (hp : p ∈ slab) {t : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1) :
    t ^ 3 * gapOf (convexHull ℝ) {p} ≤ gapOf (convexHull ℝ) {towardA t p} ∧
      gapOf (convexHull ℝ) {towardA t p} ≤ gapOf (convexHull ℝ) {p} := by
  have hps : ∀ q ∈ ({p} : Set Point), 0 ≤ q.2 ∧ q.2 ≤ 1 := by
    intro q hq; rw [Set.mem_singleton_iff] at hq; subst hq; exact hp
  have htp : towardA t p ∈ slab := towardA_mem_slab ht0.le ht1 hp
  have hts : ∀ q ∈ ({towardA t p} : Set Point), 0 ≤ q.2 ∧ q.2 ≤ 1 := by
    intro q hq; rw [Set.mem_singleton_iff] at hq; subst hq; exact htp
  have hfin := hull_volume_ne_top (Set.finite_singleton p) hps
  have hfin' := hull_volume_ne_top (Set.finite_singleton (towardA t p)) hts
  -- `towardA t p` lies in the hull drawing of `p` (between `p` and A)
  have hin : towardA t p ∈ drawn (convexHull ℝ) {p} := by
    show towardA t p ∈ convexHull ℝ ({p} ∪ cone)
    have hP : p ∈ ({p} ∪ cone : Set Point) := Or.inl rfl
    have hA : apexPt ∈ ({p} ∪ cone : Set Point) := Or.inr apex_mem_cone
    have := segment_subset_convexHull hP hA ⟨t, 1 - t, ht0.le, by linarith, by ring, rfl⟩
    convert this using 1
    apply Prod.ext
    · show t • p.1 = t • p.1 + (1 - t) • (0 : Plane); simp
    · show 1 - t * (1 - p.2) = t * p.2 + (1 - t) * 1; ring
  constructor
  · rw [gapOf_eq _ _ hfin, gapOf_eq _ _ hfin']
    have hsub : towardA t '' (drawn (convexHull ℝ) {p} \ cone) ⊆
        drawn (convexHull ℝ) {towardA t p} \ cone := by
      rintro _ ⟨x, ⟨hx, hxc⟩, rfl⟩
      have hxs : x ∈ slab := (hullSpace {p} (Set.finite_singleton p) hps).slab x hx
      refine ⟨?_, not_mem_cone_towardA ht0 hxs hxc⟩
      -- the image of the hull is the hull of the image
      have himg : towardA t '' drawn (convexHull ℝ) {p} ⊆ drawn (convexHull ℝ) {towardA t p} := by
        unfold drawn
        rw [towardA_eq_homothety, Set.singleton_union, Set.singleton_union,
          AffineMap.image_convexHull]
        apply convexHull_mono
        rintro _ ⟨y, hy | hy, rfl⟩
        · exact Or.inl (by rw [hy])
        · have h := towardA_mem_cone ⟨ht0.le, ht1⟩ hy
          rw [towardA_eq_homothety] at h
          exact Or.inr h
      exact himg ⟨x, hx, rfl⟩
    have hle := measure_mono (μ := volume) hsub
    rw [volume_towardA_image ht0.le] at hle
    have := ENNReal.toReal_mono (ne_top_of_le_ne_top hfin' (measure_mono Set.sdiff_subset)) hle
    rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)] at this
  · exact gap_le_of_encloses _ (Set.singleton_subset_iff.2 hin) hfin


/-! ### 5d. The witnesses' exact hull gaps -/

/-- The start of the existing move, `(3,0,0)`: hull gap exactly `(√8 − arccos(1/3))/3`
(consistent with `hull_gap_cellP_ge`). -/
theorem hull_gap_cellP_exact :
    gapOf (convexHull ℝ) {toPoint cellP} = (Real.sqrt 8 - Real.arccos (1 / 3)) / 3 := by
  rw [toPoint_base cellP rfl rfl, hull_gap_basePt (by norm_num [cellP])]
  norm_num [cellP]

/-- RECORD-PROPOSAL §E's elevated cell `(0.5,0,0.9)` (departure `2/5`). -/
def cellQ : Place := ⟨9 / 10, globalDir, 1 / 2, ⟨by norm_num, by norm_num⟩, by norm_num⟩

/-- RECORD-PROPOSAL §E's base cell `(1.41,0,0)` (departure `41/100`). -/
def cellQ' : Place := ⟨0, globalDir, 141 / 100, ⟨le_refl 0, zero_le_one⟩, by norm_num⟩

lemma cellQ_dep : cellQ.departure = 2 / 5 := by norm_num [Place.departure, coneRadius, cellQ]
lemma cellQ'_dep : cellQ'.departure = 41 / 100 := by
  norm_num [Place.departure, coneRadius, cellQ']

/-- `(0.5,0,0.9)` is the base point at distance 5 moved toward A by `1/10`. -/
lemma toPoint_cellQ : toPoint cellQ = towardA (1 / 10) (basePt 5) := by
  apply Prod.ext
  · show (1 / 2 : ℝ) • dirVec globalDir = (1 / 10 : ℝ) • ((5 : ℝ) • e0)
    rw [dirVec_globalDir, smul_smul]; norm_num
  · show (9 / 10 : ℝ) = 1 - 1 / 10 * (1 - 0)
    norm_num

/-- The end of the departure-bookkeeping move: hull gap exactly
`(√(141² − 100²)/100 − arccos(100/141))/3`. -/
theorem hull_gap_cellQ'_exact :
    gapOf (convexHull ℝ) {toPoint cellQ'} =
      (Real.sqrt ((141 / 100) ^ 2 - 1) - Real.arccos (1 / (141 / 100))) / 3 := by
  rw [toPoint_base cellQ' rfl rfl, hull_gap_basePt (by norm_num [cellQ'])]
  rfl

/-- The start: the bracket `t³·E(5)/3 ≤ gap ≤ E(5)/3` with `t = 1/10`. It does not separate the
start gap from the end gap; the exact value `t·E(5)/3` would (item 6, not proved here). -/
theorem hull_gap_cellQ_bracket :
    (1 / 10) ^ 3 * ((Real.sqrt (5 ^ 2 - 1) - Real.arccos (1 / 5)) / 3) ≤
        gapOf (convexHull ℝ) {toPoint cellQ} ∧
      gapOf (convexHull ℝ) {toPoint cellQ} ≤ (Real.sqrt (5 ^ 2 - 1) - Real.arccos (1 / 5)) / 3 := by
  rw [toPoint_cellQ, ← hull_gap_basePt (by norm_num : (1 : ℝ) < 5)]
  exact hull_gap_towardA_bracket ⟨le_refl _, zero_le_one⟩ (by norm_num) (by norm_num)

end

end ObeliskV1.Interior
