import ObeliskV6.Analysis.V1.NeverRaisesInstances

/-! **Carried into v6** from obelisk v1 (GitHub `obelisk-theory`), `theory/proofs/lean/Obelisk/CellAdmissibility.lean` at main `3a067ad6` (contained in obelisk-theory main `6eb1683`); Lean 4.34. Namespace `Obelisk` is renamed `ObeliskV1`; imports point here. Proofs unchanged except local fixes for Lean 4.36 and the Physlib Mathlib. Quotations of the owner inside comments are replaced by a marker; the words stay in the source repository. v1 has its own geometry; nothing here is stated on the primitives of `Obelisk/Primitives.lean`. Record labels (W-, TC-, R-, S-) are v1's. -/


/-!
# The [the owner's words; kept in the source repository] results restated for cells (tracker #59)

**Note 2026-11-11 (agent-written, seal, MUST-DO item 17, tracker #132).** TC-032
(`theory/changes/TC-032-archive-tent-and-envelope-measure.md`, applied 2026-11-10) archived the tent
and the drawing rules that had been landed on as the basis for drawing the envelope: they are no
longer part of the theory and are kept as a historical artifact. Will: [the owner's words; kept in the source repository] (W-086); and, on the scope, [the owner's words; kept in the source repository] (W-087). Its never-raises results for cells are
for the archived drawings (the tent, the sector, the sweep). The cell domains (`cellDom`,
`cellDomS`, `PushStable`, `PushSeparates`) and the restriction lemmas (`neverRaises_mono`,
`containsTargets_mono`) name no drawing. L3, V, the State Law and the residual volume are not
touched by TC-032 (W-087). The results in this file stand as mathematics and as history, not as
theory; this note changes no statement, definition or proof.

**Note, 2026-11-10 (agent-written; Claude Code session 62d1a55c; TC-036, W-091).** The angle test
from A (the pairing measured from A, `Interior.pair` on `Interior.fromA`; "opposes", `Interior.Opp`;
the dual interior, `Interior.exprInterior` and `Interior.dual`; and what is built on them) left the
theory on 2026-11-10. Will: [the owner's words; kept in the source repository] (W-091; `theory/changes/TC-036-angle-test-from-a-out.md`). The results in this file stand
as mathematics and as history, not as theory; this note changes no statement, definition or proof.

*Rest on the angle test:* the sector results only (`Sec_pushSeparates`, `Sec_neighbourSeparates_of`,
`Sec_neverRaises_iff_of`, `Sec_neverRaises_iff_cell`, `Sec_neverRaises_iff_cellS`,
`Sec_straightDown_iff_vertical_cell`, `Sec_straightDown_iff_vertical_cellS`,
`Sec_not_neverRaises_down_cell`, `Sec_not_containsTargets_down_cell`,
`Sec_not_neverRaises_pull_cell`, `Sec_not_containsTargets_pull_cell`); the pairing also appears
inside some proofs. *Do not rest on it:* the cell domains (`cellDom`, `cellDomS`, `PushStable`,
`PushSeparates` and their facts), `neverRaises_mono`, `containsTargets_mono`, and every tent and
sweep result (59 declarations).

The sector drawing `CellRules.Sec` is built on `Interior.Cdir`, which is defined by the pairing's
sign, so every result about `Sec` rests on the angle test even where its statement does not name the
pairing.

Where text below calls any of this ruled, approved, adopted, core or theory, it records the status
before 2026-11-10.

`NeverRaisesInstances.lean` (tracker #42) quantifies the moved cell, the neighbour and every other
cell of a configuration over the slab `(· ∈ slab)`. The slab holds points that are not cells: points
inside the cone (cells sit on or outside it, the `Cells` domain: TC-020 with W-018) and off-axis
points level with A (W-020: [the owner's words; kept in the source repository]; the cell domain is height < 1). #52 item 13 (`records/runs/20261027-assumption-audit/AUDIT.md`) asked for
the same statements over cells. This module states them; it changes no statement elsewhere.

Two cell domains are used.

* `cellDom`: strictly outside the closed cone, `0 ≤ h < 1` (the domain the brief and #52 item 13
  name).
* `cellDomS`: on or outside the cone's lateral surface, `0 ≤ h < 1`. This is the domain the
  `Cells` structure encodes (`Place.Outside`, [the owner's words; kept in the source repository], with
  `height_lt_one`), and the one TC-020 R1 binds ([the owner's words; kept in the source repository]); `Cells.pt_mem_cellDomS` connects them. `cellDom ⊆ cellDomS`.

Contents:

1. The domains, and the outward push (`push`, from `NeverRaisesInstances.lean`) keeps a cell a cell
   (`push_mem_cellDom`, `push_mem_cellDomS`). `PushStable D` collects what the neighbour argument
   needs from a domain `D`.
2. Restriction: the volume form and the set form only get easier on a smaller domain
   (`neverRaises_mono`, `containsTargets_mono`). The separation step does not restrict (its
   neighbour must lie in the domain), so it is re-proved.
3. The separation step with the neighbour named (`PushSeparates`): for the tent, the sector and the
   sweep, some outward push of any off-axis slab cell separates (`shadowOf_pushSeparates`,
   `Sec_pushSeparates`, `sweep_pushSeparates`; the proofs of `NeverRaisesInstances.lean` with the
   chosen neighbour exposed). `neighbourSeparates_of_pushSeparates` turns that into
   `NeighbourSeparates` on any push-stable domain.
4. The never-raises equivalence for cells, for every kind of move whose targets stay in the slab
   (`shadowOf_neverRaises_iff_cell` and the sector and sweep forms; `_cellS` for `cellDomS`).
5. Straight down and straight pull for cells: the targets of a cell's straight-down and
   straight-pull moves are cells (`downTargets_subset_cellDom`, `pullTargets_subset_cellDom`);
   the three straight-down equivalences; the positive results by restriction; the refutations
   with the published witnesses, which are cells (`downCell_mem_cellDom`, ...).

**Status.** Research consequences and candidate-rule facts with proof status only. Nothing here is
a Will ruling, adopts a definition, or selects a drawing rule (W-031 keeps the rule unselected with
the tent as testing default). ADDED names (encoding choices, adopted by no build): `cellDom`,
`cellDomS`, `PushStable`, `PushSeparates`. Configurations remain finite sets of points (labels are
not encoded), and volumes, not gaps, are compared, as in `WeekFacts.lean` §7.
-/

namespace ObeliskV1.Interior

open MeasureTheory Real ObeliskV1 Metric
open scoped Pointwise

noncomputable section

/-! ## 1. The cell domains -/

/-- ADDED (tracker #59; the cell domain of the brief and #52 item 13): places strictly outside the
closed cone, at height `0 ≤ h < 1` (W-018, W-020). -/
def cellDom : Set Point := {p | 0 ≤ p.2 ∧ p.2 < 1 ∧ p ∉ cone}

/-- ADDED (tracker #59; the domain `Cells` encodes, TC-020 R1 with W-018 and W-020): places on or
outside the cone's lateral surface, at height `0 ≤ h < 1`. -/
def cellDomS : Set Point := {p | 0 ≤ p.2 ∧ p.2 < 1 ∧ 1 - p.2 ≤ ‖p.1‖}

lemma cellDom_subset_slab : cellDom ⊆ slab := fun _ hp => ⟨hp.1, hp.2.1.le⟩

lemma cellDomS_subset_slab : cellDomS ⊆ slab := fun _ hp => ⟨hp.1, hp.2.1.le⟩

lemma lt_norm_of_mem_cellDom {p : Point} (hp : p ∈ cellDom) : 1 - p.2 < ‖p.1‖ := by
  by_contra h
  exact hp.2.2 ⟨hp.1, hp.2.1.le, not_lt.1 h⟩

lemma cellDom_subset_cellDomS : cellDom ⊆ cellDomS :=
  fun _ hp => ⟨hp.1, hp.2.1, (lt_norm_of_mem_cellDom hp).le⟩

/-- A cell lies off the axis: its distance from the axis is at least `1 − h > 0`. -/
lemma fst_ne_zero_of_mem_cellDomS {p : Point} (hp : p ∈ cellDomS) : p.1 ≠ 0 := by
  intro h
  have h1 := hp.2.2
  rw [h, norm_zero] at h1
  linarith [hp.2.1]

/-- The cells of the TC-020 encoding `Cells` lie in `cellDomS` at every moment. -/
theorem Cells.pt_mem_cellDomS {Label M : Type*} (C : Cells Label M) (l : Label) (s : M) :
    C.pt l s ∈ cellDomS := by
  refine ⟨(C.place l s).height_mem.1, C.height_lt_one l s, ?_⟩
  show 1 - (C.place l s).height ≤ ‖(toPoint (C.place l s)).1‖
  rw [toPoint_axisDist]
  exact (C.outside l s).1

lemma norm_push_fst {ε : ℝ} (hε : 0 ≤ ε) (p : Point) : ‖(push ε p).1‖ = (1 + ε) * ‖p.1‖ := by
  show ‖(1 + ε) • p.1‖ = _
  rw [norm_smul, Real.norm_of_nonneg (by linarith)]

lemma le_norm_push_fst {ε : ℝ} (hε : 0 ≤ ε) (p : Point) : ‖p.1‖ ≤ ‖(push ε p).1‖ := by
  rw [norm_push_fst hε]
  nlinarith [norm_nonneg p.1]

/-- The outward push of a cell strictly outside the cone is a cell strictly outside the cone, at
the same height. -/
lemma push_mem_cellDom {ε : ℝ} (hε : 0 ≤ ε) {p : Point} (hp : p ∈ cellDom) :
    push ε p ∈ cellDom := by
  refine ⟨hp.1, hp.2.1, fun h => ?_⟩
  have h1 : ‖(push ε p).1‖ ≤ 1 - p.2 := h.2.2
  linarith [lt_norm_of_mem_cellDom hp, le_norm_push_fst hε p]

/-- The outward push of a cell on or outside the surface is such a cell, at the same height. -/
lemma push_mem_cellDomS {ε : ℝ} (hε : 0 ≤ ε) {p : Point} (hp : p ∈ cellDomS) :
    push ε p ∈ cellDomS :=
  ⟨hp.1, hp.2.1, hp.2.2.trans (le_norm_push_fst hε p)⟩

/-- ADDED (tracker #59): what the neighbour argument needs from a domain of admissible places:
inside the slab, off the axis, closed under outward pushes. -/
structure PushStable (D : Set Point) : Prop where
  subset_slab : D ⊆ slab
  fst_ne_zero : ∀ p ∈ D, p.1 ≠ 0
  push_mem : ∀ p ∈ D, ∀ ε : ℝ, 0 ≤ ε → push ε p ∈ D

theorem cellDomS_pushStable : PushStable cellDomS :=
  ⟨cellDomS_subset_slab, fun _ hp => fst_ne_zero_of_mem_cellDomS hp,
    fun _ hp _ hε => push_mem_cellDomS hε hp⟩

theorem cellDom_pushStable : PushStable cellDom :=
  ⟨cellDom_subset_slab, fun _ hp => fst_ne_zero_of_mem_cellDomS (cellDom_subset_cellDomS hp),
    fun _ hp _ hε => push_mem_cellDom hε hp⟩

/-! ## 2. Restriction to a smaller domain -/

/-- The volume form restricts: if moves never raise the drawn volume for every finite
configuration of admissible places, they never do for configurations of places admissible in a
smaller sense. -/
theorem neverRaises_mono {W M : Point → Set Point} {Adm Adm' : Point → Prop}
    (h : ∀ p, Adm' p → Adm p) (H : NeverRaises W Adm M) : NeverRaises W Adm' M :=
  fun p hp q hq Y hY hYa hpY hqY => H p (h p hp) q hq Y hY (fun o ho => h o (hYa o ho)) hpY hqY

/-- The set form restricts. -/
theorem containsTargets_mono {W M : Point → Set Point} {Adm Adm' : Point → Prop}
    (h : ∀ p, Adm' p → Adm p) (H : ContainsTargets W Adm M) : ContainsTargets W Adm' M :=
  fun p hp => H p (h p hp)

/-! ## 3. The separation step with the neighbour named -/

/-- ADDED (tracker #59): #31 T3's separation step with the neighbour named: for a slab cell off the
axis and a slab target outside the cell's region and the cone, some outward push of the cell covers
the cell's region, draws with the cone a measurable region of finite volume, and leaves an open
neighbourhood of the target uncovered. -/
def PushSeparates (W : Point → Set Point) : Prop :=
  ∀ p ∈ slab, p.1 ≠ 0 → ∀ q ∈ slab, q ∉ cone ∪ W p → ∃ ε : ℝ, 0 < ε ∧
    W p ⊆ cone ∪ W (push ε p) ∧ MeasurableSet (cone ∪ W (push ε p)) ∧
    volume (cone ∪ W (push ε p)) ≠ ⊤ ∧
    ∃ V : Set Point, IsOpen V ∧ q ∈ V ∧ Disjoint V (cone ∪ W (push ε p))

/-- Reduction: on a push-stable domain, a named push neighbour gives `NeighbourSeparates` for every
move whose targets lie in the slab (the neighbour is admissible because the domain is closed under
pushes). -/
theorem neighbourSeparates_of_pushSeparates {W M : Point → Set Point} {D : Set Point}
    (hD : PushStable D) (hM : ∀ p ∈ D, M p ⊆ slab) (hconv : ∀ q, Convex ℝ (W q))
    (hself : ∀ q ∈ slab, q ∈ W q) (hcone : ∀ q, ∀ x ∈ cone, dsq x ≤ dsq q → x ∈ W q)
    (hW : PushSeparates W) : NeighbourSeparates W (· ∈ D) M := by
  intro p hp q hqM hqc
  have hqs : q ∈ slab := hM p hp hqM
  have hp1 : p.1 ≠ 0 := hD.fst_ne_zero p hp
  obtain ⟨ε, hε, hcov, hmeas, hfin, V, hV, hqV, hdis⟩ := hW p (hD.subset_slab hp) hp1 q hqs hqc
  refine ⟨push ε p, hD.push_mem p hp ε hε.le, push_ne hε hp1, hcov, hmeas, hfin, ?_⟩
  have hqK : q ∉ cone := fun h => hqc (Or.inl h)
  exact lt_of_lt_of_le (volume_pos_near (hconv q) hqK (hself q hqs) (hcone q) hV hqV)
    (measure_mono fun x hx => ⟨hx.1, fun hx' => Set.disjoint_left.1 hdis hx.2 hx'⟩)

/-- Research consequence (tracker #59, **tent**): the push neighbour separates (the argument of
`shadowOf_neighbourSeparates` with the neighbour exposed; it needs only that the cell is off the
axis, so it covers cells on the surface as well). -/
theorem shadowOf_pushSeparates : PushSeparates shadowOf := by
  intro p hp _ q _ hqc
  have hqp : q ∉ shadowOf p := fun h => hqc (Or.inr h)
  obtain ⟨r, hr, hrF⟩ := exists_ball_disjoint (isCompact_shadowOf p).isClosed hqp
  obtain ⟨hε, hεr⟩ := eps_bound hr (norm_nonneg p.1)
  refine ⟨r / (4 * (‖p.1‖ + 1)), hε, shadowOf_hW _ _ (mem_shadowOf_push hε.le hp), ?_, ?_,
    ball q (r / 2), isOpen_ball, mem_ball_self (by positivity), ?_⟩
  · rw [cone_union_shadowOf]; exact (isCompact_shadowOf _).isClosed.measurableSet
  · rw [cone_union_shadowOf]; exact volume_shadowOf_ne_top (push_mem_slab hp)
  · rw [cone_union_shadowOf]
    exact ball_disjoint_of_near hrF (shadowOf_push_near hε.le p) hεr

/-- Research consequence (tracker #59, **sweep**): the push neighbour separates. -/
theorem sweep_pushSeparates : PushSeparates sweep := by
  intro p hp _ q _ hqc
  have hqp : q ∉ sweep p := fun h => hqc (Or.inr h)
  obtain ⟨r, hr, hrF⟩ := exists_ball_disjoint (isClosed_sweep p) hqp
  obtain ⟨hε, hεr⟩ := eps_bound hr (norm_nonneg p.1)
  refine ⟨r / (4 * (‖p.1‖ + 1)), hε, sweep_hW _ _ (mem_sweep_push hε.le hp), ?_, ?_,
    ball q (r / 2), isOpen_ball, mem_ball_self (by positivity), ?_⟩
  · rw [cone_union_sweep]; exact (isClosed_sweep _).measurableSet
  · rw [cone_union_sweep]
    exact ne_top_of_le_ne_top (volume_tube_ne_top _ (by positivity))
      (measure_mono (sweep_subset_tube (push_mem_slab hp)))
  · rw [cone_union_sweep]
    exact ball_disjoint_of_near hrF (sweep_push_near hε.le p) hεr

/-- Research consequence (tracker #59, **sector**): the push neighbour separates (the two cases of
`Sec_neighbourSeparates`: a target farther from A than the cell, and a target whose direction lies
outside the cell's fan). -/
theorem Sec_pushSeparates : PushSeparates Sec := by
  intro p hp _ q hq hqc
  have hqK : q ∉ cone := fun h => hqc (Or.inl h)
  have hqS : q ∉ Sec p := fun h => hqc (Or.inr h)
  have common : ∀ ε, 0 < ε → ∀ V : Set Point, IsOpen V → q ∈ V →
      Disjoint V (cone ∪ Sec (push ε p)) →
      ∃ e : ℝ, 0 < e ∧ Sec p ⊆ cone ∪ Sec (push e p) ∧ MeasurableSet (cone ∪ Sec (push e p)) ∧
        volume (cone ∪ Sec (push e p)) ≠ ⊤ ∧
        ∃ V : Set Point, IsOpen V ∧ q ∈ V ∧ Disjoint V (cone ∪ Sec (push e p)) :=
    fun ε hε V hV hqV hdis => ⟨ε, hε, Sec_hW _ _ (mem_Sec_push hε.le hp),
      (cone_isClosed.union (isClosed_Sec _)).measurableSet, volume_cone_union_Sec_ne_top _,
      V, hV, hqV, hdis⟩
  by_cases hd : dsq q ≤ dsq p
  · -- the target's direction is outside the cell's fan
    have hqC : q ∉ Cdir {p} := fun h => hqS ⟨hq, h, distA_le_distA_iff.2 hd⟩
    have hqC' : ¬ ∀ r : Point, (∀ x ∈ cone ∪ {p}, 0 ≤ pair (fromA r) (fromA x)) →
        0 ≤ pair (fromA r) (fromA q) := hqC
    obtain ⟨r, hr⟩ := not_forall.1 hqC'
    obtain ⟨hracc, hrq⟩ := Classical.not_imp.1 hr
    rw [not_le] at hrq
    set κ := -pair (fromA r) (fromA q) with hκ
    have hκ0 : 0 < κ := by linarith
    set δ := κ / 2 with hδ
    have hδ0 : 0 < δ := by positivity
    set ε := min 1 (δ / (|1 - r.2| + 1)) with hεdef
    have hab : 0 < |1 - r.2| + 1 := by positivity
    have hε0 : 0 < ε := lt_min one_pos (by positivity)
    have hεδ : ε * (|1 - r.2| + 1) ≤ δ := by
      calc ε * (|1 - r.2| + 1) ≤ δ / (|1 - r.2| + 1) * (|1 - r.2| + 1) :=
            mul_le_mul_of_nonneg_right (min_le_right _ _) hab.le
        _ = δ := by field_simp
    set r' : Point := (r.1, r.2 - δ)
    have hacc : ∀ x ∈ cone ∪ {push ε p}, 0 ≤ pair (fromA r') (fromA x) := by
      rintro x (hx | hx)
      · rw [pair_shift]
        have := hracc x (Or.inl hx)
        have : 0 ≤ 1 - x.2 := by linarith [hx.2.1]
        positivity
      · rw [Set.mem_singleton_iff] at hx
        subst hx
        have hP := hracc p (Or.inr rfl)
        have e1 : pair (fromA r') (fromA (push ε p)) =
            (1 + ε) * pair (fromA r) (fromA p) + (1 - p.2) * (δ - ε * (1 - r.2)) := by
          show inner ℝ r.1 ((1 + ε) • p.1) + (1 - (r.2 - δ)) * (1 - p.2) =
            (1 + ε) * (inner ℝ r.1 p.1 + (1 - r.2) * (1 - p.2)) + _
          rw [inner_smul_right]
          ring
        rw [e1]
        have h1 : ε * (1 - r.2) ≤ δ := by
          have := le_abs_self (1 - r.2)
          nlinarith
        have h2 : 0 ≤ 1 - p.2 := by linarith [hp.2]
        have : 0 ≤ (1 - p.2) * (δ - ε * (1 - r.2)) := mul_nonneg h2 (by linarith)
        have : 0 ≤ (1 + ε) * pair (fromA r) (fromA p) := mul_nonneg (by linarith) hP
        linarith
    refine common ε hε0 {x | pair (fromA r') (fromA x) < 0}
      (isOpen_lt (continuous_pair_fromA r') continuous_const) ?_ ?_
    · show pair (fromA r') (fromA q) < 0
      rw [pair_shift]
      have : δ * (1 - q.2) ≤ δ := by
        have := hq.1
        nlinarith
      linarith
    · rw [Set.disjoint_left]
      intro x hxV hx
      exact not_le.2 hxV (cone_union_Sec_subset_Cdir _ hx r' hacc)
  · -- the target is farther from A than the cell
    rw [not_le] at hd
    set g := dsq q - dsq p with hg
    have hg0 : 0 < g := by linarith
    set ε := min 1 (g / (4 * (‖p.1‖ ^ 2 + 1))) with hεdef
    have hε0 : 0 < ε := lt_min one_pos (by positivity)
    have hε1 : ε ≤ 1 := min_le_left _ _
    have hεg : ε * (‖p.1‖ ^ 2 + 1) ≤ g / 4 := by
      calc ε * (‖p.1‖ ^ 2 + 1) ≤ g / (4 * (‖p.1‖ ^ 2 + 1)) * (‖p.1‖ ^ 2 + 1) :=
            mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)
        _ = g / 4 := by field_simp
    have hdo : dsq (push ε p) < dsq q := by
      rw [dsq_push ε p (by linarith)]
      have : dsq p = ‖p.1‖ ^ 2 + (1 - p.2) ^ 2 := rfl
      have hsq : (1 + ε) ^ 2 ≤ 1 + 3 * ε := by nlinarith
      have : (1 + ε) ^ 2 * ‖p.1‖ ^ 2 ≤ (1 + 3 * ε) * ‖p.1‖ ^ 2 :=
        mul_le_mul_of_nonneg_right hsq (sq_nonneg _)
      nlinarith [sq_nonneg ‖p.1‖]
    refine common ε hε0 ({x | dsq (push ε p) < dsq x} ∩ coneᶜ)
      ((isOpen_lt continuous_const continuous_dsq).inter cone_isClosed.isOpen_compl) ⟨hdo, hqK⟩ ?_
    rw [Set.disjoint_left]
    rintro x ⟨hxd, hxK⟩ (hx | hx)
    · exact hxK hx
    · exact not_le.2 hxd (distA_le_distA_iff.1 hx.2.2)

/-! ## 4. The never-raises equivalence on a push-stable domain, and for cells -/

theorem shadowOf_neighbourSeparates_of {M : Point → Set Point} {D : Set Point}
    (hD : PushStable D) (hM : ∀ p ∈ D, M p ⊆ slab) : NeighbourSeparates shadowOf (· ∈ D) M :=
  neighbourSeparates_of_pushSeparates hD hM (fun _ => convex_convexHull ℝ _)
    (fun q _ => mem_shadowOf_self q) (fun q _ hx _ => cone_subset_shadowOf q hx)
    shadowOf_pushSeparates

theorem Sec_neighbourSeparates_of {M : Point → Set Point} {D : Set Point}
    (hD : PushStable D) (hM : ∀ p ∈ D, M p ⊆ slab) : NeighbourSeparates Sec (· ∈ D) M :=
  neighbourSeparates_of_pushSeparates hD hM convex_Sec (fun _ hq => mem_Sec_self hq)
    (fun q _ hx hd => ⟨cone_subset_slab hx, cone_subset_Cdir {q} hx, distA_le_distA_iff.2 hd⟩)
    Sec_pushSeparates

theorem sweep_neighbourSeparates_of {M : Point → Set Point} {D : Set Point}
    (hD : PushStable D) (hM : ∀ p ∈ D, M p ⊆ slab) : NeighbourSeparates sweep (· ∈ D) M :=
  neighbourSeparates_of_pushSeparates hD hM convex_sweep (fun _ hq => mem_sweep_self hq)
    (fun q _ hx _ => cone_subset_sweep q hx) sweep_pushSeparates

/-- Research consequence (tracker #59, **tent**, any push-stable domain): a kind of move whose
targets stay in the slab never raises the drawn volume, in any finite configuration of places of
the domain, exactly when each place's tent, with the cone, holds the move's targets. -/
theorem shadowOf_neverRaises_iff_of {M : Point → Set Point} {D : Set Point}
    (hD : PushStable D) (hM : ∀ p ∈ D, M p ⊆ slab) :
    NeverRaises shadowOf (· ∈ D) M ↔ ContainsTargets shadowOf (· ∈ D) M :=
  neverRaises_iff_containsTargets shadowOf_hW shadowOf_cone (shadowOf_neighbourSeparates_of hD hM)

theorem Sec_neverRaises_iff_of {M : Point → Set Point} {D : Set Point}
    (hD : PushStable D) (hM : ∀ p ∈ D, M p ⊆ slab) :
    NeverRaises Sec (· ∈ D) M ↔ ContainsTargets Sec (· ∈ D) M :=
  neverRaises_iff_containsTargets Sec_hW (fun _ hq => Sec_subset_cone hq)
    (Sec_neighbourSeparates_of hD hM)

theorem sweep_neverRaises_iff_of {M : Point → Set Point} {D : Set Point}
    (hD : PushStable D) (hM : ∀ p ∈ D, M p ⊆ slab) :
    NeverRaises sweep (· ∈ D) M ↔ ContainsTargets sweep (· ∈ D) M :=
  neverRaises_iff_containsTargets sweep_hW (fun _ hq => sweep_cone hq)
    (sweep_neighbourSeparates_of hD hM)

/-- Research consequence (tracker #59, **tent, cells**): for every kind of move whose targets stay
in the slab, "moving a cell never raises the drawn volume, in any finite configuration of cells" is
the same statement as "each cell's tent, with the cone, holds the move's targets". -/
theorem shadowOf_neverRaises_iff_cell {M : Point → Set Point} (hM : ∀ p ∈ cellDom, M p ⊆ slab) :
    NeverRaises shadowOf (· ∈ cellDom) M ↔ ContainsTargets shadowOf (· ∈ cellDom) M :=
  shadowOf_neverRaises_iff_of cellDom_pushStable hM

/-- Research consequence (tracker #59, **sector, cells**). -/
theorem Sec_neverRaises_iff_cell {M : Point → Set Point} (hM : ∀ p ∈ cellDom, M p ⊆ slab) :
    NeverRaises Sec (· ∈ cellDom) M ↔ ContainsTargets Sec (· ∈ cellDom) M :=
  Sec_neverRaises_iff_of cellDom_pushStable hM

/-- Research consequence (tracker #59, **sweep, cells**). -/
theorem sweep_neverRaises_iff_cell {M : Point → Set Point} (hM : ∀ p ∈ cellDom, M p ⊆ slab) :
    NeverRaises sweep (· ∈ cellDom) M ↔ ContainsTargets sweep (· ∈ cellDom) M :=
  sweep_neverRaises_iff_of cellDom_pushStable hM

/-- Research consequence (tracker #59, **tent, cells on or outside the surface**). -/
theorem shadowOf_neverRaises_iff_cellS {M : Point → Set Point} (hM : ∀ p ∈ cellDomS, M p ⊆ slab) :
    NeverRaises shadowOf (· ∈ cellDomS) M ↔ ContainsTargets shadowOf (· ∈ cellDomS) M :=
  shadowOf_neverRaises_iff_of cellDomS_pushStable hM

/-- Research consequence (tracker #59, **sector, cells on or outside the surface**). -/
theorem Sec_neverRaises_iff_cellS {M : Point → Set Point} (hM : ∀ p ∈ cellDomS, M p ⊆ slab) :
    NeverRaises Sec (· ∈ cellDomS) M ↔ ContainsTargets Sec (· ∈ cellDomS) M :=
  Sec_neverRaises_iff_of cellDomS_pushStable hM

/-- Research consequence (tracker #59, **sweep, cells on or outside the surface**). -/
theorem sweep_neverRaises_iff_cellS {M : Point → Set Point} (hM : ∀ p ∈ cellDomS, M p ⊆ slab) :
    NeverRaises sweep (· ∈ cellDomS) M ↔ ContainsTargets sweep (· ∈ cellDomS) M :=
  sweep_neverRaises_iff_of cellDomS_pushStable hM

/-! ## 5. Straight down and straight pull, for cells -/

/-- Lowering a cell straight down lands on a cell: the straight-down targets of a cell on or
outside the surface are strictly outside the cone and below A's level. -/
lemma downTargets_subset_cellDom {p : Point} (hp : p ∈ cellDomS) : downTargets p ⊆ cellDom := by
  rintro x ⟨hxK, h, h0, hh, rfl⟩
  exact ⟨h0, lt_of_le_of_lt hh hp.2.1, hxK⟩

/-- Pulling a cell straight toward the cone lands on a cell: the straight-pull targets of a cell
on or outside the surface are strictly outside the cone and below A's level. -/
lemma pullTargets_subset_cellDom {p : Point} (hp : p ∈ cellDomS) : pullTargets p ⊆ cellDom := by
  rintro x ⟨hxK, k, hk, a, b, ha, hb, hab, rfl⟩
  have e2 : (a • p + b • k).2 = a * p.2 + b * k.2 := rfl
  have ha0 : 0 < a := by
    rcases ha.eq_or_lt with h | h
    · subst h
      have hb1 : b = 1 := by linarith
      subst hb1
      exact absurd (by simpa using hk) hxK
    · exact h
  refine ⟨?_, ?_, hxK⟩
  · rw [e2]
    have := mul_nonneg ha hp.1
    have := mul_nonneg hb hk.1
    linarith
  · rw [e2]
    have h1 : a * p.2 < a * 1 := mul_lt_mul_of_pos_left hp.2.1 ha0
    have h2 : b * k.2 ≤ b * 1 := mul_le_mul_of_nonneg_left hk.2.1 hb
    linarith

lemma downTargets_subset_slab_cell : ∀ p ∈ cellDom, downTargets p ⊆ slab :=
  fun _ hp => (downTargets_subset_cellDom (cellDom_subset_cellDomS hp)).trans cellDom_subset_slab

lemma downTargets_subset_slab_cellS : ∀ p ∈ cellDomS, downTargets p ⊆ slab :=
  fun _ hp => (downTargets_subset_cellDom hp).trans cellDom_subset_slab

/-- Research consequence (tracker #59, #31 T3 (a) for cells, **tent**). -/
theorem shadowOf_straightDown_iff_vertical_cell :
    NeverRaises shadowOf (· ∈ cellDom) downTargets ↔
      ∀ p, p ∈ cellDom → ∀ h : ℝ, 0 ≤ h → h ≤ p.2 → ((p.1, h) : Point) ∈ cone ∪ shadowOf p :=
  straightDown_iff_vertical shadowOf_hW shadowOf_cone
    (shadowOf_neighbourSeparates_of cellDom_pushStable downTargets_subset_slab_cell)

/-- Research consequence (tracker #59, #31 T3 (a) for cells, **sector**). -/
theorem Sec_straightDown_iff_vertical_cell :
    NeverRaises Sec (· ∈ cellDom) downTargets ↔
      ∀ p, p ∈ cellDom → ∀ h : ℝ, 0 ≤ h → h ≤ p.2 → ((p.1, h) : Point) ∈ cone ∪ Sec p :=
  straightDown_iff_vertical Sec_hW (fun _ hq => Sec_subset_cone hq)
    (Sec_neighbourSeparates_of cellDom_pushStable downTargets_subset_slab_cell)

/-- Research consequence (tracker #59, #31 T3 (a) for cells, **sweep**; both sides hold). -/
theorem sweep_straightDown_iff_vertical_cell :
    NeverRaises sweep (· ∈ cellDom) downTargets ↔
      ∀ p, p ∈ cellDom → ∀ h : ℝ, 0 ≤ h → h ≤ p.2 → ((p.1, h) : Point) ∈ cone ∪ sweep p :=
  straightDown_iff_vertical sweep_hW (fun _ hq => sweep_cone hq)
    (sweep_neighbourSeparates_of cellDom_pushStable downTargets_subset_slab_cell)

theorem shadowOf_straightDown_iff_vertical_cellS :
    NeverRaises shadowOf (· ∈ cellDomS) downTargets ↔
      ∀ p, p ∈ cellDomS → ∀ h : ℝ, 0 ≤ h → h ≤ p.2 → ((p.1, h) : Point) ∈ cone ∪ shadowOf p :=
  straightDown_iff_vertical shadowOf_hW shadowOf_cone
    (shadowOf_neighbourSeparates_of cellDomS_pushStable downTargets_subset_slab_cellS)

theorem Sec_straightDown_iff_vertical_cellS :
    NeverRaises Sec (· ∈ cellDomS) downTargets ↔
      ∀ p, p ∈ cellDomS → ∀ h : ℝ, 0 ≤ h → h ≤ p.2 → ((p.1, h) : Point) ∈ cone ∪ Sec p :=
  straightDown_iff_vertical Sec_hW (fun _ hq => Sec_subset_cone hq)
    (Sec_neighbourSeparates_of cellDomS_pushStable downTargets_subset_slab_cellS)

theorem sweep_straightDown_iff_vertical_cellS :
    NeverRaises sweep (· ∈ cellDomS) downTargets ↔
      ∀ p, p ∈ cellDomS → ∀ h : ℝ, 0 ≤ h → h ≤ p.2 → ((p.1, h) : Point) ∈ cone ∪ sweep p :=
  straightDown_iff_vertical sweep_hW (fun _ hq => sweep_cone hq)
    (sweep_neighbourSeparates_of cellDomS_pushStable downTargets_subset_slab_cellS)

/-! ### Positive results, by restriction from the slab -/

lemma mem_slab_of_mem_cellDom : ∀ p, p ∈ cellDom → p ∈ slab := fun _ hp => cellDom_subset_slab hp

lemma mem_slab_of_mem_cellDomS : ∀ p, p ∈ cellDomS → p ∈ slab :=
  fun _ hp => cellDomS_subset_slab hp

/-- Candidate-rule fact (tracker #59, restriction of `sweep_neverRaises_down`). -/
theorem sweep_neverRaises_down_cell : NeverRaises sweep (· ∈ cellDom) downTargets :=
  neverRaises_mono mem_slab_of_mem_cellDom sweep_neverRaises_down

theorem sweep_neverRaises_down_cellS : NeverRaises sweep (· ∈ cellDomS) downTargets :=
  neverRaises_mono mem_slab_of_mem_cellDomS sweep_neverRaises_down

theorem sweep_containsTargets_down_cell : ContainsTargets sweep (· ∈ cellDom) downTargets :=
  containsTargets_mono mem_slab_of_mem_cellDom sweep_containsTargets_down

theorem sweep_containsTargets_down_cellS : ContainsTargets sweep (· ∈ cellDomS) downTargets :=
  containsTargets_mono mem_slab_of_mem_cellDomS sweep_containsTargets_down

theorem shadowOf_containsTargets_pull_cell : ContainsTargets shadowOf (· ∈ cellDom) pullTargets :=
  containsTargets_mono mem_slab_of_mem_cellDom shadowOf_containsTargets_pull

theorem shadowOf_containsTargets_pull_cellS :
    ContainsTargets shadowOf (· ∈ cellDomS) pullTargets :=
  containsTargets_mono mem_slab_of_mem_cellDomS shadowOf_containsTargets_pull

theorem sweep_containsTargets_pull_cell : ContainsTargets sweep (· ∈ cellDom) pullTargets :=
  containsTargets_mono mem_slab_of_mem_cellDom sweep_containsTargets_pull

theorem sweep_containsTargets_pull_cellS : ContainsTargets sweep (· ∈ cellDomS) pullTargets :=
  containsTargets_mono mem_slab_of_mem_cellDomS sweep_containsTargets_pull

/-- Research consequence (tracker #59, restriction of `shadowOf_neverRaises_pull`): pulling a cell
straight toward the cone never raises the tent rule's drawn volume, in any finite configuration of
cells. -/
theorem shadowOf_neverRaises_pull_cell : NeverRaises shadowOf (· ∈ cellDom) pullTargets :=
  neverRaises_mono mem_slab_of_mem_cellDom shadowOf_neverRaises_pull

theorem shadowOf_neverRaises_pull_cellS : NeverRaises shadowOf (· ∈ cellDomS) pullTargets :=
  neverRaises_mono mem_slab_of_mem_cellDomS shadowOf_neverRaises_pull

/-- Research consequence (tracker #59, restriction of `sweep_neverRaises_pull`). -/
theorem sweep_neverRaises_pull_cell : NeverRaises sweep (· ∈ cellDom) pullTargets :=
  neverRaises_mono mem_slab_of_mem_cellDom sweep_neverRaises_pull

theorem sweep_neverRaises_pull_cellS : NeverRaises sweep (· ∈ cellDomS) pullTargets :=
  neverRaises_mono mem_slab_of_mem_cellDomS sweep_neverRaises_pull

/-! ### The published witnesses are cells, and the refutations hold for cells -/

lemma downCell_mem_cellDom : downCell ∈ cellDom := by
  refine ⟨by norm_num [downCell], by norm_num [downCell], fun h => ?_⟩
  have h1 := h.2.2
  simp only [downCell] at h1
  rw [norm_smul_e0 (by norm_num)] at h1
  norm_num at h1

lemma downCell'_mem_cellDom : downCell' ∈ cellDom :=
  ⟨by norm_num [downCell'], by norm_num [downCell'], downCell'_not_mem_cone⟩

lemma downNb_mem_cellDom : downNb ∈ cellDom := push_mem_cellDom (by norm_num) downCell_mem_cellDom

lemma pullCell_mem_cellDom : pullCell ∈ cellDom := by
  refine ⟨by norm_num [pullCell], by norm_num [pullCell], fun h => ?_⟩
  have h1 := h.2.2
  simp only [pullCell] at h1
  rw [norm_smul_e0 (by norm_num)] at h1
  norm_num at h1

lemma pullCell'_mem_cellDom : pullCell' ∈ cellDom :=
  ⟨by norm_num [pullCell'], by norm_num [pullCell'], pullCell'_not_mem_cone⟩

lemma pullNb_mem_cellDom : pullNb ∈ cellDom := push_mem_cellDom (by norm_num) pullCell_mem_cellDom

/-- Candidate-rule fact (tracker #59, refutation for cells, **tent**): lowering the cell
`(2, 0, 1/2)` to `(2, 0, 0)` beside the cell `(2.1, 0, 1/2)` raises the tent rule's drawn volume;
all three points are cells. -/
theorem shadowOf_not_neverRaises_down_cell : ¬ NeverRaises shadowOf (· ∈ cellDom) downTargets :=
  fun h => (h downCell downCell_mem_cellDom downCell' downCell'_mem_downTargets {downNb}
    (Set.finite_singleton _) (by simpa using downNb_mem_cellDom)
    (by simpa using downCell_ne_downNb) (by simpa using downCell'_ne_downNb)).not_gt
    shadowOf_down_raises

/-- Candidate-rule fact (tracker #59, refutation for cells, **sector**). -/
theorem Sec_not_neverRaises_down_cell : ¬ NeverRaises Sec (· ∈ cellDom) downTargets :=
  fun h => (h downCell downCell_mem_cellDom downCell' downCell'_mem_downTargets {downNb}
    (Set.finite_singleton _) (by simpa using downNb_mem_cellDom)
    (by simpa using downCell_ne_downNb) (by simpa using downCell'_ne_downNb)).not_gt
    Sec_down_raises

/-- Candidate-rule fact (tracker #59, set form for cells, **tent**). -/
theorem shadowOf_not_containsTargets_down_cell :
    ¬ ContainsTargets shadowOf (· ∈ cellDom) downTargets := by
  intro h
  have hH : shadowOf downCell ⊆ {y : Point | 1 * inner ℝ e0 y.1 - 1 ≤ 2 * y.2} := by
    refine shadowOf_subset_of_convex (e0Half_convex 1 2) ?_
      (cone_subset_halfspace (by norm_num) (by norm_num))
    show 1 * inner ℝ e0 downCell.1 - 1 ≤ 2 * downCell.2
    simp only [downCell]; rw [inner_e0_smul]; norm_num
  rcases h downCell downCell_mem_cellDom downCell'_mem_downTargets with hc | hc
  · exact downCell'_not_mem_cone hc
  · have := hH hc
    simp only [Set.mem_ofPred_eq, downCell'] at this
    rw [inner_e0_smul] at this
    norm_num at this

/-- Candidate-rule fact (tracker #59, set form for cells, **sector**). -/
theorem Sec_not_containsTargets_down_cell : ¬ ContainsTargets Sec (· ∈ cellDom) downTargets := by
  intro h
  rcases h downCell downCell_mem_cellDom downCell'_mem_downTargets with hc | hc
  · exact downCell'_not_mem_cone hc
  · have := distA_le_distA_iff.1 hc.2.2
    change dsq downCell' ≤ dsq downCell at this
    rw [dsq_downCell, dsq_downCell'] at this
    norm_num at this

/-- Candidate-rule fact (tracker #59, refutation for cells, **sector**): pulling the cell
`(3/4, 0, 1/2)` halfway to the rim point `(1, 0, 0)` beside the cell `(0.825, 0, 1/2)` raises the
sector rule's drawn volume; the moved cell, its target and the neighbour are cells. -/
theorem Sec_not_neverRaises_pull_cell : ¬ NeverRaises Sec (· ∈ cellDom) pullTargets :=
  fun h => (h pullCell pullCell_mem_cellDom pullCell' pullCell'_mem_pullTargets {pullNb}
    (Set.finite_singleton _) (by simpa using pullNb_mem_cellDom)
    (by simpa using pullCell_ne_pullNb) (by simpa using pullCell'_ne_pullNb)).not_gt
    Sec_pull_raises

/-- Candidate-rule fact (tracker #59, set form for cells, **sector**). -/
theorem Sec_not_containsTargets_pull_cell : ¬ ContainsTargets Sec (· ∈ cellDom) pullTargets := by
  intro h
  rcases h pullCell pullCell_mem_cellDom pullCell'_mem_pullTargets with hc | hc
  · exact pullCell'_not_mem_cone hc
  · have := distA_le_distA_iff.1 hc.2.2
    change dsq pullCell' ≤ dsq pullCell at this
    rw [dsq_pullCell, dsq_pullCell'] at this
    norm_num at this

end

end ObeliskV1.Interior
