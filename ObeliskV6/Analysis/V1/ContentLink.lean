import ObeliskV6.Analysis.V1.InsideToOutside

/-! **Carried into v6** from obelisk v1 (GitHub `obelisk-theory`), `theory/proofs/lean/Obelisk/ContentLink.lean` at main `3a067ad6` (contained in obelisk-theory main `6eb1683`); Lean 4.34. Namespace `Obelisk` is renamed `ObeliskV1`; imports point here. Proofs unchanged except local fixes for Lean 4.36 and the Physlib Mathlib. Quotations of the owner inside comments are replaced by a marker; the words stay in the source repository. v1 has its own geometry; nothing here is stated on the primitives of `Obelisk/Primitives.lean`. Record labels (W-, TC-, R-, S-) are v1's. -/


/-!
# Content as a weight: a link from fixed fact places that reads what the facts say

**Note, 2026-11-11 (agent-written; Claude Code session 62d1a55c; TC-037, W-092; tracker #135).** The
cylinder is no longer part of the model. Will, replacing W-088: [the owner's words; kept in the source repository]
(W-092; `theory/changes/TC-037-no-cylinder.md`). Where text below calls the cylinder his ruling, an
invariant or the model, it records the status of 2026-11-10 and is kept as history. The cylinder
bound (`InWall`) is an assumption of the results that use it, not a rule of the model. The results
stand as mathematics under that assumption. For a point on or outside the cone, both arms of an
agent's encoding of his statement of the right-angle law (the predicate `RightAngleLaw.Law`, an
ADDED candidate encoding; his statement is a statement, not a ruling: ledger
`dec-20261110-no-cylinder-only-right-angle-law`) reach the cone exactly when the point is in
`cylinder` (`RightAngleLaw.law_iff_cylinder`). A separate matter, not about the cylinder bound:
whether a cast from expressionspace onto the cone may land on "nothing" stays unruled. Will, typed
in another session and relayed verbatim (a ledger row, not an approval): [the owner's words; kept in the source repository] (ledger `dec-20261110-cast-landing-on-nothing-not-ruled`). [Note
2026-11-11 (agent-written, review of TC-037 #135): this quotation was moved here from beside the
cylinder bound, which it is not about, and the right-angle result is attributed to an agent's
encoding of his statement, not to his statement.] This note changes no statement, definition, field,
name, import or proof.

**Note, 2026-11-10 (agent-written; Claude Code session 62d1a55c; TC-036, W-091).** The angle test
from A (the pairing measured from A, `Interior.pair` on `Interior.fromA`; "opposes", `Interior.Opp`;
the dual interior, `Interior.exprInterior` and `Interior.dual`; and what is built on them) left the
theory on 2026-11-10. Will: [the owner's words; kept in the source repository] (W-091; `theory/changes/TC-036-angle-test-from-a-out.md`; history:
`theory/history/CURRENT-POSITION-superseded.md`). The results in this file stand
as mathematics and as history, not as theory; this note changes no statement, definition or proof.

*Rest on the angle test:* its main results, 75 of 98 declarations: `halfDual`, `resultant` (a sum of
vectors from A), `field`, `contentDual`, `CAdmits`, `CAdmittedHeld`, `CAdmittedCur` and everything
stated with them (§1 to §6: `field_*`, `content_matters`, `more_content_can_admit`,
`placeOnly_excludes_both`, `stale_content_*`, `resultant_*`, `cone_subset_halfDual_iff`,
`factDual_eq_iInter_contentDual`, `contentDual_one_wall`, `effFact_resultant`,
`negative_weight_excludes_cone`, `edges_never_meet_resultant_iff`, `boundary_clearance`,
`surface_fact_absorbed`, `contentStep*`, `contentRun*`, `same_place_versions_move_differently`,
`stale_and_current_rest_apart`, `current_cell_comes_to_rest`, `changedAlt*`, `volume_changedAlt*`,
`tsum_changedAlt`). *Do not rest on it:* 23 declarations: `dirCone` and its closure facts,
`gradForm`, `effFact`, `effFact_mem_cone`, the fact places and weights used as witnesses (`qMir`,
`q2`, `wAB`, `wVer`, `wVer'`, `negBase`, `qS`, `wAlt`) with their membership facts, `sameCells` and
`sameSF`.

The paragraph [the owner's words; kept in the source repository] below records what was approved text when the module
was written; the pairing measured from A and the self-duality it names are no longer theory.

Where text below calls any of this ruled, approved, adopted, core or theory, it records the status
before 2026-11-10.

Session 62d1a55c, 2026-11-10, no tracker issue (the brief says so). Results:
`records/runs/20261110-inside-to-outside/content-RESULTS.md`. Outside the build root
(`Obelisk.lean` does not import it): build with `lake build ObeliskV1.ContentLink`; axioms in
`check/ContentLinkAxioms.lean`. Builds on `Obelisk.InsideToOutside` (imported, not edited).

## Will's words, verbatim (as relayed in the brief; none of it is a ruling on this module)

* Turn 8: [the owner's words; kept in the source repository].
* Turn 6: [the owner's words; kept in the source repository].
* Ledger `dec-20261110-eventually-no-new-room-question` (a question of his, not a ruling):
  [the owner's words; kept in the source repository].

Approved text used, unchanged (approved when written; no longer theory since 2026-11-10, W-091,
TC-036): §2a's pairing measured from A,
`⟨⟨q,p⟩⟩ = ⟨x_q,x_p⟩ + (1 − h_q)(1 − h_p)` (`Interior.pair`, `Interior.fromA`), and the
self-duality of the 45° cone. Cells stay inside the cylinder (W-088; `InWall`).

## Everything else is the agent's

**Every definition below is an ADDED candidate encoding and adopts nothing.** The candidate tested
(the lead's, from the brief): fact places are fixed (`q : ι → Point`, one place per fact); a
version gives each fact a real weight `w i` standing in for its content; the facts add up to one
resultant `R = ∑ i, w i • fromA (q i)`; the version's field on the outside is the linear form
`φ(p) = pair R (fromA p)`; a place is admitted by the version iff `φ(p) ≥ 0`. "Admitted" is
`InsideToOutside`'s word, not [the owner's words; kept in the source repository]. No tent, drawing or drawn volume appears; L3, V, the
State Law, H1 and activation are not mentioned or redefined.

## Results (plain words; section numbers are the file's)

1. **Field** (§1). `φ` is the sum of the facts' contributions (`field_eq_sum`), linear in the
   weights (`field_add`, `field_smul`), and affine in the place with constant derivative
   (`field_add_disp`, `hasFDerivAt_field`): its gradient is the constant linear form
   `gradForm R`, i.e. the vector `(R.1, −R.2)`. Linearity and the constant gradient hold by
   construction (the pairing is linear); what is new against the place-only duals is only that
   the field reads content. Reading his T6 [the owner's words; kept in the source repository] as this linearity is the agent's;
   "massively" is not measured. No divergence or flux claim is made.
2. **Content matters with places fixed** (§2). Two versions on the same two facts, both with
   strictly positive weights, admit different places inside the cylinder, each excluding a place
   the other admits (`content_matters`); the place-only link excludes both places under every
   version (`placeOnly_excludes_both`). Over `StaleFactspace`, with the cells of `twoCellsSF` (at
   directions 0 and π), places fixed and no fact withdrawn, though one fact's content drops from
   12 to 1 between versions: a stale cell admitted by its old version and excluded by the current one
   (`stale_content_admitted_current_excludes`) and the converse
   (`stale_content_excluded_current_admits`). Raising a content can admit more
   (`more_content_can_admit`): content is not a monotone constraint.
3. **Signs** (§3). Non-negative weights on facts of the cone put `R` in the cone of directions
   (`resultant_mem_dirCone`), so every version admits the whole cone (`cone_subset_contentDual`);
   exactly, the cone is admitted iff `R` lies in that cone of directions
   (`cone_subset_halfDual_iff`, self-duality). The place-only region is what every non-negative
   content agrees on (`factDual_eq_iInter_contentDual`). With non-negative weights a version acts
   as one effective fact on the cone's base, the facts' weighted projection from A
   (`contentDual_one_wall`, `effFact_resultant`): one plane through A per version. A negative
   weight can exclude part of the cone, interior included (`negative_weight_excludes_cone`,
   `exists_cone_excluded_iff`).
4. **Edges** (§4; "edges" here is the agent's object, a version's boundary plane against the cone,
   not the thread's outer space and surface). `φ > 0` on the cone below A iff `R` is strictly inside the cone of directions
   (`edges_never_meet_resultant_iff`), with a margin (`field_margin`) and a clearance of the
   boundary from the surface (`boundary_clearance`). One interior fact with positive weight is
   enough (`resultant_strict`); a surface fact with an interior partner no longer touches the
   surface (`surface_fact_absorbed`).
5. **Motion** (§5). `contentStep`: an admitted cell rests, an excluded one slides. It keeps the
   cylinder (`contentStep_inWall`), never lowers `φ` (`field_contentStep_ge`, runs:
   `field_contentRun_mono`), and, for `R` strictly inside, admits the cell after finitely many
   steps (`contentRun_eventually_admitted`). Two cells at one place (`sameCells`) holding
   different versions move differently (`same_place_versions_move_differently`); the stale one
   rests at departure 1/4 while the current one is within `(1 − r)/4` from step 1 on
   (`stale_and_current_rest_apart`) and comes to rest somewhere that depends on the rate
   (`current_cell_comes_to_rest`). Moving toward A along the ray only scales the field
   (`field_mvToward`), so it cannot admit anyone.
6. **Not used up** (§6). Alternating two contents on fixed places changes the admitted region
   by the same positive volume at every event (`volume_changedAlt`, `volume_changedAlt_pos`), so
   the changes do not tend to zero (`not_tendsto_changedAlt`) and add up to infinity
   (`tsum_changedAlt`). This sets a chosen alternation against `FactSaturation`'s monotone
   accumulation of places: a place-only link with facts withdrawn and re-added would not
   saturate either. It shows only that nothing in this encoding bounds content change.
-/

namespace ObeliskV1.ContentLink

open ObeliskV1 ObeliskV1.Interior ObeliskV1.MoveKinds ObeliskV1.Expressionspace ObeliskV1.SlideLaw
  ObeliskV1.Factspace ObeliskV1.CylinderModel ObeliskV1.InsideToOutside Set Filter Topology
  MeasureTheory

noncomputable section

/-! ## 1. Content as a weight: the resultant and its field -/

/-- ADDED candidate encoding, adopts nothing. The cone of directions from A: the vectors
`fromA p` of the cone's places and their non-negative multiples (`‖x‖ ≤ t`). -/
def dirCone : Set (Plane × ℝ) := {y | ‖y.1‖ ≤ y.2}

/-- ADDED candidate encoding, adopts nothing. The places a vector `R` admits: those pairing
non-negatively with it, measured from A.
No longer theory (W-091, 2026-11-10): it rests on the angle test from A. -/
def halfDual (R : Plane × ℝ) : Set Point := {p | 0 ≤ pair R (fromA p)}

variable {ι : Type*} [Fintype ι]

/-- ADDED candidate encoding, adopts nothing. The resultant of a version: fact `i` sits at the
fixed place `q i` and carries the weight `w i` (its content); the facts add as vectors from A. -/
def resultant (q : ι → Point) (w : ι → ℝ) : Plane × ℝ := ∑ i, w i • fromA (q i)

/-- ADDED candidate encoding, adopts nothing. The version's field at a place: the pairing of the
resultant with the place, measured from A.
No longer theory (W-091, 2026-11-10): it rests on the angle test from A. -/
def field (q : ι → Point) (w : ι → ℝ) (p : Point) : ℝ := pair (resultant q w) (fromA p)

/-- ADDED candidate encoding, adopts nothing. What a version admits: the places where its field
is non-negative. -/
def contentDual (q : ι → Point) (w : ι → ℝ) : Set Point := halfDual (resultant q w)

/-- ADDED candidate encoding, adopts nothing. The version `(q, w)` admits the place `P`. -/
def CAdmits (q : ι → Point) (w : ι → ℝ) (P : Place) : Prop := toPoint P ∈ contentDual q w

theorem mem_contentDual_iff (q : ι → Point) (w : ι → ℝ) (p : Point) :
    p ∈ contentDual q w ↔ 0 ≤ field q w p := Iff.rfl

lemma pair_sum_left {κ : Type*} (s : Finset κ) (f : κ → Plane × ℝ) (y : Plane × ℝ) :
    pair (∑ i ∈ s, f i) y = ∑ i ∈ s, pair (f i) y := by
  simp only [pair, Prod.fst_sum, Prod.snd_sum, sum_inner, Finset.sum_mul, Finset.sum_add_distrib]

/-- **Superposition.** The field is the sum of each fact's weighted pairing with the place. -/
theorem field_eq_sum (q : ι → Point) (w : ι → ℝ) (p : Point) :
    field q w p = ∑ i, w i * pair (fromA (q i)) (fromA p) := by
  unfold field resultant
  rw [pair_sum_left]
  simp only [pair_smul_left]

/-- The field is additive in the contents. -/
theorem field_add (q : ι → Point) (w w' : ι → ℝ) (p : Point) :
    field q (w + w') p = field q w p + field q w' p := by
  simp only [field_eq_sum, Pi.add_apply, add_mul, Finset.sum_add_distrib]

/-- The field scales with the contents. -/
theorem field_smul (q : ι → Point) (c : ℝ) (w : ι → ℝ) (p : Point) :
    field q (c • w) p = c * field q w p := by
  simp only [field_eq_sum, Pi.smul_apply, smul_eq_mul, mul_assoc, Finset.mul_sum]

/-- The pairing of any vector with a place, in the place's coordinates. -/
lemma pair_fromA_toPoint (R : Plane × ℝ) (P : Place) :
    pair R (fromA (toPoint P)) =
      P.axisDist * inner ℝ R.1 (dirVec P.direction) + R.2 * (1 - P.height) := by
  simp only [pair, fromA, toPoint, real_inner_smul_right]

/-- ADDED candidate encoding, adopts nothing. The derivative of a version's field: the constant
linear form `v ↦ ⟨R.1, v.1⟩ − R.2 · v.2`, i.e. the constant vector `(R.1, −R.2)`. -/
def gradForm (R : Plane × ℝ) : Point →L[ℝ] ℝ :=
  (innerSL ℝ R.1).comp (ContinuousLinearMap.fst ℝ Plane ℝ) - R.2 • ContinuousLinearMap.snd ℝ Plane ℝ

lemma gradForm_apply (R : Plane × ℝ) (v : Point) :
    gradForm R v = inner ℝ R.1 v.1 - R.2 * v.2 := by
  simp [gradForm, innerSL_apply_apply]

lemma pair_fromA_eq (R : Plane × ℝ) (p : Point) : pair R (fromA p) = R.2 + gradForm R p := by
  rw [gradForm_apply]; simp only [pair, fromA]; ring

/-- **Affine in the place, by construction.** Displacing a place by `v` changes the field by
`gradForm R v`, whatever the place: the pairing is linear, so the field is affine with a constant
gradient. -/
theorem field_add_disp (q : ι → Point) (w : ι → ℝ) (p v : Point) :
    field q w (p + v) = field q w p + gradForm (resultant q w) v := by
  unfold field
  rw [pair_fromA_eq, pair_fromA_eq, map_add]; ring

/-- The field is differentiable everywhere with the same derivative `gradForm R`. -/
theorem hasFDerivAt_field (q : ι → Point) (w : ι → ℝ) (p : Point) :
    HasFDerivAt (field q w) (gradForm (resultant q w)) p := by
  have : field q w = fun p => (resultant q w).2 + gradForm (resultant q w) p := by
    funext p; exact pair_fromA_eq _ p
  rw [this]
  exact (gradForm _).hasFDerivAt.const_add _

lemma continuous_pair_fromA (R : Plane × ℝ) : Continuous fun p : Point => pair R (fromA p) := by
  have : (fun p : Point => pair R (fromA p)) = fun p => R.2 + gradForm R p := by
    funext p; exact pair_fromA_eq R p
  rw [this]
  exact continuous_const.add (gradForm R).continuous

/-! ## 2. Content matters with fixed places -/

/-- ADDED candidate encoding, adopts nothing. The mirror of `InsideToOutside.qOpp`: half height,
two fifths of a unit from the axis, direction 0. -/
def qMir : Point := ((2 / 5 : ℝ) • dirVec 0, 1 / 2)

/-- ADDED candidate encoding, adopts nothing. Two facts at fixed places: `true` at `qOpp`
(direction π), `false` at `qMir` (direction 0). -/
def q2 : Bool → Point := fun b => if b then qOpp else qMir

/-- ADDED candidate encoding, adopts nothing. Contents `a` on the fact at `qOpp` and `b` on the
fact at `qMir`. -/
def wAB (a b : ℝ) : Bool → ℝ := fun i => if i then a else b

theorem qMir_mem_cone : qMir ∈ cone := by
  refine ⟨by norm_num [qMir], by norm_num [qMir], ?_⟩
  show ‖(2 / 5 : ℝ) • dirVec 0‖ ≤ 1 - 1 / 2
  rw [norm_smul, norm_dirVec]; norm_num

theorem qMir_strict : ‖qMir.1‖ < 1 - qMir.2 := by
  show ‖(2 / 5 : ℝ) • dirVec 0‖ < 1 - 1 / 2
  rw [norm_smul, norm_dirVec]; norm_num

theorem q2_strict (i : Bool) : q2 i ∈ cone ∧ ‖(q2 i).1‖ < 1 - (q2 i).2 := by
  cases i
  · exact ⟨qMir_mem_cone, qMir_strict⟩
  · exact ⟨qOpp_mem_cone, qOpp_strict⟩

lemma pair_qMir_basePlace (θ : Real.Angle) :
    pair (fromA qMir) (fromA (toPoint (basePlace θ))) =
      (3 / 10 : ℝ) * inner ℝ (dirVec 0) (dirVec θ) + 1 / 4 := by
  simp only [pair, fromA, qMir, toPoint, basePlace, real_inner_smul_left, real_inner_smul_right]
  ring

lemma field_q2 (a b : ℝ) (p : Point) :
    field q2 (wAB a b) p = a * pair (fromA qOpp) (fromA p) + b * pair (fromA qMir) (fromA p) := by
  rw [field_eq_sum, Fintype.sum_bool]
  simp [q2, wAB]

/-- The field of contents `(a, b)` at the cell at half height, axis distance 3/4, direction 0. -/
lemma field_q2_dir0 (a b : ℝ) : field q2 (wAB a b) (toPoint (basePlace 0)) = (-a + 11 * b) / 20 := by
  have h1 := pair_qOpp_basePlace 0
  have h2 := pair_qMir_basePlace 0
  rw [real_inner_comm, inner_dirVec_zero_pi] at h1
  rw [inner_dirVec_self] at h2
  rw [field_q2, h1, h2]; ring

/-- The same at direction π. -/
lemma field_q2_dirPi (a b : ℝ) :
    field q2 (wAB a b) (toPoint (basePlace ((Real.pi : ℝ) : Real.Angle))) = (11 * a - b) / 20 := by
  have h1 := pair_qOpp_basePlace ((Real.pi : ℝ) : Real.Angle)
  have h2 := pair_qMir_basePlace ((Real.pi : ℝ) : Real.Angle)
  rw [inner_dirVec_self] at h1
  rw [inner_dirVec_zero_pi] at h2
  rw [field_q2, h1, h2]; ring

/-- **Content matters with the places fixed.** The same two facts, both strictly inside the cone,
with strictly positive contents in both versions: contents `(1, 12)` admit the cell at direction 0
and exclude the cell at direction π; contents `(12, 1)` do the reverse. Both cells are inside the
cylinder. -/
theorem content_matters :
    (∀ i, q2 i ∈ cone ∧ ‖(q2 i).1‖ < 1 - (q2 i).2) ∧
      (∀ i, 0 < wAB 1 12 i ∧ 0 < wAB 12 1 i) ∧
      CAdmits q2 (wAB 1 12) (basePlace 0) ∧ ¬ CAdmits q2 (wAB 12 1) (basePlace 0) ∧
      ¬ CAdmits q2 (wAB 1 12) (basePlace ((Real.pi : ℝ) : Real.Angle)) ∧
      CAdmits q2 (wAB 12 1) (basePlace ((Real.pi : ℝ) : Real.Angle)) ∧
      InWall (basePlace 0) ∧ InWall (basePlace ((Real.pi : ℝ) : Real.Angle)) := by
  refine ⟨q2_strict, fun i => by cases i <;> norm_num [wAB], ?_, ?_, ?_, ?_,
    basePlace_inWall _, basePlace_inWall _⟩
  · show 0 ≤ field q2 (wAB 1 12) _; rw [field_q2_dir0]; norm_num
  · show ¬ 0 ≤ field q2 (wAB 12 1) _; rw [field_q2_dir0]; norm_num
  · show ¬ 0 ≤ field q2 (wAB 1 12) _; rw [field_q2_dirPi]; norm_num
  · show 0 ≤ field q2 (wAB 12 1) _; rw [field_q2_dirPi]; norm_num

/-- **More content can admit more.** Raising one fact's content and lowering none (from `(12, 1)`
to `(12, 12)`) admits a cell that was excluded: under the content link, content is not a
monotone constraint. -/
theorem more_content_can_admit :
    wAB 12 1 ≤ wAB 12 12 ∧ ¬ CAdmits q2 (wAB 12 1) (basePlace 0) ∧
      CAdmits q2 (wAB 12 12) (basePlace 0) := by
  refine ⟨fun i => by cases i <;> norm_num [wAB], ?_, ?_⟩
  · show ¬ 0 ≤ field q2 (wAB 12 1) _; rw [field_q2_dir0]; norm_num
  · show 0 ≤ field q2 (wAB 12 12) _; rw [field_q2_dir0]; norm_num

/-- **Contrast: the place-only link** (`InsideToOutside.factDual`) on the same two places excludes
both cells, under every version, since it never reads contents. -/
theorem placeOnly_excludes_both :
    toPoint (basePlace 0) ∉ factDual (range q2) ∧
      toPoint (basePlace ((Real.pi : ℝ) : Real.Angle)) ∉ factDual (range q2) := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have := h qOpp ⟨true, rfl⟩
    rw [pair_qOpp_basePlace, real_inner_comm, inner_dirVec_zero_pi] at this
    linarith
  · have := h qMir ⟨false, rfl⟩
    rw [pair_qMir_basePlace, inner_dirVec_zero_pi] at this
    linarith

section Versions

variable {Label V : Type*} {C : Cells Label ℕ}

/-- ADDED candidate encoding, adopts nothing. Cell `l` at moment `n` is admitted by the version
it holds: fact places `q` fixed for every version, contents `weights v` per version. -/
def CAdmittedHeld (S : StaleFactspace C V) (q : ι → Point) (weights : V → ι → ℝ) (l : Label)
    (n : ℕ) : Prop :=
  CAdmits q (weights (S.version (S.held l n))) (C.place l n)

/-- ADDED candidate encoding, adopts nothing. Cell `l` at moment `n` is admitted by the current
version. -/
def CAdmittedCur (S : StaleFactspace C V) (q : ι → Point) (weights : V → ι → ℝ) (l : Label)
    (n : ℕ) : Prop :=
  CAdmits q (weights (S.version (S.cur n))) (C.place l n)

end Versions

/-- ADDED candidate encoding, adopts nothing. Contents by version: version 0 weighs the fact at
direction 0 more (`(1, 12)`), every later version the fact at direction π (`(12, 1)`). -/
def wVer : ℕ → Bool → ℝ := fun k => if k = 0 then wAB 1 12 else wAB 12 1

/-- ADDED candidate encoding, adopts nothing. The swapped sequence. -/
def wVer' : ℕ → Bool → ℝ := fun k => if k = 0 then wAB 12 1 else wAB 1 12

/-- **A stale cell, places fixed, no fact withdrawn.** Over `twoCellsSF` (cell `false` never
persuaded, holds version 0; cell `true` up to date), with contents `wVer` on the fixed places
`q2`: at moment 1 the stale cell is admitted by its old version and excluded by the current one,
and the up-to-date cell is admitted by the current one. Compare
`InsideToOutside.admittedHeld_iff_of_const`: with places fixed, the place-only link cannot do
this. -/
theorem stale_content_admitted_current_excludes :
    CAdmittedHeld (twoCellsSF id) q2 wVer false 1 ∧
      ¬ CAdmittedCur (twoCellsSF id) q2 wVer false 1 ∧
      CAdmittedCur (twoCellsSF id) q2 wVer true 1 ∧
      (twoCellsSF id).held false 1 < (twoCellsSF id).cur 1 ∧
      (∀ l n, InWall (twoCellsModel.place l n)) ∧ (∀ k i, 0 < wVer k i) := by
  refine ⟨?_, ?_, ?_, by simp [twoCellsSF], fun l n => twoCellsModel.inWall l n, ?_⟩
  · show 0 ≤ field q2 (wVer (id (if false = true then 1 else 0))) (toPoint (basePlace 0))
    simp only [Bool.false_eq_true, ↓reduceIte, id, wVer]
    rw [field_q2_dir0]; norm_num
  · show ¬ 0 ≤ field q2 (wVer (id 1)) (toPoint (basePlace 0))
    simp only [id, wVer, one_ne_zero, ↓reduceIte]
    rw [field_q2_dir0]; norm_num
  · show 0 ≤ field q2 (wVer (id 1)) (toPoint (basePlace ((Real.pi : ℝ) : Real.Angle)))
    simp only [id, wVer, one_ne_zero, ↓reduceIte]
    rw [field_q2_dirPi]; norm_num
  · intro k i; unfold wVer; split_ifs <;> cases i <;> norm_num [wAB]

/-- **The converse, again without withdrawing a fact.** With the swapped contents `wVer'`, the
stale cell is excluded by its old version and admitted by the current one. Compare
`InsideToOutside.stale_excluded_current_admits`, which needed the fact withdrawn. -/
theorem stale_content_excluded_current_admits :
    ¬ CAdmittedHeld (twoCellsSF id) q2 wVer' false 1 ∧
      CAdmittedCur (twoCellsSF id) q2 wVer' false 1 ∧ (∀ k i, 0 < wVer' k i) := by
  refine ⟨?_, ?_, ?_⟩
  · show ¬ 0 ≤ field q2 (wVer' (id (if false = true then 1 else 0))) (toPoint (basePlace 0))
    simp only [Bool.false_eq_true, ↓reduceIte, id, wVer']
    rw [field_q2_dir0]; norm_num
  · show 0 ≤ field q2 (wVer' (id 1)) (toPoint (basePlace 0))
    simp only [id, wVer', one_ne_zero, ↓reduceIte]
    rw [field_q2_dir0]; norm_num
  · intro k i; unfold wVer'; split_ifs <;> cases i <;> norm_num [wAB]

/-! ## 3. Signs: when content can and cannot exclude the cone -/

theorem fromA_mem_dirCone {p : Point} (hp : p ∈ cone) : fromA p ∈ dirCone := hp.2.2

theorem zero_mem_dirCone : (0 : Plane × ℝ) ∈ dirCone := by
  show ‖(0 : Plane × ℝ).1‖ ≤ (0 : Plane × ℝ).2
  simp

theorem dirCone_add {y z : Plane × ℝ} (hy : y ∈ dirCone) (hz : z ∈ dirCone) :
    y + z ∈ dirCone := by
  show ‖(y + z).1‖ ≤ (y + z).2
  rw [Prod.fst_add, Prod.snd_add]
  exact (norm_add_le _ _).trans (add_le_add hy hz)

theorem dirCone_smul {c : ℝ} (hc : 0 ≤ c) {y : Plane × ℝ} (hy : y ∈ dirCone) :
    c • y ∈ dirCone := by
  show ‖(c • y).1‖ ≤ (c • y).2
  rw [Prod.smul_fst, Prod.smul_snd, norm_smul, Real.norm_of_nonneg hc, smul_eq_mul]
  exact mul_le_mul_of_nonneg_left hy hc

/-- **Non-negative contents on facts of the cone keep the resultant in the cone of directions.** -/
theorem resultant_mem_dirCone {q : ι → Point} {w : ι → ℝ} (hq : ∀ i, q i ∈ cone)
    (hw : ∀ i, 0 ≤ w i) : resultant q w ∈ dirCone := by
  unfold resultant
  exact Finset.sum_induction _ (· ∈ dirCone) (fun _ _ => dirCone_add) zero_mem_dirCone
    (fun i _ => dirCone_smul (hw i) (fromA_mem_dirCone (hq i)))

/-- Two vectors of the cone of directions pair non-negatively (self-duality). -/
theorem pair_nonneg_of_dirCone {y z : Plane × ℝ} (hy : y ∈ dirCone) (hz : z ∈ dirCone) :
    0 ≤ pair y z := by
  have h1 := neg_abs_le (inner ℝ y.1 z.1)
  have h2 := abs_real_inner_le_norm y.1 z.1
  have h3 : ‖y.1‖ * ‖z.1‖ ≤ y.2 * z.2 :=
    mul_le_mul hy hz (norm_nonneg _) ((norm_nonneg _).trans hy)
  unfold pair; linarith

/-- ADDED candidate encoding, adopts nothing. The base point of the cone on the side opposite a
nonzero horizontal vector `x`. -/
def negBase (x : Plane) : Point := (-(‖x‖⁻¹) • x, 0)

theorem negBase_mem_cone {x : Plane} (hx : x ≠ 0) : negBase x ∈ cone := by
  have hn : 0 < ‖x‖ := norm_pos_iff.mpr hx
  refine ⟨le_rfl, zero_le_one, ?_⟩
  show ‖-(‖x‖⁻¹) • x‖ ≤ 1 - 0
  rw [norm_smul, norm_neg, norm_inv, norm_norm, inv_mul_cancel₀ hn.ne']; norm_num

lemma pair_negBase (R : Plane × ℝ) (hx : R.1 ≠ 0) : pair R (fromA (negBase R.1)) = -‖R.1‖ + R.2 := by
  have hn : 0 < ‖R.1‖ := norm_pos_iff.mpr hx
  simp only [pair, fromA, negBase, real_inner_smul_right, real_inner_self_eq_norm_sq, sub_zero,
    mul_one]
  field_simp

lemma pair_baseCentre (R : Plane × ℝ) : pair R (fromA ((0 : Plane), (0 : ℝ))) = R.2 := by
  simp [pair, fromA]

theorem baseCentre_mem_cone : ((0 : Plane), (0 : ℝ)) ∈ cone :=
  ⟨le_rfl, zero_le_one, by simp⟩

/-- **Self-duality, exactly.** A version admits the whole cone iff its resultant lies in the cone of
directions. -/
theorem cone_subset_halfDual_iff (R : Plane × ℝ) : cone ⊆ halfDual R ↔ R ∈ dirCone := by
  constructor
  · intro h
    show ‖R.1‖ ≤ R.2
    by_cases h0 : R.1 = 0
    · have := h baseCentre_mem_cone
      change 0 ≤ pair R _ at this
      rw [pair_baseCentre] at this
      rw [h0, norm_zero]; exact this
    · have := h (negBase_mem_cone h0)
      change 0 ≤ pair R _ at this
      rw [pair_negBase R h0] at this
      linarith
  · intro hR p hp
    exact pair_nonneg_of_dirCone hR (fromA_mem_dirCone hp)

/-- **Non-negative content cannot exclude the cone.** -/
theorem cone_subset_contentDual {q : ι → Point} {w : ι → ℝ} (hq : ∀ i, q i ∈ cone)
    (hw : ∀ i, 0 ≤ w i) : cone ⊆ contentDual q w :=
  (cone_subset_halfDual_iff _).2 (resultant_mem_dirCone hq hw)

/-- Some place of the cone is excluded iff the resultant has left the cone of directions. -/
theorem exists_cone_excluded_iff (q : ι → Point) (w : ι → ℝ) :
    (∃ p ∈ cone, p ∉ contentDual q w) ↔ resultant q w ∉ dirCone := by
  rw [← cone_subset_halfDual_iff, not_subset]; rfl

/-- With non-negative contents, everything the place-only link admits, the content link admits. -/
theorem factDual_subset_contentDual (q : ι → Point) {w : ι → ℝ} (hw : ∀ i, 0 ≤ w i) :
    factDual (range q) ⊆ contentDual q w := by
  intro p hp
  show 0 ≤ pair (resultant q w) (fromA p)
  unfold resultant
  rw [pair_sum_left]
  exact Finset.sum_nonneg fun i _ => by
    rw [pair_smul_left]; exact mul_nonneg (hw i) (hp _ ⟨i, rfl⟩)

/-- **The place-only link is what every non-negative content agrees on.** -/
theorem factDual_eq_iInter_contentDual (q : ι → Point) :
    factDual (range q) = ⋂ (w : ι → ℝ) (_ : ∀ i, 0 ≤ w i), contentDual q w := by
  classical
  apply le_antisymm
  · exact subset_iInter₂ fun w hw => factDual_subset_contentDual q hw
  · intro p hp x hx
    obtain ⟨i, rfl⟩ := hx
    have h := mem_iInter₂.1 hp (fun j => if j = i then 1 else 0)
      (fun j => by split_ifs <;> norm_num)
    have e : resultant q (fun j => if j = i then (1 : ℝ) else 0) = fromA (q i) := by
      simp [resultant, ite_smul]
    change 0 ≤ pair (resultant q _) (fromA p) at h
    rw [e] at h
    exact h

/-- ADDED candidate encoding, adopts nothing. The effective fact of a resultant with positive
vertical part: the point on the cone's base on the ray from A along `R`. -/
def effFact (R : Plane × ℝ) : Point := (R.2⁻¹ • R.1, 0)

theorem halfDual_eq_factDual_effFact {R : Plane × ℝ} (h : 0 < R.2) :
    halfDual R = factDual {effFact R} := by
  ext p
  simp only [halfDual, mem_ofPred_eq, factDual, mem_singleton_iff, forall_eq, effFact, pair, fromA,
    sub_zero, one_mul, real_inner_smul_left]
  have e : R.2⁻¹ * inner ℝ R.1 p.1 + (1 - p.2) = R.2⁻¹ * (inner ℝ R.1 p.1 + R.2 * (1 - p.2)) := by
    field_simp
  rw [e]
  constructor
  · intro hh; exact mul_nonneg (inv_nonneg.2 h.le) hh
  · intro hh; exact nonneg_of_mul_nonneg_right hh (inv_pos.2 h)

theorem effFact_mem_cone {R : Plane × ℝ} (hR : R ∈ dirCone) (h : 0 < R.2) : effFact R ∈ cone := by
  refine ⟨le_rfl, zero_le_one, ?_⟩
  show ‖R.2⁻¹ • R.1‖ ≤ 1 - 0
  rw [norm_smul, norm_inv, Real.norm_of_nonneg h.le, sub_zero, inv_mul_le_iff₀ h, mul_one]
  exact hR

theorem halfDual_zero : halfDual 0 = univ := by
  ext p; simp [halfDual, pair]

/-- **One voice per version.** With non-negative contents on facts of the cone, what a version
admits is either everything or the half-space of one effective fact on the cone's base. However
many facts there are, a version cuts the outside with one plane through A. -/
theorem contentDual_one_wall {q : ι → Point} {w : ι → ℝ} (hq : ∀ i, q i ∈ cone)
    (hw : ∀ i, 0 ≤ w i) :
    contentDual q w = univ ∨
      ∃ e ∈ cone, e.2 = 0 ∧ contentDual q w = factDual {e} := by
  have hR := resultant_mem_dirCone hq hw
  rcases (le_trans (norm_nonneg _) hR).lt_or_eq with hpos | hzero
  · exact Or.inr ⟨_, effFact_mem_cone hR hpos, rfl, halfDual_eq_factDual_effFact hpos⟩
  · left
    have h1 : (resultant q w).1 = 0 := by
      have : ‖(resultant q w).1‖ ≤ 0 := hzero ▸ hR
      exact norm_le_zero_iff.mp this
    have : resultant q w = 0 := Prod.ext h1 hzero.symm
    unfold contentDual; rw [this, halfDual_zero]

/-- The effective fact is the facts' weighted projection from A onto the base. -/
theorem effFact_resultant (q : ι → Point) (w : ι → ℝ) :
    effFact (resultant q w) =
      ((∑ i, w i * (1 - (q i).2))⁻¹ • ∑ i, w i • (q i).1, 0) := by
  simp [effFact, resultant, Prod.fst_sum, Prod.snd_sum, fromA]

/-- **A negative content can exclude part of the cone, its interior included.** On the fixed places
`q2`, contents `2` on the fact at direction π and `−1` on the fact at direction 0 exclude the place
of the cone at height 0, half a unit from the axis in direction 0 (strictly inside the cone). -/
theorem negative_weight_excludes_cone :
    ((1 / 2 : ℝ) • dirVec 0, (0 : ℝ)) ∈ cone ∧
      ‖((1 / 2 : ℝ) • dirVec 0, (0 : ℝ)).1‖ < 1 - ((1 / 2 : ℝ) • dirVec 0, (0 : ℝ)).2 ∧
      ((1 / 2 : ℝ) • dirVec 0, (0 : ℝ)) ∉ contentDual q2 (wAB 2 (-1)) ∧
      resultant q2 (wAB 2 (-1)) ∉ dirCone := by
  have hn : ‖(1 / 2 : ℝ) • dirVec 0‖ = 1 / 2 := by
    rw [norm_smul, norm_dirVec]; norm_num
  have hc : ((1 / 2 : ℝ) • dirVec 0, (0 : ℝ)) ∈ cone :=
    ⟨le_rfl, zero_le_one, by show ‖(1 / 2 : ℝ) • dirVec 0‖ ≤ 1 - 0; rw [hn]; norm_num⟩
  have hx : ((1 / 2 : ℝ) • dirVec 0, (0 : ℝ)) ∉ contentDual q2 (wAB 2 (-1)) := by
    intro h
    change 0 ≤ field q2 (wAB 2 (-1)) _ at h
    rw [field_q2] at h
    simp only [pair, fromA, qOpp, qMir, real_inner_smul_left, real_inner_smul_right] at h
    rw [real_inner_comm, inner_dirVec_zero_pi, inner_dirVec_self] at h
    norm_num at h
  refine ⟨hc, ?_, hx, ?_⟩
  · show ‖(1 / 2 : ℝ) • dirVec 0‖ < 1 - 0; rw [hn]; norm_num
  · rw [← exists_cone_excluded_iff]; exact ⟨_, hc, hx⟩

/-! ## 4. Edges: where a version's boundary meets the cone -/

/-- **The field's margin on the cone.** -/
theorem field_margin (R : Plane × ℝ) {p : Point} (hp : p ∈ cone) :
    (R.2 - ‖R.1‖) * (1 - p.2) ≤ pair R (fromA p) := by
  obtain ⟨_, _, hpx⟩ := hp
  show (R.2 - ‖R.1‖) * (1 - p.2) ≤ inner ℝ R.1 p.1 + R.2 * (1 - p.2)
  have h1 := neg_abs_le (inner ℝ R.1 p.1)
  have h2 := abs_real_inner_le_norm R.1 p.1
  have h3 : ‖R.1‖ * ‖p.1‖ ≤ ‖R.1‖ * (1 - p.2) := mul_le_mul_of_nonneg_left hpx (norm_nonneg _)
  nlinarith

/-- **The edges never meet iff the resultant is strictly inside the cone of directions** ("edges"
read, by the agent, as the version's boundary plane against the cone). The
version's field is strictly positive on every place of the cone below A exactly when
`‖R.1‖ < R.2`. (Analogue of `InsideToOutside.edges_never_meet_iff`, for a whole version.) -/
theorem edges_never_meet_resultant_iff (R : Plane × ℝ) :
    (∀ p ∈ cone, p.2 < 1 → 0 < pair R (fromA p)) ↔ ‖R.1‖ < R.2 := by
  constructor
  · intro H
    by_contra hn
    push Not at hn
    by_cases h0 : R.1 = 0
    · have := H _ baseCentre_mem_cone (by norm_num)
      rw [pair_baseCentre] at this
      rw [h0, norm_zero] at hn; linarith
    · have := H _ (negBase_mem_cone h0) (by norm_num [negBase])
      rw [pair_negBase R h0] at this
      linarith
  · intro hs p hp hp1
    have := field_margin R hp
    have : 0 < (R.2 - ‖R.1‖) * (1 - p.2) := mul_pos (by linarith) (by linarith)
    linarith

/-- **Clearance.** Where a version does not admit strictly (field `≤ 0`, the boundary included),
the place's departure from the surface times `‖R.1‖` is at least the margin
`(R.2 − ‖R.1‖)(1 − height)`: for `R` strictly inside, the boundary stays clear of the surface at
every height below A and closes onto it only at A. -/
theorem boundary_clearance (R : Plane × ℝ) {p : Point} (h : pair R (fromA p) ≤ 0) :
    (R.2 - ‖R.1‖) * (1 - p.2) ≤ ‖R.1‖ * (‖p.1‖ - (1 - p.2)) := by
  have h1 := neg_abs_le (inner ℝ R.1 p.1)
  have h2 := abs_real_inner_le_norm R.1 p.1
  change inner ℝ R.1 p.1 + R.2 * (1 - p.2) ≤ 0 at h
  nlinarith

/-- **One interior fact with positive content is enough.** Facts of the cone, non-negative
contents, one fact strictly inside with positive content: the resultant is strictly inside. -/
theorem resultant_strict {q : ι → Point} {w : ι → ℝ} (hq : ∀ i, q i ∈ cone) (hw : ∀ i, 0 ≤ w i)
    {i₀ : ι} (hpos : 0 < w i₀) (hs : ‖(q i₀).1‖ < 1 - (q i₀).2) :
    ‖(resultant q w).1‖ < (resultant q w).2 := by
  have e1 : (resultant q w).1 = ∑ i, w i • (q i).1 := by
    simp [resultant, Prod.fst_sum, fromA]
  have e2 : (resultant q w).2 = ∑ i, w i * (1 - (q i).2) := by
    simp [resultant, Prod.snd_sum, fromA]
  rw [e1, e2]
  calc ‖∑ i, w i • (q i).1‖ ≤ ∑ i, ‖w i • (q i).1‖ := norm_sum_le _ _
    _ = ∑ i, w i * ‖(q i).1‖ :=
        Finset.sum_congr rfl fun i _ => by rw [norm_smul, Real.norm_of_nonneg (hw i)]
    _ < ∑ i, w i * (1 - (q i).2) :=
        Finset.sum_lt_sum (fun i _ => mul_le_mul_of_nonneg_left (hq i).2.2 (hw i))
          ⟨i₀, Finset.mem_univ _, mul_lt_mul_of_pos_left hs hpos⟩

/-- ADDED candidate encoding, adopts nothing. Two facts at fixed places: `true` at `qOpp`
(strictly inside), `false` on the surface at half height on the side opposite direction 0. -/
def qS : Bool → Point := fun b => if b then qOpp else oppSurface 0 (1 / 2)

/-- **A surface fact with an interior partner no longer touches the surface.** Under the
place-only link the surface fact's edge meets the cone below A (`edges_never_meet_iff` fails
for it); under the content link, any strictly positive contents on the pair keep the version's
edge strictly off the cone below A. -/
theorem surface_fact_absorbed :
    ¬ (∀ p ∈ cone, p.2 < 1 → 0 < pair (fromA (oppSurface 0 (1 / 2))) (fromA p)) ∧
      ∀ w : Bool → ℝ, (∀ i, 0 < w i) → ∀ p ∈ cone, p.2 < 1 → 0 < field qS w p := by
  have hsurf : oppSurface 0 (1 / 2) ∈ cone := oppSurface_mem_cone 0 (by norm_num) (by norm_num)
  refine ⟨fun H => ?_, fun w hw p hp hp1 => ?_⟩
  · have := (edges_never_meet_iff hsurf).1 H
    change ‖(-(1 - 1 / 2 : ℝ)) • dirVec 0‖ < 1 - 1 / 2 at this
    rw [norm_smul, norm_dirVec] at this
    norm_num at this
  · have hq : ∀ i, qS i ∈ cone := by
      intro i; cases i
      · exact hsurf
      · exact qOpp_mem_cone
    have := resultant_strict hq (fun i => (hw i).le) (i₀ := true) (hw true) qOpp_strict
    exact (edges_never_meet_resultant_iff _).2 this p hp hp1

/-! ## 5. Motion: a step that reads the version's field -/

/-- ADDED candidate encoding, adopts nothing. **Content step**: a cell the version admits rests;
a cell it excludes slides toward the cone at rate `r` (`SlideLaw.slideBy`). The step reads the
version only through its resultant `R`. -/
def contentStep (R : Plane × ℝ) (r : ℝ) (P : Place) : Place := by
  classical
  exact if toPoint P ∈ halfDual R then P else slideBy r P

theorem contentStep_of_mem {R : Plane × ℝ} {r : ℝ} {P : Place} (h : toPoint P ∈ halfDual R) :
    contentStep R r P = P := by
  unfold contentStep; simp [h]

theorem contentStep_of_not {R : Plane × ℝ} {r : ℝ} {P : Place} (h : toPoint P ∉ halfDual R) :
    contentStep R r P = slideBy r P := by
  unfold contentStep; simp [h]

theorem contentStep_height (R : Plane × ℝ) (r : ℝ) (P : Place) :
    (contentStep R r P).height = P.height := by
  by_cases h : toPoint P ∈ halfDual R
  · rw [contentStep_of_mem h]
  · rw [contentStep_of_not h, slideBy_height]

/-- The content step keeps a cell inside the cylinder. -/
theorem contentStep_inWall (R : Plane × ℝ) (r : ℝ) {P : Place} (hP : InWall P) :
    InWall (contentStep R r P) := by
  by_cases h : toPoint P ∈ halfDual R
  · rw [contentStep_of_mem h]; exact hP
  · rw [contentStep_of_not h]; exact slideBy_inWall r hP

/-- **The content step never lowers the field** (for `R.2 ≥ 0`, which holds for non-negative
contents on facts of the cone): an excluded cell lies on the side away from `R.1`, and moving it
toward the axis raises its field. -/
theorem field_contentStep_ge {R : Plane × ℝ} (hR : 0 ≤ R.2) (r : ℝ) {P : Place}
    (hP : P.Outside) :
    pair R (fromA (toPoint P)) ≤ pair R (fromA (toPoint (contentStep R r P))) := by
  by_cases h : toPoint P ∈ halfDual R
  · rw [contentStep_of_mem h]
  · rw [contentStep_of_not h]
    have hlt : pair R (fromA (toPoint P)) < 0 := not_le.mp h
    simp only [pair_fromA_toPoint, slideBy_height, slideBy_direction] at hlt ⊢
    have ha := slideBy_axisDist_le r hP
    have ha0 := P.dist_nonneg
    have hh := P.height_mem.2
    have hB : 0 ≤ R.2 * (1 - P.height) := mul_nonneg hR (by linarith)
    set k := inner ℝ R.1 (dirVec P.direction)
    have hk : k < 0 := by
      by_contra hk
      push Not at hk
      nlinarith [mul_nonneg ha0 hk]
    nlinarith [mul_le_mul_of_nonpos_right ha hk.le]

theorem departure_contentStep_le (R : Plane × ℝ) {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) {P : Place}
    (hP : P.Outside) : (contentStep R r P).departure ≤ P.departure := by
  by_cases h : toPoint P ∈ halfDual R
  · rw [contentStep_of_mem h]
  · rw [contentStep_of_not h, slideBy_departure hr]
    have := P.departure_nonneg hP
    nlinarith [hr.1]

/-- **Moving along the ray toward A only scales the field** (`t > 0`), so it never changes
admission: an excluded cell moved toward A has its field raised toward zero, never to zero. This
is why the step above slides instead. The move keeps the cylinder (`mvToward_inWall_iff`). -/
theorem field_mvToward (R : Plane × ℝ) (P : Place) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    pair R (fromA (toPoint (mvToward P t ht))) = t * pair R (fromA (toPoint P)) := by
  rw [toPoint_mvToward, fromA_towardA, pair_smul_right]

/-- ADDED candidate encoding, adopts nothing. The run of content steps from `P`. -/
def contentRun (R : Plane × ℝ) (r : ℝ) (P : Place) (n : ℕ) : Place := (contentStep R r)^[n] P

theorem contentRun_zero (R : Plane × ℝ) (r : ℝ) (P : Place) : contentRun R r P 0 = P := rfl

theorem contentRun_succ (R : Plane × ℝ) (r : ℝ) (P : Place) (n : ℕ) :
    contentRun R r P (n + 1) = contentStep R r (contentRun R r P n) :=
  Function.iterate_succ_apply' _ _ _

theorem contentRun_inWall {R : Plane × ℝ} {r : ℝ} {P : Place} (hP : InWall P) (n : ℕ) :
    InWall (contentRun R r P n) := by
  induction n with
  | zero => exact hP
  | succ n ih => rw [contentRun_succ]; exact contentStep_inWall R r ih

theorem contentRun_height (R : Plane × ℝ) (r : ℝ) (P : Place) (n : ℕ) :
    (contentRun R r P n).height = P.height := by
  induction n with
  | zero => rfl
  | succ n ih => rw [contentRun_succ, contentStep_height, ih]

/-- Along a run of content steps the field never decreases. -/
theorem field_contentRun_mono {R : Plane × ℝ} (hR : 0 ≤ R.2) (r : ℝ) {P : Place} (hP : InWall P) :
    Monotone fun n => pair R (fromA (toPoint (contentRun R r P n))) :=
  monotone_nat_of_le_succ fun n => by
    show pair R (fromA (toPoint (contentRun R r P n))) ≤
      pair R (fromA (toPoint (contentRun R r P (n + 1))))
    rw [contentRun_succ]
    exact field_contentStep_ge hR r (contentRun_inWall hP n).1.1

/-- Once admitted, a cell rests for good. -/
theorem contentRun_rest {R : Plane × ℝ} {r : ℝ} {P : Place} {N : ℕ}
    (h : toPoint (contentRun R r P N) ∈ halfDual R) (n : ℕ) (hn : N ≤ n) :
    contentRun R r P n = contentRun R r P N := by
  induction n, hn using Nat.le_induction with
  | base => rfl
  | succ n _ ih => rw [contentRun_succ, ih, contentStep_of_mem h]

/-- A place is admitted when its departure is small against the margin. -/
theorem mem_halfDual_of_departure {R : Plane × ℝ} {Q : Place}
    (h : ‖R.1‖ * Q.departure < (R.2 - ‖R.1‖) * (1 - Q.height)) : toPoint Q ∈ halfDual R := by
  by_contra hn
  have hle : pair R (fromA (toPoint Q)) ≤ 0 := (not_le.mp hn).le
  have := boundary_clearance R hle
  rw [toPoint_axisDist] at this
  change (R.2 - ‖R.1‖) * (1 - Q.height) ≤ ‖R.1‖ * (Q.axisDist - (1 - Q.height)) at this
  have e : Q.departure = Q.axisDist - (1 - Q.height) := rfl
  rw [← e] at this
  linarith

/-- **A cell following its version's field is admitted after finitely many steps, and then
rests.** For `R` strictly inside the cone of directions and a rate in `(0, 1]`. -/
theorem contentRun_eventually_admitted {R : Plane × ℝ} (hR : ‖R.1‖ < R.2) {r : ℝ}
    (hr : r ∈ Ioc (0 : ℝ) 1) {P : Place} (hP : InWall P) :
    ∃ N, ∀ n, N ≤ n → toPoint (contentRun R r P n) ∈ halfDual R := by
  have hr' : r ∈ Icc (0 : ℝ) 1 := ⟨hr.1.le, hr.2⟩
  have claim : ∀ n, toPoint (contentRun R r P n) ∈ halfDual R ∨
      (contentRun R r P n).departure ≤ (1 - r) ^ n * P.departure := by
    intro n
    induction n with
    | zero => right; simp [contentRun_zero]
    | succ n ih =>
      rcases ih with h | h
      · left; rw [contentRun_succ, contentStep_of_mem h]; exact h
      · by_cases hm : toPoint (contentRun R r P n) ∈ halfDual R
        · left; rw [contentRun_succ, contentStep_of_mem hm]; exact hm
        · right
          rw [contentRun_succ, contentStep_of_not hm, slideBy_departure hr', pow_succ]
          have h1 : 0 ≤ 1 - r := by linarith [hr.2]
          nlinarith [mul_le_mul_of_nonneg_left h h1]
  have hm : 0 < (R.2 - ‖R.1‖) * (1 - P.height) :=
    mul_pos (by linarith) (by linarith [hP.1.2])
  have ht : Tendsto (fun n : ℕ => ‖R.1‖ * ((1 - r) ^ n * P.departure)) atTop (𝓝 0) := by
    have := (tendsto_pow_atTop_nhds_zero_of_lt_one (by linarith [hr.2] : (0 : ℝ) ≤ 1 - r)
      (by linarith [hr.1] : 1 - r < 1)).mul_const P.departure
    simpa using this.const_mul ‖R.1‖
  obtain ⟨N, hN⟩ := eventually_atTop.mp (ht.eventually (gt_mem_nhds hm))
  have hadm : toPoint (contentRun R r P N) ∈ halfDual R := by
    rcases claim N with h | h
    · exact h
    · apply mem_halfDual_of_departure
      rw [contentRun_height]
      have := hN N le_rfl
      nlinarith [mul_le_mul_of_nonneg_left h (norm_nonneg R.1)]
  exact ⟨N, fun n hn => by rw [contentRun_rest hadm n hn]; exact hadm⟩

/-- ADDED candidate encoding, adopts nothing. Two cells, both at `basePlace 0` (half height, axis
distance 3/4, direction 0), present at every moment. -/
def sameCells : Cells Bool ℕ where
  place := fun _ _ => basePlace 0
  present := fun _ => Set.univ
  outside := fun _ _ => basePlace_outside 0
  height_lt_one := fun _ _ => by show (1 / 2 : ℝ) < 1; norm_num

/-- ADDED candidate encoding, adopts nothing. `twoCellsSF id` carried to `sameCells`: cell
`false` holds version 0 for good, cell `true` holds the current version. -/
def sameSF : StaleFactspace sameCells ℕ := (twoCellsSF id).transport sameCells

/-- ADDED candidate encoding, adopts nothing. Cell `l` at moment `n` takes one content step by
the version it holds (places `q` fixed, contents `weights`). -/
def stepHeld {Label V : Type*} {C : Cells Label ℕ} (S : StaleFactspace C V) (q : ι → Point)
    (weights : V → ι → ℝ) (r : ℝ) (l : Label) (n : ℕ) : Place :=
  contentStep (resultant q (weights (S.version (S.held l n)))) r (C.place l n)

/-- **Two cells at one place, holding different versions, move differently.** At moment 1 the
two cells of `sameCells` sit at the same place inside the cylinder; the stale one (version 0,
contents `(1, 12)`) rests, the up-to-date one (version 1, contents `(12, 1)`) moves, at every
rate in `(0, 1]`. Same fact places throughout. -/
theorem same_place_versions_move_differently {r : ℝ} (hr : r ∈ Ioc (0 : ℝ) 1) :
    sameCells.place false 1 = sameCells.place true 1 ∧
      sameSF.held false 1 < sameSF.held true 1 ∧ sameSF.held true 1 = sameSF.cur 1 ∧
      InWall (sameCells.place false 1) ∧
      stepHeld sameSF q2 wVer r false 1 = basePlace 0 ∧
      stepHeld sameSF q2 wVer r true 1 ≠ basePlace 0 := by
  have e0 : stepHeld sameSF q2 wVer r false 1 = contentStep (resultant q2 (wAB 1 12)) r
      (basePlace 0) := rfl
  have e1 : stepHeld sameSF q2 wVer r true 1 = contentStep (resultant q2 (wAB 12 1)) r
      (basePlace 0) := rfl
  refine ⟨rfl, by decide, rfl, basePlace_inWall 0, ?_, ?_⟩
  · rw [e0]
    apply contentStep_of_mem
    show 0 ≤ field q2 (wAB 1 12) _
    rw [field_q2_dir0]; norm_num
  · rw [e1, contentStep_of_not]
    · intro he
      have hd := congrArg Place.departure he
      rw [slideBy_departure ⟨hr.1.le, hr.2⟩, basePlace_departure] at hd
      linarith [hr.1]
    · show ¬ 0 ≤ field q2 (wAB 12 1) _
      rw [field_q2_dir0]; norm_num

/-- **They do not end at the same place.** Running content steps from `basePlace 0`: under the old
contents `(1, 12)` the cell stays at departure 1/4 for good; under the current contents `(12, 1)`
it is at departure at most `(1 − r)/4 < 1/4` from step 1 on. That the current cell comes to rest
is `current_cell_comes_to_rest`. -/
theorem stale_and_current_rest_apart {r : ℝ} (hr : r ∈ Ioc (0 : ℝ) 1) (n : ℕ) (hn : 1 ≤ n) :
    contentRun (resultant q2 (wAB 1 12)) r (basePlace 0) n = basePlace 0 ∧
      (contentRun (resultant q2 (wAB 12 1)) r (basePlace 0) n).departure ≤ (1 - r) / 4 ∧
      (1 - r) / 4 < (basePlace 0).departure := by
  have hr' : r ∈ Icc (0 : ℝ) 1 := ⟨hr.1.le, hr.2⟩
  have hadm : toPoint (contentRun (resultant q2 (wAB 1 12)) r (basePlace 0) 0) ∈
      halfDual (resultant q2 (wAB 1 12)) := by
    show 0 ≤ field q2 (wAB 1 12) _
    rw [contentRun_zero, field_q2_dir0]; norm_num
  refine ⟨contentRun_rest hadm n (Nat.zero_le n), ?_, ?_⟩
  · have hanti : Antitone fun m =>
        (contentRun (resultant q2 (wAB 12 1)) r (basePlace 0) m).departure :=
      antitone_nat_of_succ_le fun m => by
        show (contentRun (resultant q2 (wAB 12 1)) r (basePlace 0) (m + 1)).departure ≤
          (contentRun (resultant q2 (wAB 12 1)) r (basePlace 0) m).departure
        rw [contentRun_succ]
        exact departure_contentStep_le _ hr' (contentRun_inWall (basePlace_inWall 0) m).1.1
    have h1 : (contentRun (resultant q2 (wAB 12 1)) r (basePlace 0) 1).departure = (1 - r) / 4 := by
      rw [contentRun_succ, contentRun_zero, contentStep_of_not, slideBy_departure hr',
        basePlace_departure]
      · ring
      · show ¬ 0 ≤ field q2 (wAB 12 1) _
        rw [field_q2_dir0]; norm_num
    rw [← h1]; exact hanti hn
  · rw [basePlace_departure]; linarith [hr.1]

/-- **The current cell also comes to rest.** Under the current contents `(12, 1)` the resultant
is strictly inside the cone of directions, so the run from `basePlace 0` is admitted from some
step on and stays put. Where it stops depends on the rate `r` (at `r = 1`, on the surface after
one step), not on the version's wall alone. -/
theorem current_cell_comes_to_rest {r : ℝ} (hr : r ∈ Ioc (0 : ℝ) 1) :
    ∃ N, ∀ n, N ≤ n → contentRun (resultant q2 (wAB 12 1)) r (basePlace 0) n =
      contentRun (resultant q2 (wAB 12 1)) r (basePlace 0) N := by
  have hR : ‖(resultant q2 (wAB 12 1)).1‖ < (resultant q2 (wAB 12 1)).2 :=
    resultant_strict (fun i => (q2_strict i).1) (fun i => by cases i <;> norm_num [wAB])
      (i₀ := true) (by norm_num [wAB]) (q2_strict true).2
  obtain ⟨N, hN⟩ := contentRun_eventually_admitted hR hr (basePlace_inWall 0)
  exact ⟨N, fun n hn => contentRun_rest (hN N le_rfl) n hn⟩

/-! ## 6. Content changes are not used up by anything in this encoding

The contrast with `FactSaturation` sets a chosen alternation of contents against a monotone
accumulation of places. A place-only link whose facts are withdrawn and re-added would not
saturate either. -/

/-- ADDED candidate encoding, adopts nothing. What a version admits inside the cylinder. -/
def contentAdmitted (q : ι → Point) (w : ι → ℝ) : Set Point := cylinder ∩ contentDual q w

/-- ADDED candidate encoding, adopts nothing. Contents alternating event by event on the fixed
places `q2`: `(1, 12)` at even events, `(12, 1)` at odd ones. -/
def wAlt (n : ℕ) : Bool → ℝ := if Even n then wAB 1 12 else wAB 12 1

/-- ADDED candidate encoding, adopts nothing. What event `n` changes in the admitted region
(gained or lost). -/
def changedAlt (n : ℕ) : Set Point :=
  symmDiff (contentAdmitted q2 (wAlt n)) (contentAdmitted q2 (wAlt (n + 1)))

theorem changedAlt_eq (n : ℕ) : changedAlt n = changedAlt 0 := by
  unfold changedAlt wAlt
  have e0 : Even (0 : ℕ) := ⟨0, rfl⟩
  have e1 : ¬ Even (0 + 1 : ℕ) := by simp
  rcases Nat.even_or_odd n with h | h
  · have h1 : ¬ Even (n + 1) := Nat.not_even_iff_odd.2 (Even.add_one h)
    simp only [h, h1, e0, e1, ↓reduceIte]
  · have h1 : Even (n + 1) := Odd.add_one h
    have h0 : ¬ Even n := Nat.not_even_iff_odd.2 h
    simp only [h0, h1, e0, e1, ↓reduceIte]
    exact symmDiff_comm _ _

/-- Every version of the alternating sequence admits the whole cone (contents are positive). -/
theorem cone_subset_contentAdmitted_alt (n : ℕ) : cone ⊆ contentAdmitted q2 (wAlt n) := by
  intro p hp
  refine ⟨⟨hp.1, hp.2.1, hp.2.2.trans (by linarith [hp.1])⟩, ?_⟩
  refine cone_subset_contentDual (fun i => (q2_strict i).1) (fun i => ?_) hp
  unfold wAlt; split_ifs <;> cases i <;> norm_num [wAB]

/-- The change at event 0 has positive volume. -/
theorem volume_changedAlt_pos : 0 < volume (changedAlt 0) := by
  let U : Set Point := {p | ‖p.1‖ < 1} ∩ ({p | 0 < p.2} ∩ ({p | p.2 < 1} ∩
    ({p | 0 < field q2 (wAB 1 12) p} ∩ {p | field q2 (wAB 12 1) p < 0})))
  have hc1 := continuous_pair_fromA (resultant q2 (wAB 1 12))
  have hc2 := continuous_pair_fromA (resultant q2 (wAB 12 1))
  have hU : IsOpen U :=
    (isOpen_lt (continuous_norm.comp continuous_fst) continuous_const).inter
      ((isOpen_lt continuous_const continuous_snd).inter
      ((isOpen_lt continuous_snd continuous_const).inter
      ((isOpen_lt continuous_const hc1).inter (isOpen_lt hc2 continuous_const))))
  have hUne : U.Nonempty := by
    refine ⟨toPoint (basePlace 0), ?_, ?_, ?_, ?_, ?_⟩
    · show ‖(toPoint (basePlace 0)).1‖ < 1
      rw [toPoint_axisDist]; show (3 / 4 : ℝ) < 1; norm_num
    · show (0 : ℝ) < 1 / 2; norm_num
    · show (1 / 2 : ℝ) < 1; norm_num
    · show 0 < field q2 (wAB 1 12) _; rw [field_q2_dir0]; norm_num
    · show field q2 (wAB 12 1) _ < 0; rw [field_q2_dir0]; norm_num
  have hsub : U ⊆ changedAlt 0 := by
    rintro p ⟨hp1, hp0, hpz, hA, hB⟩
    change ‖p.1‖ < 1 at hp1
    change 0 < p.2 at hp0
    change p.2 < 1 at hpz
    change 0 < field q2 (wAB 1 12) p at hA
    change field q2 (wAB 12 1) p < 0 at hB
    have w0 : wAlt 0 = wAB 1 12 := by simp [wAlt]
    have w1 : wAlt (0 + 1) = wAB 12 1 := by simp [wAlt]
    unfold changedAlt
    rw [Set.mem_symmDiff, w0, w1]
    left
    refine ⟨⟨⟨hp0.le, hpz.le, hp1.le⟩, hA.le⟩, ?_⟩
    rintro ⟨-, h⟩
    exact absurd h (not_le.mpr hB)
  exact (hU.measure_pos volume hUne).trans_le (measure_mono hsub)

/-- **The same positive change at every event.** -/
theorem volume_changedAlt (n : ℕ) : volume (changedAlt n) = volume (changedAlt 0) := by
  rw [changedAlt_eq]

/-- **Under the alternation, the per-event change does not tend to zero** (contrast
`FactSaturation.tendsto_excluded`, where places only accumulate; the alternation is chosen, and a
place-only link with facts withdrawn and re-added would not tend to zero either). -/
theorem not_tendsto_changedAlt :
    ¬ Tendsto (fun n => volume (changedAlt n)) atTop (𝓝 0) := by
  intro h
  simp_rw [volume_changedAlt] at h
  exact volume_changedAlt_pos.ne' (tendsto_const_nhds_iff.1 h)

/-- The per-event changes add up to infinity (contrast `FactSaturation.tsum_excluded_le`, bounded
by `2π/3`). -/
theorem tsum_changedAlt : ∑' n, volume (changedAlt n) = ⊤ := by
  simp_rw [volume_changedAlt]
  exact ENNReal.tsum_const_eq_top_of_ne_zero volume_changedAlt_pos.ne'

end

end ObeliskV1.ContentLink
