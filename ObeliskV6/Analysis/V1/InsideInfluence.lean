import ObeliskV6.Analysis.V1.CylinderModel

/-! **Carried into v6** from obelisk v1 (GitHub `obelisk-theory`), `theory/proofs/lean/Obelisk/InsideInfluence.lean` at main `3a067ad6` (contained in obelisk-theory main `6eb1683`); Lean 4.34. Namespace `Obelisk` is renamed `ObeliskV1`; imports point here. Proofs unchanged except local fixes for Lean 4.36 and the Physlib Mathlib. Quotations of the owner inside comments are replaced by a marker; the words stay in the source repository. v1 has its own geometry; nothing here is stated on the primitives of `Obelisk/Primitives.lean`. Record labels (W-, TC-, R-, S-) are v1's. -/


/-!
# The inside acting on the outside: a latent gradient whose edges never meet

**Note 2026-11-11 (agent-written, seal, MUST-DO item 17, tracker #132).** Will, 2026-11-10: [the owner's words; kept in the source repository] (W-090; `theory/changes/TC-035-a-cell-is-a-fixed-place.md`). It withdraws
his answers of 2026-10-22 that a cell's direction and height may change between moments and that a
turned cell is the same cell (W-024 to W-026); W-093 confirms it. Its law (`FollowsProjects`,
`GradStep`, the slide read as a gradient step) moves each cell's place down a potential between
moments; the potentials themselves (`pot`, `hPot`) are functions of a place and move nothing. So
these results describe cells that move, a basis W-090 withdrew. They stand as mathematics under that
assumption, not as theory; whether any of them can be re-read as a change in what fixed places carry
is not decided here (see `FixedCells`). This note changes no statement, definition or proof.

**Note, 2026-11-11 (agent-written; Claude Code session 62d1a55c; TC-037, W-092; tracker #135).** The
cylinder is no longer part of the model. Will, replacing W-088: [the owner's words; kept in the source repository]
(W-092; `theory/changes/TC-037-no-cylinder.md`). Where text below calls the cylinder his ruling, an
invariant or the model, it records the status of 2026-11-10 and is kept as history. Confinement to
the cylinder (`CylinderModel.ModelCells`, `InWall`) is an assumption of the results that use it, not
a rule of the model. The results stand as mathematics under that assumption. For a point on or
outside the cone, both arms of an agent's encoding of his statement of the right-angle law (the
predicate `RightAngleLaw.Law`, an ADDED candidate encoding; his statement is a statement, not a
ruling: ledger `dec-20261110-no-cylinder-only-right-angle-law`) reach the cone exactly when the
point is in `cylinder` (`RightAngleLaw.law_iff_cylinder`). A separate matter, not about the cylinder
bound: whether a cast from expressionspace onto the cone may land on "nothing" stays unruled. Will,
typed in another session and relayed verbatim (a ledger row, not an approval): [the owner's words; kept in the source repository] (ledger
`dec-20261110-cast-landing-on-nothing-not-ruled`). [Note 2026-11-11 (agent-written, review of TC-037
#135): this quotation was moved here from beside the cylinder bound, which it is not about, and the
right-angle result is attributed to an agent's encoding of his statement, not to his statement.]
This note changes no statement, definition, field, name, import or proof.

Session 62d1a55c, 2026-11-10, no tracker issue (the brief says so). Brief:
`records/runs/20261110-thread-into-lean/brief.md`. Results: `inside-RESULTS.md` in that folder.
Outside the build root (`Obelisk.lean` does not import it): build it with
`lake build ObeliskV1.InsideInfluence`; axioms in `check/InsideInfluenceAxioms.lean`.

## What is Will's (verbatim; none of it is a ruling on this module)

From the 2026-11-08/09 thread (`research/handoffs/gemini-thread-20261109/TRANSCRIPT.md`; ledger
`dec-20261108-09-gemini-thread-his-statements`):

* T5 (line 408): [the owner's words; kept in the source repository]
* T6 (line 478): [the owner's words; kept in the source repository]
* T7 (line 535): new facts [the owner's words; kept in the source repository]
* T8: [the owner's words; kept in the source repository]

On 2026-11-10 (ledger `dec-20261110-gradients-cone-is-project`, an idea, not a ruling): [the owner's words; kept in the source repository].

The cylinder is his ruling (`dec-20261110-cylinder-is-invariant`): [the owner's words; kept in the source repository] Everything here is stated on
`Place`, `Cells` and `Point`, and the in-model results on `CylinderModel.ModelCells`.

The phrase [the owner's words; kept in the source repository] and the charge, dipole and flux constructions in that thread are the
other party's, not his; none is used here.

## What is the agent's

Everything below the quotations: the three potentials, the reading of [the owner's words; kept in the source repository] as a
potential whose gradient step the slide is, the reading of [the owner's words; kept in the source repository],
the reading of [the owner's words; kept in the source repository], the abstract
law `FollowsProjects`, the witnesses and every theorem. **Every definition is an ADDED candidate
encoding and adopts nothing.** No tent, drawing or drawn volume appears (W-085 to W-087). L3, V,
the State Law and H1 are not mentioned and not redefined. Activation (L2) is not mentioned.

**Agent's reading of [the owner's words; kept in the source repository] may mean [the owner's words; kept in the source repository]. This module proves
the mathematical reading for the slide; whether that is what he meant is his to say. The linear
reading cannot by itself support [the owner's words; kept in the source repository]: an exactly linear scaling has no
higher-order term by construction, and nothing here measures how large the influence is.

**Agent's reading of [the owner's words; kept in the source repository], flagged.** Read here as: a cell's potential is
positive (it is off the surface) at every finite moment and is approached in the limit. His
sentence follows [the owner's words; kept in the source repository]; it may mean the boundary
between inside and outside space generally, not a cell against the cone's surface.

**What is assumed, not derived.** That the slide is the law is assumed (it is one candidate of
`SlideLaw`, not adopted). Given it, the never-meet and first-order results of §3 and §4 follow
directly from the definition of the step, which multiplies departure by `1 - r`; the content is the
hypothesis list (rates in `[0, 1)` for positivity, in `[ε, 1)` for approach; rate 1 lands on the
surface and is excluded).

## Results (plain words)

1. **Potentials** (§1). Three candidate potentials determined by the cone and its surface alone:
   departure `d`, cone-relative departure `d/(1-h)` and room measure `d/h` (`Candidate.pot`).
   Inside the model each is non-negative (`pot_nonneg`) and zero exactly on the cone's surface
   (`pot_eq_zero_iff`, `pot_eq_zero_iff_mem_cone`). One slide at rate `r` multiplies each by
   `1 - r` (`pot_slideBy`).
2. **The slide is a gradient step, in the horizontal plane at fixed height** (§2). In the
   horizontal plane at the cell's height, off the axis, the slide is exactly
   `x ↦ x - r • ∇(d²/2)(x)` with the true gradient (`toPoint_slideBy_gradStep`,
   `hasGradientAt_hPot`), and height is kept (`toPoint_slideBy_snd`); along the ray this is
   `slideBy_axisDist_gradStep` (`slideBy_axisDist_depStep` restates it with step `r·d`, since the
   derivative of `d` along the ray is 1; it is not a separate result). This is **not** a gradient on
   3-space or on `Place`: departure also falls as height falls, so in (horizontal, height) space the
   slide is not steepest descent. At fixed height the slide attains the steepest horizontal descent
   (`slide_steepest`: no horizontal move of the same length lowers departure more), and it is the
   only move that does (`slide_steepest_unique`); that unique move points straight at the axis, so
   it keeps the direction.
3. **Edges never meet** (§3). Along any slide run with rates in `[0, 1)`, each potential of a
   model cell off the surface is positive at every moment (`slide_pot_pos`), and with rates in
   `[ε, 1)` it also tends to 0 (`slide_never_meets`). For any finite set of model cells: every one
   stays off the surface, the least potential is positive at every moment and the greatest tends
   to 0 (`slide_finset_never_meet`). These follow from the definition of the slide step.
4. **First order (mathematical reading only) and no interaction** (§4). The change of each
   potential in one step is `-r` times the potential (`pot_change`), a linear function of departure
   alone (`departure_change_linear`). The configuration's departures move by a diagonal linear map
   (`stepMap`, `slide_departures_step`, `stepMap_diag`), and one cell's whole trajectory is fixed by
   its own start and rates, whatever other cells are present (`slide_noninteraction`). These are
   properties of the encoding (the slide has no coupling term), not evidence about how the inside
   influences the outside.
5. **Versions** (§5). With the fixed cone, every version gives the same potential (`coneProject`)
   and the cone-target law of `VersionCandidates` is the slide for every version record
   (`coneRule_is_slide`, citing `followsTarget_coneRule_iff`). For **any** assignment of potentials
   to versions and the abstract law `FollowsProjects` (each step lowers the held version's potential
   by the fraction `rate`): a never-persuaded cell stays off its version's zero set and approaches
   it (`projects_stale`). **Sufficient condition:** if all versions vanish on one common set, every
   cell stays off it through any number of version changes (`projects_off_common_zero`), in
   particular off the cone's surface when every version vanishes exactly there
   (`projects_off_surface`; that every version vanishes exactly on the surface rests on the agent's
   reading of T7, which is about where facts are stored, not about outer cells' potentials).
   **Without it, a step can meet:** `meets_of_pos_on_surface` is a one-step arithmetic lemma (for
   any potential and places `P`, `Q` with `0 < φ Q ≤ φ P`, some rate in `[0, 1)` makes `P → Q` a
   gradient-type step; it is not about cells, the surface or runs, which enter only through the
   choice of `Q`), and `beyond_meets` is one explicit instance: a potential whose zero set lies
   beyond the surface, disjoint from the open outside, and one step at rate 1/2 landing a model
   cell on the surface. No [the owner's words; kept in the source repository] is proved.
6. **Inside the cylinder** (§6). Slide runs from inside starts exist as model cells
   (`slide_model_run_exists`) and keep every present cell inside (`slide_run_inWall`); the abstract
   law alone does not (`projects_can_leave`), so the in-model statements of §5 take a model cell
   history as a hypothesis.

## What is not shown

A potential or field on all of space (only on places and the horizontal plane at a height);
anything of Gauss or divergence type (no field is given by him, and none is built); how the fact
content inside the cone determines a potential (versions' contents are never read); that the slide
is the law; an [the owner's words; kept in the source repository] for never meeting under `FollowsProjects`; what a moment is; that
the greatest potential of an infinite set tends to 0.
-/

namespace ObeliskV1.InsideInfluence

open Real ObeliskV1 ObeliskV1.Interior ObeliskV1.MoveKinds ObeliskV1.Expressionspace ObeliskV1.SlideLaw
  ObeliskV1.Factspace ObeliskV1.VersionCandidates ObeliskV1.CylinderModel ObeliskV1.DepartureMeasures
  Set Filter Topology

noncomputable section

/-! ## 1. Three potentials determined by the cone -/

/-- ADDED candidate encoding, adopts nothing. A potential: a real number per place. -/
abbrev Potential := Place → ℝ

/-- ADDED candidate encoding, adopts nothing. The three candidate potentials that the cone and its
surface determine by themselves: departure `d`, the cone-relative departure `d/(1-h)`
(`DepartureMeasures.relDepCone`) and the room measure `d/h` (`DepartureMeasures.relDepRoom`). None
is selected. As numbers they carry no meaning and impose no constraint (2026-11-10, ledger
`dec-20261110-measures-from-a-kept-no-meaning`); "potential" names only the role this candidate
encoding tests. -/
inductive Candidate
  | dep
  | rel
  | room

namespace Candidate

/-- ADDED candidate encoding, adopts nothing. The potential of each candidate. -/
def pot : Candidate → Potential
  | dep => fun P => P.departure
  | rel => relDepCone
  | room => relDepRoom

/-- Inside the model, each potential is non-negative. -/
theorem pot_nonneg (c : Candidate) {P : Place} (hP : InWall P) : 0 ≤ c.pot P := by
  cases c
  · exact hP.1.dep_nonneg
  · exact div_nonneg hP.1.dep_nonneg hP.1.depth_pos.le
  · exact relDepRoom_nonneg hP

/-- Inside the model, each potential is zero exactly where departure is zero. -/
theorem pot_eq_zero_iff (c : Candidate) {P : Place} (hP : InWall P) :
    c.pot P = 0 ↔ P.departure = 0 := by
  cases c
  · exact Iff.rfl
  · exact relDepCone_eq_zero_iff hP.1
  · rcases P.height_mem.1.lt_or_eq with hh | hh
    · exact relDepRoom_eq_zero_iff hh
    · have hd := hP.departure_eq_zero_of_height_zero hh.symm
      refine ⟨fun _ => hd, fun _ => ?_⟩
      show P.departure / P.height = 0
      rw [← hh, div_zero]

/-- **Zero exactly on the cone's surface.** Inside the model, each potential is zero exactly at
the cells whose point lies in the (closed) cone, that is on its surface. -/
theorem pot_eq_zero_iff_mem_cone (c : Candidate) {P : Place} (hP : InWall P) :
    c.pot P = 0 ↔ toPoint P ∈ cone := by
  rw [c.pot_eq_zero_iff hP, toPoint_mem_cone_iff P hP.1.1]

/-- Inside the model, each potential is positive exactly off the surface. -/
theorem pot_pos_iff (c : Candidate) {P : Place} (hP : InWall P) :
    0 < c.pot P ↔ 0 < P.departure := by
  constructor
  · intro h
    exact lt_of_le_of_ne hP.1.dep_nonneg (fun e => h.ne' ((c.pot_eq_zero_iff hP).2 e.symm))
  · intro h
    exact lt_of_le_of_ne (c.pot_nonneg hP) (fun e => h.ne' ((c.pot_eq_zero_iff hP).1 e.symm))

/-- **One slide multiplies each potential by `1 - r`** (no hypothesis on the place). -/
theorem pot_slideBy (c : Candidate) {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) (P : Place) :
    c.pot (slideBy r P) = (1 - r) * c.pot P := by
  cases c
  · exact slideBy_departure hr P
  · show (slideBy r P).departure / (1 - (slideBy r P).height) = (1 - r) * relDepCone P
    rw [slideBy_departure hr, slideBy_height, mul_div_assoc]; rfl
  · show (slideBy r P).departure / (slideBy r P).height = (1 - r) * relDepRoom P
    rw [slideBy_departure hr, slideBy_height, mul_div_assoc]; rfl

end Candidate

/-! ## 2. The slide as a gradient step -/

/-- ADDED candidate encoding, adopts nothing. Departure along the ray at height `h`, as a function
of the axis distance `a`. -/
def depAlong (h a : ℝ) : ℝ := a - coneRadius h

/-- ADDED candidate encoding, adopts nothing. The potential `d²/2` along the ray at height `h`. -/
def halfSqAlong (h a : ℝ) : ℝ := depAlong h a ^ 2 / 2

theorem departure_eq_depAlong (P : Place) : P.departure = depAlong P.height P.axisDist := rfl

theorem hasDerivAt_depAlong (h a : ℝ) : HasDerivAt (depAlong h) 1 a := by
  show HasDerivAt (fun a => a - coneRadius h) 1 a
  exact (hasDerivAt_id' a).sub_const _

theorem hasDerivAt_halfSqAlong (h a : ℝ) : HasDerivAt (halfSqAlong h) (depAlong h a) a := by
  have := ((hasDerivAt_pow 2 (depAlong h a)).div_const 2).comp a (hasDerivAt_depAlong h a)
  have e : halfSqAlong h = (fun x => x ^ 2 / 2) ∘ depAlong h := rfl
  rw [e]
  convert this using 1
  ring

/-- **The slide is a gradient step of `d²/2` along the ray**, with step `r`. -/
theorem slideBy_axisDist_gradStep {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) (P : Place) :
    (slideBy r P).axisDist = P.axisDist - r * deriv (halfSqAlong P.height) P.axisDist := by
  rw [(hasDerivAt_halfSqAlong P.height P.axisDist).deriv, slideBy_of_mem hr]
  show (1 - P.height) + (1 - r) * P.departure = _
  unfold depAlong Place.departure coneRadius
  ring

/-- **Equivalently, a gradient step of `d` along the ray with step size `r·d`** (a step
proportional to the remaining departure). -/
theorem slideBy_axisDist_depStep {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) (P : Place) :
    (slideBy r P).axisDist =
      P.axisDist - (r * P.departure) * deriv (depAlong P.height) P.axisDist := by
  rw [(hasDerivAt_depAlong P.height P.axisDist).deriv, slideBy_of_mem hr]
  show (1 - P.height) + (1 - r) * P.departure = _
  unfold Place.departure coneRadius
  ring

/-- ADDED candidate encoding, adopts nothing. The horizontal plane of `Point`. -/
abbrev Plane := EuclideanSpace ℝ (Fin 2)

/-- ADDED candidate encoding, adopts nothing. Departure at height `h` as a function of the
horizontal position `x`: distance from the axis less the cone's radius. -/
def hDep (h : ℝ) (x : Plane) : ℝ := ‖x‖ - coneRadius h

/-- ADDED candidate encoding, adopts nothing. The potential `d²/2` at height `h` on the horizontal
plane. -/
def hPot (h : ℝ) (x : Plane) : ℝ := hDep h x ^ 2 / 2

theorem hDep_toPoint (P : Place) : hDep P.height (toPoint P).1 = P.departure := by
  unfold hDep; rw [toPoint_axisDist]; rfl

theorem hasFDerivAt_norm_plane {x : Plane} (hx : x ≠ 0) :
    HasFDerivAt (fun y : Plane => ‖y‖) ((1 / (2 * ‖x‖)) • (2 • innerSL ℝ x)) x := by
  have h2 := (hasStrictFDerivAt_norm_sq x).hasFDerivAt.sqrt (by positivity : ‖x‖ ^ 2 ≠ 0)
  have e : ∀ y : Plane, √(‖y‖ ^ 2) = ‖y‖ := fun y => Real.sqrt_sq (norm_nonneg y)
  simp only [e] at h2
  exact h2

/-- The gradient of the distance from the axis, off the axis, is the unit vector pointing away
from it. -/
theorem hasGradientAt_norm_plane {x : Plane} (hx : x ≠ 0) :
    HasGradientAt (fun y : Plane => ‖y‖) (‖x‖⁻¹ • x) x := by
  rw [hasGradientAt_iff_hasFDerivAt]
  convert hasFDerivAt_norm_plane hx using 1
  ext y
  have : ‖x‖ ≠ 0 := norm_ne_zero_iff.2 hx
  simp [InnerProductSpace.toDual_apply_apply]
  field_simp

/-- **The gradient of departure at a height**, off the axis: the outward unit vector. -/
theorem hasGradientAt_hDep (h : ℝ) {x : Plane} (hx : x ≠ 0) :
    HasGradientAt (hDep h) (‖x‖⁻¹ • x) x := by
  have := (hasGradientAt_iff_hasFDerivAt.1 (hasGradientAt_norm_plane hx)).sub_const
    (coneRadius h)
  exact hasGradientAt_iff_hasFDerivAt.2 this

/-- **The gradient of `d²/2` at a height**, off the axis: departure times the outward unit
vector. -/
theorem hasGradientAt_hPot (h : ℝ) {x : Plane} (hx : x ≠ 0) :
    HasGradientAt (hPot h) (hDep h x • ‖x‖⁻¹ • x) x := by
  have hf := hasGradientAt_iff_hasFDerivAt.1 (hasGradientAt_hDep h hx)
  have := ((hasDerivAt_pow 2 (hDep h x)).div_const 2).comp_hasFDerivAt x hf
  have e : hPot h = (fun x => x ^ 2 / 2) ∘ hDep h := rfl
  rw [hasGradientAt_iff_hasFDerivAt, e]
  convert this using 1
  ext y
  simp

/-- A cell's horizontal position is off the axis. -/
theorem toPoint_fst_ne_zero {P : Place} (hP : IsCell P) : (toPoint P).1 ≠ 0 := by
  intro h
  have := toPoint_axisDist P
  rw [h, norm_zero] at this
  exact hP.axisDist_pos.ne this

/-- The slide keeps the height of the point: it is a horizontal move. -/
theorem toPoint_slideBy_snd (r : ℝ) (P : Place) :
    (toPoint (slideBy r P)).2 = (toPoint P).2 := by
  show (slideBy r P).height = P.height
  exact slideBy_height r P

/-- **The slide is exactly a gradient step of `d²/2` in the horizontal plane at the cell's height,
with step `r`**, using the true gradient (`hasGradientAt_hPot`). -/
theorem toPoint_slideBy_gradStep {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) {P : Place} (hP : IsCell P) :
    (toPoint (slideBy r P)).1 =
      (toPoint P).1 - r • gradient (hPot P.height) (toPoint P).1 := by
  rw [(hasGradientAt_hPot P.height (toPoint_fst_ne_zero hP)).gradient, hDep_toPoint,
    toPoint_axisDist]
  have ha := hP.axisDist_pos.ne'
  show (slideBy r P).axisDist • dirVec (slideBy r P).direction =
    P.axisDist • dirVec P.direction - r • (P.departure • P.axisDist⁻¹ • P.axisDist • dirVec P.direction)
  rw [slideBy_direction, slideBy_of_mem hr, smul_smul P.axisDist⁻¹, inv_mul_cancel₀ ha, one_smul,
    smul_smul, ← sub_smul]
  congr 1
  show (1 - P.height) + (1 - r) * P.departure = _
  unfold Place.departure coneRadius
  ring

/-- Moving horizontally by `v` lowers departure by at most `‖v‖`. -/
theorem hDep_add_ge (h : ℝ) (x v : Plane) : hDep h x - ‖v‖ ≤ hDep h (x + v) := by
  unfold hDep
  have := norm_sub_le (x + v) v
  rw [add_sub_cancel_right] at this
  linarith

/-- The slide's horizontal displacement: `r·d` straight toward the axis. -/
theorem toPoint_slideBy_sub {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) (P : Place) :
    (toPoint (slideBy r P)).1 - (toPoint P).1 = -((r * P.departure) • dirVec P.direction) := by
  show (slideBy r P).axisDist • dirVec (slideBy r P).direction - P.axisDist • dirVec P.direction = _
  rw [slideBy_direction, ← sub_smul, ← neg_smul]
  congr 1
  rw [slideBy_of_mem hr]
  show (1 - P.height) + (1 - r) * P.departure - P.axisDist = _
  unfold Place.departure coneRadius
  ring

/-- **The slide attains the steepest horizontal descent at fixed height.** The slide's horizontal
displacement has length `r·d`, lowers departure by exactly that length, and no horizontal move of
the same length lowers departure more. (Horizontal moves only: height is held fixed.) -/
theorem slide_steepest {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) {P : Place} (hP : IsCell P) :
    ‖(toPoint (slideBy r P)).1 - (toPoint P).1‖ = r * P.departure ∧
      (slideBy r P).departure = P.departure - ‖(toPoint (slideBy r P)).1 - (toPoint P).1‖ ∧
      ∀ w : Plane, ‖w‖ = ‖(toPoint (slideBy r P)).1 - (toPoint P).1‖ →
        (slideBy r P).departure ≤ hDep P.height ((toPoint P).1 + w) := by
  have hn : ‖(toPoint (slideBy r P)).1 - (toPoint P).1‖ = r * P.departure := by
    rw [toPoint_slideBy_sub hr, norm_neg, norm_smul, norm_dirVec, mul_one, Real.norm_of_nonneg
      (mul_nonneg hr.1 hP.dep_nonneg)]
  refine ⟨hn, ?_, fun w hw => ?_⟩
  · rw [hn, slideBy_departure hr]; ring
  · have := hDep_add_ge P.height (toPoint P).1 w
    rw [hDep_toPoint, hw, hn] at this
    rw [slideBy_departure hr]
    linarith

/-- **The steepest horizontal move is unique.** A horizontal move of length `r·d` that lowers
departure at least as much as the slide is the slide's own displacement. So the steepest
horizontal descent points straight at the axis and keeps the direction. -/
theorem slide_steepest_unique {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) {P : Place} (hP : IsCell P)
    (w : Plane) (hw : ‖w‖ = r * P.departure)
    (hmin : hDep P.height ((toPoint P).1 + w) ≤ (slideBy r P).departure) :
    w = (toPoint (slideBy r P)).1 - (toPoint P).1 := by
  rw [toPoint_slideBy_sub hr]
  set x := (toPoint P).1 with hx
  set s := r * P.departure with hs
  set u := dirVec P.direction
  have ha : ‖x‖ = P.axisDist := toPoint_axisDist P
  have hapos := hP.axisDist_pos
  have hd0 := hP.dep_nonneg
  have hs0 : 0 ≤ s := mul_nonneg hr.1 hd0
  have hsd : s ≤ P.departure := by
    have := mul_le_mul_of_nonneg_right hr.2 hd0; rw [one_mul] at this; exact this
  have hda : P.departure ≤ P.axisDist := by
    have := hP.depth_pos; unfold Place.departure coneRadius; linarith
  have hlow := hDep_add_ge P.height x w
  rw [slideBy_departure hr] at hmin
  unfold hDep at hmin hlow
  rw [ha] at hlow
  have hdep : P.departure = P.axisDist - coneRadius P.height := rfl
  have heq : ‖x + w‖ = P.axisDist - s := by
    rw [hw] at hlow
    have : (1 - r) * P.departure = P.departure - s := by rw [hs]; ring
    rw [this] at hmin
    linarith
  have hin : inner ℝ x w = -(P.axisDist * s) := by
    have h2 := norm_add_sq_real x w
    rw [heq, hw, ha] at h2
    linear_combination (-1 / 2 : ℝ) * h2
  have hz : ‖w + (s / P.axisDist) • x‖ ^ 2 = 0 := by
    rw [norm_add_sq_real, norm_smul, real_inner_smul_right, real_inner_comm x w, hin, hw, ha, Real.norm_of_nonneg
      (div_nonneg hs0 hapos.le)]
    field_simp
    ring
  have hw' : w = -((s / P.axisDist) • x) :=
    eq_neg_of_add_eq_zero_left (norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 hz))
  rw [hw']
  have hxu : x = P.axisDist • u := rfl
  rw [hxu, smul_smul, div_mul_cancel₀ s hapos.ne']

/-- **The decrease is the fraction `r`.** -/
theorem pot_decrease (c : Candidate) {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) (P : Place) :
    c.pot P - c.pot (slideBy r P) = r * c.pot P := by
  rw [c.pot_slideBy hr]; ring

/-! ## 3. The edges never meet -/

/-- ADDED candidate encoding, adopts nothing. A real sequence contracts at rates `r` when each
term is the previous one times `1 - r n`. -/
def Contracts (g r : ℕ → ℝ) : Prop := ∀ n, g (n + 1) = (1 - r n) * g n

theorem Contracts.eq_prod {g r : ℕ → ℝ} (h : Contracts g r) (n : ℕ) :
    g n = (∏ i ∈ Finset.range n, (1 - r i)) * g 0 := by
  induction n with
  | zero => simp
  | succ n ih => rw [h n, ih, Finset.prod_range_succ]; ring

/-- Positive at every moment, when every rate is below 1. -/
theorem Contracts.pos {g r : ℕ → ℝ} (h : Contracts g r) (hr : ∀ i, r i < 1) (h0 : 0 < g 0)
    (n : ℕ) : 0 < g n := by
  rw [h.eq_prod n]
  exact mul_pos (Finset.prod_pos fun i _ => by linarith [hr i]) h0

/-- Tends to 0, when every rate is in `[ε, 1]` with `ε > 0`. -/
theorem Contracts.tendsto {g r : ℕ → ℝ} (h : Contracts g r) {ε : ℝ} (hε : 0 < ε)
    (hr : ∀ i, r i ∈ Icc ε 1) : Tendsto g atTop (𝓝 0) :=
  tendsto_zero_of_contract hε hr h

section Runs

variable {Label : Type*}

/-- Along a slide run, each potential of a present cell contracts at the cell's rates. -/
theorem slide_pot_contracts {C : Cells Label ℕ} {rate : Label → ℕ → ℝ} (h : FollowsSlide C rate)
    (c : Candidate) {l : Label} (hl : l ∈ C.present 0) (hr : ∀ i, rate l i ∈ Icc (0 : ℝ) 1) :
    Contracts (fun n => c.pot (C.place l n)) (rate l) := fun n => by
  show c.pot (C.place l (n + 1)) = _
  rw [h.place_succ (h.mem_present hl n), c.pot_slideBy (hr n)]

/-- **Never reached.** A present model cell off the surface, with every rate in `[0, 1)`, has
positive potential (each of the three) at every moment. -/
theorem slide_pot_pos {C : ModelCells Label ℕ} {rate : Label → ℕ → ℝ}
    (h : FollowsSlide C.toCells rate) (c : Candidate) {l : Label} (hl : l ∈ C.present 0)
    (hr : ∀ i, rate l i ∈ Ico (0 : ℝ) 1) (hd : 0 < (C.place l 0).departure) (n : ℕ) :
    0 < c.pot (C.place l n) :=
  (slide_pot_contracts h c hl fun i => Ico_subset_Icc_self (hr i)).pos (fun i => (hr i).2)
    ((c.pot_pos_iff (C.inWall l 0)).2 hd) n

/-- **The edges never meet, for one cell.** A present model cell off the surface, with every rate
in `[ε, 1)` for some `ε > 0`: at every moment its point is outside the closed cone (off the surface)
and each potential is positive, and each potential tends to 0. -/
theorem slide_never_meets {C : ModelCells Label ℕ} {rate : Label → ℕ → ℝ}
    (h : FollowsSlide C.toCells rate) (c : Candidate) {l : Label} (hl : l ∈ C.present 0)
    {ε : ℝ} (hε : 0 < ε) (hr : ∀ i, ε ≤ rate l i ∧ rate l i < 1)
    (hd : 0 < (C.place l 0).departure) :
    (∀ n, toPoint (C.place l n) ∉ cone ∧ 0 < c.pot (C.place l n)) ∧
      Tendsto (fun n => c.pot (C.place l n)) atTop (𝓝 0) := by
  have hr0 : ∀ i, rate l i ∈ Ico (0 : ℝ) 1 := fun i => ⟨hε.le.trans (hr i).1, (hr i).2⟩
  refine ⟨fun n => ⟨fun hm => ?_, slide_pot_pos h c hl hr0 hd n⟩, ?_⟩
  · have hp := slide_pot_pos h c hl hr0 hd n
    exact hp.ne' ((c.pot_eq_zero_iff_mem_cone (C.inWall l n)).2 hm)
  · exact (slide_pot_contracts h c hl fun i => Ico_subset_Icc_self (hr0 i)).tendsto hε
      fun i => ⟨(hr i).1, (hr i).2.le⟩

/-- **The edges never meet, for any finite set of cells.** For a nonempty finite set `F` of present
model cells, each off the surface with every rate in `[ε, 1)`: at every moment every cell of `F` is
off the surface and the least potential over `F` is positive; and the greatest potential over `F`
tends to 0. -/
theorem slide_finset_never_meet {C : ModelCells Label ℕ} {rate : Label → ℕ → ℝ}
    (h : FollowsSlide C.toCells rate) (c : Candidate) (F : Finset Label) (hF : F.Nonempty)
    (hFp : ∀ l ∈ F, l ∈ C.present 0) {ε : ℝ} (hε : 0 < ε)
    (hr : ∀ l ∈ F, ∀ i, ε ≤ rate l i ∧ rate l i < 1)
    (hd : ∀ l ∈ F, 0 < (C.place l 0).departure) :
    (∀ n, (∀ l ∈ F, toPoint (C.place l n) ∉ cone) ∧
        0 < F.inf' hF (fun l => c.pot (C.place l n))) ∧
      Tendsto (fun n => F.sup' hF (fun l => c.pot (C.place l n))) atTop (𝓝 0) := by
  have each := fun l (hl : l ∈ F) => slide_never_meets h c (hFp l hl) hε (hr l hl) (hd l hl)
  refine ⟨fun n => ⟨fun l hl => ((each l hl).1 n).1, ?_⟩, ?_⟩
  · exact (Finset.lt_inf'_iff hF).2 fun l hl => ((each l hl).1 n).2
  · have hsum : Tendsto (fun n => ∑ l ∈ F, c.pot (C.place l n)) atTop (𝓝 0) := by
      have := tendsto_finsetSum F fun l hl => (each l hl).2
      simpa using this
    refine squeeze_zero (fun n => ?_) (fun n => ?_) hsum
    · obtain ⟨l, hl⟩ := hF
      exact (c.pot_nonneg (C.inWall l n)).trans (Finset.le_sup' (fun l => c.pot (C.place l n)) hl)
    · exact Finset.sup'_le hF _ fun l hl =>
        Finset.single_le_sum (f := fun l => c.pot (C.place l n))
          (fun l _ => c.pot_nonneg (C.inWall l n)) hl

end Runs

/-! ## 4. First order, and no interaction between cells -/

/-- **First order, in the mathematical reading only** (he may mean "primary, major"; see the
header). The change of each potential in one slide is `-r` times the potential: linear, with no
higher-order term, by the definition of the step. -/
theorem pot_change (c : Candidate) {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) (P : Place) :
    c.pot (slideBy r P) - c.pot P = -r * c.pot P := by
  rw [c.pot_slideBy hr]; ring

/-- **First order, as a linear map of departure alone.** For each rate there is one linear map
`L` of the real line such that, for every place, the change of departure in one slide is `L`
applied to the departure: the influence does not depend on height or direction and has no
higher-order term. -/
theorem departure_change_linear {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) :
    ∃ L : ℝ →ₗ[ℝ] ℝ, (∀ x, L x = -r * x) ∧
      ∀ P : Place, (slideBy r P).departure - P.departure = L P.departure :=
  ⟨(-r) • LinearMap.id, fun x => by simp, fun P => by
    rw [slideBy_departure hr]; simp; ring⟩

/-- ADDED candidate encoding, adopts nothing. The step on a configuration's departures, one rate
per label: the diagonal linear map `x ↦ (l ↦ (1 - r l) · x l)`. -/
def stepMap {Label : Type*} (r : Label → ℝ) : (Label → ℝ) →ₗ[ℝ] (Label → ℝ) :=
  LinearMap.pi fun l => (1 - r l) • LinearMap.proj l

theorem stepMap_apply {Label : Type*} (r : Label → ℝ) (x : Label → ℝ) (l : Label) :
    stepMap r x l = (1 - r l) * x l := rfl

/-- **Diagonal.** A label's new value depends only on its own old value. -/
theorem stepMap_diag {Label : Type*} (r : Label → ℝ) {x y : Label → ℝ} {l : Label}
    (hxy : x l = y l) : stepMap r x l = stepMap r y l := by
  rw [stepMap_apply, stepMap_apply, hxy]

/-- **Superposition.** The step on departures is additive and homogeneous. -/
theorem stepMap_superpose {Label : Type*} (r : Label → ℝ) (a b : ℝ) (x y : Label → ℝ) :
    stepMap r (a • x + b • y) = a • stepMap r x + b • stepMap r y := by
  simp [map_add, map_smul]

/-- Along a slide run, the present cells' departures move by `stepMap` at that moment's rates. -/
theorem slide_departures_step {Label : Type*} {C : Cells Label ℕ} {rate : Label → ℕ → ℝ}
    (h : FollowsSlide C rate) (hr : ∀ l n, rate l n ∈ Icc (0 : ℝ) 1) {l : Label} {n : ℕ}
    (hl : l ∈ C.present n) :
    (C.place l (n + 1)).departure =
      stepMap (fun l => rate l n) (fun l => (C.place l n).departure) l := by
  rw [h.place_succ hl, slideBy_departure (hr l n), stepMap_apply]

/-- **No interaction.** Under the slide, a cell's whole trajectory is fixed by its own start and
its own rates: two runs (with any other cells present or absent) that give the cell the same start
and the same rates give it the same place at every moment. A property of the encoding (the slide
has no coupling term and rates are given), not evidence about how the inside influences the
outside. -/
theorem slide_noninteraction {Label Label' : Type*} {C : Cells Label ℕ} {C' : Cells Label' ℕ}
    {rate : Label → ℕ → ℝ} {rate' : Label' → ℕ → ℝ} (h : FollowsSlide C rate)
    (h' : FollowsSlide C' rate') {l : Label} {l' : Label'} (hl : l ∈ C.present 0)
    (hl' : l' ∈ C'.present 0) (h0 : C.place l 0 = C'.place l' 0)
    (hr : ∀ n, rate l n = rate' l' n) : ∀ n, C.place l n = C'.place l' n := by
  intro n
  induction n with
  | zero => exact h0
  | succ n ih =>
    rw [h.place_succ (h.mem_present hl n), h'.place_succ (h'.mem_present hl' n), ih, hr]

/-! ## 5. Versions of factspace -/

/-- ADDED candidate encoding, adopts nothing. The potential the fixed cone gives each version
index: the same candidate potential for every version (the cone does not change with versions; T7
reads new facts as new content in fixed cells). -/
def coneProject (c : Candidate) : ℕ → Potential := fun _ => c.pot

/-- **Collapse.** With the fixed cone, every version gives the same potential. -/
theorem coneProject_const (c : Candidate) (k k' : ℕ) : coneProject c k = coneProject c k' := rfl

/-- **Collapse, for the law** (citing `VersionCandidates.followsTarget_coneRule_iff`): the law that
steps each cell toward the surface point straight in, whatever version it holds, is the slide, for
every version record. -/
theorem coneRule_is_slide {Label V : Type*} {rate : Label → ℕ → ℝ} {C : Cells Label ℕ}
    (S : StaleFactspace C V) : FollowsTarget coneRule rate C S ↔ FollowsSlide C rate :=
  followsTarget_coneRule_iff S

/-- ADDED candidate encoding, adopts nothing. **The abstract law: steps proportional toward each
version's project.** A potential per version index (`Φ k`); at every moment presence is unchanged
and each present cell moves to some place where the potential of the version it holds is the
fraction `1 - rate` of what it was. Where the cell goes is otherwise free. -/
def FollowsProjects {Label V : Type*} (Φ : ℕ → Potential) (rate : Label → ℕ → ℝ)
    (C : Cells Label ℕ) (S : StaleFactspace C V) : Prop :=
  ∀ n, C.present (n + 1) = C.present n ∧ ∀ l ∈ C.present n,
    Φ (S.held l n) (C.place l (n + 1)) = (1 - rate l n) * Φ (S.held l n) (C.place l n)

section Projects

variable {Label V : Type*} {Φ : ℕ → Potential} {rate : Label → ℕ → ℝ} {C : Cells Label ℕ}
  {S : StaleFactspace C V}

theorem FollowsProjects.present_eq (h : FollowsProjects Φ rate C S) (n : ℕ) :
    C.present n = C.present 0 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [(h n).1, ih]

theorem FollowsProjects.mem_present (h : FollowsProjects Φ rate C S) {l : Label}
    (hl : l ∈ C.present 0) (n : ℕ) : l ∈ C.present n := by
  rw [h.present_eq n]; exact hl

/-- The slide is an instance, for each candidate, with any version record. -/
theorem slide_followsProjects (c : Candidate) (hr : ∀ l n, rate l n ∈ Icc (0 : ℝ) 1)
    (h : FollowsSlide C rate) (S : StaleFactspace C V) : FollowsProjects (coneProject c) rate C S :=
  fun n => ⟨(h n).1, fun l hl => by
    show c.pot (C.place l (n + 1)) = (1 - rate l n) * c.pot (C.place l n)
    rw [h.place_succ hl, c.pot_slideBy (hr l n)]⟩

/-- **A stale cell (T8) stays off its version's zero set and approaches it.** For any potentials
whatever: a present cell never persuaded keeps the version it held at moment 0, its potential for
that version contracts at its rates, so it is positive at every moment when it starts positive and
every rate is below 1, and it tends to 0 when every rate is in `[ε, 1]`. -/
theorem projects_stale (h : FollowsProjects Φ rate C S) {l : Label} (hl : l ∈ C.present 0)
    (hq : ∀ n, ¬ S.persuaded l n) :
    Contracts (fun n => Φ (S.held l 0) (C.place l n)) (rate l) ∧
      ((∀ i, rate l i < 1) → 0 < Φ (S.held l 0) (C.place l 0) →
        ∀ n, 0 < Φ (S.held l 0) (C.place l n)) ∧
      (∀ {ε : ℝ}, 0 < ε → (∀ i, rate l i ∈ Icc ε 1) →
        Tendsto (fun n => Φ (S.held l 0) (C.place l n)) atTop (𝓝 0)) := by
  have hc : Contracts (fun n => Φ (S.held l 0) (C.place l n)) (rate l) := fun n => by
    show Φ (S.held l 0) (C.place l (n + 1)) = _
    rw [← S.held_eq_start_of_never_persuaded hq n]
    exact (h n).2 l (h.mem_present hl n)
  exact ⟨hc, fun hr h0 n => hc.pos hr h0 n, fun hε hr => hc.tendsto hε hr⟩

/-- **The edges never meet, whatever the versions, when they share a zero set.** Suppose every
version's potential is non-negative on cells and zero on a cell exactly when the cell is in one set
`Z`. Then a present cell starting outside `Z`, with every rate below 1, is outside `Z` at every
moment, through any persuasion and any change of held version. -/
theorem projects_off_common_zero (h : FollowsProjects Φ rate C S) {Z : Set Place}
    (hΦ : ∀ k P, IsCell P → 0 ≤ Φ k P ∧ (Φ k P = 0 ↔ P ∈ Z)) {l : Label} (hl : l ∈ C.present 0)
    (hr : ∀ i, rate l i < 1) (h0 : C.place l 0 ∉ Z) : ∀ n, C.place l n ∉ Z := by
  intro n
  induction n with
  | zero => exact h0
  | succ n ih =>
    intro hm
    have hP := place_isCell C l n
    have hP' := place_isCell C l (n + 1)
    have hpos : 0 < Φ (S.held l n) (C.place l n) :=
      lt_of_le_of_ne (hΦ _ _ hP).1 fun e => ih ((hΦ _ _ hP).2.1 e.symm)
    have hz := (hΦ (S.held l n) _ hP').2.2 hm
    rw [(h n).2 l (h.mem_present hl n)] at hz
    exact (mul_pos (by linarith [hr n]) hpos).ne' hz

/-- **The edges never meet the cone's surface**, whatever the versions, when every version's
potential vanishes on cells exactly at the surface. A sufficient condition only. That every
version's potential vanishes exactly on the surface rests on the agent's reading of T7 ("those
cells don't move"), which is about where facts are stored, not about outer cells' potentials. -/
theorem projects_off_surface (h : FollowsProjects Φ rate C S)
    (hΦ : ∀ k P, IsCell P → 0 ≤ Φ k P ∧ (Φ k P = 0 ↔ P.departure = 0)) {l : Label}
    (hl : l ∈ C.present 0) (hr : ∀ i, rate l i < 1) (h0 : 0 < (C.place l 0).departure) :
    ∀ n, 0 < (C.place l n).departure := by
  have := projects_off_common_zero h (Z := {P | P.departure = 0}) hΦ hl hr
    (fun e => h0.ne' e)
  intro n
  exact lt_of_le_of_ne (place_isCell C l n).dep_nonneg fun e => this n e.symm

end Projects

/-- ADDED candidate encoding, adopts nothing. One gradient-type step for a potential `φ`: from `P`
to `Q` at rate `r`. -/
def GradStep (φ : Potential) (r : ℝ) (P Q : Place) : Prop := φ Q = (1 - r) * φ P

/-- **A one-step arithmetic lemma** (not a converse of `projects_off_surface`, and not about cells,
the surface or runs). For any potential `φ` and places `P`, `Q` with `0 < φ Q ≤ φ P`, the step from
`P` to `Q` is a gradient-type step at some rate in `[0, 1)`. The surface enters only when the reader
chooses `Q` on it: then, without the condition of `projects_off_surface`, a single gradient-type
step can land on the surface (`beyond_meets` is one instance). -/
theorem meets_of_pos_on_surface (φ : Potential) {P Q : Place} (hQ : 0 < φ Q)
    (hPQ : φ Q ≤ φ P) : ∃ r ∈ Ico (0 : ℝ) 1, GradStep φ r P Q := by
  have hP : 0 < φ P := hQ.trans_le hPQ
  refine ⟨1 - φ Q / φ P, ⟨?_, ?_⟩, ?_⟩
  · have : φ Q / φ P ≤ 1 := (div_le_one hP).2 hPQ
    linarith
  · have : 0 < φ Q / φ P := div_pos hQ hP
    linarith
  · unfold GradStep
    field_simp
    ring

/-- ADDED candidate encoding, adopts nothing. A witness potential whose zero set lies beyond the
surface: `d + 1/4`. Its zero set `{d = -1/4}` contains no cell, so it is disjoint from the open
outside; it is positive on every cell, the surface included. -/
def beyondPot : Potential := fun P => P.departure + 1 / 4

theorem beyondPot_pos {P : Place} (hP : IsCell P) : 0 < beyondPot P := by
  unfold beyondPot; linarith [hP.dep_nonneg]

/-- The zero set of `beyondPot` contains no cell. -/
theorem beyondPot_zero_not_cell {P : Place} (hz : beyondPot P = 0) : ¬ IsCell P :=
  fun hP => (beyondPot_pos hP).ne' hz

/-- **The witness meets the edge.** From the model cell `basePlace 0` (departure 1/4, off the
surface), one gradient-type step for `beyondPot` at rate 1/2 lands on the surface point straight in
(`surfPlace`, departure 0), a model cell on the cone's surface. The cell never meets that
potential's zero set, yet it meets the cone's edge. -/
theorem beyond_meets :
    InWall (basePlace 0) ∧ 0 < (basePlace 0).departure ∧
      GradStep beyondPot (1 / 2) (basePlace 0) (surfPlace (basePlace 0)) ∧
      InWall (surfPlace (basePlace 0)) ∧ (surfPlace (basePlace 0)).departure = 0 ∧
      toPoint (surfPlace (basePlace 0)) ∈ cone := by
  have hb := basePlace_inWall (0 : Real.Angle)
  have hd := basePlace_departure (0 : Real.Angle)
  refine ⟨hb, by rw [hd]; norm_num, ?_, surfPlace_inWall hb.1, surfPlace_departure _, ?_⟩
  · unfold GradStep beyondPot
    rw [surfPlace_departure, hd]; norm_num
  · exact (toPoint_mem_cone_iff _ (surfPlace_isCell hb.1).1).2 (surfPlace_departure _)

/-! ## 6. Inside the cylinder -/

/-- **Slide runs exist as model cells** (citing `CylinderModel.exists_slide_model_run`). -/
theorem slide_model_run_exists {Label : Type*} (rate : Label → ℕ → ℝ) (S : Set Label)
    (P0 : Label → Place) (hP0 : ∀ l ∈ S, InWall (P0 l)) :
    ∃ C : ModelCells Label ℕ, FollowsSlide C.toCells rate ∧ C.present 0 = S ∧
      ∀ l ∈ S, C.place l 0 = P0 l :=
  exists_slide_model_run rate S P0 hP0

/-- **Slide runs keep every present cell inside** (citing `CylinderModel.slide_inWall`). -/
theorem slide_run_inWall {Label : Type*} {C : Cells Label ℕ} {rate : Label → ℕ → ℝ}
    (h : FollowsSlide C rate) (h0 : ∀ l ∈ C.present 0, InWall (C.place l 0)) :
    ∀ n, ∀ l ∈ C.present n, InWall (C.place l n) :=
  slide_inWall h h0

/-- ADDED candidate encoding, adopts nothing. A cell place outside the cylinder: height 0, axis
distance 9/8, departure 1/8. -/
def leavePlace : Place := ⟨0, 0, 9 / 8, ⟨le_rfl, zero_le_one⟩, by norm_num⟩

/-- **The abstract law alone does not keep the cylinder.** From the model cell `basePlace 0`
(departure 1/4) a gradient-type step for departure at rate 1/2 can go to `leavePlace` (departure
1/8), a cell outside the cylinder. So `FollowsProjects` constrains only potentials; confinement is
a hypothesis of the in-model statements, and the slide supplies it. -/
theorem projects_can_leave :
    InWall (basePlace 0) ∧ GradStep Candidate.dep.pot (1 / 2) (basePlace 0) leavePlace ∧
      IsCell leavePlace ∧ ¬ InWall leavePlace := by
  have hb := basePlace_inWall (0 : Real.Angle)
  have hd := basePlace_departure (0 : Real.Angle)
  have hl : IsCell leavePlace := by
    refine ⟨⟨?_, fun h => absurd h.1 (by norm_num [leavePlace])⟩, ?_⟩
    · show coneRadius 0 ≤ 9 / 8; norm_num [coneRadius]
    · show (0 : ℝ) < 1; norm_num
  refine ⟨hb, ?_, hl, fun h => ?_⟩
  · show leavePlace.departure = (1 - 1 / 2) * (basePlace 0).departure
    rw [hd]; show (9 / 8 : ℝ) - coneRadius 0 = _; norm_num [coneRadius]
  · have : (9 / 8 : ℝ) ≤ 1 := h.2
    norm_num at this

end

end ObeliskV1.InsideInfluence
