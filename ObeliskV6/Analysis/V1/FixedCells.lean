import ObeliskV6.Analysis.V1.ContentLink
import ObeliskV6.Analysis.V1.FactSaturation
import ObeliskV6.Analysis.V1.OutsideComplexity
import ObeliskV6.Analysis.V1.SignalNoise
import ObeliskV6.Analysis.V1.InsideInfluence

/-! **Carried into v6** from obelisk v1 (GitHub `obelisk-theory`), `theory/proofs/lean/Obelisk/FixedCells.lean` at main `3a067ad6` (contained in obelisk-theory main `6eb1683`); Lean 4.34. Namespace `Obelisk` is renamed `ObeliskV1`; imports point here. Proofs unchanged except local fixes for Lean 4.36 and the Physlib Mathlib. Quotations of the owner inside comments are replaced by a marker; the words stay in the source repository. v1 has its own geometry; nothing here is stated on the primitives of `Obelisk/Primitives.lean`. Record labels (W-, TC-, R-, S-) are v1's. -/


/-!
# A cell is a fixed place (candidate encoding, adopts nothing)

**Note, 2026-11-11 (agent-written; Claude Code session 62d1a55c; TC-037, W-092; tracker #135).** The
cylinder is no longer part of the model. Will, replacing W-088: [the owner's words; kept in the source repository]
(W-092; `theory/changes/TC-037-no-cylinder.md`). Where text below calls the cylinder his ruling, an
invariant or the model, it records the status of 2026-11-10 and is kept as history. The cylinder
bound carried by `FixedModelCells` (its field `inside_wall`) and `CylinderModel.ModelCells` is an
assumption of the results that use it, not a rule of the model. The results stand as mathematics
under that assumption. For a point on or outside the cone, both arms of an agent's encoding of his
statement of the right-angle law (the predicate `RightAngleLaw.Law`, an ADDED candidate encoding;
his statement is a statement, not a ruling: ledger `dec-20261110-no-cylinder-only-right-angle-law`)
reach the cone exactly when the point is in `cylinder` (`RightAngleLaw.law_iff_cylinder`). A
separate matter, not about the cylinder bound: whether a cast from expressionspace onto the cone may
land on "nothing" stays unruled. Will, typed in another session and relayed verbatim (a ledger row,
not an approval): [the owner's words; kept in the source repository] (ledger
`dec-20261110-cast-landing-on-nothing-not-ruled`). [Note 2026-11-11 (agent-written, review of TC-037
#135): this quotation was moved here from beside the cylinder bound, which it is not about, and the
right-angle result is attributed to an agent's encoding of his statement, not to his statement.]
This note changes no statement, definition, field, name, import or proof.

**Note, 2026-11-10 (agent-written; Claude Code session 62d1a55c; TC-036, W-091).** The angle test
from A (the pairing measured from A, `Interior.pair` on `Interior.fromA`; "opposes", `Interior.Opp`;
the dual interior, `Interior.exprInterior` and `Interior.dual`; and what is built on them) left the
theory on 2026-11-10. Will: [the owner's words; kept in the source repository] (W-091; `theory/changes/TC-036-angle-test-from-a-out.md`). The results in this file stand
as mathematics and as history, not as theory; this note changes no statement, definition or proof.

*Rest on the angle test:* 16 of its 88 declarations, all through `Interior.iotaE`, `InsideToOutside`
or `ContentLink`: `iotaE_eq_of_present_eq`, `iotaE_mono_present`, `admittedHeld_fixed`,
`admittedHeld_change_needs_persuasion`, `admittedHeld_const_of_never_persuaded`,
`cAdmittedHeld_change_needs_persuasion`, `cAdmittedHeld_const_of_never_persuaded`,
`fixed_accord_iff`, `fixed_excluded_stays`, `fixed_admission_dichotomy`, `contentStep_eq_self_iff`,
`FollowsContentHeld`, `content_not_fixed`, `sameCells_not_followsContent`, `orientStep_eq_self_iff`,
`orient_not_fixed`. *Do not rest on it:* the other 72: the `FixedCells` structure, `IsFixed`,
`ofCells` and `toCells`, `placesAt_*`, the bookkeeping, staleness and persuasion facts, the step
laws and the [the owner's words; kept in the source repository] results for the slide, the gate, the projection and the aim.

Measures along lines from A used here (`relDepCone`, `relDepRoom`) are kept as quantities only: no
meaning and no constraint is attached to them (Will, 2026-11-10, ledger
`dec-20261110-measures-from-a-kept-no-meaning`).

Where text below calls any of this ruled, approved, adopted, core or theory, it records the status
before 2026-11-10.

Session 62d1a55c, 2026-11-10, no tracker issue (the brief says so: Will's rules for this work do
not use the tracker). Run folder `records/runs/20261110-fixed-cells/` (brief `brief.md`, results
`lean-RESULTS.md`). Outside the build root (`Obelisk.lean` does not import it): build it with
`lake build ObeliskV1.FixedCells`; axioms in `check/FixedCellsAxioms.lean`.

## What is Will's

**His ruling** (ledger `dec-20261110-cell-is-a-fixed-place`, typed, relayed verbatim). The
question put to him named his October answers [the owner's words; kept in the source repository] (W-025) and [the owner's words; kept in the source repository] (W-026). His answer:

> [the owner's words; kept in the source repository]

So W-024, W-025 and W-026 are withdrawn, and a cell is [the owner's words; kept in the source repository]
in the question put to him; he had himself said [the owner's words; kept in the source repository] earlier the same day (below),
and then moved to [the owner's words; kept in the source repository]. Corrected by the lead after review.

**His statements the same day (not rulings).** For what a place carries: "charge", [the owner's words; kept in the source repository]; and, typed in the cylinder-talk session at 20:30 UTC, in full: [the owner's words; kept in the source repository] Later
(relayed, marked by him NOT a ruling): [the owner's words; kept in the source repository] The words magnitude and gradient are his
examples only; neither is adopted as a name or a law here.

**Approved text used, unchanged.** A cell is located on or outside the cone (CURRENT-POSITION
line 25, W-018, as left by TC-034; `Place.Outside`, which allows the surface) and below A's level
(W-020, `height < 1`). Cells sit inside the cylinder (W-088: [the owner's words; kept in the source repository]; `CylinderModel.ModelCells`).

**Held, not used and not redefined:** L3, V, the State Law and H1. No tent, drawing, drawn region
or drawn volume appears (W-085 to W-087).

## What is the agent's

Every definition below is an **ADDED candidate encoding, adopts nothing**; every theorem is a
research consequence with proof status only. In particular: the Lean form of [the owner's words; kept in the source repository]
(a place per label with no moment argument), the name `exprState`, the generic step law
`FollowsStep`, and the joined content law `FollowsContentHeld`.

**What is not decided, and not encoded.** What a fixed place carries and what changes between
moments: `exprState` is an arbitrary type-valued record with **no law**. Whether two labels may
share a place: results that need distinct places take it as a hypothesis. Which of the motion
results of today's modules (if any) should be re-read as a change in what fixed places carry: not
asserted anywhere here (the list is prose in `lean-RESULTS.md`).

## Results (sections in file order)

1. **Encoding.** `FixedCells` (`place : Label → Place`, `present : M → Set Label`, `outside`,
   `height_lt_one`); `toCells`; `IsFixed` (a `Cells` whose place does not depend on the moment).
   Both directions: `isFixed_iff_exists`, `isFixed_iff_const`; for a nonempty clock the two are
   in bijection (`fixedEquiv`). Cylinder version: `FixedModelCells`, `toModelCells`,
   `modelCells_isFixed_iff`, `FixedModelCells.toPoint_mem_cylinder`.
2. **What a place carries.** `FixedCellsWithState Label M E` adds `exprState : Label → M → E`
   with no law: every state record is allowed (`exists_withState`) and the cells' configuration
   never reads it (`toCells_withState`). `MagnitudeIllustration` is an illustration only.
3. **Configuration of fixed cells.** The configuration at a moment depends on presence alone
   (`placesAt_eq`, `placesAt_eq_of_present_eq`, `iotaE_eq_of_present_eq`, `iotaE_mono_present`);
   no fixed cell draws in, tilts or turns (`not_drewIn`, `not_drewOut`, `not_tiltRose`,
   `not_turned`), so every growth or shrink event is an appearance or a cessation
   (`growthEventDep_iff`, `shrinkEventDep_iff`, `growthEventTilt_iff`, `shrinkEventTilt_iff`).
4. **W-026's withdrawal.** The label is the place at every moment (`place_every_moment`). If
   distinct labels have distinct points (a hypothesis, not decided), a point names its label
   (`label_eq_of_pt_eq`) and the configuration determines presence (`placesAt_eq_iff`). Without
   it two labels can share a place: `ContentLink.sameCells` is fixed and does
   (`sameCells_isFixed`, `sameCells_not_injective`).
5. **Survive.** The witnesses of today's modules already sit on fixed histories
   (`twoCells_isFixed`, `twoCellsModel_isFixed`, `standModel_isFixed`, `sameCells_isFixed`). The
   records carry over to any fixed history: `staleOver`, `stale_exists_over_fixed`,
   `persuasionOver`, `persuasion_exists_over_fixed`, `followsSignal_transport`; admission by the
   held version of a fixed cell changes only through its held version, so only after a persuaded
   moment (`admittedHeld_fixed`, `admittedHeld_change_needs_persuasion`,
   `admittedHeld_const_of_never_persuaded`, and the content forms
   `cAdmittedHeld_change_needs_persuasion`, `cAdmittedHeld_const_of_never_persuaded`); the
   duality (`fixed_accord_iff`); under accumulating facts a fixed cell, once excluded, stays
   excluded (`fixed_excluded_stays`, `fixed_admission_dichotomy`); single-place readouts are
   constant (`departure_const`, `relDepCone_const`, `relDepRoom_const`, `pot_const`,
   `FixedModelCells.relDepRoom_mem`).
6. **Not a fixed history in the label-to-place frame** (one frame only; see §6 and `ConeField` §4). Generic: `FollowsStep`, `fixed_followsStep_iff`, `not_fixed_of_moves`. Slide:
   `slideBy_eq_self_iff`, `slide_not_fixed_at`, `slide_not_fixed`, `slide_fixed_iff`. Gated
   slide: `gated_not_fixed`, `gated_fixed_forces`. Gradient run of `InsideInfluence`:
   `projects_not_fixed`, `projects_fixed_iff`. Content step: `contentStep_eq_self_iff`,
   `FollowsContentHeld`, `content_not_fixed`, `sameCells_not_followsContent`. Orient step:
   `orientStep_eq_self_iff`, `orient_not_fixed`. Aim law: `aimBy_eq_self`, `aim_not_fixed`,
   `aim_fixed_forces`. The signal-noise exhibit: `noise_run_not_fixed`.
-/

namespace ObeliskV1.FixedPlaces

open ObeliskV1 ObeliskV1.Interior Set Filter Topology

noncomputable section

/-! ## 1. The encoding -/

/-- ADDED candidate encoding, adopts nothing. **Cells as fixed places** (Will: [the owner's words; kept in the source repository]): one place per label, with no moment argument; the labels present at each moment; every
place on or outside the cone (`Place.Outside`, CURRENT-POSITION line 25 after TC-034) and below
A's level (W-020). -/
structure FixedCells (Label M : Type*) where
  place : Label → Place
  present : M → Set Label
  outside : ∀ l, (place l).Outside
  height_lt_one : ∀ l, (place l).height < 1

/-- ADDED candidate encoding, adopts nothing. A cell placement is **fixed** when no label's place
depends on the moment. -/
def IsFixed {Label M : Type*} (C : Cells Label M) : Prop := ∀ l s s', C.place l s = C.place l s'

variable {Label M : Type*}

/-- Two cell placements with the same places and presence are equal. -/
theorem cells_ext {C C' : Cells Label M} (hp : C.place = C'.place)
    (hs : C.present = C'.present) : C = C' := by
  cases C; cases C'; simp only at hp hs; subst hp hs; rfl

namespace FixedCells

variable (F : FixedCells Label M)

theorem ext' {F F' : FixedCells Label M} (hp : F.place = F'.place)
    (hs : F.present = F'.present) : F = F' := by
  cases F; cases F'; simp only at hp hs; subst hp hs; rfl

/-- ADDED candidate encoding, adopts nothing. The fixed cells as a `Cells` placement: the place of
`l` at every moment is `F.place l`. -/
def toCells : Cells Label M where
  place l _ := F.place l
  present := F.present
  outside l _ := F.outside l
  height_lt_one l _ := F.height_lt_one l

@[simp] theorem toCells_place (l : Label) (s : M) : F.toCells.place l s = F.place l := rfl
@[simp] theorem toCells_present (s : M) : F.toCells.present s = F.present s := rfl

theorem toCells_isFixed : IsFixed F.toCells := fun _ _ _ => rfl

/-- ADDED candidate encoding, adopts nothing. A fixed `Cells` placement read as fixed cells, at an
arbitrary moment (any moment gives the same places). -/
def ofCells [Nonempty M] (C : Cells Label M) : FixedCells Label M where
  place l := C.place l (Classical.arbitrary M)
  present := C.present
  outside l := C.outside l _
  height_lt_one l := C.height_lt_one l _

theorem toCells_ofCells [Nonempty M] {C : Cells Label M} (h : IsFixed C) :
    (ofCells C).toCells = C :=
  cells_ext (funext fun l => funext fun s => h l _ s) rfl

theorem ofCells_toCells [Nonempty M] : ofCells F.toCells = F := ext' rfl rfl

end FixedCells

open FixedCells

/-- **A `Cells` placement is fixed exactly when it is fixed cells.** Both directions, for every
type of moments (an empty one included). -/
theorem isFixed_iff_exists (C : Cells Label M) :
    IsFixed C ↔ ∃ F : FixedCells Label M, F.toCells = C := by
  constructor
  · intro h
    by_cases hM : Nonempty M
    · have := hM
      exact ⟨ofCells C, toCells_ofCells h⟩
    · refine ⟨⟨fun _ => SlideLaw.restCell, C.present, fun _ => SlideLaw.restCell_isCell.1,
        fun _ => SlideLaw.restCell_isCell.2⟩,
        cells_ext (funext fun _ => funext fun s => (hM ⟨s⟩).elim) rfl⟩
  · rintro ⟨F, rfl⟩
    exact F.toCells_isFixed

/-- **The same, as a constant place**: a placement is fixed iff some one place per label is the
cell's place at every moment. -/
theorem isFixed_iff_const (C : Cells Label M) :
    IsFixed C ↔ ∃ p : Label → Place, ∀ l s, C.place l s = p l := by
  constructor
  · intro h
    obtain ⟨F, rfl⟩ := (isFixed_iff_exists C).1 h
    exact ⟨F.place, fun _ _ => rfl⟩
  · rintro ⟨p, hp⟩ l s s'
    rw [hp, hp]

/-- ADDED candidate encoding, adopts nothing. For a nonempty clock, fixed cells and fixed `Cells`
placements are the same thing. -/
def fixedEquiv [Nonempty M] : FixedCells Label M ≃ {C : Cells Label M // IsFixed C} where
  toFun F := ⟨F.toCells, F.toCells_isFixed⟩
  invFun C := ofCells C.1
  left_inv F := F.ofCells_toCells
  right_inv C := Subtype.ext (toCells_ofCells C.2)

/-! ### Inside the cylinder (W-088) -/

/-- ADDED candidate encoding, adopts nothing. **Fixed cells of the model**: fixed cells every one
of which is within distance 1 of the axis, inside the cylinder (Will's ruling W-088; the Lean form
`InWall` is the earlier modules').
(TC-037, 2026-11-11, agent-written, tracker #135: no longer a ruling; Will: [the owner's words; kept in the source repository] (W-092). The field `inside_wall` is an assumption of the results that use it, not a rule of
the model; see the module header.) -/
structure FixedModelCells (Label M : Type*) extends FixedCells Label M where
  inside_wall : ∀ l, (place l).axisDist ≤ 1

/-- ADDED candidate encoding, adopts nothing. Fixed model cells as model cells. -/
def FixedModelCells.toModelCells (F : FixedModelCells Label M) :
    CylinderModel.ModelCells Label M :=
  ⟨F.toFixedCells.toCells, fun l _ => F.inside_wall l⟩

theorem modelCells_ext {C C' : CylinderModel.ModelCells Label M}
    (h : C.toCells = C'.toCells) : C = C' := by
  cases C; cases C'; simp only at h; subst h; rfl

/-- **A model placement is fixed exactly when it is fixed model cells.** -/
theorem modelCells_isFixed_iff (C : CylinderModel.ModelCells Label M) :
    IsFixed C.toCells ↔ ∃ F : FixedModelCells Label M, F.toModelCells = C := by
  constructor
  · intro h
    by_cases hM : Nonempty M
    · have := hM
      exact ⟨⟨ofCells C.toCells, fun l => C.inside_wall l _⟩,
        modelCells_ext (toCells_ofCells h)⟩
    · refine ⟨⟨⟨fun _ => SlideLaw.restCell, C.present, fun _ => SlideLaw.restCell_isCell.1,
        fun _ => SlideLaw.restCell_isCell.2⟩, fun _ => CylinderModel.restCell_inWall.2⟩,
        modelCells_ext (cells_ext (funext fun _ => funext fun s => (hM ⟨s⟩).elim) rfl)⟩
  · rintro ⟨F, rfl⟩
    exact F.toFixedCells.toCells_isFixed

/-- Every fixed model cell's point lies in the cylinder. -/
theorem FixedModelCells.toPoint_mem_cylinder (F : FixedModelCells Label M) (l : Label) :
    toPoint (F.place l) ∈ cylinder :=
  CylinderModel.InWall.toPoint_mem_cylinder ⟨⟨F.outside l, F.height_lt_one l⟩, F.inside_wall l⟩

/-! ## 2. What a fixed place carries -/

/-- ADDED candidate encoding, adopts nothing. **Fixed cells with a state of expression.** Each
label carries, at each moment, a value `exprState l s` of an arbitrary type `E`. Nothing about it
is decided: no law, no range, no relation to the place, to presence, to activation (L2) or to
anything else. His statements of 2026-11-10, not rulings: "charge", "akin to "expression"", and
"okay we should instead of "fills" be thinking of cells in terms of the state of their expression.
e.g. magnitude of expression, gradient, things along these line (for example, these words aren't
a ruling)". "Magnitude" and "gradient" are his examples only, not adopted names; the type `E` is
left open on purpose. -/
structure FixedCellsWithState (Label M E : Type*) extends FixedCells Label M where
  exprState : Label → M → E

/-- ADDED, illustration only, adopts nothing: the instance `E = ℝ` (for instance a magnitude, one
of his examples). Nothing in this file is proved about it or depends on choosing it. -/
abbrev MagnitudeIllustration (Label M : Type*) := FixedCellsWithState Label M ℝ

/-- ADDED candidate encoding, adopts nothing. Fixed cells given a state record. -/
def withState {E : Type*} (F : FixedCells Label M) (σ : Label → M → E) :
    FixedCellsWithState Label M E :=
  ⟨F, σ⟩

/-- **No law: every state record is allowed** on any fixed cells. -/
theorem exists_withState {E : Type*} (F : FixedCells Label M) (σ : Label → M → E) :
    ∃ G : FixedCellsWithState Label M E, G.toFixedCells = F ∧ G.exprState = σ :=
  ⟨withState F σ, rfl, rfl⟩

/-- **The configuration never reads the state**: two state records on the same fixed cells give
the same cell placement. -/
theorem toCells_withState {E : Type*} (F : FixedCells Label M) (σ σ' : Label → M → E) :
    (withState F σ).toFixedCells.toCells = (withState F σ').toFixedCells.toCells := rfl

/-! ## 3. The configuration of fixed cells -/

namespace FixedCells

variable (F : FixedCells Label M)

/-- The configuration at a moment is the image of the present labels under one fixed map. -/
theorem placesAt_eq (s : M) :
    F.toCells.placesAt s = (fun l => toPoint (F.place l)) '' F.present s := rfl

/-- **Same presence, same configuration.** -/
theorem placesAt_eq_of_present_eq {s s' : M} (h : F.present s = F.present s') :
    F.toCells.placesAt s = F.toCells.placesAt s' := by
  rw [placesAt_eq, placesAt_eq, h]

theorem placesAt_mono {s s' : M} (h : F.present s ⊆ F.present s') :
    F.toCells.placesAt s ⊆ F.toCells.placesAt s' :=
  Set.image_mono h

/-- The accounted interior's share at a moment depends on presence alone. -/
theorem iotaE_eq_of_present_eq {s s' : M} (h : F.present s = F.present s') :
    iotaE (F.toCells.placesAt s) = iotaE (F.toCells.placesAt s') := by
  rw [F.placesAt_eq_of_present_eq h]

/-- More present cells, at least the share: with places fixed, the share can fall only when some
cell ceases. -/
theorem iotaE_mono_present {s s' : M} (h : F.present s ⊆ F.present s') :
    iotaE (F.toCells.placesAt s) ≤ iotaE (F.toCells.placesAt s') :=
  iotaE_mono (F.placesAt_mono h)

theorem not_drewIn (s₀ s₁ : M) (l : Label) : ¬ F.toCells.DrewIn s₀ s₁ l := lt_irrefl _
theorem not_drewOut (s₀ s₁ : M) (l : Label) : ¬ F.toCells.DrewOut s₀ s₁ l := lt_irrefl _
theorem not_tiltRose (s₀ s₁ : M) (l : Label) : ¬ F.toCells.TiltRose s₀ s₁ l := lt_irrefl _
theorem not_tiltFell (s₀ s₁ : M) (l : Label) : ¬ F.toCells.TiltFell s₀ s₁ l := lt_irrefl _
theorem not_turned (s₀ s₁ : M) (l : Label) : ¬ F.toCells.Turned s₀ s₁ l := fun h => h rfl

/-- With fixed places, a growth event (departure sense) is exactly an appearance. -/
theorem growthEventDep_iff (s₀ s₁ : M) :
    F.toCells.GrowthEventDep s₀ s₁ ↔ ∃ l, F.toCells.Appeared s₀ s₁ l := by
  unfold Cells.GrowthEventDep
  constructor
  · rintro (h | ⟨l, -, h⟩)
    · exact h
    · exact absurd h (F.not_drewOut _ _ _)
  · exact Or.inl

/-- With fixed places, a shrink event (departure sense) is exactly a cessation. -/
theorem shrinkEventDep_iff (s₀ s₁ : M) :
    F.toCells.ShrinkEventDep s₀ s₁ ↔ ∃ l, F.toCells.Ceased s₀ s₁ l := by
  unfold Cells.ShrinkEventDep
  constructor
  · rintro (h | ⟨l, -, h⟩)
    · exact h
    · exact absurd h (F.not_drewIn _ _ _)
  · exact Or.inl

theorem growthEventTilt_iff (s₀ s₁ : M) :
    F.toCells.GrowthEventTilt s₀ s₁ ↔ ∃ l, F.toCells.Appeared s₀ s₁ l := by
  unfold Cells.GrowthEventTilt
  constructor
  · rintro (h | ⟨l, -, h⟩)
    · exact h
    · exact absurd h (F.not_tiltRose _ _ _)
  · exact Or.inl

theorem shrinkEventTilt_iff (s₀ s₁ : M) :
    F.toCells.ShrinkEventTilt s₀ s₁ ↔ ∃ l, F.toCells.Ceased s₀ s₁ l := by
  unfold Cells.ShrinkEventTilt
  constructor
  · rintro (h | ⟨l, -, h⟩)
    · exact h
    · exact absurd h (F.not_tiltFell _ _ _)
  · exact Or.inl

/-! ## 4. Identity across moments (W-026 withdrawn) -/

/-- **The label is the place**: a fixed cell is at the same place at every two moments, so the
October question whether a turned or raised cell is the "same cell" does not arise. -/
theorem place_every_moment (l : Label) (s s' : M) :
    F.toCells.place l s = F.toCells.place l s' := rfl

/-- **If distinct labels have distinct points** (a hypothesis; whether two cells may share a place
is not decided), a point names its label, whatever the moments. -/
theorem label_eq_of_pt_eq (hinj : Function.Injective fun l => toPoint (F.place l))
    {l l' : Label} {s s' : M} (h : F.toCells.pt l s = F.toCells.pt l' s') : l = l' :=
  hinj h

/-- **Under the same hypothesis, the configuration determines presence**: two moments with the
same configuration have the same cells present. -/
theorem placesAt_eq_iff (hinj : Function.Injective fun l => toPoint (F.place l)) {s s' : M} :
    F.toCells.placesAt s = F.toCells.placesAt s' ↔ F.present s = F.present s' :=
  ⟨fun h => Set.image_injective.2 hinj h, F.placesAt_eq_of_present_eq⟩

end FixedCells

/-! ## 5. Results that survive: today's witnesses and records on fixed histories -/

theorem twoCells_isFixed : IsFixed Factspace.twoCells := fun _ _ _ => rfl

theorem twoCellsModel_isFixed : IsFixed CylinderModel.twoCellsModel.toCells := fun _ _ _ => rfl

theorem standModel_isFixed (Label : Type*) :
    IsFixed (PersuasionCoupling.standModel Label).toCells := fun _ _ _ => rfl

theorem sameCells_isFixed : IsFixed ContentLink.sameCells := fun _ _ _ => rfl

/-- Two labels at one place: fixed cells need not have distinct places. -/
theorem sameCells_not_injective :
    ¬ Function.Injective fun l => ContentLink.sameCells.place l 0 := by
  intro h
  exact Bool.false_ne_true (h rfl)

section Records

variable {V : Type*}

/-- ADDED candidate encoding, adopts nothing. **A stale factspace record carried to any fixed
history** (`StaleFactspace.transport`; every field unchanged). -/
def staleOver {C : Cells Label ℕ} (S : Factspace.StaleFactspace C V) (F : FixedCells Label ℕ) :
    Factspace.StaleFactspace F.toCells V :=
  S.transport F.toCells

theorem staleOver_held {C : Cells Label ℕ} (S : Factspace.StaleFactspace C V)
    (F : FixedCells Label ℕ) : (staleOver S F).held = S.held := rfl

theorem staleOver_persuaded {C : Cells Label ℕ} (S : Factspace.StaleFactspace C V)
    (F : FixedCells Label ℕ) : (staleOver S F).persuaded = S.persuaded := rfl

/-- Over any fixed history, any version sequence, forward current index and persuasion predicate
give a stale factspace (`StaleFactspace.exists_over` at a fixed history). -/
theorem stale_exists_over_fixed (F : FixedCells Label ℕ) (version : ℕ → V) (cur : ℕ → ℕ)
    (hcur : Monotone cur) (persuaded : Label → ℕ → Prop) :
    ∃ S : Factspace.StaleFactspace F.toCells V,
      S.version = version ∧ S.cur = cur ∧ S.persuaded = persuaded :=
  Factspace.exists_over F.toCells version cur hcur persuaded

/-- ADDED candidate encoding, adopts nothing. **A persuasion record carried to any fixed
history** (`PersuasionLaw.transport`). -/
def persuasionOver {C : Cells Label ℕ} {S : Factspace.StaleFactspace C V} {g : ℝ → ℝ → ℝ}
    (P : PersuasionCoupling.PersuasionLaw S g) (F : FixedCells Label ℕ) :
    PersuasionCoupling.PersuasionLaw (staleOver S F) g :=
  P.transport F.toCells

/-- On any fixed model cells, any persuadabilities and reaches carry a persuasion law
(`PersuasionCoupling.exists_over` at a fixed history). -/
theorem persuasion_exists_over_fixed (g : ℝ → ℝ → ℝ) (F : FixedModelCells Label ℕ)
    (version : ℕ → V) (cur : ℕ → ℕ) (hcur : Monotone cur) (π : Label → ℕ → ℝ)
    (hπ : ∀ l n, π l n ∈ Icc (0 : ℝ) 1) (w : Label → Label → ℕ → ℝ)
    (hw : ∀ j i n, 0 ≤ w j i n) :
    ∃ (S : Factspace.StaleFactspace F.toModelCells.toCells V)
      (P : PersuasionCoupling.PersuasionLaw S g), P.π = π ∧ P.w = w ∧
        S.version = version ∧ S.cur = cur :=
  PersuasionCoupling.exists_over F.toModelCells version cur hcur π hπ w hw

/-- A signal law on a record holds on the record carried to any other history, fixed ones
included. -/
theorem followsSignal_transport {σ : Type*} {C : Cells Label ℕ}
    {S : Factspace.StaleFactspace C V} {i j : Label} {upd : ℕ → ℕ → σ → ℕ}
    {enc : ℕ → ℕ → σ} (h : SignalNoise.FollowsSignal S i j upd enc) (C' : Cells Label ℕ) :
    SignalNoise.FollowsSignal (S.transport C') i j upd enc := h

/-- For a fixed cell, admission by the version it holds is the dual of that version's facts at
its one place. -/
theorem admittedHeld_fixed (F : FixedCells Label ℕ) (S : Factspace.StaleFactspace F.toCells V)
    (facts : V → Set Point) (l : Label) (n : ℕ) :
    InsideToOutside.AdmittedHeld S facts l n ↔
      InsideToOutside.Admits (facts (S.version (S.held l n))) (F.place l) := Iff.rfl

/-- **On a fixed place, admission by the held version changes only after persuasion.** If a fixed
cell's admission by the version it holds differs between moments `a ≤ b`, the cell was persuaded
at some moment in `[a, b)`. -/
theorem admittedHeld_change_needs_persuasion (F : FixedCells Label ℕ)
    (S : Factspace.StaleFactspace F.toCells V) (facts : V → Set Point) (l : Label) {a b : ℕ}
    (hab : a ≤ b)
    (h : ¬ (InsideToOutside.AdmittedHeld S facts l a ↔ InsideToOutside.AdmittedHeld S facts l b)) :
    ∃ k, a ≤ k ∧ k < b ∧ S.persuaded l k := by
  refine S.exists_persuaded_of_held_ne hab fun e => h ?_
  rw [admittedHeld_fixed, admittedHeld_fixed, e]

/-- A fixed cell never persuaded keeps its admission by the version it holds at every moment. -/
theorem admittedHeld_const_of_never_persuaded (F : FixedCells Label ℕ)
    (S : Factspace.StaleFactspace F.toCells V) (facts : V → Set Point) {l : Label}
    (hq : ∀ n, ¬ S.persuaded l n) (n : ℕ) :
    InsideToOutside.AdmittedHeld S facts l n ↔ InsideToOutside.AdmittedHeld S facts l 0 := by
  rw [admittedHeld_fixed, admittedHeld_fixed, S.held_eq_start_of_never_persuaded hq n]

/-- The content form: admission of a fixed cell by the contents of the version it holds changes
only after persuasion. -/
theorem cAdmittedHeld_change_needs_persuasion {ι : Type*} [Fintype ι] (F : FixedCells Label ℕ)
    (S : Factspace.StaleFactspace F.toCells V) (q : ι → Point) (weights : V → ι → ℝ) (l : Label)
    {a b : ℕ} (hab : a ≤ b)
    (h : ¬ (ContentLink.CAdmittedHeld S q weights l a ↔ ContentLink.CAdmittedHeld S q weights l b)) :
    ∃ k, a ≤ k ∧ k < b ∧ S.persuaded l k := by
  refine S.exists_persuaded_of_held_ne hab fun e => h ?_
  show ContentLink.CAdmits q (weights (S.version (S.held l a))) (F.place l) ↔
    ContentLink.CAdmits q (weights (S.version (S.held l b))) (F.place l)
  rw [e]

theorem cAdmittedHeld_const_of_never_persuaded {ι : Type*} [Fintype ι] (F : FixedCells Label ℕ)
    (S : Factspace.StaleFactspace F.toCells V) (q : ι → Point) (weights : V → ι → ℝ) {l : Label}
    (hq : ∀ n, ¬ S.persuaded l n) (n : ℕ) :
    ContentLink.CAdmittedHeld S q weights l n ↔ ContentLink.CAdmittedHeld S q weights l 0 := by
  show ContentLink.CAdmits q (weights (S.version (S.held l n))) (F.place l) ↔
    ContentLink.CAdmits q (weights (S.version (S.held l 0))) (F.place l)
  rw [S.held_eq_start_of_never_persuaded hq n]

end Records

/-- §2a's pairing read from both sides holds for fixed cells at every moment
(`InsideToOutside.cells_accord_iff` at a fixed history). -/
theorem fixed_accord_iff (F : FixedCells Label M) (s : M) {G : Set Point} (hG : G ⊆ cone) :
    F.toCells.placesAt s ⊆ InsideToOutside.factDual G ↔
      G ⊆ exprInterior (F.toCells.placesAt s) :=
  InsideToOutside.cells_accord_iff F.toCells s hG

/-- **Under accumulating facts, a fixed cell once excluded stays excluded.** -/
theorem fixed_excluded_stays {Fa : ℕ → Set Point} (hF : Monotone Fa) (P : Place) {n m : ℕ}
    (hnm : n ≤ m) (h : toPoint P ∉ FactSaturation.admitted (Fa n)) :
    toPoint P ∉ FactSaturation.admitted (Fa m) :=
  fun hm => h (FactSaturation.admitted_antitone hF hnm hm)

/-- **A fixed place is either admitted at every event, or excluded from some event on.** -/
theorem fixed_admission_dichotomy {Fa : ℕ → Set Point} (hF : Monotone Fa) (P : Place) :
    (∀ n, toPoint P ∈ FactSaturation.admitted (Fa n)) ∨
      ∃ N, ∀ m, N ≤ m → toPoint P ∉ FactSaturation.admitted (Fa m) := by
  by_cases h : ∀ n, toPoint P ∈ FactSaturation.admitted (Fa n)
  · exact Or.inl h
  · push Not at h
    obtain ⟨N, hN⟩ := h
    exact Or.inr ⟨N, fun m hm => fixed_excluded_stays hF P hm hN⟩

namespace FixedCells

variable (F : FixedCells Label M)

theorem departure_const (l : Label) (s s' : M) :
    (F.toCells.place l s).departure = (F.toCells.place l s').departure := rfl

theorem relDepCone_const (l : Label) (s s' : M) :
    DepartureMeasures.relDepCone (F.toCells.place l s) =
      DepartureMeasures.relDepCone (F.toCells.place l s') := rfl

theorem relDepRoom_const (l : Label) (s s' : M) :
    DepartureMeasures.relDepRoom (F.toCells.place l s) =
      DepartureMeasures.relDepRoom (F.toCells.place l s') := rfl

theorem pot_const (c : InsideInfluence.Candidate) (l : Label) (s s' : M) :
    c.pot (F.toCells.place l s) = c.pot (F.toCells.place l s') := rfl

end FixedCells

theorem FixedModelCells.relDepRoom_mem (F : FixedModelCells Label M) (l : Label) :
    DepartureMeasures.relDepRoom (F.place l) ∈ Icc (0 : ℝ) 1 :=
  DepartureMeasures.relDepRoom_mem ⟨⟨F.outside l, F.height_lt_one l⟩, F.inside_wall l⟩

/-! ## 6. Motion laws read in the label-to-place frame

Every result here is about one frame only: a history in which each label has a place. In that
frame a law that moves a place is never a fixed history. This does not refute the laws: Will said
calling cells fixed is, [the owner's words; kept in the source repository], a coordinate transformation (ledger
`dec-20261110-fixed-is-coordinate-transformation`), and `ConeField` §4 proves that the same
histories are, at fixed places, an occupancy following the carried-over law (`followsStep_iff_occ`,
for the slide and the content step). `Label` and `present` are occupant bookkeeping: by his
correction (`dec-20261110-expression-sits-cell-is-unit`) the cell is the unit of space and
expression is what sits in it, so a label is closer to what sits than to the cell. -/

/-- ADDED candidate encoding, adopts nothing. **A generic step law**: presence never changes and
each present cell's next place is `step l n` of its present place. -/
def FollowsStep (step : Label → ℕ → Place → Place) (C : Cells Label ℕ) : Prop :=
  ∀ n, C.present (n + 1) = C.present n ∧
    ∀ l ∈ C.present n, C.place l (n + 1) = step l n (C.place l n)

/-- **Fixed cells follow a step law exactly when every step leaves every present cell where it
is.** -/
theorem fixed_followsStep_iff (step : Label → ℕ → Place → Place) (F : FixedCells Label ℕ) :
    FollowsStep step F.toCells ↔ (∀ n, F.present (n + 1) = F.present n) ∧
      ∀ n, ∀ l ∈ F.present n, step l n (F.place l) = F.place l :=
  ⟨fun h => ⟨fun n => (h n).1, fun n l hl => ((h n).2 l hl).symm⟩,
    fun h n => ⟨h.1 n, fun l hl => (h.2 n l hl).symm⟩⟩

/-- **A step law that moves some present cell is never a fixed history.** -/
theorem not_fixed_of_moves {step : Label → ℕ → Place → Place} {C : Cells Label ℕ}
    (h : FollowsStep step C) {l : Label} {n : ℕ} (hl : l ∈ C.present n)
    (hm : step l n (C.place l n) ≠ C.place l n) : ¬ IsFixed C := fun hfix =>
  hm (((h n).2 l hl).symm.trans (hfix l (n + 1) n))

/-! ### The slide (`SlideLaw`) -/

theorem followsSlide_iff_step {C : Cells Label ℕ} {rate : Label → ℕ → ℝ} :
    SlideLaw.FollowsSlide C rate ↔ FollowsStep (fun l n => SlideLaw.slideBy (rate l n)) C :=
  Iff.rfl

/-- A slide in range leaves a place where it is exactly at rate 0 or on the surface. -/
theorem slideBy_eq_self_iff {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) (P : Place) :
    SlideLaw.slideBy r P = P ↔ r = 0 ∨ P.departure = 0 := by
  constructor
  · intro h
    have hd := congrArg Place.departure h
    rw [SlideLaw.slideBy_departure hr] at hd
    have : r * P.departure = 0 := by linear_combination -hd
    exact mul_eq_zero.1 this
  · rintro (rfl | hd)
    · exact SlideLaw.slideBy_zero P
    · refine VersionCandidates.place_ext (SlideLaw.slideBy_height r P)
        (SlideLaw.slideBy_direction r P) ?_
      have h1 := SlideLaw.slideBy_departure hr P
      rw [hd, mul_zero] at h1
      unfold Place.departure coneRadius at h1 hd
      rw [SlideLaw.slideBy_height] at h1
      linarith

/-- **A slide with a positive rate on a present cell off the surface is never a fixed history.** -/
theorem slide_not_fixed_at {C : Cells Label ℕ} {rate : Label → ℕ → ℝ}
    (h : SlideLaw.FollowsSlide C rate) {l : Label} {n : ℕ} (hl : l ∈ C.present n)
    (hr : rate l n ∈ Ioc (0 : ℝ) 1) (hd : 0 < (C.place l n).departure) : ¬ IsFixed C := by
  refine not_fixed_of_moves (followsSlide_iff_step.1 h) hl fun e => ?_
  rcases (slideBy_eq_self_iff (Ioc_subset_Icc_self hr) _).1 e with h0 | h0
  · exact hr.1.ne' h0
  · exact hd.ne' h0

/-- **`slide_not_fixed`.** A slide run in which a cell present at the start and off the surface
has some rate in `(0, 1]` is never a fixed-cell history. -/
theorem slide_not_fixed {C : Cells Label ℕ} {rate : Label → ℕ → ℝ}
    (h : SlideLaw.FollowsSlide C rate) {l : Label} (hl : l ∈ C.present 0)
    (hd : 0 < (C.place l 0).departure) (hr : ∃ n, rate l n ∈ Ioc (0 : ℝ) 1) : ¬ IsFixed C := by
  intro hfix
  obtain ⟨n, hn⟩ := hr
  refine slide_not_fixed_at h (h.mem_present hl n) hn ?_ hfix
  rw [hfix l n 0]; exact hd

/-- **The only fixed histories the slide admits never move**: with rates in `[0, 1]`, fixed cells
follow the slide iff presence never changes and every present cell has rate 0 or sits on the
surface. -/
theorem slide_fixed_iff (F : FixedCells Label ℕ) {rate : Label → ℕ → ℝ}
    (hr : ∀ l n, rate l n ∈ Icc (0 : ℝ) 1) :
    SlideLaw.FollowsSlide F.toCells rate ↔ (∀ n, F.present (n + 1) = F.present n) ∧
      ∀ n, ∀ l ∈ F.present n, rate l n = 0 ∨ (F.place l).departure = 0 := by
  rw [followsSlide_iff_step, fixed_followsStep_iff]
  exact and_congr_right fun _ =>
    forall_congr' fun n => forall₂_congr fun l _ => slideBy_eq_self_iff (hr l n) _

/-! ### The gated slide (`GatedSlide`) -/

/-- **A gated slide whose gate and uptake are open on a present cell off the surface is never a
fixed history.** -/
theorem gated_not_fixed {G : GatedSlide.GateInputs Label} {C : Cells Label ℕ}
    {π : Label → ℕ → ℝ} (hG : G.Admissible) (h : GatedSlide.FollowsGated G C π)
    (h0 : ∀ l, π l 0 ∈ Icc (0 : ℝ) 1) {l : Label} {n : ℕ} (hl : l ∈ C.present n)
    (hpos : 0 < GatedSlide.gateRate G π l n) (hd : 0 < (C.place l n).departure) :
    ¬ IsFixed C :=
  slide_not_fixed_at h.toSlide hl ⟨hpos, (h.rate_mem hG h0 l n).2⟩ hd

/-- **Fixed cells under the gated slide**: every present cell has a closed gate or no uptake at
every moment, or sits on the surface. -/
theorem gated_fixed_forces {G : GatedSlide.GateInputs Label} {F : FixedCells Label ℕ}
    {π : Label → ℕ → ℝ} (hG : G.Admissible) (h : GatedSlide.FollowsGated G F.toCells π)
    (h0 : ∀ l, π l 0 ∈ Icc (0 : ℝ) 1) (n : ℕ) {l : Label} (hl : l ∈ F.present n) :
    GatedSlide.gateRate G π l n = 0 ∨ (F.place l).departure = 0 :=
  (slideBy_eq_self_iff (h.rate_mem hG h0 l n) _).1 (((h.toSlide n).2 l hl).symm)

/-! ### The gradient run of `InsideInfluence` -/

/-- **A gradient-type run that lowers a nonzero potential at a nonzero rate is never a fixed
history.** -/
theorem projects_not_fixed {V : Type*} {Φ : ℕ → InsideInfluence.Potential}
    {rate : Label → ℕ → ℝ} {C : Cells Label ℕ} {S : Factspace.StaleFactspace C V}
    (h : InsideInfluence.FollowsProjects Φ rate C S) {l : Label} {n : ℕ} (hl : l ∈ C.present n)
    (hr : rate l n ≠ 0) (hΦ : Φ (S.held l n) (C.place l n) ≠ 0) : ¬ IsFixed C := by
  intro hfix
  have e := (h n).2 l hl
  rw [hfix l (n + 1) n] at e
  have : rate l n * Φ (S.held l n) (C.place l n) = 0 := by linear_combination e
  rcases mul_eq_zero.1 this with h1 | h1
  · exact hr h1
  · exact hΦ h1

/-- **The only fixed histories it admits never move**: fixed cells follow it iff presence never
changes and, at every moment, each present cell has rate 0 or its held version's potential
vanishes at its place. -/
theorem projects_fixed_iff {V : Type*} {Φ : ℕ → InsideInfluence.Potential}
    {rate : Label → ℕ → ℝ} (F : FixedCells Label ℕ) (S : Factspace.StaleFactspace F.toCells V) :
    InsideInfluence.FollowsProjects Φ rate F.toCells S ↔
      (∀ n, F.present (n + 1) = F.present n) ∧
        ∀ n, ∀ l ∈ F.present n, rate l n * Φ (S.held l n) (F.place l) = 0 := by
  constructor
  · intro h
    refine ⟨fun n => (h n).1, fun n l hl => ?_⟩
    have e : Φ (S.held l n) (F.place l) = (1 - rate l n) * Φ (S.held l n) (F.place l) :=
      (h n).2 l hl
    linear_combination e
  · intro h n
    refine ⟨h.1 n, fun l hl => ?_⟩
    show Φ (S.held l n) (F.place l) = (1 - rate l n) * Φ (S.held l n) (F.place l)
    linear_combination (h.2 n l hl)

/-! ### The content step (`ContentLink`) and the orient step (`InsideToOutside`) -/

/-- A content step in range leaves a place where it is exactly when the version admits it, or at
rate 0, or on the surface. -/
theorem contentStep_eq_self_iff (R : InsideInfluence.Plane × ℝ) {r : ℝ}
    (hr : r ∈ Icc (0 : ℝ) 1) (P : Place) :
    ContentLink.contentStep R r P = P ↔
      toPoint P ∈ ContentLink.halfDual R ∨ r = 0 ∨ P.departure = 0 := by
  by_cases h : toPoint P ∈ ContentLink.halfDual R
  · simp [ContentLink.contentStep_of_mem h, h]
  · rw [ContentLink.contentStep_of_not h, slideBy_eq_self_iff hr]
    simp [h]

/-- ADDED candidate encoding, adopts nothing. **The content step as a law on cells** (the
module's `stepHeld` taken at every moment): each present cell takes one content step by the
contents of the version it holds, on the fixed fact places `q`. `ContentLink` states the step only;
joining it into a law is the agent's. -/
def FollowsContentHeld {V ι : Type*} [Fintype ι] {C : Cells Label ℕ}
    (S : Factspace.StaleFactspace C V) (q : ι → Point) (weights : V → ι → ℝ) (r : ℝ) : Prop :=
  FollowsStep (fun l n => ContentLink.contentStep
    (ContentLink.resultant q (weights (S.version (S.held l n)))) r) C

/-- **A content run that excludes a present cell off the surface, at a positive rate, is never a
fixed history.** -/
theorem content_not_fixed {V ι : Type*} [Fintype ι] {C : Cells Label ℕ}
    {S : Factspace.StaleFactspace C V} {q : ι → Point} {weights : V → ι → ℝ} {r : ℝ}
    (h : FollowsContentHeld S q weights r) (hr : r ∈ Ioc (0 : ℝ) 1) {l : Label} {n : ℕ}
    (hl : l ∈ C.present n)
    (hx : ¬ ContentLink.CAdmittedHeld S q weights l n) (hd : 0 < (C.place l n).departure) :
    ¬ IsFixed C := by
  refine not_fixed_of_moves h hl fun e => ?_
  rcases (contentStep_eq_self_iff _ (Ioc_subset_Icc_self hr) _).1 e with h0 | h0 | h0
  · exact hx h0
  · exact hr.1.ne' h0
  · exact hd.ne' h0

/-- **The witness cells of `same_place_versions_move_differently` are fixed and do not follow the
content law**: on `sameCells` with the record `sameSF` and contents `wVer`, the up-to-date cell's
step moves it, so the law and the fixed placement are incompatible at every rate in `(0, 1]`. -/
theorem sameCells_not_followsContent {r : ℝ} (hr : r ∈ Ioc (0 : ℝ) 1) :
    ¬ FollowsContentHeld ContentLink.sameSF ContentLink.q2 ContentLink.wVer r := by
  intro h
  exact (ContentLink.same_place_versions_move_differently hr).2.2.2.2.2
    ((h 1).2 true (Set.mem_univ _)).symm

/-- The orient step leaves a place where it is exactly when the held facts admit it or the slide
leaves it. -/
theorem orientStep_eq_self_iff (G : Set Point) {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) (P : Place) :
    InsideToOutside.orientStep G r P = P ↔
      InsideToOutside.Admits G P ∨ r = 0 ∨ P.departure = 0 := by
  by_cases h : InsideToOutside.Admits G P
  · simp [InsideToOutside.orientStep_of_admits h, h]
  · rw [InsideToOutside.orientStep_of_not h, slideBy_eq_self_iff hr]
    simp [h]

/-- **An orient run that excludes a present cell off the surface, at a positive rate, is never a
fixed history** (the orient step taken as a step law, `facts` per held version). -/
theorem orient_not_fixed {V : Type*} {C : Cells Label ℕ} {S : Factspace.StaleFactspace C V}
    {facts : V → Set Point} {r : ℝ}
    (h : FollowsStep (fun l n => InsideToOutside.orientStep (facts (S.version (S.held l n))) r) C)
    (hr : r ∈ Ioc (0 : ℝ) 1) {l : Label} {n : ℕ} (hl : l ∈ C.present n)
    (hx : ¬ InsideToOutside.AdmittedHeld S facts l n) (hd : 0 < (C.place l n).departure) :
    ¬ IsFixed C := by
  refine not_fixed_of_moves h hl fun e => ?_
  rcases (orientStep_eq_self_iff _ (Ioc_subset_Icc_self hr) _).1 e with h0 | h0 | h0
  · exact hx h0
  · exact hr.1.ne' h0
  · exact hd.ne' h0

/-! ### The aim law (`VersionCandidates`) -/

/-- An aim step at a positive rate that leaves a place where it is has a target at the same height
and the same distance from the axis. -/
theorem aimBy_eq_self {r : ℝ} (hr : r ∈ Ioc (0 : ℝ) 1) {T P : Place}
    (h : VersionCandidates.aimBy r T P = P) :
    T.height = P.height ∧ T.axisDist = P.axisDist := by
  have h1 := congrArg Place.height h
  have h2 := congrArg Place.axisDist h
  rw [VersionCandidates.aimBy_height (Ioc_subset_Icc_self hr)] at h1
  rw [VersionCandidates.aimBy_axisDist (Ioc_subset_Icc_self hr)] at h2
  have e1 : r * (T.height - P.height) = 0 := by linear_combination h1
  have e2 : r * (T.axisDist - P.axisDist) = 0 := by linear_combination h2
  rcases mul_eq_zero.1 e1 with h | h
  · exact absurd h hr.1.ne'
  rcases mul_eq_zero.1 e2 with h' | h'
  · exact absurd h' hr.1.ne'
  exact ⟨by linarith, by linarith⟩

/-- **An aim run that steps a present cell at a positive rate toward a target at another height
or another distance from the axis is never a fixed history.** -/
theorem aim_not_fixed {V : Type*} {aim : ℕ → Label → Place} {rate : Label → ℕ → ℝ}
    {C : Cells Label ℕ} {S : Factspace.StaleFactspace C V}
    (h : VersionCandidates.FollowsAim aim rate C S) {l : Label} {n : ℕ} (hl : l ∈ C.present n)
    (hr : rate l n ∈ Ioc (0 : ℝ) 1)
    (hT : (aim (S.held l n) l).height ≠ (C.place l n).height ∨
      (aim (S.held l n) l).axisDist ≠ (C.place l n).axisDist) : ¬ IsFixed C := by
  intro hfix
  have e : VersionCandidates.aimBy (rate l n) (aim (S.held l n) l) (C.place l n) =
      C.place l n := by
    rw [← h.place_succ hl]; exact hfix l (n + 1) n
  obtain ⟨h1, h2⟩ := aimBy_eq_self hr e
  rcases hT with hT | hT
  · exact hT h1
  · exact hT h2

/-- **Fixed cells under the aim law**: every present cell stepping at a positive rate is aimed at
a target of its own height and distance from the axis. -/
theorem aim_fixed_forces {V : Type*} {aim : ℕ → Label → Place} {rate : Label → ℕ → ℝ}
    {F : FixedCells Label ℕ} {S : Factspace.StaleFactspace F.toCells V}
    (h : VersionCandidates.FollowsAim aim rate F.toCells S) {l : Label} {n : ℕ}
    (hl : l ∈ F.present n) (hr : rate l n ∈ Ioc (0 : ℝ) 1) :
    (aim (S.held l n) l).height = (F.place l).height ∧
      (aim (S.held l n) l).axisDist = (F.place l).axisDist :=
  aimBy_eq_self hr (h.place_succ hl).symm

/-! ### The signal-noise exhibit (`SignalNoise`) -/

/-- **The run of `noise_excites_opens_moves` is not a fixed history**: its cell's departure falls
at every moment. -/
theorem noise_run_not_fixed :
    ∃ (C : CylinderModel.ModelCells Unit ℕ) (π : Unit → ℕ → ℝ),
      (∀ vj, GatedSlide.FollowsGated (SignalNoise.noiseInputs vj) C.toCells π) ∧
        ¬ IsFixed C.toCells := by
  obtain ⟨C, π, hall, -, -, -, -, -, -, hfall, -, -⟩ := SignalNoise.noise_excites_opens_moves
  refine ⟨C, π, hall, fun hfix => ?_⟩
  have := hfall 0
  rw [hfix () (0 + 1) 0] at this
  exact lt_irrefl _ this

end

end ObeliskV1.FixedPlaces
