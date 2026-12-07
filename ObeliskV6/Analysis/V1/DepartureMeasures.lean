import ObeliskV6.Analysis.V1.Expressionspace

/-! **Carried into v6** from obelisk v1 (GitHub `obelisk-theory`), `theory/proofs/lean/Obelisk/DepartureMeasures.lean` at main `3a067ad6` (contained in obelisk-theory main `6eb1683`); Lean 4.34. Namespace `Obelisk` is renamed `ObeliskV1`; imports point here. Proofs unchanged except local fixes for Lean 4.36 and the Physlib Mathlib. Quotations of the owner inside comments are replaced by a marker; the words stay in the source repository. v1 has its own geometry; nothing here is stated on the primitives of `Obelisk/Primitives.lean`. Record labels (W-, TC-, R-, S-) are v1's. -/


/-!
# Two measures of [the owner's words; kept in the source repository] (work item 5)

**Note, 2026-11-11 (agent-written; Claude Code session 62d1a55c; TC-037, W-092; tracker #135).** The
cylinder is no longer part of the model. Will, replacing W-088: [the owner's words; kept in the source repository]
(W-092; `theory/changes/TC-037-no-cylinder.md`). Where text below calls the cylinder his ruling, an
invariant or the model, it records the status of 2026-11-10 and is kept as history. The cylinder
(the room `relDepRoom` measures against, and the `InWall` hypotheses) is an assumption of the
results that use it, not a rule of the model. The results stand as mathematics under that
assumption. For a point on or outside the cone, both arms of an agent's encoding of his statement of
the right-angle law (the predicate `RightAngleLaw.Law`, an ADDED candidate encoding; his statement
is a statement, not a ruling: ledger `dec-20261110-no-cylinder-only-right-angle-law`) reach the cone
exactly when the point is in `cylinder` (`RightAngleLaw.law_iff_cylinder`). A separate matter, not
about the cylinder bound: whether a cast from expressionspace onto the cone may land on "nothing"
stays unruled. Will, typed in another session and relayed verbatim (a ledger row, not an approval):
[the owner's words; kept in the source repository] (ledger
`dec-20261110-cast-landing-on-nothing-not-ruled`). [Note 2026-11-11 (agent-written, review of TC-037
#135): this quotation was moved here from beside the cylinder bound, which it is not about, and the
right-angle result is attributed to an agent's encoding of his statement, not to his statement.]
This note changes no statement, definition, field, name, import or proof.

work item 5, session 62d1a55c, 2026-11-10 (no tracker issue; run folder
`records/runs/20261110-departure-measures/`). Outside the build root; not imported by
`Obelisk.lean`.

## What is Will's

* (`dec-20261110-gradients-cone-is-project`): [the owner's words; kept in the source repository].
* On the two candidate measures put to him (`dec-20261110-relative-departure-empirical`): [the owner's words; kept in the source repository] **Neither measure is selected.**
* **The cylinder is his ruling** (`dec-20261110-cylinder-is-invariant`), verbatim: [the owner's words; kept in the source repository] (Ledger only; not yet in `theory/APPROVALS.jsonl` or `CURRENT-POSITION.md`.)
  [Stale, note of 2026-11-11 (agent-written; TC-037, tracker #135): W-088 was entered in
  `theory/APPROVALS.jsonl` and `CURRENT-POSITION.md` line 69 on 2026-11-10 (TC-033); on 2026-11-11
  W-092 ([the owner's words; kept in the source repository]) replaced it there (TC-037).] So
  the room the cylinder allows at each height is part of the model; whether the room measure is
  useful stays his [the owner's words; kept in the source repository]. Whether the cone's surface belongs to expressionspace
  stays open. [Note 2026-11-11 (agent-written, review of TC-037 #135): stale. Since W-092 the cylinder is not part
  of the model, so neither is the room it allows at each height; `relDepRoom` stays a quantity
  measured against the cylinder as a definition, and the sentence above records 2026-11-10.]

## What is the agent's

2026-11-10 (agent-written): both numbers are kept as quantities only. Will, on measures from A
(ledger `dec-20261110-measures-from-a-kept-no-meaning`): [the owner's words; kept in the source repository]. Neither is said here to measure
how departed a cell is, and neither imposes a constraint.

Both measures as written here and every theorem. Each definition is an **ADDED candidate encoding,
adopts nothing**; no drawing and no drawn volume is involved, so nothing here belongs to the
archived tent and envelope basis.

* `relDepCone P = d / (1 - h)`: departure over the cone's radius at the cell's height. It is
  `MoveKinds.relDep` (`relDepCone_eq_relDep`).
* `relDepRoom P = d / h`: departure over the room the cylinder allows at that height (the
  cylinder's radius 1 less the cone's radius `1 - h`).

## What is true, and a correction to the brief

For an in-wall cell at height `0 < h < 1`: `relDepRoom ∈ [0, 1]`, equal to 1 exactly on the wall
and 0 exactly on the surface. For a cell off the surface, the two numbers are equal exactly at
mid-height, the cone measure is larger above it and the room measure larger below it. At one height
both measures order cells as departure does. Across heights they can disagree, and whenever they
disagree the cone measure gives the **higher** cell the larger number and the room measure the
**lower** one; this happens for every pair of distinct heights in `(0, 1)`, with in-wall cells (for
instance two cells of equal positive departure).

The earlier brief's phrase [the owner's words; kept in the source repository] is ambiguous. Read
**per cell**, as a statement about which of the two numbers is larger, it is true and proved here:
above mid-height the cone number is the larger, below it the room number is (`room_lt_cone_of_gt`,
`cone_lt_room_of_lt`). Read as a statement about **ranking cells**, it is false: mid-height is not
the divide between pairs the measures rank alike and pairs they rank oppositely; that depends on
the two cells' heights relative to each other (`opposite_ranking_exists` covers pairs both above,
both below, or straddling mid-height).

**Height 0.** Lean's division gives `x / 0 = 0`, so `relDepRoom` is 0 at `h = 0` by convention; an
in-wall cell at `h = 0` has departure 0 anyway (`InWall.departure_eq_zero_of_height_zero`), so
both measures are 0 there (`measures_at_height_zero`).
-/

namespace ObeliskV1.DepartureMeasures

open Real ObeliskV1 ObeliskV1.Interior ObeliskV1.MoveKinds ObeliskV1.Expressionspace

noncomputable section

/-- ADDED candidate encoding, adopts nothing: departure relative to the cone's radius at the cell's
height, `d / (1 - h)`. -/
def relDepCone (P : Place) : ℝ := P.departure / (1 - P.height)

/-- ADDED candidate encoding, adopts nothing: departure relative to the room the cylinder allows at
the cell's height, `d / h` (the cylinder's radius 1 less the cone's radius `1 - h` is `h`). The
cylinder is Will's ruling (`dec-20261110-cylinder-is-invariant`); for an in-wall cell this is the
share of the wall's room the cell uses. Whether the measure is useful is his [the owner's words; kept in the source repository];
neither measure is selected. At `h = 0` its value 0 comes from Lean's `x / 0 = 0`, not from
geometry.
(TC-037, 2026-11-11, agent-written, tracker #135: no longer a ruling; Will: [the owner's words; kept in the source repository] (W-092). The cylinder's room is an assumption of the results that use it, not a rule of the
model; see the module header.) -/
def relDepRoom (P : Place) : ℝ := P.departure / P.height

/-- The cone measure is `MoveKinds.relDep`. -/
theorem relDepCone_eq_relDep (P : Place) : relDepCone P = relDep P := rfl

/-- The room the cylinder allows at height `h` is `h`. -/
theorem room_eq_height (P : Place) : 1 - coneRadius P.height = P.height := by
  unfold coneRadius; ring

/-- The room measure in terms of axis distance: `1 - (1 - r)/h`. -/
theorem relDepRoom_eq {P : Place} (hh : 0 < P.height) :
    relDepRoom P = 1 - (1 - P.axisDist) / P.height := by
  unfold relDepRoom
  rw [axisDist_split P]; field_simp; ring

/-! ## 1. The room measure inside the wall -/

theorem relDepRoom_nonneg {P : Place} (hP : InWall P) : 0 ≤ relDepRoom P :=
  div_nonneg hP.1.dep_nonneg P.height_mem.1

/-- In the wall the room measure is at most 1. At `h = 0` this holds only by Lean's `x / 0 = 0`. -/
theorem relDepRoom_le_one {P : Place} (hP : InWall P) : relDepRoom P ≤ 1 := by
  rcases P.height_mem.1.lt_or_eq with hh | hh
  · exact (div_le_one hh).2 hP.departure_le_height
  · unfold relDepRoom; rw [← hh, div_zero]; exact zero_le_one

theorem relDepRoom_mem {P : Place} (hP : InWall P) : relDepRoom P ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨relDepRoom_nonneg hP, relDepRoom_le_one hP⟩

/-- The room measure is 1 exactly on the wall (`0 < h`). -/
theorem relDepRoom_eq_one_iff {P : Place} (hh : 0 < P.height) :
    relDepRoom P = 1 ↔ P.axisDist = 1 := by
  unfold relDepRoom
  rw [div_eq_one_iff_eq hh.ne', departure_eq_height_iff]

/-- The room measure is 0 exactly on the surface (`0 < h`). -/
theorem relDepRoom_eq_zero_iff {P : Place} (hh : 0 < P.height) :
    relDepRoom P = 0 ↔ P.departure = 0 := by
  unfold relDepRoom
  rw [div_eq_zero_iff]
  exact ⟨fun h => h.resolve_right hh.ne', Or.inl⟩

/-- The cone measure is 0 exactly on the surface (for a cell). -/
theorem relDepCone_eq_zero_iff {P : Place} (hP : IsCell P) :
    relDepCone P = 0 ↔ P.departure = 0 := by
  unfold relDepCone
  rw [div_eq_zero_iff]
  exact ⟨fun h => h.resolve_right hP.depth_pos.ne', Or.inl⟩

/-- Inside the wall the cone measure is at most `h/(1-h)` (`InWall.relDep_le`), while the room
measure stays in `[0, 1]`. The bound is attained on the wall (`relDepCone_onWall`). -/
theorem relDepCone_le {P : Place} (hP : InWall P) :
    relDepCone P ≤ P.height / (1 - P.height) := hP.relDep_le

/-- On the wall a cell's cone measure is exactly `h/(1-h)`. -/
theorem relDepCone_onWall {P : Place} (hw : P.axisDist = 1) :
    relDepCone P = P.height / (1 - P.height) := by
  unfold relDepCone; rw [(departure_eq_height_iff P).2 hw]

/-- At height 0 an in-wall cell has both measures 0 (the room measure by Lean's `x / 0 = 0`). -/
theorem measures_at_height_zero {P : Place} (hP : InWall P) (h0 : P.height = 0) :
    relDepCone P = 0 ∧ relDepRoom P = 0 := by
  have hd := hP.departure_eq_zero_of_height_zero h0
  unfold relDepCone relDepRoom
  rw [hd]; simp

/-! ## 2. One cell: where the two numbers coincide -/

/-- For a cell off the surface (above the floor) the two measures are equal exactly at
mid-height. -/
theorem measures_eq_iff {P : Place} (hP : IsCell P) (hh : 0 < P.height) (hd : 0 < P.departure) :
    relDepCone P = relDepRoom P ↔ P.height = 1 / 2 := by
  have h1 := hP.depth_pos
  unfold relDepCone relDepRoom
  rw [div_eq_div_iff h1.ne' hh.ne']
  constructor
  · intro h
    have : P.departure * (P.height - (1 - P.height)) = 0 := by linarith
    rcases mul_eq_zero.1 this with h0 | h0
    · exact absurd h0 hd.ne'
    · linarith
  · intro h; rw [h]; ring

/-- Above mid-height the cone measure is the larger (cell off the surface). -/
theorem room_lt_cone_of_gt {P : Place} (hP : IsCell P) (hd : 0 < P.departure)
    (hgt : 1 / 2 < P.height) : relDepRoom P < relDepCone P := by
  unfold relDepCone relDepRoom
  exact div_lt_div_of_pos_left hd hP.depth_pos (by linarith)

/-- Below mid-height (above the floor) the room measure is the larger (cell off the surface). -/
theorem cone_lt_room_of_lt {P : Place} (hh : 0 < P.height) (hd : 0 < P.departure)
    (hlt : P.height < 1 / 2) : relDepCone P < relDepRoom P := by
  unfold relDepCone relDepRoom
  exact div_lt_div_of_pos_left hd hh (by linarith)

/-! ## 3. Two cells at one height: the measures agree -/

theorem relDepCone_lt_iff_same_height {A B : Place} (hB : IsCell B) (heq : A.height = B.height) :
    relDepCone A < relDepCone B ↔ A.departure < B.departure := by
  unfold relDepCone; rw [heq]; exact div_lt_div_iff_of_pos_right hB.depth_pos

theorem relDepRoom_lt_iff_same_height {A B : Place} (heq : A.height = B.height)
    (hh : 0 < B.height) : relDepRoom A < relDepRoom B ↔ A.departure < B.departure := by
  unfold relDepRoom; rw [heq]; exact div_lt_div_iff_of_pos_right hh

/-- At one height (above the floor), the two measures order two cells the same way, the way
departure does, and tie exactly together. -/
theorem measures_agree_same_height {A B : Place} (hB : IsCell B) (heq : A.height = B.height)
    (hh : 0 < B.height) :
    (relDepCone A < relDepCone B ↔ relDepRoom A < relDepRoom B) ∧
    (relDepCone A = relDepCone B ↔ relDepRoom A = relDepRoom B) := by
  refine ⟨by rw [relDepCone_lt_iff_same_height hB heq, relDepRoom_lt_iff_same_height heq hh], ?_⟩
  unfold relDepCone relDepRoom
  rw [heq, div_left_inj' hB.depth_pos.ne', div_left_inj' hh.ne']

/-! ## 4. Two cells at different heights -/

/-- If the cone measure ranks the lower cell `B` strictly more departed than the higher cell `A`,
so does the room measure. (`hdA` is redundant: it follows from `hA` by `IsCell.dep_nonneg`.) -/
theorem room_follows_cone_toward_lower {A B : Place} (hA : IsCell A) (hB : IsCell B)
    (hB0 : 0 < B.height) (hBA : B.height < A.height) (hdA : 0 ≤ A.departure)
    (h : relDepCone A < relDepCone B) : relDepRoom A < relDepRoom B := by
  have h1A := hA.depth_pos
  have h1B := hB.depth_pos
  unfold relDepCone at h
  unfold relDepRoom
  rw [div_lt_div_iff₀ h1A h1B] at h
  have hdlt : A.departure < B.departure := by nlinarith
  calc A.departure / A.height ≤ A.departure / B.height :=
        div_le_div_of_nonneg_left hdA hB0 hBA.le
    _ < B.departure / B.height := div_lt_div_of_pos_right hdlt hB0

/-- If the room measure ranks the higher cell `A` strictly more departed than the lower cell `B`,
so does the cone measure. (`hdA` is redundant, as above.) -/
theorem cone_follows_room_toward_higher {A B : Place} (hA : IsCell A) (hB : IsCell B)
    (hB0 : 0 < B.height) (hBA : B.height < A.height) (hdA : 0 ≤ A.departure)
    (h : relDepRoom B < relDepRoom A) : relDepCone B < relDepCone A := by
  by_contra hle
  push Not at hle
  rcases hle.lt_or_eq with hlt | heq
  · exact absurd (room_follows_cone_toward_lower hA hB hB0 hBA hdA hlt) (not_lt.2 h.le)
  · -- equal cone measures: then `dA ≤ dB` and the room measure cannot favour `A`
    have h1A := hA.depth_pos
    have h1B := hB.depth_pos
    unfold relDepCone at heq
    unfold relDepRoom at h
    rw [div_eq_div_iff h1A.ne' h1B.ne'] at heq
    have hdle : A.departure ≤ B.departure := by nlinarith
    have : A.departure / A.height ≤ B.departure / B.height :=
      calc A.departure / A.height ≤ A.departure / B.height :=
            div_le_div_of_nonneg_left hdA hB0 hBA.le
        _ ≤ B.departure / B.height := div_le_div_of_nonneg_right hdle hB0.le
    linarith

/-- **Whenever the two measures rank two cells strictly oppositely, the cone measure ranks the
higher cell more departed and the room measure the lower one.** The other opposite ranking is
impossible. (`hdA` is redundant, as above.) -/
theorem disagreement_direction {A B : Place} (hA : IsCell A) (hB : IsCell B)
    (hB0 : 0 < B.height) (hBA : B.height < A.height) (hdA : 0 ≤ A.departure) :
    ¬ (relDepCone A < relDepCone B ∧ relDepRoom B < relDepRoom A) :=
  fun ⟨h1, h2⟩ => absurd (room_follows_cone_toward_lower hA hB hB0 hBA hdA h1) (not_lt.2 h2.le)

/-- **Equal departure at different heights**: the cone measure ranks the higher cell more
departed, the room measure the lower one. -/
theorem equal_departure_opposite {A B : Place} (hA : IsCell A)
    (hB0 : 0 < B.height) (hBA : B.height < A.height) (hd : 0 < A.departure)
    (heq : A.departure = B.departure) :
    relDepCone B < relDepCone A ∧ relDepRoom A < relDepRoom B := by
  unfold relDepCone relDepRoom
  rw [← heq]
  exact ⟨div_lt_div_of_pos_left hd hA.depth_pos (by linarith),
    div_lt_div_of_pos_left hd hB0 hBA⟩

/-- The in-wall cell at height `z ∈ (0, 1)` and direction `θ` with departure `z/2`. -/
lemma halfPl_inWall {z : ℝ} (hz : z ∈ Set.Ioo (0 : ℝ) 1) (θ : Real.Angle) :
    InWall (mkPl z θ ((1 - z) + z / 2) ⟨hz.1.le, hz.2.le⟩ (by linarith [hz.1, hz.2])) ∧
    (mkPl z θ ((1 - z) + z / 2) ⟨hz.1.le, hz.2.le⟩ (by linarith [hz.1, hz.2])).departure = z / 2 := by
  have hdep : (mkPl z θ ((1 - z) + z / 2) ⟨hz.1.le, hz.2.le⟩
      (by linarith [hz.1, hz.2])).departure = z / 2 := by
    show (1 - z) + z / 2 - coneRadius z = z / 2
    unfold coneRadius; ring
  refine ⟨⟨⟨⟨show coneRadius z ≤ (1 - z) + z / 2 by unfold coneRadius; linarith [hz.1],
    fun h => absurd h.1 (ne_of_lt hz.2)⟩, hz.2⟩, show (1 - z) + z / 2 ≤ 1 by linarith [hz.1]⟩,
    hdep⟩

/-- **Opposite rankings exist for every pair of distinct heights in `(0, 1)`**, with in-wall cells
(both off the surface, at any one direction): a higher cell `A` and a lower cell `B` that the cone
measure ranks `A` above `B` and the room measure `B` above `A`. The two heights may lie both above,
both below, or on either side of mid-height. -/
theorem opposite_ranking_exists {hA hB : ℝ} (hAm : hA ∈ Set.Ioo (0 : ℝ) 1)
    (hBm : hB ∈ Set.Ioo (0 : ℝ) 1) (hlt : hB < hA) (θ : Real.Angle) :
    ∃ A B : Place, InWallStrict A ∧ InWallStrict B ∧ A.height = hA ∧ B.height = hB ∧
      relDepCone B < relDepCone A ∧ relDepRoom A < relDepRoom B := by
  -- both cells at departure `hB / 2`
  have hBA : hB / 2 ≤ hA := by linarith [hBm.1]
  set A := mkPl hA θ ((1 - hA) + hB / 2) ⟨hAm.1.le, hAm.2.le⟩ (by linarith [hAm.2, hBm.1])
    with hAdef
  obtain ⟨hBw, hBd⟩ := halfPl_inWall hBm θ
  set B := mkPl hB θ ((1 - hB) + hB / 2) ⟨hBm.1.le, hBm.2.le⟩ (by linarith [hBm.1, hBm.2])
    with hBdef
  have hAd : A.departure = hB / 2 := by
    show (1 - hA) + hB / 2 - coneRadius hA = hB / 2
    unfold coneRadius; ring
  have hAw : InWall A :=
    ⟨⟨⟨show coneRadius hA ≤ (1 - hA) + hB / 2 by unfold coneRadius; linarith [hBm.1],
      fun h => absurd h.1 (ne_of_lt hAm.2)⟩, hAm.2⟩,
      show (1 - hA) + hB / 2 ≤ 1 by linarith⟩
  have hpos : 0 < hB / 2 := by linarith [hBm.1]
  refine ⟨A, B, ⟨hAw, by rw [hAd]; exact hpos⟩, ⟨hBw, by rw [hBd]; exact hpos⟩, rfl, rfl, ?_⟩
  exact equal_departure_opposite hAw.1 hBm.1 hlt (by rw [hAd]; exact hpos)
    (by rw [hAd, hBd])

/-- The same for any two distinct heights in `(0, 1)`, in either order: there are in-wall cells at
those heights that the two measures rank in opposite orders. -/
theorem opposite_ranking_exists_of_ne {h₁ h₂ : ℝ} (h₁m : h₁ ∈ Set.Ioo (0 : ℝ) 1)
    (h₂m : h₂ ∈ Set.Ioo (0 : ℝ) 1) (hne : h₁ ≠ h₂) (θ : Real.Angle) :
    ∃ P₁ P₂ : Place, InWallStrict P₁ ∧ InWallStrict P₂ ∧ P₁.height = h₁ ∧ P₂.height = h₂ ∧
      ((relDepCone P₁ < relDepCone P₂ ∧ relDepRoom P₂ < relDepRoom P₁) ∨
        (relDepCone P₂ < relDepCone P₁ ∧ relDepRoom P₁ < relDepRoom P₂)) := by
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · obtain ⟨A, B, hA, hB, hAh, hBh, h1, h2⟩ := opposite_ranking_exists h₂m h₁m hlt θ
    exact ⟨B, A, hB, hA, hBh, hAh, Or.inl ⟨h1, h2⟩⟩
  · obtain ⟨A, B, hA, hB, hAh, hBh, h1, h2⟩ := opposite_ranking_exists h₁m h₂m hgt θ
    exact ⟨A, B, hA, hB, hAh, hBh, Or.inr ⟨h1, h2⟩⟩

end

end ObeliskV1.DepartureMeasures
