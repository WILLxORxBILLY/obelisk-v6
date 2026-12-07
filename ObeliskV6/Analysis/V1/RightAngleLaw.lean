import ObeliskV6.Analysis.V1.Expressionspace

/-! **Carried into v6** from obelisk v1 (GitHub `obelisk-theory`), `theory/proofs/lean/Obelisk/RightAngleLaw.lean` at main `3a067ad6` (contained in obelisk-theory main `6eb1683`); Lean 4.34. Namespace `Obelisk` is renamed `ObeliskV1`; imports point here. Proofs unchanged except local fixes for Lean 4.36 and the Physlib Mathlib. Quotations of the owner inside comments are replaced by a marker; the words stay in the source repository. v1 has its own geometry; nothing here is stated on the primitives of `Obelisk/Primitives.lean`. Record labels (W-, TC-, R-, S-) are v1's. -/


/-!
# An agent's ADDED candidate encoding of Will's right-angle statement (a statement, not a ruling)

**Note 2026-11-11 (agent-written, seal, MUST-DO item 17, tracker #132).** The title was [the owner's words; kept in the source repository]. It read as if the law were Will's ruling and
the cylinder followed from it alone. The predicate `Law` below is an agent's ADDED candidate
encoding of his statement, and his statement is recorded as a statement, not a ruling (ledger
`dec-20261110-no-cylinder-only-right-angle-law`); it is not in the approved text. What
`law_iff_cylinder` derives, it derives from that encoding together with two of the agent's
readings: [the owner's words; kept in the source repository] as the slanted surface `coneSurface`, which ends at height 0, and the
across arm stopping at the axis. The cylinder itself is no longer part of the model: [the owner's words; kept in the source repository] (W-092). Everything else below is unchanged. This note changes no statement,
definition or proof.

Session 62d1a55c, 2026-11-10, **no tracker issue** (Will's rules for this line of work do not use
the tracker; the brief says so). Results: `records/runs/20261110-inventory/right-angle-RESULTS.md`.
In the build root since 2026-11-13 (imported by `Obelisk.lean` as a module the trunk uses, tracker
#211; outside it before): `lake build` builds it, as does `lake build ObeliskV1.RightAngleLaw`; axioms in
`check/RightAngleLawAxioms.lean`.

## What is Will's: a statement, not yet a ruling

Ledger row `dec-20261110-no-cylinder-only-right-angle-law` (typed), verbatim:

> [the owner's words; kept in the source repository]

Whether this replaces the wording of W-088 ([the owner's words; kept in the source repository]) is not stated; it is recorded as his statement.
[Note, 2026-11-11 (agent-written; Claude Code session 62d1a55c; TC-037, tracker #135): asked
whether it replaces W-088, Will ruled [the owner's words; kept in the source repository] (W-092,
`theory/changes/TC-037-no-cylinder.md`); the cylinder is no longer part of the model. His
statement of the law stays a statement, not in the approved text, and `Law` stays a predicate
only. This note changes no statement, definition or proof.] Ledger row
`dec-20261110-why-distance-arm-lengths-law-question`: no law gives the lengths of the arms any
meaning. So no arm length below is named "distance" or "departure"; that the length equals the
existing `Place.departure` is stated as a fact only (`arm_eq_departure`).

**Open, by Will's word.** Whether a cast from expressionspace onto the cone may land partly or
wholly on nothing is open. Will, relayed by the lead from another session (agent relay, verbatim):
[the owner's words; kept in the source repository] So `Law` below is **only a predicate** a point may or may not
satisfy; every result is an iff or an implication. It is not a field of any structure, not a
requirement on places or cells, and not a restriction of the space. A point that fails it (for
instance one more than 1 from the axis) is described as failing it, never as excluded. No
"aperture" condition (a place's whole 90° cone landing on the cone, the 67.5° cutoff) is encoded.

## What is the agent's (ADDED candidate encoding, adopts nothing)

* [the owner's words; kept in the source repository] is read as **on the cone's slanted surface** `coneSurface` (apex and bottom rim
  included). The solid-cone reading is also proved (`lawSolid_iff_cylinder`) and agrees with it on
  points on or outside the cone.
* The arm **straight down** is the vertical ray from the point downward, the point included
  (`downRay`). The arm **straight across** is the horizontal segment from the point to the axis,
  the point included (`acrossRay`); it stops at the axis because past the axis the line meets the
  far side of the cone. The right angle is the angle between these two arms, in the point's own
  vertical half-plane through the axis.
* [the owner's words; kept in the source repository] (each point a cone of its own) is **not encoded**.
* [the owner's words; kept in the source repository] for a point of the ambient space is `OnOrOutside`: distance from the
  axis at least `1 − height`.

## Results (plain words)

1. `law_iff_cylinder`: for a point on or outside the cone, both arms reach the cone exactly when
   its height is in `[0, 1]` and it is at most 1 from the axis, i.e. it lies in the existing
   `Obelisk.cylinder`. Unconditionally, `law_iff`: the law holds iff the point is in the cylinder
   and on or outside the cone. Places: `place_law_iff`; cells: `cell_law_iff_inWall` (the law is
   the existing `Expressionspace.InWall`). Edge cases: `law_height_zero` (only the bottom rim),
   `law_height_one` (every point of the top disc; across reaches A), `law_on_axis` (only A).
2. `downPt`, `acrossPt`: the two points reached (each the only point where its arm meets the
   surface: `downPt_unique`, `acrossPt_unique`). Across: same height, same side of the axis
   (`acrossPt_dir`). Down: same horizontal position, height `1 − r`. Arm lengths equal
   (`arms_equal`, `dist_arms_equal`); the common length is `‖x‖ − (1 − height)`, which for a place
   equals `Place.departure` (`arm_eq_departure`).
3. `law_bound`, `departure_le_height_of_law`: under the law the common arm length is at most the
   height, proved from the drop reaching the cone, not from the cylinder.
4. `not_dropMeets_of_one_lt`, `not_law_of_one_lt`: a point more than 1 from the axis fails the
   law; its drop misses the cone.
-/

namespace ObeliskV1.RightAngleLaw

open ObeliskV1 ObeliskV1.Interior ObeliskV1.MoveKinds ObeliskV1.Expressionspace

noncomputable section

/-! ## 0. The encoding (ADDED candidate encoding, adopts nothing) -/

/-- ADDED candidate encoding, adopts nothing: the cone's slanted surface, apex and bottom rim
included. -/
def coneSurface : Set Point := {q | 0 ≤ q.2 ∧ q.2 ≤ 1 ∧ ‖q.1‖ = 1 - q.2}

/-- ADDED candidate encoding, adopts nothing: a point on or outside the cone's slanted surface. -/
def OnOrOutside (p : Point) : Prop := 1 - p.2 ≤ ‖p.1‖

/-- ADDED candidate encoding, adopts nothing: the arm straight down, the vertical ray from `p`
downward (`p` included). -/
def downRay (p : Point) : Set Point := {q | q.1 = p.1 ∧ q.2 ≤ p.2}

/-- ADDED candidate encoding, adopts nothing: the arm straight across, the horizontal segment from
`p` to the axis (`p` included). -/
def acrossRay (p : Point) : Set Point :=
  {q | q.2 = p.2 ∧ ∃ s : ℝ, 0 ≤ s ∧ s ≤ 1 ∧ q.1 = s • p.1}

/-- ADDED candidate encoding, adopts nothing: the drop straight down reaches the cone. -/
def DropMeets (p : Point) : Prop := (downRay p ∩ coneSurface).Nonempty

/-- ADDED candidate encoding, adopts nothing: the arm straight across reaches the cone. -/
def AcrossMeets (p : Point) : Prop := (acrossRay p ∩ coneSurface).Nonempty

/-- ADDED candidate encoding of Will's statement `dec-20261110-no-cylinder-only-right-angle-law`
(a statement, not a ruling), adopts nothing: both arms of the right angle reach the cone. -/
def Law (p : Point) : Prop := DropMeets p ∧ AcrossMeets p

/-- ADDED candidate encoding, adopts nothing: the same law with "on the cone" read as meeting the
solid cone. -/
def LawSolid (p : Point) : Prop := (downRay p ∩ cone).Nonempty ∧ (acrossRay p ∩ cone).Nonempty

/-- The point the drop reaches: same horizontal position, height `1 − ‖x‖`. -/
def downPt (p : Point) : Point := (p.1, 1 - ‖p.1‖)

/-- The point the arm across reaches: same height, at distance `1 − height` from the axis on the
point's own side (`(1 − h)/0 = 0` makes it the point itself when the point is on the axis). -/
def acrossPt (p : Point) : Point := (((1 - p.2) / ‖p.1‖) • p.1, p.2)

/-! ## 1. When each arm reaches the cone -/

theorem norm_smul_of_nonneg {s : ℝ} (hs : 0 ≤ s) (x : EuclideanSpace ℝ (Fin 2)) :
    ‖s • x‖ = s * ‖x‖ := by
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hs]

/-- The drop reaches the cone exactly when the point is at most 1 from the axis and not below the
cone's surface point straight beneath it. -/
theorem dropMeets_iff (p : Point) : DropMeets p ↔ ‖p.1‖ ≤ 1 ∧ 1 - ‖p.1‖ ≤ p.2 := by
  constructor
  · rintro ⟨q, ⟨hq1, hq2⟩, h0, -, hs⟩
    rw [hq1] at hs
    constructor <;> linarith
  · rintro ⟨h1, h2⟩
    refine ⟨downPt p, ⟨rfl, h2⟩, ?_, ?_, ?_⟩ <;> simp only [downPt]
    · linarith
    · linarith [norm_nonneg p.1]
    · ring

/-- The arm across reaches the cone exactly when the height is in `[0, 1]` and the point is on or
outside the cone. -/
theorem acrossMeets_iff (p : Point) :
    AcrossMeets p ↔ 0 ≤ p.2 ∧ p.2 ≤ 1 ∧ 1 - p.2 ≤ ‖p.1‖ := by
  constructor
  · rintro ⟨q, ⟨hq2, s, hs0, hs1, hq1⟩, h0, h1, hs⟩
    rw [hq2] at h0 h1 hs
    rw [hq1, norm_smul_of_nonneg hs0] at hs
    refine ⟨h0, h1, ?_⟩
    have : s * ‖p.1‖ ≤ ‖p.1‖ := by nlinarith [norm_nonneg p.1]
    linarith
  · rintro ⟨h0, h1, h2⟩
    rcases eq_or_lt_of_le (norm_nonneg p.1) with hr | hr
    · -- on the axis: the point is A itself
      refine ⟨p, ⟨rfl, 1, zero_le_one, le_rfl, (one_smul ℝ _).symm⟩, h0, h1, ?_⟩
      rw [← hr] at h2 ⊢; linarith
    · refine ⟨acrossPt p, ⟨rfl, (1 - p.2) / ‖p.1‖, div_nonneg (by linarith) hr.le,
        (div_le_one hr).2 h2, rfl⟩, h0, h1, ?_⟩
      simp only [acrossPt]
      rw [norm_smul_of_nonneg (div_nonneg (by linarith) hr.le), div_mul_cancel₀ _ hr.ne']

/-! ## 2. Result 1: the law gives exactly the cylinder -/

/-- Unconditionally: the law holds iff the point is in the existing `cylinder` and on or outside
the cone. -/
theorem law_iff (p : Point) : Law p ↔ p ∈ cylinder ∧ OnOrOutside p := by
  unfold Law OnOrOutside cylinder
  rw [dropMeets_iff, acrossMeets_iff]
  simp only [Set.mem_ofPred_eq]
  constructor
  · rintro ⟨⟨h1, -⟩, h0, hz, h2⟩; exact ⟨⟨h0, hz, h1⟩, h2⟩
  · rintro ⟨⟨h0, hz, h1⟩, h2⟩; exact ⟨⟨h1, by linarith⟩, h0, hz, h2⟩

/-- **Result 1.** For a point on or outside the cone, both arms reach the cone exactly when the
point lies in the existing `Obelisk.cylinder`: height in `[0, 1]`, at most 1 from the axis. -/
theorem law_iff_cylinder {p : Point} (hp : OnOrOutside p) : Law p ↔ p ∈ cylinder :=
  (law_iff p).trans ⟨fun h => h.1, fun h => ⟨h, hp⟩⟩

/-- The solid-cone reading: the law holds iff the point is in the cylinder, with no hypothesis. -/
theorem lawSolid_iff_cylinder (p : Point) : LawSolid p ↔ p ∈ cylinder := by
  constructor
  · rintro ⟨⟨q, ⟨hq1, hq2⟩, h0, -, hc⟩, ⟨q', ⟨hq'2, -⟩, h0', h1', -⟩⟩
    rw [hq'2] at h0' h1'
    rw [hq1] at hc
    exact ⟨h0', h1', by linarith⟩
  · rintro ⟨h0, h1, hr⟩
    refine ⟨⟨(p.1, 0), ⟨rfl, h0⟩, le_rfl, zero_le_one, by simpa using hr⟩,
      ⟨(0, p.2), ⟨rfl, 0, le_rfl, zero_le_one, (zero_smul ℝ _).symm⟩, h0, h1, ?_⟩⟩
    simp only [norm_zero]; linarith

/-- Both readings agree on points on or outside the cone. -/
theorem law_iff_lawSolid {p : Point} (hp : OnOrOutside p) : Law p ↔ LawSolid p :=
  (law_iff_cylinder hp).trans (lawSolid_iff_cylinder p).symm

/-- A place on or outside the cone is a point on or outside the cone. -/
theorem toPoint_onOrOutside {P : Place} (hP : P.Outside) : OnOrOutside (toPoint P) := by
  have h := hP.1
  unfold OnOrOutside; rw [toPoint_axisDist]; unfold coneRadius at h; exact h

/-- Result 1 for places: a place on or outside the cone satisfies the law exactly when it is at most
1 from the axis (its height is in `[0, 1]` by `Place`'s own field). -/
theorem place_law_iff {P : Place} (hP : P.Outside) : Law (toPoint P) ↔ P.axisDist ≤ 1 := by
  rw [law_iff_cylinder (toPoint_onOrOutside hP)]
  simp only [cylinder, Set.mem_ofPred_eq, toPoint_axisDist]
  exact ⟨fun h => h.2.2, fun h => ⟨P.height_mem.1, P.height_mem.2, h⟩⟩

/-- Result 1 for cells: the law is exactly the existing `Expressionspace.InWall`. -/
theorem cell_law_iff_inWall {P : Place} (hP : IsCell P) : Law (toPoint P) ↔ InWall P :=
  (place_law_iff hP.1).trans ⟨fun h => ⟨hP, h⟩, fun h => h.2⟩

/-- Edge case, height 0: only the bottom rim satisfies the law (the drop has length zero there). -/
theorem law_height_zero {p : Point} (h : p.2 = 0) : Law p ↔ ‖p.1‖ = 1 := by
  rw [law_iff]
  simp only [cylinder, OnOrOutside, Set.mem_ofPred_eq, h]
  constructor
  · rintro ⟨⟨-, -, h1⟩, h2⟩; linarith
  · intro h1; exact ⟨⟨le_rfl, zero_le_one, h1.le⟩, h1.ge.trans' (by norm_num)⟩

/-- Edge case, height 1: every point of the top disc satisfies the law; the arm across reaches A. -/
theorem law_height_one {p : Point} (h : p.2 = 1) : Law p ↔ ‖p.1‖ ≤ 1 := by
  rw [law_iff]
  simp only [cylinder, OnOrOutside, Set.mem_ofPred_eq, h]
  constructor
  · rintro ⟨⟨-, -, h1⟩, -⟩; exact h1
  · intro h1; exact ⟨⟨zero_le_one, le_rfl, h1⟩, by simp⟩

/-- Edge case, on the axis: only A (height 1) satisfies the law; both arms have length zero. -/
theorem law_on_axis {p : Point} (h : p.1 = 0) : Law p ↔ p.2 = 1 := by
  rw [law_iff]
  simp only [cylinder, OnOrOutside, Set.mem_ofPred_eq, h, norm_zero]
  constructor
  · rintro ⟨⟨-, h1, -⟩, h2⟩; linarith
  · intro h1; exact ⟨⟨by linarith, h1.le, zero_le_one⟩, by linarith⟩

/-! ## 3. Result 2: the two points reached and the lengths of the arms -/

/-- The point the drop reaches is on the drop and on the cone. -/
theorem downPt_mem {p : Point} (h : Law p) : downPt p ∈ downRay p ∩ coneSurface := by
  obtain ⟨h1, h2⟩ := (dropMeets_iff p).1 h.1
  refine ⟨⟨rfl, h2⟩, ?_, ?_, ?_⟩ <;> simp only [downPt]
  · linarith
  · linarith [norm_nonneg p.1]
  · ring

/-- It is the only point where the drop meets the cone. -/
theorem downPt_unique {p q : Point} (hq : q ∈ downRay p ∩ coneSurface) : q = downPt p := by
  obtain ⟨⟨hq1, -⟩, -, -, hs⟩ := hq
  rw [hq1] at hs
  exact Prod.ext hq1 (by simp only [downPt]; linarith)

/-- The point the arm across reaches is on that arm and on the cone. -/
theorem acrossPt_mem {p : Point} (h : Law p) : acrossPt p ∈ acrossRay p ∩ coneSurface := by
  obtain ⟨q, hq, hqs⟩ := h.2
  obtain ⟨h0, h1, h2⟩ := (acrossMeets_iff p).1 h.2
  rcases eq_or_lt_of_le (norm_nonneg p.1) with hr | hr
  · have hp1 : p.1 = 0 := norm_eq_zero.1 hr.symm
    have hz : p.2 = 1 := by rw [← hr] at h2; linarith
    refine ⟨⟨rfl, 0, le_rfl, zero_le_one, ?_⟩, h0, h1, ?_⟩
    · simp [acrossPt, hp1]
    · simp [acrossPt, hp1, hz]
  · refine ⟨⟨rfl, (1 - p.2) / ‖p.1‖, div_nonneg (by linarith) hr.le, (div_le_one hr).2 h2, rfl⟩,
      h0, h1, ?_⟩
    simp only [acrossPt]
    rw [norm_smul_of_nonneg (div_nonneg (by linarith) hr.le), div_mul_cancel₀ _ hr.ne']

/-- It is the only point where the arm across meets the cone. -/
theorem acrossPt_unique {p q : Point} (hq : q ∈ acrossRay p ∩ coneSurface) : q = acrossPt p := by
  obtain ⟨⟨hq2, s, hs0, -, hq1⟩, -, -, hs⟩ := hq
  rw [hq2, hq1, norm_smul_of_nonneg hs0] at hs
  refine Prod.ext ?_ hq2
  rw [hq1]
  simp only [acrossPt]
  rcases eq_or_lt_of_le (norm_nonneg p.1) with hr | hr
  · have hp1 : p.1 = 0 := norm_eq_zero.1 hr.symm
    simp [hp1]
  · rw [← hs, mul_div_cancel_right₀ _ hr.ne']

/-- Across: the same height, and on the point's own side of the axis (a non-negative multiple of
its horizontal position; the multiple is 0 exactly at height 1, where the arm reaches A). -/
theorem acrossPt_dir {p : Point} (h : Law p) :
    (acrossPt p).2 = p.2 ∧ ∃ c : ℝ, 0 ≤ c ∧ c ≤ 1 ∧ (acrossPt p).1 = c • p.1 := by
  obtain ⟨⟨-, c, hc0, hc1, hc⟩, -⟩ := acrossPt_mem h
  exact ⟨rfl, c, hc0, hc1, hc⟩

/-- Down: the same horizontal position (so the same direction and distance from the axis), at
height `1 − ‖x‖`. -/
theorem downPt_eq (p : Point) : (downPt p).1 = p.1 ∧ (downPt p).2 = 1 - ‖p.1‖ := ⟨rfl, rfl⟩

/-- Length of the drop (a vertical arm): `‖x‖ − (1 − height)`. -/
theorem downArm (p : Point) : p.2 - (downPt p).2 = ‖p.1‖ - (1 - p.2) := by
  simp only [downPt]; ring

/-- Length of the arm across (a horizontal arm): `‖x‖ − (1 − height)`. -/
theorem acrossArm {p : Point} (h : Law p) : ‖p.1 - (acrossPt p).1‖ = ‖p.1‖ - (1 - p.2) := by
  obtain ⟨h0, h1, h2⟩ := (acrossMeets_iff p).1 h.2
  simp only [acrossPt]
  rcases eq_or_lt_of_le (norm_nonneg p.1) with hr | hr
  · have hp1 : p.1 = 0 := norm_eq_zero.1 hr.symm
    have hz : p.2 = 1 := by rw [← hr] at h2; linarith
    simp [hp1, hz]
  · have hc0 : 0 ≤ 1 - (1 - p.2) / ‖p.1‖ := sub_nonneg.2 ((div_le_one hr).2 h2)
    rw [show p.1 - ((1 - p.2) / ‖p.1‖) • p.1 = (1 - (1 - p.2) / ‖p.1‖) • p.1 by
      rw [sub_smul, one_smul], norm_smul_of_nonneg hc0, sub_mul, one_mul,
      div_mul_cancel₀ _ hr.ne']

/-- **Result 2.** The two arms have equal length. -/
theorem arms_equal {p : Point} (h : Law p) :
    ‖p.1 - (acrossPt p).1‖ = p.2 - (downPt p).2 := by
  rw [acrossArm h, downArm]

/-- The common length is not negative under the law. -/
theorem arm_nonneg {p : Point} (h : Law p) : 0 ≤ ‖p.1‖ - (1 - p.2) := by
  obtain ⟨-, -, h2⟩ := (acrossMeets_iff p).1 h.2; linarith

/-- The same in the ambient space's metric. (`Point` is a product, whose metric is the larger of
the horizontal and vertical separations; each arm is purely horizontal or purely vertical, so this
is its ordinary length.) -/
theorem dist_arms_equal {p : Point} (h : Law p) :
    dist p (acrossPt p) = dist p (downPt p) ∧ dist p (downPt p) = ‖p.1‖ - (1 - p.2) := by
  have hn := arm_nonneg h
  have hd : dist p (downPt p) = ‖p.1‖ - (1 - p.2) := by
    rw [Prod.dist_eq]
    simp only [downPt, dist_self, Real.dist_eq]
    rw [show p.2 - (1 - ‖p.1‖) = ‖p.1‖ - (1 - p.2) by ring, abs_of_nonneg hn]
    exact max_eq_right hn
  have ha : dist p (acrossPt p) = ‖p.1‖ - (1 - p.2) := by
    rw [Prod.dist_eq]
    simp only [acrossPt, Real.dist_eq, sub_self, abs_zero]
    rw [dist_eq_norm]
    have := acrossArm h
    simp only [acrossPt] at this
    rw [this]
    exact max_eq_left hn
  exact ⟨ha.trans hd.symm, hd⟩

/-- **Result 2, the stated fact.** For a place, the common arm length equals the existing
`Place.departure` (no new name is given to it). -/
theorem arm_eq_departure (P : Place) :
    ‖(toPoint P).1‖ - (1 - (toPoint P).2) = P.departure := by
  rw [toPoint_axisDist]
  simp only [toPoint, Place.departure, coneRadius]

/-! ## 4. Result 3: at most the height beyond the surface, from the law -/

/-- **Result 3.** Under the law the common arm length is at most the height. The proof uses only
that the drop reaches the cone (the point reached is not below height 0); the cylinder is not
used. -/
theorem law_bound {p : Point} (h : Law p) : ‖p.1‖ - (1 - p.2) ≤ p.2 := by
  obtain ⟨q, ⟨hq1, -⟩, h0, -, hs⟩ := h.1
  rw [hq1] at hs
  linarith

/-- Result 3 for places: the existing bound `departure ≤ height`, from the law. -/
theorem departure_le_height_of_law {P : Place} (h : Law (toPoint P)) :
    P.departure ≤ P.height := by
  have := law_bound h
  rw [arm_eq_departure] at this
  exact this

/-! ## 5. Result 4: more than 1 from the axis fails the law -/

/-- **Result 4.** A point more than 1 from the axis: its drop misses the cone. -/
theorem not_dropMeets_of_one_lt {p : Point} (h : 1 < ‖p.1‖) : ¬ DropMeets p := fun hd =>
  absurd ((dropMeets_iff p).1 hd).1 (not_le.2 h)

/-- **Result 4.** Hence it fails the law. -/
theorem not_law_of_one_lt {p : Point} (h : 1 < ‖p.1‖) : ¬ Law p := fun hl =>
  not_dropMeets_of_one_lt h hl.1

end

end ObeliskV1.RightAngleLaw
