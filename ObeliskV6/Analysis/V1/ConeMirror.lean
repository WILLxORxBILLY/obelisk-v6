import Mathlib
import ObeliskV6.Analysis.V1.CastGeometry
import ObeliskV6.Analysis.V1.TheWall

/-! **Carried into v6** from obelisk v1 (GitHub `obelisk-theory`), `theory/proofs/lean/Obelisk/ConeMirror.lean` at main `3a067ad6` (contained in obelisk-theory main `6eb1683`); Lean 4.34. Namespace `Obelisk` is renamed `ObeliskV1`; imports point here. Proofs unchanged except local fixes for Lean 4.36 and the Physlib Mathlib. Quotations of the owner inside comments are replaced by a marker; the words stay in the source repository. v1 has its own geometry; nothing here is stated on the primitives of `Obelisk/Primitives.lean`. Record labels (W-, TC-, R-, S-) are v1's. -/


/-!
ADDED candidate encoding, adopts nothing (tracker #203).

# The radius-depth mirror: the fold carries the outside of the cone onto the inside

Agent-written (Claude Code subagent alpha-trion for the
worker session on branch `claude/cone-state-space-af3d66`), 2026-11-13 UTC, **tracker #203**,
target T3 of Gate 0. Brief: `records/runs/20261113-cone-state-space/brief.md`; notes:
`records/runs/20261113-cone-state-space/T3-T6-NOTES.md`. Outside the build root (not imported by
`Obelisk.lean`); checked standalone against the main checkout's existing build. No existing module
is changed. It uses `Obelisk.RightAngleLaw` (`Law`, `DropMeets`, `AcrossMeets`, `downPt`,
`acrossPt`, `coneSurface`, through `Obelisk.CastGeometry`), `Obelisk.CastGeometry`
(`acrossPt_coords`), `Obelisk.ConeSwitch` (`Place`, `tri`), `Obelisk.ConeFolds` (`pl`, `pl_comm`)
and `Obelisk.TheWall` (`fold`, `fold_surj_symm`, `sqRate`, `nbRate`) and
`Obelisk.RectangleSplit` (`rectRate`) and `Obelisk.DriftDiffusion` (`netFlow`, `flowStep`,
`flowRun`).

**What is encoded, and what is not.** Every definition below is an agent's encoding. The
coordinates are radius `r = ‖x‖` and depth below the apex `D = 1 − h` (`rd`); the mirror is the
swap `(r, D) ↦ (D, r)`. Nothing here gives a meaning to A, to the 45° angle, to the surface, to
"outside" or "inside", or to any item Will is holding (L3, V, the residual space, the density
line, H1); the words "outside" and "inside" name the sets `‖x‖ ≥ 1 − h` and `‖x‖ ≤ 1 − h` and
nothing more. Nothing here is read as, or measures, activation; no law of motion is chosen; no
definition is motivated by Canonicle or any other application.

## What is proved (plain words)

* **(a) The continuum** (`mirror_involutive`, `mirror_eq_self_iff`, `mirror_unitSq`,
  `mirror_outside`, `mirror_inside`, `outside_union_inside`, `outside_inter_inside`,
  `mem_cone_iff_rd`, `law_iff_rd`, `mem_surface_iff_rd`). On the radius-depth square `[0, 1]²`
  the mirror is an involution, fixes exactly the diagonal `r = D`, and carries the outside part
  `D ≤ r` onto the inside part `r ≤ D` and back; the two parts cover the square and meet on the
  diagonal. In these coordinates `Obelisk.cone` is the inside part, the points whose two arms both
  land (`RightAngleLaw.Law`, an agent's ADDED candidate encoding of a statement of Will's,
  recorded as a statement and not a ruling) are the outside part, and the slanted surface is the
  diagonal. The outside part is not all of `Place.Outside`: points beyond radius one, or with a
  height outside `[0, 1]`, have an arm that does not land and are not in the square at all.
* **(a) In the cast geometry's own terms** (`landing_radii`, `mirrorPt`, `rd_mirrorPt`,
  `mirrorPt_mem_cone`, `downPt_mirrorPt`, `acrossPt_mirrorPt`, `mirrorPt_mirrorPt`,
  `mirrorPt_top`). For a point whose two arms land, the arm down lands at surface radius `r` and
  the arm across at surface radius `1 − h = D`: the pair of landing radii is exactly `(r, D)`.
  The fourth corner of the rectangle with corners the point, its down landing and its across
  landing is `mirrorPt p`; it lies in the solid cone, its radius-depth pair is the mirror of the
  point's, and it swaps the two landings: the vertical through it meets the surface at the
  point's across landing, and the horizontal through it meets the surface at the point's down
  landing. Off the axis and below the top it is an involution. At the top height (`h = 1`, off the
  axis) the mirror point is on the axis, the direction round the axis is lost, and the point is
  not recovered (`mirrorPt_top`): the mirror is exact in radius-depth coordinates, not as a map
  of the three-dimensional space there.
* **(a) The mirror is a reflection only at 45°** (`halfMirror`, `halfMirror_dist`,
  `halfMirror_fixed_iff`, `halfMirror_eq`, `cornerMap`, `cornerMap_one`, `cornerMap_isometry_iff`).
  In the half-plane (radius, height) the mirror reads `(r, h) ↦ (1 − h, 1 − r)`, the Euclidean
  reflection in the surface line `r + h = 1`. For a counterfactual cone of slope `k > 0`
  (`CastGeometry.surfaceK`), the map to the fourth corner of the landing rectangle is
  `(r, h) ↦ (k(1 − h), 1 − r/k)`; it preserves distances exactly when `k = 1`.
* **(b) The lattice** (`swap_involutive`, `swap_eq_self_iff`, `swap_region`, `region_union`,
  `region_inter`, `placeMirror`, `cellSq`, `mirror_cellSq`, `cellSq_subset_outside`,
  `cellSq_subset_inside`, `landing_cells`, `mirrorPt_cell`, `tri_swap_add`). On `Fin n × Fin n`, with `ConeSwitch`'s place cell
  `(i, j)` = (down cell, across cell) = (radius cell, depth cell), the swap is an involution, fixes
  exactly the diagonal (the surface places), and carries the region `j ≤ i` of
  `ConeSwitch.Place n` onto `i ≤ j`. It carries the cell square of `(i, j)` in radius-depth
  coordinates onto that of `(j, i)`; strictly below the diagonal the cell squares lie in the
  outside part, strictly above in the inside part; and the share of a cell square in the outside
  part (`ConeSwitch.tri`) plus that of its mirror image is one.
* **(b) The wall's unfold is the mirror image** (`fold_swap`, `fold_comp_swap`, `fold_on_place`,
  `fold_mirror_half`, `fold_inside`, `range_fold`, `sqRate_swap`, `netFlow_comp_swap`, `flowStep_comp_swap`,
  `flowRun_comp_swap`). `TheWall.fold`'s unfold of any pattern on the cone's region is symmetric
  under the swap, so its other half, the part on `i ≤ j`, is the mirror image of the region's: the
  inside of the cone in radius-depth cell coordinates. The unfoldings are exactly the
  swap-symmetric patterns. The square's law with one profile along both directions
  (`TheWall.sqRate`) is itself mirror-symmetric, so the run on the square keeps a symmetric start
  symmetric at every step.

## What is not established

That the fold *means* anything, that the inside half of the unfold is a state of anything, or
that the outside and the inside are related by anything beyond this exact bookkeeping. The fold's
law (half cells, one profile used twice) is TheWall's encoding, not a choice of law. Nothing about
the round-the-axis direction: on the lattice and in `rd` only one flat slice is treated.

**Literature: Lemmens, Roelands and Wortel (2025).** *Agent-written 2026-11-13 (skyfire, tracker #212).* B. Lemmens, M. Roelands and M. Wortel, [the owner's words; kept in the source repository], arXiv:2504.12487 (v1, 16 April 2025, math.FA), prove an infinite-dimensional version of Walsh's characterisation of symmetric cones as the finite-dimensional order unit spaces that admit a gauge-reversing map from the interior of the cone to itself; only the arXiv abstract page was read. The text Will pasted (ledger `dec-20261113-answers-to-the-list-pasted`, recorded as a paste, not as his typed words) asks this reference to note [the owner's words; kept in the source repository]. Of the Obelisk side, the candidate encoding `Obelisk.ConeMirror` (adopts nothing) proves, in one flat slice through the axis, that the radius-depth swap carries the part outside the cone where both arms land onto the inside (`mirror_outside`, `mirror_inside`, `mirrorPt_mem_cone`), that it is the Euclidean reflection in the slanted surface line while the corresponding map for a cone of any other slope does not preserve distances (`halfMirror_reflection`, `halfMirror_dist`, `cornerMap_isometry_iff`), and that in radius-depth coordinates it fixes exactly the slanted surface, so not the cone's base (`mirror_eq_self_iff`, `mirror_surface`, `mem_surface_iff_rd`, `halfMirror_fixed_iff`). Not proved: the module contains no indefinite or saddle function (outside and inside are cut by comparing radius with depth, and the nearest indefinite form, the Lorentz identity `ConeStateSpace.block_identity`, is in another module and not tied to the mirror), no theorem states that the three-dimensional map `mirrorPt` fixes each surface point, and nothing about the mirror is proved round the axis. The paste's description of gauge-reversing maps as diverging at the boundary and requiring a Busemann horofunction compactification is not in the abstract and was not checked in the paper's body, and no novelty is claimed for either side of the contrast.
-/

namespace ObeliskV1.ConeMirror

open ObeliskV1 ObeliskV1.RightAngleLaw

noncomputable section

/-! ## (a) The continuum: radius-depth coordinates -/

/-- ADDED candidate encoding, adopts nothing. Radius-depth coordinates of a point: distance from
the axis `r = ‖x‖` and depth below the apex `D = 1 − h`. -/
def rd (p : Point) : ℝ × ℝ := (‖p.1‖, 1 - p.2)

/-- ADDED candidate encoding, adopts nothing. The mirror `(r, D) ↦ (D, r)`. -/
def mirror (q : ℝ × ℝ) : ℝ × ℝ := Prod.swap q

/-- The radius-depth square `[0, 1]²`. -/
def unitSq : Set (ℝ × ℝ) := Set.Icc 0 1 ×ˢ Set.Icc 0 1

/-- The outside part of the square: `D ≤ r`. -/
def outsideRD : Set (ℝ × ℝ) := {q | q ∈ unitSq ∧ q.2 ≤ q.1}

/-- The inside part of the square: `r ≤ D`. -/
def insideRD : Set (ℝ × ℝ) := {q | q ∈ unitSq ∧ q.1 ≤ q.2}

/-- The diagonal of the square: `r = D`. -/
def surfaceRD : Set (ℝ × ℝ) := {q | q ∈ unitSq ∧ q.1 = q.2}

theorem mirror_involutive : Function.Involutive mirror := fun q => Prod.swap_swap q

theorem mirror_eq_self_iff (q : ℝ × ℝ) : mirror q = q ↔ q.1 = q.2 := by
  obtain ⟨a, b⟩ := q
  simp only [mirror, Prod.swap_prod_mk, Prod.mk.injEq]
  constructor
  · rintro ⟨h, -⟩; exact h.symm
  · rintro rfl; exact ⟨rfl, rfl⟩

theorem mirror_unitSq : mirror '' unitSq = unitSq := by
  rw [show mirror = Prod.swap from rfl, unitSq, Set.image_swap_prod]

theorem mirror_mem_unitSq {q : ℝ × ℝ} : mirror q ∈ unitSq ↔ q ∈ unitSq := by
  obtain ⟨a, b⟩ := q
  simp only [mirror, unitSq, Prod.swap_prod_mk, Set.mem_prod]
  exact and_comm

/-- **(a)** The mirror carries the outside part onto the inside part. -/
theorem mirror_outside : mirror '' outsideRD = insideRD := by
  ext q
  constructor
  · rintro ⟨q', ⟨hq', hle⟩, rfl⟩
    exact ⟨mirror_mem_unitSq.2 hq', hle⟩
  · rintro ⟨hq, hle⟩
    refine ⟨mirror q, ⟨mirror_mem_unitSq.2 hq, hle⟩, mirror_involutive q⟩

/-- **(a)** and the inside part back onto the outside part. -/
theorem mirror_inside : mirror '' insideRD = outsideRD := by
  rw [← mirror_outside, Set.image_image]
  simp only [mirror_involutive _, Set.image_id']

theorem outside_union_inside : outsideRD ∪ insideRD = unitSq := by
  ext q
  simp only [outsideRD, insideRD, Set.mem_union, Set.mem_ofPred_eq]
  constructor
  · rintro (h | h) <;> exact h.1
  · intro h; rcases le_total q.2 q.1 with h' | h'
    · exact Or.inl ⟨h, h'⟩
    · exact Or.inr ⟨h, h'⟩

theorem outside_inter_inside : outsideRD ∩ insideRD = surfaceRD := by
  ext q
  simp only [outsideRD, insideRD, surfaceRD, Set.mem_inter_iff, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨⟨h, h1⟩, -, h2⟩; exact ⟨h, le_antisymm h2 h1⟩
  · rintro ⟨h, he⟩; exact ⟨⟨h, he.ge⟩, h, he.le⟩

/-- The mirror fixes the diagonal pointwise. -/
theorem mirror_surface {q : ℝ × ℝ} (hq : q ∈ surfaceRD) : mirror q = q :=
  (mirror_eq_self_iff q).2 hq.2

/-! ### Obelisk's sets in radius-depth coordinates -/

/-- **(a)** `Obelisk.cone` is the inside part. -/
theorem mem_cone_iff_rd (p : Point) : p ∈ cone ↔ rd p ∈ insideRD := by
  simp only [cone, insideRD, unitSq, rd, Set.mem_ofPred_eq, Set.mem_prod, Set.mem_Icc]
  constructor
  · rintro ⟨h0, h1, h2⟩
    exact ⟨⟨⟨norm_nonneg _, by linarith⟩, by linarith, by linarith⟩, h2⟩
  · rintro ⟨⟨-, h0, h1⟩, h2⟩
    exact ⟨by linarith, by linarith, h2⟩

/-- **(a)** The points whose two arms both land (`RightAngleLaw.Law`) are the outside part. -/
theorem law_iff_rd (p : Point) : Law p ↔ rd p ∈ outsideRD := by
  unfold Law
  rw [dropMeets_iff, acrossMeets_iff]
  simp only [outsideRD, unitSq, rd, Set.mem_ofPred_eq, Set.mem_prod, Set.mem_Icc]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3, h4, h5⟩
    exact ⟨⟨⟨norm_nonneg _, h1⟩, by linarith, by linarith⟩, h5⟩
  · rintro ⟨⟨⟨-, h1⟩, h2, h3⟩, h4⟩
    exact ⟨⟨h1, by linarith⟩, by linarith, by linarith, h4⟩

/-- **(a)** The slanted surface is the diagonal. -/
theorem mem_surface_iff_rd (p : Point) : p ∈ coneSurface ↔ rd p ∈ surfaceRD := by
  simp only [coneSurface, surfaceRD, unitSq, rd, Set.mem_ofPred_eq, Set.mem_prod, Set.mem_Icc]
  constructor
  · rintro ⟨h0, h1, h2⟩
    exact ⟨⟨⟨norm_nonneg _, by linarith⟩, by linarith, by linarith⟩, h2⟩
  · rintro ⟨⟨-, h0, h1⟩, h2⟩
    exact ⟨by linarith, by linarith, h2⟩

/-! ### The landings and the mirror point -/

/-- **(a) The landing radii are the radius-depth pair.** For a point whose two arms land, the arm
down lands at surface radius `r` and the arm across at surface radius `D = 1 − h`. -/
theorem landing_radii {p : Point} (h : Law p) :
    (‖(downPt p).1‖, ‖(acrossPt p).1‖) = rd p := by
  rw [(CastGeometry.acrossPt_coords h.2).1]
  rfl

/-- ADDED candidate encoding, adopts nothing. The mirror point: the fourth corner of the rectangle
whose other corners are the point, its down landing and its across landing; horizontally at the
across landing, at the height of the down landing. -/
def mirrorPt (p : Point) : Point := ((acrossPt p).1, (downPt p).2)

/-- **(a)** The mirror point's radius-depth pair is the mirror of the point's. -/
theorem rd_mirrorPt {p : Point} (h : AcrossMeets p) : rd (mirrorPt p) = mirror (rd p) := by
  simp only [rd, mirrorPt, mirror, Prod.swap_prod_mk, (CastGeometry.acrossPt_coords h).1, downPt]
  congr 1; ring

/-- **(a)** The mirror point of a point whose two arms land is in the solid cone. -/
theorem mirrorPt_mem_cone {p : Point} (h : Law p) : mirrorPt p ∈ cone := by
  rw [mem_cone_iff_rd, rd_mirrorPt h.2, ← mirror_outside]
  exact ⟨rd p, (law_iff_rd p).1 h, rfl⟩

/-- **(a) The mirror swaps the landings, first half.** The vertical through the mirror point
meets the surface at the point's across landing. -/
theorem downPt_mirrorPt {p : Point} (h : AcrossMeets p) : downPt (mirrorPt p) = acrossPt p := by
  have hc := (CastGeometry.acrossPt_coords h).1
  simp only [downPt, mirrorPt]
  rw [hc]
  refine Prod.ext rfl ?_
  simp only [acrossPt]; ring

/-- **(a) The mirror swaps the landings, second half.** Off the axis and below the top, the
horizontal through the mirror point meets the surface at the point's down landing. -/
theorem acrossPt_mirrorPt {p : Point} (hr : 0 < ‖p.1‖) (hh : p.2 < 1) :
    acrossPt (mirrorPt p) = downPt p := by
  have hD : 0 < 1 - p.2 := by linarith
  have hn : ‖((1 - p.2) / ‖p.1‖) • p.1‖ = 1 - p.2 := by
    rw [norm_smul_of_nonneg (div_nonneg hD.le hr.le), div_mul_cancel₀ _ hr.ne']
  simp only [acrossPt, mirrorPt, downPt]
  rw [hn]
  refine Prod.ext ?_ rfl
  simp only
  rw [smul_smul]
  have : (1 - (1 - ‖p.1‖)) / (1 - p.2) * ((1 - p.2) / ‖p.1‖) = 1 := by
    field_simp; ring
  rw [this, one_smul]

/-- **(a)** Off the axis and below the top, the mirror point of the mirror point is the point. -/
theorem mirrorPt_mirrorPt {p : Point} (hr : 0 < ‖p.1‖) (hh : p.2 < 1) :
    mirrorPt (mirrorPt p) = p := by
  have hD : 0 < 1 - p.2 := by linarith
  have hn : ‖((1 - p.2) / ‖p.1‖) • p.1‖ = 1 - p.2 := by
    rw [norm_smul_of_nonneg (div_nonneg hD.le hr.le), div_mul_cancel₀ _ hr.ne']
  have h2 := acrossPt_mirrorPt hr hh
  obtain ⟨x, w⟩ := p
  simp only [mirrorPt, downPt] at h2 ⊢
  refine Prod.ext ?_ ?_
  · have := congrArg Prod.fst h2; simpa only [mirrorPt] using this
  · simp only [acrossPt] at hn ⊢; rw [hn]; ring

/-- **(a) The limit at the top.** At the top height and off the axis the mirror point is on the
axis, and its mirror point is the apex, not the point: the direction round the axis is lost. -/
theorem mirrorPt_top {p : Point} (hr : 0 < ‖p.1‖) (hh : p.2 = 1) :
    mirrorPt p = (0, 1 - ‖p.1‖) ∧ mirrorPt (mirrorPt p) = apexPt ∧ mirrorPt (mirrorPt p) ≠ p := by
  have h1 : mirrorPt p = (0, 1 - ‖p.1‖) := by
    simp [mirrorPt, acrossPt, downPt, hh]
  refine ⟨h1, ?_, ?_⟩
  · rw [h1]; simp [mirrorPt, acrossPt, downPt, apexPt]
  · rw [h1]
    intro he
    have := congrArg (fun q : Point => ‖q.1‖) he
    simp [mirrorPt, acrossPt, downPt] at this
    linarith

/-! ### The mirror is a reflection only at 45° -/

/-- ADDED candidate encoding, adopts nothing. The mirror read in the half-plane (radius, height):
`(r, h) ↦ (1 − h, 1 − r)`. -/
def halfMirror (q : ℝ × ℝ) : ℝ × ℝ := (1 - q.2, 1 - q.1)

/-- The half-plane mirror is the radius-depth mirror conjugated by `h ↦ 1 − h`. -/
theorem halfMirror_eq (q : ℝ × ℝ) :
    halfMirror q = (fun a : ℝ × ℝ => (a.1, 1 - a.2)) (mirror (q.1, 1 - q.2)) := by
  simp [halfMirror, mirror]

/-- Squared Euclidean distance in the half-plane. -/
def sqd (a b : ℝ × ℝ) : ℝ := (a.1 - b.1) ^ 2 + (a.2 - b.2) ^ 2

/-- **(a)** The half-plane mirror preserves distances. -/
theorem halfMirror_dist (a b : ℝ × ℝ) : sqd (halfMirror a) (halfMirror b) = sqd a b := by
  simp only [sqd, halfMirror]; ring

/-- **(a)** It fixes exactly the surface line `r + h = 1`. -/
theorem halfMirror_fixed_iff (q : ℝ × ℝ) : halfMirror q = q ↔ q.1 + q.2 = 1 := by
  obtain ⟨r, h⟩ := q
  simp only [halfMirror, Prod.mk.injEq]
  constructor
  · rintro ⟨h1, -⟩; linarith
  · intro h1; constructor <;> linarith

/-- **(a)** The midpoint of a point and its image is on the surface line, and the displacement is
along the normal `(1, 1)`: it is the reflection in that line. -/
theorem halfMirror_reflection (q : ℝ × ℝ) :
    ((q.1 + (halfMirror q).1) / 2) + ((q.2 + (halfMirror q).2) / 2) = 1 ∧
      (halfMirror q).1 - q.1 = (halfMirror q).2 - q.2 := by
  simp only [halfMirror]; constructor <;> ring

/-- ADDED candidate encoding, adopts nothing, a counterfactual. For a cone of slope `k`
(`CastGeometry.surfaceK k`: radius `k(1 − h)` at height `h`), the fourth corner of the landing
rectangle of `(r, h)`: down landing at radius `r`, height `1 − r/k`; across landing at height
`h`, radius `k(1 − h)`. -/
def cornerMap (k : ℝ) (q : ℝ × ℝ) : ℝ × ℝ := (k * (1 - q.2), 1 - q.1 / k)

theorem cornerMap_one : cornerMap 1 = halfMirror := by
  funext q; simp [cornerMap, halfMirror]

/-- **(a) Only at 45°.** For `k > 0` the fourth-corner map of the slope-`k` cone preserves
distances exactly when `k = 1`. -/
theorem cornerMap_isometry_iff {k : ℝ} (hk : 0 < k) :
    (∀ a b, sqd (cornerMap k a) (cornerMap k b) = sqd a b) ↔ k = 1 := by
  constructor
  · intro h
    have h1 := h (0, 0) (1, 0)
    have e1 : sqd (cornerMap k (0, 0)) (cornerMap k (1, 0)) = (1 / k) ^ 2 := by
      simp only [sqd, cornerMap]; ring
    have e2 : sqd ((0 : ℝ), (0 : ℝ)) (1, 0) = 1 := by simp only [sqd]; ring
    rw [e1, e2] at h1
    have hu : 0 < 1 / k := by positivity
    have h0 : (1 / k - 1) * (1 / k + 1) = 0 := by ring_nf; ring_nf at h1; linarith
    rcases mul_eq_zero.1 h0 with h3 | h3
    · have h4 : 1 / k = 1 := by linarith
      exact ((div_eq_one_iff_eq hk.ne').1 h4).symm
    · linarith
  · rintro rfl; rw [cornerMap_one]; exact halfMirror_dist

/-! ## (b) The lattice -/

section Lattice

variable {n : ℕ}

/-- **(b)** The swap on `Fin n × Fin n` is an involution. -/
theorem swap_involutive : Function.Involutive (Prod.swap : Fin n × Fin n → Fin n × Fin n) :=
  Prod.swap_swap

/-- **(b)** It fixes exactly the diagonal, the surface places. -/
theorem swap_eq_self_iff (z : Fin n × Fin n) : z.swap = z ↔ z.1 = z.2 := by
  obtain ⟨a, b⟩ := z
  simp only [Prod.swap_prod_mk, Prod.mk.injEq]
  constructor
  · rintro ⟨h, -⟩; exact h.symm
  · rintro rfl; exact ⟨rfl, rfl⟩

/-- **(b)** It carries the region of `ConeSwitch.Place n` (`across ≤ down`) onto `down ≤ across`. -/
theorem swap_region :
    Prod.swap '' {z : Fin n × Fin n | z.2 ≤ z.1} = {z : Fin n × Fin n | z.1 ≤ z.2} := by
  ext z
  constructor
  · rintro ⟨y, hy, rfl⟩; exact hy
  · intro hz; exact ⟨z.swap, hz, Prod.swap_swap z⟩

theorem region_union :
    {z : Fin n × Fin n | z.2 ≤ z.1} ∪ {z | z.1 ≤ z.2} = Set.univ := by
  ext z; simp only [Set.mem_union, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
  exact le_total _ _

theorem region_inter :
    {z : Fin n × Fin n | z.2 ≤ z.1} ∩ {z | z.1 ≤ z.2} = {z | z.1 = z.2} := by
  ext z; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨h1, h2⟩; exact le_antisymm h2 h1
  · intro h; exact ⟨h.ge, h.le⟩

/-- ADDED candidate encoding, adopts nothing. The mirror as a one-to-one correspondence between
the cone's lattice places and the mirror region. -/
def placeMirror : ConeSwitch.Place n ≃ {z : Fin n × Fin n // z.1 ≤ z.2} where
  toFun x := ⟨x.1.swap, x.2⟩
  invFun y := ⟨y.1.swap, y.2⟩
  left_inv x := by ext <;> rfl
  right_inv y := by ext <;> rfl

/-- ADDED candidate encoding, adopts nothing. The cell square of the place cell `(i, j)` in
radius-depth coordinates: radius in surface cell `i`, depth in surface cell `j` (cells of length
`1/n`, as `ConeSwitch.mid`). -/
def cellSq (n : ℕ) (z : Fin n × Fin n) : Set (ℝ × ℝ) :=
  Set.Icc ((z.1 : ℝ) / n) (((z.1 : ℝ) + 1) / n) ×ˢ Set.Icc ((z.2 : ℝ) / n) (((z.2 : ℝ) + 1) / n)

/-- **(b)** The continuum mirror carries the cell square of `(i, j)` onto that of `(j, i)`. -/
theorem mirror_cellSq (z : Fin n × Fin n) : mirror '' cellSq n z = cellSq n z.swap := by
  rw [show mirror = Prod.swap from rfl, cellSq, Set.image_swap_prod]
  rfl

theorem cellSq_subset_unitSq (z : Fin n × Fin n) : cellSq n z ⊆ unitSq := by
  have hn : (0 : ℝ) < n := by
    have := z.1.pos; exact_mod_cast this
  have h1 : ((z.1 : ℝ) + 1) ≤ n := by exact_mod_cast z.1.isLt
  have h2 : ((z.2 : ℝ) + 1) ≤ n := by exact_mod_cast z.2.isLt
  rintro ⟨a, b⟩ ⟨⟨ha0, ha1⟩, hb0, hb1⟩
  refine ⟨⟨le_trans (by positivity) ha0, le_trans ha1 ?_⟩, le_trans (by positivity) hb0,
    le_trans hb1 ?_⟩
  · rw [div_le_one hn]; exact h1
  · rw [div_le_one hn]; exact h2

/-- **(b)** Strictly below the diagonal (`j < i`) a cell square lies in the outside part. -/
theorem cellSq_subset_outside {z : Fin n × Fin n} (h : z.2 < z.1) : cellSq n z ⊆ outsideRD := by
  have hn : (0 : ℝ) < n := by
    have := z.1.pos; exact_mod_cast this
  have hji : ((z.2 : ℝ) + 1) ≤ z.1 := by exact_mod_cast (Fin.lt_def.1 h)
  intro q hq
  refine ⟨cellSq_subset_unitSq z hq, ?_⟩
  obtain ⟨⟨ha0, -⟩, -, hb1⟩ := hq
  calc q.2 ≤ ((z.2 : ℝ) + 1) / n := hb1
    _ ≤ (z.1 : ℝ) / n := div_le_div_of_nonneg_right hji hn.le
    _ ≤ q.1 := ha0

/-- **(b)** Strictly above the diagonal (`i < j`) a cell square lies in the inside part. -/
theorem cellSq_subset_inside {z : Fin n × Fin n} (h : z.1 < z.2) : cellSq n z ⊆ insideRD := by
  intro q hq
  have hq' : mirror q ∈ cellSq n z.swap := by rw [← mirror_cellSq]; exact ⟨q, hq, rfl⟩
  have := cellSq_subset_outside (z := z.swap) h hq'
  rw [← mirror_inside] at this
  obtain ⟨q', hq'', he⟩ := this
  have : q' = q := mirror_involutive.injective he
  rw [← this]; exact hq''

/-- **(b) ConeSwitch's indexing is radius-depth.** For a point whose two arms land, its
radius-depth pair lies in the cell square of `(i, j)` exactly when its down landing radius lies in
surface cell `i` and its across landing radius in surface cell `j`: the place cell `(i, j)` of
`ConeSwitch` (down cell, across cell) is the (radius cell, depth cell). -/
theorem landing_cells {p : Point} (h : Law p) (z : Fin n × Fin n) :
    rd p ∈ cellSq n z ↔
      ‖(downPt p).1‖ ∈ Set.Icc ((z.1 : ℝ) / n) (((z.1 : ℝ) + 1) / n) ∧
      ‖(acrossPt p).1‖ ∈ Set.Icc ((z.2 : ℝ) / n) (((z.2 : ℝ) + 1) / n) := by
  rw [← landing_radii h]
  rfl

/-- **(b)** The mirror point of a point in the cell square of `(i, j)` lies in that of `(j, i)`. -/
theorem mirrorPt_cell {p : Point} (h : AcrossMeets p) {z : Fin n × Fin n}
    (hz : rd p ∈ cellSq n z) : rd (mirrorPt p) ∈ cellSq n z.swap := by
  rw [rd_mirrorPt h, ← mirror_cellSq]
  exact ⟨rd p, hz, rfl⟩

/-- **(b)** The share of a cell square in the outside part (`ConeSwitch.tri`: one below the
diagonal, a half on it, zero above) plus the share of its mirror image is one. -/
theorem tri_swap_add (z : Fin n × Fin n) : ConeSwitch.tri z.swap + ConeSwitch.tri z = 1 := by
  obtain ⟨a, b⟩ := z
  simp only [ConeSwitch.tri, Prod.swap_prod_mk]
  rcases lt_trichotomy a b with h | h | h
  · simp [h, h.ne', not_lt.2 h.le]
  · subst h; norm_num
  · simp [h, h.ne', not_lt.2 h.le]

/-! ### The wall's unfold -/

open ObeliskV1.TheWall ObeliskV1.ConeFolds ObeliskV1.DriftDiffusion ObeliskV1.RectangleSplit

/-- **(b) The unfold is mirror-symmetric.** -/
theorem fold_swap (v : ConeSwitch.Place n → ℝ) (z : Fin n × Fin n) :
    TheWall.fold v z.swap = TheWall.fold v z := by
  obtain ⟨i, j⟩ := z
  simp only [TheWall.fold, Prod.swap_prod_mk, pl_comm j i]
  by_cases h : i = j
  · subst h; rfl
  · simp [h, Ne.symm h]

theorem fold_comp_swap (v : ConeSwitch.Place n → ℝ) : TheWall.fold v ∘ Prod.swap = TheWall.fold v :=
  funext (fold_swap v)

/-- On the region itself the unfold is the pattern, halved off the diagonal. -/
theorem fold_on_place (v : ConeSwitch.Place n → ℝ) (x : ConeSwitch.Place n) :
    TheWall.fold v x.1 = if x.1.1 = x.1.2 then v x else v x / 2 := by
  have hpl : pl x.1.1 x.1.2 = x := Subtype.ext (Prod.ext (max_eq_left x.2) (min_eq_right x.2))
  simp only [TheWall.fold, hpl]

/-- **(b) The other half is the mirror image of the region.** At the mirror cell of a place (in
the region `i ≤ j`, the inside of the cone in radius-depth cell coordinates) the unfold takes the
place's value. -/
theorem fold_mirror_half (v : ConeSwitch.Place n → ℝ) (x : ConeSwitch.Place n) :
    TheWall.fold v (placeMirror x).1 = TheWall.fold v x.1 := fold_swap v x.1

/-- **(b) The inside half of the unfold.** At a cell `(i, j)` with `i ≤ j` (the inside of the
cone in radius-depth cell coordinates) the unfold carries the pattern at the mirror place
`(j, i)`, halved off the diagonal. -/
theorem fold_inside (v : ConeSwitch.Place n → ℝ) (z : Fin n × Fin n) (hz : z.1 ≤ z.2) :
    TheWall.fold v z = if z.1 = z.2 then v ⟨z.swap, hz⟩ else v ⟨z.swap, hz⟩ / 2 := by
  rw [← fold_swap v z, fold_on_place v ⟨z.swap, hz⟩]
  simp only [Prod.fst_swap, Prod.snd_swap, eq_comm]

/-- **(b) The unfoldings are exactly the mirror-symmetric patterns on the square.** -/
theorem range_fold :
    Set.range (TheWall.fold (n := n)) = {U | U ∘ Prod.swap = U} := by
  ext U
  constructor
  · rintro ⟨v, rfl⟩; exact fold_comp_swap v
  · intro hU
    have hU' : ∀ i j, U (i, j) = U (j, i) := fun i j => (congrFun hU (i, j)).symm
    exact fold_surj_symm U hU'

/-- **(b) The square's law with one profile is mirror-symmetric.** -/
theorem sqRate_swap (p q : ℕ → ℝ) (x y : Fin n × Fin n) :
    TheWall.sqRate p q x.swap y.swap = TheWall.sqRate p q x y := by
  simp only [TheWall.sqRate, rectRate, Prod.fst_swap, Prod.snd_swap]
  ring

theorem netFlow_comp_swap (p q : ℕ → ℝ) (U : Fin n × Fin n → ℝ) :
    netFlow (TheWall.sqRate p q) (U ∘ Prod.swap) = netFlow (TheWall.sqRate p q) U ∘ Prod.swap := by
  funext i
  simp only [netFlow, Function.comp]
  exact Fintype.sum_equiv (Equiv.prodComm (Fin n) (Fin n)) _ _ fun j => by
    simp only [Equiv.prodComm_apply]
    rw [sqRate_swap p q j i, sqRate_swap p q i j]

theorem flowStep_comp_swap (τ : ℝ) (p q : ℕ → ℝ) (U : Fin n × Fin n → ℝ) :
    flowStep τ (TheWall.sqRate p q) (U ∘ Prod.swap) = flowStep τ (TheWall.sqRate p q) U ∘ Prod.swap := by
  funext i
  simp only [flowStep, Function.comp, netFlow_comp_swap]

/-- **(b)** The run on the square keeps a mirror-symmetric start mirror-symmetric. -/
theorem flowRun_comp_swap (τ : ℝ) (p q : ℕ → ℝ) (U : Fin n × Fin n → ℝ)
    (hU : U ∘ Prod.swap = U) (t : ℕ) :
    flowRun τ (TheWall.sqRate p q) U t ∘ Prod.swap = flowRun τ (TheWall.sqRate p q) U t := by
  induction t with
  | zero => exact hU
  | succ t ih => rw [flowRun, ← flowStep_comp_swap, ih]

end Lattice

end

end ObeliskV1.ConeMirror

#print axioms ObeliskV1.ConeMirror.mirror_involutive
#print axioms ObeliskV1.ConeMirror.mirror_eq_self_iff
#print axioms ObeliskV1.ConeMirror.mirror_unitSq
#print axioms ObeliskV1.ConeMirror.mirror_outside
#print axioms ObeliskV1.ConeMirror.mirror_inside
#print axioms ObeliskV1.ConeMirror.outside_union_inside
#print axioms ObeliskV1.ConeMirror.outside_inter_inside
#print axioms ObeliskV1.ConeMirror.mirror_surface
#print axioms ObeliskV1.ConeMirror.mem_cone_iff_rd
#print axioms ObeliskV1.ConeMirror.law_iff_rd
#print axioms ObeliskV1.ConeMirror.mem_surface_iff_rd
#print axioms ObeliskV1.ConeMirror.landing_radii
#print axioms ObeliskV1.ConeMirror.rd_mirrorPt
#print axioms ObeliskV1.ConeMirror.mirrorPt_mem_cone
#print axioms ObeliskV1.ConeMirror.downPt_mirrorPt
#print axioms ObeliskV1.ConeMirror.acrossPt_mirrorPt
#print axioms ObeliskV1.ConeMirror.mirrorPt_mirrorPt
#print axioms ObeliskV1.ConeMirror.mirrorPt_top
#print axioms ObeliskV1.ConeMirror.halfMirror_eq
#print axioms ObeliskV1.ConeMirror.halfMirror_dist
#print axioms ObeliskV1.ConeMirror.halfMirror_fixed_iff
#print axioms ObeliskV1.ConeMirror.halfMirror_reflection
#print axioms ObeliskV1.ConeMirror.cornerMap_one
#print axioms ObeliskV1.ConeMirror.cornerMap_isometry_iff
#print axioms ObeliskV1.ConeMirror.swap_involutive
#print axioms ObeliskV1.ConeMirror.swap_eq_self_iff
#print axioms ObeliskV1.ConeMirror.swap_region
#print axioms ObeliskV1.ConeMirror.region_union
#print axioms ObeliskV1.ConeMirror.region_inter
#print axioms ObeliskV1.ConeMirror.placeMirror
#print axioms ObeliskV1.ConeMirror.mirror_cellSq
#print axioms ObeliskV1.ConeMirror.cellSq_subset_unitSq
#print axioms ObeliskV1.ConeMirror.cellSq_subset_outside
#print axioms ObeliskV1.ConeMirror.cellSq_subset_inside
#print axioms ObeliskV1.ConeMirror.landing_cells
#print axioms ObeliskV1.ConeMirror.mirrorPt_cell
#print axioms ObeliskV1.ConeMirror.tri_swap_add
#print axioms ObeliskV1.ConeMirror.fold_swap
#print axioms ObeliskV1.ConeMirror.fold_comp_swap
#print axioms ObeliskV1.ConeMirror.fold_on_place
#print axioms ObeliskV1.ConeMirror.fold_mirror_half
#print axioms ObeliskV1.ConeMirror.fold_inside
#print axioms ObeliskV1.ConeMirror.range_fold
#print axioms ObeliskV1.ConeMirror.sqRate_swap
#print axioms ObeliskV1.ConeMirror.netFlow_comp_swap
#print axioms ObeliskV1.ConeMirror.flowStep_comp_swap
#print axioms ObeliskV1.ConeMirror.flowRun_comp_swap
