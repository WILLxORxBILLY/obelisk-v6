import ObeliskV6.Analysis.V1.Wedges

/-! **Carried into v6** from obelisk v1 (GitHub `obelisk-theory`), `theory/proofs/lean/Obelisk/Attraction.lean` at main `3a067ad6` (contained in obelisk-theory main `6eb1683`); Lean 4.34. Namespace `Obelisk` is renamed `ObeliskV1`; imports point here. Proofs unchanged except local fixes for Lean 4.36 and the Physlib Mathlib. Quotations of the owner inside comments are replaced by a marker; the words stay in the source repository. v1 has its own geometry; nothing here is stated on the primitives of `Obelisk/Primitives.lean`. Record labels (W-, TC-, R-, S-) are v1's. -/


/-!
# Attraction: two cells never push apart (tracker #72)

**Note 2026-11-11 (agent-written, seal, MUST-DO item 17, tracker #132).** TC-032
(`theory/changes/TC-032-archive-tent-and-envelope-measure.md`, applied 2026-11-10) archived the tent
and the drawing rules that had been landed on as the basis for drawing the envelope: they are no
longer part of the theory and are kept as a historical artifact. Will: [the owner's words; kept in the source repository] (W-086); and, on the scope, [the owner's words; kept in the source repository] (W-087). Its theorem (two cells never push
apart: `volume_pair_le_wallRefl`, `volume_pair_mono_angle` and their instances) is about the drawn
volume of a pair under the archived drawings (the tent, the sector, the sweep) or any equivariant,
polarized union rule, read through the motion law of W-030. The wall reflection and its measure
facts (`wallRefl` and the rest) name no drawing. L3, V, the State Law and the residual volume are
not touched by TC-032 (W-087). The results in this file stand as mathematics and as history, not as
theory; this note changes no statement, definition or proof.

**Note, 2026-11-10 (agent-written; Claude Code session 62d1a55c; TC-036, W-091).** The angle test
from A (the pairing measured from A, `Interior.pair` on `Interior.fromA`; "opposes", `Interior.Opp`;
the dual interior, `Interior.exprInterior` and `Interior.dual`; and what is built on them) left the
theory on 2026-11-10. Will: [the owner's words; kept in the source repository] (W-091; `theory/changes/TC-036-angle-test-from-a-out.md`). The results in this file stand
as mathematics and as history, not as theory; this note changes no statement, definition or proof.

*Rest on the angle test:* the pairing lemmas under the wall reflection
(`pair_fromA_wallReflPt_left`, `pair_fromA_sub_wallReflPt`), the `Cdir` symmetries
(`Cdir_wallEquivariant`, `Cdir_wallPolarized`) and the sector results (`Sec_wallEquivariant`,
`Sec_wallPolarized`, `Sec_volume_oneCell_eq`, `Sec_volume_pair_eq_of_apart`,
`Sec_volume_pair_mono_angle`, `Sec_gap_pair_mono_angle`, `Sec_volume_pair_le_of_apart`);
`volume_pair_mono_angle_left` uses it in its proof only. *Do not rest on it:* the wall reflection
and its measure facts (`wallRefl`, `wallReflPt`, `wallReflEquiv`, `measurePreserving_wallReflEquiv`,
...), `WallEquivariant`, `WallPolarized`, the general union-rule results (`volume_pair_le_wallRefl`,
`volume_pair_mono_angle`, `unionGap_pair_mono_angle`, ...) and every tent and sweep result (54
declarations).

The sector drawing `CellRules.Sec` is built on `Interior.Cdir`, which is defined by the pairing's
sign, so every result about `Sec` rests on the angle test even where its statement does not name the
pairing.

Measures along lines from A used here (`distA`, `halfWidth`) are kept as quantities only: no meaning
and no constraint is attached to them (Will, 2026-11-10, ledger
`dec-20261110-measures-from-a-kept-no-meaning`).

Where text below calls any of this ruled, approved, adopted, core or theory, it records the status
before 2026-11-10.

Research packet #30 (`records/runs/20261026-attraction-map/PACKET.md`, T1, as corrected by the set
review `records/runs/20261026-research-packet-review/`) proved in prose: for any two cells and any
of the three candidate drawings (tent `shadowOf`, sector `Sec`, sweep `sweep`), turning one cell
about the axis away from the other, keeping its height and its distance from the axis, never lowers
the drawn volume of the pair; so under the declared synthetic law of W-030 (each cell moves to
shrink the drawn region fastest), the sideways pull between two cells is toward each other or
nothing. This module states and proves that in the existing encodings.

Contents:

1. **Walls.** A wall is a vertical plane through the axis, with unit horizontal normal `n`.
   `wallRefl n` reflects the horizontal plane in it, `wallReflPt n` reflects a point (height kept).
   It is a linear isometry and preserves volume (`volume_preimage_wallReflPt`, for every set).
2. **Two properties of a drawing.** `WallEquivariant W`: reflecting the cell in a wall reflects its
   region. `WallPolarized W`: for a cell on the closed positive side of a wall, a point on that side
   whose mirror image lies in the region lies in the region itself (the region is, point for point
   across the wall, at least as large on the cell's side). The one geometric input is the two-point
   inequality `norm_wallRefl_sub_le`: a point and a centre on the same side of a wall are no farther
   apart than the point's mirror image and the centre. All three drawings have both properties
   (`shadowOf_`, `Sec_`, `sweep_wallEquivariant`, `..._wallPolarized`).
3. **A lone cell.** Its drawn volume depends only on its height and its distance from the axis
   (`volume_oneCell_eq`): a lone cell has no sideways pull.
4. **Apart pairs (corollary of `Wedges.lean`).** While the two cells' wedges are apart, the pair's
   drawn volume does not depend on the angle between them (`volume_pair_eq_of_apart`): the pull has
   no sideways component at all.
5. **The theorem.** `volume_pair_le_wallRefl`: reflecting the second cell in a wall that has both
   cells on its closed positive side never lowers the pair's drawn volume (two-point rearrangement).
   `volume_pair_mono_angle`: for cells `q`, `q'` at the same height and distance from the axis,
   `angle p.1 q.1 ≤ angle p.1 q'.1` gives `vol(cone ∪ W p ∪ W q) ≤ vol(cone ∪ W p ∪ W q')`, which
   is #30 T1 for every equivariant, polarized drawing; instances for the three drawings, a gap form,
   and `volume_pair_le_of_apart` (any turn that makes the wedges apart gives the largest volume).

**Status.** Research consequences and candidate-rule facts with proof status only. ADDED encoding
choices: `wallRefl`, `wallReflLin`, `wallReflIsom`, `wallReflPt`, `wallReflPtLin`, `wallReflEquiv`,
`WallEquivariant`, `WallPolarized`. No drawing rule is selected; the law of motion (W-030) is a
declared synthetic law for test worlds and is not encoded here: the statements are about the drawn
volume, whose negative gradient W-030's law follows. The gradient itself, differentiability of the
pair volume, three or more cells, and the computed findings of #30 (S1-S6: how strong the pull is,
when close pairs meet) are not in Lean.
-/

namespace ObeliskV1.Interior

open MeasureTheory Real ObeliskV1 InnerProductGeometry

noncomputable section

/-! ## 1. Walls through the axis -/

/-- ADDED: reflection of the horizontal plane in the line orthogonal to `n` (for `‖n‖ = 1`). -/
def wallRefl (n : Plane) (v : Plane) : Plane := v - (2 * inner ℝ v n) • n

lemma inner_wallRefl_left {n : Plane} (v w : Plane) :
    inner ℝ (wallRefl n v) w = inner ℝ v w - 2 * inner ℝ v n * inner ℝ n w := by
  simp only [wallRefl, inner_sub_left, real_inner_smul_left]

lemma inner_wallRefl_n {n : Plane} (hn : ‖n‖ = 1) (v : Plane) :
    inner ℝ (wallRefl n v) n = - inner ℝ v n := by
  rw [inner_wallRefl_left, real_inner_self_eq_norm_sq, hn]; ring

lemma wallRefl_wallRefl {n : Plane} (hn : ‖n‖ = 1) (v : Plane) :
    wallRefl n (wallRefl n v) = v := by
  rw [wallRefl, inner_wallRefl_n hn, wallRefl]
  module

/-- The reflection is self-adjoint. -/
lemma inner_wallRefl_comm {n : Plane} (v w : Plane) :
    inner ℝ (wallRefl n v) w = inner ℝ v (wallRefl n w) := by
  rw [inner_wallRefl_left]
  simp only [wallRefl, inner_sub_right, real_inner_smul_right]
  rw [real_inner_comm n w]
  ring

lemma inner_wallRefl_wallRefl {n : Plane} (hn : ‖n‖ = 1) (v w : Plane) :
    inner ℝ (wallRefl n v) (wallRefl n w) = inner ℝ v w := by
  rw [inner_wallRefl_comm, wallRefl_wallRefl hn]

lemma norm_wallRefl {n : Plane} (hn : ‖n‖ = 1) (v : Plane) : ‖wallRefl n v‖ = ‖v‖ := by
  have h := inner_wallRefl_wallRefl hn v v
  rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at h
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 h

lemma wallRefl_of_inner_eq_zero {n v : Plane} (h : inner ℝ v n = 0) : wallRefl n v = v := by
  simp [wallRefl, h]

/-- ADDED: the reflection as a linear map. -/
def wallReflLin (n : Plane) : Plane →ₗ[ℝ] Plane where
  toFun := wallRefl n
  map_add' x y := by simp only [wallRefl, inner_add_left]; module
  map_smul' c x := by simp only [wallRefl, real_inner_smul_left, RingHom.id_apply]; module

lemma wallRefl_sub {n : Plane} (v w : Plane) : wallRefl n (v - w) = wallRefl n v - wallRefl n w :=
  (wallReflLin n).map_sub v w

lemma wallRefl_smul {n : Plane} (c : ℝ) (v : Plane) : wallRefl n (c • v) = c • wallRefl n v :=
  (wallReflLin n).map_smul c v

/-- ADDED: the reflection as a linear isometry equivalence. -/
def wallReflIsom (n : Plane) (hn : ‖n‖ = 1) : Plane ≃ₗᵢ[ℝ] Plane :=
  (LinearEquiv.ofInvolutive (wallReflLin n) (fun v => wallRefl_wallRefl hn v)).isometryOfInner
    (fun v w => inner_wallRefl_wallRefl hn v w)

/-- ADDED: reflection of a point in the wall (horizontal part reflected, height kept). -/
def wallReflPt (n : Plane) (p : Point) : Point := (wallRefl n p.1, p.2)

lemma wallReflPt_wallReflPt {n : Plane} (hn : ‖n‖ = 1) (p : Point) :
    wallReflPt n (wallReflPt n p) = p := by
  simp [wallReflPt, wallRefl_wallRefl hn]

/-- ADDED: the reflection of points as a measurable equivalence. -/
def wallReflEquiv (n : Plane) (hn : ‖n‖ = 1) : Point ≃ᵐ Point :=
  (wallReflIsom n hn).toHomeomorph.toMeasurableEquiv.prodCongr (MeasurableEquiv.refl ℝ)

theorem measurePreserving_wallReflEquiv {n : Plane} (hn : ‖n‖ = 1) :
    MeasurePreserving (wallReflEquiv n hn) volume volume := by
  rw [Measure.volume_eq_prod]
  exact (wallReflIsom n hn).measurePreserving.prod (MeasurePreserving.id volume)

/-- Reflection in a wall preserves the volume of every set (no measurability needed). -/
theorem volume_preimage_wallReflPt {n : Plane} (hn : ‖n‖ = 1) (S : Set Point) :
    volume (wallReflPt n ⁻¹' S) = volume S :=
  (measurePreserving_wallReflEquiv hn).measure_preimage_equiv S

lemma wallReflPt_mem_cone {n : Plane} (hn : ‖n‖ = 1) {x : Point} :
    wallReflPt n x ∈ cone ↔ x ∈ cone := by
  simp only [cone, wallReflPt, Set.mem_ofPred_eq, norm_wallRefl hn]

/-- **The two-point inequality.** For a point `y` on the closed negative side of the wall and a
centre `a` on its closed positive side, the mirror image of `y` is no farther from `a` than `y`. -/
theorem norm_wallRefl_sub_le {n : Plane} (hn : ‖n‖ = 1) {y a : Plane} (hy : inner ℝ y n ≤ 0)
    (ha : 0 ≤ inner ℝ a n) : ‖wallRefl n y - a‖ ≤ ‖y - a‖ := by
  have e1 := norm_sub_sq_real (wallRefl n y) a
  have e2 := norm_sub_sq_real y a
  rw [norm_wallRefl hn, inner_wallRefl_left, real_inner_comm a n] at e1
  have hsq : ‖wallRefl n y - a‖ ^ 2 ≤ ‖y - a‖ ^ 2 := by
    rw [e1, e2]; nlinarith [mul_nonpos_of_nonpos_of_nonneg hy ha]
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 hsq

/-! ## 2. Equivariant and polarized drawings -/

/-- ADDED: reflecting the cell in any wall reflects its region. -/
def WallEquivariant (W : Point → Set Point) : Prop :=
  ∀ n : Plane, ‖n‖ = 1 → ∀ p x, x ∈ W (wallReflPt n p) → wallReflPt n x ∈ W p

/-- ADDED: for a cell on the closed positive side of a wall, every point on that side whose mirror
image lies in the cell's region lies in the region itself. -/
def WallPolarized (W : Point → Set Point) : Prop :=
  ∀ n : Plane, ‖n‖ = 1 → ∀ p, 0 ≤ inner ℝ p.1 n → ∀ x, 0 ≤ inner ℝ x.1 n →
    wallReflPt n x ∈ W p → x ∈ W p

theorem mem_wallReflPt_iff {W : Point → Set Point} (hE : WallEquivariant W) {n : Plane}
    (hn : ‖n‖ = 1) (p x : Point) : x ∈ W (wallReflPt n p) ↔ wallReflPt n x ∈ W p := by
  refine ⟨hE n hn p x, fun h => ?_⟩
  have := hE n hn (wallReflPt n p) (wallReflPt n x)
  rw [wallReflPt_wallReflPt hn, wallReflPt_wallReflPt hn] at this
  exact this h

/-- The one-cell drawn region of the reflected cell is the reflected region. -/
theorem preimage_oneCell_wallReflPt {W : Point → Set Point} (hE : WallEquivariant W)
    {n : Plane} (hn : ‖n‖ = 1) (p : Point) :
    wallReflPt n ⁻¹' (cone ∪ W p) = cone ∪ W (wallReflPt n p) := by
  ext x
  simp only [Set.mem_preimage, Set.mem_union, wallReflPt_mem_cone hn, mem_wallReflPt_iff hE hn]

/-- Polarization of the one-cell drawn region (the cone is symmetric in every wall). -/
theorem oneCell_polarized {W : Point → Set Point} (hP : WallPolarized W) {n : Plane}
    (hn : ‖n‖ = 1) {p : Point} (hp : 0 ≤ inner ℝ p.1 n) {x : Point} (hx : 0 ≤ inner ℝ x.1 n)
    (h : wallReflPt n x ∈ cone ∪ W p) : x ∈ cone ∪ W p := by
  rcases h with h | h
  · exact Or.inl ((wallReflPt_mem_cone hn).1 h)
  · exact Or.inr (hP n hn p hp x hx h)

/-! ### The tent -/

/-- The linear map of points behind `wallReflPt`. -/
def wallReflPtLin (n : Plane) : Point →ₗ[ℝ] Point := (wallReflLin n).prodMap LinearMap.id

lemma wallReflPtLin_apply (n : Plane) (p : Point) : wallReflPtLin n p = wallReflPt n p := rfl

theorem shadowOf_wallEquivariant : WallEquivariant shadowOf := by
  intro n hn p x hx
  have hsub : {wallReflPt n p} ∪ cone ⊆ wallReflPtLin n ⁻¹' shadowOf p := by
    rintro y (hy | hy)
    · rw [Set.mem_singleton_iff] at hy
      subst hy
      show wallReflPt n (wallReflPt n p) ∈ shadowOf p
      rw [wallReflPt_wallReflPt hn]
      exact subset_convexHull ℝ _ (Or.inl rfl)
    · exact subset_convexHull ℝ _ (Or.inr ((wallReflPt_mem_cone hn).2 hy))
  exact convexHull_min hsub ((convex_convexHull ℝ _).linear_preimage (wallReflPtLin n)) hx

theorem shadowOf_wallPolarized : WallPolarized shadowOf := by
  intro n hn p hp x hx h
  have hne : cone.Nonempty := ⟨apexPt, apex_mem_cone⟩
  have hmem : ∀ y : Point, y ∈ shadowOf p ↔ ∃ c ∈ cone, y ∈ segment ℝ p c := by
    intro y
    rw [shadowOf, Set.singleton_union, convexHull_insert hne, convex_cone.convexHull_eq,
      convexJoin_singleton_left, Set.mem_iUnion₂]
    simp only [exists_prop]
  obtain ⟨c, hc, a, b, ha, hb, hab, hy⟩ := (hmem _).1 h
  have hy1 : a • p.1 + b • c.1 = wallRefl n x.1 := congrArg Prod.fst hy
  have hy2 : a * p.2 + b * c.2 = x.2 := congrArg Prod.snd hy
  -- the two-point inequality with centre `a • p.1`
  have key : ‖x.1 - a • p.1‖ ≤ ‖b • c.1‖ := by
    have h2 := norm_wallRefl_sub_le hn (y := wallRefl n x.1) (a := a • p.1)
      (by rw [inner_wallRefl_n hn]; linarith)
      (by rw [real_inner_smul_left]; exact mul_nonneg ha hp)
    rw [wallRefl_wallRefl hn, ← hy1, add_sub_cancel_left] at h2
    exact h2
  rcases hb.eq_or_lt with hb0 | hbpos
  · -- `b = 0`: the mirror image is `p`, and so is `x`
    subst hb0
    have ha1 : a = 1 := by linarith
    subst ha1
    rw [zero_smul, norm_zero, one_smul] at key
    have e1 : x.1 = p.1 := sub_eq_zero.1 (norm_le_zero_iff.1 key)
    have e2 : x.2 = p.2 := by linarith
    have : x = p := Prod.ext e1 e2
    rw [this]
    exact subset_convexHull ℝ _ (Or.inl rfl)
  · refine (hmem x).2 ⟨(b⁻¹ • (x.1 - a • p.1), c.2), ⟨hc.1, hc.2.1, ?_⟩, a, b, ha, hb, hab, ?_⟩
    · show ‖b⁻¹ • (x.1 - a • p.1)‖ ≤ 1 - c.2
      rw [norm_smul, norm_inv, Real.norm_of_nonneg hb]
      rw [norm_smul, Real.norm_of_nonneg hb] at key
      calc b⁻¹ * ‖x.1 - a • p.1‖ ≤ b⁻¹ * (b * ‖c.1‖) :=
            mul_le_mul_of_nonneg_left key (inv_nonneg.2 hb)
        _ = ‖c.1‖ := by field_simp
        _ ≤ 1 - c.2 := hc.2.2
    · refine Prod.ext ?_ ?_
      · show a • p.1 + b • (b⁻¹ • (x.1 - a • p.1)) = x.1
        rw [smul_smul, mul_inv_cancel₀ hbpos.ne', one_smul]; abel
      · show a * p.2 + b * c.2 = x.2
        exact hy2

/-! ### The sector -/

/-- The pairing at A sees a reflected direction as the reflected pairing. -/
lemma pair_fromA_wallReflPt_left {n : Plane} (r y : Point) :
    pair (fromA (wallReflPt n r)) (fromA y) = pair (fromA r) (fromA (wallReflPt n y)) := by
  simp only [pair, fromA, wallReflPt, inner_wallRefl_comm]

/-- Moving a point across the wall to the cell's side changes the pairing with a direction `r` by
`2⟪x.1, n⟫⟪r.1, n⟫`. -/
lemma pair_fromA_sub_wallReflPt {n : Plane} (r x : Point) :
    pair (fromA r) (fromA x) - pair (fromA r) (fromA (wallReflPt n x)) =
      2 * inner ℝ x.1 n * inner ℝ r.1 n := by
  simp only [pair, fromA, wallReflPt, wallRefl, inner_sub_right, real_inner_smul_right]
  rw [real_inner_comm n r.1]; ring

lemma distA_wallReflPt {n : Plane} (hn : ‖n‖ = 1) (x : Point) :
    distA (wallReflPt n x) = distA x := by
  simp only [distA, wallReflPt, norm_wallRefl hn]

theorem Cdir_wallEquivariant {n : Plane} (hn : ‖n‖ = 1) {p x : Point}
    (hx : x ∈ Cdir {wallReflPt n p}) : wallReflPt n x ∈ Cdir {p} := by
  rw [mem_Cdir] at hx ⊢
  intro r hr
  have h := hx (wallReflPt n r) (by
    rintro y (hy | hy)
    · rw [pair_fromA_wallReflPt_left]
      exact hr _ (Or.inl ((wallReflPt_mem_cone hn).2 hy))
    · rw [Set.mem_singleton_iff] at hy
      subst hy
      rw [pair_fromA_wallReflPt_left, wallReflPt_wallReflPt hn]
      exact hr _ (Or.inr rfl))
  rwa [pair_fromA_wallReflPt_left] at h

theorem Sec_wallEquivariant : WallEquivariant Sec := by
  intro n hn p x ⟨hs, hc, hd⟩
  refine ⟨hs, Cdir_wallEquivariant hn hc, ?_⟩
  rw [distA_wallReflPt hn]
  rwa [distA_wallReflPt hn] at hd

/-- Polarization of the cell's fan of directions at A: the dual argument splits on the side of the
wall on which the testing direction `r` lies; on the far side, its mirror image is also a test. -/
theorem Cdir_wallPolarized {n : Plane} (hn : ‖n‖ = 1) {p : Point} (hp : 0 ≤ inner ℝ p.1 n)
    {x : Point} (hx : 0 ≤ inner ℝ x.1 n) (h : wallReflPt n x ∈ Cdir {p}) : x ∈ Cdir {p} := by
  rw [mem_Cdir] at h ⊢
  intro r hr
  rcases le_or_gt 0 (inner ℝ r.1 n) with hrn | hrn
  · have h1 := h r hr
    have h2 := pair_fromA_sub_wallReflPt (n := n) r x
    nlinarith [mul_nonneg hx hrn]
  · have hr' : ∀ y ∈ cone ∪ {p}, 0 ≤ pair (fromA (wallReflPt n r)) (fromA y) := by
      rintro y (hy | hy)
      · rw [pair_fromA_wallReflPt_left]
        exact hr _ (Or.inl ((wallReflPt_mem_cone hn).2 hy))
      · rw [Set.mem_singleton_iff] at hy
        subst hy
        rw [pair_fromA_wallReflPt_left]
        have e := pair_fromA_sub_wallReflPt (n := n) r y
        have h0 := hr y (Or.inr rfl)
        nlinarith [mul_nonneg hp (neg_nonneg.2 hrn.le)]
    have h1 := h (wallReflPt n r) hr'
    rwa [pair_fromA_wallReflPt_left, wallReflPt_wallReflPt hn] at h1

theorem Sec_wallPolarized : WallPolarized Sec := by
  intro n hn p hp x hx ⟨hs, hc, hd⟩
  exact ⟨hs, Cdir_wallPolarized hn hp hx hc, by rwa [distA_wallReflPt hn] at hd⟩

/-! ### The sweep -/

theorem sweep_wallEquivariant : WallEquivariant sweep := by
  intro n hn p x ⟨hs, t, ht, hx⟩
  refine ⟨hs, t, ht, ?_⟩
  have e : wallRefl n x.1 - t • p.1 = wallRefl n (x.1 - t • (wallReflPt n p).1) := by
    rw [wallRefl_sub, wallRefl_smul]
    show wallRefl n x.1 - t • p.1 = wallRefl n x.1 - t • wallRefl n (wallRefl n p.1)
    rw [wallRefl_wallRefl hn]
  show ‖wallRefl n x.1 - t • p.1‖ ≤ 1 - t * (1 - p.2) - x.2
  rw [e, norm_wallRefl hn]
  exact hx

theorem sweep_wallPolarized : WallPolarized sweep := by
  intro n hn p hp x hx ⟨hs, t, ht, hy⟩
  refine ⟨hs, t, ht, ?_⟩
  have h2 := norm_wallRefl_sub_le hn (y := wallRefl n x.1) (a := t • p.1)
    (by rw [inner_wallRefl_n hn]; linarith)
    (by rw [real_inner_smul_left]; exact mul_nonneg ht.1 hp)
  rw [wallRefl_wallRefl hn] at h2
  exact h2.trans hy

/-! ## 3. A lone cell: no sideways pull -/

/-- Two horizontal vectors of equal length are exchanged by the reflection in the wall orthogonal
to their difference; that wall has the first on its closed positive side, and every vector making
at least as large an inner product with the first as with the second. -/
theorem exists_wall {u u' : Plane} (hnorm : ‖u‖ = ‖u'‖) (hne : u ≠ u') :
    ∃ n : Plane, ‖n‖ = 1 ∧ wallRefl n u = u' ∧ 0 ≤ inner ℝ u n ∧
      ∀ v : Plane, inner ℝ v u' ≤ inner ℝ v u → 0 ≤ inner ℝ v n := by
  set d := u - u' with hd
  have hd0 : d ≠ 0 := sub_ne_zero.2 hne
  have hdpos : 0 < ‖d‖ := norm_pos_iff.2 hd0
  refine ⟨‖d‖⁻¹ • d, ?_, ?_, ?_, ?_⟩
  · rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hdpos.ne']
  · -- ⟪u, d⟫ = ‖d‖² / 2
    have hud : inner ℝ u d = ‖d‖ ^ 2 / 2 := by
      have := norm_sub_sq_real u u'
      rw [← hd, ← hnorm] at this
      rw [hd, inner_sub_right, real_inner_self_eq_norm_sq]
      linarith
    rw [wallRefl, real_inner_smul_right, hud, smul_smul]
    have : 2 * (‖d‖⁻¹ * (‖d‖ ^ 2 / 2)) * ‖d‖⁻¹ = 1 := by field_simp
    rw [this, one_smul, hd]; abel
  · rw [real_inner_smul_right]
    have hud : 0 ≤ inner ℝ u d := by
      have := norm_sub_sq_real u u'
      rw [← hd, ← hnorm] at this
      rw [hd, inner_sub_right, real_inner_self_eq_norm_sq]
      nlinarith [sq_nonneg ‖d‖]
    exact mul_nonneg (inv_nonneg.2 (norm_nonneg _)) hud
  · intro v hv
    rw [real_inner_smul_right, hd, inner_sub_right]
    exact mul_nonneg (inv_nonneg.2 (norm_nonneg _)) (by linarith)

/-- **A lone cell's drawn volume depends only on its height and its distance from the axis.** So a
lone cell's pull has no sideways component. -/
theorem volume_oneCell_eq {W : Point → Set Point} (hE : WallEquivariant W) {q q' : Point}
    (hnorm : ‖q.1‖ = ‖q'.1‖) (hh : q.2 = q'.2) :
    volume (cone ∪ W q') = volume (cone ∪ W q) := by
  by_cases he : q.1 = q'.1
  · rw [show q' = q from Prod.ext he.symm hh.symm]
  obtain ⟨n, hn, hr, -, -⟩ := exists_wall hnorm he
  have hq' : wallReflPt n q = q' := Prod.ext hr hh
  rw [← hq', ← preimage_oneCell_wallReflPt hE hn, volume_preimage_wallReflPt hn]

theorem shadowOf_volume_oneCell_eq {q q' : Point} (hnorm : ‖q.1‖ = ‖q'.1‖) (hh : q.2 = q'.2) :
    volume (cone ∪ shadowOf q') = volume (cone ∪ shadowOf q) :=
  volume_oneCell_eq shadowOf_wallEquivariant hnorm hh

theorem Sec_volume_oneCell_eq {q q' : Point} (hnorm : ‖q.1‖ = ‖q'.1‖) (hh : q.2 = q'.2) :
    volume (cone ∪ Sec q') = volume (cone ∪ Sec q) :=
  volume_oneCell_eq Sec_wallEquivariant hnorm hh

theorem sweep_volume_oneCell_eq {q q' : Point} (hnorm : ‖q.1‖ = ‖q'.1‖) (hh : q.2 = q'.2) :
    volume (cone ∪ sweep q') = volume (cone ∪ sweep q) :=
  volume_oneCell_eq sweep_wallEquivariant hnorm hh

/-! ## 4. Apart pairs: no sideways pull at all (corollary of `Wedges.lean`) -/

lemma halfWidth_eq_of {q q' : Point} (hnorm : ‖q.1‖ = ‖q'.1‖) (hh : q.2 = q'.2) :
    halfWidth q = halfWidth q' := by
  simp only [halfWidth, hnorm, hh]

/-- **Apart pairs.** For slab cells `q`, `q'` at the same height and distance from the axis, each
with its wedge apart from `p`'s, the pair's drawn volume is the same: while the wedges are apart,
turning one cell about the axis does not change the drawn volume, so the pull has no sideways
component. (The drawn volume is the two one-cell volumes less the cone's, `volume_unionRule_pair`,
and a lone cell's volume does not depend on its azimuth, `volume_oneCell_eq`.) -/
theorem volume_pair_eq_of_apart {W : Point → Set Point} (hW : WedgeBounded W)
    (hE : WallEquivariant W) {p q q' : Point} (hp : p ∈ slab) (hq : q ∈ slab) (hq' : q' ∈ slab)
    (hnorm : ‖q.1‖ = ‖q'.1‖) (hh : q.2 = q'.2) (h : WedgesApart p q) (h' : WedgesApart p q') :
    volume (unionRule W {p, q'}) = volume (unionRule W {p, q}) := by
  have e := volume_unionRule_pair hW hp hq h
  have e' := volume_unionRule_pair hW hp hq' h'
  rw [volume_oneCell_eq hE hnorm hh, ← e] at e'
  exact (ENNReal.add_left_inj volume_cone_ne_top).1 e'

theorem shadowOf_volume_pair_eq_of_apart {p q q' : Point} (hp : p ∈ slab) (hq : q ∈ slab)
    (hq' : q' ∈ slab) (hnorm : ‖q.1‖ = ‖q'.1‖) (hh : q.2 = q'.2) (h : WedgesApart p q)
    (h' : WedgesApart p q') :
    volume (unionRule shadowOf {p, q'}) = volume (unionRule shadowOf {p, q}) :=
  volume_pair_eq_of_apart shadowOf_wedgeBounded shadowOf_wallEquivariant hp hq hq' hnorm hh h h'

theorem Sec_volume_pair_eq_of_apart {p q q' : Point} (hp : p ∈ slab) (hq : q ∈ slab)
    (hq' : q' ∈ slab) (hnorm : ‖q.1‖ = ‖q'.1‖) (hh : q.2 = q'.2) (h : WedgesApart p q)
    (h' : WedgesApart p q') :
    volume (unionRule Sec {p, q'}) = volume (unionRule Sec {p, q}) :=
  volume_pair_eq_of_apart Sec_wedgeBounded Sec_wallEquivariant hp hq hq' hnorm hh h h'

theorem sweep_volume_pair_eq_of_apart {p q q' : Point} (hp : p ∈ slab) (hq : q ∈ slab)
    (hq' : q' ∈ slab) (hnorm : ‖q.1‖ = ‖q'.1‖) (hh : q.2 = q'.2) (h : WedgesApart p q)
    (h' : WedgesApart p q') :
    volume (unionRule sweep {p, q'}) = volume (unionRule sweep {p, q}) :=
  volume_pair_eq_of_apart sweep_wedgeBounded sweep_wallEquivariant hp hq hq' hnorm hh h h'

/-! ## 5. Two cells never push apart -/

/-- For any measure and any two sets, `μ(X ∪ Y) + μ(X ∩ Y) ≤ μ X + μ Y` (no measurability). -/
theorem measure_union_add_inter_le_any {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (X Y : Set α) : μ (X ∪ Y) + μ (X ∩ Y) ≤ μ X + μ Y := by
  calc μ (X ∪ Y) + μ (X ∩ Y)
      ≤ μ (toMeasurable μ X ∪ Y) + μ (toMeasurable μ X ∩ Y) :=
        add_le_add (measure_mono (Set.union_subset_union_left _ (subset_toMeasurable μ X)))
          (measure_mono (Set.inter_subset_inter_left _ (subset_toMeasurable μ X)))
    _ = μ (toMeasurable μ X) + μ Y := measure_union_add_inter' (measurableSet_toMeasurable μ X) Y
    _ = μ X + μ Y := by rw [measure_toMeasurable]

/-- Splitting any set by a wall: the open positive side, the mirror image of the open negative
side, and the wall itself. -/
theorem volume_wall_split {n : Plane} (hn : ‖n‖ = 1) (Z : Set Point) :
    volume Z = volume (Z ∩ {x | 0 < inner ℝ x.1 n}) +
      volume (wallReflPt n ⁻¹' Z ∩ {x | 0 < inner ℝ x.1 n}) +
      volume (Z ∩ {x | inner ℝ x.1 n = 0}) := by
  have hc : Continuous fun x : Point => inner ℝ x.1 n := continuous_fst.inner continuous_const
  have hPos : MeasurableSet {x : Point | 0 < inner ℝ x.1 n} :=
    (isOpen_lt continuous_const hc).measurableSet
  have hNeg : MeasurableSet {x : Point | inner ℝ x.1 n < 0} :=
    (isOpen_lt hc continuous_const).measurableSet
  rw [← measure_inter_add_sdiff Z hPos, add_assoc]
  congr 1
  rw [← measure_inter_add_sdiff (Z \ {x | 0 < inner ℝ x.1 n}) hNeg]
  have e1 : (Z \ {x : Point | 0 < inner ℝ x.1 n}) ∩ {x | inner ℝ x.1 n < 0} =
      Z ∩ {x | inner ℝ x.1 n < 0} := by
    ext x
    simp only [Set.mem_inter_iff, Set.mem_sdiff, Set.mem_ofPred_eq, not_lt]
    exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, h.2.le⟩, h.2⟩⟩
  have e2 : (Z \ {x : Point | 0 < inner ℝ x.1 n}) \ {x | inner ℝ x.1 n < 0} =
      Z ∩ {x | inner ℝ x.1 n = 0} := by
    ext x
    simp only [Set.mem_inter_iff, Set.mem_sdiff, Set.mem_ofPred_eq, not_lt]
    exact ⟨fun h => ⟨h.1.1, le_antisymm h.1.2 h.2⟩, fun h => ⟨⟨h.1, h.2.le⟩, h.2.ge⟩⟩
  have e3 : wallReflPt n ⁻¹' (Z ∩ {x | inner ℝ x.1 n < 0}) =
      wallReflPt n ⁻¹' Z ∩ {x | 0 < inner ℝ x.1 n} := by
    ext x
    simp only [Set.mem_preimage, Set.mem_inter_iff, Set.mem_ofPred_eq, wallReflPt,
      inner_wallRefl_n hn, neg_lt_zero]
  rw [e1, e2, ← volume_preimage_wallReflPt hn (Z ∩ _), e3]

lemma unionRule_pair (W : Point → Set Point) (p q : Point) :
    unionRule W {p, q} = (cone ∪ W p) ∪ (cone ∪ W q) := by
  rw [Set.insert_eq, unionRule_union, unionRule_singleton, unionRule_singleton]

/-- **The two-point rearrangement.** For an equivariant, polarized drawing and two cells on the
closed positive side of a wall, reflecting the second cell in the wall never lowers the pair's drawn
volume. -/
theorem volume_pair_le_wallRefl {W : Point → Set Point} (hE : WallEquivariant W)
    (hP : WallPolarized W) {n : Plane} (hn : ‖n‖ = 1) {p q : Point} (hp : 0 ≤ inner ℝ p.1 n)
    (hq : 0 ≤ inner ℝ q.1 n) :
    volume (unionRule W {p, q}) ≤ volume (unionRule W {p, wallReflPt n q}) := by
  rw [unionRule_pair, unionRule_pair, ← preimage_oneCell_wallReflPt hE hn q,
    volume_wall_split hn ((cone ∪ W p) ∪ (cone ∪ W q)),
    volume_wall_split hn ((cone ∪ W p) ∪ wallReflPt n ⁻¹' (cone ∪ W q))]
  have hz : ((cone ∪ W p) ∪ (cone ∪ W q)) ∩ {x : Point | inner ℝ x.1 n = 0} =
      ((cone ∪ W p) ∪ wallReflPt n ⁻¹' (cone ∪ W q)) ∩ {x | inner ℝ x.1 n = 0} := by
    ext x
    simp only [Set.mem_inter_iff, Set.mem_union, Set.mem_preimage, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨hx, hx0⟩
      have e : wallReflPt n x = x := Prod.ext (wallRefl_of_inner_eq_zero hx0) rfl
      rw [e]; exact ⟨hx, hx0⟩
    · rintro ⟨hx, hx0⟩
      have e : wallReflPt n x = x := Prod.ext (wallRefl_of_inner_eq_zero hx0) rfl
      rw [e] at hx; exact ⟨hx, hx0⟩
  rw [hz]
  gcongr ?_ + _
  have hA : ∀ x : Point, 0 < inner ℝ x.1 n → wallReflPt n x ∈ cone ∪ W p → x ∈ cone ∪ W p :=
    fun x hx h => oneCell_polarized hP hn hp hx.le h
  have hB : ∀ x : Point, 0 < inner ℝ x.1 n → wallReflPt n x ∈ cone ∪ W q → x ∈ cone ∪ W q :=
    fun x hx h => oneCell_polarized hP hn hq hx.le h
  refine le_trans (add_le_add (measure_mono ?_) (measure_mono ?_))
    (measure_union_add_inter_le_any volume _ _)
  · rintro x ⟨hx | hx, hxP⟩
    · exact Or.inl ⟨Or.inl hx, hxP⟩
    · refine Or.inr ⟨Or.inr ?_, hxP⟩
      show wallReflPt n (wallReflPt n x) ∈ cone ∪ W q
      rw [wallReflPt_wallReflPt hn]; exact hx
  · rintro x ⟨hx | hx, hxP⟩
    · exact ⟨⟨Or.inl (hA x hxP hx), hxP⟩, ⟨Or.inl hx, hxP⟩⟩
    · refine ⟨⟨Or.inr hx, hxP⟩, ⟨Or.inr ?_, hxP⟩⟩
      show wallReflPt n (wallReflPt n x) ∈ cone ∪ W q
      rw [wallReflPt_wallReflPt hn]; exact hB x hxP hx

/-- Equal lengths: a larger angle from `u` means a smaller inner product with `u`. -/
theorem inner_le_inner_of_angle_le {u v v' : Plane} (hnorm : ‖v‖ = ‖v'‖)
    (h : angle u v ≤ angle u v') : inner ℝ u v' ≤ inner ℝ u v := by
  rw [← cos_angle_mul_norm_mul_norm u v, ← cos_angle_mul_norm_mul_norm u v', ← hnorm]
  exact mul_le_mul_of_nonneg_right
    (Real.cos_le_cos_of_nonneg_of_le_pi (angle_nonneg _ _) (angle_le_pi _ _) h) (by positivity)

/-- **Two cells never push apart (#30 T1).** For an equivariant, polarized drawing, two cells `q`,
`q'` at the same height and the same distance from the axis, with `q'` at least as far round from
`p` as `q` (unoriented angle between horizontal parts), give `vol(cone ∪ W p ∪ W q) ≤
vol(cone ∪ W p ∪ W q')`: turning one cell about the axis away from the other never lowers the
pair's drawn volume. No slab or cell hypothesis is needed. -/
theorem volume_pair_mono_angle {W : Point → Set Point} (hE : WallEquivariant W)
    (hP : WallPolarized W) {p q q' : Point} (hnorm : ‖q.1‖ = ‖q'.1‖) (hh : q.2 = q'.2)
    (hang : angle p.1 q.1 ≤ angle p.1 q'.1) :
    volume (unionRule W {p, q}) ≤ volume (unionRule W {p, q'}) := by
  by_cases he : q.1 = q'.1
  · rw [show q' = q from Prod.ext he.symm hh.symm]
  obtain ⟨n, hn, hr, hq, hv⟩ := exists_wall hnorm he
  have hq' : wallReflPt n q = q' := Prod.ext hr hh
  rw [← hq']
  exact volume_pair_le_wallRefl hE hP hn (hv p.1 (inner_le_inner_of_angle_le hnorm hang)) hq

/-- The same with the roles exchanged: turning the first cell away from the second. -/
theorem volume_pair_mono_angle_left {W : Point → Set Point} (hE : WallEquivariant W)
    (hP : WallPolarized W) {p p' q : Point} (hnorm : ‖p.1‖ = ‖p'.1‖) (hh : p.2 = p'.2)
    (hang : angle p.1 q.1 ≤ angle p'.1 q.1) :
    volume (unionRule W {p, q}) ≤ volume (unionRule W {p', q}) := by
  rw [Set.pair_comm p q, Set.pair_comm p' q]
  rw [angle_comm p.1, angle_comm p'.1] at hang
  exact volume_pair_mono_angle hE hP hnorm hh hang

theorem shadowOf_volume_pair_mono_angle {p q q' : Point} (hnorm : ‖q.1‖ = ‖q'.1‖)
    (hh : q.2 = q'.2) (hang : angle p.1 q.1 ≤ angle p.1 q'.1) :
    volume (unionRule shadowOf {p, q}) ≤ volume (unionRule shadowOf {p, q'}) :=
  volume_pair_mono_angle shadowOf_wallEquivariant shadowOf_wallPolarized hnorm hh hang

theorem Sec_volume_pair_mono_angle {p q q' : Point} (hnorm : ‖q.1‖ = ‖q'.1‖)
    (hh : q.2 = q'.2) (hang : angle p.1 q.1 ≤ angle p.1 q'.1) :
    volume (unionRule Sec {p, q}) ≤ volume (unionRule Sec {p, q'}) :=
  volume_pair_mono_angle Sec_wallEquivariant Sec_wallPolarized hnorm hh hang

theorem sweep_volume_pair_mono_angle {p q q' : Point} (hnorm : ‖q.1‖ = ‖q'.1‖)
    (hh : q.2 = q'.2) (hang : angle p.1 q.1 ≤ angle p.1 q'.1) :
    volume (unionRule sweep {p, q}) ≤ volume (unionRule sweep {p, q'}) :=
  volume_pair_mono_angle sweep_wallEquivariant sweep_wallPolarized hnorm hh hang

/-- **Gap form.** With a finite drawn volume at the wider angle, the gap (the quantity whose
gradient W-030's law follows) is monotone in the angle too. -/
theorem unionGap_pair_mono_angle {W : Point → Set Point} (hE : WallEquivariant W)
    (hP : WallPolarized W) {p q q' : Point} (hnorm : ‖q.1‖ = ‖q'.1‖) (hh : q.2 = q'.2)
    (hang : angle p.1 q.1 ≤ angle p.1 q'.1) (hfin : volume (unionRule W {p, q'}) ≠ ⊤) :
    unionGap W {p, q} ≤ unionGap W {p, q'} := by
  unfold unionGap
  linarith [ENNReal.toReal_mono hfin (volume_pair_mono_angle hE hP hnorm hh hang)]

lemma pair_volume_ne_top {W : Point → Set Point} {p q : Point}
    (h1 : volume (cone ∪ W p) ≠ ⊤) (h2 : volume (cone ∪ W q) ≠ ⊤) :
    volume (unionRule W {p, q}) ≠ ⊤ := by
  refine volume_unionRule_ne_top_of_finite (Set.toFinite _) ?_
  rintro x (rfl | hx)
  · exact h1
  · rw [Set.mem_singleton_iff] at hx; subst hx; exact h2

theorem shadowOf_gap_pair_mono_angle {p q q' : Point} (hp : p ∈ slab) (hq' : q' ∈ slab)
    (hnorm : ‖q.1‖ = ‖q'.1‖) (hh : q.2 = q'.2) (hang : angle p.1 q.1 ≤ angle p.1 q'.1) :
    unionGap shadowOf {p, q} ≤ unionGap shadowOf {p, q'} :=
  unionGap_pair_mono_angle shadowOf_wallEquivariant shadowOf_wallPolarized hnorm hh hang
    (pair_volume_ne_top (shadowOf_oneCell_ne_top hp) (shadowOf_oneCell_ne_top hq'))

theorem Sec_gap_pair_mono_angle {p q q' : Point} (hnorm : ‖q.1‖ = ‖q'.1‖) (hh : q.2 = q'.2)
    (hang : angle p.1 q.1 ≤ angle p.1 q'.1) :
    unionGap Sec {p, q} ≤ unionGap Sec {p, q'} :=
  unionGap_pair_mono_angle Sec_wallEquivariant Sec_wallPolarized hnorm hh hang
    (pair_volume_ne_top (Sec_oneCell_ne_top p) (Sec_oneCell_ne_top q'))

theorem sweep_gap_pair_mono_angle {p q q' : Point} (hp : p ∈ slab) (hq' : q' ∈ slab)
    (hnorm : ‖q.1‖ = ‖q'.1‖) (hh : q.2 = q'.2) (hang : angle p.1 q.1 ≤ angle p.1 q'.1) :
    unionGap sweep {p, q} ≤ unionGap sweep {p, q'} :=
  unionGap_pair_mono_angle sweep_wallEquivariant sweep_wallPolarized hnorm hh hang
    (pair_volume_ne_top (sweep_oneCell_ne_top hp) (sweep_oneCell_ne_top hq'))

/-- **Apart is the most room.** For slab cells, any turn of `q` (same height, same distance from the
axis) that leaves its wedge apart from `p`'s gives a drawn volume at least that of the pair as it is,
whether or not the pair is apart now. -/
theorem volume_pair_le_of_apart {W : Point → Set Point} (hW : WedgeBounded W)
    (hE : WallEquivariant W) (hP : WallPolarized W) {p q q' : Point} (hp : p ∈ slab)
    (hq : q ∈ slab) (hq' : q' ∈ slab) (hnorm : ‖q.1‖ = ‖q'.1‖) (hh : q.2 = q'.2)
    (h' : WedgesApart p q') :
    volume (unionRule W {p, q}) ≤ volume (unionRule W {p, q'}) := by
  by_cases h : WedgesApart p q
  · exact (volume_pair_eq_of_apart hW hE hp hq hq' hnorm hh h h').ge
  · refine volume_pair_mono_angle hE hP hnorm hh ?_
    unfold WedgesApart at h h'
    rw [halfWidth_eq_of hnorm hh] at h
    linarith

theorem shadowOf_volume_pair_le_of_apart {p q q' : Point} (hp : p ∈ slab) (hq : q ∈ slab)
    (hq' : q' ∈ slab) (hnorm : ‖q.1‖ = ‖q'.1‖) (hh : q.2 = q'.2) (h' : WedgesApart p q') :
    volume (unionRule shadowOf {p, q}) ≤ volume (unionRule shadowOf {p, q'}) :=
  volume_pair_le_of_apart shadowOf_wedgeBounded shadowOf_wallEquivariant shadowOf_wallPolarized
    hp hq hq' hnorm hh h'

theorem Sec_volume_pair_le_of_apart {p q q' : Point} (hp : p ∈ slab) (hq : q ∈ slab)
    (hq' : q' ∈ slab) (hnorm : ‖q.1‖ = ‖q'.1‖) (hh : q.2 = q'.2) (h' : WedgesApart p q') :
    volume (unionRule Sec {p, q}) ≤ volume (unionRule Sec {p, q'}) :=
  volume_pair_le_of_apart Sec_wedgeBounded Sec_wallEquivariant Sec_wallPolarized
    hp hq hq' hnorm hh h'

theorem sweep_volume_pair_le_of_apart {p q q' : Point} (hp : p ∈ slab) (hq : q ∈ slab)
    (hq' : q' ∈ slab) (hnorm : ‖q.1‖ = ‖q'.1‖) (hh : q.2 = q'.2) (h' : WedgesApart p q') :
    volume (unionRule sweep {p, q}) ≤ volume (unionRule sweep {p, q'}) :=
  volume_pair_le_of_apart sweep_wedgeBounded sweep_wallEquivariant sweep_wallPolarized
    hp hq hq' hnorm hh h'

end

end ObeliskV1.Interior
