import ObeliskV6.Analysis.V1.NeverRaisesInstances
import Mathlib.Geometry.Euclidean.Angle.Unoriented.TriangleInequality

/-! **Carried into v6** from obelisk v1 (GitHub `obelisk-theory`), `theory/proofs/lean/Obelisk/Wedges.lean` at main `3a067ad6` (contained in obelisk-theory main `6eb1683`); Lean 4.34. Namespace `Obelisk` is renamed `ObeliskV1`; imports point here. Proofs unchanged except local fixes for Lean 4.36 and the Physlib Mathlib. Quotations of the owner inside comments are replaced by a marker; the words stay in the source repository. v1 has its own geometry; nothing here is stated on the primitives of `Obelisk/Primitives.lean`. Record labels (W-, TC-, R-, S-) are v1's. -/


/-!
# Wedges: where a cell's drawn region can reach outside the cone (tracker #66)

**Note 2026-11-11 (agent-written, seal, MUST-DO item 17, tracker #132).** TC-032
(`theory/changes/TC-032-archive-tent-and-envelope-measure.md`, applied 2026-11-10) archived the tent
and the drawing rules that had been landed on as the basis for drawing the envelope: they are no
longer part of the theory and are kept as a historical artifact. Will: [the owner's words; kept in the source repository] (W-086); and, on the scope, [the owner's words; kept in the source repository] (W-087). Its per-drawing results (`shadowOf_*`,
`Sec_*`, `sweep_*`) and the additivity of drawn volumes and gaps it proves for the package's
grouping (`unionGap_union`, `unionGap_biUnion`, `unionGap_finset`) are about drawn regions, the
archived basis. The wedge, `tanHalf`, `halfWidth` and `WedgesApart` are geometry of the cone and
name no drawing. L3, V, the State Law and the residual volume are not touched by TC-032 (W-087). The
results in this file stand as mathematics and as history, not as theory; this note changes no
statement, definition or proof.

**Note, 2026-11-10 (agent-written; Claude Code session 62d1a55c; TC-036, W-091).** The angle test
from A (the pairing measured from A, `Interior.pair` on `Interior.fromA`; "opposes", `Interior.Opp`;
the dual interior, `Interior.exprInterior` and `Interior.dual`; and what is built on them) left the
theory on 2026-11-10. Will: [the owner's words; kept in the source repository] (W-091; `theory/changes/TC-036-angle-test-from-a-out.md`; history:
`theory/history/CURRENT-POSITION-superseded.md`). The results in this file stand
as mathematics and as history, not as theory; this note changes no statement, definition or proof.

*Rest on the angle test:* the sector results only (`Sec_tanClosed`, `Sec_wedgeBounded`,
`Sec_diff_cone_subset_wedge`, `Sec_inter_subset_cone`, `Sec_volume_pair`, `gapOf_sectorCl_eq`,
`Sec_oneCell_ne_top`, `Sec_gap_groups`, `Sec_gap_finset`, `Sec_gap_lone`). *Do not rest on it:*
`tanHalf`, `TanClosed`, `WedgeBounded`, `wedge`, `halfWidth`, `WedgesApart`, `unionGap`, the
union-rule volume results and every tent and sweep result (49 declarations).

The sector drawing `CellRules.Sec` is built on `Interior.Cdir`, which is defined by the pairing's
sign, so every result about `Sec` rests on the angle test even where its statement does not name the
pairing.

Measures along lines from A used here (`halfWidth`) are kept as quantities only: no meaning and no
constraint is attached to them (Will, 2026-11-10, ledger
`dec-20261110-measures-from-a-kept-no-meaning`).

Where text below calls any of this ruled, approved, adopted, core or theory, it records the status
before 2026-11-10.

The package (`package/src/obelisk/regions.py`, `wedge_half_width`, `components`, `drawing_rule`)
groups cells by overlapping azimuth wedges and adds the groups' gaps, on the stated ground that
[the owner's words; kept in the source repository], the half-width being
`arccos(1/R)` with `R = ‖p.1‖ / (1 − h)` (0 when `‖p.1‖ ≤ 1 − h`). This module proves that ground
in the existing encodings, for the three candidate drawings: the tent (`shadowOf`), the sector
(`Sec`) and the Minkowski sweep (`sweep`); none is selected.

Contents:

1. **Tangent half-spaces.** `tanHalf n`: the closed half-space below the cone's tangent plane through
   A with horizontal normal `n`. Each drawing respects them (`TanClosed`): a tangent half-space that
   holds the cell holds its whole region (`shadowOf_tanClosed`, `Sec_tanClosed`, `sweep_tanClosed`).
2. **The wedge (brief item 1).** `wedge p := {y | (1 − h)‖y.1‖ < ⟪y.1, p.1⟫}` (open). Every point of
   a cell's region outside the closed cone lies in the cell's wedge (`mem_wedge_of_tan`,
   `diff_cone_subset_wedge`, and per drawing `shadowOf_diff_cone_subset_wedge`,
   `Sec_diff_cone_subset_wedge`, `sweep_diff_cone_subset_wedge`). The wedge is exactly the package's
   azimuth condition: `mem_wedge_iff_angle` (for a cell with `h ≤ 1`, `y ∈ wedge p` iff `y.1 ≠ 0`
   and the angle between `y.1` and `p.1` is less than `halfWidth p`, the package's
   `wedge_half_width` verbatim).
3. **Disjoint wedges (brief item 2).** `WedgesApart p q` (the package's [the owner's words; kept in the source repository] test,
   `halfWidth p + halfWidth q ≤ angle p.1 q.1`) makes the open wedges disjoint
   (`wedge_inter_wedge_eq_empty`, by the triangle inequality for angles), hence
   `W p ∩ W q ⊆ cone` (`inter_subset_cone`, and per drawing).
4. **Volumes and gaps add (brief item 3).** A measure identity across a measurable separator
   (`measure_union_add_of_separated`, no measurability of the regions needed). For any two sets of
   cells in the slab whose cross pairs are apart, `vol(U(X ∪ Y)) + vol(cone) = vol(U X) + vol(U Y)`
   (`volume_unionRule_union`); in gap terms, with finite volumes, the gaps add
   (`unionGap_union`). A lone cell splits off (`unionGap_insert_lone`). Extended to finite
   families of groups whose cross pairs are apart (`unionGap_biUnion`, the package's
   `drawing_rule` decomposition) and to finite sets of pairwise apart cells (`unionGap_finset`);
   instances for the tent, the sector and the sweep.

**Status.** Research consequences and candidate-rule facts with proof status only. ADDED encoding
choices: `tanHalf`, `TanClosed`, `WedgeBounded`, `wedge`, `halfWidth`, `WedgesApart`, `unionGap`.
`halfWidth` and `WedgesApart` transcribe the package's `wedge_half_width` and the complement of
its `components` join test; they are application-verification encodings (the package's grouping),
not theory definitions. A passing build adopts none of them; nothing here selects a drawing rule.
Motion during a window and the package's floating-point tolerances are not modelled.
-/

namespace ObeliskV1.Interior

open MeasureTheory Real ObeliskV1 InnerProductGeometry

noncomputable section

/-! ## 1. Tangent half-spaces of the cone through A -/

/-- ADDED: the closed half-space below the plane through A with horizontal normal `n`; for
`‖n‖ = 1` that plane touches the cone along the generator in direction `n`. -/
def tanHalf (n : Plane) : Set Point := {y | inner ℝ n y.1 + y.2 ≤ 1}

lemma cone_subset_tanHalf {n : Plane} (hn : ‖n‖ ≤ 1) : cone ⊆ tanHalf n := by
  intro y hy
  show inner ℝ n y.1 + y.2 ≤ 1
  have h1 : inner ℝ n y.1 ≤ ‖n‖ * ‖y.1‖ := real_inner_le_norm n y.1
  have h2 : ‖n‖ * ‖y.1‖ ≤ ‖y.1‖ := mul_le_of_le_one_left (norm_nonneg _) hn
  linarith [hy.2.2]

lemma convex_tanHalf (n : Plane) : Convex ℝ (tanHalf n) := by
  intro x hx y hy a b ha hb hab
  change inner ℝ n x.1 + x.2 ≤ 1 at hx
  change inner ℝ n y.1 + y.2 ≤ 1 at hy
  show inner ℝ n (a • x.1 + b • y.1) + (a * x.2 + b * y.2) ≤ 1
  rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]
  have e : a * inner ℝ n x.1 + b * inner ℝ n y.1 + (a * x.2 + b * y.2) =
      a * (inner ℝ n x.1 + x.2) + b * (inner ℝ n y.1 + y.2) := by ring
  rw [e]
  nlinarith [mul_le_mul_of_nonneg_left hx ha, mul_le_mul_of_nonneg_left hy hb]

/-- ADDED: a per-place region respects the cone's tangent half-spaces: every tangent half-space
(normal of length at most 1) that holds the place holds its whole region. -/
def TanClosed (W : Point → Set Point) : Prop :=
  ∀ p n, ‖n‖ ≤ 1 → p ∈ tanHalf n → W p ⊆ tanHalf n

/-- ADDED: the two properties of a per-place region used in this module: it respects the cone's
tangent half-spaces, and a slab place's region stays in the slab. -/
def WedgeBounded (W : Point → Set Point) : Prop := TanClosed W ∧ ∀ p ∈ slab, W p ⊆ slab

/-- The tent respects the tangent half-spaces: a half-space is convex and holds the cone. -/
theorem shadowOf_tanClosed : TanClosed shadowOf := fun _ n hn hp =>
  convexHull_min (Set.union_subset (Set.singleton_subset_iff.2 hp) (cone_subset_tanHalf hn))
    (convex_tanHalf n)

/-- The sector respects the tangent half-spaces: a tangent half-space is one of the half-spaces
through A that `Cdir` tests (with `r = (−n, 0)`). -/
theorem Sec_tanClosed : TanClosed Sec := by
  intro p n hn hp q hq
  have h := hq.2.1 ((-n, 0) : Point) (by
    rintro x (hx | hx)
    · have hx' := cone_subset_tanHalf hn hx
      change inner ℝ n x.1 + x.2 ≤ 1 at hx'
      change 0 ≤ inner ℝ (-n) x.1 + (1 - 0) * (1 - x.2)
      rw [inner_neg_left]
      linarith
    · rw [Set.mem_singleton_iff] at hx
      subst hx
      change inner ℝ n x.1 + x.2 ≤ 1 at hp
      change 0 ≤ inner ℝ (-n) x.1 + (1 - 0) * (1 - x.2)
      rw [inner_neg_left]
      linarith)
  change 0 ≤ inner ℝ (-n) q.1 + (1 - 0) * (1 - q.2) at h
  rw [inner_neg_left] at h
  show inner ℝ n q.1 + q.2 ≤ 1
  linarith

/-- The sweep respects the tangent half-spaces. -/
theorem sweep_tanClosed : TanClosed sweep := by
  rintro p n hn hp q ⟨-, s, ⟨hs0, -⟩, hqs⟩
  change inner ℝ n p.1 + p.2 ≤ 1 at hp
  show inner ℝ n q.1 + q.2 ≤ 1
  have h1 : inner ℝ n (q.1 - s • p.1) ≤ ‖q.1 - s • p.1‖ := by
    calc inner ℝ n (q.1 - s • p.1) ≤ ‖n‖ * ‖q.1 - s • p.1‖ := real_inner_le_norm _ _
      _ ≤ ‖q.1 - s • p.1‖ := mul_le_of_le_one_left (norm_nonneg _) hn
  have e : inner ℝ n q.1 = inner ℝ n (q.1 - s • p.1) + s * inner ℝ n p.1 := by
    rw [inner_sub_right, real_inner_smul_right]; ring
  have h2 : s * (inner ℝ n p.1 + p.2 - 1) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos hs0 (by linarith)
  nlinarith

theorem shadowOf_wedgeBounded : WedgeBounded shadowOf :=
  ⟨shadowOf_tanClosed, fun _ hp => shadowOf_subset_slab hp⟩

theorem Sec_wedgeBounded : WedgeBounded Sec := ⟨Sec_tanClosed, fun _ _ _ hq => hq.1⟩

theorem sweep_wedgeBounded : WedgeBounded sweep := ⟨sweep_tanClosed, fun _ _ _ hq => hq.1⟩

/-! ## 2. The wedge (brief item 1) -/

/-- ADDED: the open wedge of a place: the points whose horizontal part `y.1` satisfies
`(1 − h)‖y.1‖ < ⟪y.1, p.1⟫`, i.e. (for `y.1 ≠ 0`, `p.1 ≠ 0`) the cosine of the azimuth difference
exceeds `(1 − h)/‖p.1‖ = 1/R`. `mem_wedge_iff_angle` gives the angle form. -/
def wedge (p : Point) : Set Point := {y | (1 - p.2) * ‖y.1‖ < inner ℝ y.1 p.1}

theorem isOpen_wedge (p : Point) : IsOpen (wedge p) :=
  isOpen_lt (continuous_const.mul continuous_fst.norm) (continuous_fst.inner continuous_const)

/-- **The wedge lemma.** A slab point outside the closed cone that lies in every tangent half-space
holding `p` lies in `p`'s wedge. (The tangent plane along `q`'s own azimuth separates `q` from the
cone; so it must separate `p` from the cone too.) -/
theorem mem_wedge_of_tan {p q : Point} (hq : q ∈ slab) (hqK : q ∉ cone)
    (h : ∀ n : Plane, ‖n‖ = 1 → p ∈ tanHalf n → q ∈ tanHalf n) : q ∈ wedge p := by
  have hlt : 1 - q.2 < ‖q.1‖ := by
    by_contra hle
    push Not at hle
    exact hqK ⟨hq.1, hq.2, hle⟩
  have hpos : 0 < ‖q.1‖ := lt_of_le_of_lt (by linarith [hq.2]) hlt
  set n : Plane := ‖q.1‖⁻¹ • q.1 with hn_def
  have hn : ‖n‖ = 1 := by
    rw [hn_def, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hpos.ne']
  have hnq : inner ℝ n q.1 = ‖q.1‖ := by
    rw [hn_def, real_inner_smul_left, real_inner_self_eq_norm_sq]
    field_simp
  have hq' : q ∉ tanHalf n := by
    intro hh
    change inner ℝ n q.1 + q.2 ≤ 1 at hh
    linarith
  have hp' : ¬ (inner ℝ n p.1 + p.2 ≤ 1) := fun hh => hq' (h n hn hh)
  push Not at hp'
  have hnp : inner ℝ n p.1 = ‖q.1‖⁻¹ * inner ℝ q.1 p.1 := by
    rw [hn_def, real_inner_smul_left]
  rw [hnp] at hp'
  show (1 - p.2) * ‖q.1‖ < inner ℝ q.1 p.1
  have h3 : 1 - p.2 < ‖q.1‖⁻¹ * inner ℝ q.1 p.1 := by linarith
  calc (1 - p.2) * ‖q.1‖ < (‖q.1‖⁻¹ * inner ℝ q.1 p.1) * ‖q.1‖ :=
        mul_lt_mul_of_pos_right h3 hpos
    _ = inner ℝ q.1 p.1 := by field_simp

/-- **Brief item 1, general form.** For a region respecting the tangent half-spaces and staying
in the slab, every point of it outside the closed cone lies in the cell's wedge. -/
theorem diff_cone_subset_wedge {W : Point → Set Point} (hW : WedgeBounded W) {p : Point}
    (hp : p ∈ slab) : W p \ cone ⊆ wedge p :=
  fun _ hq => mem_wedge_of_tan (hW.2 p hp hq.1) hq.2 (fun n hn hpn => hW.1 p n hn.le hpn hq.1)

/-- Brief item 1 for the tent. -/
theorem shadowOf_diff_cone_subset_wedge {p : Point} (hp : p ∈ slab) :
    shadowOf p \ cone ⊆ wedge p :=
  diff_cone_subset_wedge shadowOf_wedgeBounded hp

/-- Brief item 1 for the sector (no slab hypothesis on the cell needed). -/
theorem Sec_diff_cone_subset_wedge (p : Point) : Sec p \ cone ⊆ wedge p :=
  fun _ hq => mem_wedge_of_tan hq.1.1 hq.2 (fun n hn hpn => Sec_tanClosed p n hn.le hpn hq.1)

/-- Brief item 1 for the sweep (no slab hypothesis on the cell needed). -/
theorem sweep_diff_cone_subset_wedge (p : Point) : sweep p \ cone ⊆ wedge p :=
  fun _ hq => mem_wedge_of_tan hq.1.1 hq.2 (fun n hn hpn => sweep_tanClosed p n hn.le hpn hq.1)

/-- ADDED (application-verification encoding of the package's `wedge_half_width`): `0` when the
cell is no farther from the axis than the cone's section radius `1 − h` at its height, else
`arccos((1 − h)/‖p.1‖) = arccos(1/R)`. -/
def halfWidth (p : Point) : ℝ :=
  if ‖p.1‖ ≤ 1 - p.2 then 0 else Real.arccos ((1 - p.2) / ‖p.1‖)

/-- A cell no farther from the axis than the section radius has an empty wedge. -/
theorem wedge_eq_empty_of_le {p : Point} (h : ‖p.1‖ ≤ 1 - p.2) : wedge p = ∅ := by
  refine Set.eq_empty_iff_forall_notMem.2 fun y hy => ?_
  change (1 - p.2) * ‖y.1‖ < inner ℝ y.1 p.1 at hy
  have h1 : inner ℝ y.1 p.1 ≤ ‖y.1‖ * ‖p.1‖ := real_inner_le_norm _ _
  have h2 : ‖y.1‖ * ‖p.1‖ ≤ ‖y.1‖ * (1 - p.2) := mul_le_mul_of_nonneg_left h (norm_nonneg _)
  nlinarith

/-- **The wedge is the package's azimuth condition.** For a cell at height at most 1, a point lies
in the cell's wedge exactly when its horizontal part is nonzero and makes an angle with the cell's
horizontal part smaller than `halfWidth p` (the package's `wedge_half_width`). -/
theorem mem_wedge_iff_angle {p y : Point} (hp : p.2 ≤ 1) :
    y ∈ wedge p ↔ y.1 ≠ 0 ∧ angle y.1 p.1 < halfWidth p := by
  have ht : 0 ≤ 1 - p.2 := by linarith
  by_cases hle : ‖p.1‖ ≤ 1 - p.2
  · rw [wedge_eq_empty_of_le hle]; simp only [halfWidth, hle, ↓reduceIte]
    simp only [Set.mem_empty_iff_false, false_iff, not_and, not_lt]
    exact fun _ => angle_nonneg _ _
  · push Not at hle
    have hr : 0 < ‖p.1‖ := lt_of_le_of_lt ht hle
    simp only [halfWidth, not_le.2 hle, ↓reduceIte]
    have hc1 : (1 - p.2) / ‖p.1‖ ≤ 1 := (div_le_one hr).2 hle.le
    have hc0 : 0 ≤ (1 - p.2) / ‖p.1‖ := div_nonneg ht hr.le
    constructor
    · intro hy
      change (1 - p.2) * ‖y.1‖ < inner ℝ y.1 p.1 at hy
      have hy0 : y.1 ≠ 0 := by
        rintro h0
        rw [h0, inner_zero_left, norm_zero, mul_zero] at hy
        exact lt_irrefl _ hy
      have hyn : 0 < ‖y.1‖ := norm_pos_iff.2 hy0
      refine ⟨hy0, ?_⟩
      unfold angle
      have habs := abs_le.1 (abs_real_inner_div_norm_mul_norm_le_one y.1 p.1)
      refine Real.arccos_lt_arccos (by linarith) ?_ habs.2
      rw [div_lt_div_iff₀ hr (mul_pos hyn hr)]
      nlinarith
    · rintro ⟨hy0, hang⟩
      have hyn : 0 < ‖y.1‖ := norm_pos_iff.2 hy0
      unfold angle at hang
      have hlt : (1 - p.2) / ‖p.1‖ < inner ℝ y.1 p.1 / (‖y.1‖ * ‖p.1‖) := by
        by_contra hge
        push Not at hge
        exact absurd (Real.arccos_le_arccos hge) (not_le.2 hang)
      rw [div_lt_div_iff₀ hr (mul_pos hyn hr)] at hlt
      change (1 - p.2) * ‖y.1‖ < inner ℝ y.1 p.1
      nlinarith

/-- Brief item 1 in the package's terms: for a cell `p` at height at most 1 and a region respecting
the tangent half-spaces, every point of the region outside the closed cone has a nonzero horizontal
part within `halfWidth p` (strictly) of the cell's azimuth. -/
theorem angle_lt_halfWidth {W : Point → Set Point} (hW : WedgeBounded W) {p y : Point}
    (hp : p ∈ slab) (hy : y ∈ W p) (hyK : y ∉ cone) :
    y.1 ≠ 0 ∧ angle y.1 p.1 < halfWidth p :=
  (mem_wedge_iff_angle hp.2).1 (diff_cone_subset_wedge hW hp ⟨hy, hyK⟩)

/-! ## 3. Disjoint wedges (brief item 2) -/

/-- ADDED (application-verification encoding of the package's `components`, which joins two cells
when their azimuth difference is less than the sum of their half-widths): the wedges of `p` and `q`
are apart. -/
def WedgesApart (p q : Point) : Prop := halfWidth p + halfWidth q ≤ angle p.1 q.1

theorem wedgesApart_comm {p q : Point} : WedgesApart p q ↔ WedgesApart q p := by
  unfold WedgesApart
  rw [angle_comm, add_comm]

/-- Apart wedges are disjoint (triangle inequality for angles). -/
theorem wedge_inter_wedge_eq_empty {p q : Point} (hp : p.2 ≤ 1) (hq : q.2 ≤ 1)
    (h : WedgesApart p q) : wedge p ∩ wedge q = ∅ := by
  refine Set.eq_empty_iff_forall_notMem.2 fun y ⟨hyp, hyq⟩ => ?_
  have h1 := ((mem_wedge_iff_angle hp).1 hyp).2
  have h2 := ((mem_wedge_iff_angle hq).1 hyq).2
  have h3 := angle_le_angle_add_angle p.1 y.1 q.1
  rw [angle_comm p.1 y.1] at h3
  unfold WedgesApart at h
  linarith

/-- **Brief item 2, general form.** Two cells in the slab with apart wedges have regions meeting
only inside the closed cone. -/
theorem inter_subset_cone {W : Point → Set Point} (hW : WedgeBounded W) {p q : Point}
    (hp : p ∈ slab) (hq : q ∈ slab) (h : WedgesApart p q) : W p ∩ W q ⊆ cone := by
  intro y ⟨hyp, hyq⟩
  by_contra hyK
  have e := wedge_inter_wedge_eq_empty hp.2 hq.2 h
  have : y ∈ wedge p ∩ wedge q :=
    ⟨diff_cone_subset_wedge hW hp ⟨hyp, hyK⟩, diff_cone_subset_wedge hW hq ⟨hyq, hyK⟩⟩
  rw [e] at this
  exact this

theorem shadowOf_inter_subset_cone {p q : Point} (hp : p ∈ slab) (hq : q ∈ slab)
    (h : WedgesApart p q) : shadowOf p ∩ shadowOf q ⊆ cone :=
  inter_subset_cone shadowOf_wedgeBounded hp hq h

theorem Sec_inter_subset_cone {p q : Point} (hp : p ∈ slab) (hq : q ∈ slab)
    (h : WedgesApart p q) : Sec p ∩ Sec q ⊆ cone :=
  inter_subset_cone Sec_wedgeBounded hp hq h

theorem sweep_inter_subset_cone {p q : Point} (hp : p ∈ slab) (hq : q ∈ slab)
    (h : WedgesApart p q) : sweep p ∩ sweep q ⊆ cone :=
  inter_subset_cone sweep_wedgeBounded hp hq h

/-! ## 4. Volumes and gaps add (brief item 3) -/

/-- Volume additivity across a measurable separator `O`: if `K ⊆ A`, `K ⊆ B`, `A` reaches outside
`K` only inside `O`, and `B` meets `O` only inside `K`, then `μ(A ∪ B) + μ K = μ A + μ B`. No
measurability of `A`, `B` or `K` is needed. -/
theorem measure_union_add_of_separated {μ : Measure Point} {K A B O : Set Point}
    (hO : MeasurableSet O) (hKA : K ⊆ A) (hKB : K ⊆ B) (hA : A \ K ⊆ O) (hB : B ∩ O ⊆ K) :
    μ (A ∪ B) + μ K = μ A + μ B := by
  have e1 : (A ∪ B) ∩ O = A ∩ O := by
    ext x
    constructor
    · rintro ⟨hx | hx, hxO⟩
      · exact ⟨hx, hxO⟩
      · exact ⟨hKA (hB ⟨hx, hxO⟩), hxO⟩
    · rintro ⟨hx, hxO⟩
      exact ⟨Or.inl hx, hxO⟩
  have e2 : (A ∪ B) \ O = B \ O := by
    ext x
    constructor
    · rintro ⟨hx | hx, hxO⟩
      · by_cases hxK : x ∈ K
        · exact ⟨hKB hxK, hxO⟩
        · exact absurd (hA ⟨hx, hxK⟩) hxO
      · exact ⟨hx, hxO⟩
    · rintro ⟨hx, hxO⟩
      exact ⟨Or.inr hx, hxO⟩
  have e3 : A \ O = K \ O := by
    ext x
    constructor
    · rintro ⟨hx, hxO⟩
      by_cases hxK : x ∈ K
      · exact ⟨hxK, hxO⟩
      · exact absurd (hA ⟨hx, hxK⟩) hxO
    · rintro ⟨hx, hxO⟩
      exact ⟨hKA hx, hxO⟩
  have e4 : B ∩ O = K ∩ O := by
    ext x
    constructor
    · rintro ⟨hx, hxO⟩
      exact ⟨hB ⟨hx, hxO⟩, hxO⟩
    · rintro ⟨hx, hxO⟩
      exact ⟨hKB hx, hxO⟩
  rw [← measure_inter_add_sdiff (A ∪ B) hO, ← measure_inter_add_sdiff A hO,
    ← measure_inter_add_sdiff B hO, ← measure_inter_add_sdiff K hO, e1, e2, e3, e4]
  ring

theorem unionRule_union (W : Point → Set Point) (X Y : Set Point) :
    unionRule W (X ∪ Y) = unionRule W X ∪ unionRule W Y := by
  ext q
  simp only [Set.mem_union, mem_unionRule]
  constructor
  · rintro (h | ⟨p, hp | hp, hq⟩)
    · exact Or.inl (Or.inl h)
    · exact Or.inl (Or.inr ⟨p, hp, hq⟩)
    · exact Or.inr (Or.inr ⟨p, hp, hq⟩)
  · rintro ((h | ⟨p, hp, hq⟩) | (h | ⟨p, hp, hq⟩))
    · exact Or.inl h
    · exact Or.inr ⟨p, Or.inl hp, hq⟩
    · exact Or.inl h
    · exact Or.inr ⟨p, Or.inr hp, hq⟩

lemma cone_subset_unionRule (W : Point → Set Point) (X : Set Point) : cone ⊆ unionRule W X :=
  Set.subset_union_left

/-- **Brief item 3, volume form.** For any two sets of cells in the slab whose cross pairs have apart
wedges, the drawn volume of the union plus the cone's volume is the sum of the two drawn volumes
(ENNReal; no finiteness or measurability hypothesis). -/
theorem volume_unionRule_union {W : Point → Set Point} (hW : WedgeBounded W) {X Y : Set Point}
    (hX : X ⊆ slab) (hY : Y ⊆ slab) (h : ∀ p ∈ X, ∀ q ∈ Y, WedgesApart p q) :
    volume (unionRule W (X ∪ Y)) + volume cone =
      volume (unionRule W X) + volume (unionRule W Y) := by
  rw [unionRule_union]
  refine measure_union_add_of_separated (O := ⋃ p ∈ X, wedge p)
    (isOpen_biUnion fun p _ => isOpen_wedge p).measurableSet
    (cone_subset_unionRule W X) (cone_subset_unionRule W Y) ?_ ?_
  · rintro y ⟨hy, hyK⟩
    rcases mem_unionRule.1 hy with hyc | ⟨p, hp, hyp⟩
    · exact absurd hyc hyK
    · exact Set.mem_biUnion hp (diff_cone_subset_wedge hW (hX hp) ⟨hyp, hyK⟩)
  · rintro y ⟨hy, hyO⟩
    rcases mem_unionRule.1 hy with hyc | ⟨q, hq, hyq⟩
    · exact hyc
    · by_contra hyK
      obtain ⟨p, hp, hyp⟩ := Set.mem_iUnion₂.1 hyO
      have e := wedge_inter_wedge_eq_empty (hX hp).2 (hY hq).2 (h p hp q hq)
      have : y ∈ wedge p ∩ wedge q := ⟨hyp, diff_cone_subset_wedge hW (hY hq) ⟨hyq, hyK⟩⟩
      rw [e] at this
      exact this

/-- **Brief item 3, two cells.** For two cells in the slab with apart wedges, the drawn volume of
the pair plus the cone's volume equals the sum of the two one-cell drawn volumes. -/
theorem volume_unionRule_pair {W : Point → Set Point} (hW : WedgeBounded W) {p q : Point}
    (hp : p ∈ slab) (hq : q ∈ slab) (h : WedgesApart p q) :
    volume (unionRule W {p, q}) + volume cone =
      volume (cone ∪ W p) + volume (cone ∪ W q) := by
  rw [Set.insert_eq, volume_unionRule_union hW (Set.singleton_subset_iff.2 hp)
    (Set.singleton_subset_iff.2 hq) (by
      rintro a rfl b rfl
      exact h), unionRule_singleton, unionRule_singleton]

theorem shadowOf_volume_pair {p q : Point} (hp : p ∈ slab) (hq : q ∈ slab)
    (h : WedgesApart p q) :
    volume (unionRule shadowOf {p, q}) + volume cone =
      volume (cone ∪ shadowOf p) + volume (cone ∪ shadowOf q) :=
  volume_unionRule_pair shadowOf_wedgeBounded hp hq h

theorem Sec_volume_pair {p q : Point} (hp : p ∈ slab) (hq : q ∈ slab) (h : WedgesApart p q) :
    volume (unionRule Sec {p, q}) + volume cone = volume (cone ∪ Sec p) + volume (cone ∪ Sec q) :=
  volume_unionRule_pair Sec_wedgeBounded hp hq h

theorem sweep_volume_pair {p q : Point} (hp : p ∈ slab) (hq : q ∈ slab) (h : WedgesApart p q) :
    volume (unionRule sweep {p, q}) + volume cone =
      volume (cone ∪ sweep p) + volume (cone ∪ sweep q) :=
  volume_unionRule_pair sweep_wedgeBounded hp hq h

/-- ADDED: the gap (drawn volume minus the cone's, as a real number) of a union rule. For the tent
and, on slab cells, the sector it is `gapOf` of the closure operators (`gapOf_shadowCl_eq`,
`gapOf_sectorCl_eq`). -/
def unionGap (W : Point → Set Point) (X : Set Point) : ℝ :=
  (volume (unionRule W X)).toReal - π / 3

theorem gapOf_shadowCl_eq (X : Set Point) : gapOf shadowCl X = unionGap shadowOf X := by
  rw [gapOf, unionGap, drawn_shadow_eq_unionRule]

theorem gapOf_sectorCl_eq {X : Set Point} (hX : X ⊆ slab) : gapOf sectorCl X = unionGap Sec X := by
  rw [gapOf, unionGap, drawn_sector_eq hX]
  rfl

theorem unionGap_empty (W : Point → Set Point) : unionGap W ∅ = 0 := by
  rw [unionGap, unionRule_empty, volume_cone, ENNReal.toReal_ofReal (by positivity)]
  ring

theorem volume_unionRule_union_ne_top (W : Point → Set Point) {X Y : Set Point}
    (hX : volume (unionRule W X) ≠ ⊤) (hY : volume (unionRule W Y) ≠ ⊤) :
    volume (unionRule W (X ∪ Y)) ≠ ⊤ := by
  rw [unionRule_union]
  exact ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨hX, hY⟩) (measure_union_le _ _)

/-- **Brief item 3, gap form.** For two sets of cells in the slab whose cross pairs have apart wedges
and whose drawn volumes are finite, the gaps add. -/
theorem unionGap_union {W : Point → Set Point} (hW : WedgeBounded W) {X Y : Set Point}
    (hX : X ⊆ slab) (hY : Y ⊆ slab) (h : ∀ p ∈ X, ∀ q ∈ Y, WedgesApart p q)
    (hXf : volume (unionRule W X) ≠ ⊤) (hYf : volume (unionRule W Y) ≠ ⊤) :
    unionGap W (X ∪ Y) = unionGap W X + unionGap W Y := by
  have hv := volume_unionRule_union hW hX hY h
  have hUf := volume_unionRule_union_ne_top W hXf hYf
  have hc : volume cone ≠ ⊤ := volume_cone_ne_top
  have h2 := congrArg ENNReal.toReal hv
  rw [ENNReal.toReal_add hUf hc, ENNReal.toReal_add hXf hYf, volume_cone,
    ENNReal.toReal_ofReal (by positivity)] at h2
  unfold unionGap
  linarith

/-- **The loneness split.** A cell in the slab whose wedge is apart from every other cell's splits
off: the gap of the configuration is its one-cell gap plus the gap of the rest. -/
theorem unionGap_insert_lone {W : Point → Set Point} (hW : WedgeBounded W) {p : Point}
    {Y : Set Point} (hp : p ∈ slab) (hY : Y ⊆ slab) (h : ∀ q ∈ Y, WedgesApart p q)
    (hpf : volume (cone ∪ W p) ≠ ⊤) (hYf : volume (unionRule W Y) ≠ ⊤) :
    unionGap W (insert p Y) = unionGap W {p} + unionGap W Y := by
  rw [Set.insert_eq]
  refine unionGap_union hW (Set.singleton_subset_iff.2 hp) hY (by rintro a rfl; exact h) ?_ hYf
  rwa [unionRule_singleton]

/-- A finite set of cells whose one-cell drawn volumes are finite has a finite drawn volume. -/
theorem volume_unionRule_ne_top_of_finite {W : Point → Set Point} {X : Set Point}
    (hX : X.Finite) (h1 : ∀ p ∈ X, volume (cone ∪ W p) ≠ ⊤) :
    volume (unionRule W X) ≠ ⊤ := by
  have hb : volume (⋃ p ∈ X, cone ∪ W p) ≠ ⊤ := (measure_biUnion_lt_top hX fun p hp => (h1 p hp).lt_top).ne
  refine ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨volume_cone_ne_top, hb⟩)
    ((measure_mono ?_).trans (measure_union_le _ _))
  intro y hy
  rcases mem_unionRule.1 hy with hyc | ⟨p, hp, hyp⟩
  · exact Or.inl hyc
  · exact Or.inr (Set.mem_biUnion hp (Or.inr hyp))

/-- **Brief item 3, finite families of groups (the package's `drawing_rule` decomposition).** For
finitely many finite groups of slab cells, with every pair of cells from different groups apart and
every one-cell drawn volume finite, the gap of all the cells is the sum of the groups' gaps. -/
theorem unionGap_biUnion {W : Point → Set Point} (hW : WedgeBounded W) {ι : Type*}
    (s : Finset ι) (G : ι → Set Point) (hslab : ∀ i ∈ s, G i ⊆ slab) (hfin : ∀ i ∈ s, (G i).Finite)
    (h1 : ∀ p ∈ slab, volume (cone ∪ W p) ≠ ⊤)
    (hapart : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ∀ p ∈ G i, ∀ q ∈ G j, WedgesApart p q) :
    unionGap W (⋃ i ∈ s, G i) = ∑ i ∈ s, unionGap W (G i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [unionGap_empty]
  | insert a s ha ih =>
    have hs' : ∀ i ∈ s, G i ⊆ slab := fun i hi => hslab i (Finset.mem_insert_of_mem hi)
    have hf' : ∀ i ∈ s, (G i).Finite := fun i hi => hfin i (Finset.mem_insert_of_mem hi)
    have hap' : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ∀ p ∈ G i, ∀ q ∈ G j, WedgesApart p q :=
      fun i hi j hj => hapart i (Finset.mem_insert_of_mem hi) j (Finset.mem_insert_of_mem hj)
    have haS : G a ⊆ slab := hslab a (Finset.mem_insert_self a s)
    have hUS : (⋃ i ∈ s, G i) ⊆ slab := Set.iUnion₂_subset fun i hi => hs' i hi
    have hUfin : (⋃ i ∈ s, G i).Finite := Set.Finite.biUnion s.finite_toSet fun i hi => hf' i hi
    rw [Finset.set_biUnion_insert, Finset.sum_insert ha, ← ih hs' hf' hap']
    refine unionGap_union hW haS hUS ?_
      (volume_unionRule_ne_top_of_finite (hfin a (Finset.mem_insert_self a s))
        fun p hp => h1 p (haS hp))
      (volume_unionRule_ne_top_of_finite hUfin fun p hp => h1 p (hUS hp))
    intro p hp q hq
    obtain ⟨j, hj, hqj⟩ := Set.mem_iUnion₂.1 hq
    exact hapart a (Finset.mem_insert_self a s) j (Finset.mem_insert_of_mem hj)
      (fun e => ha (e ▸ hj)) p hp q hqj

/-- **Brief item 3, finite families of single cells.** For a finite set of slab cells, pairwise apart,
with finite one-cell drawn volumes, the gap is the sum of the one-cell gaps. -/
theorem unionGap_finset {W : Point → Set Point} (hW : WedgeBounded W) (X : Finset Point)
    (hX : ∀ p ∈ X, p ∈ slab) (h1 : ∀ p ∈ slab, volume (cone ∪ W p) ≠ ⊤)
    (hapart : ∀ p ∈ X, ∀ q ∈ X, p ≠ q → WedgesApart p q) :
    unionGap W (X : Set Point) = ∑ p ∈ X, unionGap W {p} := by
  have e : (X : Set Point) = ⋃ p ∈ X, ({p} : Set Point) := by
    ext y; simp
  rw [e]
  exact unionGap_biUnion hW X (fun p => {p}) (fun p hp => Set.singleton_subset_iff.2 (hX p hp))
    (fun p _ => Set.finite_singleton p) h1
    (by rintro p hp q hq hpq a rfl b rfl; exact hapart a hp b hq hpq)

/-! ### Instances: the tent, the sector and the sweep -/

theorem shadowOf_oneCell_ne_top {p : Point} (hp : p ∈ slab) : volume (cone ∪ shadowOf p) ≠ ⊤ := by
  rw [cone_union_shadowOf]; exact volume_shadowOf_ne_top hp

theorem Sec_oneCell_ne_top (p : Point) : volume (cone ∪ Sec p) ≠ ⊤ :=
  volume_cone_union_Sec_ne_top p

theorem sweep_oneCell_ne_top {p : Point} (hp : p ∈ slab) : volume (cone ∪ sweep p) ≠ ⊤ := by
  rw [cone_union_sweep]
  exact ne_top_of_le_ne_top (volume_tube_ne_top _ (by positivity))
    (measure_mono (sweep_subset_tube hp))

theorem shadowOf_gap_groups {ι : Type*} (s : Finset ι) (G : ι → Set Point)
    (hslab : ∀ i ∈ s, G i ⊆ slab) (hfin : ∀ i ∈ s, (G i).Finite)
    (hapart : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ∀ p ∈ G i, ∀ q ∈ G j, WedgesApart p q) :
    unionGap shadowOf (⋃ i ∈ s, G i) = ∑ i ∈ s, unionGap shadowOf (G i) :=
  unionGap_biUnion shadowOf_wedgeBounded s G hslab hfin (fun _ hp => shadowOf_oneCell_ne_top hp)
    hapart

theorem Sec_gap_groups {ι : Type*} (s : Finset ι) (G : ι → Set Point)
    (hslab : ∀ i ∈ s, G i ⊆ slab) (hfin : ∀ i ∈ s, (G i).Finite)
    (hapart : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ∀ p ∈ G i, ∀ q ∈ G j, WedgesApart p q) :
    unionGap Sec (⋃ i ∈ s, G i) = ∑ i ∈ s, unionGap Sec (G i) :=
  unionGap_biUnion Sec_wedgeBounded s G hslab hfin (fun p _ => Sec_oneCell_ne_top p) hapart

theorem sweep_gap_groups {ι : Type*} (s : Finset ι) (G : ι → Set Point)
    (hslab : ∀ i ∈ s, G i ⊆ slab) (hfin : ∀ i ∈ s, (G i).Finite)
    (hapart : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ∀ p ∈ G i, ∀ q ∈ G j, WedgesApart p q) :
    unionGap sweep (⋃ i ∈ s, G i) = ∑ i ∈ s, unionGap sweep (G i) :=
  unionGap_biUnion sweep_wedgeBounded s G hslab hfin (fun _ hp => sweep_oneCell_ne_top hp) hapart

theorem shadowOf_gap_finset (X : Finset Point) (hX : ∀ p ∈ X, p ∈ slab)
    (hapart : ∀ p ∈ X, ∀ q ∈ X, p ≠ q → WedgesApart p q) :
    unionGap shadowOf (X : Set Point) = ∑ p ∈ X, unionGap shadowOf {p} :=
  unionGap_finset shadowOf_wedgeBounded X hX (fun _ hp => shadowOf_oneCell_ne_top hp) hapart

theorem Sec_gap_finset (X : Finset Point) (hX : ∀ p ∈ X, p ∈ slab)
    (hapart : ∀ p ∈ X, ∀ q ∈ X, p ≠ q → WedgesApart p q) :
    unionGap Sec (X : Set Point) = ∑ p ∈ X, unionGap Sec {p} :=
  unionGap_finset Sec_wedgeBounded X hX (fun p _ => Sec_oneCell_ne_top p) hapart

theorem sweep_gap_finset (X : Finset Point) (hX : ∀ p ∈ X, p ∈ slab)
    (hapart : ∀ p ∈ X, ∀ q ∈ X, p ≠ q → WedgesApart p q) :
    unionGap sweep (X : Set Point) = ∑ p ∈ X, unionGap sweep {p} :=
  unionGap_finset sweep_wedgeBounded X hX (fun _ hp => sweep_oneCell_ne_top hp) hapart

theorem shadowOf_gap_lone {p : Point} {Y : Set Point} (hp : p ∈ slab) (hY : Y ⊆ slab)
    (hYfin : Y.Finite) (h : ∀ q ∈ Y, WedgesApart p q) :
    unionGap shadowOf (insert p Y) = unionGap shadowOf {p} + unionGap shadowOf Y :=
  unionGap_insert_lone shadowOf_wedgeBounded hp hY h (shadowOf_oneCell_ne_top hp)
    (volume_unionRule_ne_top_of_finite hYfin fun _ hq => shadowOf_oneCell_ne_top (hY hq))

theorem Sec_gap_lone {p : Point} {Y : Set Point} (hp : p ∈ slab) (hY : Y ⊆ slab)
    (hYfin : Y.Finite) (h : ∀ q ∈ Y, WedgesApart p q) :
    unionGap Sec (insert p Y) = unionGap Sec {p} + unionGap Sec Y :=
  unionGap_insert_lone Sec_wedgeBounded hp hY h (Sec_oneCell_ne_top p)
    (volume_unionRule_ne_top_of_finite hYfin fun q _ => Sec_oneCell_ne_top q)

theorem sweep_gap_lone {p : Point} {Y : Set Point} (hp : p ∈ slab) (hY : Y ⊆ slab)
    (hYfin : Y.Finite) (h : ∀ q ∈ Y, WedgesApart p q) :
    unionGap sweep (insert p Y) = unionGap sweep {p} + unionGap sweep Y :=
  unionGap_insert_lone sweep_wedgeBounded hp hY h (sweep_oneCell_ne_top hp)
    (volume_unionRule_ne_top_of_finite hYfin fun _ hq => sweep_oneCell_ne_top (hY hq))

end

end ObeliskV1.Interior
