import ObeliskV6.Analysis.V1.Geometry
import ObeliskV6.Analysis.V1.Interior
import ObeliskV6.Analysis.V1.Wedges
import ObeliskV6.Analysis.V1.CircleSegment

/-! **Carried into v6** from obelisk v1 (GitHub `obelisk-theory`), `theory/proofs/lean/Obelisk/ConeDynamics.lean` at main `3a067ad6` (contained in obelisk-theory main `6eb1683`); Lean 4.34. Namespace `Obelisk` is renamed `ObeliskV1`; imports point here. Proofs unchanged except local fixes for Lean 4.36 and the Physlib Mathlib. Quotations of the owner inside comments are replaced by a marker; the words stay in the source repository. v1 has its own geometry; nothing here is stated on the primitives of `Obelisk/Primitives.lean`. Record labels (W-, TC-, R-, S-) are v1's. -/


/-!
# The candidate cone-dynamics law

**Note, 2026-11-10 (agent-written; Claude Code session 62d1a55c; TC-036, W-091).** The angle test
from A (the pairing measured from A, `Interior.pair` on `Interior.fromA`; "opposes", `Interior.Opp`;
the dual interior, `Interior.exprInterior` and `Interior.dual`; and what is built on them) left the
theory on 2026-11-10. Will: [the owner's words; kept in the source repository] (W-091; `theory/changes/TC-036-angle-test-from-a-out.md`). The results in this file stand
as mathematics and as history, not as theory; this note changes no statement, definition or proof.

*Rest on the angle test:* one statement, `Cell.interiorShare_eq_iotaE` (the handoff's interior share
as `iotaE` of the cell). The name [the owner's words; kept in the source repository] in `interiorShare_trig` and in the docstring of
`Cell.toPlace` refers to that share; `interiorShare_trig` itself is a trigonometric identity and
does not use the pairing. *Do not rest on it:* the other 96 declarations: the cell structure,
separation, departure, gap, setpoint, `halfWidth` facts, the motion, quiescence, the ring and the
configuration results.

Measures along lines from A used here (`halfWidth`) are kept as quantities only: no meaning and no
constraint is attached to them (the session's application, 2026-11-10, of Will's words in ledger
`dec-20261110-measures-from-a-kept-no-meaning`; corrected 2026-11-11, see the note below).

**Note 2026-11-11 (agent-written, seal, review of ConeDynamics #140).** Independent review:
`records/runs/20261111-seal/CONEDYNAMICS-REVIEW.md` (the first one this module has had). This note
changes no statement, definition or proof, and the import of this module into the build root is
unchanged; whether to keep it in the root, move it out, or change its cell type is Will's decision.

*Attribution (review F9).* The [the owner's words; kept in the source repository] sentence above was first written as Will's. It is
the session's application of his words. His words, verbatim from `research/history/decisions.jsonl`
row `dec-20261110-measures-from-a-kept-no-meaning`: [the owner's words; kept in the source repository]

*What [the owner's words; kept in the source repository] above means (review F2).* The count of 96 declarations that [the owner's words; kept in the source repository] is about the angle test (W-091) only. It is not a statement that those results stand. Every
ruling since this module was written that bears on it:
- W-085, W-086, W-087 (2026-11-10): the tent and the envelope measurement basis are archived, a
  historical artifact (W-087: L3 itself is unchanged). `tentGap_adds` rests on the tent.
- W-089 (2026-11-10): W-016, [the owner's words; kept in the source repository], is withdrawn as a placeholder.
  The field `Cell.outside` (depth < lean, strictly outside the cone) still encodes it.
- W-090 (2026-11-10): a cell is [the owner's words; kept in the source repository]. `Cell.move`, `applyRates` and everything built on
  them (the level motion, `move_eq_of_product_zero`, `move_swap_poles`,
  `not_markov_on_configuration`, `azimuth_invariant`) move cells, so they rest on a withdrawn basis.
- W-091 (2026-11-10): the angle test from A; already counted in the note above.
- W-092 (2026-11-11): no cylinder. Nothing here uses one (`Cell` has no outer bound).
- W-093 (2026-11-11): a cell is one fixed spot of space, the same as a pixel or voxel. This
  confirms W-090 for everything that moves a `Cell`.
By the review's table, 17 of the 70 theorems and lemmas rest on a ruled-out basis (15 on moving
cells, 1 on the angle test, 1 on the tent). What stands on the current model is the static
geometry of one place, the ring results read as geometry of fixed points, the cycle and angle
lemmas, and the quiet-window algebra of an unadopted law.

**Note 2026-11-13 (agent-written; alpha-trion for the head session b7231f99, tracker #212, #140).**
This module is out of the build root: `Obelisk.lean` no longer imports it, and it is on
`OUT_OF_ROOT_MODULES` in `.github/scripts/check_proofs.py`; `reproduce.sh` still builds it with
`lake build ObeliskV1.ConeDynamics` and runs `check/ConeDynamicsAxioms.lean`. Will's pasted answer of
2026-11-13 (ledger `dec-20261113-answers-to-the-list-pasted`, a paste) accepts the head's pick on the
question whether to leave it, move it out, or keep it in with a note: [the owner's words; kept in the source repository].
It rests on ideas he has ruled out, as the review lists them
(`records/runs/20261111-seal/CONEDYNAMICS-REVIEW.md`): cells that move (W-090, [the owner's words; kept in the source repository]; 15
results), the angle test from A (W-091; 1 result), the tent (W-085, W-086; 1 result), a `Cell` type
that still encodes [the owner's words; kept in the source repository] (W-016, withdrawn by W-089) and admits a
cell level with A (W-020). Its proofs stand as mathematics under their stated assumptions; nothing
in it is theory, and no statement, definition or proof is changed by this note.

Where text below calls any of this ruled, approved, adopted, core or theory, it records the status
before 2026-11-10.

Mathematical consequences of the law in
`research/handoffs/cone-dynamics-20261109/DYNAMICS-SPECIFICATION.md`
and `proofs/UNIFIED-MODEL-20261109.md` §5 and §5.13.

W-050 keeps this law a hypothesis under test. Nothing here adopts it.
The module uses the existing cone, slab, wedge, `halfWidth`, `shadowOf` and
`unionGap`. A cell of the law may leave the slab (`h < 0`); `Place` still
requires height in `[0, 1]`, so the moving cell is a separate structure, and
the slab theorems are recovered when the depth stays in `(0, 1]`.
-/

namespace ObeliskV1.ConeDynamics

open Real ObeliskV1 ObeliskV1.Interior InnerProductGeometry MeasureTheory

noncomputable section

/-- A cell of the law: depth `D = 1 - h` below A, radial distance `ρ > D`, azimuth `θ`.
DYNAMICS-SPECIFICATION §0–§1. `D` may exceed 1, which is height below the slab.

Note 2026-11-11 (agent-written, seal, review of ConeDynamics #140; review F3). This type does not
match the theory's cell domain, in three ways; the type is left as written.
(1) `depth_nonneg` admits `depth = 0`, an off-axis cell at height 1, level with A. W-020 excludes
it; W-020's verbatim is "In theory, sliding straight out would constitute another A altogether",
and its recorded scope (session wording) reads "height < 1 for every cell". `Cell.toPlace` needs
`0 < depth`, but this structure does not enforce it.
(2) Nothing bounds `depth` above, so height `1 - depth` may be any negative number, below the slab;
`Cell.move` drives cells there.
(3) `outside` (depth < lean) is "strictly outside the cone", which encodes W-016, "nothing can be
placed inside the cone". W-089 withdrew W-016 as a placeholder (2026-11-10). -/
@[ext] structure Cell where
  depth : ℝ
  lean : ℝ
  theta : Real.Angle
  depth_nonneg : 0 ≤ depth
  outside : depth < lean

/-- `σ² = ρ² - D²`. DYNAMICS-SPECIFICATION §1, level row. -/
def Cell.separationSq (c : Cell) : ℝ := c.lean ^ 2 - c.depth ^ 2

/-- `σ = √(ρ² - D²)`. -/
def Cell.separation (c : Cell) : ℝ := Real.sqrt c.separationSq

/-- Departure `d = ρ - D`. -/
def Cell.departure (c : Cell) : ℝ := c.lean - c.depth

/-- Setpoint distance `g = d / √2`. DYNAMICS-SPECIFICATION §1. -/
def Cell.gap (c : Cell) : ℝ := c.departure / Real.sqrt 2

/-- `|A s*| = (ρ + D) / √2`. -/
def Cell.setpointDepth (c : Cell) : ℝ := (c.lean + c.depth) / Real.sqrt 2

/-- The point of the cell in Obelisk's ambient space. Height `1 - D` may be negative. -/
def Cell.point (c : Cell) : Point := (c.lean • dirVec c.theta, 1 - c.depth)

lemma sqrt_two_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.2 (by norm_num)

lemma sqrt_two_ne_zero : Real.sqrt 2 ≠ 0 := sqrt_two_pos.ne'

lemma Cell.departure_pos (c : Cell) : 0 < c.departure := sub_pos.mpr c.outside

lemma Cell.lean_pos (c : Cell) : 0 < c.lean := lt_of_le_of_lt c.depth_nonneg c.outside

lemma Cell.separationSq_nonneg (c : Cell) : 0 ≤ c.separationSq := by
  have hmul : c.lean ^ 2 - c.depth ^ 2 = (c.lean - c.depth) * (c.lean + c.depth) := by ring
  rw [separationSq, hmul]
  exact mul_nonneg c.departure_pos.le (add_nonneg c.lean_pos.le c.depth_nonneg)

lemma Cell.separation_sq (c : Cell) : c.separation ^ 2 = c.separationSq :=
  Real.sq_sqrt c.separationSq_nonneg

lemma Cell.separation_pos (c : Cell) : 0 < c.separation := by
  rw [separation, Real.sqrt_pos]
  have hmul : c.separationSq = c.departure * (c.lean + c.depth) := by
    unfold separationSq departure; ring
  rw [hmul]
  exact mul_pos c.departure_pos (add_pos_of_pos_of_nonneg c.lean_pos c.depth_nonneg)

/-- DYNAMICS-SPECIFICATION §1: `σ² = d (d + 2D)`. -/
theorem Cell.separationSq_departure (c : Cell) :
    c.separationSq = c.departure * (c.departure + 2 * c.depth) := by
  unfold separationSq departure; ring

/-- DYNAMICS-SPECIFICATION §1: `σ² = ρ² - D²`. -/
theorem Cell.separationSq_coordinates (c : Cell) :
    c.separation ^ 2 = c.lean ^ 2 - c.depth ^ 2 := by
  rw [separation_sq, separationSq]

/-- Area of triangle `A, s*, q` in the `(D, ρ)` plane, as the handoff codes it. -/
def Cell.triangleArea (c : Cell) : ℝ :=
  1 / 2 * |(c.depth + c.lean) / 2 * (c.lean - c.depth)|

/-- DYNAMICS-SPECIFICATION §1, R9(c): `4 · Area(A, s*, q) = σ²`. -/
theorem Cell.four_area_eq_separationSq (c : Cell) :
    4 * c.triangleArea = c.separation ^ 2 := by
  unfold triangleArea
  have hnn : 0 ≤ (c.depth + c.lean) / 2 * (c.lean - c.depth) := by
    apply mul_nonneg
    · exact div_nonneg (add_nonneg c.depth_nonneg c.lean_pos.le) (by norm_num)
    · exact sub_nonneg.mpr (le_of_lt c.outside)
  rw [abs_of_nonneg hnn, separationSq_coordinates]
  ring

/-- DYNAMICS-SPECIFICATION §1: `g = d / √2`, so `g √2 = d`. -/
theorem Cell.gap_mul_sqrt_two (c : Cell) : c.gap * Real.sqrt 2 = c.departure := by
  unfold gap
  exact div_mul_cancel₀ _ sqrt_two_ne_zero

lemma Cell.gap_pos (c : Cell) : 0 < c.gap := by
  unfold gap
  exact div_pos c.departure_pos sqrt_two_pos

/-- DYNAMICS-SPECIFICATION §1, R9(d): `g · |A s*| = σ² / 2`. -/
theorem Cell.gap_mul_setpointDepth (c : Cell) :
    c.gap * c.setpointDepth = c.separation ^ 2 / 2 := by
  have hsq : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  calc
    c.gap * c.setpointDepth
        = c.departure / Real.sqrt 2 * ((c.lean + c.depth) / Real.sqrt 2) := by
          simp [gap, setpointDepth]
    _ = c.departure * (c.lean + c.depth) / ((Real.sqrt 2) ^ 2) := by ring
    _ = c.departure * (c.lean + c.depth) / 2 := by rw [hsq]
    _ = (c.lean ^ 2 - c.depth ^ 2) / 2 := by unfold departure; ring
    _ = c.separation ^ 2 / 2 := by rw [← separationSq_coordinates]

/-- DYNAMICS-SPECIFICATION §1: both coordinates of `s*` are `(2D + d) / 2`,
so `s*` lies on the cone's generatrix in the cell's radial plane.

Note 2026-11-11 (agent-written, seal, review of ConeDynamics #140; review F4). True by
construction: the statement is the identity `(2D + d)/2 = (D + ρ)/2` with `d = ρ - D`. No point
`s*` is defined in Lean; that `s*` lies on the generatrix is said in this docstring only (the
reviewer checked it by hand). -/
theorem Cell.setpoint_on_generatrix (c : Cell) :
    (2 * c.depth + c.departure) / 2 = (c.depth + c.lean) / 2 := by
  unfold departure; ring

lemma Cell.point_norm (c : Cell) : ‖c.point.1‖ = c.lean := by
  simp [point, norm_smul, norm_dirVec, abs_of_nonneg c.lean_pos.le]

/-- `halfWidth` is `arccos(D / ρ)` for a cell outside the cone.
DYNAMICS-SPECIFICATION §1, half-width row; `Wedges.lean` `halfWidth`. -/
theorem Cell.halfWidth_eq_arccos (c : Cell) :
    halfWidth c.point = Real.arccos (c.depth / c.lean) := by
  have hnorm : ‖c.point.1‖ = c.lean := c.point_norm
  have hsec : 1 - c.point.2 = c.depth := by simp [point]
  have hnot : ¬ ‖c.point.1‖ ≤ 1 - c.point.2 := by
    rw [hnorm, hsec]; exact not_le_of_gt c.outside
  rw [halfWidth, ite_eq_right hnot, hnorm, hsec]

/-- The same half-width is `arccos (segA h d)`. `CircleSegment.lean` `segA`. -/
theorem Cell.halfWidth_eq_arccos_segA (c : Cell) :
    halfWidth c.point = Real.arccos (segA (1 - c.depth) c.departure) := by
  rw [halfWidth_eq_arccos]
  congr 1
  unfold segA departure
  field_simp [c.lean_pos.ne']
  ring

/-- On or inside the cone's section, `halfWidth` is 0.
DYNAMICS-SPECIFICATION §1: "0 if the cell is on or inside the cone". -/
theorem halfWidth_zero_of_not_outside {p : Point} (h : ‖p.1‖ ≤ 1 - p.2) :
    halfWidth p = 0 := by
  simp [halfWidth, h]

/-- `σ² / (2g)` deepens when the gap shrinks.
DYNAMICS-SPECIFICATION §7. -/
theorem setpointDepth_anti {g₁ g₂ σ : ℝ} (_hσ : 0 < σ) (hg₁ : 0 < g₁) (hg₂ : 0 < g₂)
    (hle : g₂ ≤ g₁) : σ ^ 2 / (2 * g₁) ≤ σ ^ 2 / (2 * g₂) := by
  have h2 : (0 : ℝ) < 2 := by norm_num
  have : 0 < 2 * g₁ := by positivity
  have : 0 < 2 * g₂ := by positivity
  refine div_le_div_of_nonneg_left (sq_nonneg σ) ?_ ?_
  · positivity
  · gcongr

/-- DYNAMICS-SPECIFICATION §1: `α = 2 arctan(√2 · g / σ)`. -/
theorem Cell.halfWidth_eq_two_arctan (c : Cell) :
    halfWidth c.point = 2 * Real.arctan (Real.sqrt 2 * c.gap / c.separation) := by
  set α := halfWidth c.point
  have hα : α = Real.arccos (c.depth / c.lean) := c.halfWidth_eq_arccos
  have hdiv0 : 0 ≤ c.depth / c.lean := div_nonneg c.depth_nonneg c.lean_pos.le
  have hdiv1 : c.depth / c.lean ≤ 1 := (div_le_one c.lean_pos).2 (le_of_lt c.outside)
  have hm1 : -1 ≤ c.depth / c.lean := by linarith
  have hcos : Real.cos α = c.depth / c.lean := by
    rw [hα]; exact Real.cos_arccos hm1 hdiv1
  have hsq : 1 - (c.depth / c.lean) ^ 2 = c.separation ^ 2 / c.lean ^ 2 := by
    rw [c.separationSq_coordinates]
    field_simp [c.lean_pos.ne']
  have hsin : Real.sin α = c.separation / c.lean := by
    rw [hα, Real.sin_arccos, hsq, Real.sqrt_div (sq_nonneg c.separation),
      Real.sqrt_sq c.separation_pos.le, Real.sqrt_sq c.lean_pos.le]
  have hα0 : 0 ≤ α := by rw [hα]; exact Real.arccos_nonneg _
  have hαle : α ≤ π / 2 := by rw [hα]; exact (Real.arccos_le_pi_div_two).2 hdiv0
  have hcos2 : Real.cos α = 2 * Real.cos (α / 2) ^ 2 - 1 := by
    simpa [two_mul] using Real.cos_two_mul (α / 2)
  have hsin2 : Real.sin α = 2 * Real.sin (α / 2) * Real.cos (α / 2) := by
    simpa [two_mul, mul_assoc] using Real.sin_two_mul (α / 2)
  have hhalf : 0 < Real.cos (α / 2) := by
    apply Real.cos_pos_of_mem_Ioo
    refine ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos, hαle]⟩
  have htan : Real.tan (α / 2) = Real.sin α / (1 + Real.cos α) := by
    rw [Real.tan_eq_sin_div_cos, hsin2, hcos2]
    field_simp [hhalf.ne']
    ring
  have hratio : Real.sin α / (1 + Real.cos α) =
      Real.sqrt 2 * c.gap / c.separation := by
    rw [hsin, hcos]
    field_simp [c.lean_pos.ne', c.separation_pos.ne', sqrt_two_ne_zero]
    rw [show Real.sqrt 2 * c.gap = c.departure by rw [mul_comm, c.gap_mul_sqrt_two]]
    rw [c.separationSq_coordinates]
    unfold departure
    have hfac : c.lean ^ 2 - c.depth ^ 2 = (c.lean - c.depth) * (c.lean + c.depth) := by ring
    rw [hfac]
    have hden : c.lean + c.depth ≠ 0 := by linarith [c.lean_pos, c.depth_nonneg]
    exact mul_div_cancel_right₀ _ hden
  have hmem : -(π / 2) < α / 2 ∧ α / 2 < π / 2 := by
    constructor <;> linarith [Real.pi_pos, hα0, hαle]
  have harg : α / 2 = Real.arctan (Real.sqrt 2 * c.gap / c.separation) := by
    have hteq : Real.tan (α / 2) = Real.sqrt 2 * c.gap / c.separation := htan.trans hratio
    rw [← hteq]
    exact (Real.arctan_tan hmem.1 hmem.2).symm
  linarith

/-- The handoff's trigonometric interior share matches the circle-segment expression.
DYNAMICS-SPECIFICATION §1, interior-share row. -/
theorem interiorShare_trig {α : ℝ} (h0 : 0 ≤ α) (hπ : α ≤ π) :
    (α - Real.sin α * Real.cos α) / π =
      (Real.arccos (Real.cos α) - Real.cos α * Real.sqrt (1 - Real.cos α ^ 2)) / π := by
  have hα : Real.arccos (Real.cos α) = α := Real.arccos_cos h0 hπ
  have hsin : Real.sin α = Real.sqrt (1 - Real.cos α ^ 2) := by
    rw [← Real.sin_arccos (Real.cos α), hα]
  rw [hα, hsin, mul_comm]

/-- In the slab, that expression is `iotaE` of the cell.
`CircleSegment.lean` `interior_share_single`. Requires `0 < D ≤ 1`. -/
def Cell.toPlace (c : Cell) (hTop : c.depth ≤ 1) (hBot : 0 < c.depth) : Place where
  height := 1 - c.depth
  direction := c.theta
  axisDist := c.lean
  height_mem := by
    constructor <;> linarith [c.depth_nonneg, hTop]
  dist_nonneg := c.lean_pos.le

lemma Cell.toPlace_outside (c : Cell) (hTop : c.depth ≤ 1) (hBot : 0 < c.depth) :
    (c.toPlace hTop hBot).Outside := by
  refine ⟨?_, ?_⟩
  · simp [coneRadius, toPlace]
    linarith [c.outside]
  · intro h
    simp [toPlace] at h
    linarith

lemma Cell.toPlace_point (c : Cell) (hTop : c.depth ≤ 1) (hBot : 0 < c.depth) :
    toPoint (c.toPlace hTop hBot) = c.point := by
  simp [toPoint, toPlace, point]

/-- DYNAMICS-SPECIFICATION §1: the interior share is `(α - sin α cos α) / π`,
and that equals `interior_share_single`.
No longer theory (W-091, 2026-11-10): it rests on the angle test from A. -/
theorem Cell.interiorShare_eq_iotaE (c : Cell) (hTop : c.depth ≤ 1) (hBot : 0 < c.depth) :
    iotaE {toPoint (c.toPlace hTop hBot)} =
      (halfWidth c.point - Real.sin (halfWidth c.point) * Real.cos (halfWidth c.point)) / π := by
  have hp := c.toPlace_outside hTop hBot
  have hh : (c.toPlace hTop hBot).height < 1 := by simp [toPlace]; linarith
  have hd : 0 < (c.toPlace hTop hBot).departure := by
    simp only [Place.departure, toPlace, coneRadius]
    linarith [c.outside]
  rw [interior_share_single _ hp hh hd]
  have hseg : segA (c.toPlace hTop hBot).height (c.toPlace hTop hBot).departure =
      c.depth / c.lean := by
    simp only [toPlace, Place.departure, coneRadius, segA]
    field_simp [c.lean_pos.ne']
    ring
  rw [hseg, ← c.halfWidth_eq_arccos]
  have hcos : Real.cos (halfWidth c.point) = c.depth / c.lean := by
    rw [c.halfWidth_eq_arccos]
    exact Real.cos_arccos (by linarith [div_nonneg c.depth_nonneg c.lean_pos.le])
      ((div_le_one c.lean_pos).2 (le_of_lt c.outside))
  rw [← hcos]
  have h0 : 0 ≤ halfWidth c.point := by
    rw [c.halfWidth_eq_arccos]; exact Real.arccos_nonneg _
  have hπb : halfWidth c.point ≤ π := by
    rw [c.halfWidth_eq_arccos]; exact Real.arccos_le_pi _
  have hsin : Real.sin (halfWidth c.point) =
      Real.sqrt (1 - Real.cos (halfWidth c.point) ^ 2) := by
    rw [← Real.sin_arccos (Real.cos (halfWidth c.point)), Real.arccos_cos h0 hπb]
  rw [← hsin]
  ring

/-- The tent gap adds across apart wedges. This is `unionGap_union` for `shadowOf`.
DYNAMICS-SPECIFICATION §1, drawing-gap row. -/
theorem tentGap_adds {X Y : Set Point} (hX : X ⊆ slab) (hY : Y ⊆ slab)
    (h : ∀ p ∈ X, ∀ q ∈ Y, WedgesApart p q)
    (hXf : volume (unionRule shadowOf X) ≠ ⊤) (hYf : volume (unionRule shadowOf Y) ≠ ⊤) :
    unionGap shadowOf (X ∪ Y) = unionGap shadowOf X + unionGap shadowOf Y :=
  unionGap_union shadowOf_wedgeBounded hX hY h hXf hYf

/-! ## Level motion -/

lemma exp_neg_mul_le_one {η r : ℝ} (hη : 0 ≤ η) (hr : 0 ≤ r) :
    Real.exp (-(η * r)) ≤ 1 := by
  rw [Real.exp_le_one_iff]
  nlinarith

/-- One moment of level motion: `g ↦ g exp(-η π u)`, with `σ` and `θ` held.
DYNAMICS-SPECIFICATION §7.

Note 2026-11-11 (agent-written, seal, review of ConeDynamics #140; review F6, F7). This replaces
the cell's (depth, lean) at fixed θ, so the cell's place changes: it moves cells. W-090 (2026-11-10)
says a cell is [the owner's words; kept in the source repository], so this and everything built on it rest on a withdrawn basis. The
header's [the owner's words; kept in the source repository] is overtaken by W-090: the motion is not
only unadopted, its premise that cells move is withdrawn. Will has said that in the physics sense
[the owner's words; kept in the source repository] (ledger `dec-20261110-fixed-is-coordinate-transformation`),
but no reading of this map as a coordinate transformation, or as a change of what a fixed place
carries, has been written; as stated, it moves the cell. -/
def Cell.move (c : Cell) (η r : ℝ) (hη : 0 ≤ η) (hr : 0 ≤ r) : Cell := by
  let g' : ℝ := c.gap * Real.exp (-(η * r))
  let d' : ℝ := Real.sqrt 2 * g'
  let depth' : ℝ := (c.separation ^ 2 - d' ^ 2) / (2 * d')
  have hd' : 0 < d' := mul_pos sqrt_two_pos (mul_pos c.gap_pos (Real.exp_pos _))
  have hle : d' ≤ c.departure := by
    have hg : g' ≤ c.gap :=
      mul_le_of_le_one_right c.gap_pos.le (exp_neg_mul_le_one hη hr)
    calc
      d' = Real.sqrt 2 * g' := rfl
      _ ≤ Real.sqrt 2 * c.gap := mul_le_mul_of_nonneg_left hg sqrt_two_pos.le
      _ = c.gap * Real.sqrt 2 := by ring
      _ = c.departure := c.gap_mul_sqrt_two
  have hsq : d' ^ 2 ≤ c.separation ^ 2 := by
    have hdep : c.departure ^ 2 ≤ c.separation ^ 2 := by
      have h := c.separationSq_departure
      rw [← c.separation_sq] at h
      nlinarith [h, c.depth_nonneg, c.departure_pos.le]
    nlinarith [hle, hd'.le, c.departure_pos.le, hdep]
  have hdepth : 0 ≤ depth' := div_nonneg (sub_nonneg.mpr hsq) (by linarith)
  have hout : depth' < depth' + d' := by linarith
  exact { depth := depth', lean := depth' + d', theta := c.theta,
          depth_nonneg := hdepth, outside := hout }

/-- DYNAMICS-SPECIFICATION §7: direction is held. -/
theorem Cell.move_theta (c : Cell) {η r : ℝ} (hη : 0 ≤ η) (hr : 0 ≤ r) :
    (c.move η r hη hr).theta = c.theta := by
  simp [move]

/-- DYNAMICS-SPECIFICATION §7: `g` is multiplied by `exp(-η r)`. -/
theorem Cell.move_gap (c : Cell) {η r : ℝ} (hη : 0 ≤ η) (hr : 0 ≤ r) :
    (c.move η r hη hr).gap = c.gap * Real.exp (-(η * r)) := by
  simp only [move, gap, departure]
  rw [add_sub_cancel_left]
  field_simp [sqrt_two_ne_zero]

/-- The level `σ` is held. DYNAMICS-SPECIFICATION §7. -/
theorem Cell.move_separation (c : Cell) {η r : ℝ} (hη : 0 ≤ η) (hr : 0 ≤ r) :
    (c.move η r hη hr).separation = c.separation := by
  set d' : ℝ := Real.sqrt 2 * (c.gap * Real.exp (-(η * r)))
  have hd' : 0 < d' := mul_pos sqrt_two_pos (mul_pos c.gap_pos (Real.exp_pos _))
  have hinside : ((c.separation ^ 2 - d' ^ 2) / (2 * d') + d') ^ 2 -
      ((c.separation ^ 2 - d' ^ 2) / (2 * d')) ^ 2 = c.separation ^ 2 := by
    field_simp [hd'.ne']
    ring
  simp only [move, separation]
  change Real.sqrt (((c.separation ^ 2 - d' ^ 2) / (2 * d') + d') ^ 2 -
      ((c.separation ^ 2 - d' ^ 2) / (2 * d')) ^ 2) = c.separation
  rw [hinside, Real.sqrt_sq c.separation_pos.le]

/-- A moment with `π u = 0` does not move the cell.
DYNAMICS-SPECIFICATION §7, C3D5. -/
theorem Cell.move_eq_of_rate_zero (c : Cell) {η : ℝ} (hη : 0 ≤ η) :
    c.move η 0 hη (le_refl 0) = c := by
  apply Cell.ext
  · simp only [move, mul_zero, neg_zero, Real.exp_zero, mul_one]
    have hsq : c.separation ^ 2 - c.departure ^ 2 = 2 * c.depth * c.departure := by
      rw [c.separation_sq, c.separationSq_departure]
      ring
    rw [show Real.sqrt 2 * c.gap = c.departure by rw [mul_comm, c.gap_mul_sqrt_two], hsq]
    field_simp [c.departure_pos.ne']
  · simp only [move, mul_zero, neg_zero, Real.exp_zero, mul_one]
    have hsq : c.separation ^ 2 - c.departure ^ 2 = 2 * c.depth * c.departure := by
      rw [c.separation_sq, c.separationSq_departure]
      ring
    rw [show Real.sqrt 2 * c.gap = c.departure by rw [mul_comm, c.gap_mul_sqrt_two], hsq]
    field_simp [c.departure_pos.ne']
    unfold departure
    ring
  · simp [move]

lemma Cell.angle_preserved (c₁ c₂ : Cell) {η r₁ r₂ : ℝ}
    (hη : 0 ≤ η) (hr₁ : 0 ≤ r₁) (hr₂ : 0 ≤ r₂) :
    angle (c₁.move η r₁ hη hr₁).point.1 (c₂.move η r₂ hη hr₂).point.1 =
      angle c₁.point.1 c₂.point.1 := by
  have h1 : 0 < (c₁.move η r₁ hη hr₁).lean := (c₁.move η r₁ hη hr₁).lean_pos
  have h2 : 0 < (c₂.move η r₂ hη hr₂).lean := (c₂.move η r₂ hη hr₂).lean_pos
  simp only [point, move_theta]
  rw [angle_smul_left_of_pos _ _ h1, angle_smul_right_of_pos _ _ h2,
      angle_smul_left_of_pos _ _ c₁.lean_pos, angle_smul_right_of_pos _ _ c₂.lean_pos]

lemma ratio_anti {σ d₁ d₂ : ℝ} (hσ : 0 < σ) (hd₁ : 0 < d₁) (hd₂ : 0 < d₂)
    (hle : d₂ ≤ d₁) (_hs₁ : d₁ ≤ σ) (_hs₂ : d₂ ≤ σ) :
    (σ ^ 2 - d₁ ^ 2) / (σ ^ 2 + d₁ ^ 2) ≤ (σ ^ 2 - d₂ ^ 2) / (σ ^ 2 + d₂ ^ 2) := by
  have hden₁ : 0 < σ ^ 2 + d₁ ^ 2 := by positivity
  have hden₂ : 0 < σ ^ 2 + d₂ ^ 2 := by positivity
  rw [div_le_div_iff₀ hden₁ hden₂]
  have hsq : d₂ ^ 2 ≤ d₁ ^ 2 := by nlinarith
  have hdiff : (σ ^ 2 - d₁ ^ 2) * (σ ^ 2 + d₂ ^ 2) -
      (σ ^ 2 - d₂ ^ 2) * (σ ^ 2 + d₁ ^ 2) = 2 * σ ^ 2 * (d₂ ^ 2 - d₁ ^ 2) := by ring
  apply le_of_sub_nonpos
  rw [hdiff]
  nlinarith [hsq, sq_nonneg σ]

/-- Shrinking the gap narrows the half-width. DYNAMICS-SPECIFICATION §7, C3D3. -/
theorem Cell.halfWidth_le_of_move (c : Cell) {η r : ℝ} (hη : 0 ≤ η) (hr : 0 ≤ r) :
    halfWidth (c.move η r hη hr).point ≤ halfWidth c.point := by
  rw [(c.move η r hη hr).halfWidth_eq_arccos, c.halfWidth_eq_arccos]
  apply Real.arccos_le_arccos
  -- `D/ρ = (σ² - d²)/(σ² + d²)`, and the moved departure is smaller
  have hσ : (c.move η r hη hr).separation = c.separation := c.move_separation hη hr
  have hdle : (c.move η r hη hr).departure ≤ c.departure := by
    have hgap : (c.move η r hη hr).gap ≤ c.gap := by
      rw [move_gap]
      exact mul_le_of_le_one_right c.gap_pos.le (exp_neg_mul_le_one hη hr)
    calc
      (c.move η r hη hr).departure = Real.sqrt 2 * (c.move η r hη hr).gap := by
        rw [mul_comm, (c.move η r hη hr).gap_mul_sqrt_two]
      _ ≤ Real.sqrt 2 * c.gap := mul_le_mul_of_nonneg_left hgap sqrt_two_pos.le
      _ = c.departure := by rw [mul_comm, c.gap_mul_sqrt_two]
  have hdep_le_σ : c.departure ≤ c.separation := by
    have h := c.separation_sq
    rw [separationSq_departure] at h
    have : c.departure ^ 2 ≤ c.separation ^ 2 := by nlinarith [h, c.depth_nonneg, c.departure_pos.le]
    have ha : 0 ≤ c.departure := c.departure_pos.le
    have hb : 0 ≤ c.separation := c.separation_pos.le
    nlinarith
  have hdep_le_σ' : (c.move η r hη hr).departure ≤ (c.move η r hη hr).separation := by
    simpa [hσ] using
      (by
        have h := (c.move η r hη hr).separation_sq
        rw [(c.move η r hη hr).separationSq_departure] at h
        have : (c.move η r hη hr).departure ^ 2 ≤ (c.move η r hη hr).separation ^ 2 := by
          nlinarith [h, (c.move η r hη hr).depth_nonneg, (c.move η r hη hr).departure_pos.le]
        nlinarith [(c.move η r hη hr).departure_pos.le, (c.move η r hη hr).separation_pos.le])
  -- `D/ρ = (σ² − d²)/(σ² + d²)`, from `σ² = d(ρ + D)`.
  have hid (cell : Cell) :
      cell.depth / cell.lean =
        (cell.separation ^ 2 - cell.departure ^ 2) /
          (cell.separation ^ 2 + cell.departure ^ 2) := by
    have hσsq : cell.separation ^ 2 = cell.departure * (cell.lean + cell.depth) := by
      rw [cell.separation_sq, Cell.separationSq]
      unfold departure
      ring
    have hsub : cell.separation ^ 2 - cell.departure ^ 2 =
        cell.departure * (2 * cell.depth) := by
      rw [hσsq]
      unfold departure
      ring
    have hadd : cell.separation ^ 2 + cell.departure ^ 2 =
        cell.departure * (2 * cell.lean) := by
      rw [hσsq]
      unfold departure
      ring
    rw [hsub, hadd, mul_div_mul_left _ _ cell.departure_pos.ne',
      mul_div_mul_left _ _ (by norm_num : (2 : ℝ) ≠ 0)]
  rw [hid (c.move η r hη hr), hid c, hσ]
  exact ratio_anti c.separation_pos c.departure_pos (c.move η r hη hr).departure_pos hdle
    hdep_le_σ (by simpa [hσ] using hdep_le_σ')

/-- Cells exchange when their wedges are not apart.
DYNAMICS-SPECIFICATION §3.

Note 2026-11-11 (agent-written, seal, review of ConeDynamics #140; review F5). This rule lets
`halfWidth`, a measure along lines from A, decide who exchanges with whom. The 2026-11-10 ledger row
`dec-20261110-measures-from-a-kept-no-meaning` keeps such measures as quantities with no meaning
and no constraint, so the exchange meaning of `linked` has no standing. `WedgesApart` was built
(`Wedges.lean`, tracker #66) as the grouping test for drawn regions, for the envelope measure
archived by W-085/W-086. It is not the angle test of W-091. As geometry of fixed points, results
about `linked` stand; as a rule of exchange, they do not. -/
def linked (p q : Point) : Prop := ¬ WedgesApart p q

/-- Links only close: a later link was already a link.
DYNAMICS-SPECIFICATION §7, C3D3. -/
theorem links_only_close (c₁ c₂ : Cell) {η r₁ r₂ : ℝ}
    (hη : 0 ≤ η) (hr₁ : 0 ≤ r₁) (hr₂ : 0 ≤ r₂)
    (hlink : linked (c₁.move η r₁ hη hr₁).point (c₂.move η r₂ hη hr₂).point) :
    linked c₁.point c₂.point := by
  unfold linked WedgesApart at hlink ⊢
  have hangle := Cell.angle_preserved c₁ c₂ hη hr₁ hr₂
  rw [hangle] at hlink
  have h1 := c₁.halfWidth_le_of_move hη hr₁
  have h2 := c₂.halfWidth_le_of_move hη hr₂
  have hlt : angle c₁.point.1 c₂.point.1 <
      halfWidth (c₁.move η r₁ hη hr₁).point + halfWidth (c₂.move η r₂ hη hr₂).point :=
    not_le.mp hlink
  have : angle c₁.point.1 c₂.point.1 < halfWidth c₁.point + halfWidth c₂.point := by
    linarith
  exact not_le.mpr this

/-- `|A s*| = σ² / (2g)` does not decrease when the cell moves.
DYNAMICS-SPECIFICATION §7. -/
theorem Cell.setpointDepth_move_ge (c : Cell) {η r : ℝ} (hη : 0 ≤ η) (hr : 0 ≤ r) :
    c.separation ^ 2 / (2 * c.gap) ≤
      (c.move η r hη hr).separation ^ 2 / (2 * (c.move η r hη hr).gap) := by
  rw [c.move_separation hη hr]
  apply setpointDepth_anti c.separation_pos c.gap_pos (c.move η r hη hr).gap_pos
  rw [move_gap]
  exact mul_le_of_le_one_right c.gap_pos.le (exp_neg_mul_le_one hη hr)

/-- A finite run of moments. -/
def applyRates (c : Cell) (η : ℝ) (hη : 0 ≤ η) : List { r : ℝ // 0 ≤ r } → Cell
  | [] => c
  | ⟨r, hr⟩ :: rs => applyRates (c.move η r hη hr) η hη rs

/-- DYNAMICS-SPECIFICATION §7, the discrete positive-gap barrier:
`g(s) = g(0) exp(-η Σ r) > 0` for every finite list of rates. -/
theorem applyRates_gap (c : Cell) (η : ℝ) (hη : 0 ≤ η) (rates : List { r : ℝ // 0 ≤ r }) :
    (applyRates c η hη rates).gap =
      c.gap * Real.exp (-(η * (rates.map Subtype.val).sum)) := by
  induction rates generalizing c with
  | nil => simp [applyRates, Real.exp_zero]
  | cons r rs ih =>
    simp only [applyRates, List.map_cons, List.sum_cons, ih, Cell.move_gap]
    rw [mul_assoc, ← Real.exp_add]
    ring_nf

/-- Note 2026-11-11 (agent-written, seal, review of ConeDynamics #140; review F4). True by
construction: every `Cell` has `gap > 0` from its field `outside` (`Cell.gap_pos`), so this holds
for any function returning a `Cell`. The positive-gap barrier is in the type, not derived from the
law; `applyRates_gap` (the exact formula) is the consequence of the law. -/
theorem applyRates_gap_pos (c : Cell) (η : ℝ) (hη : 0 ≤ η)
    (rates : List { r : ℝ // 0 ≤ r }) : 0 < (applyRates c η hη rates).gap := by
  rw [applyRates_gap]
  exact mul_pos c.gap_pos (Real.exp_pos _)

theorem applyRates_theta (c : Cell) (η : ℝ) (hη : 0 ≤ η)
    (rates : List { r : ℝ // 0 ≤ r }) : (applyRates c η hη rates).theta = c.theta := by
  induction rates generalizing c with
  | nil => rfl
  | cons r rs ih => simp [applyRates, ih, Cell.move_theta]

/-! ## Quiescence -/

/-- Geometry plus the two poles' fatigue and the shared persuadability.
DYNAMICS-SPECIFICATION §2 and §8. -/
structure Field (n : ℕ) where
  cell : Fin n → Cell
  fatigueM : Fin n → ℝ
  fatigueK : Fin n → ℝ
  persuadability : Fin n → ℝ

/-- One quiet calendar window: no moment ticks, so the cells stay, while fatigue and
resting persuadability relax. DYNAMICS-SPECIFICATION §8, C-036 / C3D4. -/
def Field.quietStep {n : ℕ} (s : Field n) (τ lam π0 : ℝ) : Field n where
  cell := s.cell
  fatigueM := fun i => s.fatigueM i * (1 - 1 / τ)
  fatigueK := fun i => s.fatigueK i * (1 - 1 / τ)
  persuadability := fun i => π0 + (1 - lam) * (s.persuadability i - π0)

/-- `W` quiet windows in a row. -/
def Field.quiet {n : ℕ} (s : Field n) (W : ℕ) (τ lam π0 : ℝ) : Field n :=
  (fun t => t.quietStep τ lam π0)^[W] s

lemma Field.quiet_succ {n : ℕ} (s : Field n) (W : ℕ) (τ lam π0 : ℝ) :
    s.quiet (W + 1) τ lam π0 = (s.quiet W τ lam π0).quietStep τ lam π0 := by
  unfold Field.quiet
  rw [Function.iterate_succ_apply']

/-- C-036 / C3D4: across quiet windows the cells, hence places, setpoints, half-widths
and links, are unchanged.

Note 2026-11-11 (agent-written, seal, review of ConeDynamics #140; review F4). True by
construction: `Field.quietStep` is defined with `cell := s.cell`. The specification's substantive
step (no lit cell and nothing waiting, so no moment ticks) is not in Lean. `quiet_halfWidth` and
`quiet_links` follow by rewriting. -/
theorem Field.quiet_cell {n : ℕ} (s : Field n) (W : ℕ) (τ lam π0 : ℝ) :
    (s.quiet W τ lam π0).cell = s.cell := by
  induction W with
  | zero => simp [quiet]
  | succ W ih => rw [Field.quiet_succ, Field.quietStep, ih]

theorem Field.quiet_halfWidth {n : ℕ} (s : Field n) (W : ℕ) (τ lam π0 : ℝ) (i : Fin n) :
    halfWidth ((s.quiet W τ lam π0).cell i).point = halfWidth (s.cell i).point := by
  rw [quiet_cell]

theorem Field.quiet_links {n : ℕ} (s : Field n) (W : ℕ) (τ lam π0 : ℝ) (i j : Fin n) :
    linked ((s.quiet W τ lam π0).cell i).point ((s.quiet W τ lam π0).cell j).point ↔
      linked (s.cell i).point (s.cell j).point := by
  rw [quiet_cell]

/-- C3D4: fatigue is multiplied by `(1 - 1/τ) ^ W`. -/
theorem Field.quiet_fatigueM {n : ℕ} (s : Field n) (W : ℕ) (τ lam π0 : ℝ) (i : Fin n) :
    (s.quiet W τ lam π0).fatigueM i = s.fatigueM i * (1 - 1 / τ) ^ W := by
  induction W with
  | zero => simp [quiet]
  | succ W ih =>
    rw [Field.quiet_succ]
    simp only [Field.quietStep]
    rw [ih, pow_succ]
    ring

theorem Field.quiet_fatigueK {n : ℕ} (s : Field n) (W : ℕ) (τ lam π0 : ℝ) (i : Fin n) :
    (s.quiet W τ lam π0).fatigueK i = s.fatigueK i * (1 - 1 / τ) ^ W := by
  induction W with
  | zero => simp [quiet]
  | succ W ih =>
    rw [Field.quiet_succ]
    simp only [Field.quietStep]
    rw [ih, pow_succ]
    ring

/-- C3D4: persuadability moves to `π0 + (1 - lam) ^ W (π - π0)`. -/
theorem Field.quiet_persuadability {n : ℕ} (s : Field n) (W : ℕ) (τ lam π0 : ℝ) (i : Fin n) :
    (s.quiet W τ lam π0).persuadability i =
      π0 + (1 - lam) ^ W * (s.persuadability i - π0) := by
  induction W with
  | zero => simp [quiet]
  | succ W ih =>
    rw [Field.quiet_succ]
    simp only [Field.quietStep]
    rw [ih, pow_succ]
    ring

/-- Conductance `gᵢⱼ = πᵢ πⱼ`. DYNAMICS-SPECIFICATION §3, R7. -/
def conductance (πi πj : ℝ) : ℝ := πi * πj

theorem conductance_eq_zero_of_unpersuadable {πi πj : ℝ} (h : πi = 0) :
    conductance πi πj = 0 := by
  simp [conductance, h]

/-- Uptake into `i` factors through `πᵢ`, so an unpersuadable cell takes nothing up. -/
def uptake (πi : ℝ) (inbound : List ℝ) : ℝ :=
  (inbound.map fun t => πi * t).sum

theorem uptake_eq_zero_of_unpersuadable {πi : ℝ} (inbound : List ℝ) (h : πi = 0) :
    uptake πi inbound = 0 := by
  simp [uptake, h]

/-- C3D5: `π u = 0` freezes the cell, whether because `π = 0` or because uptake is 0. -/
theorem move_eq_of_product_zero (c : Cell) {η πu u : ℝ} (hη : 0 ≤ η) (hπ : 0 ≤ πu)
    (hu : 0 ≤ u) (h : πu * u = 0) :
    c.move η (πu * u) hη (mul_nonneg hπ hu) = c := by
  have hr : πu * u = 0 := h
  simpa [hr] using c.move_eq_of_rate_zero hη

/-- C3D6: place motion sees only the sum of the two poles' uptakes.
Swapping the poles does not change the step. DYNAMICS-SPECIFICATION §9.

Note 2026-11-11 (agent-written, seal, review of ConeDynamics #140; review F4). True by
construction: the statement is `uM + uK = uK + uM`, closed by `ring`. The specification's C3D6 is
about whole episodes with the poles' histories exchanged; that is not this theorem. -/
theorem move_swap_poles (c : Cell) {η πi uM uK : ℝ} (hη : 0 ≤ η) (hπ : 0 ≤ πi)
    (huM : 0 ≤ uM) (huK : 0 ≤ uK) :
    c.move η (πi * (uM + uK)) hη (by nlinarith) =
      c.move η (πi * (uK + uM)) hη (by nlinarith) := by
  congr 1
  ring

/-! ## The ring of equal windows -/

/-- Shorter arc from `i` to `j` on a cycle of `N` cells, in steps. -/
def forwardSteps (N : ℕ) (i j : Fin N) : ℕ := (j.val + N - i.val) % N

def cycleSteps (N : ℕ) (i j : Fin N) : ℕ :=
  min (forwardSteps N i j) (N - forwardSteps N i j)

lemma forwardSteps_lt {N : ℕ} (hN : 0 < N) (i j : Fin N) : forwardSteps N i j < N :=
  Nat.mod_lt _ hN

lemma forwardSteps_of_le {N : ℕ} (_hN : 0 < N) {i j : Fin N} (h : i.val ≤ j.val) :
    forwardSteps N i j = j.val - i.val := by
  unfold forwardSteps
  have hsub : j.val - i.val < N := by
    have := j.isLt
    omega
  have hsum : j.val + N - i.val = j.val - i.val + N := by omega
  rw [hsum, Nat.add_mod_right, Nat.mod_eq_of_lt hsub]

lemma forwardSteps_of_gt {N : ℕ} (_hN : 0 < N) {i j : Fin N} (h : j.val < i.val) :
    forwardSteps N i j = j.val + N - i.val := by
  unfold forwardSteps
  have hlt : j.val + N - i.val < N := by omega
  exact Nat.mod_eq_of_lt hlt

lemma cycleSteps_two_mul_le {N : ℕ} (hN : 0 < N) (i j : Fin N) :
    2 * cycleSteps N i j ≤ N := by
  unfold cycleSteps
  have hd : forwardSteps N i j < N := forwardSteps_lt hN i j
  rcases Nat.le_total (forwardSteps N i j) (N - forwardSteps N i j) with h | h
  · rw [min_eq_left h]; omega
  · rw [min_eq_right h]; omega

lemma cycleSteps_eq_zero_iff {N : ℕ} (hN : 0 < N) (i j : Fin N) :
    cycleSteps N i j = 0 ↔ i = j := by
  constructor
  · intro h
    unfold cycleSteps at h
    have hd : forwardSteps N i j < N := forwardSteps_lt hN i j
    have hmin : forwardSteps N i j = 0 ∨ N - forwardSteps N i j = 0 := by
      omega
    have hfwd : forwardSteps N i j = 0 := by
      rcases hmin with h0 | hN0
      · exact h0
      · have : forwardSteps N i j = N := by omega
        omega
    unfold forwardSteps at hfwd
    apply Fin.ext
    by_cases hij : i.val ≤ j.val
    · have := forwardSteps_of_le hN hij
      omega
    · have hlt : j.val < i.val := by omega
      have := forwardSteps_of_gt hN hlt
      omega
  · intro h
    subst h
    unfold cycleSteps forwardSteps
    simp

lemma cos_cycle {N : ℕ} (hN : 0 < N) (i j : Fin N) :
    Real.cos ((((j.val : ℝ) - i.val) * (2 * π / N))) =
      Real.cos (2 * π * (cycleSteps N i j : ℝ) / N) := by
  have hN0 : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  have hcomm (k : ℕ) :
      Real.cos ((k : ℝ) * (2 * π / N)) = Real.cos (2 * π * (k : ℝ) / N) := by
    congr 1
    ring
  have hreflect (k : ℕ) (hk : k ≤ N) :
      Real.cos (2 * π * ((N - k : ℕ) : ℝ) / N) = Real.cos (2 * π * (k : ℝ) / N) := by
    have hsub : ((N - k : ℕ) : ℝ) = (N : ℝ) - (k : ℝ) := by rw [Nat.cast_sub hk]
    have hcos : 2 * π * ((N - k : ℕ) : ℝ) / N = 2 * π - 2 * π * (k : ℝ) / N := by
      rw [hsub]
      field_simp [hN0]
    rw [hcos, Real.cos_two_pi_sub]
  by_cases hij : i.val ≤ j.val
  · have hd : forwardSteps N i j = j.val - i.val := forwardSteps_of_le hN hij
    have hreal : (j.val : ℝ) - i.val = forwardSteps N i j := by
      rw [hd, Nat.cast_sub hij]
    rw [hreal, hcomm]
    unfold cycleSteps
    by_cases hle : forwardSteps N i j ≤ N - forwardSteps N i j
    · rw [min_eq_left hle]
    · have hge : N - forwardSteps N i j ≤ forwardSteps N i j := by omega
      rw [min_eq_right hge, hreflect _ (by omega)]
  · have hlt : j.val < i.val := by omega
    have hd : forwardSteps N i j = j.val + N - i.val := forwardSteps_of_gt hN hlt
    have hreal : (j.val : ℝ) - (i.val : ℝ) = (forwardSteps N i j : ℝ) - (N : ℝ) := by
      rw [hd, Nat.cast_sub (show i.val ≤ j.val + N by omega), Nat.cast_add]
      ring
    have hshift : ((j.val : ℝ) - i.val) * (2 * π / N) =
        (forwardSteps N i j : ℝ) * (2 * π / N) - 2 * π := by
      rw [hreal]
      field_simp [hN0]
    rw [hshift, Real.cos_sub_two_pi, hcomm]
    unfold cycleSteps
    by_cases hle : forwardSteps N i j ≤ N - forwardSteps N i j
    · rw [min_eq_left hle]
    · have hge : N - forwardSteps N i j ≤ forwardSteps N i j := by omega
      rw [min_eq_right hge, hreflect _ (by omega)]

lemma cycleAngle_bounds {N : ℕ} (hN : 0 < N) (i j : Fin N) :
    0 ≤ 2 * π * (cycleSteps N i j : ℝ) / N ∧
      2 * π * (cycleSteps N i j : ℝ) / N ≤ π := by
  have h2 : (2 * cycleSteps N i j : ℝ) ≤ N := by
    exact_mod_cast cycleSteps_two_mul_le hN i j
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  refine ⟨?_, ?_⟩
  · positivity
  · rw [div_le_iff₀ hN0]
    nlinarith [Real.pi_pos, h2]

/-- Equal azimuth spacing. -/
def ringDir (N : ℕ) (i : Fin N) : Real.Angle :=
  ↑((i.val : ℝ) * (2 * π / N))

/-- One ring cell of half-width `α ∈ (0, π/2]`: depth `cos α`, radial distance 1. -/
def ringPt (α : ℝ) (N : ℕ) (i : Fin N) : Point :=
  ((1 : ℝ) • dirVec (ringDir N i), 1 - Real.cos α)

theorem ringPt_halfWidth {α : ℝ} {N : ℕ} (h0 : 0 < α) (hπ : α ≤ π / 2) (_hN : 0 < N)
    (i : Fin N) : halfWidth (ringPt α N i) = α := by
  have hαπ : α ≤ π := le_trans hπ (by linarith [Real.pi_nonneg])
  have hcos : Real.cos α < 1 := by
    rw [← Real.cos_zero]
    exact Real.cos_lt_cos_of_nonneg_of_le_pi (by linarith) hαπ h0
  have hnorm : ‖(1 : ℝ) • dirVec (ringDir N i)‖ = 1 := by
    simp [norm_dirVec]
  rw [halfWidth]
  have hnot : ¬ ‖(ringPt α N i).1‖ ≤ 1 - (ringPt α N i).2 := by
    simp only [ringPt]
    rw [hnorm]
    have : (1 : ℝ) - (1 - Real.cos α) = Real.cos α := by ring
    rw [this]
    exact not_le.mpr hcos
  simp only [hnot, ↓reduceIte]
  simp only [ringPt, hnorm, div_one]
  have : (1 : ℝ) - (1 - Real.cos α) = Real.cos α := by ring
  rw [this]
  exact Real.arccos_cos h0.le hαπ

lemma inner_dirVec (θ φ : Real.Angle) :
    inner ℝ (dirVec θ) (dirVec φ) = Real.Angle.cos θ * Real.Angle.cos φ +
      Real.Angle.sin θ * Real.Angle.sin φ := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp [dirVec]
  ring

lemma cos_dir_sub (θ φ : Real.Angle) :
    Real.Angle.cos θ * Real.Angle.cos φ + Real.Angle.sin θ * Real.Angle.sin φ =
      Real.Angle.cos (θ - φ) := by
  induction θ using Real.Angle.induction_on with
  | h θ =>
    induction φ using Real.Angle.induction_on with
    | h φ =>
      simp only [Real.Angle.cos_coe, Real.Angle.sin_coe]
      exact (Real.cos_sub θ φ).symm

lemma angle_dirVec (θ φ : Real.Angle) :
    angle (dirVec θ) (dirVec φ) = Real.arccos (Real.Angle.cos (θ - φ)) := by
  rw [InnerProductGeometry.angle, norm_dirVec, norm_dirVec, inner_dirVec, cos_dir_sub]
  simp

theorem angle_ring {N : ℕ} (hN : 0 < N) (i j : Fin N) {ρ : ℝ} (hρ : 0 < ρ) :
    angle (ρ • dirVec (ringDir N i)) (ρ • dirVec (ringDir N j)) =
      2 * π * (cycleSteps N i j : ℝ) / N := by
  have hρ0 : ρ ≠ 0 := hρ.ne'
  rw [angle_smul_smul hρ0, angle_dirVec]
  have hsym : Real.Angle.cos (ringDir N i - ringDir N j) =
      Real.Angle.cos (ringDir N j - ringDir N i) := by
    rw [← Real.Angle.cos_neg, neg_sub]
  have hsub : ringDir N j - ringDir N i =
      ↑(((j.val : ℝ) - (i.val : ℝ)) * (2 * π / N)) := by
    unfold ringDir
    rw [← Real.Angle.coe_sub]
    congr 1
    ring
  rw [hsym, hsub, Real.Angle.cos_coe, cos_cycle hN i j]
  exact Real.arccos_cos (cycleAngle_bounds hN i j).1 (cycleAngle_bounds hN i j).2

/-- The wedge test on the equal ring: not apart iff the shorter arc is strictly
inside the two half-widths. DYNAMICS-SPECIFICATION §3. -/
theorem ring_linked_iff {N : ℕ} (hN : 4 ≤ N) {α : ℝ} (hα0 : 0 < α) (hα : α ≤ π / 2)
    (i j : Fin N) :
    linked (ringPt α N i) (ringPt α N j) ↔
      π * (cycleSteps N i j : ℝ) / N < α := by
  have hpos : 0 < N := by omega
  unfold linked WedgesApart
  have hhalf := ringPt_halfWidth hα0 hα hpos
  rw [hhalf i, hhalf j]
  have hangle : angle (ringPt α N i).1 (ringPt α N j).1 =
      2 * π * (cycleSteps N i j : ℝ) / N := by
    simpa [ringPt] using angle_ring hpos i j (ρ := 1) (by norm_num)
  rw [hangle]
  constructor
  · intro h
    have hlt : 2 * π * (cycleSteps N i j : ℝ) / N < α + α := not_le.mp h
    calc
      π * (cycleSteps N i j : ℝ) / N = (2 * π * (cycleSteps N i j : ℝ) / N) / 2 := by ring
      _ < (α + α) / 2 := div_lt_div_of_pos_right hlt (by norm_num)
      _ = α := by ring
  · intro h
    have hlt : 2 * π * (cycleSteps N i j : ℝ) / N < α + α := by
      calc
        2 * π * (cycleSteps N i j : ℝ) / N = 2 * (π * (cycleSteps N i j : ℝ) / N) := by ring
        _ < 2 * α := mul_lt_mul_of_pos_left h (by norm_num)
        _ = α + α := by ring
    exact not_le.mpr hlt

/-- C3D1. `π/N < α ≤ 2π/N` on `N ≥ 4` equal cells: distinct cells are linked
exactly at cycle distance 1, the two neighbours.
DYNAMICS-SPECIFICATION §3; `test_cone_3d_law.py` C3D1. -/
theorem c3d1_nearest_neighbour {N : ℕ} (hN : 4 ≤ N) {α : ℝ}
    (hlo : π / N < α) (hhi : α ≤ 2 * π / N) (i j : Fin N) (hne : i ≠ j) :
    linked (ringPt α N i) (ringPt α N j) ↔ cycleSteps N i j = 1 := by
  have hpos : 0 < N := by omega
  have hα0 : 0 < α := by
    have : (0 : ℝ) < π / N := by positivity
    linarith
  have hαπ : α ≤ π / 2 := by
    have hN4 : (4 : ℝ) ≤ N := by exact_mod_cast hN
    have : 2 * π / N ≤ π / 2 := by
      rw [div_le_div_iff₀ (by exact_mod_cast hpos) (by norm_num : (0 : ℝ) < 2)]
      nlinarith [Real.pi_pos]
    linarith
  rw [ring_linked_iff hN hα0 hαπ]
  have hstep0 : cycleSteps N i j ≠ 0 := by
    intro h
    exact hne ((cycleSteps_eq_zero_iff hpos i j).mp h)
  constructor
  · intro hlt
    have hge : 1 ≤ cycleSteps N i j := by
      have : cycleSteps N i j ≠ 0 := hstep0
      omega
    have hnot : ¬ 2 ≤ cycleSteps N i j := by
      intro h2
      have hcast : (2 : ℝ) ≤ cycleSteps N i j := by exact_mod_cast h2
      have hN0 : (0 : ℝ) < N := by exact_mod_cast hpos
      have hcmp : 2 * π / N ≤ π * (cycleSteps N i j : ℝ) / N := by
        rw [div_le_div_iff₀ hN0 hN0]
        calc
          (2 : ℝ) * π * N = π * 2 * N := by ring
          _ ≤ π * (cycleSteps N i j : ℝ) * N :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hcast Real.pi_nonneg) hN0.le
      linarith [hhi, hlt, hcmp]
    omega
  · intro h1
    have hcast : (cycleSteps N i j : ℝ) = 1 := by exact_mod_cast h1
    rw [hcast]
    simpa using hlo

/-- At the lower endpoint `α = π/N`, even the neighbours fail the strict overlap.
`test_cone_3d_law.py` C3D1, the `pi/24` end. -/
theorem c3d1_lower_endpoint_no_link {N : ℕ} (hN : 4 ≤ N) (i j : Fin N) (hne : i ≠ j) :
    ¬ linked (ringPt (π / N) N i) (ringPt (π / N) N j) := by
  have hpos : 0 < N := by omega
  have hα0 : 0 < π / N := by positivity
  have hαπ : π / N ≤ π / 2 := by
    have hN0 : (0 : ℝ) < N := by exact_mod_cast hpos
    have h4 : (4 : ℝ) ≤ N := by exact_mod_cast hN
    rw [div_le_div_iff₀ hN0 (by norm_num : (0 : ℝ) < 2)]
    calc
      π * 2 = 2 * π := by ring
      _ ≤ 4 * π := mul_le_mul_of_nonneg_right (by norm_num : (2 : ℝ) ≤ 4) Real.pi_nonneg
      _ ≤ N * π := mul_le_mul_of_nonneg_right h4 Real.pi_nonneg
      _ = π * N := by ring
  rw [ring_linked_iff hN hα0 hαπ]
  have hge : 1 ≤ cycleSteps N i j := by
    have h0 : cycleSteps N i j ≠ 0 := by
      intro h
      exact hne ((cycleSteps_eq_zero_iff hpos i j).mp h)
    omega
  have hcast : (1 : ℝ) ≤ cycleSteps N i j := by exact_mod_cast hge
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hpos
  have : π / N ≤ π * (cycleSteps N i j : ℝ) / N := by
    rw [div_le_div_iff₀ hN0 hN0]
    calc
      π * N = π * 1 * N := by ring
      _ ≤ π * (cycleSteps N i j : ℝ) * N :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hcast Real.pi_nonneg) hN0.le
  linarith

/-- C3D2, the geometric half: at `α = π/4 - 1/100` on 24 cells, a distinct cell
is linked exactly to the five steps on either side.
DYNAMICS-SPECIFICATION §3 is the neighbour case; this is `test_cone_3d_law.py` C3D2's
link count. The one-step lighting of cells 19–23 is a run of the kinetic Ising
network at the declared weights, not a closed identity of the geometry. -/
theorem c3d2_five_each_side (i j : Fin 24) (hne : i ≠ j) :
    linked (ringPt (π / 4 - 1 / 100) 24 i) (ringPt (π / 4 - 1 / 100) 24 j) ↔
      cycleSteps 24 i j ≤ 5 := by
  have hN : 4 ≤ (24 : ℕ) := by omega
  have hα0 : 0 < π / 4 - 1 / 100 := by
    have hπ : 3 < π := Real.pi_gt_three
    linarith
  have hαπ : π / 4 - 1 / 100 ≤ π / 2 := by
    have hπ : 0 < π := Real.pi_pos
    linarith
  rw [ring_linked_iff hN hα0 hαπ]
  have hpos : 0 < (24 : ℕ) := by omega
  have hge : 1 ≤ cycleSteps 24 i j := by
    have h0 : cycleSteps 24 i j ≠ 0 := by
      intro h
      exact hne ((cycleSteps_eq_zero_iff hpos i j).mp h)
    omega
  have hle12 : cycleSteps 24 i j ≤ 12 := by
    have h2 := cycleSteps_two_mul_le hpos i j
    omega
  constructor
  · intro hlt
    by_contra hgt
    have h6 : 6 ≤ cycleSteps 24 i j := by omega
    have hcast : (6 : ℝ) ≤ cycleSteps 24 i j := by exact_mod_cast h6
    have : π / 4 ≤ π * (cycleSteps 24 i j : ℝ) / 24 := by
      have hN0 : (0 : ℝ) < 24 := by norm_num
      rw [div_le_div_iff₀ (by norm_num : (0 : ℝ) < 4) hN0]
      nlinarith [Real.pi_pos, hcast]
    linarith
  · intro hk
    have hk' : cycleSteps 24 i j ≤ 5 := hk
    have hcast : (cycleSteps 24 i j : ℝ) ≤ 5 := by exact_mod_cast hk'
    have h5 : π * (5 : ℝ) / 24 < π / 4 - 1 / 100 := by
      have hπ : (3 : ℝ) < π := Real.pi_gt_three
      have hnum : π * 5 < (π / 4 - 1 / 100) * 24 := by
        have : (π / 4 - 1 / 100) * 24 - π * 5 = π - 24 / 100 := by ring
        linarith
      exact (div_lt_iff₀ (by norm_num : (0 : ℝ) < 24)).mpr hnum
    have hmono : π * (cycleSteps 24 i j : ℝ) / 24 ≤ π * 5 / 24 := by
      have hN0 : (0 : ℝ) < 24 := by norm_num
      rw [div_le_div_iff₀ hN0 hN0]
      nlinarith [Real.pi_pos, hcast]
    linarith

/-! ## Configuration, Markov, winding -/

/-- The configuration is the cells' places. C-035, DYNAMICS-SPECIFICATION §0. -/
def Field.configuration {n : ℕ} (s : Field n) : Fin n → Cell := s.cell

theorem configuration_determined {n : ℕ} (s : Field n) : s.configuration = s.cell := rfl

/-- A state is a cell together with an uptake rate that is not part of the configuration. -/
structure MomentState where
  cell : Cell
  rate : ℝ
  rate_nonneg : 0 ≤ rate

def MomentState.configuration (s : MomentState) : Cell := s.cell

def MomentState.step (s : MomentState) (η : ℝ) (hη : 0 ≤ η) : MomentState where
  cell := s.cell.move η s.rate hη s.rate_nonneg
  rate := s.rate
  rate_nonneg := s.rate_nonneg

/-- One outside cell, used as a witness that the next place depends on the rate. -/
def witnessCell : Cell where
  depth := 1 / 2
  lean := 1
  theta := 0
  depth_nonneg := by norm_num
  outside := by norm_num

/-- C-035, the structural half: the same configuration with two different uptake
rates has two different next configurations. The configuration process is therefore
not a function of the configuration alone. The literature lumpability statement in
the conjecture file is not this theorem.

Note 2026-11-11 (agent-written, seal, review of ConeDynamics #140; review F4). True by
construction: `MomentState` makes the rate a free field beside the cell, so two states with one
cell and two rates step apart. It needs η > 0 (the proof uses η = 1). At the specification's
default η = 0 the configuration process is constant, and so trivially a function of the
configuration. -/
theorem not_markov_on_configuration :
    ∃ s₁ s₂ : MomentState, s₁.configuration = s₂.configuration ∧
      (s₁.step 1 (by norm_num)).configuration ≠ (s₂.step 1 (by norm_num)).configuration := by
  let s₁ : MomentState := { cell := witnessCell, rate := 0, rate_nonneg := le_rfl }
  let s₂ : MomentState := { cell := witnessCell, rate := 1, rate_nonneg := by norm_num }
  refine ⟨s₁, s₂, rfl, ?_⟩
  intro h
  have hgap : (witnessCell.move 1 0 (by norm_num) le_rfl).gap =
      (witnessCell.move 1 1 (by norm_num) (by norm_num)).gap := by
    simpa [MomentState.configuration, MomentState.step, s₁, s₂] using congrArg Cell.gap h
  rw [Cell.move_gap, Cell.move_gap] at hgap
  simp only [mul_zero, neg_zero, Real.exp_zero, mul_one] at hgap
  have hg : witnessCell.gap ≠ 0 := witnessCell.gap_pos.ne'
  have hexp : Real.exp (-1) ≠ 1 := by
    intro h1
    rw [Real.exp_eq_one_iff] at h1
    norm_num at h1
  have heq : Real.exp (-1) = 1 := by
    apply mul_left_cancel₀ hg
    calc
      witnessCell.gap * Real.exp (-1) = witnessCell.gap := hgap.symm
      _ = witnessCell.gap * 1 := (mul_one _).symm
  exact hexp heq

/-- Successive azimuth changes along a path. -/
def pathWind : List Real.Angle → ℝ
  | [] => 0
  | [_] => 0
  | a :: b :: rest => (b - a).toReal + pathWind (b :: rest)

theorem pathWind_replicate (θ : Real.Angle) (n : ℕ) :
    pathWind (List.replicate n θ) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    cases n with
    | zero => simp [pathWind, List.replicate]
    | succ n =>
      rw [List.replicate_succ] at ih
      rw [List.replicate_succ, List.replicate_succ]
      simp only [pathWind, sub_self, Real.Angle.toReal_zero, zero_add]
      exact ih

/-- C-007 / C-011, the part the law actually fixes: azimuth does not change, so the
winding of the cells' own directions is zero. UNIFIED §6.9's numerical turn of the
activation field is marked [N] there and is not a theorem about place. -/
theorem azimuth_invariant (c : Cell) (η : ℝ) (hη : 0 ≤ η) (rates : List { r : ℝ // 0 ≤ r }) :
    (applyRates c η hη rates).theta = c.theta :=
  applyRates_theta c η hη rates

theorem cell_azimuth_wind_zero (c : Cell) (n : ℕ) :
    pathWind (List.replicate n c.theta) = 0 :=
  pathWind_replicate c.theta n

end

end ObeliskV1.ConeDynamics
