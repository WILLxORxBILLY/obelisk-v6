import ObeliskV6.Analysis.V1.ConeDynamics
import ObeliskV6.Analysis.V1.Cells
import ObeliskV6.Analysis.V1.CellRules
import ObeliskV6.Analysis.V1.RelDeparture
import ObeliskV6.Analysis.V1.RelDepartureRecovery
import ObeliskV6.Analysis.V1.WeekFacts
import ObeliskV6.Analysis.V1.NeverRaisesInstances

/-! **Carried into v6** from obelisk v1 (GitHub `obelisk-theory`), `theory/proofs/lean/Obelisk/LevelMotionFacts.lean` at main `3a067ad6` (contained in obelisk-theory main `6eb1683`); Lean 4.34. Namespace `Obelisk` is renamed `ObeliskV1`; imports point here. Proofs unchanged except local fixes for Lean 4.36 and the Physlib Mathlib. Quotations of the owner inside comments are replaced by a marker; the words stay in the source repository. v1 has its own geometry; nothing here is stated on the primitives of `Obelisk/Primitives.lean`. Record labels (W-, TC-, R-, S-) are v1's. -/


/-!
# What the level motion does, measured against Obelisk's objects

**Note 2026-11-11 (agent-written, seal, MUST-DO item 17, tracker #132).** Will, 2026-11-10: [the owner's words; kept in the source repository] (W-090; `theory/changes/TC-035-a-cell-is-a-fixed-place.md`). It withdraws
his answers of 2026-10-22 that a cell's direction and height may change between moments and that a
turned cell is the same cell (W-024 to W-026); W-093 confirms it. Its subject is the level motion of
`ConeDynamics` (`Cell.move`, `applyRates`), which moves cells, and what that motion does to depth,
departure, separation and the drawn regions. So these results describe cells that move, a basis
W-090 withdrew. They stand as mathematics under that assumption, not as theory; whether any of them
can be re-read as a change in what fixed places carry is not decided here (see `FixedCells`). This
note changes no statement, definition or proof.

**Note, 2026-11-10 (agent-written; Claude Code session 62d1a55c; TC-036, W-091).** The angle test
from A (the pairing measured from A, `Interior.pair` on `Interior.fromA`; "opposes", `Interior.Opp`;
the dual interior, `Interior.exprInterior` and `Interior.dual`; and what is built on them) left the
theory on 2026-11-10. Will: [the owner's words; kept in the source repository] (W-091; `theory/changes/TC-036-angle-test-from-a-out.md`). The results in this file stand
as mathematics and as history, not as theory; this note changes no statement, definition or proof.

*Rest on the angle test:* 10 of its 84 declarations: `iotaE_toPlace`, `iotaE_move_le`,
`iotaE_move_lt` (the interior share), `point_not_mem_Cdir_move`, and the sector results
`move_not_mem_Sec`, `move_not_mem_drawn_sector`, `point_not_mem_drawn_sector_move`,
`Sec_slide_subset`, `sector_slide_never_raises`, `sector_pull_raises_on_places`;
`point_not_mem_drawn_shadow_move` uses `Cdir` in its proof only. *Do not rest on it:* the other 73:
depth, lean, departure and separation under the motion (T1, T2), `LevelBelow`, `distA` and `tilt`
under the motion, `exitRate`, `exitThreshold`, `relDep_le`, `relDep_lt`, and the tent, shadow and
sweep results.

The sector drawing `CellRules.Sec` is built on `Interior.Cdir`, which is defined by the pairing's
sign, so every result about `Sec` rests on the angle test even where its statement does not name the
pairing.

Measures along lines from A used here (`distA`, `tanTilt`, `halfWidth`, `relDep`) are kept as
quantities only: no meaning and no constraint is attached to them (Will, 2026-11-10, ledger
`dec-20261110-measures-from-a-kept-no-meaning`).

Where text below calls any of this ruled, approved, adopted, core or theory, it records the status
before 2026-11-10.

fold-in 2026-11-10 (no tracker issue; lead session 346801cb). Revised after the independent
review `research/proposals/standing-2026-11-10/readers/R5-review-new-lean.md` (M6, M7, N4–N6).

**What is Obelisk's and what is not.** The moving object is `ConeDynamics.Cell`, a private
structure of the untracked `ConeDynamics.lean` (the DYNAMICS-SPECIFICATION encoding, depth `≥ 0`,
height possibly below 0). It is **not** one of Obelisk's objects. What this module measures it
against is Obelisk's: `Point`, `slab`, `cone`, `Place`, `toPoint`, `halfWidth`, `iotaE`, `distA`,
`Cdir`, `Sec`, `drawn`, `gapOf`, `shadowOf`, `sweep`, `unionRule`. The definitions `LevelBelow`,
`tilt`, `exitRate` and `exitThreshold` are ADDED here (the prover's encodings). Nothing here adopts
the motion law (W-050 keeps it a hypothesis under test).

`Cell.move` multiplies the departure `d = ρ - D` by `exp(-η r)` while holding `σ² = ρ² - D²` and
the azimuth (`D` = depth below A = `1 - height`, `ρ` = distance from the axis).

* T1 (`depth_le_move`, `depth_lt_move`, `move_depth_eq`): depth never falls and strictly rises
  when `η r > 0`; height `1 - D` falls. Closed form `D' = (σ² - d'²)/(2d')`.
* T2 (`applyRates_exit_iff`, `applyRates_leaves_slab`, `applyRates_depth_le_one_iff`): after a run
  of moments with total rate `S`, depth exceeds 1 (height below 0) **iff**
  `S > log(d / (√(σ²+1) - 1)) / η` (`exitThreshold`). `exitRate` is a cruder sufficient bound.
  These need `η > 0`; the candidate law's coded default `η = 0` never moves a cell, and then the
  statements are void. The rates are an arbitrary finite list of nonnegative reals: nothing here
  shows the law's coded rates `π u` reach or stay below the threshold. [the owner's words; kept in the source repository] is a
  property of this candidate move (the coded depth has no clamp), not of Obelisk.
* T3 (`lean_le_move`, `lean_lt_move`): distance from the axis never falls, strictly rises.
* T4 (`distA_le_move`, `distA_lt_move`): distance from A never falls, strictly rises.
* T5 (`tilt_move_le`, `tilt_move_lt`, `cos_halfWidth_mul_tilt`): `tilt = ρ/D`, the tangent of the
  tilt from A, never rises, strictly falls; it is `1 / cos(halfWidth)`.
* T6a (`iotaE_move_le`, `iotaE_move_lt`): for a lone place in the slab before and after, the
  singleton interior share never rises and strictly falls.
* T6b (`move_not_mem_drawn_sector`, `point_not_mem_drawn_sector_move`,
  `point_not_mem_drawn_shadow_move`): **for a lone place**: under the sector rule neither the old
  nor the new place's drawing contains the other; under the tent rule the new place's tent does
  not contain the old place. With other places present nothing is shown by these.
* E3 (`tent_move_never_raises_example`, `tent_move_raises_beside_neighbour`,
  `tent_move_raises_witness`): with company the tent's verdict depends on the cell. A concrete cell
  high near A whose level move never raises the tent (or sweep) drawn volume beside any finite set
  of other places (one cell, one moment; weaker than the E2 slide theorems); and every cell strictly
  below A at distance `≥ 1` from the axis whose move stays in the slab has a neighbour that is a
  cell of the theory (a `Place` outside the cone, below A, at the cell's height and direction,
  distinct from both points) beside which the move strictly raises the tent drawn volume.
* T7 (`gap_replace_le`) and E2 (`slide_mem_pullTargets`, `shadow_slide_never_raises`,
  `sweep_slide_never_raises`, `sector_slide_never_raises`, `sector_pull_raises_on_places`):
  **a different move, not the level motion.** Shrinking departure at fixed height and direction
  (a horizontal slide toward the cone) never raises the drawn gap for any dominance-respecting
  rule (`DomResp` is proved in the library for `Cdir`, the hull and the shadow only), and never
  raises the drawn volume for the tent, the sweep and the sector. The library's sector
  counterexample (`Sec_pull_raises`) is a pull that changes height; restated on places it is
  `sector_pull_raises_on_places`. These do not decide the sign of any change under `Cell.move`.
-/

namespace ObeliskV1.LevelMotionFacts

open Real ObeliskV1 ObeliskV1.Interior ObeliskV1.ConeDynamics InnerProductGeometry MeasureTheory

noncomputable section

/-! ## General facts about a cell -/

/-- `D = (σ² - d²) / (2d)`. -/
theorem depth_eq (c : Cell) :
    c.depth = (c.separationSq - c.departure ^ 2) / (2 * c.departure) := by
  have hd := c.departure_pos
  rw [eq_div_iff (by positivity), c.separationSq_departure]
  ring

/-- `ρ = (σ² + d²) / (2d)`. -/
theorem lean_eq (c : Cell) :
    c.lean = (c.separationSq + c.departure ^ 2) / (2 * c.departure) := by
  have hd := c.departure_pos
  rw [eq_div_iff (by positivity), c.separationSq_departure]
  unfold Cell.departure
  ring

/-- `d² ≤ σ²`. -/
lemma departure_sq_le (c : Cell) : c.departure ^ 2 ≤ c.separationSq := by
  rw [c.separationSq_departure]
  nlinarith [c.departure_pos, c.depth_nonneg]

lemma separationSq_pos (c : Cell) : 0 < c.separationSq := by
  rw [← c.separation_sq]; exact pow_pos c.separation_pos 2

/-- ADDED: two cells on one level `σ²`, the second with no larger departure. -/
structure LevelBelow (c c' : Cell) : Prop where
  sep : c'.separationSq = c.separationSq
  dep : c'.departure ≤ c.departure

theorem LevelBelow.depth_le {c c' : Cell} (h : LevelBelow c c') : c.depth ≤ c'.depth := by
  rw [depth_eq c, depth_eq c', h.sep]
  have hd := c.departure_pos
  have hd' := c'.departure_pos
  have hs := (separationSq_pos c).le
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [mul_nonneg hs (sub_nonneg.2 h.dep),
    mul_nonneg (mul_nonneg hd.le hd'.le) (sub_nonneg.2 h.dep)]

theorem LevelBelow.depth_lt {c c' : Cell} (h : LevelBelow c c')
    (hlt : c'.departure < c.departure) : c.depth < c'.depth := by
  rw [depth_eq c, depth_eq c', h.sep]
  have hd := c.departure_pos
  have hd' := c'.departure_pos
  have hs := (separationSq_pos c).le
  rw [div_lt_div_iff₀ (by positivity) (by positivity)]
  nlinarith [mul_nonneg hs (sub_nonneg.2 h.dep),
    mul_pos (mul_pos hd hd') (sub_pos.2 hlt)]

theorem LevelBelow.lean_le {c c' : Cell} (h : LevelBelow c c') : c.lean ≤ c'.lean := by
  rw [lean_eq c, lean_eq c', h.sep]
  have hd := c.departure_pos
  have hd' := c'.departure_pos
  have hs := departure_sq_le c
  have hdd : c.departure * c'.departure ≤ c.separationSq := by nlinarith [h.dep]
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [mul_nonneg (sub_nonneg.2 h.dep) (sub_nonneg.2 hdd)]

theorem LevelBelow.lean_lt {c c' : Cell} (h : LevelBelow c c')
    (hlt : c'.departure < c.departure) : c.lean < c'.lean := by
  rw [lean_eq c, lean_eq c', h.sep]
  have hd := c.departure_pos
  have hd' := c'.departure_pos
  have hs := departure_sq_le c
  have hdd : c.departure * c'.departure < c.separationSq := by nlinarith [hlt]
  rw [div_lt_div_iff₀ (by positivity) (by positivity)]
  nlinarith [mul_pos (sub_pos.2 hlt) (sub_pos.2 hdd)]

lemma point_snd (c : Cell) : 1 - c.point.2 = c.depth := by simp [Cell.point]

lemma distA_point_sq (c : Cell) :
    ‖c.point.1‖ ^ 2 + (1 - c.point.2) ^ 2 = c.lean ^ 2 + c.depth ^ 2 := by
  rw [c.point_norm, point_snd]

theorem LevelBelow.distA_le {c c' : Cell} (h : LevelBelow c c') :
    distA c.point ≤ distA c'.point := by
  rw [distA_le_distA_iff, distA_point_sq, distA_point_sq]
  have h1 := h.lean_le
  have h2 := h.depth_le
  nlinarith [c.lean_pos, c.depth_nonneg]

theorem LevelBelow.distA_lt {c c' : Cell} (h : LevelBelow c c')
    (hlt : c'.departure < c.departure) : distA c.point < distA c'.point := by
  unfold distA
  apply Real.sqrt_lt_sqrt (by positivity)
  rw [distA_point_sq, distA_point_sq]
  have h1 := h.lean_lt hlt
  have h2 := h.depth_le
  nlinarith [c.lean_pos, c.depth_nonneg]

/-- The key cross inequality: `d' D ≤ d D'`. -/
lemma LevelBelow.cross_le {c c' : Cell} (h : LevelBelow c c') :
    c'.departure * c.depth ≤ c.departure * c'.depth := by
  have := h.depth_le
  nlinarith [mul_le_mul_of_nonneg_right h.dep c.depth_nonneg,
    mul_le_mul_of_nonneg_left this c.departure_pos.le]

lemma LevelBelow.cross_lt {c c' : Cell} (h : LevelBelow c c')
    (hlt : c'.departure < c.departure) (hD : 0 < c.depth) :
    c'.departure * c.depth < c.departure * c'.depth := by
  have := h.depth_le
  nlinarith [mul_lt_mul_of_pos_right hlt hD,
    mul_le_mul_of_nonneg_left this c.departure_pos.le]

/-- ADDED: the tangent of the tilt from A, `ρ / D` (named `tilt` for short). -/
def tilt (c : Cell) : ℝ := c.lean / c.depth

theorem LevelBelow.tilt_le {c c' : Cell} (h : LevelBelow c c') (hD : 0 < c.depth) :
    tilt c' ≤ tilt c := by
  have hD' : 0 < c'.depth := lt_of_lt_of_le hD h.depth_le
  unfold tilt
  rw [div_le_div_iff₀ hD' hD]
  have hx := h.cross_le
  have e1 : c'.lean = c'.depth + c'.departure := by unfold Cell.departure; ring
  have e2 : c.lean = c.depth + c.departure := by unfold Cell.departure; ring
  rw [e1, e2]; nlinarith

theorem LevelBelow.tilt_lt {c c' : Cell} (h : LevelBelow c c') (hD : 0 < c.depth)
    (hlt : c'.departure < c.departure) : tilt c' < tilt c := by
  have hD' : 0 < c'.depth := lt_of_lt_of_le hD h.depth_le
  unfold tilt
  rw [div_lt_div_iff₀ hD' hD]
  have hx := h.cross_lt hlt hD
  have e1 : c'.lean = c'.depth + c'.departure := by unfold Cell.departure; ring
  have e2 : c.lean = c.depth + c.departure := by unfold Cell.departure; ring
  rw [e1, e2]; nlinarith

/-- `tan(tilt) = 1 / cos(halfWidth)`: the tilt and the half-width move together. -/
theorem cos_halfWidth_mul_tilt (c : Cell) (hD : 0 < c.depth) :
    Real.cos (halfWidth c.point) * tilt c = 1 := by
  rw [c.halfWidth_eq_arccos, Real.cos_arccos
    (by linarith [div_nonneg c.depth_nonneg c.lean_pos.le])
    ((div_le_one c.lean_pos).2 (le_of_lt c.outside))]
  unfold tilt
  field_simp [hD.ne', c.lean_pos.ne']

/-- On a cell in the slab, `tilt` is `Cells.tanTilt` of its `Place`. -/
theorem tanTilt_toPlace (c : Cell) (hT : c.depth ≤ 1) (hB : 0 < c.depth) :
    Cells.tanTilt (c.toPlace hT hB) = tilt c := by
  simp [Cells.tanTilt, Cell.toPlace, tilt]

/-! ## The move is a step down one level -/

theorem move_departure (c : Cell) {η r : ℝ} (hη : 0 ≤ η) (hr : 0 ≤ r) :
    (c.move η r hη hr).departure = c.departure * Real.exp (-(η * r)) := by
  rw [← (c.move η r hη hr).gap_mul_sqrt_two, Cell.move_gap, ← c.gap_mul_sqrt_two]
  ring

theorem move_separationSq (c : Cell) {η r : ℝ} (hη : 0 ≤ η) (hr : 0 ≤ r) :
    (c.move η r hη hr).separationSq = c.separationSq := by
  rw [← Cell.separation_sq, ← Cell.separation_sq, c.move_separation hη hr]

theorem levelBelow_move (c : Cell) {η r : ℝ} (hη : 0 ≤ η) (hr : 0 ≤ r) :
    LevelBelow c (c.move η r hη hr) where
  sep := move_separationSq c hη hr
  dep := by
    rw [move_departure]
    exact mul_le_of_le_one_right c.departure_pos.le (exp_neg_mul_le_one hη hr)

lemma move_departure_lt (c : Cell) {η r : ℝ} (hη : 0 ≤ η) (hr : 0 ≤ r) (hpos : 0 < η * r) :
    (c.move η r hη hr).departure < c.departure := by
  rw [move_departure]
  have : Real.exp (-(η * r)) < 1 := by
    rw [← Real.exp_zero]; exact Real.exp_lt_exp.2 (by linarith)
  nlinarith [c.departure_pos]

/-- **T1, closed form.** `D' = (σ² - d'²) / (2d')` with `d' = d · exp(-η r)`. -/
theorem move_depth_eq (c : Cell) {η r : ℝ} (hη : 0 ≤ η) (hr : 0 ≤ r) :
    (c.move η r hη hr).depth =
      (c.separationSq - (c.departure * Real.exp (-(η * r))) ^ 2) /
        (2 * (c.departure * Real.exp (-(η * r)))) := by
  rw [depth_eq, move_separationSq, move_departure]

/-- **T1.** Depth never falls (height never rises). -/
theorem depth_le_move (c : Cell) {η r : ℝ} (hη : 0 ≤ η) (hr : 0 ≤ r) :
    c.depth ≤ (c.move η r hη hr).depth := (levelBelow_move c hη hr).depth_le

/-- **T1, strict.** With `η r > 0` depth strictly rises (height strictly falls). -/
theorem depth_lt_move (c : Cell) {η r : ℝ} (hη : 0 ≤ η) (hr : 0 ≤ r) (hpos : 0 < η * r) :
    c.depth < (c.move η r hη hr).depth :=
  (levelBelow_move c hη hr).depth_lt (move_departure_lt c hη hr hpos)

/-- **T3.** Distance from the axis never falls. -/
theorem lean_le_move (c : Cell) {η r : ℝ} (hη : 0 ≤ η) (hr : 0 ≤ r) :
    c.lean ≤ (c.move η r hη hr).lean := (levelBelow_move c hη hr).lean_le

theorem lean_lt_move (c : Cell) {η r : ℝ} (hη : 0 ≤ η) (hr : 0 ≤ r) (hpos : 0 < η * r) :
    c.lean < (c.move η r hη hr).lean :=
  (levelBelow_move c hη hr).lean_lt (move_departure_lt c hη hr hpos)

/-- **T4.** Distance from A never falls. -/
theorem distA_le_move (c : Cell) {η r : ℝ} (hη : 0 ≤ η) (hr : 0 ≤ r) :
    distA c.point ≤ distA (c.move η r hη hr).point := (levelBelow_move c hη hr).distA_le

/-- **T4, strict.** With `η r > 0` the cell moves strictly farther from A. -/
theorem distA_lt_move (c : Cell) {η r : ℝ} (hη : 0 ≤ η) (hr : 0 ≤ r) (hpos : 0 < η * r) :
    distA c.point < distA (c.move η r hη hr).point :=
  (levelBelow_move c hη hr).distA_lt (move_departure_lt c hη hr hpos)

/-- **T5.** `tan(tilt) = ρ/D` never rises. -/
theorem tilt_move_le (c : Cell) {η r : ℝ} (hη : 0 ≤ η) (hr : 0 ≤ r) (hD : 0 < c.depth) :
    tilt (c.move η r hη hr) ≤ tilt c := (levelBelow_move c hη hr).tilt_le hD

theorem tilt_move_lt (c : Cell) {η r : ℝ} (hη : 0 ≤ η) (hr : 0 ≤ r) (hD : 0 < c.depth)
    (hpos : 0 < η * r) : tilt (c.move η r hη hr) < tilt c :=
  (levelBelow_move c hη hr).tilt_lt hD (move_departure_lt c hη hr hpos)

/-! ## T2: a run of moments leaves the slab -/

theorem applyRates_separationSq (c : Cell) (η : ℝ) (hη : 0 ≤ η)
    (rates : List { r : ℝ // 0 ≤ r }) :
    (applyRates c η hη rates).separationSq = c.separationSq := by
  induction rates generalizing c with
  | nil => rfl
  | cons r rs ih =>
    obtain ⟨r, hr⟩ := r
    simp only [applyRates]
    rw [ih, move_separationSq]

theorem applyRates_departure (c : Cell) (η : ℝ) (hη : 0 ≤ η)
    (rates : List { r : ℝ // 0 ≤ r }) :
    (applyRates c η hη rates).departure =
      c.departure * Real.exp (-(η * (rates.map Subtype.val).sum)) := by
  rw [← (applyRates c η hη rates).gap_mul_sqrt_two, applyRates_gap, ← c.gap_mul_sqrt_two]
  ring

/-- **T2, exact condition.** After the run, depth is at most 1 (the cell is still at or above
the slab's floor) iff `σ² ≤ dₙ (dₙ + 2)`, where `dₙ = d · exp(-η Σ r)`. -/
theorem applyRates_depth_le_one_iff (c : Cell) (η : ℝ) (hη : 0 ≤ η)
    (rates : List { r : ℝ // 0 ≤ r }) :
    (applyRates c η hη rates).depth ≤ 1 ↔
      c.separationSq ≤
        (c.departure * Real.exp (-(η * (rates.map Subtype.val).sum))) *
          (c.departure * Real.exp (-(η * (rates.map Subtype.val).sum)) + 2) := by
  set c' := applyRates c η hη rates
  have hd := c'.departure_pos
  rw [depth_eq c', applyRates_separationSq, ← applyRates_departure c η hη rates,
    div_le_one (by positivity)]
  constructor <;> intro h <;> nlinarith

/-- ADDED: a sufficient (not sharp) total rate, `max 0 (log (d / t) / η)` with
`t = min 1 (σ²/4)`. For `η = 0` Lean's `x / 0 = 0` makes it 0, which is why the theorems using it
assume `0 < η`. The sharp value is `exitThreshold`. -/
def exitRate (c : Cell) (η : ℝ) : ℝ :=
  max 0 (Real.log (c.departure / min 1 (c.separationSq / 4)) / η)

/-- **T2.** For `η > 0`, every run of moments whose rates sum to at least `exitRate c η`
leaves the cell deeper than 1, i.e. at negative height. -/
theorem applyRates_leaves_slab (c : Cell) {η : ℝ} (hη : 0 < η)
    (rates : List { r : ℝ // 0 ≤ r }) (hR : exitRate c η ≤ (rates.map Subtype.val).sum) :
    1 < (applyRates c η hη.le rates).depth := by
  set S := (rates.map Subtype.val).sum
  set t := min 1 (c.separationSq / 4) with ht
  have hs := separationSq_pos c
  have hd := c.departure_pos
  have ht0 : 0 < t := lt_min one_pos (by positivity)
  have ht1 : t ≤ 1 := min_le_left _ _
  have hts : t ≤ c.separationSq / 4 := min_le_right _ _
  have hlog : Real.log (c.departure / t) ≤ η * S := by
    have h1 : Real.log (c.departure / t) / η ≤ S := (le_max_right _ _).trans hR
    have := (div_le_iff₀ hη).1 h1
    linarith
  have hexp : Real.exp (-(η * S)) ≤ t / c.departure := by
    calc Real.exp (-(η * S)) ≤ Real.exp (-Real.log (c.departure / t)) :=
          Real.exp_le_exp.2 (by linarith)
      _ = t / c.departure := by
          rw [Real.exp_neg, Real.exp_log (by positivity), inv_div]
  set dn := c.departure * Real.exp (-(η * S))
  have hdn0 : 0 < dn := mul_pos hd (Real.exp_pos _)
  have hdnt : dn ≤ t := by
    calc dn ≤ c.departure * (t / c.departure) := mul_le_mul_of_nonneg_left hexp hd.le
      _ = t := by field_simp
  have hlt : dn * (dn + 2) < c.separationSq := by nlinarith
  by_contra hle
  replace hle := not_lt.1 hle
  have := (applyRates_depth_le_one_iff c η hη.le rates).1 hle
  linarith

/-- **T2, consequence.** Past the exit rate the cell's point is not in the slab. -/
theorem applyRates_point_not_mem_slab (c : Cell) {η : ℝ} (hη : 0 < η)
    (rates : List { r : ℝ // 0 ≤ r }) (hR : exitRate c η ≤ (rates.map Subtype.val).sum) :
    (applyRates c η hη.le rates).point ∉ slab := by
  have h := applyRates_leaves_slab c hη rates hR
  intro hm
  have h0 : 0 ≤ (applyRates c η hη.le rates).point.2 := hm.1
  have := point_snd (applyRates c η hη.le rates)
  linarith

/-- **T2, consequence.** Past the exit rate the cell's point is the point of no `Place`. -/
theorem applyRates_not_place (c : Cell) {η : ℝ} (hη : 0 < η)
    (rates : List { r : ℝ // 0 ≤ r }) (hR : exitRate c η ≤ (rates.map Subtype.val).sum)
    (p : Place) : toPoint p ≠ (applyRates c η hη.le rates).point := by
  intro h
  apply applyRates_point_not_mem_slab c hη rates hR
  rw [← h]
  exact ⟨p.height_mem.1, p.height_mem.2⟩

/-! ## T6a: the singleton interior share, while in the slab -/

lemma toPlace_departure (c : Cell) (hT : c.depth ≤ 1) (hB : 0 < c.depth) :
    (c.toPlace hT hB).departure = c.departure := by
  simp [Place.departure, Cell.toPlace, coneRadius, Cell.departure]

lemma iotaE_toPlace (c : Cell) (hT : c.depth ≤ 1) (hB : 0 < c.depth) :
    iotaE {toPoint (c.toPlace hT hB)} = F (c.departure / c.depth) := by
  have hp := c.toPlace_outside hT hB
  have hh : (c.toPlace hT hB).height < 1 := by simp [Cell.toPlace]; linarith
  have hd : 0 ≤ (c.toPlace hT hB).departure := by
    rw [toPlace_departure]; exact c.departure_pos.le
  rw [interior_share_relDep _ hp hh hd, toPlace_departure]
  congr 1
  simp [Cell.toPlace]

lemma relDep_le {c c' : Cell} (h : LevelBelow c c') (hB : 0 < c.depth) :
    c'.departure / c'.depth ≤ c.departure / c.depth := by
  have hB' : 0 < c'.depth := lt_of_lt_of_le hB h.depth_le
  rw [div_le_div_iff₀ hB' hB]; linarith [h.cross_le]

lemma relDep_lt {c c' : Cell} (h : LevelBelow c c') (hB : 0 < c.depth)
    (hlt : c'.departure < c.departure) :
    c'.departure / c'.depth < c.departure / c.depth := by
  have hB' : 0 < c'.depth := lt_of_lt_of_le hB h.depth_le
  rw [div_lt_div_iff₀ hB' hB]; linarith [h.cross_lt hlt hB]

/-- **T6a.** While the cell is in the slab before and after, its singleton interior share
never rises. -/
theorem iotaE_move_le (c : Cell) {η r : ℝ} (hη : 0 ≤ η) (hr : 0 ≤ r)
    (hT : c.depth ≤ 1) (hB : 0 < c.depth)
    (hT' : (c.move η r hη hr).depth ≤ 1) (hB' : 0 < (c.move η r hη hr).depth) :
    iotaE {toPoint ((c.move η r hη hr).toPlace hT' hB')} ≤
      iotaE {toPoint (c.toPlace hT hB)} := by
  rw [iotaE_toPlace, iotaE_toPlace]
  have h := levelBelow_move c hη hr
  exact strictMonoOn_F.monotoneOn
    (Set.mem_Ici.2 (div_nonneg (Cell.departure_pos _).le hB'.le))
    (Set.mem_Ici.2 (div_nonneg c.departure_pos.le hB.le)) (relDep_le h hB)

/-- **T6a, strict.** With `η r > 0` it strictly falls. -/
theorem iotaE_move_lt (c : Cell) {η r : ℝ} (hη : 0 ≤ η) (hr : 0 ≤ r) (hpos : 0 < η * r)
    (hT : c.depth ≤ 1) (hB : 0 < c.depth)
    (hT' : (c.move η r hη hr).depth ≤ 1) (hB' : 0 < (c.move η r hη hr).depth) :
    iotaE {toPoint ((c.move η r hη hr).toPlace hT' hB')} <
      iotaE {toPoint (c.toPlace hT hB)} := by
  rw [iotaE_toPlace, iotaE_toPlace]
  have h := levelBelow_move c hη hr
  exact strictMonoOn_F
    (Set.mem_Ici.2 (div_nonneg (Cell.departure_pos _).le hB'.le))
    (Set.mem_Ici.2 (div_nonneg c.departure_pos.le hB.le))
    (relDep_lt h hB (move_departure_lt c hη hr hpos))

/-! ## T6b: for a lone place, the enclosure lemma cannot order the drawn gaps of this move

These are statements about singleton configurations. `p ∉ drawn Dr {q}` does not give
`p ∉ drawn Dr (insert q X)`: other places may cover `p`. -/

lemma point_not_mem_cone (c : Cell) : c.point ∉ cone := by
  intro h
  have h3 := h.2.2
  rw [c.point_norm, point_snd] at h3
  linarith [c.outside]

lemma point_mem_slab (c : Cell) (hT : c.depth ≤ 1) : c.point ∈ slab := by
  refine ⟨?_, ?_⟩ <;> simp [Cell.point] <;> linarith [c.depth_nonneg]

/-- The new place is not in the old place's sector (it is farther from A). -/
theorem move_not_mem_Sec (c : Cell) {η r : ℝ} (hη : 0 ≤ η) (hr : 0 ≤ r) (hpos : 0 < η * r) :
    (c.move η r hη hr).point ∉ Sec c.point := by
  intro h
  have := h.2.2
  linarith [distA_lt_move c hη hr hpos]

/-- **T6b (sector, one way).** The sector drawn around the old place does not contain the new
one. -/
theorem move_not_mem_drawn_sector (c : Cell) {η r : ℝ} (hη : 0 ≤ η) (hr : 0 ≤ r)
    (hpos : 0 < η * r) (hT : c.depth ≤ 1) :
    (c.move η r hη hr).point ∉ drawn sectorCl {c.point} := by
  rw [drawn_sector_eq (Set.singleton_subset_iff.2 (point_mem_slab c hT)),
    Set.biUnion_singleton]
  rintro (h | h)
  · exact point_not_mem_cone _ h
  · exact move_not_mem_Sec c hη hr hpos h

/-- The old place's direction from A is not among the directions spanned by the cone and the
new place: its tilt is larger. -/
theorem point_not_mem_Cdir_move (c : Cell) {η r : ℝ} (hη : 0 ≤ η) (hr : 0 ≤ r)
    (hpos : 0 < η * r) (hB : 0 < c.depth) :
    c.point ∉ Cdir {(c.move η r hη hr).point} := by
  set c' := c.move η r hη hr
  have hL := levelBelow_move c hη hr
  have hx := hL.cross_lt (move_departure_lt c hη hr hpos) hB
  have hθ : c'.theta = c.theta := c.move_theta hη hr
  have hu : ‖(dirVec c.theta)‖ = 1 := norm_dirVec _
  have huu : inner ℝ (dirVec c.theta) (dirVec c.theta) = 1 := by rw [real_inner_self_eq_norm_sq, hu]; norm_num
  let rr : Point := ((-c'.depth) • (dirVec c.theta), 1 - c'.lean)
  have hpair : ∀ x : Point, pair (fromA rr) (fromA x) =
      -c'.depth * inner ℝ (dirVec c.theta) x.1 + c'.lean * (1 - x.2) := by
    intro x
    simp only [pair, fromA, rr, real_inner_smul_left]
    ring
  intro hmem
  have hacc : ∀ x ∈ cone ∪ {c'.point}, 0 ≤ pair (fromA rr) (fromA x) := by
    rintro x (hx | hx)
    · rw [hpair]
      obtain ⟨_, h1, h2⟩ := hx
      have hi : inner ℝ (dirVec c.theta) x.1 ≤ ‖x.1‖ := by
        have := real_inner_le_norm (dirVec c.theta) x.1; rw [hu, one_mul] at this; exact this
      have hdl : c'.depth ≤ c'.lean := c'.outside.le
      nlinarith [c'.depth_nonneg, mul_le_mul_of_nonneg_left hi c'.depth_nonneg]
    · rw [Set.mem_singleton_iff] at hx
      subst hx
      rw [hpair, point_snd]
      simp only [Cell.point, hθ, real_inner_smul_right, huu]
      nlinarith
  have h0 := hmem rr hacc
  rw [hpair, point_snd] at h0
  simp only [Cell.point, real_inner_smul_right, huu] at h0
  have e1 : c'.lean = c'.depth + c'.departure := by unfold Cell.departure; ring
  have e2 : c.lean = c.depth + c.departure := by unfold Cell.departure; ring
  rw [e1, e2] at h0
  nlinarith

/-- **T6b (sector, other way).** The sector drawn around the new place does not contain the old
one. With `move_not_mem_drawn_sector`, neither singleton configuration encloses the other under
the sector rule. -/
theorem point_not_mem_drawn_sector_move (c : Cell) {η r : ℝ} (hη : 0 ≤ η) (hr : 0 ≤ r)
    (hpos : 0 < η * r) (hB : 0 < c.depth) (hT' : (c.move η r hη hr).depth ≤ 1) :
    c.point ∉ drawn sectorCl {(c.move η r hη hr).point} := by
  rw [drawn_sector_eq (Set.singleton_subset_iff.2 (point_mem_slab _ hT')),
    Set.biUnion_singleton]
  rintro (h | h)
  · exact point_not_mem_cone _ h
  · exact point_not_mem_Cdir_move c hη hr hpos hB h.2.1

/-- **T6b (tent).** The tent (shadow) drawn around the new place does not contain the old one. -/
theorem point_not_mem_drawn_shadow_move (c : Cell) {η r : ℝ} (hη : 0 ≤ η) (hr : 0 ≤ r)
    (hpos : 0 < η * r) (hB : 0 < c.depth) :
    c.point ∉ drawn shadowCl {(c.move η r hη hr).point} := by
  rw [drawn_shadow_eq, Set.biUnion_singleton]
  rintro (h | h)
  · exact point_not_mem_cone _ h
  · exact point_not_mem_Cdir_move c hη hr hpos hB (shadowOf_subset_Cdir _ h)

/-! ## T7: shrinking departure at fixed height and direction, on Obelisk's own places -/

lemma rayDom_refl (x : Point) : RayDom x x := ⟨rfl, 1, le_rfl, (one_smul ℝ x.1).symm⟩

/-- Same height, same direction, no larger departure: the nearer place is ray-dominated by the
farther one. -/
theorem rayDom_of_departure_le {p q : Place} (hh : q.height = p.height)
    (hd : q.direction = p.direction) (hq : q.Outside) (hdep : q.departure ≤ p.departure) :
    RayDom (toPoint q) (toPoint p) := by
  apply rayDom_toPoint hh hd (axisDist_pos_of_outside q hq)
  unfold Place.departure at hdep
  rw [hh] at hdep
  linarith

/-- **T7. Not the level motion.** This is a horizontal slide (height and direction held), a
different move from `Cell.move`, and it does not decide the sign of any gap change under the level
motion. For any dominance-respecting drawing rule (in the library: `Cdir`, hull, shadow), replacing one place `p` of a slab
configuration by a place `q` at the same height and direction with no larger departure never
raises the drawn gap (given the original drawn volume is finite). -/
theorem gap_replace_le (Dr : ClosureOperator (Set Point)) (hD : DomResp Dr)
    {X : Set Point} (hX : X ⊆ slab) {p q : Place} (hh : q.height = p.height)
    (hd : q.direction = p.direction) (hq : q.Outside) (hdep : q.departure ≤ p.departure)
    (hfin : volume (drawn Dr (insert (toPoint p) X)) ≠ ⊤) :
    gapOf Dr (insert (toPoint q) X) ≤ gapOf Dr (insert (toPoint p) X) := by
  apply gap_le_of_encloses Dr _ hfin
  apply encloses_of_dominated Dr hD
  · rintro x (rfl | hx)
    · exact ⟨q.height_mem.1, q.height_mem.2⟩
    · exact hX hx
  · rintro x (rfl | hx)
    · exact ⟨toPoint p, Set.mem_insert _ _, rayDom_of_departure_le hh hd hq hdep⟩
    · exact ⟨x, Set.mem_insert_of_mem _ hx, rayDom_refl x⟩

/-- T7 for the hull rule. -/
theorem hull_gap_replace_le {X : Set Point} (hX : X ⊆ slab) {p q : Place}
    (hh : q.height = p.height) (hd : q.direction = p.direction) (hq : q.Outside)
    (hdep : q.departure ≤ p.departure)
    (hfin : volume (drawn (convexHull ℝ) (insert (toPoint p) X)) ≠ ⊤) :
    gapOf (convexHull ℝ) (insert (toPoint q) X) ≤ gapOf (convexHull ℝ) (insert (toPoint p) X) :=
  gap_replace_le _ hull_domResp hX hh hd hq hdep hfin

/-- T7 for the shadow (tent) rule. -/
theorem shadow_gap_replace_le {X : Set Point} (hX : X ⊆ slab) {p q : Place}
    (hh : q.height = p.height) (hd : q.direction = p.direction) (hq : q.Outside)
    (hdep : q.departure ≤ p.departure)
    (hfin : volume (drawn shadowCl (insert (toPoint p) X)) ≠ ⊤) :
    gapOf shadowCl (insert (toPoint q) X) ≤ gapOf shadowCl (insert (toPoint p) X) :=
  gap_replace_le _ shadow_domResp hX hh hd hq hdep hfin

/-! ## E1: the exact exit threshold -/

/-- ADDED: the sharp exit threshold `log (d / (√(σ² + 1) - 1)) / η`. -/
def exitThreshold (c : Cell) (η : ℝ) : ℝ :=
  Real.log (c.departure / (Real.sqrt (c.separationSq + 1) - 1)) / η

lemma exitRoot_pos (c : Cell) : 0 < Real.sqrt (c.separationSq + 1) - 1 := by
  have h1 : 1 < Real.sqrt (c.separationSq + 1) := by
    rw [Real.lt_sqrt (by norm_num)]; linarith [separationSq_pos c]
  linarith

/-- **E1, depth form.** Depth exceeds 1 iff the departure is below `√(σ² + 1) - 1`. -/
theorem one_lt_depth_iff (c : Cell) :
    1 < c.depth ↔ c.departure < Real.sqrt (c.separationSq + 1) - 1 := by
  have hd := c.departure_pos
  rw [depth_eq c, one_lt_div (by positivity)]
  have key : c.departure < Real.sqrt (c.separationSq + 1) - 1 ↔
      (c.departure + 1) ^ 2 < c.separationSq + 1 := by
    rw [lt_sub_iff_add_lt, Real.lt_sqrt (by linarith)]
  rw [key]
  constructor <;> intro h <;> nlinarith

/-- **E1.** For `η > 0`, after any finite run of nonnegative rates with total `S`, the cell is
deeper than 1 (height below 0) exactly when `S > exitThreshold c η`. -/
theorem applyRates_exit_iff (c : Cell) {η : ℝ} (hη : 0 < η)
    (rates : List { r : ℝ // 0 ≤ r }) :
    1 < (applyRates c η hη.le rates).depth ↔
      exitThreshold c η < (rates.map Subtype.val).sum := by
  set S := (rates.map Subtype.val).sum
  set τ := Real.sqrt (c.separationSq + 1) - 1
  have hτ : 0 < τ := exitRoot_pos c
  have hd := c.departure_pos
  rw [one_lt_depth_iff, applyRates_separationSq, applyRates_departure]
  change c.departure * Real.exp (-(η * S)) < τ ↔ _
  rw [show c.departure * Real.exp (-(η * S)) < τ ↔ Real.exp (-(η * S)) < τ / c.departure by
      rw [lt_div_iff₀ hd, mul_comm],
    ← Real.lt_log_iff_exp_lt (by positivity),
    show τ / c.departure = (c.departure / τ)⁻¹ by rw [inv_div], Real.log_inv, exitThreshold,
    div_lt_iff₀ hη]
  constructor <;> intro h <;> linarith

/-- A cell that starts with depth `≤ 1` has a nonnegative exit threshold. -/
theorem exitThreshold_nonneg (c : Cell) {η : ℝ} (hη : 0 < η) (hT : c.depth ≤ 1) :
    0 ≤ exitThreshold c η := by
  have hτ := exitRoot_pos c
  have hge : Real.sqrt (c.separationSq + 1) - 1 ≤ c.departure :=
    not_lt.1 fun h => absurd ((one_lt_depth_iff c).2 h) (not_lt.2 hT)
  apply div_nonneg _ hη.le
  apply Real.log_nonneg
  rw [le_div_iff₀ hτ, one_mul]; exact hge

/-! ## E2: the horizontal slide on places, for the tent, the sweep and the sector -/

lemma toPoint_fst (p : Place) : (toPoint p).1 = p.axisDist • dirVec p.direction := rfl
lemma toPoint_snd (p : Place) : (toPoint p).2 = p.height := rfl

/-- The cone point at a place's height on its own direction. -/
lemma rimAt_mem_cone (p : Place) :
    ((coneRadius p.height • dirVec p.direction, p.height) : Point) ∈ cone := by
  refine ⟨p.height_mem.1, p.height_mem.2, ?_⟩
  rw [norm_smul, norm_dirVec, mul_one, Real.norm_eq_abs,
    abs_of_nonneg (by unfold coneRadius; linarith [p.height_mem.2])]
  unfold coneRadius; exact le_refl _

/-- **E2, the identification.** A horizontal slide toward the cone (same height, same direction,
no larger departure, still off the cone) is a straight pull toward the cone in the library's sense
(`pullTargets`): its target lies on the segment from the place to the cone point at the same
height and direction. The converse fails: `pullTargets` also allows targets at other heights. -/
theorem slide_mem_pullTargets {p q : Place} (hh : q.height = p.height)
    (hd : q.direction = p.direction) (hq : q.Outside) (hpos : 0 < q.departure)
    (hdep : q.departure ≤ p.departure) : toPoint q ∈ pullTargets (toPoint p) := by
  refine ⟨fun h => hpos.ne' ((toPoint_mem_cone_iff q hq).1 h), _, rimAt_mem_cone p, ?_⟩
  unfold Place.departure at hpos hdep
  rw [hh] at hpos hdep
  set R := coneRadius p.height
  have hden : 0 < p.axisDist - R := by linarith
  refine ⟨(q.axisDist - R) / (p.axisDist - R), (p.axisDist - q.axisDist) / (p.axisDist - R),
    div_nonneg (by linarith) hden.le, div_nonneg (by linarith) hden.le, ?_, ?_⟩
  · field_simp; ring
  · refine Prod.ext ?_ ?_
    · simp only [Prod.smul_fst, Prod.fst_add, toPoint_fst, smul_smul, ← add_smul, hd]
      congr 1
      field_simp; ring
    · simp only [Prod.smul_snd, Prod.snd_add, toPoint_snd, smul_eq_mul, hh]
      field_simp; ring

/-- **E2, tent.** The horizontal slide never raises the tent drawn volume, beside any finite set
of other places in the slab. -/
theorem shadow_slide_never_raises {p q : Place} (hh : q.height = p.height)
    (hd : q.direction = p.direction) (hq : q.Outside) (hpos : 0 < q.departure)
    (hdep : q.departure ≤ p.departure) {Y : Set Point} (hY : Y.Finite) (hYs : ∀ o ∈ Y, o ∈ slab)
    (hpY : toPoint p ∉ Y) (hqY : toPoint q ∉ Y) :
    volume (unionRule shadowOf (insert (toPoint q) Y)) ≤
      volume (unionRule shadowOf (insert (toPoint p) Y)) :=
  shadowOf_neverRaises_pull _ ⟨p.height_mem.1, p.height_mem.2⟩ _
    (slide_mem_pullTargets hh hd hq hpos hdep) Y hY hYs hpY hqY

/-- **E2, sweep.** The horizontal slide never raises the sweep drawn volume. -/
theorem sweep_slide_never_raises {p q : Place} (hh : q.height = p.height)
    (hd : q.direction = p.direction) (hq : q.Outside) (hpos : 0 < q.departure)
    (hdep : q.departure ≤ p.departure) {Y : Set Point} (hY : Y.Finite) (hYs : ∀ o ∈ Y, o ∈ slab)
    (hpY : toPoint p ∉ Y) (hqY : toPoint q ∉ Y) :
    volume (unionRule sweep (insert (toPoint q) Y)) ≤
      volume (unionRule sweep (insert (toPoint p) Y)) :=
  sweep_neverRaises_pull _ ⟨p.height_mem.1, p.height_mem.2⟩ _
    (slide_mem_pullTargets hh hd hq hpos hdep) Y hY hYs hpY hqY

/-- The slid place's sector lies in the original's: its directions are among the original's, and
it is no farther from A. -/
theorem Sec_slide_subset {p q : Place} (hh : q.height = p.height)
    (hd : q.direction = p.direction) (hq : q.Outside) (hpos : 0 < q.departure)
    (hdep : q.departure ≤ p.departure) : Sec (toPoint q) ⊆ Sec (toPoint p) := by
  obtain ⟨-, k, hk, hseg⟩ := slide_mem_pullTargets hh hd hq hpos hdep
  have hC : toPoint q ∈ Cdir {toPoint p} :=
    (convex_Cdir {toPoint p}).segment_subset (mem_Cdir_self _) (cone_subset_Cdir _ hk) hseg
  have hdist : distA (toPoint q) ≤ distA (toPoint p) := by
    rw [distA_le_distA_iff, toPoint_axisDist, toPoint_axisDist, toPoint_snd, toPoint_snd, hh]
    unfold Place.departure at hdep
    rw [hh] at hdep
    have : q.axisDist ≤ p.axisDist := by linarith
    nlinarith [q.dist_nonneg]
  intro x hx
  exact ⟨hx.1, Cdir_singleton_subset hC hx.2.1, hx.2.2.trans hdist⟩

/-- **E2, sector.** The horizontal slide never raises the sector drawn volume, beside any set of
other places (no finiteness needed). -/
theorem sector_slide_never_raises {p q : Place} (hh : q.height = p.height)
    (hd : q.direction = p.direction) (hq : q.Outside) (hpos : 0 < q.departure)
    (hdep : q.departure ≤ p.departure) (Y : Set Point) :
    volume (unionRule Sec (insert (toPoint q) Y)) ≤
      volume (unionRule Sec (insert (toPoint p) Y)) := by
  apply measure_mono
  unfold unionRule
  rw [Set.biUnion_insert, Set.biUnion_insert]
  exact Set.union_subset_union_right _
    (Set.union_subset_union_left _ (Sec_slide_subset hh hd hq hpos hdep))

/-- ADDED (restatement): the library's sector witness cell `(3/4, 0, 1/2)` as a `Place`. -/
def secCellP : Place := ⟨1 / 2, globalDir, 3 / 4, ⟨by norm_num, by norm_num⟩, by norm_num⟩
/-- ADDED (restatement): the pulled target `(7/8, 0, 1/4)` as a `Place`. -/
def secCellP' : Place := ⟨1 / 4, globalDir, 7 / 8, ⟨by norm_num, by norm_num⟩, by norm_num⟩
/-- ADDED (restatement): the neighbour `(33/40, 0, 1/2)` as a `Place`. -/
def secNbP : Place := ⟨1 / 2, globalDir, 33 / 40, ⟨by norm_num, by norm_num⟩, by norm_num⟩

lemma dirVec_globalDir : dirVec globalDir = e0 := by
  ext i; fin_cases i <;> simp [dirVec, e0, globalDir]

/-- **E2, the sector counterexample on places.** Pulling `(3/4, 0, 1/2)` to `(7/8, 0, 1/4)`
beside the neighbour `(33/40, 0, 1/2)` raises the sector drawn volume. The pull changes height
(`1/2 → 1/4`), so it is not a horizontal slide; `sector_slide_never_raises` is untouched. -/
theorem sector_pull_raises_on_places :
    secCellP'.height ≠ secCellP.height ∧
    volume (unionRule Sec (insert (toPoint secCellP) {toPoint secNbP})) <
      volume (unionRule Sec (insert (toPoint secCellP') {toPoint secNbP})) := by
  refine ⟨by norm_num [secCellP, secCellP'], ?_⟩
  have h1 : toPoint secCellP = pullCell := by
    simp [toPoint, secCellP, pullCell, dirVec_globalDir]
  have h2 : toPoint secCellP' = pullCell' := by
    simp [toPoint, secCellP', pullCell', dirVec_globalDir]
  have h3 : toPoint secNbP = pullNb := by
    simp only [toPoint, secNbP, pullNb, push, pullCell, dirVec_globalDir, smul_smul]
    norm_num
  rw [h1, h2, h3]
  exact Sec_pull_raises

/-! ## E3: the level motion beside company, under the tent -/

/-- ADDED (witness): a cell high near A, depth `1/10`, distance `1/5` from the axis. -/
def highCell : Cell where
  depth := 1 / 10
  lean := 1 / 5
  theta := 0
  depth_nonneg := by norm_num
  outside := by norm_num

lemma exp_neg_log (x : ℝ) (hx : 0 < x) : Real.exp (-(1 * Real.log x)) = x⁻¹ := by
  rw [one_mul, Real.exp_neg, Real.exp_log hx]

lemma highCell_move_depth :
    (highCell.move 1 (Real.log (10 / 9)) (by norm_num)
      (Real.log_nonneg (by norm_num))).depth = 73 / 600 := by
  rw [move_depth_eq, exp_neg_log _ (by norm_num)]
  simp [highCell, Cell.separationSq, Cell.departure]
  norm_num

lemma highCell_move_lean :
    (highCell.move 1 (Real.log (10 / 9)) (by norm_num)
      (Real.log_nonneg (by norm_num))).lean = 127 / 600 := by
  rw [lean_eq, move_separationSq, move_departure, exp_neg_log _ (by norm_num)]
  simp [highCell, Cell.separationSq, Cell.departure]
  norm_num

/-- The moved high cell lies on the segment from the old place to a cone point, so it is a
straight-pull target of the old place. -/
lemma highCell_move_mem_pullTargets :
    (highCell.move 1 (Real.log (10 / 9)) (by norm_num)
      (Real.log_nonneg (by norm_num))).point ∈ pullTargets highCell.point := by
  set c' := highCell.move 1 (Real.log (10 / 9)) (by norm_num) (Real.log_nonneg (by norm_num))
  have hθ : c'.theta = 0 := highCell.move_theta _ _
  have hl : c'.lean = 127 / 600 := highCell_move_lean
  have hdp : c'.depth = 73 / 600 := highCell_move_depth
  refine ⟨point_not_mem_cone c', ((19 / 60 : ℝ) • dirVec 0, 41 / 60), ⟨by norm_num, by norm_num, ?_⟩,
    9 / 10, 1 / 10, by norm_num, by norm_num, by norm_num, ?_⟩
  · rw [norm_smul, norm_dirVec]; norm_num
  · refine Prod.ext ?_ ?_
    · simp only [Prod.smul_fst, Prod.fst_add, Cell.point, hθ, hl, smul_smul,
        ← add_smul, highCell]
      norm_num
    · simp only [Prod.smul_snd, Prod.snd_add, Cell.point, hdp, smul_eq_mul,
        highCell]
      norm_num

/-- **E3, the tent (and sweep) never raise for this cell.** Moving `highCell` one moment along the
level (`η = 1`, `r = log(10/9)`, departure `1/10 → 9/100`, to depth `73/600`, distance
`127/600`) never raises the tent or the sweep drawn volume beside any finite set `Y` of other
places in the slab.

This is weaker than the slide theorems of E2: it is one cell and one moment, and it needs `Y`
finite with neither the old nor the moved point in `Y` (`sector_slide_never_raises` needs neither).
It is included because it is about the level motion itself, not a slide: it shows that the level
motion's moved point can be a straight-pull target of the old place, so that the library's
never-raises results apply to it, which is the "safe" half of E3. -/
theorem tent_move_never_raises_example {Y : Set Point} (hY : Y.Finite) (hYs : ∀ o ∈ Y, o ∈ slab)
    (hpY : highCell.point ∉ Y)
    (hqY : (highCell.move 1 (Real.log (10 / 9)) (by norm_num)
      (Real.log_nonneg (by norm_num))).point ∉ Y) :
    volume (unionRule shadowOf (insert (highCell.move 1 (Real.log (10 / 9)) (by norm_num)
      (Real.log_nonneg (by norm_num))).point Y)) ≤
        volume (unionRule shadowOf (insert highCell.point Y)) ∧
    volume (unionRule sweep (insert (highCell.move 1 (Real.log (10 / 9)) (by norm_num)
      (Real.log_nonneg (by norm_num))).point Y)) ≤
        volume (unionRule sweep (insert highCell.point Y)) := by
  have hp : highCell.point ∈ slab := point_mem_slab _ (by norm_num [highCell])
  exact ⟨shadowOf_neverRaises_pull _ hp _ highCell_move_mem_pullTargets Y hY hYs hpY hqY,
    sweep_neverRaises_pull _ hp _ highCell_move_mem_pullTargets Y hY hYs hpY hqY⟩

/-- **E3, the tent can rise.** For a cell strictly below A (`0 < D ≤ 1`) at distance `≥ 1` from
the axis whose level move (`η r > 0`) stays in the slab, there is a neighbour that is a cell of
the theory, a `Place` outside the cone, below A, at the cell's own height and direction (the
cell pushed slightly outward), distinct from both the cell and the moved cell, beside which the
move strictly raises the tent drawn volume. The neighbour is built here as in the library's
`shadowOf_neighbourSeparates` (`push ε p`), so that its form can be exported. -/
theorem tent_move_raises_beside_neighbour (c : Cell) {η r : ℝ} (hη : 0 ≤ η) (hr : 0 ≤ r)
    (hpos : 0 < η * r) (hρ : 1 ≤ c.lean) (hB : 0 < c.depth) (hT : c.depth ≤ 1)
    (hT' : (c.move η r hη hr).depth ≤ 1) :
    ∃ nb : Place, nb.Outside ∧ nb.height < 1 ∧ nb.height = 1 - c.depth ∧
      nb.direction = c.theta ∧ toPoint nb ≠ c.point ∧ toPoint nb ≠ (c.move η r hη hr).point ∧
      volume (unionRule shadowOf (insert c.point {toPoint nb})) <
        volume (unionRule shadowOf (insert (c.move η r hη hr).point {toPoint nb})) := by
  set p := c.point
  set q := (c.move η r hη hr).point
  have hp : p ∈ slab := point_mem_slab c hT
  have hq : q ∈ slab := point_mem_slab _ hT'
  have hqK : q ∉ cone := point_not_mem_cone _
  have hqp : q ∉ shadowOf p := by
    intro h
    have := (shadowOf_subset_tube hp h).2.2
    rw [c.point_norm, max_eq_left hρ, Cell.point_norm] at this
    linarith [lean_lt_move c hη hr hpos]
  obtain ⟨rad, hrad, hrF⟩ := exists_ball_disjoint (isCompact_shadowOf p).isClosed hqp
  obtain ⟨hε, hεr⟩ := eps_bound hrad (norm_nonneg p.1)
  set ε := rad / (4 * (‖p.1‖ + 1))
  set o := push ε p
  have hcov : shadowOf p ⊆ cone ∪ shadowOf o := shadowOf_hW _ _ (mem_shadowOf_push hε.le hp)
  have hmeas : MeasurableSet (cone ∪ shadowOf o) := by
    rw [cone_union_shadowOf]; exact (isCompact_shadowOf _).isClosed.measurableSet
  have hfin : volume (cone ∪ shadowOf o) ≠ ⊤ := by
    rw [cone_union_shadowOf]; exact volume_shadowOf_ne_top (push_mem_slab hp)
  have hdis : Disjoint (Metric.ball q (rad / 2)) (cone ∪ shadowOf o) := by
    rw [cone_union_shadowOf]
    exact ball_disjoint_of_near hrF (shadowOf_push_near hε.le p) hεr
  have hposv : 0 < volume (shadowOf q \ (cone ∪ shadowOf o)) :=
    lt_of_lt_of_le (volume_pos_near (convex_convexHull ℝ _) hqK (mem_shadowOf_self q)
      (fun x hx _ => cone_subset_shadowOf q hx) Metric.isOpen_ball
      (Metric.mem_ball_self (by positivity)))
      (measure_mono fun x hx => ⟨hx.1, fun hx' => Set.disjoint_left.1 hdis hx.2 hx'⟩)
  have hqo : q ≠ o := by
    rintro hqo
    rw [← hqo, Set.sdiff_eq_empty.2 Set.subset_union_right, measure_empty] at hposv
    exact lt_irrefl _ hposv
  have hop : o ≠ p := push_ne hε (by
    intro h0
    have := c.point_norm
    rw [show c.point.1 = p.1 from rfl, h0, norm_zero] at this
    linarith [c.lean_pos])
  -- the neighbour as a place
  have hρ1 : 0 < 1 + ε := by linarith
  let nb : Place := ⟨1 - c.depth, c.theta, (1 + ε) * c.lean,
    ⟨by linarith, by linarith [c.depth_nonneg]⟩, by nlinarith [c.lean_pos]⟩
  have hnb : toPoint nb = o := by
    simp only [toPoint, nb, o, push, p, Cell.point, smul_smul]
  have hout : nb.Outside := by
    refine ⟨?_, ?_⟩
    · show coneRadius (1 - c.depth) ≤ (1 + ε) * c.lean
      unfold coneRadius
      nlinarith [c.outside, c.lean_pos, hε]
    · rintro ⟨h1, -⟩
      have : (1 : ℝ) - c.depth = 1 := h1
      linarith
  refine ⟨nb, hout, by show 1 - c.depth < 1; linarith, rfl, rfl, by rw [hnb]; exact hop,
    by rw [hnb]; exact hqo.symm, ?_⟩
  rw [hnb]
  have e1 : unionRule shadowOf (insert p {o}) = cone ∪ shadowOf o := by
    ext x
    simp only [mem_unionRule, Set.mem_insert_iff, Set.mem_singleton_iff, exists_eq_or_imp,
      exists_eq_left, Set.mem_union]
    constructor
    · rintro (hx | hx | hx)
      · exact Or.inl hx
      · exact hcov hx
      · exact Or.inr hx
    · rintro (hx | hx)
      · exact Or.inl hx
      · exact Or.inr (Or.inr hx)
  have e2 : unionRule shadowOf (insert q {o}) =
      (cone ∪ shadowOf o) ∪ (shadowOf q \ (cone ∪ shadowOf o)) := by
    rw [Set.union_sdiff_self]
    ext x
    simp only [mem_unionRule, Set.mem_insert_iff, Set.mem_singleton_iff, exists_eq_or_imp,
      exists_eq_left, Set.mem_union]
    tauto
  rw [e1, e2, measure_union' Set.disjoint_sdiff_right hmeas]
  exact ENNReal.lt_add_right hfin hposv.ne'

/-- The raising case is not empty: `witnessCell` (depth `1/2`, distance `1`) moved with `η = 1`,
`r = log(5/4)` (departure `1/2 → 2/5`) lands at depth `59/80`, inside the slab; the neighbour is a
`Place` outside the cone at height `1/2`, distinct from both points. -/
theorem tent_move_raises_witness :
    ∃ nb : Place, nb.Outside ∧ nb.height < 1 ∧ toPoint nb ≠ witnessCell.point ∧
      toPoint nb ≠ (witnessCell.move 1 (Real.log (5 / 4)) (by norm_num)
        (Real.log_nonneg (by norm_num))).point ∧
      volume (unionRule shadowOf (insert witnessCell.point {toPoint nb})) <
        volume (unionRule shadowOf (insert (witnessCell.move 1 (Real.log (5 / 4)) (by norm_num)
          (Real.log_nonneg (by norm_num))).point {toPoint nb})) := by
  have hlog : 0 < Real.log (5 / 4) := Real.log_pos (by norm_num)
  have hdepth : (witnessCell.move 1 (Real.log (5 / 4)) (by norm_num)
      (Real.log_nonneg (by norm_num))).depth = 59 / 80 := by
    rw [move_depth_eq, exp_neg_log _ (by norm_num)]
    simp [witnessCell, Cell.separationSq, Cell.departure]
    norm_num
  obtain ⟨nb, h1, h2, -, -, h3, h4, h5⟩ :=
    tent_move_raises_beside_neighbour witnessCell (η := 1) (r := Real.log (5 / 4)) (by norm_num)
      (Real.log_nonneg (by norm_num)) (by linarith)
      (by norm_num [witnessCell]) (by norm_num [witnessCell]) (by norm_num [witnessCell])
      (by rw [hdepth]; norm_num)
  exact ⟨nb, h1, h2, h3, h4, h5⟩

end

end ObeliskV1.LevelMotionFacts
