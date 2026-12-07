import ObeliskV6.Analysis.V1.Attraction
import ObeliskV6.Analysis.V1.Heredity

/-! **Carried into v6** from obelisk v1 (GitHub `obelisk-theory`), `theory/proofs/lean/Obelisk/MoveKinds.lean` at main `3a067ad6` (contained in obelisk-theory main `6eb1683`); Lean 4.34. Namespace `Obelisk` is renamed `ObeliskV1`; imports point here. Proofs unchanged except local fixes for Lean 4.36 and the Physlib Mathlib. Quotations of the owner inside comments are replaced by a marker; the words stay in the source repository. v1 has its own geometry; nothing here is stated on the primitives of `Obelisk/Primitives.lean`. Record labels (W-, TC-, R-, S-) are v1's. -/


/-!
# Five elementary moves of one cell, and what each does (fold-in 2026-11-10)

**Note 2026-11-11 (agent-written, seal, MUST-DO item 17, tracker #132).** Will, 2026-11-10: [the owner's words; kept in the source repository] (W-090; `theory/changes/TC-035-a-cell-is-a-fixed-place.md`). It withdraws
his answers of 2026-10-22 that a cell's direction and height may change between moments and that a
turned cell is the same cell (W-024 to W-026); W-093 confirms it. Its five moves (`mvSlide`,
`mvToward`, `mvDown`, `mvTurn`, `mvRise`) each send one cell from one place to another, and the
results say what each move does to that cell. So these results describe cells that move, a basis
W-090 withdrew. They stand as mathematics under that assumption, not as theory; whether any of them
can be re-read as a change in what fixed places carry is not decided here (see `FixedCells`). This
note changes no statement, definition or proof.

**Note, 2026-11-10 (agent-written; Claude Code session 62d1a55c; TC-036, W-091).** The angle test
from A (the pairing measured from A, `Interior.pair` on `Interior.fromA`; "opposes", `Interior.Opp`;
the dual interior, `Interior.exprInterior` and `Interior.dual`; and what is built on them) left the
theory on 2026-11-10. Will: [the owner's words; kept in the source repository] (W-091; `theory/changes/TC-036-angle-test-from-a-out.md`). The results in this file stand
as mathematics and as history, not as theory; this note changes no statement, definition or proof.

*Rest on the angle test:* 32 of its 190 declarations: the lone interior share of a cell (`share_eq`,
`share_lt_of_relDep_lt`, `share_eq_of_relDep_eq`, `share_le_of_relDep_le`, and each move's share
result `mv*_share_*`) and the sector results (`Sec_cone_near`, `surfPt_mem_Sec`,
`isClosed_cone_union_Sec`, `Sec_lone_lt`, `Sec_single_ne_top`, `not_mem_Sec_of_distA_lt`,
`Sec_canRaise_of_tilt_lt`, `mv*_mem_Sec`, `mv*_Sec_*`, `mvSlide_lone_gaps_lt`,
`mvToward_lone_gaps_lt`, `mvToward_sector_gap_cube`, `mvTurn_lone_eq`, `mvTurn_toward_neverRaises`);
`mvTurn_away_raises` uses it in its proof only. *Do not rest on it:* the other 157: `IsCell`,
`relDep`, the moves `mvSlide`, `mvToward`, `mvDown`, `mvTurn`, `mvRise` and their effect on height,
direction, departure, `relDep`, `tanTilt`, `distA` and `halfWidth`, and every tent and sweep result.

In the [the owner's words; kept in the source repository] below, the third of the three quantities (the lone interior share, `iotaE`)
rests on the angle test; the other two do not. The sector drawing `CellRules.Sec` is built on
`Interior.Cdir`, which is defined by the pairing's sign, so every result about `Sec` rests on the
angle test even where its statement does not name the pairing.

Measures along lines from A used here (`relDep`, `tanTilt`, `distA`, `halfWidth`) are kept as
quantities only: no meaning and no constraint is attached to them (Will, 2026-11-10, ledger
`dec-20261110-measures-from-a-kept-no-meaning`).

Where text below calls any of this ruled, approved, adopted, core or theory, it records the status
before 2026-11-10.

fold-in 2026-11-10 (no tracker issue; lead session 346801cb).

**Question.** Lean showed (2026-11-10, `LevelMotionFacts.lean`, untracked) that the 2026-11-09
candidate [the owner's words; kept in the source repository] takes a cell out of Obelisk's space. This module does not propose a motion.
It lays out, as theorems on Obelisk's own objects (`Place`, `toPoint`, `departure`, `tanTilt`,
`distA`, `halfWidth`, `iotaE`, and the three built drawings tent `shadowOf`, sector `Sec`, sweep
`sweep`), what each of five elementary one-cell moves does. **Which motion the theory should have
is Will's decision** (it turns on what height and direction mean) and nothing here chooses or
recommends one.

**The five moves** (all ADDED encoding choices; each keeps or changes exactly the stated
coordinates of a `Place`):

* M1 `mvSlide P k` (`k ∈ [0,1]`): same height, same direction, departure times `k`.
* M2 `mvToward P t` (`t ∈ [0,1]`): along the ray from A (`towardA t` on places).
* M3 `mvDown P h'` (`0 ≤ h' ≤ h`): straight down, same distance from the axis and direction.
* M4 `mvTurn P α`: same height and distance from the axis, direction turned by `α`.
* M5 `mvRise P h'` (`h ≤ h' ≤ 1`, `d ≥ 0`): height raised with departure held, up and in parallel
  to the cone's side.

**A unifying fact.** For a cell, tilt from A, wedge half-width and lone interior share are all
strictly increasing functions of one number, the relative departure `ρ = d/(1 − h)`:
`tanTilt = 1 + ρ` (`tanTilt_eq`), `halfWidth = arccos (1/(1 + ρ))` (`halfWidth_eq`),
`iotaE = F ρ` (`share_eq`). So each move's effect on those three is its effect on `ρ`.

**Summary table.** "Lone" is one cell with the cone. [the owner's words; kept in the source repository] is **region
inclusion**, `unionRule W (insert q' Y) ⊆ unionRule W (insert q Y)`, for the three union-rule
drawings only (tent, sector, sweep; the hull is not a union rule and is not covered), quantified
over an **arbitrary** set `Y : Set Point` of other points (not required finite, in the slab,
outside the cone, or free of the old and new point); volume follows, and the gap (drawn volume
less the cone's, `unionGap`, equal to `gapOf` for the tent and the sector) follows where the volume
is finite, but the company gap form is not stated. [the owner's words; kept in the source repository] is a strict drawn-volume
inequality for one exhibited configuration whose other cells are proved cells (`IsCell`), distinct
from the moved cell. Lone gap forms are stated. "Strict" conditions: off the surface (`d > 0`)
and a proper move.

| | domain (still a cell) | departure | distance from A | tilt, half-width, share (via `ρ`) | tent | sector | sweep |
|---|---|---|---|---|---|---|---|
| M1 slide in | always (`mvSlide_isCell`); `n` steps keep `d > 0` (`mvSlideIter_departure_pos`) | `×k`, falls (`mvSlide_departure`, `_lt`) | falls (`mvSlide_distA_le`, `_lt`) | all fall (`mvSlide_tanTilt_lt`, `mvSlide_halfWidth_lt`, `mvSlide_share_lt`) | company never raises (`mvSlide_shadowOf_neverRaises`); lone strictly lowers (`mvSlide_shadowOf_lone_lt`) | company never raises (`mvSlide_Sec_neverRaises`); lone strictly lowers (`mvSlide_Sec_lone_lt`) | company never raises (`mvSlide_sweep_neverRaises`); lone strictly lowers (`mvSlide_sweep_lone_lt`) |
| M2 toward A | iff `t > 0` (`mvToward_isCell_iff`) | `×t`, falls (`mvToward_departure`, `_lt`) | `×t` (`mvToward_distA`, `_lt`) | all unchanged (`mvToward_tanTilt`, `mvToward_halfWidth`, `mvToward_share` from `exprInterior_ray`) | company never raises (`mvToward_shadowOf_neverRaises`); lone strictly lowers (`mvToward_shadowOf_lone_lt`) | company never raises (`mvToward_Sec_neverRaises`); lone strictly lowers at any distance (`mvToward_Sec_lone_lt`), exactly `×t³` within distance 1 (`mvToward_sector_gap_cube`) | company never raises (`mvToward_sweep_neverRaises`); lone strictly lowers (`mvToward_sweep_lone_lt`) |
| M3 straight down | iff `1 − h' ≤ axisDist` (`mvDown_isCell_iff`), i.e. drop `≤ d` | falls by the drop (`mvDown_departure`, `_lt`) | rises (`mvDown_distA_gt`) | all fall (`mvDown_tanTilt_lt`, `mvDown_halfWidth_lt`, `mvDown_share_lt`) | company **can raise** (`mvDown_shadowOf_canRaise`); lone **not settled** | company **can raise** (`mvDown_Sec_canRaise`); lone **not settled** | company never raises (`mvDown_sweep_neverRaises`); lone strictly lowers (`mvDown_sweep_lone_lt`) |
| M4 turn | iff the place was (`mvTurn_isCell_iff`) | unchanged (`mvTurn_departure`) | unchanged (`mvTurn_distA`) | all unchanged (`mvTurn_tanTilt`, `mvTurn_halfWidth`, `mvTurn_share`) | lone unchanged (`mvTurn_lone_eq`); with one other point: turning toward it never raises (`mvTurn_toward_neverRaises`); with one other, distinct cell: turning away **can strictly raise** (`mvTurn_shadowOf_canRaise_distinct`) | same (`mvTurn_lone_eq`, `mvTurn_toward_neverRaises`, `mvTurn_Sec_canRaise_distinct`) | same (`mvTurn_lone_eq`, `mvTurn_toward_neverRaises`, `mvTurn_sweep_canRaise_distinct`) |
| M5 rise, departure held | iff `h' < 1` (`mvRise_isCell_iff`) | unchanged (`mvRise_departure`) | falls (`mvRise_distA_lt`) | all rise (`mvRise_tanTilt_lt`, `mvRise_halfWidth_lt`, `mvRise_share_lt`) | company **can raise**, beside a proved cell (`mvRise_shadowOf_canRaise`); lone **not settled** | company **can raise**, beside a proved cell (`mvRise_Sec_canRaise`); lone **not settled** | lone **strictly raises** (`mvRise_sweep_lone_gt`), and company can raise, beside a proved cell (`mvRise_sweep_canRaise`) |

**Hull (a different drawing, the library's witness rule only; not the tent).** M2 restates the
library's bracket: the lone hull gap after the move lies between `t³` times and once the gap before
(`mvToward_hull_gap_bracket`).

**Not settled, and what is missing.** M3 lone tent and sector, M5 lone tent and sector: in each
case neither the old nor the new cell's region holds the other (the covering argument used
everywhere else does not apply in either direction), so a comparison needs the lone-cell gap as a
function of the place. Missing lemmas: the tent's closed form for an elevated cell (`t·E(r/t)/3`;
only its derivative is in Lean, `tentForm_deriv`, unconnected to volumes; `CellRules.lean` §5) and
the sector's direction factor `Ω` (`sector_gap_towardA` gives only the radial factor `t³`).

**How the proofs go.** Every [the owner's words; kept in the source repository] is one covering fact, the moved cell lies in the
cone or the old cell's region, fed to the library's `*_replace_covered` (Heredity.lean). Every
lone "strictly" adds a separation fact, the old cell lies outside the new cell's region, by one of
three criteria: tilt (`not_mem_of_tanTilt_lt`, any `TanClosed` drawing), departure along the
direction (`not_mem_shadowOf_of_dep_lt`, `not_mem_sweep_of_dep_lt`), or distance from A
(`not_mem_Sec_of_distA_lt`); then `lone_volume_lt` (the library's `volume_pos_near`). [the owner's words; kept in the source repository]
for M5 uses a neighbour cell built here, `tiltNb` (the old cell pushed outward at its own height,
to a tilt strictly between the old and the new cell's), whose region lies in a tangent half-space
the new cell is strictly outside (`canRaise_of_tilt_lt`, with the library's
`volume_lt_of_separated`); the M3 witnesses are the library's (`shadowOf_down_raises`,
`Sec_down_raises`) restated on cell places; the M4 witness is new (`mvTurn_away_raises`: a cell
`P = slideHalf Q` inside the region of a distinct cell `Q`, turned half round away from it, so the
pair's volume goes from `Q`'s alone to the two one-cell volumes less the cone's, using the
library's apart-wedge additivity `volume_unionRule_pair`).

**What this does not establish.** It selects no drawing (the tent is a testing default only; the
hull appears only as the library's witness bracket), no motion, no normalization and no law. It
asserts H1 nowhere (`mvSlideIter_departure_pos` is positivity of a product, not H1). Every
can-raise neighbour is a proved cell, distinct from the moved cell. Configurations are sets of
points, so two cells at one point are one point (`{p, p} = {p}`): the auxiliary lemma
`mvTurn_half_raises` (and its instances `mvTurn_*_canRaise`) compares one cell with that cell plus
a second at its half turn, which is a statement about **adding** a cell; it reads as [the owner's words; kept in the source repository] only if two cells may sit at one point, which the theory leaves open.
The table cites the distinct-cell witnesses instead. Volumes are compared for the union rules;
nothing about more than the cells named.

**Status.** Every `def` here is ADDED (encoding choice, adopts nothing): `IsCell`, `relDep`,
`surfPt`, `depFun`, `mvSlide`, `mvSlideIter`, `mvToward`, `mvDown`, `mvTurn`, `mvRise`, and the
neighbour and witness places `tiltNb`, `slideHalf`, `downPl`, `downNbPl`, `downPl'`. Every theorem is a research consequence or a
candidate-rule fact with proof status only; a passing build adopts nothing. Imports: modules of
record only (`Obelisk.Attraction`, `Obelisk.Heredity`).
-/

namespace ObeliskV1.MoveKinds

open MeasureTheory Real ObeliskV1 ObeliskV1.Interior InnerProductGeometry

noncomputable section

/-! ## 0. Cells, relative departure, and the quantities read off a cell -/

/-- ADDED (encoding choice, adopts nothing): a place is a cell's place when it is on or outside
the cone's surface and below A's height (the two fields of `Cells`: W-018, W-020). -/
def IsCell (P : Place) : Prop := P.Outside ∧ P.height < 1

/-- ADDED (encoding choice, adopts nothing): relative departure, departure over the cone's
radius at the cell's height. -/
def relDep (P : Place) : ℝ := P.departure / (1 - P.height)

lemma axisDist_split (P : Place) : P.axisDist = (1 - P.height) + P.departure := by
  unfold Place.departure coneRadius; ring

lemma IsCell.dep_nonneg {P : Place} (hP : IsCell P) : 0 ≤ P.departure :=
  P.departure_nonneg hP.1

lemma IsCell.depth_pos {P : Place} (hP : IsCell P) : 0 < 1 - P.height := sub_pos.2 hP.2

lemma IsCell.axisDist_pos {P : Place} (hP : IsCell P) : 0 < P.axisDist :=
  axisDist_pos_of_outside P hP.1

lemma IsCell.relDep_nonneg {P : Place} (hP : IsCell P) : 0 ≤ relDep P :=
  div_nonneg hP.dep_nonneg hP.depth_pos.le

lemma IsCell.depth_le_axisDist {P : Place} (hP : IsCell P) : 1 - P.height ≤ P.axisDist := hP.1.1

lemma toPoint_fst (P : Place) : (toPoint P).1 = P.axisDist • dirVec P.direction := rfl
lemma toPoint_snd (P : Place) : (toPoint P).2 = P.height := rfl

lemma norm_toPoint_fst (P : Place) : ‖(toPoint P).1‖ = P.axisDist := toPoint_axisDist P

/-- A cell's point is outside the cone exactly when its departure is positive. -/
theorem IsCell.not_mem_cone_iff {P : Place} (hP : IsCell P) :
    toPoint P ∉ cone ↔ 0 < P.departure := by
  rw [toPoint_mem_cone_iff P hP.1]
  exact ⟨fun h => lt_of_le_of_ne hP.dep_nonneg (Ne.symm h), fun h => h.ne'⟩

/-- The tilt from A is one plus relative departure. -/
theorem tanTilt_eq {P : Place} (hP : IsCell P) : Cells.tanTilt P = 1 + relDep P := by
  unfold Cells.tanTilt relDep
  rw [axisDist_split, add_div, div_self hP.depth_pos.ne']

/-- The interior share of a lone cell is `F` of its relative departure (`interior_share_relDep`). -/
theorem share_eq {P : Place} (hP : IsCell P) : iotaE {toPoint P} = F (relDep P) :=
  interior_share_relDep P hP.1 hP.2 hP.dep_nonneg

/-- The half-width of a cell's wedge is `arccos (1 / (1 + ρ))`, `ρ` its relative departure. -/
theorem halfWidth_eq {P : Place} (hP : IsCell P) :
    halfWidth (toPoint P) = Real.arccos (1 / (1 + relDep P)) := by
  have hr := hP.axisDist_pos
  have hdp := hP.depth_pos
  have e : 1 / (1 + relDep P) = (1 - P.height) / P.axisDist := by
    unfold relDep
    rw [axisDist_split]
    field_simp
  unfold halfWidth
  rw [norm_toPoint_fst, toPoint_snd, e]
  split_ifs with h
  · have : P.axisDist = 1 - P.height := le_antisymm h hP.depth_le_axisDist
    rw [this, div_self hdp.ne', Real.arccos_one]
  · rfl

/-- Distance from A of a cell's point. -/
theorem distA_toPoint (P : Place) :
    distA (toPoint P) = Real.sqrt (P.axisDist ^ 2 + (1 - P.height) ^ 2) := by
  unfold distA; rw [norm_toPoint_fst, toPoint_snd]

/-! ### Monotonicity in relative departure -/

/-- Interior share is strictly increasing in relative departure (`strictMonoOn_F`). -/
theorem share_lt_of_relDep_lt {P Q : Place} (hP : IsCell P) (hQ : IsCell Q)
    (h : relDep P < relDep Q) : iotaE {toPoint P} < iotaE {toPoint Q} := by
  rw [share_eq hP, share_eq hQ]
  exact strictMonoOn_F hP.relDep_nonneg hQ.relDep_nonneg h

theorem share_eq_of_relDep_eq {P Q : Place} (hP : IsCell P) (hQ : IsCell Q)
    (h : relDep P = relDep Q) : iotaE {toPoint P} = iotaE {toPoint Q} := by
  rw [share_eq hP, share_eq hQ, h]

/-- Half-width is strictly increasing in relative departure. -/
theorem halfWidth_lt_of_relDep_lt {P Q : Place} (hP : IsCell P) (hQ : IsCell Q)
    (h : relDep P < relDep Q) : halfWidth (toPoint P) < halfWidth (toPoint Q) := by
  rw [halfWidth_eq hP, halfWidth_eq hQ]
  have h0 := hP.relDep_nonneg
  apply Real.arccos_lt_arccos
  · have : 0 < 1 / (1 + relDep Q) := div_pos one_pos (by linarith [hQ.relDep_nonneg])
    linarith
  · exact one_div_lt_one_div_of_lt (by linarith) (by linarith)
  · rw [div_le_one (by linarith)]; linarith

theorem halfWidth_eq_of_relDep_eq {P Q : Place} (hP : IsCell P) (hQ : IsCell Q)
    (h : relDep P = relDep Q) : halfWidth (toPoint P) = halfWidth (toPoint Q) := by
  rw [halfWidth_eq hP, halfWidth_eq hQ, h]

theorem tanTilt_lt_of_relDep_lt {P Q : Place} (hP : IsCell P) (hQ : IsCell Q)
    (h : relDep P < relDep Q) : Cells.tanTilt P < Cells.tanTilt Q := by
  rw [tanTilt_eq hP, tanTilt_eq hQ]; linarith

theorem tanTilt_eq_of_relDep_eq {P Q : Place} (hP : IsCell P) (hQ : IsCell Q)
    (h : relDep P = relDep Q) : Cells.tanTilt P = Cells.tanTilt Q := by
  rw [tanTilt_eq hP, tanTilt_eq hQ, h]

/-! ## 1. Separation and covering tools for the three drawings -/

/-- ADDED (encoding choice, adopts nothing): the cone-surface point at a place's height and
direction. -/
def surfPt (P : Place) : Point := ((1 - P.height) • dirVec P.direction, P.height)

lemma surfPt_mem_cone (P : Place) : surfPt P ∈ cone := by
  refine ⟨P.height_mem.1, P.height_mem.2, ?_⟩
  show ‖(1 - P.height) • dirVec P.direction‖ ≤ 1 - P.height
  rw [norm_smul, norm_dirVec, mul_one, Real.norm_of_nonneg (sub_nonneg.2 P.height_mem.2)]

lemma dsq_toPoint (P : Place) : dsq (toPoint P) = P.axisDist ^ 2 + (1 - P.height) ^ 2 := by
  unfold dsq; rw [norm_toPoint_fst, toPoint_snd]

lemma Sec_cone_near (q : Point) : ∀ x ∈ cone, dsq x ≤ dsq q → x ∈ Sec q :=
  fun _ hx hd => ⟨cone_subset_slab hx, cone_subset_Cdir _ hx, distA_le_distA_iff.2 hd⟩

lemma surfPt_mem_Sec {P : Place} (hP : IsCell P) : surfPt P ∈ Sec (toPoint P) := by
  refine Sec_cone_near _ _ (surfPt_mem_cone P) ?_
  rw [dsq_toPoint]
  unfold dsq surfPt
  simp only
  rw [norm_smul, norm_dirVec, mul_one, Real.norm_of_nonneg (sub_nonneg.2 P.height_mem.2)]
  have := hP.depth_le_axisDist
  have h0 : 0 ≤ 1 - P.height := hP.depth_pos.le
  nlinarith

/-- The covering step of every "never raises" below: if the moved cell `q` lies in the cone or in
the old cell's region, the drawn region of the cone and `q` lies within that of the cone and `p`. -/
lemma cover_of_mem {W : Point → Set Point} (hW : ∀ p q, q ∈ W p → W q ⊆ cone ∪ W p)
    (hc : ∀ q ∈ cone, W q ⊆ cone) {p q : Point} (h : q ∈ cone ∪ W p) :
    cone ∪ W q ⊆ cone ∪ W p := by
  apply Set.union_subset Set.subset_union_left
  rcases h with h | h
  · exact (hc q h).trans Set.subset_union_left
  · exact hW p q h

/-- **A lone cell, strictly.** If the moved cell `q` is covered by the old cell `p` (so the drawn
region cannot grow) and `p`, off the cone, is not covered by `q`, the drawn volume strictly falls. -/
theorem lone_volume_lt {W : Point → Set Point} {p q : Point}
    (hconv : Convex ℝ (W p)) (hpK : p ∉ cone) (hpW : p ∈ W p)
    (hcone : ∀ x ∈ cone, dsq x ≤ dsq p → x ∈ W p)
    (hcl : IsClosed (cone ∪ W q)) (hfin : volume (cone ∪ W p) ≠ ⊤)
    (hsub : cone ∪ W q ⊆ cone ∪ W p) (hsep : p ∉ cone ∪ W q) :
    volume (cone ∪ W q) < volume (cone ∪ W p) := by
  have hV : 0 < volume (W p ∩ (cone ∪ W q)ᶜ) :=
    volume_pos_near hconv hpK hpW hcone hcl.isOpen_compl hsep
  have e : cone ∪ W q ∪ (W p \ (cone ∪ W q)) ⊆ cone ∪ W p :=
    Set.union_subset hsub (Set.sdiff_subset.trans Set.subset_union_right)
  calc volume (cone ∪ W q)
      < volume (cone ∪ W q) + volume (W p \ (cone ∪ W q)) :=
        ENNReal.lt_add_right (ne_top_of_le_ne_top hfin (measure_mono hsub))
          (by rw [Set.sdiff_eq]; exact hV.ne')
    _ = volume (cone ∪ W q ∪ (W p \ (cone ∪ W q))) :=
        (measure_union' Set.disjoint_sdiff_right hcl.measurableSet).symm
    _ ≤ volume (cone ∪ W p) := measure_mono e

lemma isClosed_cone_union_shadowOf (q : Point) : IsClosed (cone ∪ shadowOf q) := by
  rw [cone_union_shadowOf]; exact (isCompact_shadowOf q).isClosed

lemma isClosed_cone_union_Sec (q : Point) : IsClosed (cone ∪ Sec q) :=
  cone_isClosed.union (isClosed_Sec q)

lemma isClosed_cone_union_sweep (q : Point) : IsClosed (cone ∪ sweep q) := by
  rw [cone_union_sweep]; exact isClosed_sweep q

/-- Tent, lone cell, strictly: covered one way, not the other. -/
theorem shadowOf_lone_lt {p q : Point} (hp : p ∈ slab) (hpK : p ∉ cone)
    (hcov : q ∈ cone ∪ shadowOf p) (hsep : p ∉ shadowOf q) :
    volume (unionRule shadowOf {q}) < volume (unionRule shadowOf {p}) := by
  rw [unionRule_singleton, unionRule_singleton]
  exact lone_volume_lt (convex_convexHull ℝ _) hpK (mem_shadowOf_self p)
    (fun x hx _ => cone_subset_shadowOf p hx) (isClosed_cone_union_shadowOf q)
    (shadowOf_oneCell_ne_top hp) (cover_of_mem shadowOf_hW shadowOf_cone hcov)
    (fun h => h.elim hpK hsep)

/-- Sector, lone cell, strictly. -/
theorem Sec_lone_lt {p q : Point} (hp : p ∈ slab) (hpK : p ∉ cone)
    (hcov : q ∈ cone ∪ Sec p) (hsep : p ∉ Sec q) :
    volume (unionRule Sec {q}) < volume (unionRule Sec {p}) := by
  rw [unionRule_singleton, unionRule_singleton]
  exact lone_volume_lt (convex_Sec p) hpK (mem_Sec_self hp) (Sec_cone_near p)
    (isClosed_cone_union_Sec q) (Sec_oneCell_ne_top p) (cover_of_mem Sec_hW Sec_cone hcov)
    (fun h => h.elim hpK hsep)

/-- Sweep, lone cell, strictly. -/
theorem sweep_lone_lt {p q : Point} (hp : p ∈ slab) (hpK : p ∉ cone)
    (hcov : q ∈ cone ∪ sweep p) (hsep : p ∉ sweep q) :
    volume (unionRule sweep {q}) < volume (unionRule sweep {p}) := by
  rw [unionRule_singleton, unionRule_singleton]
  exact lone_volume_lt (convex_sweep p) hpK (mem_sweep_self hp)
    (fun x hx _ => cone_subset_sweep p hx) (isClosed_cone_union_sweep q)
    (sweep_oneCell_ne_top hp) (cover_of_mem sweep_hW sweep_cone' hcov)
    (fun h => h.elim hpK hsep)

/-- Gap form of a strict volume comparison (the gap is the drawn volume less the cone's). -/
lemma unionGap_lt_of_volume_lt {W : Point → Set Point} {X Y : Set Point}
    (hfin : volume (unionRule W Y) ≠ ⊤) (h : volume (unionRule W X) < volume (unionRule W Y)) :
    unionGap W X < unionGap W Y := by
  unfold unionGap
  linarith [ENNReal.toReal_strict_mono hfin h]

lemma unionGap_le_of_subset {W : Point → Set Point} {X Y : Set Point}
    (hfin : volume (unionRule W Y) ≠ ⊤) (h : unionRule W X ⊆ unionRule W Y) :
    unionGap W X ≤ unionGap W Y := by
  unfold unionGap
  linarith [ENNReal.toReal_mono hfin (measure_mono h)]

lemma shadowOf_single_ne_top {p : Point} (hp : p ∈ slab) :
    volume (unionRule shadowOf {p}) ≠ ⊤ := by
  rw [unionRule_singleton]; exact shadowOf_oneCell_ne_top hp

lemma Sec_single_ne_top (p : Point) : volume (unionRule Sec {p}) ≠ ⊤ := by
  rw [unionRule_singleton]; exact Sec_oneCell_ne_top p

lemma sweep_single_ne_top {p : Point} (hp : p ∈ slab) : volume (unionRule sweep {p}) ≠ ⊤ := by
  rw [unionRule_singleton]; exact sweep_oneCell_ne_top hp

/-! ### Three separation criteria -/

/-- **Tilt separation.** At one direction, a cell of strictly larger tilt from A lies outside the
region of a cell of smaller tilt, for every drawing that respects the cone's tangent half-spaces
(`TanClosed`: tent, sector and sweep). The half-space used touches the cone along the cell's
generator and passes through the smaller-tilt cell. -/
theorem not_mem_of_tanTilt_lt {W : Point → Set Point} (hW : TanClosed W) {P Q : Place}
    (hP : IsCell P) (hQ : IsCell Q) (hdir : P.direction = Q.direction)
    (h : Cells.tanTilt P < Cells.tanTilt Q) : toPoint Q ∉ W (toPoint P) := by
  intro hmem
  have hr := hP.axisDist_pos
  have hdP := hP.depth_pos
  have hdQ := hQ.depth_pos
  set u := dirVec P.direction with hu
  have hu1 : ‖u‖ = 1 := norm_dirVec _
  have huu : inner ℝ u u = (1 : ℝ) := by rw [real_inner_self_eq_norm_sq, hu1]; norm_num
  set n : Plane := ((1 - P.height) / P.axisDist) • u with hn
  have hnn : ‖n‖ ≤ 1 := by
    rw [hn, norm_smul, hu1, mul_one, Real.norm_of_nonneg (div_nonneg hdP.le hr.le),
      div_le_one hr]
    exact hP.depth_le_axisDist
  have hPin : toPoint P ∈ tanHalf n := by
    show inner ℝ n (toPoint P).1 + (toPoint P).2 ≤ 1
    rw [toPoint_fst, toPoint_snd, hn, ← hu, real_inner_smul_left, real_inner_smul_right, huu]
    field_simp
    linarith
  have hQin := hW (toPoint P) n hnn hPin hmem
  change inner ℝ n (toPoint Q).1 + (toPoint Q).2 ≤ 1 at hQin
  rw [toPoint_fst, toPoint_snd, hn, ← hdir, ← hu, real_inner_smul_left, real_inner_smul_right,
    huu, mul_one] at hQin
  unfold Cells.tanTilt at h
  rw [div_lt_div_iff₀ hdP hdQ] at h
  have h2 : (1 - P.height) / P.axisDist * Q.axisDist * P.axisDist =
      (1 - P.height) * Q.axisDist := by field_simp
  nlinarith

/-- ADDED (encoding choice, adopts nothing): the linear functional `⟨u, y.1⟩ + y.2`; along a
cell's own direction `u` it reads `1 + departure` at the cell's point. -/
def depFun (u : Plane) (y : Point) : ℝ := inner ℝ u y.1 + y.2

lemma depFun_toPoint (P : Place) : depFun (dirVec P.direction) (toPoint P) = 1 + P.departure := by
  unfold depFun
  rw [toPoint_fst, toPoint_snd, real_inner_smul_right, real_inner_self_eq_norm_sq, norm_dirVec,
    axisDist_split]
  ring

lemma depFun_cone {u : Plane} (hu : ‖u‖ ≤ 1) {y : Point} (hy : y ∈ cone) : depFun u y ≤ 1 := by
  unfold depFun
  have h1 : inner ℝ u y.1 ≤ ‖u‖ * ‖y.1‖ := real_inner_le_norm u y.1
  have h2 : ‖u‖ * ‖y.1‖ ≤ ‖y.1‖ := mul_le_of_le_one_left (norm_nonneg _) hu
  linarith [hy.2.2]

lemma convex_depFun_le (u : Plane) (c : ℝ) : Convex ℝ {y : Point | depFun u y ≤ c} := by
  intro x hx y hy a b ha hb hab
  change inner ℝ u x.1 + x.2 ≤ c at hx
  change inner ℝ u y.1 + y.2 ≤ c at hy
  show inner ℝ u (a • x.1 + b • y.1) + (a * x.2 + b * y.2) ≤ c
  rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]
  have e : a * inner ℝ u x.1 + b * inner ℝ u y.1 + (a * x.2 + b * y.2) =
      a * (inner ℝ u x.1 + x.2) + b * (inner ℝ u y.1 + y.2) := by ring
  rw [e]
  have hc : c = a * c + b * c := by rw [← add_mul, hab, one_mul]
  nlinarith [mul_le_mul_of_nonneg_left hx ha, mul_le_mul_of_nonneg_left hy hb]

/-- The tent of `q` lies below `q`'s level of `depFun u`, when that level is at least 1. -/
lemma shadowOf_depFun_le {u : Plane} (hu : ‖u‖ ≤ 1) {q : Point} (hq : 1 ≤ depFun u q) :
    ∀ y ∈ shadowOf q, depFun u y ≤ depFun u q :=
  fun _ hy => shadowOf_subset_of_convex (convex_depFun_le u (depFun u q))
    (show depFun u q ≤ depFun u q from le_refl _)
    (fun _ hx => (depFun_cone hu hx).trans hq) hy

/-- The sweep of `q` lies below `q`'s level of `depFun u`, when that level is at least 1. -/
lemma sweep_depFun_le {u : Plane} (hu : ‖u‖ ≤ 1) {q : Point} (hq : 1 ≤ depFun u q) :
    ∀ y ∈ sweep q, depFun u y ≤ depFun u q := by
  rintro y ⟨-, t, ⟨ht0, ht1⟩, hyt⟩
  unfold depFun at hq ⊢
  have h1 : inner ℝ u (y.1 - t • q.1) ≤ ‖y.1 - t • q.1‖ := by
    calc inner ℝ u (y.1 - t • q.1) ≤ ‖u‖ * ‖y.1 - t • q.1‖ := real_inner_le_norm _ _
      _ ≤ ‖y.1 - t • q.1‖ := mul_le_of_le_one_left (norm_nonneg _) hu
  have e : inner ℝ u y.1 = inner ℝ u (y.1 - t • q.1) + t * inner ℝ u q.1 := by
    rw [inner_sub_right, real_inner_smul_right]; ring
  have h2 : 0 ≤ (1 - t) * (inner ℝ u q.1 + q.2 - 1) :=
    mul_nonneg (by linarith) (by linarith)
  nlinarith

/-- **Departure separation** (tent). At one direction, a cell of strictly larger departure lies
outside the tent of a cell of smaller departure. -/
theorem not_mem_shadowOf_of_dep_lt {P Q : Place} (hQ : IsCell Q)
    (hdir : P.direction = Q.direction) (h : Q.departure < P.departure) :
    toPoint P ∉ shadowOf (toPoint Q) := by
  intro hmem
  have hu : ‖dirVec Q.direction‖ ≤ 1 := (norm_dirVec _).le
  have hq : 1 ≤ depFun (dirVec Q.direction) (toPoint Q) := by
    rw [depFun_toPoint]; linarith [hQ.dep_nonneg]
  have := shadowOf_depFun_le hu hq _ hmem
  rw [depFun_toPoint, ← hdir, depFun_toPoint] at this
  linarith

/-- **Departure separation** (sweep). -/
theorem not_mem_sweep_of_dep_lt {P Q : Place} (hQ : IsCell Q)
    (hdir : P.direction = Q.direction) (h : Q.departure < P.departure) :
    toPoint P ∉ sweep (toPoint Q) := by
  intro hmem
  have hu : ‖dirVec Q.direction‖ ≤ 1 := (norm_dirVec _).le
  have hq : 1 ≤ depFun (dirVec Q.direction) (toPoint Q) := by
    rw [depFun_toPoint]; linarith [hQ.dep_nonneg]
  have := sweep_depFun_le hu hq _ hmem
  rw [depFun_toPoint, ← hdir, depFun_toPoint] at this
  linarith

/-- **Distance separation** (sector): a point farther from A than `q` is outside `q`'s sector. -/
theorem not_mem_Sec_of_distA_lt {p q : Point} (h : distA q < distA p) : p ∉ Sec q :=
  fun hm => not_le.2 h hm.2.2

/-- The tangent half-space through a cell along its own generator: its normal. -/
lemma tanHalf_tilt {P Q : Place} (hP : IsCell P) (hQ : IsCell Q) (hdir : P.direction = Q.direction) :
    ‖((1 - P.height) / P.axisDist) • dirVec P.direction‖ ≤ 1 ∧
    toPoint P ∈ tanHalf (((1 - P.height) / P.axisDist) • dirVec P.direction) ∧
    (Cells.tanTilt P < Cells.tanTilt Q →
      toPoint Q ∉ tanHalf (((1 - P.height) / P.axisDist) • dirVec P.direction)) := by
  have hr := hP.axisDist_pos
  have hdP := hP.depth_pos
  have hdQ := hQ.depth_pos
  set u := dirVec P.direction with hu
  have hu1 : ‖u‖ = 1 := norm_dirVec _
  have huu : inner ℝ u u = (1 : ℝ) := by rw [real_inner_self_eq_norm_sq, hu1]; norm_num
  refine ⟨?_, ?_, ?_⟩
  · rw [norm_smul, hu1, mul_one, Real.norm_of_nonneg (div_nonneg hdP.le hr.le), div_le_one hr]
    exact hP.depth_le_axisDist
  · show inner ℝ (((1 - P.height) / P.axisDist) • u) (toPoint P).1 + (toPoint P).2 ≤ 1
    rw [toPoint_fst, toPoint_snd, ← hu, real_inner_smul_left, real_inner_smul_right, huu]
    field_simp
    linarith
  · intro h hQin
    change inner ℝ (((1 - P.height) / P.axisDist) • u) (toPoint Q).1 + (toPoint Q).2 ≤ 1 at hQin
    rw [toPoint_fst, toPoint_snd, ← hdir, ← hu, real_inner_smul_left, real_inner_smul_right,
      huu, mul_one] at hQin
    unfold Cells.tanTilt at h
    rw [div_lt_div_iff₀ hdP hdQ] at h
    have h2 : (1 - P.height) / P.axisDist * Q.axisDist * P.axisDist =
        (1 - P.height) * Q.axisDist := by field_simp
    nlinarith

lemma isClosed_tanHalf (n : Plane) : IsClosed (tanHalf n) :=
  isClosed_le ((continuous_const.inner continuous_fst).add continuous_snd) continuous_const

/-- ADDED (encoding choice, adopts nothing): the neighbour cell of a tilt-raising move, at the old
cell's height and direction, pushed outward to the axis distance halfway between the old cell's
and the one whose tilt equals the new cell's. -/
def tiltNb (P Q : Place) : Place where
  height := P.height
  direction := P.direction
  axisDist := (P.axisDist + (1 - P.height) * Cells.tanTilt Q) / 2
  height_mem := P.height_mem
  dist_nonneg := by
    unfold Cells.tanTilt
    have := P.dist_nonneg
    have h1 : 0 ≤ 1 - P.height := sub_nonneg.2 P.height_mem.2
    have h2 : 0 ≤ Q.axisDist / (1 - Q.height) :=
      div_nonneg Q.dist_nonneg (sub_nonneg.2 Q.height_mem.2)
    nlinarith [mul_nonneg h1 h2]

/-- **With company, a tilt-raising move can raise, beside a genuine cell.** For a drawing that
respects the tangent half-spaces and holds a cell in the region of the cell pushed outward
(tent, sector, sweep), if the move takes cell `P` to cell `Q` at the same direction with strictly
larger tilt and `Q` off the surface, the neighbour `O = tiltNb P Q` is a cell, at `P`'s height
and direction, distinct from both, and with `O` held fixed the move strictly raises the drawn
volume. -/
theorem canRaise_of_tilt_lt {W : Point → Set Point} (hT : TanClosed W)
    (hWh : ∀ p q, q ∈ W p → W q ⊆ cone ∪ W p) (hcl : ∀ o, IsClosed (cone ∪ W o))
    (hfin : ∀ o ∈ slab, volume (cone ∪ W o) ≠ ⊤)
    (hpush : ∀ ε : ℝ, 0 ≤ ε → ∀ p ∈ slab, p ∈ W (push ε p))
    (hconv : ∀ x, Convex ℝ (W x)) (hself : ∀ x ∈ slab, x ∈ W x)
    (hcone : ∀ x, ∀ y ∈ cone, dsq y ≤ dsq x → y ∈ W x)
    {P Q : Place} (hP : IsCell P) (hQ : IsCell Q) (hdir : P.direction = Q.direction)
    (htilt : Cells.tanTilt P < Cells.tanTilt Q) (hQd : 0 < Q.departure) :
    IsCell (tiltNb P Q) ∧ (tiltNb P Q).height = P.height ∧
    (tiltNb P Q).direction = P.direction ∧
    toPoint (tiltNb P Q) ≠ toPoint P ∧ toPoint (tiltNb P Q) ≠ toPoint Q ∧
    volume (unionRule W (insert (toPoint P) {toPoint (tiltNb P Q)})) <
      volume (unionRule W (insert (toPoint Q) {toPoint (tiltNb P Q)})) := by
  set O := tiltNb P Q with hO
  have hr := hP.axisDist_pos
  have hdP := hP.depth_pos
  have hlt : P.axisDist < (1 - P.height) * Cells.tanTilt Q := by
    have : Cells.tanTilt P * (1 - P.height) = P.axisDist := by
      unfold Cells.tanTilt; field_simp
    nlinarith
  have hm1 : P.axisDist < O.axisDist := by show _ < (_ + _) / 2; linarith
  have hm2 : O.axisDist < (1 - P.height) * Cells.tanTilt Q := by show (_ + _) / 2 < _; linarith
  have hOcell : IsCell O :=
    ⟨⟨show coneRadius P.height ≤ O.axisDist by
        unfold coneRadius; linarith [hP.depth_le_axisDist],
      fun h => absurd h.1 (ne_of_lt hP.2)⟩, hP.2⟩
  have hOtiltP : Cells.tanTilt P < Cells.tanTilt O := by
    unfold Cells.tanTilt; exact div_lt_div_of_pos_right hm1 hdP
  have hOtiltQ : Cells.tanTilt O < Cells.tanTilt Q := by
    show O.axisDist / (1 - P.height) < _
    rw [div_lt_iff₀ hdP]; linarith
  -- O is the push of P
  set ε := O.axisDist / P.axisDist - 1 with hε
  have hε0 : 0 ≤ ε := by rw [hε, sub_nonneg, le_div_iff₀ hr]; linarith
  have hpushO : toPoint O = push ε (toPoint P) := by
    apply Prod.ext
    · show O.axisDist • dirVec P.direction = (1 + ε) • (P.axisDist • dirVec P.direction)
      rw [smul_smul, hε]; congr 1; field_simp; ring
    · rfl
  have hpO : toPoint P ∈ W (toPoint O) := by
    rw [hpushO]; exact hpush ε hε0 _ (toPoint_mem_slab P)
  obtain ⟨hn, hOin, hsepQ⟩ := tanHalf_tilt hOcell hQ (show P.direction = Q.direction from hdir)
  have hQout := hsepQ hOtiltQ
  have hregion : cone ∪ W (toPoint O) ⊆ tanHalf (((1 - O.height) / O.axisDist) •
      dirVec O.direction) :=
    Set.union_subset (cone_subset_tanHalf hn) (hT _ _ hn hOin)
  have hQK : toPoint Q ∉ cone := hQ.not_mem_cone_iff.2 hQd
  refine ⟨hOcell, rfl, rfl, ?_, ?_, ?_⟩
  · intro he
    have := congrArg (fun x : Point => ‖x.1‖) he
    simp only [norm_toPoint_fst] at this
    linarith
  · intro he; exact hQout (he ▸ hOin)
  · refine volume_lt_of_separated (hWh _ _ hpO) (hcl _).measurableSet
      (hfin _ (toPoint_mem_slab O)) ?_
    have hV := volume_pos_near (hconv (toPoint Q)) hQK (hself _ (toPoint_mem_slab Q))
      (hcone (toPoint Q)) (isClosed_tanHalf _).isOpen_compl hQout
    exact lt_of_lt_of_le hV (measure_mono fun x hx => ⟨hx.1, fun h => hx.2 (hregion h)⟩)

/-- The tent satisfies the hypotheses of `canRaise_of_tilt_lt`. -/
theorem shadowOf_canRaise_of_tilt_lt {P Q : Place} (hP : IsCell P) (hQ : IsCell Q)
    (hdir : P.direction = Q.direction) (htilt : Cells.tanTilt P < Cells.tanTilt Q)
    (hQd : 0 < Q.departure) :
    IsCell (tiltNb P Q) ∧ (tiltNb P Q).height = P.height ∧
    (tiltNb P Q).direction = P.direction ∧
    toPoint (tiltNb P Q) ≠ toPoint P ∧ toPoint (tiltNb P Q) ≠ toPoint Q ∧
    volume (unionRule shadowOf (insert (toPoint P) {toPoint (tiltNb P Q)})) <
      volume (unionRule shadowOf (insert (toPoint Q) {toPoint (tiltNb P Q)})) :=
  canRaise_of_tilt_lt shadowOf_tanClosed shadowOf_hW isClosed_cone_union_shadowOf
    (fun _ ho => shadowOf_oneCell_ne_top ho) (fun _ hε _ hp => mem_shadowOf_push hε hp)
    (fun _ => convex_convexHull ℝ _) (fun x _ => mem_shadowOf_self x)
    (fun x _ hy _ => cone_subset_shadowOf x hy) hP hQ hdir htilt hQd

/-- The sector satisfies the hypotheses of `canRaise_of_tilt_lt`. -/
theorem Sec_canRaise_of_tilt_lt {P Q : Place} (hP : IsCell P) (hQ : IsCell Q)
    (hdir : P.direction = Q.direction) (htilt : Cells.tanTilt P < Cells.tanTilt Q)
    (hQd : 0 < Q.departure) :
    IsCell (tiltNb P Q) ∧ (tiltNb P Q).height = P.height ∧
    (tiltNb P Q).direction = P.direction ∧
    toPoint (tiltNb P Q) ≠ toPoint P ∧ toPoint (tiltNb P Q) ≠ toPoint Q ∧
    volume (unionRule Sec (insert (toPoint P) {toPoint (tiltNb P Q)})) <
      volume (unionRule Sec (insert (toPoint Q) {toPoint (tiltNb P Q)})) :=
  canRaise_of_tilt_lt Sec_tanClosed Sec_hW isClosed_cone_union_Sec
    (fun o _ => Sec_oneCell_ne_top o) (fun _ hε _ hp => mem_Sec_push hε hp)
    (fun x => convex_Sec x) (fun _ hx => mem_Sec_self hx) Sec_cone_near hP hQ hdir htilt hQd

/-- The sweep satisfies the hypotheses of `canRaise_of_tilt_lt`. -/
theorem sweep_canRaise_of_tilt_lt {P Q : Place} (hP : IsCell P) (hQ : IsCell Q)
    (hdir : P.direction = Q.direction) (htilt : Cells.tanTilt P < Cells.tanTilt Q)
    (hQd : 0 < Q.departure) :
    IsCell (tiltNb P Q) ∧ (tiltNb P Q).height = P.height ∧
    (tiltNb P Q).direction = P.direction ∧
    toPoint (tiltNb P Q) ≠ toPoint P ∧ toPoint (tiltNb P Q) ≠ toPoint Q ∧
    volume (unionRule sweep (insert (toPoint P) {toPoint (tiltNb P Q)})) <
      volume (unionRule sweep (insert (toPoint Q) {toPoint (tiltNb P Q)})) :=
  canRaise_of_tilt_lt sweep_tanClosed sweep_hW isClosed_cone_union_sweep
    (fun _ ho => sweep_oneCell_ne_top ho) (fun _ hε _ hp => mem_sweep_push hε hp)
    (fun x => convex_sweep x) (fun _ hx => mem_sweep_self hx)
    (fun x _ hy _ => cone_subset_sweep x hy) hP hQ hdir htilt hQd

/-! ## M1. Slide in: same height, same direction, departure multiplied by `k` -/

/-- ADDED (encoding choice, adopts nothing): **M1**, the cell slides horizontally toward the axis
(or, for `k = 1`, stays), keeping height and direction, its departure multiplied by `k ∈ [0,1]`:
`axisDist' = (1 − h) + k·d`. -/
def mvSlide (P : Place) (k : ℝ) (hk : k ∈ Set.Icc (0 : ℝ) 1) : Place where
  height := P.height
  direction := P.direction
  axisDist := (1 - P.height) + k * P.departure
  height_mem := P.height_mem
  dist_nonneg := by
    have h1 := P.height_mem.2
    have h2 := P.dist_nonneg
    unfold Place.departure coneRadius
    nlinarith [mul_nonneg hk.1 h2, mul_nonneg (sub_nonneg.2 hk.2) (sub_nonneg.2 h1)]

section M1
variable {P : Place} {k : ℝ} {hk : k ∈ Set.Icc (0 : ℝ) 1}

@[simp] lemma mvSlide_height : (mvSlide P k hk).height = P.height := rfl
@[simp] lemma mvSlide_direction : (mvSlide P k hk).direction = P.direction := rfl

theorem mvSlide_departure : (mvSlide P k hk).departure = k * P.departure := by
  show (1 - P.height) + k * P.departure - coneRadius P.height = _
  unfold coneRadius; ring

/-- (a) **Domain.** A slid cell is still a cell, for every `k ∈ [0, 1]`. -/
theorem mvSlide_isCell (hP : IsCell P) : IsCell (mvSlide P k hk) := by
  refine ⟨⟨?_, fun h => absurd h.1 (ne_of_lt hP.2)⟩, hP.2⟩
  show coneRadius P.height ≤ (1 - P.height) + k * P.departure
  unfold coneRadius
  nlinarith [mul_nonneg hk.1 hP.dep_nonneg]

theorem mvSlide_relDep : relDep (mvSlide P k hk) = k * relDep P := by
  unfold relDep; rw [mvSlide_departure, mvSlide_height, mul_div_assoc]

end M1

/-- ADDED (encoding choice, adopts nothing): `n` successive slides by the same factor `k`. -/
def mvSlideIter (P : Place) (k : ℝ) (hk : k ∈ Set.Icc (0 : ℝ) 1) : ℕ → Place
  | 0 => P
  | n + 1 => mvSlide (mvSlideIter P k hk n) k hk

section M1iter
variable {P : Place} {k : ℝ} {hk : k ∈ Set.Icc (0 : ℝ) 1}

theorem mvSlideIter_height (n : ℕ) : (mvSlideIter P k hk n).height = P.height := by
  induction n with
  | zero => rfl
  | succ n ih => exact ih

theorem mvSlideIter_direction (n : ℕ) : (mvSlideIter P k hk n).direction = P.direction := by
  induction n with
  | zero => rfl
  | succ n ih => exact ih

theorem mvSlideIter_departure (n : ℕ) :
    (mvSlideIter P k hk n).departure = k ^ n * P.departure := by
  induction n with
  | zero => simp [mvSlideIter]
  | succ n ih =>
    show (mvSlide (mvSlideIter P k hk n) k hk).departure = _
    rw [mvSlide_departure, ih]; ring

theorem mvSlideIter_isCell (hP : IsCell P) (n : ℕ) : IsCell (mvSlideIter P k hk n) := by
  induction n with
  | zero => exact hP
  | succ n ih => exact mvSlide_isCell ih

/-- (a) **The H1-style positivity.** A multiplicative slide with `k > 0` keeps a positive
departure positive after any finite number of steps (it is `kⁿ·d`); height and direction never
change. -/
theorem mvSlideIter_departure_pos (hk0 : 0 < k) (hd : 0 < P.departure) (n : ℕ) :
    0 < (mvSlideIter P k hk n).departure := by
  rw [mvSlideIter_departure]; positivity

end M1iter

/-! ### Monotone transfer from relative departure (non-strict forms) -/

theorem share_le_of_relDep_le {P Q : Place} (hP : IsCell P) (hQ : IsCell Q)
    (h : relDep P ≤ relDep Q) : iotaE {toPoint P} ≤ iotaE {toPoint Q} := by
  rcases h.lt_or_eq with h | h
  · exact (share_lt_of_relDep_lt hP hQ h).le
  · exact (share_eq_of_relDep_eq hP hQ h).le

theorem halfWidth_le_of_relDep_le {P Q : Place} (hP : IsCell P) (hQ : IsCell Q)
    (h : relDep P ≤ relDep Q) : halfWidth (toPoint P) ≤ halfWidth (toPoint Q) := by
  rcases h.lt_or_eq with h | h
  · exact (halfWidth_lt_of_relDep_lt hP hQ h).le
  · exact (halfWidth_eq_of_relDep_eq hP hQ h).le

theorem tanTilt_le_of_relDep_le {P Q : Place} (hP : IsCell P) (hQ : IsCell Q)
    (h : relDep P ≤ relDep Q) : Cells.tanTilt P ≤ Cells.tanTilt Q := by
  rw [tanTilt_eq hP, tanTilt_eq hQ]; linarith

section M1b
variable {P : Place} {k : ℝ} {hk : k ∈ Set.Icc (0 : ℝ) 1}

/-- (b) Departure does not rise; it strictly falls when `k < 1` and the cell is off the surface. -/
theorem mvSlide_departure_le (hP : IsCell P) : (mvSlide P k hk).departure ≤ P.departure := by
  rw [mvSlide_departure]; nlinarith [hP.dep_nonneg, hk.2]

theorem mvSlide_departure_lt (hk1 : k < 1) (hd : 0 < P.departure) :
    (mvSlide P k hk).departure < P.departure := by
  rw [mvSlide_departure]; nlinarith

theorem mvSlide_relDep_le (hP : IsCell P) : relDep (mvSlide P k hk) ≤ relDep P := by
  rw [mvSlide_relDep]; nlinarith [hP.relDep_nonneg, hk.2]

theorem mvSlide_relDep_lt (hP : IsCell P) (hk1 : k < 1) (hd : 0 < P.departure) :
    relDep (mvSlide P k hk) < relDep P := by
  rw [mvSlide_relDep]
  have : 0 < relDep P := div_pos hd hP.depth_pos
  nlinarith

/-- (b) Tilt from A does not rise; strictly falls when `k < 1`, `d > 0`. -/
theorem mvSlide_tanTilt_le (hP : IsCell P) : Cells.tanTilt (mvSlide P k hk) ≤ Cells.tanTilt P :=
  tanTilt_le_of_relDep_le (mvSlide_isCell hP) hP (mvSlide_relDep_le hP)

theorem mvSlide_tanTilt_lt (hP : IsCell P) (hk1 : k < 1) (hd : 0 < P.departure) :
    Cells.tanTilt (mvSlide P k hk) < Cells.tanTilt P :=
  tanTilt_lt_of_relDep_lt (mvSlide_isCell hP) hP (mvSlide_relDep_lt hP hk1 hd)

/-- (b) Distance from A does not rise; strictly falls when `k < 1`, `d > 0`. -/
theorem mvSlide_distA_le (hP : IsCell P) :
    distA (toPoint (mvSlide P k hk)) ≤ distA (toPoint P) := by
  rw [distA_toPoint, distA_toPoint]
  apply Real.sqrt_le_sqrt
  have h1 : (mvSlide P k hk).axisDist ≤ P.axisDist := by
    show (1 - P.height) + k * P.departure ≤ P.axisDist
    rw [axisDist_split P]; nlinarith [hP.dep_nonneg, hk.2]
  have h0 := (mvSlide P k hk).dist_nonneg
  simp only [mvSlide_height]
  nlinarith

theorem mvSlide_distA_lt (hk1 : k < 1) (hd : 0 < P.departure) :
    distA (toPoint (mvSlide P k hk)) < distA (toPoint P) := by
  rw [distA_toPoint, distA_toPoint]
  apply Real.sqrt_lt_sqrt (by positivity)
  have h1 : (mvSlide P k hk).axisDist < P.axisDist := by
    show (1 - P.height) + k * P.departure < P.axisDist
    rw [axisDist_split P]; nlinarith
  have h0 := (mvSlide P k hk).dist_nonneg
  simp only [mvSlide_height]
  nlinarith

/-- (b) Half-width does not rise; strictly falls when `k < 1`, `d > 0`. -/
theorem mvSlide_halfWidth_le (hP : IsCell P) :
    halfWidth (toPoint (mvSlide P k hk)) ≤ halfWidth (toPoint P) :=
  halfWidth_le_of_relDep_le (mvSlide_isCell hP) hP (mvSlide_relDep_le hP)

theorem mvSlide_halfWidth_lt (hP : IsCell P) (hk1 : k < 1) (hd : 0 < P.departure) :
    halfWidth (toPoint (mvSlide P k hk)) < halfWidth (toPoint P) :=
  halfWidth_lt_of_relDep_lt (mvSlide_isCell hP) hP (mvSlide_relDep_lt hP hk1 hd)

/-- (c) Interior share does not rise; strictly falls when `k < 1`, `d > 0`. -/
theorem mvSlide_share_le (hP : IsCell P) :
    iotaE {toPoint (mvSlide P k hk)} ≤ iotaE {toPoint P} :=
  share_le_of_relDep_le (mvSlide_isCell hP) hP (mvSlide_relDep_le hP)

theorem mvSlide_share_lt (hP : IsCell P) (hk1 : k < 1) (hd : 0 < P.departure) :
    iotaE {toPoint (mvSlide P k hk)} < iotaE {toPoint P} :=
  share_lt_of_relDep_lt (mvSlide_isCell hP) hP (mvSlide_relDep_lt hP hk1 hd)

/-- The slid point is the mix `k·p + (1 − k)·s` of the cell's point and the surface point at its
height and direction. -/
theorem toPoint_mvSlide :
    toPoint (mvSlide P k hk) = k • toPoint P + (1 - k) • surfPt P := by
  apply Prod.ext
  · show ((1 - P.height) + k * P.departure) • dirVec P.direction =
      k • (P.axisDist • dirVec P.direction) + (1 - k) • ((1 - P.height) • dirVec P.direction)
    rw [smul_smul, smul_smul, ← add_smul, axisDist_split P]
    congr 1; ring
  · show P.height = k * P.height + (1 - k) * P.height
    ring

lemma mvSlide_mem_of_convex {S : Set Point} (hS : Convex ℝ S) (hp : toPoint P ∈ S)
    (hs : surfPt P ∈ S) : toPoint (mvSlide P k hk) ∈ S := by
  rw [toPoint_mvSlide]
  exact hS hp hs hk.1 (sub_nonneg.2 hk.2) (by ring)

/-- M1 is a straight pull toward the cone (#10's `pullTargets`): the slid point lies on the
segment from the cell to the surface point at its height. -/
theorem mvSlide_mem_pullTargets (hP : IsCell P) (hpos : 0 < k * P.departure) :
    toPoint (mvSlide P k hk) ∈ pullTargets (toPoint P) := by
  refine ⟨(mvSlide_isCell hP).not_mem_cone_iff.2 (by rw [mvSlide_departure]; exact hpos),
    surfPt P, surfPt_mem_cone P, k, 1 - k, hk.1, sub_nonneg.2 hk.2, by ring, ?_⟩
  rw [toPoint_mvSlide]

theorem mvSlide_mem_shadowOf : toPoint (mvSlide P k hk) ∈ shadowOf (toPoint P) :=
  mvSlide_mem_of_convex (convex_convexHull ℝ _) (mem_shadowOf_self _)
    (cone_subset_shadowOf _ (surfPt_mem_cone P))

theorem mvSlide_mem_Sec (hP : IsCell P) : toPoint (mvSlide P k hk) ∈ Sec (toPoint P) :=
  mvSlide_mem_of_convex (convex_Sec _) (mem_Sec_self (toPoint_mem_slab P)) (surfPt_mem_Sec hP)

theorem mvSlide_mem_sweep : toPoint (mvSlide P k hk) ∈ sweep (toPoint P) :=
  mvSlide_mem_of_convex (convex_sweep _) (mem_sweep_self (toPoint_mem_slab P))
    (cone_subset_sweep _ (surfPt_mem_cone P))

/-- (d) M1, **tent, with company: never raises.** For any other cells `Y`, the drawn region after
the slide lies inside the drawn region before it. -/
theorem mvSlide_shadowOf_neverRaises (Y : Set Point) :
    unionRule shadowOf (insert (toPoint (mvSlide P k hk)) Y) ⊆
      unionRule shadowOf (insert (toPoint P) Y) :=
  shadowOf_replace_covered (Or.inr mvSlide_mem_shadowOf) Y

/-- (d) M1, **sector, with company: never raises.** (The library's sector counterexample to the
straight pull, `Sec_pull_raises`, pulls diagonally down to the rim; a horizontal slide stays in the
cell's sector.) -/
theorem mvSlide_Sec_neverRaises (hP : IsCell P) (Y : Set Point) :
    unionRule Sec (insert (toPoint (mvSlide P k hk)) Y) ⊆ unionRule Sec (insert (toPoint P) Y) :=
  Sec_replace_covered (Or.inr (mvSlide_mem_Sec hP)) Y

/-- (d) M1, **sweep, with company: never raises.** -/
theorem mvSlide_sweep_neverRaises (Y : Set Point) :
    unionRule sweep (insert (toPoint (mvSlide P k hk)) Y) ⊆
      unionRule sweep (insert (toPoint P) Y) :=
  sweep_replace_covered (Or.inr mvSlide_mem_sweep) Y

/-- (d) M1, **tent, lone cell: strictly lowers** the drawn volume when `k < 1` and `d > 0`. -/
theorem mvSlide_shadowOf_lone_lt (hP : IsCell P) (hk1 : k < 1) (hd : 0 < P.departure) :
    volume (unionRule shadowOf {toPoint (mvSlide P k hk)}) <
      volume (unionRule shadowOf {toPoint P}) :=
  shadowOf_lone_lt (toPoint_mem_slab P) (hP.not_mem_cone_iff.2 hd) (Or.inr mvSlide_mem_shadowOf)
    (not_mem_of_tanTilt_lt shadowOf_tanClosed (mvSlide_isCell hP) hP rfl
      (mvSlide_tanTilt_lt hP hk1 hd))

/-- (d) M1, **sector, lone cell: strictly lowers**. -/
theorem mvSlide_Sec_lone_lt (hP : IsCell P) (hk1 : k < 1) (hd : 0 < P.departure) :
    volume (unionRule Sec {toPoint (mvSlide P k hk)}) < volume (unionRule Sec {toPoint P}) :=
  Sec_lone_lt (toPoint_mem_slab P) (hP.not_mem_cone_iff.2 hd) (Or.inr (mvSlide_mem_Sec hP))
    (not_mem_of_tanTilt_lt Sec_tanClosed (mvSlide_isCell hP) hP rfl
      (mvSlide_tanTilt_lt hP hk1 hd))

/-- (d) M1, **sweep, lone cell: strictly lowers**. -/
theorem mvSlide_sweep_lone_lt (hP : IsCell P) (hk1 : k < 1) (hd : 0 < P.departure) :
    volume (unionRule sweep {toPoint (mvSlide P k hk)}) < volume (unionRule sweep {toPoint P}) :=
  sweep_lone_lt (toPoint_mem_slab P) (hP.not_mem_cone_iff.2 hd) (Or.inr mvSlide_mem_sweep)
    (not_mem_of_tanTilt_lt sweep_tanClosed (mvSlide_isCell hP) hP rfl
      (mvSlide_tanTilt_lt hP hk1 hd))

/-- (d) M1, the three lone-cell gaps strictly fall (gap = drawn volume less the cone's). -/
theorem mvSlide_lone_gaps_lt (hP : IsCell P) (hk1 : k < 1) (hd : 0 < P.departure) :
    unionGap shadowOf {toPoint (mvSlide P k hk)} < unionGap shadowOf {toPoint P} ∧
    unionGap Sec {toPoint (mvSlide P k hk)} < unionGap Sec {toPoint P} ∧
    unionGap sweep {toPoint (mvSlide P k hk)} < unionGap sweep {toPoint P} :=
  ⟨unionGap_lt_of_volume_lt (shadowOf_single_ne_top (toPoint_mem_slab P))
      (mvSlide_shadowOf_lone_lt hP hk1 hd),
    unionGap_lt_of_volume_lt (Sec_single_ne_top _) (mvSlide_Sec_lone_lt hP hk1 hd),
    unionGap_lt_of_volume_lt (sweep_single_ne_top (toPoint_mem_slab P))
      (mvSlide_sweep_lone_lt hP hk1 hd)⟩

end M1b

/-! ## M2. Toward A: along the ray from A, height rises toward 1, direction kept -/

/-- ADDED (encoding choice, adopts nothing): **M2**, the place moved toward A by the factor
`t ∈ [0,1]` (the library's `towardA t` on places): depth below A and distance from the axis both
multiplied by `t`. -/
def mvToward (P : Place) (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) : Place where
  height := 1 - t * (1 - P.height)
  direction := P.direction
  axisDist := t * P.axisDist
  height_mem := by
    have h0 := P.height_mem.1
    have h1 := P.height_mem.2
    constructor
    · nlinarith [mul_le_mul ht.2 (show 1 - P.height ≤ 1 by linarith) (sub_nonneg.2 h1)
        zero_le_one]
    · nlinarith [mul_nonneg ht.1 (sub_nonneg.2 h1)]
  dist_nonneg := mul_nonneg ht.1 P.dist_nonneg

section M2
variable {P : Place} {t : ℝ} {ht : t ∈ Set.Icc (0 : ℝ) 1}

@[simp] lemma mvToward_direction : (mvToward P t ht).direction = P.direction := rfl

/-- M2 on points is the library's `towardA t`. -/
theorem toPoint_mvToward : toPoint (mvToward P t ht) = towardA t (toPoint P) := by
  apply Prod.ext
  · show (t * P.axisDist) • dirVec P.direction = t • (P.axisDist • dirVec P.direction)
    rw [smul_smul]
  · rfl

theorem mvToward_departure : (mvToward P t ht).departure = t * P.departure := by
  show t * P.axisDist - coneRadius (1 - t * (1 - P.height)) = _
  unfold Place.departure coneRadius; ring

/-- (a) **Domain, exact.** A cell moved toward A is a cell exactly when `t > 0` (`t = 0` is A). -/
theorem mvToward_isCell_iff (hP : IsCell P) : IsCell (mvToward P t ht) ↔ 0 < t := by
  constructor
  · intro h
    have h2 : 1 - t * (1 - P.height) < 1 := h.2
    rcases ht.1.lt_or_eq with h0 | h0
    · exact h0
    · rw [← h0] at h2; norm_num at h2
  · intro h0
    have hd := hP.depth_pos
    have hlt : 1 - t * (1 - P.height) < 1 := by nlinarith [mul_pos h0 hd]
    refine ⟨⟨?_, fun h => absurd h.1 (ne_of_lt hlt)⟩, hlt⟩
    show coneRadius (1 - t * (1 - P.height)) ≤ t * P.axisDist
    unfold coneRadius
    nlinarith [mul_le_mul_of_nonneg_left hP.depth_le_axisDist ht.1]

theorem mvToward_relDep (ht0 : 0 < t) : relDep (mvToward P t ht) = relDep P := by
  unfold relDep
  rw [mvToward_departure]
  show t * P.departure / (1 - (1 - t * (1 - P.height))) = _
  rw [show 1 - (1 - t * (1 - P.height)) = t * (1 - P.height) by ring]
  exact mul_div_mul_left _ _ ht0.ne'

/-- (b) Departure is multiplied by `t`: strictly falls when `t < 1` and `d > 0`. -/
theorem mvToward_departure_lt (ht1 : t < 1) (hd : 0 < P.departure) :
    (mvToward P t ht).departure < P.departure := by
  rw [mvToward_departure]; nlinarith

/-- (b) Relative departure, tilt and half-width are unchanged (`t > 0`). -/
theorem mvToward_tanTilt (ht0 : 0 < t) (hP : IsCell P) :
    Cells.tanTilt (mvToward P t ht) = Cells.tanTilt P :=
  tanTilt_eq_of_relDep_eq ((mvToward_isCell_iff hP).2 ht0) hP (mvToward_relDep ht0)

theorem mvToward_halfWidth (ht0 : 0 < t) (hP : IsCell P) :
    halfWidth (toPoint (mvToward P t ht)) = halfWidth (toPoint P) :=
  halfWidth_eq_of_relDep_eq ((mvToward_isCell_iff hP).2 ht0) hP (mvToward_relDep ht0)

/-- (b) Distance from A is multiplied by `t`. -/
theorem mvToward_distA : distA (toPoint (mvToward P t ht)) = t * distA (toPoint P) := by
  rw [toPoint_mvToward]
  unfold distA
  rw [distSq_towardA ht.1, Real.sqrt_mul (sq_nonneg t), Real.sqrt_sq ht.1]

theorem distA_toPoint_pos (hP : IsCell P) : 0 < distA (toPoint P) := by
  rw [distA_toPoint]
  exact Real.sqrt_pos.2 (by nlinarith [hP.axisDist_pos, sq_nonneg (1 - P.height)])

theorem mvToward_distA_lt (hP : IsCell P) (ht1 : t < 1) :
    distA (toPoint (mvToward P t ht)) < distA (toPoint P) := by
  rw [mvToward_distA]; nlinarith [distA_toPoint_pos hP]

/-- (c) **Interior share unchanged**, from `exprInterior_ray`: the carving depends on a cell only
through its direction from A (any place, `t > 0`). -/
theorem mvToward_share (ht0 : 0 < t) : iotaE {toPoint (mvToward P t ht)} = iotaE {toPoint P} := by
  rw [toPoint_mvToward]
  unfold iotaE irv
  rw [exprInterior_ray (toPoint P) (towardA t (toPoint P)) ht0 (fromA_towardA t (toPoint P))]

theorem mvToward_mem_shadowOf : toPoint (mvToward P t ht) ∈ shadowOf (toPoint P) := by
  rw [toPoint_mvToward]
  exact towardA_mem_of_starConvex (starConvex_shadowOf _) (mem_shadowOf_self _) ht.1 ht.2

theorem mvToward_mem_Sec : toPoint (mvToward P t ht) ∈ Sec (toPoint P) := by
  rw [toPoint_mvToward]
  exact towardA_mem_of_starConvex (starConvex_Sec _) (mem_Sec_self (toPoint_mem_slab P)) ht.1 ht.2

theorem mvToward_mem_sweep : toPoint (mvToward P t ht) ∈ sweep (toPoint P) := by
  rw [toPoint_mvToward]
  exact towardA_mem_of_starConvex (starConvex_sweep _) (mem_sweep_self (toPoint_mem_slab P))
    ht.1 ht.2

/-- (d) M2, **tent, with company: never raises** (any other cells `Y`). -/
theorem mvToward_shadowOf_neverRaises (Y : Set Point) :
    unionRule shadowOf (insert (toPoint (mvToward P t ht)) Y) ⊆
      unionRule shadowOf (insert (toPoint P) Y) :=
  shadowOf_replace_covered (Or.inr mvToward_mem_shadowOf) Y

/-- (d) M2, **sector, with company: never raises**. -/
theorem mvToward_Sec_neverRaises (Y : Set Point) :
    unionRule Sec (insert (toPoint (mvToward P t ht)) Y) ⊆ unionRule Sec (insert (toPoint P) Y) :=
  Sec_replace_covered (Or.inr mvToward_mem_Sec) Y

/-- (d) M2, **sweep, with company: never raises**. -/
theorem mvToward_sweep_neverRaises (Y : Set Point) :
    unionRule sweep (insert (toPoint (mvToward P t ht)) Y) ⊆
      unionRule sweep (insert (toPoint P) Y) :=
  sweep_replace_covered (Or.inr mvToward_mem_sweep) Y

/-- (d) M2, **tent, lone cell: strictly lowers** (`0 < t < 1`, `d > 0`). -/
theorem mvToward_shadowOf_lone_lt (hP : IsCell P) (ht0 : 0 < t) (ht1 : t < 1)
    (hd : 0 < P.departure) :
    volume (unionRule shadowOf {toPoint (mvToward P t ht)}) <
      volume (unionRule shadowOf {toPoint P}) :=
  shadowOf_lone_lt (toPoint_mem_slab P) (hP.not_mem_cone_iff.2 hd) (Or.inr mvToward_mem_shadowOf)
    (not_mem_shadowOf_of_dep_lt ((mvToward_isCell_iff hP).2 ht0) rfl
      (mvToward_departure_lt ht1 hd))

/-- (d) M2, **sector, lone cell: strictly lowers**, at any distance from A (the library's
`sector_gap_towardA_lt` needs distance at most 1). -/
theorem mvToward_Sec_lone_lt (hP : IsCell P) (ht1 : t < 1) (hd : 0 < P.departure) :
    volume (unionRule Sec {toPoint (mvToward P t ht)}) < volume (unionRule Sec {toPoint P}) :=
  Sec_lone_lt (toPoint_mem_slab P) (hP.not_mem_cone_iff.2 hd) (Or.inr mvToward_mem_Sec)
    (not_mem_Sec_of_distA_lt (mvToward_distA_lt hP ht1))

/-- (d) M2, **sweep, lone cell: strictly lowers**. -/
theorem mvToward_sweep_lone_lt (hP : IsCell P) (ht0 : 0 < t) (ht1 : t < 1)
    (hd : 0 < P.departure) :
    volume (unionRule sweep {toPoint (mvToward P t ht)}) < volume (unionRule sweep {toPoint P}) :=
  sweep_lone_lt (toPoint_mem_slab P) (hP.not_mem_cone_iff.2 hd) (Or.inr mvToward_mem_sweep)
    (not_mem_sweep_of_dep_lt ((mvToward_isCell_iff hP).2 ht0) rfl
      (mvToward_departure_lt ht1 hd))

theorem mvToward_lone_gaps_lt (hP : IsCell P) (ht0 : 0 < t) (ht1 : t < 1)
    (hd : 0 < P.departure) :
    unionGap shadowOf {toPoint (mvToward P t ht)} < unionGap shadowOf {toPoint P} ∧
    unionGap Sec {toPoint (mvToward P t ht)} < unionGap Sec {toPoint P} ∧
    unionGap sweep {toPoint (mvToward P t ht)} < unionGap sweep {toPoint P} :=
  ⟨unionGap_lt_of_volume_lt (shadowOf_single_ne_top (toPoint_mem_slab P))
      (mvToward_shadowOf_lone_lt hP ht0 ht1 hd),
    unionGap_lt_of_volume_lt (Sec_single_ne_top _) (mvToward_Sec_lone_lt hP ht1 hd),
    unionGap_lt_of_volume_lt (sweep_single_ne_top (toPoint_mem_slab P))
      (mvToward_sweep_lone_lt hP ht0 ht1 hd)⟩

/-- Library anchor restated on places (`sector_gap_towardA`): within distance 1 of A, the lone
sector gap is multiplied by exactly `t³`. -/
theorem mvToward_sector_gap_cube (ht0 : 0 < t) (hD : P.axisDist ^ 2 + (1 - P.height) ^ 2 ≤ 1) :
    gapOf sectorCl {toPoint (mvToward P t ht)} = t ^ 3 * gapOf sectorCl {toPoint P} := by
  rw [toPoint_mvToward]
  exact sector_gap_towardA (toPoint_mem_slab P) (by rw [norm_toPoint_fst, toPoint_snd]; exact hD)
    ht0 ht.2

/-- Library anchor restated on places (`hull_gap_towardA_bracket`, the hull as a witness rule):
the lone hull gap after the move lies between `t³` times and once the gap before. -/
theorem mvToward_hull_gap_bracket (ht0 : 0 < t) :
    t ^ 3 * gapOf (convexHull ℝ) {toPoint P} ≤ gapOf (convexHull ℝ) {toPoint (mvToward P t ht)} ∧
      gapOf (convexHull ℝ) {toPoint (mvToward P t ht)} ≤ gapOf (convexHull ℝ) {toPoint P} := by
  rw [toPoint_mvToward]
  exact hull_gap_towardA_bracket (toPoint_mem_slab P) ht0 ht.2

end M2

/-! ## M3. Straight down: same distance from the axis and direction, height lowered -/

/-- ADDED (encoding choice, adopts nothing): **M3**, the place lowered straight down to height
`h' ∈ [0, h]`, keeping distance from the axis and direction (the library's "down" move). -/
def mvDown (P : Place) (h' : ℝ) (h0 : 0 ≤ h') (hh : h' ≤ P.height) : Place where
  height := h'
  direction := P.direction
  axisDist := P.axisDist
  height_mem := ⟨h0, hh.trans P.height_mem.2⟩
  dist_nonneg := P.dist_nonneg

section M3
variable {P : Place} {h' : ℝ} {h0 : 0 ≤ h'} {hh : h' ≤ P.height}

/-- M3 on points: same horizontal part, new height. -/
theorem toPoint_mvDown : toPoint (mvDown P h' h0 hh) = ((toPoint P).1, h') := rfl

theorem mvDown_departure : (mvDown P h' h0 hh).departure = P.departure - (P.height - h') := by
  show P.axisDist - coneRadius h' = _
  unfold Place.departure coneRadius; ring

/-- (a) **Domain, exact.** Lowering keeps a cell a cell exactly when it does not sink into the
cone: `1 − h' ≤ axisDist`, i.e. the drop is at most the departure. -/
theorem mvDown_isCell_iff (hP : IsCell P) :
    IsCell (mvDown P h' h0 hh) ↔ 1 - h' ≤ P.axisDist := by
  have hlt : h' < 1 := lt_of_le_of_lt hh hP.2
  constructor
  · intro h; exact h.1.1
  · intro h
    exact ⟨⟨h, fun h1 => absurd h1.1 (ne_of_lt hlt)⟩, hlt⟩

theorem mvDown_isCell_iff' (hP : IsCell P) :
    IsCell (mvDown P h' h0 hh) ↔ P.height - h' ≤ P.departure := by
  rw [mvDown_isCell_iff hP, axisDist_split P]; constructor <;> intro h <;> linarith

/-- (b) Departure falls by the drop (the cone is wider lower down); strictly when `h' < h`. -/
theorem mvDown_departure_lt (hlt : h' < P.height) :
    (mvDown P h' h0 hh).departure < P.departure := by
  rw [mvDown_departure]; linarith

/-- (b) Tilt from A strictly falls when `h' < h`. -/
theorem mvDown_tanTilt_lt (hP : IsCell P) (hlt : h' < P.height) :
    Cells.tanTilt (mvDown P h' h0 hh) < Cells.tanTilt P := by
  unfold Cells.tanTilt
  show P.axisDist / (1 - h') < P.axisDist / (1 - P.height)
  exact div_lt_div_of_pos_left hP.axisDist_pos hP.depth_pos (by linarith)

/-- (b) Relative departure strictly falls when `h' < h` (for a lowered place that is a cell). -/
theorem mvDown_relDep_lt (hP : IsCell P) (hQ : IsCell (mvDown P h' h0 hh)) (hlt : h' < P.height) :
    relDep (mvDown P h' h0 hh) < relDep P := by
  have := mvDown_tanTilt_lt (h0 := h0) (hh := hh) hP hlt
  rw [tanTilt_eq hQ, tanTilt_eq hP] at this; linarith

theorem mvDown_halfWidth_lt (hP : IsCell P) (hQ : IsCell (mvDown P h' h0 hh))
    (hlt : h' < P.height) : halfWidth (toPoint (mvDown P h' h0 hh)) < halfWidth (toPoint P) :=
  halfWidth_lt_of_relDep_lt hQ hP (mvDown_relDep_lt hP hQ hlt)

/-- (c) Interior share strictly falls when `h' < h`. -/
theorem mvDown_share_lt (hP : IsCell P) (hQ : IsCell (mvDown P h' h0 hh)) (hlt : h' < P.height) :
    iotaE {toPoint (mvDown P h' h0 hh)} < iotaE {toPoint P} :=
  share_lt_of_relDep_lt hQ hP (mvDown_relDep_lt hP hQ hlt)

/-- (b) Distance from A strictly rises when `h' < h`. -/
theorem mvDown_distA_gt (hP : IsCell P) (hlt : h' < P.height) :
    distA (toPoint P) < distA (toPoint (mvDown P h' h0 hh)) := by
  rw [distA_toPoint, distA_toPoint]
  apply Real.sqrt_lt_sqrt (by positivity)
  show P.axisDist ^ 2 + (1 - P.height) ^ 2 < P.axisDist ^ 2 + (1 - h') ^ 2
  have := hP.depth_pos
  nlinarith

theorem mvDown_mem_sweep : toPoint (mvDown P h' h0 hh) ∈ sweep (toPoint P) :=
  mem_sweep_below (toPoint_mem_slab P) h0 hh

/-- (d) M3, **sweep, with company: never raises** (library anchor `sweep_straightDown`). -/
theorem mvDown_sweep_neverRaises (Y : Set Point) :
    unionRule sweep (insert (toPoint (mvDown P h' h0 hh)) Y) ⊆
      unionRule sweep (insert (toPoint P) Y) :=
  sweep_replace_covered (Or.inr mvDown_mem_sweep) Y

/-- (d) M3, **sweep, lone cell: strictly lowers** (`h' < h`, the lowered place a cell, `d > 0`). -/
theorem mvDown_sweep_lone_lt (hP : IsCell P) (hQ : IsCell (mvDown P h' h0 hh))
    (hlt : h' < P.height) (hd : 0 < P.departure) :
    volume (unionRule sweep {toPoint (mvDown P h' h0 hh)}) < volume (unionRule sweep {toPoint P}) :=
  sweep_lone_lt (toPoint_mem_slab P) (hP.not_mem_cone_iff.2 hd) (Or.inr mvDown_mem_sweep)
    (not_mem_sweep_of_dep_lt hQ rfl (mvDown_departure_lt hlt))

end M3

/-! ### M3 can raise: the library's witness restated on places -/

/-- ADDED (witness place): the cell at distance 2 from the axis, height 1/2. -/
def downPl : Place := ⟨1 / 2, globalDir, 2, ⟨by norm_num, by norm_num⟩, by norm_num⟩

/-- ADDED (witness place): the neighbour at distance 2.1, height 1/2, same direction. -/
def downNbPl : Place := ⟨1 / 2, globalDir, 21 / 10, ⟨by norm_num, by norm_num⟩, by norm_num⟩

theorem downPl_isCell : IsCell downPl :=
  ⟨⟨by norm_num [downPl, coneRadius], fun h => by norm_num [downPl] at h⟩, by norm_num [downPl]⟩

theorem downNbPl_isCell : IsCell downNbPl :=
  ⟨⟨by norm_num [downNbPl, coneRadius], fun h => by norm_num [downNbPl] at h⟩,
    by norm_num [downNbPl]⟩

/-- ADDED (witness place, encoding choice, adopts nothing): the witness cell lowered to the floor. -/
def downPl' : Place := mvDown downPl 0 le_rfl (by norm_num [downPl])

theorem downPl'_isCell : IsCell downPl' :=
  (mvDown_isCell_iff downPl_isCell).2 (by norm_num [downPl])

lemma toPoint_downPl : toPoint downPl = downCell := by
  show ((2 : ℝ) • dirVec globalDir, (1 / 2 : ℝ)) = _
  rw [dirVec_globalDir]; rfl

lemma toPoint_downPl' : toPoint downPl' = downCell' := by
  show ((2 : ℝ) • dirVec globalDir, (0 : ℝ)) = _
  rw [dirVec_globalDir]; rfl

lemma toPoint_downNbPl : toPoint downNbPl = downNb := by
  rw [downNb_eq]
  show ((21 / 10 : ℝ) • dirVec globalDir, (1 / 2 : ℝ)) = _
  rw [dirVec_globalDir]

/-- (d) M3, **tent, with company: can raise.** The cell `(2, 0, 1/2)` lowered to the floor beside
the fixed cell `(2.1, 0, 1/2)` raises the tent's drawn volume (`shadowOf_down_raises`). -/
theorem mvDown_shadowOf_canRaise :
    volume (unionRule shadowOf (insert (toPoint downPl) {toPoint downNbPl})) <
      volume (unionRule shadowOf (insert (toPoint downPl') {toPoint downNbPl})) := by
  rw [toPoint_downPl, toPoint_downPl', toPoint_downNbPl]; exact shadowOf_down_raises

/-- (d) M3, **sector, with company: can raise** (`Sec_down_raises`). -/
theorem mvDown_Sec_canRaise :
    volume (unionRule Sec (insert (toPoint downPl) {toPoint downNbPl})) <
      volume (unionRule Sec (insert (toPoint downPl') {toPoint downNbPl})) := by
  rw [toPoint_downPl, toPoint_downPl', toPoint_downNbPl]; exact Sec_down_raises

/-! ## M4. Turn: same height and distance from the axis, direction changed -/

/-- ADDED (encoding choice, adopts nothing): **M4**, the place turned about the axis by the angle
`α`. -/
def mvTurn (P : Place) (α : Real.Angle) : Place where
  height := P.height
  direction := P.direction + α
  axisDist := P.axisDist
  height_mem := P.height_mem
  dist_nonneg := P.dist_nonneg

section M4
variable {P : Place} {α : Real.Angle}

/-- (a) **Domain.** A turned place is a cell exactly when the place was. -/
theorem mvTurn_isCell_iff : IsCell (mvTurn P α) ↔ IsCell P := Iff.rfl

/-- (b) Departure, relative departure, tilt and distance from A are unchanged. -/
theorem mvTurn_departure : (mvTurn P α).departure = P.departure := rfl
theorem mvTurn_relDep : relDep (mvTurn P α) = relDep P := rfl
theorem mvTurn_tanTilt : Cells.tanTilt (mvTurn P α) = Cells.tanTilt P := rfl

lemma norm_toPoint_mvTurn : ‖(toPoint (mvTurn P α)).1‖ = ‖(toPoint P).1‖ := by
  rw [norm_toPoint_fst, norm_toPoint_fst]; rfl

theorem mvTurn_distA : distA (toPoint (mvTurn P α)) = distA (toPoint P) := by
  rw [distA_toPoint, distA_toPoint]; rfl

theorem mvTurn_halfWidth : halfWidth (toPoint (mvTurn P α)) = halfWidth (toPoint P) := by
  unfold halfWidth; rw [norm_toPoint_mvTurn]; rfl

/-- (c) Interior share unchanged (for a cell: `F` of an unchanged relative departure). -/
theorem mvTurn_share (hP : IsCell P) : iotaE {toPoint (mvTurn P α)} = iotaE {toPoint P} :=
  share_eq_of_relDep_eq (mvTurn_isCell_iff.2 hP) hP mvTurn_relDep

/-- (d) M4, **lone cell: unchanged**, for all three drawings (`volume_oneCell_eq`, the drawings'
equivariance under reflection in a wall through the axis). -/
theorem mvTurn_lone_eq :
    volume (unionRule shadowOf {toPoint (mvTurn P α)}) = volume (unionRule shadowOf {toPoint P}) ∧
    volume (unionRule Sec {toPoint (mvTurn P α)}) = volume (unionRule Sec {toPoint P}) ∧
    volume (unionRule sweep {toPoint (mvTurn P α)}) = volume (unionRule sweep {toPoint P}) := by
  simp only [unionRule_singleton]
  exact ⟨shadowOf_volume_oneCell_eq norm_toPoint_mvTurn.symm rfl,
    Sec_volume_oneCell_eq norm_toPoint_mvTurn.symm rfl,
    sweep_volume_oneCell_eq norm_toPoint_mvTurn.symm rfl⟩

/-- (d) M4, **with one other cell `o`: turning toward it never raises** (the unoriented angle to
`o` does not grow), for all three drawings (`volume_pair_mono_angle`, #30 T1). Read the other way:
turning away from `o` never lowers. -/
theorem mvTurn_toward_neverRaises (o : Point)
    (hang : angle o.1 (toPoint (mvTurn P α)).1 ≤ angle o.1 (toPoint P).1) :
    volume (unionRule shadowOf {o, toPoint (mvTurn P α)}) ≤
        volume (unionRule shadowOf {o, toPoint P}) ∧
    volume (unionRule Sec {o, toPoint (mvTurn P α)}) ≤ volume (unionRule Sec {o, toPoint P}) ∧
    volume (unionRule sweep {o, toPoint (mvTurn P α)}) ≤
        volume (unionRule sweep {o, toPoint P}) :=
  ⟨shadowOf_volume_pair_mono_angle norm_toPoint_mvTurn rfl hang,
    Sec_volume_pair_mono_angle norm_toPoint_mvTurn rfl hang,
    sweep_volume_pair_mono_angle norm_toPoint_mvTurn rfl hang⟩

end M4

/-! ### M4 can raise with company: a half turn of one of two coincident cells -/

lemma dirVec_add_pi (θ : Real.Angle) : dirVec (θ + (π : ℝ)) = -dirVec θ := by
  ext i; fin_cases i <;> simp [dirVec, Real.Angle.cos_add_pi, Real.Angle.sin_add_pi]

lemma toPoint_mvTurn_pi_fst (P : Place) : (toPoint (mvTurn P (π : ℝ))).1 = -(toPoint P).1 := by
  show P.axisDist • dirVec (P.direction + (π : ℝ)) = -(P.axisDist • dirVec P.direction)
  rw [dirVec_add_pi, smul_neg]

lemma halfWidth_le_pi_div_two {p : Point} (hp : p.2 ≤ 1) : halfWidth p ≤ π / 2 := by
  unfold halfWidth
  split_ifs
  · linarith [Real.pi_pos]
  · exact Real.arccos_le_pi_div_two.2 (div_nonneg (by linarith) (norm_nonneg _))

/-- A cell and its half turn have apart wedges. -/
theorem wedgesApart_mvTurn_pi {P : Place} (hP : IsCell P) :
    WedgesApart (toPoint P) (toPoint (mvTurn P (π : ℝ))) := by
  unfold WedgesApart
  rw [toPoint_mvTurn_pi_fst, angle_self_neg_of_nonzero (by
    intro h0
    have := norm_toPoint_fst P
    rw [h0, norm_zero] at this
    exact hP.axisDist_pos.ne this)]
  have h1 := halfWidth_le_pi_div_two (p := toPoint P) P.height_mem.2
  have h2 := halfWidth_le_pi_div_two (p := toPoint (mvTurn P (π : ℝ))) P.height_mem.2
  linarith

/-- **Adding a cell at the half turn raises** (auxiliary; not the M4 table entry). For any
equivariant, wedge-bounded drawing and a cell off the surface: the drawn volume of the cell alone,
written `{p, p}` (which is `{p}` as a set of points), is strictly below that of the cell together
with a second cell at its half turn. It reads as "turning one of two coincident cells" only if two
cells may sit at one point, which the theory leaves open; see `mvTurn_away_raises` for distinct
cells. -/
theorem mvTurn_half_raises {W : Point → Set Point} (hW : WedgeBounded W) (hE : WallEquivariant W)
    {P : Place} (hP : IsCell P) (hd : 0 < P.departure)
    (hconv : Convex ℝ (W (toPoint P))) (hself : toPoint P ∈ W (toPoint P))
    (hcone : ∀ x ∈ cone, dsq x ≤ dsq (toPoint P) → x ∈ W (toPoint P))
    (hfin : volume (cone ∪ W (toPoint P)) ≠ ⊤) :
    volume (unionRule W {toPoint P, toPoint P}) <
      volume (unionRule W {toPoint P, toPoint (mvTurn P (π : ℝ))}) := by
  set p := toPoint P
  set q := toPoint (mvTurn P (π : ℝ))
  have hpK : p ∉ cone := hP.not_mem_cone_iff.2 hd
  have hpair := volume_unionRule_pair hW (toPoint_mem_slab P) (toPoint_mem_slab (mvTurn P (π : ℝ)))
    (wedgesApart_mvTurn_pi hP)
  have hone : volume (cone ∪ W q) = volume (cone ∪ W p) :=
    volume_oneCell_eq hE (q := p) (q' := q) norm_toPoint_mvTurn.symm rfl
  have hlt : volume cone < volume (cone ∪ W p) := by
    have hpos := volume_pos_near hconv hpK hself hcone cone_isClosed.isOpen_compl hpK
    calc volume cone < volume cone + volume (W p \ cone) :=
          ENNReal.lt_add_right volume_cone_ne_top (by rw [Set.sdiff_eq]; exact hpos.ne')
      _ = volume (cone ∪ (W p \ cone)) :=
          (measure_union' Set.disjoint_sdiff_right cone_isClosed.measurableSet).symm
      _ = volume (cone ∪ W p) := by rw [Set.union_sdiff_self]
  rw [Set.pair_eq_singleton, unionRule_singleton]
  by_contra hle
  push Not at hle
  have h2 : volume (cone ∪ W p) + volume (cone ∪ W p) ≤ volume (cone ∪ W p) + volume cone := by
    calc volume (cone ∪ W p) + volume (cone ∪ W p)
        = volume (cone ∪ W p) + volume (cone ∪ W q) := by rw [hone]
      _ = volume (unionRule W {p, q}) + volume cone := hpair.symm
      _ ≤ volume (cone ∪ W p) + volume cone := add_le_add_left hle _
  exact absurd ((ENNReal.add_le_add_iff_left hfin).1 h2) (not_le.2 hlt)

/-- Auxiliary (tent): adding a cell at the half turn raises (see `mvTurn_half_raises`). -/
theorem mvTurn_shadowOf_canRaise {P : Place} (hP : IsCell P) (hd : 0 < P.departure) :
    volume (unionRule shadowOf {toPoint P, toPoint P}) <
      volume (unionRule shadowOf {toPoint P, toPoint (mvTurn P (π : ℝ))}) :=
  mvTurn_half_raises shadowOf_wedgeBounded shadowOf_wallEquivariant hP hd (convex_convexHull ℝ _)
    (mem_shadowOf_self _) (fun _ hx _ => cone_subset_shadowOf _ hx)
    (shadowOf_oneCell_ne_top (toPoint_mem_slab P))

/-- Auxiliary (sector): adding a cell at the half turn raises. -/
theorem mvTurn_Sec_canRaise {P : Place} (hP : IsCell P) (hd : 0 < P.departure) :
    volume (unionRule Sec {toPoint P, toPoint P}) <
      volume (unionRule Sec {toPoint P, toPoint (mvTurn P (π : ℝ))}) :=
  mvTurn_half_raises Sec_wedgeBounded Sec_wallEquivariant hP hd (convex_Sec _)
    (mem_Sec_self (toPoint_mem_slab P)) (Sec_cone_near _) (Sec_oneCell_ne_top _)

/-- Auxiliary (sweep): adding a cell at the half turn raises. -/
theorem mvTurn_sweep_canRaise {P : Place} (hP : IsCell P) (hd : 0 < P.departure) :
    volume (unionRule sweep {toPoint P, toPoint P}) <
      volume (unionRule sweep {toPoint P, toPoint (mvTurn P (π : ℝ))}) :=
  mvTurn_half_raises sweep_wedgeBounded sweep_wallEquivariant hP hd (convex_sweep _)
    (mem_sweep_self (toPoint_mem_slab P)) (fun _ hx _ => cone_subset_sweep _ hx)
    (sweep_oneCell_ne_top (toPoint_mem_slab P))

/-! ### M4 can raise with company: two distinct cells, one turned away from the other -/

/-- A cell turned half round lies at the opposite direction from every cell at its old direction. -/
theorem angle_mvTurn_pi {P Q : Place} (hP : IsCell P) (hQ : IsCell Q)
    (hdir : Q.direction = P.direction) :
    angle (toPoint Q).1 (toPoint (mvTurn P (π : ℝ))).1 = π := by
  rw [toPoint_mvTurn_pi_fst, toPoint_fst, toPoint_fst, hdir, ← smul_neg,
    angle_smul_left_of_pos _ _ hQ.axisDist_pos, angle_smul_right_of_pos _ _ hP.axisDist_pos,
    angle_self_neg_of_nonzero]
  intro h0
  have := norm_dirVec P.direction
  rw [h0, norm_zero] at this
  exact zero_ne_one this

theorem wedgesApart_mvTurn_pi' {P Q : Place} (hP : IsCell P) (hQ : IsCell Q)
    (hdir : Q.direction = P.direction) :
    WedgesApart (toPoint Q) (toPoint (mvTurn P (π : ℝ))) := by
  unfold WedgesApart
  rw [angle_mvTurn_pi hP hQ hdir]
  have h1 := halfWidth_le_pi_div_two (p := toPoint Q) Q.height_mem.2
  have h2 := halfWidth_le_pi_div_two (p := toPoint (mvTurn P (π : ℝ))) P.height_mem.2
  linarith

/-- **With company, M4 can raise, two distinct cells.** For an equivariant, wedge-bounded union
rule hereditary relative to the cone: if cell `P` (off the surface) lies in the region of cell `Q`
at the same direction, then turning `P` half round, away from `Q` (the angle to `Q` goes from 0
to π), strictly raises the drawn volume of the pair: before it is `Q`'s alone, after it is the two
one-cell volumes less the cone's. -/
theorem mvTurn_away_raises {W : Point → Set Point} (hW : WedgeBounded W) (hE : WallEquivariant W)
    (hWh : ∀ p q, q ∈ W p → W q ⊆ cone ∪ W p) (hc : ∀ q ∈ cone, W q ⊆ cone)
    {P Q : Place} (hP : IsCell P) (hQ : IsCell Q) (hdir : Q.direction = P.direction)
    (hdP : 0 < P.departure) (hcov : toPoint P ∈ cone ∪ W (toPoint Q))
    (hconv : Convex ℝ (W (toPoint P))) (hself : toPoint P ∈ W (toPoint P))
    (hcone : ∀ x ∈ cone, dsq x ≤ dsq (toPoint P) → x ∈ W (toPoint P))
    (hfinQ : volume (cone ∪ W (toPoint Q)) ≠ ⊤) :
    volume (unionRule W {toPoint Q, toPoint P}) <
      volume (unionRule W {toPoint Q, toPoint (mvTurn P (π : ℝ))}) := by
  set q := toPoint Q
  set p := toPoint P
  set p' := toPoint (mvTurn P (π : ℝ))
  have hpK : p ∉ cone := hP.not_mem_cone_iff.2 hdP
  have e1 : unionRule W {q, p} = cone ∪ W q := by
    rw [Set.pair_comm, unionRule_insert_of_covered hWh hc (Set.mem_singleton q) hcov,
      unionRule_singleton]
  have hpair := volume_unionRule_pair hW (toPoint_mem_slab Q) (toPoint_mem_slab (mvTurn P (π : ℝ)))
    (wedgesApart_mvTurn_pi' hP hQ hdir)
  have hone : volume (cone ∪ W p') = volume (cone ∪ W p) :=
    volume_oneCell_eq hE (q := p) (q' := p') norm_toPoint_mvTurn.symm rfl
  have hlt : volume cone < volume (cone ∪ W p) := by
    have hpos := volume_pos_near hconv hpK hself hcone cone_isClosed.isOpen_compl hpK
    calc volume cone < volume cone + volume (W p \ cone) :=
          ENNReal.lt_add_right volume_cone_ne_top (by rw [Set.sdiff_eq]; exact hpos.ne')
      _ = volume (cone ∪ (W p \ cone)) :=
          (measure_union' Set.disjoint_sdiff_right cone_isClosed.measurableSet).symm
      _ = volume (cone ∪ W p) := by rw [Set.union_sdiff_self]
  rw [e1]
  by_contra hle
  push Not at hle
  have h2 : volume (cone ∪ W q) + volume (cone ∪ W p) ≤ volume (cone ∪ W q) + volume cone := by
    calc volume (cone ∪ W q) + volume (cone ∪ W p)
        = volume (cone ∪ W q) + volume (cone ∪ W p') := by rw [hone]
      _ = volume (unionRule W {q, p'}) + volume cone := hpair.symm
      _ ≤ volume (cone ∪ W q) + volume cone := add_le_add_left hle _
  exact absurd ((ENNReal.add_le_add_iff_left hfinQ).1 h2) (not_le.2 hlt)

/-- ADDED (witness place): the cell slid halfway in toward the surface (M1 with `k = 1/2`). -/
def slideHalf (Q : Place) : Place := mvSlide Q (1 / 2) ⟨by norm_num, by norm_num⟩

theorem slideHalf_isCell {Q : Place} (hQ : IsCell Q) : IsCell (slideHalf Q) := mvSlide_isCell hQ

theorem slideHalf_departure_pos {Q : Place} (hd : 0 < Q.departure) :
    0 < (slideHalf Q).departure := by
  have e : (slideHalf Q).departure = 1 / 2 * Q.departure := mvSlide_departure
  rw [e]; positivity

theorem slideHalf_ne {Q : Place} (hd : 0 < Q.departure) : toPoint (slideHalf Q) ≠ toPoint Q := by
  intro he
  have := congrArg (fun x : Point => ‖x.1‖) he
  simp only [norm_toPoint_fst] at this
  have e : (slideHalf Q).axisDist = (1 - Q.height) + 1 / 2 * Q.departure := rfl
  rw [e, axisDist_split Q] at this
  linarith

/-- (d) M4, **tent, with company: can raise, two distinct cells.** For any cell `Q` off the
surface, the distinct cell `P = slideHalf Q` beside it, turned half round away from `Q`, strictly
raises the tent's drawn volume. -/
theorem mvTurn_shadowOf_canRaise_distinct {Q : Place} (hQ : IsCell Q) (hd : 0 < Q.departure) :
    IsCell (slideHalf Q) ∧ toPoint (slideHalf Q) ≠ toPoint Q ∧
    volume (unionRule shadowOf {toPoint Q, toPoint (slideHalf Q)}) <
      volume (unionRule shadowOf {toPoint Q, toPoint (mvTurn (slideHalf Q) (π : ℝ))}) :=
  ⟨slideHalf_isCell hQ, slideHalf_ne hd,
    mvTurn_away_raises shadowOf_wedgeBounded shadowOf_wallEquivariant shadowOf_hW shadowOf_cone
      (slideHalf_isCell hQ) hQ rfl (slideHalf_departure_pos hd) (Or.inr mvSlide_mem_shadowOf)
      (convex_convexHull ℝ _) (mem_shadowOf_self _) (fun _ hx _ => cone_subset_shadowOf _ hx)
      (shadowOf_oneCell_ne_top (toPoint_mem_slab Q))⟩

/-- (d) M4, **sector, with company: can raise, two distinct cells**. -/
theorem mvTurn_Sec_canRaise_distinct {Q : Place} (hQ : IsCell Q) (hd : 0 < Q.departure) :
    IsCell (slideHalf Q) ∧ toPoint (slideHalf Q) ≠ toPoint Q ∧
    volume (unionRule Sec {toPoint Q, toPoint (slideHalf Q)}) <
      volume (unionRule Sec {toPoint Q, toPoint (mvTurn (slideHalf Q) (π : ℝ))}) :=
  ⟨slideHalf_isCell hQ, slideHalf_ne hd,
    mvTurn_away_raises Sec_wedgeBounded Sec_wallEquivariant Sec_hW Sec_cone
      (slideHalf_isCell hQ) hQ rfl (slideHalf_departure_pos hd) (Or.inr (mvSlide_mem_Sec hQ))
      (convex_Sec _) (mem_Sec_self (toPoint_mem_slab _)) (Sec_cone_near _)
      (Sec_oneCell_ne_top _)⟩

/-- (d) M4, **sweep, with company: can raise, two distinct cells**. -/
theorem mvTurn_sweep_canRaise_distinct {Q : Place} (hQ : IsCell Q) (hd : 0 < Q.departure) :
    IsCell (slideHalf Q) ∧ toPoint (slideHalf Q) ≠ toPoint Q ∧
    volume (unionRule sweep {toPoint Q, toPoint (slideHalf Q)}) <
      volume (unionRule sweep {toPoint Q, toPoint (mvTurn (slideHalf Q) (π : ℝ))}) :=
  ⟨slideHalf_isCell hQ, slideHalf_ne hd,
    mvTurn_away_raises sweep_wedgeBounded sweep_wallEquivariant sweep_hW sweep_cone'
      (slideHalf_isCell hQ) hQ rfl (slideHalf_departure_pos hd) (Or.inr mvSlide_mem_sweep)
      (convex_sweep _) (mem_sweep_self (toPoint_mem_slab _)) (fun _ hx _ => cone_subset_sweep _ hx)
      (sweep_oneCell_ne_top (toPoint_mem_slab Q))⟩

/-! ## M5. Rise at fixed departure: height raised, departure held -/

/-- ADDED (encoding choice, adopts nothing): **M5**, the place raised to height `h' ∈ [h, 1]` with
its departure held: `axisDist' = (1 − h') + d` (it moves up and in, parallel to the cone's side). -/
def mvRise (P : Place) (h' : ℝ) (hh : P.height ≤ h') (h1 : h' ≤ 1) (hd : 0 ≤ P.departure) :
    Place where
  height := h'
  direction := P.direction
  axisDist := (1 - h') + P.departure
  height_mem := ⟨P.height_mem.1.trans hh, h1⟩
  dist_nonneg := by linarith

section M5
variable {P : Place} {h' : ℝ} {hh : P.height ≤ h'} {h1 : h' ≤ 1} {hd : 0 ≤ P.departure}

theorem mvRise_departure : (mvRise P h' hh h1 hd).departure = P.departure := by
  show (1 - h') + P.departure - coneRadius h' = _
  unfold coneRadius; ring

/-- (a) **Domain, exact.** A cell raised at fixed departure is a cell exactly when `h' < 1`. -/
theorem mvRise_isCell_iff : IsCell (mvRise P h' hh h1 hd) ↔ h' < 1 := by
  constructor
  · exact fun h => h.2
  · intro hlt
    refine ⟨⟨?_, fun h => absurd h.1 (ne_of_lt hlt)⟩, hlt⟩
    show coneRadius h' ≤ (1 - h') + P.departure
    unfold coneRadius; linarith

/-- (b) Relative departure strictly rises when `h < h' < 1` and `d > 0`. -/
theorem mvRise_relDep_lt (hlt : h' < 1) (hup : P.height < h')
    (hdp : 0 < P.departure) : relDep P < relDep (mvRise P h' hh h1 hd) := by
  unfold relDep
  rw [mvRise_departure]
  show P.departure / (1 - P.height) < P.departure / (1 - h')
  exact div_lt_div_of_pos_left hdp (by linarith) (by linarith)

theorem mvRise_tanTilt_lt (hP : IsCell P) (hlt : h' < 1) (hup : P.height < h')
    (hdp : 0 < P.departure) : Cells.tanTilt P < Cells.tanTilt (mvRise P h' hh h1 hd) :=
  tanTilt_lt_of_relDep_lt hP (mvRise_isCell_iff.2 hlt) (mvRise_relDep_lt hlt hup hdp)

theorem mvRise_halfWidth_lt (hP : IsCell P) (hlt : h' < 1) (hup : P.height < h')
    (hdp : 0 < P.departure) : halfWidth (toPoint P) < halfWidth (toPoint (mvRise P h' hh h1 hd)) :=
  halfWidth_lt_of_relDep_lt hP (mvRise_isCell_iff.2 hlt) (mvRise_relDep_lt hlt hup hdp)

/-- (c) Interior share strictly rises when `h < h' < 1` and `d > 0`. -/
theorem mvRise_share_lt (hP : IsCell P) (hlt : h' < 1) (hup : P.height < h')
    (hdp : 0 < P.departure) : iotaE {toPoint P} < iotaE {toPoint (mvRise P h' hh h1 hd)} :=
  share_lt_of_relDep_lt hP (mvRise_isCell_iff.2 hlt) (mvRise_relDep_lt hlt hup hdp)

/-- (b) Distance from A strictly falls when `h < h'`. -/
theorem mvRise_distA_lt (hup : P.height < h') :
    distA (toPoint (mvRise P h' hh h1 hd)) < distA (toPoint P) := by
  rw [distA_toPoint, distA_toPoint]
  apply Real.sqrt_lt_sqrt (by positivity)
  show ((1 - h') + P.departure) ^ 2 + (1 - h') ^ 2 < P.axisDist ^ 2 + (1 - P.height) ^ 2
  rw [axisDist_split P]
  nlinarith

/-- The raised cell is outside every TanClosed drawing's region of the old cell (its tilt is
larger at the same direction). -/
theorem mvRise_not_mem {W : Point → Set Point} (hW : TanClosed W) (hP : IsCell P) (hlt : h' < 1)
    (hup : P.height < h') (hdp : 0 < P.departure) :
    toPoint (mvRise P h' hh h1 hd) ∉ cone ∪ W (toPoint P) := by
  rintro (h | h)
  · exact (mvRise_isCell_iff.2 hlt).not_mem_cone_iff.2 (by rw [mvRise_departure]; exact hdp) h
  · exact not_mem_of_tanTilt_lt hW hP (mvRise_isCell_iff.2 hlt) rfl
      (mvRise_tanTilt_lt hP hlt hup hdp) h

/-- (d) M5, **tent, with company: can raise, beside a genuine cell.** With the cell
`O = tiltNb P (mvRise …)` held fixed (a cell at `P`'s height and direction, pushed outward, distinct
from the old and the new cell), the rise strictly raises the tent's drawn volume. -/
theorem mvRise_shadowOf_canRaise (hP : IsCell P) (hlt : h' < 1) (hup : P.height < h')
    (hdp : 0 < P.departure) :
    IsCell (tiltNb P (mvRise P h' hh h1 hd)) ∧ (tiltNb P (mvRise P h' hh h1 hd)).height = P.height ∧
    (tiltNb P (mvRise P h' hh h1 hd)).direction = P.direction ∧
    toPoint (tiltNb P (mvRise P h' hh h1 hd)) ≠ toPoint P ∧
    toPoint (tiltNb P (mvRise P h' hh h1 hd)) ≠ toPoint (mvRise P h' hh h1 hd) ∧
    volume (unionRule shadowOf (insert (toPoint P) {toPoint (tiltNb P (mvRise P h' hh h1 hd))})) <
      volume (unionRule shadowOf (insert (toPoint (mvRise P h' hh h1 hd))
        {toPoint (tiltNb P (mvRise P h' hh h1 hd))})) :=
  shadowOf_canRaise_of_tilt_lt hP (mvRise_isCell_iff.2 hlt) rfl (mvRise_tanTilt_lt hP hlt hup hdp)
    (by rw [mvRise_departure]; exact hdp)

/-- (d) M5, **sector, with company: can raise, beside a genuine cell** (same neighbour). -/
theorem mvRise_Sec_canRaise (hP : IsCell P) (hlt : h' < 1) (hup : P.height < h')
    (hdp : 0 < P.departure) :
    IsCell (tiltNb P (mvRise P h' hh h1 hd)) ∧ (tiltNb P (mvRise P h' hh h1 hd)).height = P.height ∧
    (tiltNb P (mvRise P h' hh h1 hd)).direction = P.direction ∧
    toPoint (tiltNb P (mvRise P h' hh h1 hd)) ≠ toPoint P ∧
    toPoint (tiltNb P (mvRise P h' hh h1 hd)) ≠ toPoint (mvRise P h' hh h1 hd) ∧
    volume (unionRule Sec (insert (toPoint P) {toPoint (tiltNb P (mvRise P h' hh h1 hd))})) <
      volume (unionRule Sec (insert (toPoint (mvRise P h' hh h1 hd))
        {toPoint (tiltNb P (mvRise P h' hh h1 hd))})) :=
  Sec_canRaise_of_tilt_lt hP (mvRise_isCell_iff.2 hlt) rfl (mvRise_tanTilt_lt hP hlt hup hdp)
    (by rw [mvRise_departure]; exact hdp)

/-- (d) M5, **sweep, with company: can raise, beside a genuine cell** (same neighbour). -/
theorem mvRise_sweep_canRaise (hP : IsCell P) (hlt : h' < 1) (hup : P.height < h')
    (hdp : 0 < P.departure) :
    IsCell (tiltNb P (mvRise P h' hh h1 hd)) ∧ (tiltNb P (mvRise P h' hh h1 hd)).height = P.height ∧
    (tiltNb P (mvRise P h' hh h1 hd)).direction = P.direction ∧
    toPoint (tiltNb P (mvRise P h' hh h1 hd)) ≠ toPoint P ∧
    toPoint (tiltNb P (mvRise P h' hh h1 hd)) ≠ toPoint (mvRise P h' hh h1 hd) ∧
    volume (unionRule sweep (insert (toPoint P) {toPoint (tiltNb P (mvRise P h' hh h1 hd))})) <
      volume (unionRule sweep (insert (toPoint (mvRise P h' hh h1 hd))
        {toPoint (tiltNb P (mvRise P h' hh h1 hd))})) :=
  sweep_canRaise_of_tilt_lt hP (mvRise_isCell_iff.2 hlt) rfl (mvRise_tanTilt_lt hP hlt hup hdp)
    (by rw [mvRise_departure]; exact hdp)

/-- The old cell lies in the raised cell's sweep (straight back down the cone's side). -/
theorem mem_sweep_mvRise : toPoint P ∈ sweep (toPoint (mvRise P h' hh h1 hd)) := by
  refine ⟨toPoint_mem_slab P, 1, ⟨zero_le_one, le_refl 1⟩, ?_⟩
  show ‖P.axisDist • dirVec P.direction - (1 : ℝ) • (((1 - h') + P.departure) • dirVec P.direction)‖
    ≤ 1 - 1 * (1 - h') - P.height
  rw [one_smul, ← sub_smul, norm_smul, norm_dirVec, mul_one, axisDist_split P,
    show 1 - P.height + P.departure - (1 - h' + P.departure) = h' - P.height by ring,
    Real.norm_of_nonneg (by linarith)]
  linarith

/-- (d) M5, **sweep, lone cell: strictly raises** (`h < h' < 1`, `d > 0`). -/
theorem mvRise_sweep_lone_gt (hP : IsCell P) (hlt : h' < 1) (hup : P.height < h')
    (hdp : 0 < P.departure) :
    volume (unionRule sweep {toPoint P}) < volume (unionRule sweep {toPoint (mvRise P h' hh h1 hd)}) := by
  have hQ := mvRise_isCell_iff (hh := hh) (h1 := h1) (hd := hd) |>.2 hlt
  exact sweep_lone_lt (toPoint_mem_slab _)
    (hQ.not_mem_cone_iff.2 (by rw [mvRise_departure]; exact hdp)) (Or.inr mem_sweep_mvRise)
    (fun h => mvRise_not_mem sweep_tanClosed hP hlt hup hdp (Or.inr h))

end M5

end

end ObeliskV1.MoveKinds
