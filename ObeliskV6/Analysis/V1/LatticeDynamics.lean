import ObeliskV6.Analysis.V1.PlaceLattice
import ObeliskV6.Analysis.V1.DriftDiffusionConvergence

/-! **Carried into v6** from obelisk v1 (GitHub `obelisk-theory`), `theory/proofs/lean/Obelisk/LatticeDynamics.lean` at main `3a067ad6` (contained in obelisk-theory main `6eb1683`); Lean 4.34. Namespace `Obelisk` is renamed `ObeliskV1`; imports point here. Proofs unchanged except local fixes for Lean 4.36 and the Physlib Mathlib. Quotations of the owner inside comments are replaced by a marker; the words stay in the source repository. v1 has its own geometry; nothing here is stated on the primitives of `Obelisk/Primitives.lean`. Record labels (W-, TC-, R-, S-) are v1's. -/


/-!
# The candidate laws of change on a lattice of fixed places, with the cone's fields

Agent-written (Claude Code session `e13cf057`, 2026-11-11), **tracker #146**
(`records/runs/20261111-lattice-and-law/`). Outside the build root: build it with
`lake build ObeliskV1.LatticeDynamics`; axioms in `check/LatticeDynamicsAxioms.lean`. It joins
`PlaceLattice` (places and links, tracker #144) to `DriftDiffusion` (the candidate laws on any
finite set of linked places). Nothing here is adopted; nothing here is theory text.

## What is Will's (statements, not rulings)

* [the owner's words; kept in the source repository]
* [the owner's words; kept in the source repository].
* The inclusion bar: every definition says ADDED candidate encoding, adopts nothing; its
  hypothesis or [the owner's words; kept in the source repository]; and its test.

## What is the agent's

The field read at the places of a lattice (`fieldAt`); reading (a) on a lattice (`collectRate`);
reading (b) on a lattice (`passRate`). The fields used are earlier candidate encodings, none of
them the theory's: the shape's own field (`ConeField.shapeField`, departure on places), the
fall-off field of what sits inside (`TwoPartState.falloffGen`, profile `1/(1+s²)`), and their plain
sum (`ConeField.combinedGen`). No field here is built from lines through A (W-091). No rate,
strength or amount here is activation or is read as L2 (W-055, W-082, W-083). Nothing here reads
expression against the cone's surface as a measure: L3, V, the residual space, the density line
and H1 are held and untouched. Where expression settles under each candidate law is reported as a
consequence of that law and is given no name.

## Results (plain words)

1. On any finite lattice: the total is kept under readings (a) and (b) (`total_collect`,
   `total_pass`). Under reading (a) on a connected lattice every settled state has log-amounts
   differing by `β` times the field difference (`collect_log_gradient`); under reading (b) every
   settled state is even (`pass_settled_even`). With no links nothing passes and every state is
   settled (`no_links_settled`).
2. **The shape field alone.** Under reading (a) with the shape's own field, every settled state
   holds the same amount at every surface place (`shape_surface_even`); with `β < 0` the surface
   places hold the most (`shape_surface_most`), with `β > 0` the least (`shape_surface_least`).
3. **Shape against innards.** Along a row at one height, moving outward, the shape's field rises
   while the fall-off field of a fact of positive weight on the axis falls
   (`shape_and_axisFact_oppose`). Under plain addition with one strength `β` the two pull opposite
   ways.
4. **An arithmetic witness, on a two-place row.** The surface place at height 1/2 and the place
   at separation 1 at the same height, one fact of weight `w` on the axis at height 1/2: the
   summed field is higher at the surface place exactly when `w > 5/3` (`crossover`). So under
   reading (a) with `β > 0`, more settles at the surface place when `w > 5/3` and more at the
   outer place when `w < 5/3` (`row_settles_at_surface`, `row_settles_at_outer`). For this sum,
   with this scale, what sits inside decides which end of the row holds more, while the cone's
   shape is the same in both cases. **The number 5/3 has no meaning of its own**: the two fields
   are added with no common unit, scaling the shape's field by `λ` moves the threshold to `5λ/3`,
   and `β < 0` reverses the conclusion. It is a witness that the two candidate choices (the fields
   add; one strength for both) have a consequence one could look for, not a finding about the
   cone. Results 2 to 4 say where expression settles under a candidate law; they define no
   reading of expression against the surface and are not about L3 (held).
5. On the slice grid: under reading (a) the settled state is the total shared out in proportion
   to `exp (β · field)` (`sliceGrid_settled_share`).
6. **Every run gets there.** On a connected finite lattice, with a step small enough that every
   place keeps a positive share of what it holds: under reading (a) every run, from any start,
   converges to its total shared out in proportion to `exp (β · field)` (`collect_run_tendsto`);
   under reading (b) every run converges to its total shared out evenly (`pass_run_tendsto`).
   The start leaves no trace but its total. (From `DriftDiffusion.flowRun_tendsto`.)

True by construction (not findings): `collect_profile_settled`, `total_collect`, `total_pass`,
`no_links_settled`, `connected_iff`, `rowSE_pos_false`, `rowSE_pos_true`, `summedField_apply`.
`shape_surface_even`, `shape_surface_most`, `shape_surface_least` follow at once from the
gradient statement and the shape field being departure; they add nothing to it.
-/

namespace ObeliskV1.LatticeDynamics

open ObeliskV1 ObeliskV1.Interior ObeliskV1.ConeField ObeliskV1.TwoPartState ObeliskV1.LinkedPlaces
  ObeliskV1.DriftDiffusion ObeliskV1.FixedPlaces

noncomputable section

variable {ι : Type*}

/-! ## 1. The laws on a lattice -/

/-- A tool only: a field read at the places of a lattice. -/
def fieldAt (L : PlaceLattice ι) (φ : PointField) : ι → ℝ := fun i => φ (L.pos i)

/-- ADDED candidate encoding, adopts nothing. **Reading (a) on a lattice**: expression passes along
the links, more readily toward higher field when `β > 0`. Hypothesis: the field sets where
expression collects. Test: `collect_log_gradient`. -/
def collectRate (L : PlaceLattice ι) (β : ℝ) (φ : PointField) : ι → ι → ℝ :=
  driftRate L.link β (fieldAt L φ)

/-- ADDED candidate encoding, adopts nothing. **Reading (b) on a lattice**: expression passes along
the links with an ease `g` read symmetrically from the field at the two ends. Hypothesis: the
field sets only how fast expression spreads. Test: `pass_settled_even`. -/
def passRate (L : PlaceLattice ι) (g : ℝ → ℝ → ℝ) (φ : PointField) : ι → ι → ℝ :=
  easeRate L.link (easeOf g (fieldAt L φ))

theorem connected_iff (L : PlaceLattice ι) : DriftDiffusion.Connected L.link ↔ L.Connected :=
  Iff.rfl

theorem passRate_nonneg (L : PlaceLattice ι) {g : ℝ → ℝ → ℝ} (hg : ∀ x y, 0 < g x y)
    (φ : PointField) (i j : ι) : 0 ≤ passRate L g φ i j :=
  mul_nonneg (L.link_nonneg i j) (hg _ _).le

theorem passRate_connected (L : PlaceLattice ι) (hconn : L.Connected) {g : ℝ → ℝ → ℝ}
    (hg : ∀ x y, 0 < g x y) (φ : PointField) : DriftDiffusion.Connected (passRate L g φ) :=
  fun i j => Relation.ReflTransGen.mono
    (fun a b (h : 0 < L.link a b) => (mul_pos h (hg _ _) : 0 < passRate L g φ a b)) i j
    (hconn i j)

section finite

variable [Fintype ι]

/-- The total is kept under reading (a). -/
theorem total_collect (L : PlaceLattice ι) (τ β : ℝ) (φ : PointField) (u0 : ι → ℝ) (n : ℕ) :
    total (flowRun τ (collectRate L β φ) u0 n) = total u0 := total_flowRun _ _ _ _

/-- The total is kept under reading (b). -/
theorem total_pass (L : PlaceLattice ι) (τ : ℝ) (g : ℝ → ℝ → ℝ) (φ : PointField) (u0 : ι → ℝ)
    (n : ℕ) : total (flowRun τ (passRate L g φ) u0 n) = total u0 := total_flowRun _ _ _ _

/-- Under reading (a) the profile `exp (β · field)` is settled. -/
theorem collect_profile_settled (L : PlaceLattice ι) (β : ℝ) (φ : PointField) :
    Settled (collectRate L β φ) (collectProfile β (fieldAt L φ)) :=
  drift_settled L.link_symm β _

/-- Under reading (a) on a connected lattice, every settled state is in proportion to
`exp (β · field)`. -/
theorem collect_ratio (L : PlaceLattice ι) (hconn : L.Connected) {β : ℝ} {φ : PointField}
    {v : ι → ℝ} (hv : Settled (collectRate L β φ) v) (i j : ι) :
    v i * Real.exp (β * φ (L.pos j)) = v j * Real.exp (β * φ (L.pos i)) :=
  drift_settled_ratio L.link_symm L.link_nonneg hconn hv i j

/-- **The agent's reading of Will's sentence, under reading (a), on a lattice.** At a settled
state with something at every place, the log-amounts at two places differ by `β` times the
difference of the field at the two places. That `exp (β · field)` is settled is by construction
of the rate; the content is that every settled state has this gradient. -/
theorem collect_log_gradient (L : PlaceLattice ι) (hconn : L.Connected) {β : ℝ} {φ : PointField}
    {v : ι → ℝ} (hv : Settled (collectRate L β φ) v) (hpos : ∀ i, 0 < v i) (i j : ι) :
    Real.log (v j) - Real.log (v i) = β * (φ (L.pos j) - φ (L.pos i)) :=
  drift_settled_log_gradient L.link_symm L.link_nonneg hconn hv hpos i j

/-- **Under reading (b) every settled state is even**, whatever the field. -/
theorem pass_settled_even (L : PlaceLattice ι) (hconn : L.Connected) {g : ℝ → ℝ → ℝ}
    (hsymm : ∀ x y, g x y = g y x) (hg : ∀ x y, 0 < g x y) {φ : PointField} {v : ι → ℝ}
    (hv : Settled (passRate L g φ) v) (i j : ι) : v i = v j :=
  ease_settled_even L.link_symm (easeOf_symm hsymm _) (passRate_nonneg L hg φ)
    (passRate_connected L hconn hg φ) hv i j

/-- With no links nothing passes: every state is settled. This is the earlier description of
fixed places, each on its own. True by construction. -/
theorem no_links_settled {M : Type*} (F : FixedCells ι M) (hinj : Function.Injective F.place)
    (β : ℝ) (φ : PointField) (v : ι → ℝ) :
    Settled (collectRate (ofFixedCells F hinj) β φ) v := by
  intro i
  simp [netFlow, collectRate, driftRate, ofFixedCells]

/-- **Under reading (a) every run converges**, from any start, to its total shared out in
proportion to `exp (β · field)`: on a connected finite lattice with a step small enough that every
place keeps a positive share of what it holds. -/
theorem collect_run_tendsto (L : PlaceLattice ι) (hconn : L.Connected) {τ : ℝ} (hτ : 0 < τ)
    {β : ℝ} {φ : PointField} (hsmall : ∀ i, τ * ∑ j, collectRate L β φ i j < 1) (u0 : ι → ℝ)
    (i : ι) :
    Filter.Tendsto (fun n => flowRun τ (collectRate L β φ) u0 n i) Filter.atTop
      (nhds (total u0 / total (collectProfile β (fieldAt L φ)) * Real.exp (β * φ (L.pos i)))) :=
  flowRun_tendsto hτ (driftRate_nonneg L.link_nonneg β _) (collectProfile_pos β _)
    (driftRate_balanced L.link_symm β _) (driftRate_connected hconn β _) hsmall u0 i

/-- **Under reading (b) every run converges to the even state**, whatever the field. -/
theorem pass_run_tendsto (L : PlaceLattice ι) (hconn : L.Connected) {τ : ℝ} (hτ : 0 < τ)
    {g : ℝ → ℝ → ℝ} (hsymm : ∀ x y, g x y = g y x) (hg : ∀ x y, 0 < g x y) {φ : PointField}
    (hsmall : ∀ i, τ * ∑ j, passRate L g φ i j < 1) (u0 : ι → ℝ) (i : ι) :
    Filter.Tendsto (fun n => flowRun τ (passRate L g φ) u0 n i) Filter.atTop
      (nhds (total u0 / (Fintype.card ι : ℝ))) := by
  have h := flowRun_tendsto hτ (passRate_nonneg L hg φ) (fun _ => one_pos)
    (easeRate_balanced L.link_symm (easeOf_symm hsymm _)) (passRate_connected L hconn hg φ)
    hsmall u0 i
  have hcard : total (fun _ : ι => (1 : ℝ)) = (Fintype.card ι : ℝ) := by
    simp [total]
  rw [hcard, mul_one] at h
  exact h

/-! ## 2. The shape's own field alone -/

/-- Under reading (a) with the shape's own field, every settled state holds the same amount at
every surface place. -/
theorem shape_surface_even (L : PlaceLattice ι) (hconn : L.Connected) {β : ℝ} {v : ι → ℝ}
    (hv : Settled (collectRate L β shapeField) v) {i j : ι} (hi : L.OnSurface i)
    (hj : L.OnSurface j) : v i = v j := by
  have h := collect_ratio L hconn hv i j
  rw [L.shapeField_pos, L.shapeField_pos, hi, hj] at h
  simpa using h

/-- Under reading (a) with the shape's own field and `β < 0`, a surface place holds more than any
place off the surface. -/
theorem shape_surface_most (L : PlaceLattice ι) (hconn : L.Connected) {β : ℝ} (hβ : β < 0)
    {v : ι → ℝ} (hv : Settled (collectRate L β shapeField) v) (hpos : ∀ i, 0 < v i) {i j : ι}
    (hi : L.OnSurface i) (hj : ¬ L.OnSurface j) : v j < v i := by
  refine drift_settled_gt L.link_symm L.link_nonneg hconn hβ hv hpos ?_
  show shapeField (L.pos i) < shapeField (L.pos j)
  rw [L.shapeField_pos, L.shapeField_pos, hi]
  exact lt_of_le_of_ne (L.departure_nonneg j) (Ne.symm hj)

/-- Under reading (a) with the shape's own field and `β > 0`, a surface place holds less than any
place off the surface. -/
theorem shape_surface_least (L : PlaceLattice ι) (hconn : L.Connected) {β : ℝ} (hβ : 0 < β)
    {v : ι → ℝ} (hv : Settled (collectRate L β shapeField) v) (hpos : ∀ i, 0 < v i) {i j : ι}
    (hi : L.OnSurface i) (hj : ¬ L.OnSurface j) : v i < v j := by
  refine drift_settled_lt L.link_symm L.link_nonneg hconn hβ hv hpos ?_
  show shapeField (L.pos i) < shapeField (L.pos j)
  rw [L.shapeField_pos, L.shapeField_pos, hi]
  exact lt_of_le_of_ne (L.departure_nonneg j) (Ne.symm hj)

end finite

/-! ## 3. The shape's field against the field of what sits inside -/

/-- ADDED candidate encoding, adopts nothing. One fact of weight `w` on the axis at height 1/2
(`ConeField.qAxis`). A witness only. -/
def axisFact (w : ℝ) : Innards Unit := ⟨fun _ => qAxis, fun _ => w, fun _ => qAxis_strict.1⟩

/-- The fall-off field of the axis fact at a place. -/
theorem falloff_axisFact (w : ℝ) (P : Place) :
    falloffGen (axisFact w) (toPoint P) = w * (1 / (1 + (P.axisDist ^ 2 + (P.height - 1 / 2) ^ 2))) := by
  have hs : sepSq (toPoint P) qAxis = P.axisDist ^ 2 + (P.height - 1 / 2) ^ 2 := by
    unfold sepSq qAxis
    simp only [sub_zero]
    rw [toPoint_axisDist]; rfl
  unfold falloffGen
  rw [kernelGen_unit, sepKernel_invSq]
  show w * (1 / (1 + sepSq (toPoint P) qAxis)) = _
  rw [hs]

theorem shapeField_toPoint (P : Place) : shapeField (toPoint P) = P.departure := by
  show ‖(toPoint P).1‖ - coneRadius (toPoint P).2 = P.axisDist - coneRadius P.height
  rw [toPoint_axisDist]; rfl

/-- **Shape against innards.** Of two places at one height, the one further from the axis reads
more of the shape's field and less of the fall-off field of a positive fact on the axis. -/
theorem shape_and_axisFact_oppose {w : ℝ} (hw : 0 < w) {P P' : Place}
    (hh : P.height = P'.height) (hr : P.axisDist < P'.axisDist) :
    shapeField (toPoint P) < shapeField (toPoint P') ∧
      falloffGen (axisFact w) (toPoint P') < falloffGen (axisFact w) (toPoint P) := by
  constructor
  · rw [shapeField_toPoint, shapeField_toPoint]
    unfold Place.departure
    rw [hh]; linarith
  · rw [falloff_axisFact, falloff_axisFact, hh]
    have h0 := P.dist_nonneg
    have hsq : P.axisDist ^ 2 < P'.axisDist ^ 2 := by nlinarith
    have hpos : 0 < 1 + (P.axisDist ^ 2 + (P'.height - 1 / 2) ^ 2) := by positivity
    exact mul_lt_mul_of_pos_left (one_div_lt_one_div_of_lt hpos (by linarith)) hw

/-- The surface place at height 1/2 (1/2 from the axis). -/
def plS : Place := ⟨1 / 2, globalDir, 1 / 2, ⟨by norm_num, by norm_num⟩, by norm_num⟩

/-- The place at separation 1 from the axis at height 1/2 (a witness; not an edge of the space). -/
def plE : Place := ⟨1 / 2, globalDir, 1, ⟨by norm_num, by norm_num⟩, by norm_num⟩

/-- ADDED candidate encoding, adopts nothing. The shape's field plus the fall-off field of the
axis fact (plain addition, `ConeField.combinedGen`). Hypothesis: the two fields add. Test: vary
the inside with the shape fixed and see whether where expression settles moves as `crossover`
says. -/
def summedField (w : ℝ) : PointField := combinedGen shapeField falloffGen (axisFact w)

theorem summedField_apply (w : ℝ) (p : Point) :
    summedField w p = shapeField p + falloffGen (axisFact w) p := rfl

theorem summedField_S (w : ℝ) : summedField w (toPoint plS) = 4 * w / 5 := by
  rw [summedField_apply, shapeField_toPoint, falloff_axisFact]
  norm_num [plS, Place.departure, coneRadius]
  ring

theorem summedField_E (w : ℝ) : summedField w (toPoint plE) = 1 / 2 + w / 2 := by
  rw [summedField_apply, shapeField_toPoint, falloff_axisFact]
  norm_num [plE, Place.departure, coneRadius]
  ring

/-- **The crossover (an arithmetic witness).** The summed field is higher at the surface place
than at the place at separation 1 exactly when the fact inside weighs more than 5/3. The number
depends on the scale of the two fields, which are added with no common unit. -/
theorem crossover (w : ℝ) :
    summedField w (toPoint plE) < summedField w (toPoint plS) ↔ 5 / 3 < w := by
  rw [summedField_S, summedField_E]
  constructor <;> intro h <;> linarith

/-- ADDED candidate encoding, adopts nothing. A two-place row at height 1/2: the surface place
(`false`) and the place at separation 1 (`true`), linked. A witness only. -/
def rowSE : PlaceLattice Bool where
  place := fun b => if b then plE else plS
  place_injective := by
    have hne : plS ≠ plE := fun h => by
      have := congrArg Place.axisDist h
      norm_num [plS, plE] at this
    intro a b h
    cases a <;> cases b <;> simp_all
  outside := fun b => by
    cases b
    · refine ⟨by norm_num [plS, coneRadius], fun h => ?_⟩
      have h1 := h.1
      norm_num [plS] at h1
    · refine ⟨by norm_num [plE, coneRadius], fun h => ?_⟩
      have h1 := h.1
      norm_num [plE] at h1
  height_lt_one := fun b => by cases b <;> norm_num [plS, plE]
  link := fun a b => if a = b then 0 else 1
  link_symm := fun a b => by cases a <;> cases b <;> simp
  link_nonneg := fun a b => by cases a <;> cases b <;> simp
  link_self := fun a => by simp

theorem rowSE_connected : rowSE.Connected := by
  have h1 : rowSE.Linked false true := by unfold PlaceLattice.Linked rowSE; simp
  have h2 : rowSE.Linked true false := by unfold PlaceLattice.Linked rowSE; simp
  intro a b
  cases a <;> cases b
  · exact Relation.ReflTransGen.refl
  · exact Relation.ReflTransGen.single h1
  · exact Relation.ReflTransGen.single h2
  · exact Relation.ReflTransGen.refl

theorem rowSE_pos_false : rowSE.pos false = toPoint plS := rfl

theorem rowSE_pos_true : rowSE.pos true = toPoint plE := rfl

/-- **A witness that what sits inside can decide where expression collects.** On the two-place row under reading (a)
with `β > 0` and the summed field: when the fact inside weighs more than 5/3, more settles at the
surface place. -/
theorem row_settles_at_surface {β : ℝ} (hβ : 0 < β) {w : ℝ} (hw : 5 / 3 < w) {v : Bool → ℝ}
    (hv : Settled (collectRate rowSE β (summedField w)) v) (hpos : ∀ b, 0 < v b) :
    v true < v false := by
  refine drift_settled_lt rowSE.link_symm rowSE.link_nonneg rowSE_connected hβ hv hpos ?_
  show summedField w (rowSE.pos true) < summedField w (rowSE.pos false)
  rw [rowSE_pos_true, rowSE_pos_false]
  exact (crossover w).mpr hw

/-- On the same row, when the fact inside weighs less than 5/3, more settles at the outer place.
The cone's shape is the same in both cases. -/
theorem row_settles_at_outer {β : ℝ} (hβ : 0 < β) {w : ℝ} (hw : w < 5 / 3) {v : Bool → ℝ}
    (hv : Settled (collectRate rowSE β (summedField w)) v) (hpos : ∀ b, 0 < v b) :
    v false < v true := by
  refine drift_settled_lt rowSE.link_symm rowSE.link_nonneg rowSE_connected hβ hv hpos ?_
  show summedField w (rowSE.pos false) < summedField w (rowSE.pos true)
  rw [rowSE_pos_true, rowSE_pos_false, summedField_S, summedField_E]
  linarith

/-! ## 4. The slice grid -/

/-- On the slice grid under reading (a), a settled state is its total shared out in proportion to
`exp (β · field)`. -/
theorem sliceGrid_settled_share (N : ℕ) {β : ℝ} {φ : PointField} {v : SliceIx N → ℝ}
    (hv : Settled (collectRate (sliceGrid N) β φ) v) (a : SliceIx N) :
    v a = total v / total (collectProfile β (fieldAt (sliceGrid N) φ))
      * Real.exp (β * φ ((sliceGrid N).pos a)) :=
  settled_eq_share (driftRate_nonneg (sliceGrid N).link_nonneg β _) (collectProfile_pos β _)
    (driftRate_balanced (sliceGrid N).link_symm β _)
    (driftRate_connected (sliceGrid_connected N) β _) hv a

end

end ObeliskV1.LatticeDynamics
