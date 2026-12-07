import Obelisk.FixedCells

/-!
# Fields from the cone acting on the state of expression at fixed places (candidate encoding)

**Note, 2026-11-11 (agent-written; Claude Code session 62d1a55c; TC-037, W-092; tracker #135).** The
cylinder is no longer part of the model. Will, replacing W-088: "No cylinder. No need for it"
(W-092; `theory/changes/TC-037-no-cylinder.md`). Where text below calls the cylinder his ruling, an
invariant or the model, it records the status of 2026-11-10 and is kept as history. The cylinder
bound carried by `FixedModelCells`, `InWall` and `WallPlace` is an assumption of the results that
use it, not a rule of the model. The results stand as mathematics under that assumption. For a point
on or outside the cone, both arms of an agent's encoding of his statement of the right-angle law
(the predicate `RightAngleLaw.Law`, an ADDED candidate encoding; his statement is a statement, not a
ruling: ledger `dec-20261110-no-cylinder-only-right-angle-law`) reach the cone exactly when the
point is in `cylinder` (`RightAngleLaw.law_iff_cylinder`). A separate matter, not about the cylinder
bound: whether a cast from expressionspace onto the cone may land on "nothing" stays unruled. Will,
typed in another session and relayed verbatim (a ledger row, not an approval): "i don't yet want to
impose any rule on whether the cast from expressionspace onto the cone can't land on "nothing" or
whatever. do u know what i'm talking about?" (ledger
`dec-20261110-cast-landing-on-nothing-not-ruled`). [Note 2026-11-11 (agent-written, review of TC-037
#135): this quotation was moved here from beside the cylinder bound, which it is not about, and the
right-angle result is attributed to an agent's encoding of his statement, not to his statement.]
This note changes no statement, definition, field, name, import or proof.

**Note, 2026-11-10 (agent-written; Claude Code session 62d1a55c; TC-036, W-091).** The angle test
from A (the pairing measured from A, `Interior.pair` on `Interior.fromA`; "opposes", `Interior.Opp`;
the dual interior, `Interior.exprInterior` and `Interior.dual`; and what is built on them) left the
theory on 2026-11-10. Will: "the angle test from A has no meaning. it does not belong in the
theory." (W-091; `theory/changes/TC-036-angle-test-from-a-out.md`; history:
`theory/history/CURRENT-POSITION-superseded.md`). The results in this file stand
as mathematics and as history, not as theory; this note changes no statement, definition or proof.

*Rest on the angle test:* the pairing generator and what is built on it, 27 of 110 declarations:
`pairKernel`, `pairGen`, `pairGen_eq_kernelGen`, `pairGen_append`, `pair_sub_left`,
`pair_fromA_inj`, `field_eq_iff_resultant_eq`, `pairGen_eq_iff`, `pairGen_baseCentre`,
`pairGen_single`, `readResultant`, `readResultant_pairGen`, `pair_basePlace`, `eq_of_three_places`,
`outside_sees_exactly_resultant`, `resultant_IAxis`, `resultant_ISym`, `resultant_IBase`,
`one_field_three_innards`, `combined_pair_eq_iff`, `same_resultant_same_history`,
`expressionspace_cannot_tell`, `resultant_seen`, `fderiv_pairGen`,
`grad_same_resultant_same_history`, `witnessCoupled`, `followsContentHeld_iff_occ`;
`backAction_witness` uses it in its proof only. *Do not rest on it:* the other 82: `PointField`,
`Innards`, `Generator`, `determined`, `kernelGen` and its superposition and reweighting,
`shapeField`, `combinedGen`, the three innards `IAxis`, `ISym`, `IBase` as data, the response and
coupled laws (`FollowsResponse`, `FollowsCoupled`, ...), occupancy and the coordinate translation
(`occ`, `ofOcc`, `followsSlide_iff_occ`, ...).

So the field generated from the innards (Will's statement of the same day, not a ruling) keeps its
general Lean form in `kernelGen`; only its pairing instance `pairGen` rests on the angle test.

Where text below calls any of this ruled, approved, adopted, core or theory, it records the status
before 2026-11-10.

Session 62d1a55c, 2026-11-10, **no tracker issue**: Will's rules for this line of work do not use
the tracker (the brief says so, as do the neighbouring modules `FixedCells`, `ContentLink`,
`InsideInfluence`). Run folder `records/runs/20261110-cone-field/` (brief `brief.md`, results
`lean-RESULTS.md`). Outside the build root (`Obelisk.lean` does not import it): build it with
`lake build Obelisk.ConeField`; axioms in `check/ConeFieldAxioms.lean`. Builds on `FixedCells`,
`ContentLink`, `InsideInfluence`, `CylinderModel`, `SlideLaw` (imported, none edited).

## Will's words (verbatim, as relayed in the brief; ledger rows named)

**Ruling.**

* `dec-20261110-cell-is-a-fixed-place` (W-090): "yes, cell is "a fixed place"."
* W-088: the cylinder of radius 1 is "an invariant from this point forward. this is the model."
* W-089: "nothing can be placed inside the cone" was a placeholder; the inside of the cone is open
  to placement.

**Statements (not rulings).**

* `dec-20261110-state-of-expression-not-ruling`: "okay we should instead of "fills" be thinking of
  cells in terms of the state of their expression. e.g. magnitude of expression, gradient, things
  along these line (for example, these words aren't a ruling)"
* `dec-20261110-fixed-is-coordinate-transformation`: calling cells "fixed" is, "in the physics
  sense", a coordinate transformation, which he wants made clear.
* `dec-20261110-coordinates-represent-gradients-of-energy`: "my point is that it's a convenient
  little transformation that we do to make the coordinates perfect so that we can measure
  something like "position". but what the coordinates fundamentally represent is gradients of
  energy."
* `dec-20261110-cone-creates-fields-both-readings`: "why can't it be both? the cone could create
  fields based on its shape and interior. that would influence the expressionspace dynamics and
  state"
* `dec-20261110-field-determined-by-innards` (a direction and a statement): "yes build it. and
  then yes we need to research your "two things" because after all something has to determine the
  properties of the factspace. the shape of the cone is fixed as we know. but the field it
  generates (as in physics) is very much determined by its innards"
* Earlier: "charge" "akin to "expression""; factspace "akin to "projection""; "the cone surface, as
  it relates to some concept of agents on the outside, is perhaps the reflection of that
  projection"; "it's about the radiation of the information".

## Held, not used and not redefined

L3, V, the State Law, H1 and activation (L2 stays given from outside) are not mentioned and not
used. No tent, drawing, drawn region or drawn volume appears (W-085 to W-087). The 2026-11-09 level
motion `ConeDynamics` is not imported and not built on.

## What is the agent's

**Every definition below is an ADDED candidate encoding and adopts nothing**; every theorem is a
research consequence with proof status only. In particular these choices are the agent's: the
innards as finitely many weighted points of the cone (`Innards`; the weight a stand-in for his
"charge"); a field as a real function on points (`PointField`); a generator as any map from innards
to fields (`Generator`), with the kernel form (`kernelGen`) and `ContentLink.field` (the pairing
from A) as the instance studied; the departure as the shape's own field (`shapeField`) and the sum
`shape + innards` (`combinedGen`); the local field data read by a response (the value at the place,
`placeValue`, and as a second variant value and derivative, `placeData`); the response law as a
free parameter `resp` (`FollowsResponse`); the back-action as a free parameter `upd`
(`FollowsCoupled`); and **occupancy** (the labels at each fixed place, `occ`) as the state used for
the coordinate translation. No response law and no update is put forward; the examples
(`readResp`, `weightFromState`) are witnesses only.

## Results (plain words; section numbers are the file's)

1. **Innards and their field.** The field is fixed by the innards' data (`determined`); the cone
   enters only as the membership constraint, which carries no further data (`Innards.ext'`). Kernel
   generators superpose (`kernelGen_append`) and are linear in the weights (`kernelGen_reweight_add`,
   `kernelGen_reweight_smul`); the pairing field is one (`pairGen_eq_kernelGen`, `pairGen_append`).
   **What the field shows of the innards:** two innards give the same field everywhere iff they
   have the same resultant (`pairGen_eq_iff`), even with different numbers of facts; the field
   gives back the resultant (`readResultant_pairGen`, and by components `pairGen_baseCentre`,
   `pairGen_single`); three fixed places in the wall already see the whole resultant
   (`eq_of_three_places`, `outside_sees_exactly_resultant`). Explicitly, three different innards
   generate one field (`one_field_three_innards`): two facts of weight 1 placed left and right at
   half height, one fact of weight 2 on the axis at half height, and one fact of weight 1 at the
   centre of the base. The shape's own field (`shapeField`) is departure on places
   (`onPlaces_shapeField`), zero exactly on the surface in the wall (`shapeField_zero_iff`), scaled
   by `1 - r` by the slide (`shapeField_slideBy`); with no innards a kernel generator gives zero
   (`kernelGen_empty`), so the combined field of no innards is the shape field
   (`combinedGen_empty`), and adding the shape field changes nothing about what the field shows
   (`combinedGen_eq_iff`, `combined_pair_eq_iff`).
2. **Response at fixed places.** Runs exist and are unique (`responseRun`, `followsResponse_iff`,
   `exists_responds`). Locality (`response_step_local`, `response_local`): a place's state
   history is fixed by its start and the field's values at that place alone. Constant field and a
   fixed point of the response give a constant state (`response_const`). Same field, same state
   history (`same_field_same_history`); so same resultant, same history at every place
   (`same_resultant_same_history`) and the three innards of §1 cannot be told apart by any response
   law on any lattice (`expressionspace_cannot_tell`). Conversely one reading response on three
   wall places tells apart any two innards with different resultants (`resultant_seen`). The
   value-and-derivative variant has the same two facts (`FollowsResponseGrad`, `fderiv_pairGen`,
   `grad_same_field_same_history`, `grad_same_resultant_same_history`); the value-only law is its
   special case (`followsResponse_iff_grad`).
3. **Back-action (open).** `FollowsCoupled`, `coupledRun`, `coupledRun_follows`,
   `followsCoupled_unique`. An update that ignores the state gives innards that follow their own
   course (`oneWay_innards`, `oneWay_innards_ignore_state`) and a state driven one way
   (`oneWay_state_driven`). One labelled witness where the state changes the field
   (`backAction_witness`).
4. **The coordinate transformation.** Occupancy (`occ`). A step law on moving cells holds iff the
   transported law holds of occupancy on fixed places (`followsStep_iff_occ`); for the slide
   (`followsSlide_iff_occ`) and the content step of `ContentLink` (`followsContentHeld_iff_occ`).
   The moving description is recovered from occupancy (`occ_singleSited`, `occ_cellSupported`,
   `ofOcc`, `occ_ofOcc`, `ofOcc_occ_present`, `ofOcc_occ_place`, `occ_eq_iff`). Paired with
   `FixedCells.slide_not_fixed`: a moving slide history is not fixed, yet in the fixed frame it is
   occupancy following the transported law, with the label leaving one fixed place
   (`slide_frames`). On the lattice of all wall places, as a state of expression
   (`wallLattice`, `occState`, `occ_off_wall`, `followsSlide_iff_wallState`).
-/

namespace Obelisk.ConeField

open Obelisk Obelisk.Interior Obelisk.MoveKinds Obelisk.Expressionspace Obelisk.SlideLaw
  Obelisk.Factspace Obelisk.CylinderModel Obelisk.ContentLink Obelisk.FixedPlaces Set

noncomputable section

/-! ## 1. Innards and the field they generate -/

/-- ADDED candidate encoding, adopts nothing. A field: a real number at every point of the ambient
space (inside the cone, on it, and outside). Named `PointField` to keep clear of Mathlib's
`Field`. -/
abbrev PointField := Point → ℝ

/-- ADDED candidate encoding, adopts nothing. **The cone's innards**: finitely many points of the
cone (`q i ∈ cone`; the interior is allowed, W-089), each with a real weight (`w i`, a stand-in for
his "charge"; the sign is not restricted). The cone's shape is fixed data: it enters only through
the membership constraint `q_mem`. -/
structure Innards (ι : Type*) where
  q : ι → Point
  w : ι → ℝ
  q_mem : ∀ i, q i ∈ cone

/-- ADDED candidate encoding, adopts nothing. **A field generator**: any map from innards to a
field. It takes no shape argument: the shape is the fixed `cone`, never a varying input. -/
abbrev Generator (ι : Type*) := Innards ι → PointField

variable {ι κ : Type*}

/-- Innards with the same places and weights are equal: the shape constraint carries no further
data. -/
theorem Innards.ext' {I J : Innards ι} (hq : I.q = J.q) (hw : I.w = J.w) : I = J := by
  cases I; cases J; simp only at hq hw; subst hq hw; rfl

/-- **Determination.** Any generator gives the same field to innards with the same places and
weights. True by construction of the encoding (a generator takes no shape argument): an encoding
choice recorded as a theorem, not a result about the theory. -/
theorem determined (G : Generator ι) {I J : Innards ι} (hq : I.q = J.q) (hw : I.w = J.w) :
    G I = G J := by
  rw [Innards.ext' hq hw]

/-- ADDED candidate encoding, adopts nothing. **A kernel generator**: the field at `p` is
`∑ i, w i * K p (q i)`, each fact contributing its weight times a fixed kernel. -/
def kernelGen [Fintype ι] (K : Point → Point → ℝ) : Generator ι :=
  fun I p => ∑ i, I.w i * K p (I.q i)

/-- ADDED candidate encoding, adopts nothing. Two innards taken together. -/
def Innards.append (I : Innards ι) (J : Innards κ) : Innards (ι ⊕ κ) where
  q := Sum.elim I.q J.q
  w := Sum.elim I.w J.w
  q_mem := by
    rintro (i | i)
    · exact I.q_mem i
    · exact J.q_mem i

/-- ADDED candidate encoding, adopts nothing. The same places with other weights. -/
def Innards.reweight (I : Innards ι) (w : ι → ℝ) : Innards ι := ⟨I.q, w, I.q_mem⟩

/-- **Superposition.** The field of two innards together is the sum of their fields. -/
theorem kernelGen_append [Fintype ι] [Fintype κ] (K : Point → Point → ℝ) (I : Innards ι)
    (J : Innards κ) : kernelGen K (I.append J) = kernelGen K I + kernelGen K J := by
  funext p
  simp [kernelGen, Innards.append, Fintype.sum_sum_type]

/-- Linear in the weights: additive. -/
theorem kernelGen_reweight_add [Fintype ι] (K : Point → Point → ℝ) (I : Innards ι)
    (w w' : ι → ℝ) :
    kernelGen K (I.reweight (w + w')) = kernelGen K (I.reweight w) + kernelGen K (I.reweight w') := by
  funext p
  simp [kernelGen, Innards.reweight, add_mul, Finset.sum_add_distrib]

/-- Linear in the weights: homogeneous. -/
theorem kernelGen_reweight_smul [Fintype ι] (K : Point → Point → ℝ) (I : Innards ι) (c : ℝ)
    (w : ι → ℝ) : kernelGen K (I.reweight (c • w)) = c • kernelGen K (I.reweight w) := by
  funext p
  simp [kernelGen, Innards.reweight, Finset.mul_sum, mul_assoc]

/-- ADDED candidate encoding, adopts nothing. Innards with no facts. -/
def emptyInnards : Innards Empty := ⟨Empty.elim, Empty.elim, fun i => i.elim⟩

/-- With no innards, a kernel generator gives the zero field. -/
theorem kernelGen_empty (K : Point → Point → ℝ) : kernelGen K emptyInnards = 0 := by
  funext p; simp [kernelGen]

/-! ### The pairing field of `ContentLink` as an instance -/

/-- ADDED candidate encoding, adopts nothing. The pairing kernel: `K p y = ⟨⟨y, p⟩⟩`, measured
from A (`Interior.pair`, `Interior.fromA`, §2a's pairing).
The pairing is no longer theory (W-091, 2026-11-10). -/
def pairKernel (p y : Point) : ℝ := pair (fromA y) (fromA p)

/-- ADDED candidate encoding, adopts nothing. The pairing generator: `ContentLink.field` of the
innards' places and weights. -/
def pairGen [Fintype ι] : Generator ι := fun I => field I.q I.w

/-- The pairing generator is a kernel generator (`ContentLink.field_eq_sum`). -/
theorem pairGen_eq_kernelGen [Fintype ι] : (pairGen : Generator ι) = kernelGen pairKernel :=
  funext fun I => funext fun p => field_eq_sum I.q I.w p

/-- Superposition for the pairing field. -/
theorem pairGen_append [Fintype ι] [Fintype κ] (I : Innards ι) (J : Innards κ) :
    pairGen (I.append J) = pairGen I + pairGen J := by
  rw [pairGen_eq_kernelGen, pairGen_eq_kernelGen, pairGen_eq_kernelGen, kernelGen_append]

/-! ### What the pairing field shows of the innards -/

lemma pair_sub_left (y q q' : Plane × ℝ) : pair (y - q) q' = pair y q' - pair q q' := by
  simp only [pair, Prod.fst_sub, Prod.snd_sub, inner_sub_left]; ring

/-- A vector is determined by its pairings with all points measured from A. -/
theorem pair_fromA_inj {R R' : Plane × ℝ} (h : ∀ p : Point, pair R (fromA p) = pair R' (fromA p)) :
    R = R' := by
  set D := R - R' with hDdef
  have hD : pair D D = 0 := by
    have e : fromA ((D.1, 1 - D.2) : Point) = D := by
      simp only [fromA, sub_sub_cancel]
    have := h (D.1, 1 - D.2)
    rw [e] at this
    rw [hDdef, pair_sub_left, ← hDdef]; linarith
  have h1 : 0 ≤ inner ℝ D.1 D.1 := real_inner_self_nonneg
  have h2 : 0 ≤ D.2 * D.2 := mul_self_nonneg _
  unfold pair at hD
  have e1 : inner ℝ D.1 D.1 = 0 := by linarith
  have e2 : D.2 * D.2 = 0 := by linarith
  have hD0 : D = 0 := Prod.ext (inner_self_eq_zero.1 e1) (mul_self_eq_zero.1 e2)
  exact sub_eq_zero.1 hD0

/-- **Same field iff same resultant**, for any two families of weighted fact places (any numbers of
facts). -/
theorem field_eq_iff_resultant_eq [Fintype ι] [Fintype κ] (q : ι → Point) (w : ι → ℝ)
    (q' : κ → Point) (w' : κ → ℝ) :
    field q w = field q' w' ↔ resultant q w = resultant q' w' :=
  ⟨fun h => pair_fromA_inj fun p => congrFun h p, fun h => by funext p; unfold field; rw [h]⟩

/-- **What the outside sees of the inside: only the resultant.** Two innards (any numbers of facts)
generate the same pairing field everywhere iff they have the same resultant
`∑ w i • fromA (q i)`. -/
theorem pairGen_eq_iff [Fintype ι] [Fintype κ] (I : Innards ι) (J : Innards κ) :
    pairGen I = pairGen J ↔ resultant I.q I.w = resultant J.q J.w :=
  field_eq_iff_resultant_eq I.q I.w J.q J.w

/-- The field at the centre of the base is the vertical component of the resultant. -/
theorem pairGen_baseCentre [Fintype ι] (I : Innards ι) :
    pairGen I ((0 : Plane), (0 : ℝ)) = (resultant I.q I.w).2 :=
  pair_baseCentre _

/-- The field at height 1, a unit step along the `j`-th horizontal axis, is the `j`-th horizontal
component of the resultant. -/
theorem pairGen_single [Fintype ι] (I : Innards ι) (j : Fin 2) :
    pairGen I (EuclideanSpace.single j (1 : ℝ), 1) = (resultant I.q I.w).1 j := by
  simp [pairGen, field, pair, fromA, EuclideanSpace.inner_single_right]

/-- ADDED candidate encoding, adopts nothing. Reading a resultant off a field: the vector whose
pairing the field is, if there is one (else 0). -/
def readResultant (φ : PointField) : Plane × ℝ := by
  classical
  exact if h : ∃ R : Plane × ℝ, ∀ p, φ p = pair R (fromA p) then h.choose else 0

/-- **The field determines the resultant**: reading it off the pairing field gives it back. -/
theorem readResultant_pairGen [Fintype ι] (I : Innards ι) :
    readResultant (pairGen I) = resultant I.q I.w := by
  have h : ∃ R : Plane × ℝ, ∀ p, pairGen I p = pair R (fromA p) := ⟨_, fun _ => rfl⟩
  unfold readResultant
  simp only [h, ↓reduceDIte]
  exact pair_fromA_inj fun p => (h.choose_spec p).symm

lemma inner_dirVec (x : Plane) (θ : Real.Angle) :
    inner ℝ x (dirVec θ) = x 0 * Real.Angle.cos θ + x 1 * Real.Angle.sin θ := by
  simp [dirVec, PiLp.inner_apply, Fin.sum_univ_two]
  ring

lemma pair_basePlace (R : Plane × ℝ) (θ : Real.Angle) :
    pair R (fromA (toPoint (basePlace θ))) = 3 / 4 * inner ℝ R.1 (dirVec θ) + R.2 / 2 := by
  rw [pair_fromA_toPoint]
  show (3 / 4 : ℝ) * inner ℝ R.1 (dirVec θ) + R.2 * (1 - 1 / 2) = _
  ring

/-- ADDED candidate encoding, adopts nothing. Three wall places at half height, three quarters of
a unit from the axis, at directions 0, π and π/2. -/
def triDir : Fin 3 → Real.Angle := ![0, ((Real.pi : ℝ) : Real.Angle), ((Real.pi / 2 : ℝ) : Real.Angle)]

/-- **Three fixed places in the wall see the whole resultant**: two vectors with the same pairing
at the three places `basePlace (triDir k)` are equal. -/
theorem eq_of_three_places {R R' : Plane × ℝ}
    (h : ∀ k, pair R (fromA (toPoint (basePlace (triDir k)))) =
      pair R' (fromA (toPoint (basePlace (triDir k))))) : R = R' := by
  set D := R - R' with hDdef
  have hz : ∀ k, pair D (fromA (toPoint (basePlace (triDir k)))) = 0 := by
    intro k; rw [hDdef, pair_sub_left, h k, sub_self]
  have h0 := hz 0
  have h1 := hz 1
  have h2 := hz 2
  simp only [triDir, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons] at h0 h1 h2
  rw [pair_basePlace, inner_dirVec] at h0 h1 h2
  simp [Real.Angle.cos_coe, Real.Angle.sin_coe] at h0 h1 h2
  have e2 : D.2 = 0 := by linarith
  have e0 : D.1 0 = 0 := by linarith
  have e1 : D.1 1 = 0 := by linarith
  have hD0 : D = 0 := by
    refine Prod.ext ?_ e2
    ext j; fin_cases j
    · exact e0
    · exact e1
  exact sub_eq_zero.1 hD0

/-- **The outside sees exactly the resultant.** Two innards give the same pairing field at every
wall place (outside the cone, inside the cylinder) iff they have the same resultant. -/
theorem outside_sees_exactly_resultant [Fintype ι] [Fintype κ] (I : Innards ι) (J : Innards κ) :
    (∀ P : Place, InWall P → pairGen I (toPoint P) = pairGen J (toPoint P)) ↔
      resultant I.q I.w = resultant J.q J.w := by
  constructor
  · intro h
    exact eq_of_three_places fun k => h _ (basePlace_inWall _)
  · intro h P _
    rw [(pairGen_eq_iff I J).2 h]

/-! ### Three innards, one field -/

/-- ADDED, witness only, adopts nothing. A point on the axis at half height. -/
def qAxis : Point := ((0 : Plane), 1 / 2)
/-- ADDED, witness only. A point a quarter from the axis at half height, direction 0. -/
def qLeft : Point := ((1 / 4 : ℝ) • dirVec 0, 1 / 2)
/-- ADDED, witness only. Its mirror through the axis. -/
def qRight : Point := ((-(1 / 4) : ℝ) • dirVec 0, 1 / 2)
/-- ADDED, witness only. The centre of the base. -/
def qBase : Point := ((0 : Plane), 0)

lemma norm_quarter (c : ℝ) (hc : |c| = 1 / 4) : ‖c • dirVec 0‖ = 1 / 4 := by
  rw [norm_smul, norm_dirVec, Real.norm_eq_abs, hc, mul_one]

theorem qAxis_strict : qAxis ∈ cone ∧ ‖qAxis.1‖ < 1 - qAxis.2 := by
  refine ⟨⟨by norm_num [qAxis], by norm_num [qAxis], ?_⟩, ?_⟩ <;> simp [qAxis] <;> norm_num

theorem qLeft_strict : qLeft ∈ cone ∧ ‖qLeft.1‖ < 1 - qLeft.2 := by
  have h : ‖qLeft.1‖ = 1 / 4 := norm_quarter _ (by norm_num [abs_of_pos])
  refine ⟨⟨by norm_num [qLeft], by norm_num [qLeft], ?_⟩, ?_⟩
  · rw [h]; norm_num [qLeft]
  · rw [h]; norm_num [qLeft]

theorem qRight_strict : qRight ∈ cone ∧ ‖qRight.1‖ < 1 - qRight.2 := by
  have h : ‖qRight.1‖ = 1 / 4 := norm_quarter _ (by norm_num [abs_of_neg])
  refine ⟨⟨by norm_num [qRight], by norm_num [qRight], ?_⟩, ?_⟩
  · rw [h]; norm_num [qRight]
  · rw [h]; norm_num [qRight]

theorem qBase_mem : qBase ∈ cone := baseCentre_mem_cone

/-- ADDED, witness only, adopts nothing. One fact of weight 2 on the axis at half height. -/
def IAxis : Innards Unit := ⟨fun _ => qAxis, fun _ => 2, fun _ => qAxis_strict.1⟩

/-- ADDED, witness only, adopts nothing. Two facts of weight 1, a quarter left and right of the
axis at half height. -/
def ISym : Innards Bool :=
  ⟨fun b => if b then qLeft else qRight, fun _ => 1, fun b => by
    cases b
    · exact qRight_strict.1
    · exact qLeft_strict.1⟩

/-- ADDED, witness only, adopts nothing. One fact of weight 1 at the centre of the base. -/
def IBase : Innards Unit := ⟨fun _ => qBase, fun _ => 1, fun _ => qBase_mem⟩

theorem resultant_IAxis : resultant IAxis.q IAxis.w = ((0 : Plane), (1 : ℝ)) := by
  simp only [resultant, IAxis, Finset.univ_unique, Finset.sum_singleton, qAxis, fromA]
  ext
  · simp
  · simp; norm_num

theorem resultant_ISym : resultant ISym.q ISym.w = ((0 : Plane), (1 : ℝ)) := by
  simp only [resultant, ISym, Fintype.sum_bool, ite_true, Bool.false_eq_true, ite_false, qLeft,
    qRight, fromA, one_smul]
  ext
  · simp [neg_smul]
  · simp; norm_num

theorem resultant_IBase : resultant IBase.q IBase.w = ((0 : Plane), (1 : ℝ)) := by
  simp only [resultant, IBase, Finset.univ_unique, Finset.sum_singleton, qBase, fromA, one_smul]
  ext <;> simp

/-- **Three different innards, one field.** Two facts of weight 1 placed a quarter left and right
of the axis at half height, one fact of weight 2 on the axis at half height, and one fact of weight
1 at the centre of the base generate the same pairing field at every point. Their places are
pairwise different, the numbers of facts differ (2, 1, 1) and so do the total weights (2, 2, 1);
the first two lie strictly inside the cone. The outside does not see all of the inside: only the
resultant `(0, 1)`. -/
theorem one_field_three_innards :
    pairGen ISym = pairGen IAxis ∧ pairGen IAxis = pairGen IBase ∧
      (∀ b u, ISym.q b ≠ IAxis.q u) ∧ (∀ b u, ISym.q b ≠ IBase.q u) ∧
      (∀ u u', IAxis.q u ≠ IBase.q u') ∧
      ∑ i, IAxis.w i = 2 ∧ ∑ i, ISym.w i = 2 ∧ ∑ i, IBase.w i = 1 ∧
      (∀ b, ‖(ISym.q b).1‖ < 1 - (ISym.q b).2) ∧ ‖(IAxis.q ()).1‖ < 1 - (IAxis.q ()).2 := by
  have hL : ‖qLeft.1‖ = 1 / 4 := norm_quarter _ (by norm_num [abs_of_pos])
  have hR : ‖qRight.1‖ = 1 / 4 := norm_quarter _ (by norm_num [abs_of_neg])
  refine ⟨(pairGen_eq_iff _ _).2 (resultant_ISym.trans resultant_IAxis.symm),
    (pairGen_eq_iff _ _).2 (resultant_IAxis.trans resultant_IBase.symm), ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, qAxis_strict.2⟩
  · intro b u h
    have := congrArg (fun p : Point => ‖p.1‖) h
    cases b
    · simp only [ISym, IAxis, Bool.false_eq_true, ite_false] at this
      rw [hR] at this; simp [qAxis] at this
    · simp only [ISym, IAxis, ite_true] at this
      rw [hL] at this; simp [qAxis] at this
  · intro b u h
    have := congrArg (fun p : Point => ‖p.1‖) h
    cases b
    · simp only [ISym, IBase, Bool.false_eq_true, ite_false] at this
      rw [hR] at this; simp [qBase] at this
    · simp only [ISym, IBase, ite_true] at this
      rw [hL] at this; simp [qBase] at this
  · intro u u' h
    have := congrArg Prod.snd h
    simp [IAxis, IBase, qAxis, qBase] at this
  · simp [IAxis]
  · simp [ISym]
  · simp [IBase]
  · intro b; cases b
    · exact qRight_strict.2
    · exact qLeft_strict.2

/-! ### The shape's own field, and shape plus innards -/

/-- ADDED candidate encoding, adopts nothing. **The shape's own field**: horizontal distance from
the axis minus the cone's radius at the point's height. It is generated by the shape alone (it
takes no innards). On places it is `InsideInfluence`'s departure potential. Not claimed to be the
theory's field. -/
def shapeField : PointField := fun p => ‖p.1‖ - coneRadius p.2

/-- ADDED candidate encoding, adopts nothing. A field read at places. -/
def onPlaces (φ : PointField) : InsideInfluence.Potential := fun P => φ (toPoint P)

/-- On places the shape field is departure, `InsideInfluence`'s first candidate potential. -/
theorem onPlaces_shapeField : onPlaces shapeField = InsideInfluence.Candidate.pot .dep := by
  funext P
  show ‖(toPoint P).1‖ - coneRadius (toPoint P).2 = P.axisDist - coneRadius P.height
  rw [toPoint_axisDist]; rfl

/-- In the wall, the shape field is zero exactly on the cone's surface. -/
theorem shapeField_zero_iff {P : Place} (hP : InWall P) :
    onPlaces shapeField P = 0 ↔ toPoint P ∈ cone := by
  rw [onPlaces_shapeField]; exact InsideInfluence.Candidate.pot_eq_zero_iff_mem_cone .dep hP

/-- The slide at rate `r` multiplies the shape field by `1 - r` (the slide is `InsideInfluence`'s
steepest horizontal descent of departure). -/
theorem shapeField_slideBy {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) (P : Place) :
    onPlaces shapeField (slideBy r P) = (1 - r) * onPlaces shapeField P := by
  rw [onPlaces_shapeField]; exact InsideInfluence.Candidate.pot_slideBy .dep hr P

/-- ADDED candidate encoding, adopts nothing. **Shape plus innards**: a fixed shape field `S` added
to a generator's field. Neither summand is claimed to be the theory's. -/
def combinedGen (S : PointField) (G : Generator ι) : Generator ι := fun I => S + G I

/-- With no innards, the combined field of a kernel generator is the shape field alone. -/
theorem combinedGen_empty (S : PointField) (K : Point → Point → ℝ) :
    combinedGen S (kernelGen K) emptyInnards = S := by
  simp [combinedGen, kernelGen_empty]

/-- Adding the shape field changes nothing about what the field tells apart. -/
theorem combinedGen_eq_iff (S : PointField) (G : Generator ι) (I J : Innards ι) :
    combinedGen S G I = combinedGen S G J ↔ G I = G J :=
  add_right_inj S

/-- With the shape field added, the pairing field still shows exactly the resultant. -/
theorem combined_pair_eq_iff [Fintype ι] [Fintype κ] (S : PointField) (I : Innards ι)
    (J : Innards κ) :
    S + pairGen I = S + pairGen J ↔ resultant I.q I.w = resultant J.q J.w :=
  (add_right_inj S).trans (pairGen_eq_iff I J)

/-! ## 2. Response: the state of expression at fixed places

The fixed places are `FixedPlaces.FixedCells` (Will: "cell is "a fixed place""), inside the
cylinder when they are `FixedModelCells` (W-088); every result below holds for any fixed cells, so
in particular for `F.toFixedCells` of fixed model cells. The state is `σ : Label → ℕ → E`, the
`exprState` of `FixedCellsWithState`, with `E` left open. -/

variable {Label E : Type*}

/-- ADDED candidate encoding, adopts nothing. **The local field data, value only**: the field of
moment `n` at the fixed place of `l`. -/
def placeValue (F : FixedCells Label ℕ) (φ : ℕ → PointField) (l : Label) (n : ℕ) : ℝ :=
  φ n (toPoint (F.place l))

/-- ADDED candidate encoding, adopts nothing. **A response law, left open**: at every moment the
state at each fixed place becomes `resp` of its own state and the field's value at that place.
`resp` is a free parameter; none is put forward. -/
def FollowsResponse (F : FixedCells Label ℕ) (φ : ℕ → PointField) (resp : E → ℝ → E)
    (σ : Label → ℕ → E) : Prop :=
  ∀ l n, σ l (n + 1) = resp (σ l n) (placeValue F φ l n)

/-- ADDED candidate encoding, adopts nothing. Fixed cells with a state whose state follows a
response law. -/
def Responds (G : FixedCellsWithState Label ℕ E) (φ : ℕ → PointField) (resp : E → ℝ → E) :
    Prop :=
  FollowsResponse G.toFixedCells φ resp G.exprState

/-- ADDED candidate encoding, adopts nothing. The run of a response law from a start. -/
def responseRun (F : FixedCells Label ℕ) (φ : ℕ → PointField) (resp : E → ℝ → E)
    (σ0 : Label → E) (l : Label) : ℕ → E
  | 0 => σ0 l
  | n + 1 => resp (responseRun F φ resp σ0 l n) (placeValue F φ l n)

theorem responseRun_follows (F : FixedCells Label ℕ) (φ : ℕ → PointField) (resp : E → ℝ → E)
    (σ0 : Label → E) : FollowsResponse F φ resp (responseRun F φ resp σ0) :=
  fun _ _ => rfl

/-- **Existence and uniqueness**: a state follows a response law iff it is the run from its own
start. -/
theorem followsResponse_iff {F : FixedCells Label ℕ} {φ : ℕ → PointField} {resp : E → ℝ → E}
    {σ : Label → ℕ → E} :
    FollowsResponse F φ resp σ ↔ σ = responseRun F φ resp (fun l => σ l 0) := by
  constructor
  · intro h
    funext l n
    induction n with
    | zero => rfl
    | succ n ih => rw [h l n, ih]; rfl
  · intro h
    rw [h]
    exact responseRun_follows _ _ _ _

/-- On any fixed cells, any field history, response law and start give fixed cells with a state
that responds. -/
theorem exists_responds (F : FixedCells Label ℕ) (φ : ℕ → PointField) (resp : E → ℝ → E)
    (σ0 : Label → E) :
    ∃ G : FixedCellsWithState Label ℕ E, G.toFixedCells = F ∧ Responds G φ resp ∧
      ∀ l, G.exprState l 0 = σ0 l :=
  ⟨withState F (responseRun F φ resp σ0), rfl, responseRun_follows _ _ _ _, fun _ => rfl⟩

/-- **Locality, one step.** True by construction (the response is defined to read only the
place's own state and the field's value there): an encoding choice, not a result. The next state
at a place depends only on its own state and the field's value at it: two places (of any two lattices, under any two fields) with the same state
and the same value have the same next state. -/
theorem response_step_local {F F' : FixedCells Label ℕ} {φ ψ : ℕ → PointField}
    {resp : E → ℝ → E} {σ σ' : Label → ℕ → E} (hσ : FollowsResponse F φ resp σ)
    (hσ' : FollowsResponse F' ψ resp σ') {l l' : Label} {n : ℕ} (he : σ l n = σ' l' n)
    (hv : placeValue F φ l n = placeValue F' ψ l' n) : σ l (n + 1) = σ' l' (n + 1) := by
  rw [hσ l n, hσ' l' n, he, hv]

/-- **Locality.** True by construction of the encoding (see `response_step_local`), not a
result. A place's whole state history is fixed by its start and the field's values at
that place alone: two places (of any two lattices, under any two field histories) reading the
same values at every moment, from the same start, have the same history, however the fields
differ elsewhere. -/
theorem response_local {F F' : FixedCells Label ℕ} {φ ψ : ℕ → PointField} {resp : E → ℝ → E}
    {σ σ' : Label → ℕ → E} (hσ : FollowsResponse F φ resp σ) (hσ' : FollowsResponse F' ψ resp σ')
    {l l' : Label} (hv : ∀ n, placeValue F φ l n = placeValue F' ψ l' n) (h0 : σ l 0 = σ' l' 0) :
    ∀ n, σ l n = σ' l' n := by
  intro n
  induction n with
  | zero => exact h0
  | succ n ih => exact response_step_local hσ hσ' ih (hv n)

/-- **Constant field, fixed point, constant state.** If the value at a place is the same `c` at
every moment and `e` is a fixed point of `resp · c`, a state starting at `e` stays at `e`. -/
theorem response_const {F : FixedCells Label ℕ} {φ : ℕ → PointField} {resp : E → ℝ → E}
    {σ : Label → ℕ → E} (hσ : FollowsResponse F φ resp σ) {l : Label} {c : ℝ} {e : E}
    (hc : ∀ n, placeValue F φ l n = c) (hfix : resp e c = e) (h0 : σ l 0 = e) :
    ∀ n, σ l n = e := by
  intro n
  induction n with
  | zero => exact h0
  | succ n ih => rw [hσ l n, ih, hc n, hfix]

/-- **Same field, same state history**, at every place. -/
theorem same_field_same_history {F : FixedCells Label ℕ} {φ ψ : ℕ → PointField}
    {resp : E → ℝ → E} {σ σ' : Label → ℕ → E} (hσ : FollowsResponse F φ resp σ)
    (hσ' : FollowsResponse F ψ resp σ') (hφ : ∀ n, φ n = ψ n) (h0 : ∀ l, σ l 0 = σ' l 0) :
    σ = σ' :=
  funext fun l => funext fun n =>
    response_local hσ hσ' (fun k => by simp only [placeValue, hφ k]) (h0 l) n

/-- **Same resultant, same state history.** Two innards histories (any numbers of facts) whose
resultants agree at every moment drive the same state history at every fixed place, whatever the
response law. -/
theorem same_resultant_same_history [Fintype ι] [Fintype κ] {F : FixedCells Label ℕ}
    {resp : E → ℝ → E} {I : ℕ → Innards ι} {J : ℕ → Innards κ}
    (hR : ∀ n, resultant (I n).q (I n).w = resultant (J n).q (J n).w) {σ σ' : Label → ℕ → E}
    (hσ : FollowsResponse F (fun n => pairGen (I n)) resp σ)
    (hσ' : FollowsResponse F (fun n => pairGen (J n)) resp σ') (h0 : ∀ l, σ l 0 = σ' l 0) :
    σ = σ' :=
  same_field_same_history hσ hσ' (fun n => (pairGen_eq_iff _ _).2 (hR n)) h0

/-- **Expressionspace cannot tell the three innards apart.** On any fixed lattice, under any
response law that reads only the pairing field's value at its place (the encoding gives it
nothing else), from any start, the three innards of `one_field_three_innards` (held still) drive
one and the same state history at every place. -/
theorem expressionspace_cannot_tell (F : FixedCells Label ℕ) (resp : E → ℝ → E)
    (σ0 : Label → E) :
    responseRun F (fun _ => pairGen ISym) resp σ0 = responseRun F (fun _ => pairGen IAxis) resp σ0 ∧
      responseRun F (fun _ => pairGen IAxis) resp σ0 =
        responseRun F (fun _ => pairGen IBase) resp σ0 := by
  obtain ⟨h1, h2, -⟩ := one_field_three_innards
  exact ⟨by rw [h1], by rw [h2]⟩

/-- ADDED, witness only, adopts nothing: the response that **reads** the field, the new state
being the value at the place. Not put forward as a law. -/
def readResp : ℝ → ℝ → ℝ := fun _ v => v

/-- ADDED candidate encoding, adopts nothing. Three fixed places in the wall, at half height and
three quarters of a unit from the axis, at directions 0, π and π/2, all present at every moment. -/
def triLattice : FixedModelCells (Fin 3) ℕ where
  place k := basePlace (triDir k)
  present _ := univ
  outside k := (basePlace_inWall (triDir k)).1.1
  height_lt_one k := (basePlace_inWall (triDir k)).1.2
  inside_wall k := (basePlace_inWall (triDir k)).2

/-- **No less than the resultant, either.** Reading the field at three fixed wall places tells
apart any two innards with different resultants: the state histories of the reading response under
the two (held still) agree iff the resultants do. With `expressionspace_cannot_tell`: what a
response at fixed places can know of the innards is exactly the resultant. -/
theorem resultant_seen [Fintype ι] [Fintype κ] (I : Innards ι) (J : Innards κ) (σ0 : Fin 3 → ℝ) :
    responseRun triLattice.toFixedCells (fun _ => pairGen I) readResp σ0 =
        responseRun triLattice.toFixedCells (fun _ => pairGen J) readResp σ0 ↔
      resultant I.q I.w = resultant J.q J.w := by
  constructor
  · intro h
    exact eq_of_three_places fun k => congrFun (congrFun h k) 1
  · intro h
    rw [(pairGen_eq_iff I J).2 h]

/-! ### Second variant: value and derivative at the place -/

/-- ADDED candidate encoding, adopts nothing. **Local field data, value and derivative**: the
field's value at the place and its Fréchet derivative there (Mathlib's `fderiv`, which is 0 where
the field is not differentiable). His "gradient" is one of his examples only, not a ruling. -/
def placeData (F : FixedCells Label ℕ) (φ : ℕ → PointField) (l : Label) (n : ℕ) :
    ℝ × (Point →L[ℝ] ℝ) :=
  (φ n (toPoint (F.place l)), fderiv ℝ (φ n) (toPoint (F.place l)))

/-- ADDED candidate encoding, adopts nothing. A response law reading value and derivative, left
open. -/
def FollowsResponseGrad (F : FixedCells Label ℕ) (φ : ℕ → PointField)
    (resp : E → ℝ × (Point →L[ℝ] ℝ) → E) (σ : Label → ℕ → E) : Prop :=
  ∀ l n, σ l (n + 1) = resp (σ l n) (placeData F φ l n)

/-- The value-only law is the special case that ignores the derivative. -/
theorem followsResponse_iff_grad {F : FixedCells Label ℕ} {φ : ℕ → PointField}
    {resp : E → ℝ → E} {σ : Label → ℕ → E} :
    FollowsResponse F φ resp σ ↔ FollowsResponseGrad F φ (fun e d => resp e d.1) σ :=
  Iff.rfl

/-- The derivative of the pairing field is the constant form `gradForm` of the resultant
(`ContentLink.hasFDerivAt_field`). -/
theorem fderiv_pairGen [Fintype ι] (I : Innards ι) (p : Point) :
    fderiv ℝ (pairGen I) p = gradForm (resultant I.q I.w) :=
  (hasFDerivAt_field I.q I.w p).fderiv

/-- Same field, same history, for the value-and-derivative variant. -/
theorem grad_same_field_same_history {F : FixedCells Label ℕ} {φ ψ : ℕ → PointField}
    {resp : E → ℝ × (Point →L[ℝ] ℝ) → E} {σ σ' : Label → ℕ → E}
    (hσ : FollowsResponseGrad F φ resp σ) (hσ' : FollowsResponseGrad F ψ resp σ')
    (hφ : ∀ n, φ n = ψ n) (h0 : ∀ l, σ l 0 = σ' l 0) : σ = σ' := by
  funext l n
  induction n with
  | zero => exact h0 l
  | succ n ih => rw [hσ l n, hσ' l n, ih]; simp only [placeData, hφ n]

/-- Same resultant, same history, for the value-and-derivative variant: reading the gradient too
does not see more of the innards. -/
theorem grad_same_resultant_same_history [Fintype ι] [Fintype κ] {F : FixedCells Label ℕ}
    {resp : E → ℝ × (Point →L[ℝ] ℝ) → E} {I : ℕ → Innards ι} {J : ℕ → Innards κ}
    (hR : ∀ n, resultant (I n).q (I n).w = resultant (J n).q (J n).w) {σ σ' : Label → ℕ → E}
    (hσ : FollowsResponseGrad F (fun n => pairGen (I n)) resp σ)
    (hσ' : FollowsResponseGrad F (fun n => pairGen (J n)) resp σ') (h0 : ∀ l, σ l 0 = σ' l 0) :
    σ = σ' :=
  grad_same_field_same_history hσ hσ' (fun n => (pairGen_eq_iff _ _).2 (hR n)) h0

/-! ## 3. Back-action (open, marked)

Whether the state of expressionspace acts back on the innards (his "reflection of that
projection") is open. Below the update is a free parameter; nothing is chosen. -/

/-- ADDED candidate encoding, adopts nothing. **A coupled system**: a generator from innards (of
any type `Inn`) to fields, a response law, and an update of the innards from the innards and the
state at every place. All three are free parameters. -/
structure Coupled (Label E Inn : Type*) where
  gen : Inn → PointField
  resp : E → ℝ → E
  upd : Inn → (Label → E) → Inn

/-- ADDED candidate encoding, adopts nothing. A coupled history: the state responds to the field
of the innards of each moment, and the innards of the next moment are the update of the innards
and the state of this one. -/
def FollowsCoupled {Inn : Type*} (F : FixedCells Label ℕ) (K : Coupled Label E Inn)
    (inn : ℕ → Inn) (σ : Label → ℕ → E) : Prop :=
  FollowsResponse F (fun n => K.gen (inn n)) K.resp σ ∧
    ∀ n, inn (n + 1) = K.upd (inn n) (fun l => σ l n)

/-- ADDED candidate encoding, adopts nothing. The coupled run from a start. -/
def coupledRun {Inn : Type*} (F : FixedCells Label ℕ) (K : Coupled Label E Inn) (i0 : Inn)
    (σ0 : Label → E) : ℕ → Inn × (Label → E)
  | 0 => (i0, σ0)
  | n + 1 =>
    ((K.upd (coupledRun F K i0 σ0 n).1 (coupledRun F K i0 σ0 n).2),
      fun l => K.resp ((coupledRun F K i0 σ0 n).2 l)
        (K.gen (coupledRun F K i0 σ0 n).1 (toPoint (F.place l))))

theorem coupledRun_follows {Inn : Type*} (F : FixedCells Label ℕ) (K : Coupled Label E Inn)
    (i0 : Inn) (σ0 : Label → E) :
    FollowsCoupled F K (fun n => (coupledRun F K i0 σ0 n).1)
      (fun l n => (coupledRun F K i0 σ0 n).2 l) :=
  ⟨fun _ _ => rfl, fun _ => rfl⟩

/-- A coupled history is fixed by its start. -/
theorem followsCoupled_unique {Inn : Type*} {F : FixedCells Label ℕ} {K : Coupled Label E Inn}
    {inn inn' : ℕ → Inn} {σ σ' : Label → ℕ → E} (h : FollowsCoupled F K inn σ)
    (h' : FollowsCoupled F K inn' σ') (hi : inn 0 = inn' 0) (hs : ∀ l, σ l 0 = σ' l 0) :
    ∀ n, inn n = inn' n ∧ ∀ l, σ l n = σ' l n := by
  intro n
  induction n with
  | zero => exact ⟨hi, hs⟩
  | succ n ih =>
    obtain ⟨ih1, ih2⟩ := ih
    refine ⟨?_, fun l => ?_⟩
    · rw [h.2 n, h'.2 n, ih1]; congr 1; funext l; exact ih2 l
    · rw [h.1 l n, h'.1 l n, ih2 l]; simp only [placeValue, ih1]

/-- **An update that ignores the state: the innards follow their own course.** If the update is
`f` of the innards alone, the innards at moment `n` are `f` applied `n` times to the start. -/
theorem oneWay_innards {Inn : Type*} {F : FixedCells Label ℕ} {K : Coupled Label E Inn}
    {f : Inn → Inn} (hu : ∀ i e, K.upd i e = f i) {inn : ℕ → Inn} {σ : Label → ℕ → E}
    (h : FollowsCoupled F K inn σ) : ∀ n, inn n = f^[n] (inn 0) := by
  intro n
  induction n with
  | zero => rfl
  | succ n ih => rw [h.2 n, hu, ih, Function.iterate_succ_apply']

/-- Under such an update, two coupled histories from the same innards have the same innards at
every moment, whatever their states: the state does not reach the innards. -/
theorem oneWay_innards_ignore_state {Inn : Type*} {F : FixedCells Label ℕ}
    {K : Coupled Label E Inn} {f : Inn → Inn} (hu : ∀ i e, K.upd i e = f i) {inn inn' : ℕ → Inn}
    {σ σ' : Label → ℕ → E} (h : FollowsCoupled F K inn σ) (h' : FollowsCoupled F K inn' σ')
    (hi : inn 0 = inn' 0) : inn = inn' := by
  funext n; rw [oneWay_innards hu h, oneWay_innards hu h', hi]

/-- **Driven one way**: under such an update, the state follows the response to the field of the
innards' own course. -/
theorem oneWay_state_driven {Inn : Type*} {F : FixedCells Label ℕ} {K : Coupled Label E Inn}
    {f : Inn → Inn} (hu : ∀ i e, K.upd i e = f i) {inn : ℕ → Inn} {σ : Label → ℕ → E}
    (h : FollowsCoupled F K inn σ) :
    FollowsResponse F (fun n => K.gen (f^[n] (inn 0))) K.resp σ := by
  intro l n
  rw [h.1 l n]
  simp only [placeValue, oneWay_innards hu h n]

/-- ADDED, witness only, adopts nothing: an update that sets every fact's weight to the state of
the one fixed place. Not put forward. -/
def weightFromState : Innards Unit → (Unit → ℝ) → Innards Unit :=
  fun I e => I.reweight fun _ => e ()

/-- ADDED, witness only, adopts nothing: the coupled system with the pairing generator, the
reading response and `weightFromState`. -/
def witnessCoupled : Coupled Unit ℝ (Innards Unit) := ⟨pairGen, readResp, weightFromState⟩

/-- ADDED, witness only: one fixed place in the wall, `basePlace 0`, present at every moment. -/
def oneLattice : FixedModelCells Unit ℕ where
  place _ := basePlace 0
  present _ := univ
  outside _ := (basePlace_inWall 0).1.1
  height_lt_one _ := (basePlace_inWall 0).1.2
  inside_wall _ := (basePlace_inWall 0).2

/-- **A labelled witness of back-action**: with a state-dependent update, two coupled histories
from the same innards and different states (0 and 1 at the one place) have different fields at
moment 1 (at the centre of the base, 0 against 1/2). The state changes the field. No update is
chosen by this. -/
theorem backAction_witness :
    let h0 := coupledRun oneLattice.toFixedCells witnessCoupled IAxis (fun _ => 0)
    let h1 := coupledRun oneLattice.toFixedCells witnessCoupled IAxis (fun _ => 1)
    FollowsCoupled oneLattice.toFixedCells witnessCoupled (fun n => (h0 n).1)
        (fun l n => (h0 n).2 l) ∧
      FollowsCoupled oneLattice.toFixedCells witnessCoupled (fun n => (h1 n).1)
        (fun l n => (h1 n).2 l) ∧
      (h0 0).1 = (h1 0).1 ∧
      witnessCoupled.gen (h0 1).1 ((0 : Plane), 0) = 0 ∧
      witnessCoupled.gen (h1 1).1 ((0 : Plane), 0) = 1 / 2 ∧
      witnessCoupled.gen (h0 1).1 ≠ witnessCoupled.gen (h1 1).1 := by
  intro h0 h1
  have e : ∀ c : ℝ, witnessCoupled.gen (IAxis.reweight fun _ => c) ((0 : Plane), 0) = c / 2 := by
    intro c
    show pairGen (IAxis.reweight fun _ => c) ((0 : Plane), 0) = c / 2
    rw [pairGen_baseCentre]
    simp [resultant, Innards.reweight, IAxis, qAxis, fromA]
    ring
  have a0 : witnessCoupled.gen (h0 1).1 ((0 : Plane), 0) = 0 := by
    show witnessCoupled.gen (IAxis.reweight fun _ => (0 : ℝ)) ((0 : Plane), 0) = 0
    rw [e]; norm_num
  have a1 : witnessCoupled.gen (h1 1).1 ((0 : Plane), 0) = 1 / 2 := by
    show witnessCoupled.gen (IAxis.reweight fun _ => (1 : ℝ)) ((0 : Plane), 0) = 1 / 2
    rw [e]
  refine ⟨coupledRun_follows _ _ _ _, coupledRun_follows _ _ _ _, rfl, a0, a1, fun h => ?_⟩
  have := congrFun h ((0 : Plane), 0)
  rw [a0, a1] at this
  norm_num at this

/-! ## 4. The coordinate transformation: moving cells and fixed places with a state

His statement: calling cells "fixed" is, "in the physics sense", a coordinate transformation. In
Lean: a moving description (`Cells Label ℕ`, a place per label per moment) and a fixed description
(the fixed places themselves, `Place`, each carrying at each moment the set of labels at it, its
**occupancy**) determine each other, and every step law on the moving side becomes a transported
law on the fixed side. So `FixedCells`' "cannot hold" results do not say that motion is lost in the
fixed frame: they say a moving history is not a history of fixed labels, while the same history,
re-read at fixed places, is a state that changes by the transported law.

The transported law is not local in the sense of §2: the occupancy at `x` at the next moment reads
the occupancy at every place `y` whose occupants step to `x`. -/

variable {M : Type*}

/-- ADDED candidate encoding, adopts nothing. **Occupancy**: at moment `s`, the present labels
whose place is `x`. The state carried by the fixed place `x`. -/
def occ (C : Cells Label M) (s : M) (x : Place) : Set Label :=
  {l | l ∈ C.present s ∧ C.place l s = x}

/-- ADDED candidate encoding, adopts nothing. **The transported step law** on an occupancy
state: the occupants of `x` at the next moment are the labels, at any place `y` now, whose step
takes `y` to `x`. -/
def FollowsOccStep (step : Label → ℕ → Place → Place) (O : ℕ → Place → Set Label) : Prop :=
  ∀ n x, O (n + 1) x = {l | ∃ y, l ∈ O n y ∧ step l n y = x}

/-- **The translation, for any step law.** Moving cells follow a step law (`FixedPlaces.FollowsStep`)
iff their occupancy follows the transported law at the fixed places. -/
theorem followsStep_iff_occ (step : Label → ℕ → Place → Place) (C : Cells Label ℕ) :
    FollowsStep step C ↔ FollowsOccStep step (occ C) := by
  constructor
  · intro h n x
    ext l
    simp only [occ, mem_ofPred_eq]
    rw [(h n).1]
    constructor
    · rintro ⟨hl, hx⟩
      exact ⟨_, ⟨hl, rfl⟩, by rw [← (h n).2 l hl]; exact hx⟩
    · rintro ⟨y, ⟨hl, rfl⟩, hx⟩
      exact ⟨hl, by rw [(h n).2 l hl]; exact hx⟩
  · intro h n
    have key : ∀ l x, (l ∈ C.present (n + 1) ∧ C.place l (n + 1) = x) ↔
        (l ∈ C.present n ∧ step l n (C.place l n) = x) := by
      intro l x
      have := Set.ext_iff.1 (h n x) l
      simp only [occ, mem_ofPred_eq] at this
      rw [this]
      constructor
      · rintro ⟨y, ⟨hl, rfl⟩, hx⟩; exact ⟨hl, hx⟩
      · rintro ⟨hl, hx⟩; exact ⟨_, ⟨hl, rfl⟩, hx⟩
    refine ⟨?_, fun l hl => ((key l _).2 ⟨hl, rfl⟩).2⟩
    ext l
    exact ⟨fun hl => ((key l _).1 ⟨hl, rfl⟩).1, fun hl => ((key l _).2 ⟨hl, rfl⟩).1⟩

/-- ADDED candidate encoding, adopts nothing. The transported slide. -/
def FollowsOccSlide (rate : Label → ℕ → ℝ) (O : ℕ → Place → Set Label) : Prop :=
  FollowsOccStep (fun l n => slideBy (rate l n)) O

/-- **The slide, translated**: moving cells follow the slide iff their occupancy follows the
transported slide. -/
theorem followsSlide_iff_occ (C : Cells Label ℕ) (rate : Label → ℕ → ℝ) :
    FollowsSlide C rate ↔ FollowsOccSlide rate (occ C) :=
  followsSlide_iff_step.trans (followsStep_iff_occ _ C)

/-- **The content step of `ContentLink`, translated** (`FixedPlaces.FollowsContentHeld`). -/
theorem followsContentHeld_iff_occ {V : Type*} [Fintype ι] {C : Cells Label ℕ}
    (S : StaleFactspace C V) (q : ι → Point) (weights : V → ι → ℝ) (r : ℝ) :
    FollowsContentHeld S q weights r ↔
      FollowsOccStep (fun l n => contentStep (resultant q (weights (S.version (S.held l n)))) r)
        (occ C) :=
  followsStep_iff_occ _ C

/-! ### Recovering the moving description from occupancy -/

/-- ADDED candidate encoding, adopts nothing. Each label is at most at one place at each moment. -/
def SingleSited (O : M → Place → Set Label) : Prop :=
  ∀ s l x y, l ∈ O s x → l ∈ O s y → x = y

/-- ADDED candidate encoding, adopts nothing. Only cell places are occupied. -/
def CellSupported (O : M → Place → Set Label) : Prop := ∀ s x l, l ∈ O s x → IsCell x

theorem occ_singleSited (C : Cells Label M) : SingleSited (occ C) :=
  fun _ _ _ _ hx hy => hx.2.symm.trans hy.2

theorem occ_cellSupported (C : Cells Label M) : CellSupported (occ C) := by
  rintro s x l ⟨-, rfl⟩
  exact ⟨C.outside l s, C.height_lt_one l s⟩

/-- ADDED candidate encoding, adopts nothing. **The moving description read off an occupancy
state**: a label is present when it occupies some place, and its place is that place (an absent
label is parked at `SlideLaw.restCell`). -/
def ofOcc (O : M → Place → Set Label) (hc : CellSupported O) : Cells Label M := by
  classical
  exact
    { place := fun l s => if h : ∃ x, l ∈ O s x then h.choose else restCell
      present := fun s => {l | ∃ x, l ∈ O s x}
      outside := fun l s => by
        by_cases h : ∃ x, l ∈ O s x
        · simp only [h, ↓reduceDIte]; exact (hc s _ l h.choose_spec).1
        · simp only [h, ↓reduceDIte]; exact restCell_isCell.1
      height_lt_one := fun l s => by
        by_cases h : ∃ x, l ∈ O s x
        · simp only [h, ↓reduceDIte]; exact (hc s _ l h.choose_spec).2
        · simp only [h, ↓reduceDIte]; exact restCell_isCell.2 }

/-- **Fixed to moving to fixed is the identity**: a single-sited occupancy state is the occupancy
of the cells read off it. -/
theorem occ_ofOcc {O : M → Place → Set Label} (hs : SingleSited O) (hc : CellSupported O) :
    occ (ofOcc O hc) = O := by
  classical
  funext s x
  ext l
  simp only [occ, ofOcc, mem_ofPred_eq]
  constructor
  · rintro ⟨h, hx⟩
    simp only [h, ↓reduceDIte] at hx
    rw [← hx]; exact h.choose_spec
  · intro hl
    have h : ∃ x, l ∈ O s x := ⟨x, hl⟩
    refine ⟨h, ?_⟩
    simp only [h, ↓reduceDIte]
    exact hs s l _ _ h.choose_spec hl

/-- **Moving to fixed to moving keeps presence.** -/
theorem ofOcc_occ_present (C : Cells Label M) :
    (ofOcc (occ C) (occ_cellSupported C)).present = C.present := by
  funext s; ext l
  simp only [ofOcc, occ, mem_ofPred_eq]
  exact ⟨fun ⟨_, hl, _⟩ => hl, fun hl => ⟨_, hl, rfl⟩⟩

/-- **Moving to fixed to moving keeps every present label's place.** (An absent label's place is
not recorded by occupancy; no law of today's modules reads it.) -/
theorem ofOcc_occ_place (C : Cells Label M) {l : Label} {s : M} (hl : l ∈ C.present s) :
    (ofOcc (occ C) (occ_cellSupported C)).place l s = C.place l s := by
  classical
  have h : ∃ x, l ∈ occ C s x := ⟨_, hl, rfl⟩
  simp only [ofOcc, h, ↓reduceDIte]
  exact h.choose_spec.2.symm

/-- **Occupancy determines the moving description** up to the places of absent labels. -/
theorem occ_eq_iff (C C' : Cells Label M) :
    occ C = occ C' ↔ C.present = C'.present ∧ ∀ s, ∀ l ∈ C.present s, C.place l s = C'.place l s := by
  constructor
  · intro h
    have hp : C.present = C'.present := by
      rw [← ofOcc_occ_present C, ← ofOcc_occ_present C']
      simp only [h]
    refine ⟨hp, fun s l hl => ?_⟩
    have h1 : l ∈ occ C s (C.place l s) := ⟨hl, rfl⟩
    rw [h] at h1
    exact h1.2.symm
  · rintro ⟨hp, hpl⟩
    funext s x; ext l
    simp only [occ, mem_ofPred_eq]
    constructor
    · rintro ⟨hl, hx⟩; exact ⟨hp ▸ hl, by rw [← hpl s l hl]; exact hx⟩
    · rintro ⟨hl, hx⟩
      have hl' : l ∈ C.present s := by rw [hp]; exact hl
      exact ⟨hl', by rw [hpl s l hl']; exact hx⟩

/-! ### Pairing with `FixedCells.slide_not_fixed` -/

/-- **Two frames for one slide history.** Under the hypotheses of `FixedPlaces.slide_not_fixed`
(a present label off the surface with some rate in `(0, 1]`): the moving history is not a history
of fixed labels (`slide_not_fixed`), its occupancy at the fixed places follows the transported
slide (`followsSlide_iff_occ`), and the label's motion appears in the fixed frame as a change of
state: at some moment it occupies a fixed place that it no longer occupies at the next. -/
theorem slide_frames {C : Cells Label ℕ} {rate : Label → ℕ → ℝ} (h : FollowsSlide C rate)
    {l : Label} (hl : l ∈ C.present 0) (hd : 0 < (C.place l 0).departure)
    (hr : ∃ n, rate l n ∈ Ioc (0 : ℝ) 1) :
    ¬ IsFixed C ∧ FollowsOccSlide rate (occ C) ∧
      ∃ n x, l ∈ occ C n x ∧ l ∉ occ C (n + 1) x := by
  refine ⟨slide_not_fixed h hl hd hr, (followsSlide_iff_occ C rate).1 h, ?_⟩
  by_contra H
  push Not at H
  have hconst : ∀ n, C.place l n = C.place l 0 := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih =>
      have := H n (C.place l n) ⟨h.mem_present hl n, rfl⟩
      rw [this.2, ih]
  obtain ⟨n, hn⟩ := hr
  have e : slideBy (rate l n) (C.place l n) = C.place l n := by
    have hs : C.place l (n + 1) = slideBy (rate l n) (C.place l n) :=
      ((followsSlide_iff_step.1 h) n).2 l (h.mem_present hl n)
    rw [← hs, hconst (n + 1), hconst n]
  rcases (slideBy_eq_self_iff (Ioc_subset_Icc_self hn) _).1 e with h0 | h0
  · exact hn.1.ne' h0
  · rw [hconst n] at h0; exact hd.ne' h0

/-! ### On the lattice of all wall places, as a state of expression -/

/-- ADDED candidate encoding, adopts nothing. A place in the wall (`InWall`: a cell place within
distance 1 of the axis, W-088). -/
abbrev WallPlace := {P : Place // InWall P}

/-- ADDED candidate encoding, adopts nothing. **The lattice of all wall places** as fixed model
cells: each wall place is its own label, present at every moment. -/
def wallLattice (M : Type*) : FixedModelCells WallPlace M where
  place x := x.1
  present _ := univ
  outside x := x.2.1.1
  height_lt_one x := x.2.1.2
  inside_wall x := x.2.2

/-- ADDED candidate encoding, adopts nothing. **Occupancy as a state of expression** on the wall
lattice: the state carried by the wall place `x` at moment `s` is the set of labels of the model
cells `C` there. -/
def occState (C : ModelCells Label M) : FixedCellsWithState WallPlace M (Set Label) :=
  withState (wallLattice M).toFixedCells fun x s => occ C.toCells s x.1

/-- For model cells nothing occupies a place off the wall. -/
theorem occ_off_wall (C : ModelCells Label M) {s : M} {x : Place} (hx : ¬ InWall x) :
    occ C.toCells s x = ∅ := by
  ext l
  simp only [occ, mem_ofPred_eq, mem_empty_iff_false, iff_false, not_and]
  rintro - rfl
  exact hx (ModelCells.inWall C l s)

/-- **The slide, translated onto the wall lattice.** Model cells follow the slide iff their
occupancy state on the lattice of all wall places follows the transported slide there. -/
theorem followsSlide_iff_wallState (C : ModelCells Label ℕ) (rate : Label → ℕ → ℝ) :
    FollowsSlide C.toCells rate ↔ ∀ n (x : WallPlace),
      (occState C).exprState x (n + 1) =
        {l | ∃ y : WallPlace, l ∈ (occState C).exprState y n ∧ slideBy (rate l n) y.1 = x.1} := by
  rw [followsSlide_iff_occ]
  have hin : ∀ n y l, l ∈ occ C.toCells n y → InWall y := by
    rintro n y l ⟨-, rfl⟩; exact ModelCells.inWall C l n
  constructor
  · intro h n x
    show occ C.toCells (n + 1) x.1 = _
    rw [h n x.1]
    ext l
    simp only [mem_ofPred_eq]
    constructor
    · rintro ⟨y, hy, hx⟩; exact ⟨⟨y, hin n y l hy⟩, hy, hx⟩
    · rintro ⟨y, hy, hx⟩; exact ⟨y.1, hy, hx⟩
  · intro h n x
    by_cases hx : InWall x
    · have := h n ⟨x, hx⟩
      change occ C.toCells (n + 1) x = _ at this
      rw [this]
      ext l
      simp only [mem_ofPred_eq]
      constructor
      · rintro ⟨y, hy, hx'⟩; exact ⟨y.1, hy, hx'⟩
      · rintro ⟨y, hy, hx'⟩; exact ⟨⟨y, hin n y l hy⟩, hy, hx'⟩
    · rw [occ_off_wall C hx]
      ext l
      simp only [mem_empty_iff_false, mem_ofPred_eq, false_iff, not_exists, not_and]
      intro y hy hxy
      exact hx (hxy ▸ slideBy_inWall _ (hin n y l hy))

end

end Obelisk.ConeField
