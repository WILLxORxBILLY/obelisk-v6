import Mathlib
import ObeliskV6.Analysis.V1.Geometry
import ObeliskV6.Analysis.V1.Residual
import ObeliskV6.Analysis.V1.StateLaw
import ObeliskV6.Analysis.V1.Polarity

/-! **Carried into v6** from obelisk v1 (GitHub `obelisk-theory`), `theory/proofs/lean/Obelisk/GapSelection.lean` at branch `claude/polarity-axes-488038`, commit `8bb515f5`; Lean 4.34. Namespace `Obelisk` is renamed `ObeliskV1`; imports point here. Proofs unchanged except local fixes for Lean 4.36 and the Physlib Mathlib. Quotations of the owner inside comments are replaced by a marker; the words stay in the source repository. v1 has its own geometry; nothing here is stated on the primitives of `Obelisk/Primitives.lean`. Record labels (W-, TC-, R-, S-) are v1's. -/


/-!
ADDED candidate encoding, adopts nothing (tracker #246).

# The half-turn and the future gap: what a disturbance can show, order by order

Agent-written (Claude Code session `polarity-axes-488038`, 2026-11-15), **tracker #246**, on
Will's direction of 2026-11-15: [the owner's words; kept in the source repository]

It uses `ObeliskV1.Geometry` (`Place`, `Point`, `cone`, the four approved directions `globalDir`,
`outputDir`, `localDir`, `inputDir`), `ObeliskV1.Residual` (`StateSpace`, `residualVolume`),
`ObeliskV1.StateLaw` (`Normalization`) and `ObeliskV1.Polarity` (`flip`, the half-turn about the
axle), and changes none of them. Reviewed by starscream on 2026-11-15
(`records/runs/20261115-polarity-axes/review.md`, pass with changes); this text is the module
after its findings were applied, and the applied text has not itself been re-reviewed.

**What is assumed, and what is not.** The approved angular references stand: global 0°, output
90°, local 180°, input 270°. The half-turn sends each to the other end of its own pair. No law of
the fields is chosen and no rule for drawing the state space is chosen: both enter only as
classes, stated as hypotheses. Nothing here gives a meaning to the half-turn, to a direction, to
L2, L3 or V. No wave law is used. No definition is motivated by Canonicle or any other
application.

* A **state** is a point of a space `X`; the half-turn acts on it as `σ`. `X` must hold
  everything the next moment depends on (configuration and trace alike), and `σ` must act on all
  of it: two states with the same configuration and different trace are different points of `X`.
* **Dynamics** is a map `Φ : X → X` for one moment; `Φ^[T]` is `T` moments. Class D1: `Φ`
  commutes with `σ`. Class D1(ε): it commutes up to `ε`.
* A **gap rule** is a map `G : X → ℝ`. Class G1: `G` is the same for a state and its half-turn.
* The **future gap** is `G (Φ^[T] x)`; the **raw change** over the window is `G x − G (Φ^[T] x)`,
  start gap minus stop gap, the sign convention of the approved text's section 4.
* A disturbance `δ` is **kept** when `σ δ = δ` and **reversed** when `σ δ = −δ`; every
  disturbance is a kept part plus a reversed part (`split`).

## Tier I: geometry alone (no hypothesis on dynamics or on the drawing rule)

* The half-turn exchanges the approved references within each pair and nothing else
  (`global_halfTurn`, `local_halfTurn`, `output_halfTurn`, `input_halfTurn`); it keeps a place's
  height, distance from the axle, departure and being on or outside the surface, and changes its
  direction (`placeHalfTurn_*`).
* It keeps volume (`flip_measurePreserving`). So the half-turn of a state space is a state space
  with the same residual volume (`flipSpace`, `residualVolume_flipSpace`).
* On amounts at the four approved references, the global-minus-local and the output-minus-input
  differences are reversed and the two per-pair sums are kept (`refs_kept_reversed`). A pattern
  with `m` lobes round the axle is kept when `m` is even and reversed when `m` is odd
  (`cos_lobes_halfTurn`, `sin_lobes_halfTurn`). Fields on places, half-turned by reading them at
  the half-turned place, are a linear `σ` with `σ σ = 1` (`fieldFlip`, `fieldFlip_fieldFlip`).

## Tier I′: geometry and one hypothesis on the drawing rule (no dynamics)

* If the region drawn for a half-turned configuration is the half-turn of the region drawn, the
  approved gap is of class G1 (`drawingRule_blind`). That condition is exactly what is needed;
  nothing here shows that a particular drawing rule meets it.
* Then, at the same moment and at a base the half-turn keeps, the gap cannot tell a reversed
  disturbance from its opposite (`sign_blind` with `F = G`).

## Tier II: needs dynamics of class D1 as well

* `T` moments commute with the half-turn (`iterate_comm`); the future gap, the raw change, and
  any function of the raw change, in particular every approved normalization of it, are the
  same for a state and its half-turn (`futureGap_blind`, `rawChange_blind`, `function_blind`,
  `normalization_blind`). This is a statement about functions of the starting state; it is not
  a statement about how L3 is read off records.
* **Mirror law, exact at every size and with no smoothness** (`mirror_law`, `sign_blind`): at a
  base the half-turn keeps, the response to (kept part) + (reversed part) equals the response to
  (kept part) − (reversed part). The response is an even function of the reversed part.
* **Order by order, where the response is smooth.**
  - First order (`first_order_zero`): if the response along a reversed disturbance has a
    derivative at the base, that derivative is zero.
  - Order `k` (`iteratedFDeriv_invariant`, `higher_order_selection`, `parity_selection`,
    `futureGap_parity_selection`): if the dynamics and the gap rule are `k` times continuously
    differentiable, the `k`-th order response to `k` disturbances, each kept or reversed, is zero
    whenever an odd number of them are reversed. So at second order reversed with reversed can
    show, kept with kept can show, and kept with reversed shows nothing.
  - For any linear symmetry (`multilinear_selection`, `multilinear_selection_zero`): a `k`-th
    order response the symmetry keeps vanishes on disturbances the symmetry multiplies by
    `c₁, …, c_k` unless `c₁ ⋯ c_k = 1`. No symmetry beyond the half-turn is assumed here.
* **Where the response is not smooth the order statements say nothing, and [the owner's words; kept in the source repository] is false as words.** A gap rule with a kink at the base, such as a threshold
  rule, can respond in proportion to the size of a reversed disturbance (`kink_can_show`: the
  gap rule `|x|`). What still holds is the mirror law: the response is the same for the
  disturbance and its opposite. The theorems `odd_orders_vanish`, `first_order_invisible`,
  `mixed_vanish` and `cross_second_order_vanishes` are stated with Mathlib's derivative, which
  is zero where no derivative exists; they carry content only where the derivative exists.

## Tier III: when the symmetry is broken

Three different things, not to be confused.

* **A breaking that still commutes with the half-turn changes nothing**: Tier II uses the
  half-turn and nothing more (no freedom of turning, no mirror).
* **Exact relations that take the breaking along.** These assume an exact symmetry of a larger
  object and are honest only as such. `family_blind`, `joint_parity`, `joint_parity_even`,
  `joint_parity_zero_bias`: if the dynamics and gap rule depend on a parameter `β` and the
  half-turn of the state is made good by `β ↦ τ β`, the sign-telling part of the response,
  `F(x₀ + δ) − F(x₀ − δ)` for a reversed `δ`, changes sign under `τ` and the sign-blind part does
  not; with a real bias and `τ β = −β` it is zero at no bias. `asymmetric_base`: with an unbroken
  law and a base `e + o` the half-turn does not keep, the sign-telling response at `e + o` is
  minus that at `e − o`.
* **A law that itself only almost commutes** (`approx_iterate`, `approx_selection`,
  `approx_selection_zero`, `approx_sign_blind`): if along the path of the state the dynamics
  commute with the half-turn up to `ε`, stretch distances by at most `L`, and the gap rule
  changes by at most `K` per unit distance and is half-turn-blind up to `η`, then the
  sign-telling response after `T` moments is at most `K ε (1 + L + ⋯ + L^(T−1)) + η`. At `T = 0`
  it is `η`. The `ε` is asked for only along the path taken, not over all states (one `ε` over
  all states does not exist for a linear breaking).
* **Each hypothesis is needed** (`dynamics_needed`, `gapRule_needed`, `second_order_can_show`).

## Members of the classes

* D1 holds for every law on finitely many fixed places of the form [the owner's words; kept in the source repository] whose coupling is the same for a pair of places and
  their half-turns (`kernelRule_commutes`). G1 holds for every gap that adds up a weight times a
  function of the field, with a place and its half-turn weighing the same (`weightedGap_blind`).
* For the drawing rule [the owner's words; kept in the source repository], the set drawn for the half-turned field is the half-turn of the set drawn
  (`thresholdRule_commutes`). That is a statement about sets only: that these sets are state
  spaces (measurable, between base and top, of finite volume) is not shown here, so
  `drawingRule_blind` applies to this rule only once that is supplied.

## What is not established

That any field law of the theory is of class D1 or any drawing rule of class G1 (hypotheses to
test); that an allowed term is non-zero in a given system; anything about L2; any meaning for
the half-turn or for a direction; any wave law; any link between the abstract `σ` and a law of
the theory beyond `fieldFlip`.
-/

namespace ObeliskV1.GapSelection

open ObeliskV1 MeasureTheory Real

noncomputable section

set_option linter.unusedSectionVars false

/-! ## Tier I: geometry alone -/

/-- Half a turn, as an angle. -/
def halfAngle : Real.Angle := ((π : ℝ) : Real.Angle)

/-- The half-turn sends global to local. -/
theorem global_halfTurn : globalDir + halfAngle = localDir := by
  unfold globalDir localDir halfAngle
  rw [Real.Angle.coe_zero, zero_add]

/-- The half-turn sends local to global. -/
theorem local_halfTurn : localDir + halfAngle = globalDir := by
  unfold globalDir localDir halfAngle
  rw [Real.Angle.coe_pi_add_coe_pi, Real.Angle.coe_zero]

/-- The half-turn sends output to input. -/
theorem output_halfTurn : outputDir + halfAngle = inputDir := by
  unfold outputDir inputDir halfAngle
  rw [← Real.Angle.coe_add, Real.Angle.angle_eq_iff_two_pi_dvd_sub]
  exact ⟨1, by push_cast; ring⟩

/-- The half-turn sends input to output. -/
theorem input_halfTurn : inputDir + halfAngle = outputDir := by
  unfold outputDir inputDir halfAngle
  rw [← Real.Angle.coe_add]
  congr 1
  ring

/-- The half-turn of a place: the same height and distance from the axle, the opposite
direction. -/
def placeHalfTurn (P : Place) : Place :=
  { P with direction := P.direction + halfAngle }

theorem placeHalfTurn_height (P : Place) : (placeHalfTurn P).height = P.height := rfl

theorem placeHalfTurn_axisDist (P : Place) : (placeHalfTurn P).axisDist = P.axisDist := rfl

/-- The half-turn keeps departure. -/
theorem placeHalfTurn_departure (P : Place) : (placeHalfTurn P).departure = P.departure := rfl

/-- The half-turn keeps being on or outside the surface. -/
theorem placeHalfTurn_outside (P : Place) : (placeHalfTurn P).Outside ↔ P.Outside := Iff.rfl

/-- The half-turn changes every place's direction. (A place at distance zero from the axle is
the same point whatever its direction.) -/
theorem placeHalfTurn_direction_ne (P : Place) : (placeHalfTurn P).direction ≠ P.direction := by
  intro h
  have h' : P.direction + halfAngle = P.direction := h
  have h2 : halfAngle = 0 :=
    add_left_cancel (a := P.direction) (b := halfAngle) (c := 0) (by rw [add_zero]; exact h')
  exact Real.Angle.pi_ne_zero h2

/-- Two half-turns bring a place back. -/
theorem placeHalfTurn_placeHalfTurn (P : Place) : placeHalfTurn (placeHalfTurn P) = P := by
  cases P
  simp [placeHalfTurn, halfAngle, add_assoc]

/-- The half-turn about the axle keeps volume. -/
theorem flip_measurePreserving :
    MeasurePreserving (Polarity.flip : Point → Point) volume volume := by
  have h1 : MeasurePreserving (fun v : EuclideanSpace ℝ (Fin 2) => -v) volume volume :=
    Measure.measurePreserving_neg volume
  have h2 : MeasurePreserving (id : ℝ → ℝ) volume volume := MeasurePreserving.id volume
  exact h1.prod h2

/-- The half-turn of a state space is a state space. -/
def flipSpace (S : StateSpace) : StateSpace where
  carrier := Polarity.flip ⁻¹' S.carrier
  measurable := flip_measurePreserving.measurable S.measurable
  cone_subset := fun p hp => S.cone_subset ((Polarity.flip_mem_cone p).2 hp)
  slab := fun p hp => S.slab (Polarity.flip p) hp
  finite := by
    rw [flip_measurePreserving.measure_preimage S.measurable.nullMeasurableSet]
    exact S.finite

/-- **The approved gap does not see the half-turn.** A state space and its half-turn have the
same residual volume. -/
theorem residualVolume_flipSpace (S : StateSpace) :
    (flipSpace S).residualVolume = S.residualVolume := by
  unfold StateSpace.residualVolume
  have : volume (flipSpace S).carrier = volume S.carrier :=
    flip_measurePreserving.measure_preimage S.measurable.nullMeasurableSet
  rw [this]

/-- Amounts at the four approved references, in the order global, output, local, input, after
the half-turn: each reference takes the amount of the other end of its pair. -/
def refsHalfTurn (v : Fin 4 → ℝ) : Fin 4 → ℝ := ![v 2, v 3, v 0, v 1]

/-- **Kept and reversed, on the approved references.** The global-minus-local and the
output-minus-input differences are reversed; the amount on the local/global pair and the amount
on the input/output pair are kept. -/
theorem refs_kept_reversed (v : Fin 4 → ℝ) :
    refsHalfTurn v 0 - refsHalfTurn v 2 = -(v 0 - v 2) ∧
      refsHalfTurn v 1 - refsHalfTurn v 3 = -(v 1 - v 3) ∧
      refsHalfTurn v 0 + refsHalfTurn v 2 = v 0 + v 2 ∧
      refsHalfTurn v 1 + refsHalfTurn v 3 = v 1 + v 3 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [refsHalfTurn] <;> ring

/-- The half-turn of a field on places: read the field at the half-turned place. It is linear. -/
def fieldFlip : (Point → ℝ) →ₗ[ℝ] (Point → ℝ) where
  toFun c := c ∘ Polarity.flip
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Two half-turns of a field give the field back. -/
theorem fieldFlip_fieldFlip (c : Point → ℝ) : fieldFlip (fieldFlip c) = c := by
  funext p
  show c (Polarity.flip (Polarity.flip p)) = c p
  rw [Polarity.flip_flip]

/-! ## Tier I′: geometry and one hypothesis on the drawing rule -/

/-- **Any drawing rule that commutes with the half-turn gives a gap rule of class G1.** `Env`
draws a state space from a configuration; `σ` is the half-turn of configurations. -/
theorem drawingRule_blind {C : Type*} (σ : C → C) (Env : C → StateSpace)
    (h : ∀ c, (Env (σ c)).carrier = Polarity.flip ⁻¹' (Env c).carrier) (c : C) :
    (Env (σ c)).residualVolume = (Env c).residualVolume := by
  unfold StateSpace.residualVolume
  rw [h c, flip_measurePreserving.measure_preimage (Env c).measurable.nullMeasurableSet]

/-! ## Tier II: dynamics that commute with the half-turn -/

section Abstract

variable {X : Type*}

/-- `T` moments commute with the half-turn when one moment does. -/
theorem iterate_comm (σ Φ : X → X) (h : ∀ x, Φ (σ x) = σ (Φ x)) (T : ℕ) (x : X) :
    Φ^[T] (σ x) = σ (Φ^[T] x) := by
  induction T with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, h]

/-- The gap `T` moments on. -/
def futureGap (Φ : X → X) (G : X → ℝ) (T : ℕ) (x : X) : ℝ := G (Φ^[T] x)

/-- The raw change over the window: the gap at the start less the gap `T` moments on. -/
def rawChange (Φ : X → X) (G : X → ℝ) (T : ℕ) (x : X) : ℝ := G x - G (Φ^[T] x)

/-- The future gap is the same for a configuration and its half-turn. -/
theorem futureGap_blind (σ Φ : X → X) (G : X → ℝ) (hΦ : ∀ x, Φ (σ x) = σ (Φ x))
    (hG : ∀ x, G (σ x) = G x) (T : ℕ) (x : X) :
    futureGap Φ G T (σ x) = futureGap Φ G T x := by
  unfold futureGap
  rw [iterate_comm σ Φ hΦ, hG]

/-- So is the raw change. -/
theorem rawChange_blind (σ Φ : X → X) (G : X → ℝ) (hΦ : ∀ x, Φ (σ x) = σ (Φ x))
    (hG : ∀ x, G (σ x) = G x) (T : ℕ) (x : X) :
    rawChange Φ G T (σ x) = rawChange Φ G T x := by
  unfold rawChange
  rw [iterate_comm σ Φ hΦ, hG, hG]

/-- So is any function of the raw change. -/
theorem function_blind (σ Φ : X → X) (G : X → ℝ) (hΦ : ∀ x, Φ (σ x) = σ (Φ x))
    (hG : ∀ x, G (σ x) = G x) (n : ℝ → ℝ) (T : ℕ) (x : X) :
    n (rawChange Φ G T (σ x)) = n (rawChange Φ G T x) := by
  rw [rawChange_blind σ Φ G hΦ hG]

/-- In particular every approved normalization of the raw change. -/
theorem normalization_blind (σ Φ : X → X) (G : X → ℝ) (hΦ : ∀ x, Φ (σ x) = σ (Φ x))
    (hG : ∀ x, G (σ x) = G x) (n : Normalization) (T : ℕ) (x : X) :
    n.toFun (rawChange Φ G T (σ x)) = n.toFun (rawChange Φ G T x) :=
  function_blind σ Φ G hΦ hG n.toFun T x

end Abstract

section Linear

variable {X : Type*} [AddCommGroup X] [Module ℝ X]

/-- Every disturbance is a part the half-turn keeps plus a part it reverses. -/
theorem split (σ : X →ₗ[ℝ] X) (hσ : ∀ x, σ (σ x) = x) (δ : X) :
    σ ((1 / 2 : ℝ) • (δ + σ δ)) = (1 / 2 : ℝ) • (δ + σ δ) ∧
      σ ((1 / 2 : ℝ) • (δ - σ δ)) = -((1 / 2 : ℝ) • (δ - σ δ)) ∧
      (1 / 2 : ℝ) • (δ + σ δ) + (1 / 2 : ℝ) • (δ - σ δ) = δ := by
  refine ⟨?_, ?_, ?_⟩
  · rw [map_smul, map_add, hσ, add_comm]
  · rw [map_smul, map_sub, hσ, ← smul_neg, neg_sub]
  · rw [← smul_add]
    have : δ + σ δ + (δ - σ δ) = (2 : ℝ) • δ := by rw [two_smul]; abel
    rw [this, smul_smul]
    norm_num

/-- **Mirror law.** `F` is unchanged by the half-turn; the base `x₀` and the disturbance `a`
are kept by it, the disturbance `b` is reversed. Then the response to `s a + t b` is the response
to `s a − t b`, at every size. -/
theorem mirror_law (F : X → ℝ) (σ : X →ₗ[ℝ] X) (hF : ∀ x, F (σ x) = F x) (x₀ a b : X)
    (hx : σ x₀ = x₀) (ha : σ a = a) (hb : σ b = -b) (s t : ℝ) :
    F (x₀ + s • a + t • b) = F (x₀ + s • a + (-t) • b) := by
  rw [← hF (x₀ + s • a + t • b)]
  congr 1
  rw [map_add, map_add, map_smul, map_smul, hx, ha, hb, smul_neg, neg_smul]

/-- A reversed disturbance and its opposite give the same response. -/
theorem sign_blind (F : X → ℝ) (σ : X →ₗ[ℝ] X) (hF : ∀ x, F (σ x) = F x) (x₀ δ : X)
    (hx : σ x₀ = x₀) (hδ : σ δ = -δ) : F (x₀ + δ) = F (x₀ - δ) := by
  rw [← hF (x₀ + δ), map_add, hx, hδ, sub_eq_add_neg]

/-- **First order, where there is one.** If the response along a reversed disturbance has a
derivative at the base, that derivative is zero. -/
theorem first_order_zero (F : X → ℝ) (σ : X →ₗ[ℝ] X) (hF : ∀ x, F (σ x) = F x) (x₀ b : X)
    (hx : σ x₀ = x₀) (hb : σ b = -b) (c : ℝ)
    (h : HasDerivAt (fun t : ℝ => F (x₀ + t • b)) c 0) : c = 0 := by
  have hev : (fun t : ℝ => F (x₀ + (-t) • b)) = fun t : ℝ => F (x₀ + t • b) := by
    funext t
    have h0 := mirror_law F σ hF x₀ 0 b hx (map_zero σ) hb 0 t
    simp only [smul_zero, add_zero] at h0
    exact h0.symm
  have hneg : HasDerivAt (fun t : ℝ => -t) (-1) 0 := hasDerivAt_neg' 0
  have h' : HasDerivAt (fun t : ℝ => F (x₀ + t • b)) c ((fun t : ℝ => -t) 0) := by
    simpa using h
  have h3 := HasDerivAt.comp (0 : ℝ) h' hneg
  have h2 : HasDerivAt (fun t : ℝ => F (x₀ + (-t) • b)) (c * -1) 0 := h3
  rw [hev] at h2
  have := h.unique h2
  linarith

/-- Every derivative of odd order of the response along a reversed disturbance is zero,
whatever kept disturbance is also present. Stated with Mathlib's derivative, which is zero
where no derivative exists: it carries content only where the derivative exists. -/
theorem odd_orders_vanish (F : X → ℝ) (σ : X →ₗ[ℝ] X) (hF : ∀ x, F (σ x) = F x) (x₀ a b : X)
    (hx : σ x₀ = x₀) (ha : σ a = a) (hb : σ b = -b) (s : ℝ) (k : ℕ) (hk : Odd k) :
    iteratedDeriv k (fun t : ℝ => F (x₀ + s • a + t • b)) 0 = 0 := by
  set g : ℝ → ℝ := fun t => F (x₀ + s • a + t • b) with hg
  have hev : (fun t : ℝ => g (-t)) = g := by
    funext t
    exact (mirror_law F σ hF x₀ a b hx ha hb s t).symm
  have h := iteratedDeriv_comp_neg k g (0 : ℝ)
  rw [hev, neg_zero, hk.neg_one_pow, neg_one_smul] at h
  linarith

/-- The first-order case of `odd_orders_vanish`, with the same caution: it says something only
where the derivative exists (`first_order_zero` is the statement with that hypothesis). -/
theorem first_order_invisible (F : X → ℝ) (σ : X →ₗ[ℝ] X) (hF : ∀ x, F (σ x) = F x) (x₀ b : X)
    (hx : σ x₀ = x₀) (hb : σ b = -b) : deriv (fun t : ℝ => F (x₀ + t • b)) 0 = 0 := by
  have h := odd_orders_vanish F σ hF x₀ 0 b hx (map_zero σ) hb 0 1 odd_one
  simp only [smul_zero, add_zero] at h
  rw [iteratedDeriv_one] at h
  exact h

/-- Any derivative that takes the reversed disturbance an odd number of times is zero, however
many times it takes the kept one. Same caution as `odd_orders_vanish`. -/
theorem mixed_vanish (F : X → ℝ) (σ : X →ₗ[ℝ] X) (hF : ∀ x, F (σ x) = F x) (x₀ a b : X)
    (hx : σ x₀ = x₀) (ha : σ a = a) (hb : σ b = -b) (j k : ℕ) (hk : Odd k) :
    iteratedDeriv j
      (fun s : ℝ => iteratedDeriv k (fun t : ℝ => F (x₀ + s • a + t • b)) 0) 0 = 0 := by
  have h0 : (fun s : ℝ => iteratedDeriv k (fun t : ℝ => F (x₀ + s • a + t • b)) 0) =
      (0 : ℝ → ℝ) := by
    funext s
    exact odd_orders_vanish F σ hF x₀ a b hx ha hb s k hk
  rw [h0]
  exact iteratedDeriv_const_zero

/-- The second-order cross term between a kept and a reversed disturbance is zero. Same caution
as `odd_orders_vanish`. -/
theorem cross_second_order_vanishes (F : X → ℝ) (σ : X →ₗ[ℝ] X) (hF : ∀ x, F (σ x) = F x)
    (x₀ a b : X) (hx : σ x₀ = x₀) (ha : σ a = a) (hb : σ b = -b) :
    deriv (fun s : ℝ => deriv (fun t : ℝ => F (x₀ + s • a + t • b)) 0) 0 = 0 := by
  have h := mixed_vanish F σ hF x₀ a b hx ha hb 1 1 odd_one
  simp only [iteratedDeriv_one] at h
  exact h

end Linear

/-! ### The same for any linear symmetry and any order -/

section Multilinear

/-- **Selection rule for a response coefficient.** A `k`-linear form unchanged by `g`, on
disturbances that `g` multiplies by `c i`, is multiplied by the product of the `c i`. -/
theorem multilinear_selection {𝕜 V W ι : Type*} [CommSemiring 𝕜] [AddCommMonoid V] [Module 𝕜 V]
    [AddCommMonoid W] [Module 𝕜 W] [Fintype ι] (M : MultilinearMap (RingHom.id 𝕜) (fun _ : ι => V) W)
    (g : V → V) (hM : ∀ v : ι → V, M (fun i => g (v i)) = M v) (v : ι → V) (c : ι → 𝕜)
    (hv : ∀ i, g (v i) = c i • v i) : (∏ i, c i) • M v = M v := by
  have h := hM v
  simp only [hv] at h
  rw [M.map_smul_univ] at h
  exact h

/-- So it vanishes unless the product of the factors is one. -/
theorem multilinear_selection_zero {𝕜 V W ι : Type*} [Field 𝕜] [AddCommGroup V] [Module 𝕜 V]
    [AddCommGroup W] [Module 𝕜 W] [Fintype ι] (M : MultilinearMap (RingHom.id 𝕜) (fun _ : ι => V) W)
    (g : V → V) (hM : ∀ v : ι → V, M (fun i => g (v i)) = M v) (v : ι → V) (c : ι → 𝕜)
    (hv : ∀ i, g (v i) = c i • v i) (hc : ∏ i, c i ≠ 1) : M v = 0 := by
  have h := multilinear_selection M g hM v c hv
  have h2 : ((∏ i, c i) - 1) • M v = 0 := by rw [sub_smul, one_smul, h, sub_self]
  rcases smul_eq_zero.mp h2 with h' | h'
  · exact absurd (sub_eq_zero.mp h') hc
  · exact h'

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The `k`-th derivative, at a base the symmetry keeps, of a function the symmetry keeps is
itself kept by the symmetry. -/
theorem iteratedFDeriv_invariant (F : E → ℝ) (g : E →L[ℝ] E) (hF : ∀ x, F (g x) = F x) (x₀ : E)
    (hx : g x₀ = x₀) (k : ℕ) (hc : ContDiff ℝ k F) (v : Fin k → E) :
    iteratedFDeriv ℝ k F x₀ (fun i => g (v i)) = iteratedFDeriv ℝ k F x₀ v := by
  have h := g.iteratedFDeriv_comp_right hc x₀ (le_refl _)
  have hFg : F ∘ g = F := funext hF
  rw [hFg, hx] at h
  have h2 := DFunLike.congr_fun h v
  rw [ContinuousMultilinearMap.compContinuousLinearMap_apply] at h2
  exact h2.symm

/-- **Selection rule at order `k`.** If the symmetry multiplies the `k` disturbances by
`c 0, …, c (k−1)` and the product is not one, the `k`-th order response to them is zero. -/
theorem higher_order_selection (F : E → ℝ) (g : E →L[ℝ] E) (hF : ∀ x, F (g x) = F x) (x₀ : E)
    (hx : g x₀ = x₀) (k : ℕ) (hc : ContDiff ℝ k F) (v : Fin k → E) (c : Fin k → ℝ)
    (hv : ∀ i, g (v i) = c i • v i) (hprod : ∏ i, c i ≠ 1) :
    iteratedFDeriv ℝ k F x₀ v = 0 :=
  multilinear_selection_zero (iteratedFDeriv ℝ k F x₀).toMultilinearMap g
    (fun w => iteratedFDeriv_invariant F g hF x₀ hx k hc w) v c hv hprod

/-- **The half-turn at order `k`.** If each of the `k` disturbances is kept (`c i = 1`) or
reversed (`c i = −1`) and an odd number are reversed, the `k`-th order response is zero. -/
theorem parity_selection (F : E → ℝ) (g : E →L[ℝ] E) (hF : ∀ x, F (g x) = F x) (x₀ : E)
    (hx : g x₀ = x₀) (k : ℕ) (hc : ContDiff ℝ k F) (v : Fin k → E) (c : Fin k → ℝ)
    (hv : ∀ i, g (v i) = c i • v i) (hprod : ∏ i, c i = -1) :
    iteratedFDeriv ℝ k F x₀ v = 0 :=
  higher_order_selection F g hF x₀ hx k hc v c hv (by rw [hprod]; norm_num)

/-- `T` moments of smooth dynamics are smooth. -/
theorem contDiff_iterate (Φ : E → E) (k : ℕ) (hΦ : ContDiff ℝ k Φ) (T : ℕ) :
    ContDiff ℝ k (Φ^[T]) := by
  induction T with
  | zero => exact contDiff_id
  | succ n ih =>
    rw [Function.iterate_succ']
    exact hΦ.comp ih

/-- **The rule for the future gap itself.** Dynamics of class D1 and a gap rule of class G1,
both `k` times continuously differentiable, a base the half-turn keeps: the `k`-th order
response of the gap `T` moments on, to `k` disturbances of which an odd number are reversed,
is zero. -/
theorem futureGap_parity_selection (σ : E →L[ℝ] E) (Φ : E → E) (G : E → ℝ)
    (hΦ : ∀ x, Φ (σ x) = σ (Φ x)) (hG : ∀ x, G (σ x) = G x) (T k : ℕ)
    (hΦc : ContDiff ℝ k Φ) (hGc : ContDiff ℝ k G) (x₀ : E) (hx : σ x₀ = x₀) (v : Fin k → E)
    (c : Fin k → ℝ) (hv : ∀ i, σ (v i) = c i • v i) (hprod : ∏ i, c i = -1) :
    iteratedFDeriv ℝ k (futureGap Φ G T) x₀ v = 0 :=
  parity_selection (futureGap Φ G T) σ
    (fun x => futureGap_blind (fun y => σ y) Φ G hΦ hG T x) x₀ hx k
    (hGc.comp (contDiff_iterate Φ k hΦc T)) v c hv hprod

end Multilinear

/-! ## Tier III: what survives when the symmetry is broken -/

section Broken

variable {X : Type*}

/-- **A family made good by its parameter** (an exact symmetry of the family, not a broken
one). If one moment at the parameter `β`, seen through
the half-turn, is one moment at `τ β`, and likewise the gap rule, then so is the future gap. -/
theorem family_blind {B : Type*} (σ : X → X) (τ : B → B) (Φ : B → X → X) (G : B → X → ℝ)
    (hΦ : ∀ β x, Φ (τ β) (σ x) = σ (Φ β x)) (hG : ∀ β x, G (τ β) (σ x) = G β x) (T : ℕ) (β : B)
    (x : X) : futureGap (Φ (τ β)) (G (τ β)) T (σ x) = futureGap (Φ β) (G β) T x := by
  unfold futureGap
  have h : ∀ n : ℕ, (Φ (τ β))^[n] (σ x) = σ ((Φ β)^[n] x) := by
    intro n
    induction n with
    | zero => rfl
    | succ m ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, hΦ]
  rw [h, hG]

variable [AddCommGroup X] [Module ℝ X]

/-- **Joint parity.** The sign-telling part of the response to a reversed disturbance changes
sign when the parameter is exchanged for its partner. -/
theorem joint_parity {B : Type*} (F : B → X → ℝ) (σ : X →ₗ[ℝ] X) (τ : B → B)
    (hF : ∀ β x, F (τ β) (σ x) = F β x) (x₀ δ : X) (hx : σ x₀ = x₀) (hδ : σ δ = -δ) (β : B) :
    F (τ β) (x₀ + δ) - F (τ β) (x₀ - δ) = -(F β (x₀ + δ) - F β (x₀ - δ)) := by
  have h1 : F (τ β) (x₀ + δ) = F β (x₀ - δ) := by
    rw [← hF β (x₀ - δ), map_sub, hx, hδ, sub_neg_eq_add]
  have h2 : F (τ β) (x₀ - δ) = F β (x₀ + δ) := by
    rw [← hF β (x₀ + δ), map_add, hx, hδ, sub_eq_add_neg]
  rw [h1, h2]
  ring

/-- The sign-blind part does not change. -/
theorem joint_parity_even {B : Type*} (F : B → X → ℝ) (σ : X →ₗ[ℝ] X) (τ : B → B)
    (hF : ∀ β x, F (τ β) (σ x) = F β x) (x₀ δ : X) (hx : σ x₀ = x₀) (hδ : σ δ = -δ) (β : B) :
    F (τ β) (x₀ + δ) + F (τ β) (x₀ - δ) = F β (x₀ + δ) + F β (x₀ - δ) := by
  have h1 : F (τ β) (x₀ + δ) = F β (x₀ - δ) := by
    rw [← hF β (x₀ - δ), map_sub, hx, hδ, sub_neg_eq_add]
  have h2 : F (τ β) (x₀ - δ) = F β (x₀ + δ) := by
    rw [← hF β (x₀ + δ), map_add, hx, hδ, sub_eq_add_neg]
  rw [h1, h2]
  ring

/-- With a real bias that the half-turn reverses, the sign-telling response is zero at no
bias. -/
theorem joint_parity_zero_bias (F : ℝ → X → ℝ) (σ : X →ₗ[ℝ] X)
    (hF : ∀ β x, F (-β) (σ x) = F β x) (x₀ δ : X) (hx : σ x₀ = x₀) (hδ : σ δ = -δ) :
    F 0 (x₀ + δ) - F 0 (x₀ - δ) = 0 := by
  have h := joint_parity F σ (fun β => -β) hF x₀ δ hx hδ 0
  simp only [neg_zero] at h
  linarith

/-- **A base the half-turn does not keep** (the law itself unbroken). With the base written as a kept part `e` plus a
reversed part `o`, the sign-telling response at `e + o` is minus that at `e − o`. -/
theorem asymmetric_base (F : X → ℝ) (σ : X →ₗ[ℝ] X) (hF : ∀ x, F (σ x) = F x) (e o δ : X)
    (he : σ e = e) (ho : σ o = -o) (hδ : σ δ = -δ) :
    F (e + o + δ) - F (e + o - δ) = -(F (e - o + δ) - F (e - o - δ)) := by
  have h1 : F (e + o + δ) = F (e - o - δ) := by
    rw [← hF (e + o + δ), map_add, map_add, he, ho, hδ]
    congr 1
    abel
  have h2 : F (e + o - δ) = F (e - o + δ) := by
    rw [← hF (e + o - δ), map_sub, map_add, he, ho, hδ]
    congr 1
    abel
  rw [h1, h2]
  ring

end Broken

section Approximate

variable {X : Type*} [PseudoMetricSpace X]

/-- **Almost commuting.** If, along the path of `x`, one moment commutes with the half-turn up
to `ε`, and one moment stretches distances by at most `L`, then `T` moments commute at `x` up to
`ε (1 + L + ⋯ + L^(T−1))`. -/
theorem approx_iterate (σ Φ : X → X) (L ε : ℝ) (hL : 0 ≤ L)
    (hΦ : ∀ y z, dist (Φ y) (Φ z) ≤ L * dist y z) (T : ℕ) (x : X)
    (hε : ∀ n, n < T → dist (Φ (σ (Φ^[n] x))) (σ (Φ (Φ^[n] x))) ≤ ε) :
    dist (Φ^[T] (σ x)) (σ (Φ^[T] x)) ≤ ε * ∑ j ∈ Finset.range T, L ^ j := by
  induction T with
  | zero => simp
  | succ n ih =>
    have ih' := ih (fun m hm => hε m (Nat.lt_succ_of_lt hm))
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    have h1 := dist_triangle (Φ (Φ^[n] (σ x))) (Φ (σ (Φ^[n] x))) (σ (Φ (Φ^[n] x)))
    have h2 := hΦ (Φ^[n] (σ x)) (σ (Φ^[n] x))
    have h3 := hε n (Nat.lt_succ_self n)
    have h4 : L * dist (Φ^[n] (σ x)) (σ (Φ^[n] x)) ≤ L * (ε * ∑ j ∈ Finset.range n, L ^ j) :=
      mul_le_mul_of_nonneg_left ih' hL
    have h5 : ε * ∑ j ∈ Finset.range (n + 1), L ^ j =
        L * (ε * ∑ j ∈ Finset.range n, L ^ j) + ε := by
      rw [Finset.sum_range_succ', Finset.mul_sum, Finset.mul_sum, mul_add, Finset.mul_sum]
      simp only [pow_succ, pow_zero, mul_one]
      congr 1
      apply Finset.sum_congr rfl
      intro j _
      ring
    linarith

/-- **The rule, almost.** With a gap rule that changes by at most `K` per unit distance and is
half-turn-blind up to `η`, the future gap is half-turn-blind up to
`K ε (1 + L + ⋯ + L^(T−1)) + η`. -/
theorem approx_selection (σ Φ : X → X) (G : X → ℝ) (L ε K η : ℝ) (hL : 0 ≤ L) (hK : 0 ≤ K)
    (hΦ : ∀ y z, dist (Φ y) (Φ z) ≤ L * dist y z)
    (hG : ∀ y z, |G y - G z| ≤ K * dist y z) (hGσ : ∀ y, |G (σ y) - G y| ≤ η) (T : ℕ) (x : X)
    (hε : ∀ n, n < T → dist (Φ (σ (Φ^[n] x))) (σ (Φ (Φ^[n] x))) ≤ ε) :
    |futureGap Φ G T (σ x) - futureGap Φ G T x| ≤
      K * (ε * ∑ j ∈ Finset.range T, L ^ j) + η := by
  unfold futureGap
  have h1 := hG (Φ^[T] (σ x)) (σ (Φ^[T] x))
  have h2 := hGσ (Φ^[T] x)
  have h3 := mul_le_mul_of_nonneg_left (approx_iterate σ Φ L ε hL hΦ T x hε) hK
  have h4 : G (Φ^[T] (σ x)) - G (Φ^[T] x) =
      (G (Φ^[T] (σ x)) - G (σ (Φ^[T] x))) + (G (σ (Φ^[T] x)) - G (Φ^[T] x)) := by ring
  rw [h4]
  have h5 := abs_add_le (G (Φ^[T] (σ x)) - G (σ (Φ^[T] x))) (G (σ (Φ^[T] x)) - G (Φ^[T] x))
  linarith

/-- At `T = 0` the bound is `η`: what the gap rule alone lets through. -/
theorem approx_selection_zero (σ Φ : X → X) (G : X → ℝ) (η : ℝ)
    (hGσ : ∀ y, |G (σ y) - G y| ≤ η) (x : X) :
    |futureGap Φ G 0 (σ x) - futureGap Φ G 0 x| ≤ η := hGσ x

end Approximate

section ApproximateLinear

variable {X : Type*} [SeminormedAddCommGroup X] [NormedSpace ℝ X]

/-- The sign-telling response to a reversed disturbance, under almost-commuting dynamics. -/
theorem approx_sign_blind (σ : X →ₗ[ℝ] X) (Φ : X → X) (G : X → ℝ) (L ε K η : ℝ) (hL : 0 ≤ L)
    (hK : 0 ≤ K) (hΦ : ∀ y z, dist (Φ y) (Φ z) ≤ L * dist y z)
    (hG : ∀ y z, |G y - G z| ≤ K * dist y z) (hGσ : ∀ y, |G (σ y) - G y| ≤ η) (T : ℕ)
    (x₀ δ : X) (hx : σ x₀ = x₀) (hδ : σ δ = -δ)
    (hε : ∀ n, n < T →
      dist (Φ (σ (Φ^[n] (x₀ + δ)))) (σ (Φ (Φ^[n] (x₀ + δ)))) ≤ ε) :
    |futureGap Φ G T (x₀ - δ) - futureGap Φ G T (x₀ + δ)| ≤
      K * (ε * ∑ j ∈ Finset.range T, L ^ j) + η := by
  have h := approx_selection (fun y => σ y) Φ G L ε K η hL hK hΦ hG hGσ T (x₀ + δ) hε
  have e : σ (x₀ + δ) = x₀ - δ := by rw [map_add, hx, hδ, sub_eq_add_neg]
  simp only [e] at h
  exact h

end ApproximateLinear

/-! ## Members of the two classes

The classes are not empty and are specified without reference to one another. -/

section Members

variable {P : Type*} [Fintype P]

/-- **A class of field laws.** Fields on finitely many fixed places `P`; `s` is the half-turn of
places. One moment sends the field `c` to `p ↦ Σ_q K p q · φ (c q)`: any response `φ` at each
place, any coupling `K` between places. If the coupling is the same for a pair of places and
their half-turns, the law commutes with the half-turn. -/
theorem kernelRule_commutes (s : P ≃ P) (K : P → P → ℝ) (φ : ℝ → ℝ)
    (hK : ∀ p q, K (s p) (s q) = K p q) (c : P → ℝ) (p : P) :
    (∑ q, K p q * φ ((c ∘ s) q)) = ∑ q, K (s p) q * φ (c q) := by
  rw [← Equiv.sum_comp s (fun q => K (s p) q * φ (c q))]
  apply Finset.sum_congr rfl
  intro q _
  rw [hK]
  rfl

/-- **A class of gap rules.** A gap that adds up, over the places, a weight times any function
of the field there. If a place and its half-turn weigh the same, the gap is half-turn-blind. -/
theorem weightedGap_blind (s : P ≃ P) (w : P → ℝ) (γ : ℝ → ℝ) (hw : ∀ p, w (s p) = w p)
    (c : P → ℝ) : (∑ p, w p * γ ((c ∘ s) p)) = ∑ p, w p * γ (c p) := by
  rw [← Equiv.sum_comp s (fun p => w p * γ (c p))]
  apply Finset.sum_congr rfl
  intro p _
  rw [hw]
  rfl

/-- **A drawing rule, as sets.** The cone together with the part of a half-turn-kept region
`R` where the field is at least `θ`: the set drawn for a half-turned field is the half-turn of
the set drawn. Whether these sets are state spaces is not shown here. -/
theorem thresholdRule_commutes (R : Set Point) (hR : Polarity.flip ⁻¹' R = R) (θ : ℝ)
    (c : Point → ℝ) :
    cone ∪ (R ∩ {p | θ ≤ (c ∘ Polarity.flip) p}) =
      Polarity.flip ⁻¹' (cone ∪ (R ∩ {p | θ ≤ c p})) := by
  ext p
  have hc : Polarity.flip p ∈ cone ↔ p ∈ cone := Polarity.flip_mem_cone p
  have hR' : Polarity.flip p ∈ R ↔ p ∈ R := by
    have : p ∈ Polarity.flip ⁻¹' R ↔ p ∈ R := by rw [hR]
    exact this
  simp only [Set.mem_union, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_preimage,
    Function.comp_apply, hc, hR']

end Members

/-- **Patterns round the axle.** A pattern with `m` lobes round the axle is kept by the
half-turn when `m` is even and reversed when `m` is odd. -/
theorem cos_lobes_halfTurn (m : ℕ) (θ : ℝ) :
    cos (m * (θ + π)) = (-1) ^ m * cos (m * θ) := by
  rw [mul_add, Real.cos_add_nat_mul_pi]

theorem sin_lobes_halfTurn (m : ℕ) (θ : ℝ) :
    sin (m * (θ + π)) = (-1) ^ m * sin (m * θ) := by
  rw [mul_add, Real.sin_add_nat_mul_pi]

/-! ### Each hypothesis is needed -/

/-- Without dynamics of class D1 the rule fails: on the line, with the half-turn `x ↦ −x`, the
blind gap rule `x²` and the dynamics `x ↦ x + 1`, a reversed disturbance shows at first order. -/
theorem dynamics_needed (δ : ℝ) :
    futureGap (fun x : ℝ => x + 1) (fun x => x ^ 2) 1 (0 + δ) -
      futureGap (fun x : ℝ => x + 1) (fun x => x ^ 2) 1 (0 - δ) = 4 * δ := by
  simp only [futureGap, Function.iterate_one]
  ring

/-- Without a gap rule of class G1 the rule fails even with no dynamics at all. -/
theorem gapRule_needed (δ : ℝ) :
    futureGap (fun x : ℝ => x) (fun x => x) 1 (0 + δ) -
      futureGap (fun x : ℝ => x) (fun x => x) 1 (0 - δ) = 2 * δ := by
  simp only [futureGap, Function.iterate_one]
  ring

/-- The rule forbids, it does not force: an allowed second-order response can be non-zero. -/
theorem second_order_can_show (δ : ℝ) :
    futureGap (fun x : ℝ => x) (fun x => x ^ 2) 1 (0 + δ) -
      futureGap (fun x : ℝ => x) (fun x => x ^ 2) 1 0 = δ ^ 2 := by
  simp only [futureGap, Function.iterate_one]
  ring

/-- **A kink shows at first order in size.** With the blind gap rule `|x|`, which is not
differentiable at the base, the response to a reversed disturbance is its size: proportional to
the disturbance, yet the same for the disturbance and its opposite. -/
theorem kink_can_show (δ : ℝ) :
    futureGap (fun x : ℝ => x) (fun x => |x|) 1 (0 + δ) -
        futureGap (fun x : ℝ => x) (fun x => |x|) 1 0 = |δ| ∧
      futureGap (fun x : ℝ => x) (fun x => |x|) 1 (0 + δ) =
        futureGap (fun x : ℝ => x) (fun x => |x|) 1 (0 - δ) := by
  simp [futureGap]

end

end ObeliskV1.GapSelection
