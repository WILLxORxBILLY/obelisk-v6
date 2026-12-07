import Mathlib
import ObeliskV6.Analysis.V1.Geometry

/-! **Carried into v6** from obelisk v1 (GitHub `obelisk-theory`), `theory/proofs/lean/Obelisk/Polarity.lean` at branch `claude/polarity-axes-488038`, commit `8bb515f5`; Lean 4.34. Namespace `Obelisk` is renamed `ObeliskV1`; imports point here. Proofs unchanged except local fixes for Lean 4.36 and the Physlib Mathlib. Quotations of the owner inside comments are replaced by a marker; the words stay in the source repository. v1 has its own geometry; nothing here is stated on the primitives of `Obelisk/Primitives.lean`. Record labels (W-, TC-, R-, S-) are v1's. -/


/-!
ADDED candidate encoding, adopts nothing (tracker #246).

# The polarity on the axle

Agent-written (Claude Code session `polarity-axes-488038`, 2026-11-15), to the charge of
**tracker #246**. It uses `ObeliskV1.Geometry` (`Point`, `cone`,
`apexPt`, `Place`, `coneRadius`, `Place.departure`, `Place.Outside`) and changes nothing in it.

**Standing.** Will, 2026-11-15, after the first report of this module: [the owner's words; kept in the source repository] So the approved references stand (global 0°, output 90°, local
180°, input 270°), and everything below is mathematics about the cone held as a candidate: the
names is, isn't, both and neither for four points, the three weights, and Part F's turning
polarity are an encoding of his sentences quoted next, not part of the model's primitive, and no
wave law is adopted. What needs none of those names is in `ObeliskV1.GapSelection`.

## What is encoded (his sentences)

* 2026-11-12: [the owner's words; kept in the source repository]; [the owner's words; kept in the source repository].
* 2026-11-13: [the owner's words; kept in the source repository].
* 2026-11-14: [the owner's words; kept in the source repository]

**The form encoded.** In this encoding no flat direction is given a name (the approved names
stand in the model; see Standing). A *pole* is a unit direction `u` in the flat
space; its opposite `-u` is the other end of the same polarity. For a pole `u`:

* **is** is the point of the base rim at `u` (`isAt u`), **isn't** the point at `-u` (`isntAt u`);
* **is both** is the centre of the base (`both`, the material end of the axle);
* **is neither** is the top point (`neither`, which is A, the constitutive end of the axle).

The **polarity** is the half-turn about the axle (`flip`): it exchanges is and isn't of every
pole at once and fixes exactly the axle, the line from both to neither. Turning the polarity
about the axle is any distance-keeping linear map of the flat space (`turn`); nothing in the cone
prefers one pole to another.

The definitions are stated for any flat space `E` with an inner product (`coneOver E`), so that
they hold for the plane of the model (`cone_eq_coneOver`) and for the three flat directions of
the complex tables of tracker #225 alike. Parts E to G are in the plane.

## What is proved (plain words)

* **A, the polarity.** `flip` is its own inverse, keeps the cone, and fixes exactly the axle
  (`flip_flip`, `flip_mem_cone`, `flip_eq_self_iff`). Every turn keeps the cone, commutes with
  `flip`, and `flip` is itself a turn (`turn_mem_cone`, `turn_flip`, `turn_neg`). The reading
  along a pole (`reading u`, is minus isn't along `u`) changes sign under `flip` and under
  exchanging the pole for its opposite, and is unchanged when place and pole are turned together
  (`reading_flip`, `reading_neg_pole`, `reading_turn`).
* **B, distance from the axle and the half-turn.** Distance from the axle is half the distance from a point to its
  polar opposite (`dist_flip`); it is the largest reading over all poles, reached at the point's
  own pole (`abs_reading_le`, `reading_own_pole`). Two points are carried to one another by a
  turn exactly when they have the same height and the same distance from the axle
  (`orbit_iff`), so anything a turn cannot change is a function of height and that distance
  (`invariant_factors`), and any law that commutes with every turn carries height and distance
  to height and distance, whatever the direction (`equivariant_closed`), and keeps the axle
  (`equivariant_keeps_axle`).
* **C, the four and the three weights.** Every point is its own pole times its distance from
  the axle, plus both times `1 − height − distance`, plus neither times its height
  (`decomposition`); the three weights add to one (`weights_sum`), are the only such weights
  (`decomposition_unique`), and none is negative exactly inside or on the cone
  (`mem_cone_iff_weights`). The weight on both is minus the departure (`placeBothWeight_eq`):
  on the cone's surface it is zero, and outside it is below zero.
* **D, the cone from three weights.** Weights on is, isn't and neither that add to one give a
  point of the cone with reading `is − isn't` and height `neither` (`table_mem_cone`,
  `reading_table`); every point of the cone is such a table along its own pole
  (`mem_cone_iff_table`); the triangle `|z| ≤ 1 − h` is exactly those weights, one to one
  (`triangle_iff_weights`, `weights_unique`). So unit height, base radius one and the 45° sides
  are what three weights adding to one look like in the coordinates (is − isn't, neither). At a
  height the readings reachable along any pole are exactly `[−(1 − h), 1 − h]` (`reach`,
  `reach_attained`): both ends at the base, neither at the top. The is side and the isn't side
  of one polarity meet at a right angle at A exactly at 45° (`sides_perp_iff`).
* **The two ways between is and isn't** (`viaBoth`, `viaNeither`): along the base through both,
  with no weight on neither; and over the top through neither along the cone's surface, with no
  weight on both. `flip` runs each backwards. A table lies on the first exactly when its weight
  on neither is zero and on the second exactly when its weight on both is zero.
* **E, what the symmetry fixes (in the plane).** The swap of one polarity is a mirror
  (`swapM`); two swaps compose to a turn by twice the angle between them (`swapM_mul_swapM`),
  and the swaps of two polarities a quarter-turn apart compose to the half-turn
  (`swapM_perp`). A squared length unchanged by every turn is a multiple of `x² + y²`: one
  scale (`qf_rot_invariant_iff`); unchanged by the mirrors of two fixed axes it still has two
  scales (`qf_axes_invariant_iff`, `two_scales`); the half-turn alone constrains nothing
  (`qf_flip_invariant`). A linear law that commutes with every turn is [the owner's words; kept in the source repository] (`commute_rot_iff`); one that commutes with the mirrors of two fixed axes is two
  separate scalings and can turn nothing (`commute_axes_iff`); the swap of any polarity
  reverses the sense of turning (`swap_conj`), so a law that commutes with every swap turns
  nothing (`commute_all_swaps_iff`).
* **F, a steadily turning reading (in the plane).** The turning is assumed here, not derived,
  and no law of motion is adopted. If the polarity turns at a steady rate,
  the reading at a fixed place is its distance from the axle times the cosine of its direction
  less the turn (`rd_eq`, `wave`): it swings between is and isn't (`wave_oscillates`), the
  pattern travels round the axle (`wave_travels`), and on places spaced round the axle this
  reading satisfies the wave equation in difference form (`wave_lattice`). The two senses of turning add to a
  wave that stands still (`counter_rotating`), and a mirror exchanges them (`wave_mirror`).
  Under a law [the owner's words; kept in the source repository] the state after `T` moments is the present one scaled
  by `ρ^T` and turned by `Tω` (`law_iterate`), so the reading along a pole after `T` moments is
  `ρ^T` times the present reading along the pole turned back by `Tω` (`horizon_reading`), and
  its squared shares on the present readings along that pole and along the pole a quarter-turn
  off add to one at every horizon (`horizon_split`, `horizon_sum_rule`).
* **G, what a reading can and cannot foretell.** Under a chance law that the polarity leaves
  unchanged, a quantity that changes sign with the polarity is uncorrelated with every quantity
  that does not (`selection`, `odd_even_uncorrelated`), and no function of such quantities lowers
  the squared error of forecasting it below that of forecasting zero (`odd_target_even_feature`).
  If turns leave the chance law unchanged, the squared error of any forecast of an unchanged
  target from a reading is the same for the reading and for the reading turned
  (`value_constant_on_orbits`). A reading has an order (`HasOrder`): the place's own complex
  coordinate has order one, its conjugate minus one, orders add under products
  (`hasOrder_id`, `hasOrder_conj`, `HasOrder.mul`, `hasOrder_monomial`); the polarity multiplies
  a reading of order `m` by `(−1)^m` (`HasOrder.flip`); and two readings whose orders do not
  cancel are uncorrelated (`order_selection`). The reduction in squared error from the best
  straight-line use of one feature is `B²/C` (`best_linear`, `best_linear_attained`).

## What is not established

That nature's law commutes with turns or with swaps (a hypothesis to test, not a result); any
law of motion; any reading of activation, L3 or V; that a place is a table. No definition is
motivated by Canonicle or any other application.
-/

namespace ObeliskV1.Polarity

open ObeliskV1 Real

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-! ## A. The cone over a flat space, the polarity, turns and readings -/

/-- The cone of unit height with 45° sides over a flat space `E`: height in `[0, 1]`, distance
from the axle at most one minus height. -/
def coneOver (E : Type*) [NormedAddCommGroup E] : Set (E × ℝ) :=
  {p | 0 ≤ p.2 ∧ p.2 ≤ 1 ∧ ‖p.1‖ ≤ 1 - p.2}

/-- The model's cone is the cone over the plane. -/
theorem cone_eq_coneOver : ObeliskV1.cone = coneOver (EuclideanSpace ℝ (Fin 2)) := rfl

/-- **The polarity**: the half-turn about the axle. It sends every place to its polar opposite
and keeps its height. -/
def flip (p : E × ℝ) : E × ℝ := (-p.1, p.2)

@[simp] theorem flip_fst (p : E × ℝ) : (flip p).1 = -p.1 := rfl
@[simp] theorem flip_snd (p : E × ℝ) : (flip p).2 = p.2 := rfl

/-- The polarity is its own inverse. -/
theorem flip_flip (p : E × ℝ) : flip (flip p) = p := by
  ext <;> simp

/-- The polarity keeps the cone. -/
theorem flip_mem_cone (p : E × ℝ) : flip p ∈ coneOver E ↔ p ∈ coneOver E := by
  simp [coneOver]

theorem neg_eq_self_iff_zero (v : E) : -v = v ↔ v = 0 := by
  constructor
  · intro h
    have h2 : (2 : ℝ) • v = 0 := by
      rw [two_smul]
      nth_rewrite 1 [← h]
      exact neg_add_cancel v
    rcases smul_eq_zero.mp h2 with h' | h'
    · norm_num at h'
    · exact h'
  · rintro rfl; simp

/-- The polarity fixes exactly the axle. -/
theorem flip_eq_self_iff (p : E × ℝ) : flip p = p ↔ p.1 = 0 := by
  constructor
  · intro h
    have h1 : -p.1 = p.1 := congrArg Prod.fst h
    exact (neg_eq_self_iff_zero p.1).1 h1
  · intro h
    ext
    · simp [h]
    · simp

/-- A turn of the polarity about the axle: a distance-keeping linear map of the flat space,
applied at every height. Mirrors are included. -/
def turn (g : E ≃ₗᵢ[ℝ] E) (p : E × ℝ) : E × ℝ := (g p.1, p.2)

@[simp] theorem turn_fst (g : E ≃ₗᵢ[ℝ] E) (p : E × ℝ) : (turn g p).1 = g p.1 := rfl
@[simp] theorem turn_snd (g : E ≃ₗᵢ[ℝ] E) (p : E × ℝ) : (turn g p).2 = p.2 := rfl

/-- Every turn keeps the cone: nothing in the cone prefers one pole to another. -/
theorem turn_mem_cone (g : E ≃ₗᵢ[ℝ] E) (p : E × ℝ) : turn g p ∈ coneOver E ↔ p ∈ coneOver E := by
  simp [coneOver]

/-- The polarity commutes with every turn: it needs no choice of direction. -/
theorem turn_flip (g : E ≃ₗᵢ[ℝ] E) (p : E × ℝ) : turn g (flip p) = flip (turn g p) := by
  ext <;> simp

/-- The polarity is itself a turn. -/
theorem turn_neg (p : E × ℝ) : turn (LinearIsometryEquiv.neg ℝ) p = flip p := by
  ext <;> simp

/-- The reading along the pole `u`: is minus isn't along `u`. -/
def reading (u : E) (p : E × ℝ) : ℝ := inner ℝ p.1 u

/-- The other end of the same polarity reads the opposite. -/
theorem reading_neg_pole (u : E) (p : E × ℝ) : reading (-u) p = -reading u p := by
  simp [reading, inner_neg_right]

/-- The polarity exchanges is and isn't of every pole at once. -/
theorem reading_flip (u : E) (p : E × ℝ) : reading u (flip p) = -reading u p := by
  simp [reading, inner_neg_left]

/-- Turning place and pole together changes no reading. -/
theorem reading_turn (g : E ≃ₗᵢ[ℝ] E) (u : E) (p : E × ℝ) :
    reading (g u) (turn g p) = reading u p := by
  simp [reading]

/-! ## B. Distance from the axle and the half-turn -/

/-- **Radius from the polarity.** The distance from a place to its polar opposite is twice its
distance from the axle. -/
theorem dist_flip (p : E × ℝ) : dist p (flip p) = 2 * ‖p.1‖ := by
  have h1 : dist p.1 (-p.1) = 2 * ‖p.1‖ := by
    rw [dist_eq_norm, sub_neg_eq_add, ← two_smul ℝ, norm_smul]
    simp
  rw [Prod.dist_eq]
  simp only [flip_fst, flip_snd, dist_self]
  rw [h1]
  exact max_eq_left (by positivity)

/-- No pole reads more than the distance from the axle. -/
theorem abs_reading_le (u : E) (hu : ‖u‖ = 1) (p : E × ℝ) : |reading u p| ≤ ‖p.1‖ := by
  have h := abs_real_inner_le_norm p.1 u
  rw [hu, mul_one] at h
  exact h

/-- A place's own pole reads exactly its distance from the axle. -/
theorem reading_own_pole (p : E × ℝ) (hp : p.1 ≠ 0) : reading (‖p.1‖⁻¹ • p.1) p = ‖p.1‖ := by
  have hn : ‖p.1‖ ≠ 0 := norm_ne_zero_iff.mpr hp
  unfold reading
  rw [real_inner_smul_right, real_inner_self_eq_norm_sq]
  field_simp

/-- A place off the axle has a pole of its own. -/
theorem own_pole (p : E × ℝ) (hp : p.1 ≠ 0) :
    ‖(‖p.1‖⁻¹ • p.1)‖ = 1 ∧ p.1 = ‖p.1‖ • (‖p.1‖⁻¹ • p.1) := by
  have hn : ‖p.1‖ ≠ 0 := norm_ne_zero_iff.mpr hp
  refine ⟨?_, ?_⟩
  · rw [norm_smul, norm_inv, norm_norm]
    exact inv_mul_cancel₀ hn
  · rw [smul_smul, mul_inv_cancel₀ hn, one_smul]

/-- **Orbits.** Two places are carried to one another by a turn exactly when they have the same
height and the same distance from the axle. The turn can be taken to be a mirror. -/
theorem orbit_iff (p q : E × ℝ) :
    (∃ g : E ≃ₗᵢ[ℝ] E, turn g p = q) ↔ ‖p.1‖ = ‖q.1‖ ∧ p.2 = q.2 := by
  constructor
  · rintro ⟨g, rfl⟩
    simp
  · rintro ⟨hn, hh⟩
    refine ⟨Submodule.reflection (ℝ ∙ (p.1 - q.1))ᗮ, ?_⟩
    ext1
    · exact Submodule.reflection_sub hn
    · exact hh

/-- Whatever no turn can change is a function of height and distance from the axle. -/
theorem invariant_factors {α : Type*} (f : E × ℝ → α) (hf : ∀ (g : E ≃ₗᵢ[ℝ] E) p, f (turn g p) = f p)
    (p q : E × ℝ) (hr : ‖p.1‖ = ‖q.1‖) (hh : p.2 = q.2) : f p = f q := by
  obtain ⟨g, rfl⟩ := (orbit_iff p q).2 ⟨hr, hh⟩
  exact (hf g p).symm

/-- **Closure.** A law that commutes with every turn carries height and distance from the axle
to height and distance from the axle: the direction of a place tells nothing about either at
the next moment. -/
theorem equivariant_closed (F : E × ℝ → E × ℝ)
    (hF : ∀ (g : E ≃ₗᵢ[ℝ] E) p, F (turn g p) = turn g (F p))
    (p q : E × ℝ) (hr : ‖p.1‖ = ‖q.1‖) (hh : p.2 = q.2) :
    ‖(F p).1‖ = ‖(F q).1‖ ∧ (F p).2 = (F q).2 := by
  obtain ⟨g, rfl⟩ := (orbit_iff p q).2 ⟨hr, hh⟩
  rw [hF g p]
  simp

/-- A law that commutes with the polarity keeps the axle. -/
theorem equivariant_keeps_axle (F : E × ℝ → E × ℝ) (hF : ∀ p, F (flip p) = flip (F p))
    (p : E × ℝ) (hp : p.1 = 0) : (F p).1 = 0 := by
  have h1 : flip p = p := (flip_eq_self_iff p).2 hp
  have h2 : flip (F p) = F p := by rw [← hF p, h1]
  exact (flip_eq_self_iff (F p)).1 h2

/-! ## C. The four and the three weights -/

/-- **Is**, for the pole `u`: the point of the base rim at `u`. -/
def isAt (u : E) : E × ℝ := (u, 0)

/-- **Isn't**, for the pole `u`: the point of the base rim opposite `u`. -/
def isntAt (u : E) : E × ℝ := (-u, 0)

/-- **Is both**: the centre of the base, the material end of the axle. -/
def both : E × ℝ := (0, 0)

/-- **Is neither**: the top point, the constitutive end of the axle. -/
def neither : E × ℝ := (0, 1)

/-- Is neither is A. -/
theorem neither_eq_apex : (neither : Point) = apexPt := rfl

/-- The polarity exchanges is and isn't. -/
theorem flip_isAt (u : E) : flip (isAt u) = isntAt u := rfl

theorem flip_isntAt (u : E) : flip (isntAt u) = isAt u := by
  ext <;> simp [isAt, isntAt]

/-- The polarity fixes both. -/
theorem flip_both : flip (both : E × ℝ) = both := by
  ext <;> simp [both]

/-- The polarity fixes neither. -/
theorem flip_neither : flip (neither : E × ℝ) = neither := by
  ext <;> simp [neither]

/-- Isn't for `u` is is for the opposite pole. -/
theorem isntAt_eq (u : E) : isntAt u = isAt (-u) := rfl

/-- A turn carries the four of one pole to the four of the turned pole. -/
theorem turn_isAt (g : E ≃ₗᵢ[ℝ] E) (u : E) : turn g (isAt u) = isAt (g u) := rfl

theorem turn_both (g : E ≃ₗᵢ[ℝ] E) : turn g (both : E × ℝ) = both := by
  ext <;> simp [both]

theorem turn_neither (g : E ≃ₗᵢ[ℝ] E) : turn g (neither : E × ℝ) = neither := by
  ext <;> simp [neither]

/-- The four lie in the cone. -/
theorem isAt_mem_cone (u : E) (hu : ‖u‖ = 1) : isAt u ∈ coneOver E := by
  simp [coneOver, isAt, hu]

theorem isntAt_mem_cone (u : E) (hu : ‖u‖ = 1) : isntAt u ∈ coneOver E := by
  simp [coneOver, isntAt, hu]

theorem both_mem_cone : (both : E × ℝ) ∈ coneOver E := by
  simp [coneOver, both]

theorem neither_mem_cone : (neither : E × ℝ) ∈ coneOver E := by
  simp [coneOver, neither]

/-- The weight on the place's own pole: its distance from the axle. -/
def poleW (p : E × ℝ) : ℝ := ‖p.1‖

/-- The weight on neither: the height. -/
def neitherW (p : E × ℝ) : ℝ := p.2

/-- The weight on both: what is left, one minus height minus distance from the axle. -/
def bothW (p : E × ℝ) : ℝ := 1 - p.2 - ‖p.1‖

/-- The three weights add to one. -/
theorem weights_sum (p : E × ℝ) : poleW p + bothW p + neitherW p = 1 := by
  unfold poleW bothW neitherW; ring

theorem poleW_nonneg (p : E × ℝ) : 0 ≤ poleW p := norm_nonneg _

/-- A point is inside or on the cone exactly when none of its three weights is negative. -/
theorem mem_cone_iff_weights (p : E × ℝ) : p ∈ coneOver E ↔ 0 ≤ bothW p ∧ 0 ≤ neitherW p := by
  unfold coneOver bothW neitherW
  constructor
  · rintro ⟨h0, _, h2⟩
    exact ⟨by linarith, h0⟩
  · rintro ⟨hb, h0⟩
    exact ⟨h0, by linarith [norm_nonneg p.1], by linarith⟩

/-- The polarity changes none of the three weights. -/
theorem weights_flip (p : E × ℝ) :
    poleW (flip p) = poleW p ∧ bothW (flip p) = bothW p ∧ neitherW (flip p) = neitherW p := by
  simp [poleW, bothW, neitherW]

/-- No turn changes any of the three weights. -/
theorem weights_turn (g : E ≃ₗᵢ[ℝ] E) (p : E × ℝ) :
    poleW (turn g p) = poleW p ∧ bothW (turn g p) = bothW p ∧
      neitherW (turn g p) = neitherW p := by
  simp [poleW, bothW, neitherW]

/-- **Decomposition.** Every point is its own pole's is, both and neither, taken with its three
weights. -/
theorem decomposition (p : E × ℝ) (e : E) (he : p.1 = ‖p.1‖ • e) :
    p = poleW p • isAt e + bothW p • both + neitherW p • neither := by
  ext1
  · simp only [poleW, isAt, both, neither, Prod.fst_add, Prod.smul_fst, smul_zero, add_zero]
    exact he
  · simp [poleW, bothW, neitherW, isAt, both, neither]

/-- The three weights are the only ones. -/
theorem decomposition_unique (p : E × ℝ) (e : E) (he : ‖e‖ = 1) (a b c : ℝ) (ha : 0 ≤ a)
    (hsum : a + b + c = 1) (hp : p = a • isAt e + b • both + c • neither) :
    a = poleW p ∧ b = bothW p ∧ c = neitherW p := by
  have h1 : p.1 = a • e := by
    rw [hp]; simp [isAt, both, neither]
  have h2 : p.2 = c := by
    rw [hp]; simp [isAt, both, neither]
  have ha' : a = ‖p.1‖ := by
    rw [h1, norm_smul, he, mul_one, Real.norm_of_nonneg ha]
  refine ⟨ha', ?_, h2.symm⟩
  unfold bothW
  linarith

/-- The weights of the four. -/
theorem weights_isAt (u : E) (hu : ‖u‖ = 1) :
    poleW (isAt u) = 1 ∧ bothW (isAt u) = 0 ∧ neitherW (isAt u) = 0 := by
  simp [poleW, bothW, neitherW, isAt, hu]

theorem weights_both :
    poleW (both : E × ℝ) = 0 ∧ bothW (both : E × ℝ) = 1 ∧ neitherW (both : E × ℝ) = 0 := by
  simp [poleW, bothW, neitherW, both]

theorem weights_neither :
    poleW (neither : E × ℝ) = 0 ∧ bothW (neither : E × ℝ) = 0 ∧
      neitherW (neither : E × ℝ) = 1 := by
  simp [poleW, bothW, neitherW, neither]

/-- The weight on both of a place of the model: the cone's radius at its height less its
distance from the axle. -/
def placeBothWeight (P : Place) : ℝ := coneRadius P.height - P.axisDist

/-- **Departure is minus the weight on both.** -/
theorem placeBothWeight_eq (P : Place) : placeBothWeight P = -P.departure := by
  unfold placeBothWeight Place.departure; ring

/-- For a place of the model: distance from the axle, weight on both and height add to one. -/
theorem placeWeights_sum (P : Place) :
    P.axisDist + placeBothWeight P + P.height = 1 := by
  unfold placeBothWeight coneRadius; ring

/-- Where cells sit, on or beyond the surface, the weight on both is zero or below. -/
theorem placeBothWeight_nonpos (P : Place) (h : P.Outside) : placeBothWeight P ≤ 0 := by
  rw [placeBothWeight_eq]
  linarith [P.departure_nonneg h]

/-! ## D. The cone from three weights -/

/-- The point of the weights `a` on is, `b` on isn't and `n` on neither, along the pole `u`. -/
def table (u : E) (a b n : ℝ) : E × ℝ := ((a - b) • u, n)

/-- Weights that add to one land in the cone. -/
theorem table_mem_cone (u : E) (hu : ‖u‖ = 1) {a b n : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hn : 0 ≤ n)
    (h1 : a + b + n = 1) : table u a b n ∈ coneOver E := by
  refine ⟨hn, (by linarith : n ≤ 1), ?_⟩
  show ‖(a - b) • u‖ ≤ 1 - n
  rw [norm_smul, hu, mul_one, Real.norm_eq_abs]
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- The reading of a table along its pole is is minus isn't. -/
theorem reading_table (u : E) (hu : ‖u‖ = 1) (a b n : ℝ) : reading u (table u a b n) = a - b := by
  simp [reading, table, real_inner_smul_left, real_inner_self_eq_norm_sq, hu]

/-- The three weights of a table: the pole carries `|a − b|`, both carries twice the smaller of
is and isn't, neither carries `n`. -/
theorem table_weights (u : E) (hu : ‖u‖ = 1) {a b n : ℝ} (h1 : a + b + n = 1) :
    poleW (table u a b n) = |a - b| ∧ bothW (table u a b n) = 2 * min a b ∧
      neitherW (table u a b n) = n := by
  have hp : ‖(a - b) • u‖ = |a - b| := by
    rw [norm_smul, hu, mul_one, Real.norm_eq_abs]
  refine ⟨hp, ?_, rfl⟩
  simp only [bothW, table]
  rw [hp]
  rcases le_total a b with hab | hab
  · rw [min_eq_left hab, abs_of_nonpos (by linarith)]; linarith
  · rw [min_eq_right hab, abs_of_nonneg (by linarith)]; linarith

/-- Every point of the cone is a table along its own pole, and conversely. -/
theorem mem_cone_iff_table (p : E × ℝ) (e : E) (he : ‖e‖ = 1) (hp : p.1 = ‖p.1‖ • e) :
    p ∈ coneOver E ↔
      ∃ a b n : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ 0 ≤ n ∧ a + b + n = 1 ∧ p = table e a b n := by
  constructor
  · rintro ⟨h0, _, h2⟩
    refine ⟨(1 - p.2 + ‖p.1‖) / 2, (1 - p.2 - ‖p.1‖) / 2, p.2, ?_, ?_, h0, by ring, ?_⟩
    · linarith [norm_nonneg p.1]
    · linarith
    · ext1
      · simp only [table]
        have : (1 - p.2 + ‖p.1‖) / 2 - (1 - p.2 - ‖p.1‖) / 2 = ‖p.1‖ := by ring
        rw [this]
        exact hp
      · rfl
  · rintro ⟨a, b, n, ha, hb, hn, h1, rfl⟩
    exact table_mem_cone e he ha hb hn h1

/-- **The triangle is the three weights.** Height in `[0, 1]` with `|z| ≤ 1 − h` is exactly
`z = is − isn't`, `h = neither` for weights that add to one. -/
theorem triangle_iff_weights (z h : ℝ) :
    (0 ≤ h ∧ |z| ≤ 1 - h) ↔
      ∃ a b n : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ 0 ≤ n ∧ a + b + n = 1 ∧ z = a - b ∧ h = n := by
  constructor
  · rintro ⟨h0, hz⟩
    have := abs_le.mp hz
    exact ⟨(1 - h + z) / 2, (1 - h - z) / 2, h, by linarith, by linarith, h0, by ring, by ring, rfl⟩
  · rintro ⟨a, b, n, ha, hb, hn, h1, rfl, rfl⟩
    exact ⟨hn, abs_le.mpr ⟨by linarith, by linarith⟩⟩

/-- The weights are fixed by the reading and the height. -/
theorem weights_unique {a b n a' b' n' : ℝ} (h1 : a + b + n = 1) (h1' : a' + b' + n' = 1)
    (hz : a - b = a' - b') (hn : n = n') : a = a' ∧ b = b' := by
  constructor <;> linarith

/-- The side of the triangle is where is or isn't carries nothing. -/
theorem on_side_iff {a b n : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h1 : a + b + n = 1) :
    |a - b| = 1 - n ↔ a = 0 ∨ b = 0 := by
  constructor
  · intro h
    rcases le_total a b with hab | hab
    · rw [abs_of_nonpos (by linarith)] at h
      left; linarith
    · rw [abs_of_nonneg (by linarith)] at h
      right; linarith
  · rintro (rfl | rfl)
    · rw [abs_of_nonpos (by linarith)]; linarith
    · rw [abs_of_nonneg (by linarith)]; linarith

/-- **Reach.** Inside or on the cone, no pole reads more than one minus the height. -/
theorem reach (u : E) (hu : ‖u‖ = 1) (p : E × ℝ) (hp : p ∈ coneOver E) :
    |reading u p| ≤ 1 - p.2 :=
  (abs_reading_le u hu p).trans hp.2.2

/-- The reach is attained at every height: on the cone's surface along the pole. -/
theorem reach_attained (u : E) (hu : ‖u‖ = 1) (h : ℝ) (h0 : 0 ≤ h) (h1 : h ≤ 1) :
    ((1 - h) • u, h) ∈ coneOver E ∧ reading u ((1 - h) • u, h) = 1 - h ∧
      reading u (flip ((1 - h) • u, h)) = -(1 - h) := by
  have hr : reading u ((1 - h) • u, h) = 1 - h := by
    simp [reading, real_inner_smul_left, real_inner_self_eq_norm_sq, hu]
  refine ⟨⟨h0, h1, ?_⟩, hr, ?_⟩
  · simp only
    rw [norm_smul, hu, mul_one, Real.norm_of_nonneg (by linarith)]
  · rw [reading_flip, hr]

/-- **45°.** In a cone whose radius at depth `t` below the top is `k·t`, the is side and the
isn't side of one polarity meet at a right angle at the top exactly when `k = 1`. -/
theorem sides_perp_iff (u : E) (hu : ‖u‖ = 1) (k : ℝ) (hk : 0 < k) :
    inner ℝ (k • u) (-(k • u)) + (-1 : ℝ) * (-1) = 0 ↔ k = 1 := by
  rw [inner_neg_right, real_inner_self_eq_norm_sq, norm_smul, hu, mul_one, Real.norm_of_nonneg hk.le]
  constructor
  · intro h
    nlinarith
  · rintro rfl; norm_num

/-! ### The two ways between is and isn't -/

/-- From isn't (`s = −1`) to is (`s = 1`) along the base, through both (`s = 0`). -/
def viaBoth (u : E) (s : ℝ) : E × ℝ := (s • u, 0)

/-- From isn't (`s = −1`) to is (`s = 1`) over the top, through neither (`s = 0`), along the
cone's surface. -/
def viaNeither (u : E) (s : ℝ) : E × ℝ := (s • u, 1 - |s|)

theorem viaBoth_ends (u : E) :
    viaBoth u 1 = isAt u ∧ viaBoth u (-1) = isntAt u ∧ viaBoth u 0 = both := by
  refine ⟨?_, ?_, ?_⟩ <;> ext <;> simp [viaBoth, isAt, isntAt, both]

theorem viaNeither_ends (u : E) :
    viaNeither u 1 = isAt u ∧ viaNeither u (-1) = isntAt u ∧ viaNeither u 0 = neither := by
  refine ⟨?_, ?_, ?_⟩ <;> ext <;> simp [viaNeither, isAt, isntAt, neither]

/-- Along the base: no weight on neither; the pole and both trade one for one. -/
theorem viaBoth_weights (u : E) (hu : ‖u‖ = 1) (s : ℝ) :
    poleW (viaBoth u s) = |s| ∧ bothW (viaBoth u s) = 1 - |s| ∧ neitherW (viaBoth u s) = 0 := by
  simp [poleW, bothW, neitherW, viaBoth, norm_smul, hu]

/-- Over the top: no weight on both; the pole and neither trade one for one. -/
theorem viaNeither_weights (u : E) (hu : ‖u‖ = 1) (s : ℝ) :
    poleW (viaNeither u s) = |s| ∧ bothW (viaNeither u s) = 0 ∧
      neitherW (viaNeither u s) = 1 - |s| := by
  simp [poleW, bothW, neitherW, viaNeither, norm_smul, hu]

theorem viaBoth_mem_cone (u : E) (hu : ‖u‖ = 1) (s : ℝ) (hs : |s| ≤ 1) :
    viaBoth u s ∈ coneOver E := by
  rw [mem_cone_iff_weights]
  obtain ⟨_, hb, hn⟩ := viaBoth_weights u hu s
  rw [hb, hn]
  exact ⟨by linarith, le_refl 0⟩

theorem viaNeither_mem_cone (u : E) (hu : ‖u‖ = 1) (s : ℝ) (hs : |s| ≤ 1) :
    viaNeither u s ∈ coneOver E := by
  rw [mem_cone_iff_weights]
  obtain ⟨_, hb, hn⟩ := viaNeither_weights u hu s
  rw [hb, hn]
  exact ⟨le_refl 0, by linarith⟩

/-- The polarity runs each way backwards. -/
theorem flip_viaBoth (u : E) (s : ℝ) : flip (viaBoth u s) = viaBoth u (-s) := by
  ext <;> simp [viaBoth]

theorem flip_viaNeither (u : E) (s : ℝ) : flip (viaNeither u s) = viaNeither u (-s) := by
  ext <;> simp [viaNeither]

/-- A table is on the way through both exactly when its weight on neither is zero. -/
theorem table_on_viaBoth_iff (u : E) (a b n : ℝ) :
    table u a b n = viaBoth u (a - b) ↔ n = 0 := by
  simp [table, viaBoth]

/-- A table is on the way through neither exactly when is or isn't carries nothing, that is,
when its weight on both is zero. -/
theorem table_on_viaNeither_iff (u : E) {a b n : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h1 : a + b + n = 1) : table u a b n = viaNeither u (a - b) ↔ a = 0 ∨ b = 0 := by
  rw [← on_side_iff ha hb h1]
  simp only [table, viaNeither, Prod.mk.injEq, true_and]
  constructor <;> intro h <;> linarith

/-! ## E. What the symmetry fixes (in the plane) -/

section Plane

open Matrix

/-- Turning the plane by the angle `φ`. -/
def rot (φ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ := !![cos φ, -sin φ; sin φ, cos φ]

/-- The swap of the polarity whose pole is at the angle `α`: the mirror that exchanges its is
and its isn't and fixes the polarity a quarter-turn off. -/
def swapM (α : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![-cos (2 * α), -sin (2 * α); -sin (2 * α), cos (2 * α)]

theorem rot_zero : rot 0 = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [rot]

/-- The half-turn is the polarity. -/
theorem rot_pi : rot π = -1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [rot]

theorem rot_add (φ ψ : ℝ) : rot φ * rot ψ = rot (φ + ψ) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [rot, Matrix.mul_apply, Fin.sum_univ_two, cos_add, sin_add] <;> ring

/-- The swap sends its own pole to the opposite pole. -/
theorem swapM_pole (α : ℝ) : swapM α *ᵥ ![cos α, sin α] = ![-cos α, -sin α] := by
  have h := sin_sq_add_cos_sq α
  ext i
  fin_cases i
  · simp [swapM, Matrix.mulVec, dotProduct, Fin.sum_univ_two, cos_two_mul, sin_two_mul]
    linear_combination (-2 * cos α) * h
  · simp [swapM, Matrix.mulVec, dotProduct, Fin.sum_univ_two, cos_two_mul, sin_two_mul]
    linear_combination (0 : ℝ) * h

/-- The swap fixes the pole a quarter-turn off. -/
theorem swapM_perp_pole (α : ℝ) : swapM α *ᵥ ![-sin α, cos α] = ![-sin α, cos α] := by
  have h := sin_sq_add_cos_sq α
  ext i
  fin_cases i
  · simp [swapM, Matrix.mulVec, dotProduct, Fin.sum_univ_two, cos_two_mul, sin_two_mul]
    linear_combination (0 : ℝ) * h
  · simp [swapM, Matrix.mulVec, dotProduct, Fin.sum_univ_two, cos_two_mul, sin_two_mul]
    linear_combination (2 * cos α) * h

/-- **Two swaps make a turn**, by twice the angle between their poles. Defining the is/isn't
swap for every polarity already gives every turn. -/
theorem swapM_mul_swapM (α β : ℝ) : swapM α * swapM β = rot (2 * (α - β)) := by
  have e : 2 * (α - β) = 2 * α - 2 * β := by ring
  rw [e]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [rot, swapM, Matrix.mul_apply, Fin.sum_univ_two, cos_sub, sin_sub] <;> ring

/-- A swap is its own inverse. -/
theorem swapM_mul_self (α : ℝ) : swapM α * swapM α = 1 := by
  rw [swapM_mul_swapM, sub_self, mul_zero, rot_zero]

/-- The swaps of two polarities a quarter-turn apart compose to the polarity itself. -/
theorem swapM_perp (α : ℝ) : swapM α * swapM (α + π / 2) = -1 := by
  rw [swapM_mul_swapM]
  have e : 2 * (α - (α + π / 2)) = -π := by ring
  rw [e]
  ext i j; fin_cases i <;> fin_cases j <;> simp [rot]

/-- A squared length on the plane: `a x² + 2 b x y + c y²`. -/
def qf (a b c x y : ℝ) : ℝ := a * x ^ 2 + 2 * b * x * y + c * y ^ 2

/-- **One scale.** A squared length unchanged by every turn is a multiple of `x² + y²`. -/
theorem qf_rot_invariant_iff (a b c : ℝ) :
    (∀ φ x y : ℝ, qf a b c (cos φ * x - sin φ * y) (sin φ * x + cos φ * y) = qf a b c x y) ↔
      (a = c ∧ b = 0) := by
  constructor
  · intro h
    have h1 := h (π / 2) 1 0
    have h2 := h (π / 2) 1 1
    simp [qf] at h1 h2
    refine ⟨by linarith, by linarith⟩
  · rintro ⟨rfl, rfl⟩ φ x y
    have hs := sin_sq_add_cos_sq φ
    unfold qf
    linear_combination (a * (x ^ 2 + y ^ 2)) * hs

/-- **Two scales.** A squared length unchanged by the mirrors of two fixed axes has no cross
term, and nothing more: `a` and `c` stay free. -/
theorem qf_axes_invariant_iff (a b c : ℝ) :
    ((∀ x y : ℝ, qf a b c (-x) y = qf a b c x y) ∧ (∀ x y : ℝ, qf a b c x (-y) = qf a b c x y)) ↔
      b = 0 := by
  constructor
  · rintro ⟨h, _⟩
    have h1 := h 1 1
    simp [qf] at h1
    linarith
  · rintro rfl
    constructor <;> intro x y <;> simp [qf]

/-- An example with two scales that the mirrors of two fixed axes leave unchanged. -/
theorem two_scales :
    (∀ x y : ℝ, qf 1 0 4 (-x) y = qf 1 0 4 x y) ∧ (∀ x y : ℝ, qf 1 0 4 x (-y) = qf 1 0 4 x y) ∧
      qf 1 0 4 1 0 ≠ qf 1 0 4 0 1 := by
  refine ⟨fun x y => by simp [qf], fun x y => by simp [qf], by norm_num [qf]⟩

/-- The polarity alone leaves every squared length unchanged: it fixes the centre, not the
scale. -/
theorem qf_flip_invariant (a b c x y : ℝ) : qf a b c (-x) (-y) = qf a b c x y := by
  unfold qf; ring

/-- **Laws that respect turning.** A linear law of the plane commutes with every turn exactly
when it is "scale by `a` and turn by `b`". -/
theorem commute_rot_iff (M : Matrix (Fin 2) (Fin 2) ℝ) :
    (∀ φ : ℝ, M * rot φ = rot φ * M) ↔ ∃ a b : ℝ, M = !![a, -b; b, a] := by
  constructor
  · intro h
    have h1 := h (π / 2)
    have e00 := congrFun (congrFun h1 0) 0
    have e01 := congrFun (congrFun h1 0) 1
    simp [rot, Matrix.mul_apply, Fin.sum_univ_two] at e00 e01
    refine ⟨M 0 0, M 1 0, ?_⟩
    ext i j
    fin_cases i <;> fin_cases j <;> simp <;> linarith
  · rintro ⟨a, b, rfl⟩ φ
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [rot, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

/-- **Laws that respect two fixed axes.** A linear law that commutes with the mirrors of two
fixed axes is two separate scalings: it can turn nothing. -/
theorem commute_axes_iff (M : Matrix (Fin 2) (Fin 2) ℝ) :
    (M * !![-1, 0; 0, 1] = !![-1, 0; 0, 1] * M ∧ M * !![1, 0; 0, -1] = !![1, 0; 0, -1] * M) ↔
      ∃ a d : ℝ, M = !![a, 0; 0, d] := by
  constructor
  · rintro ⟨h, _⟩
    have e01 := congrFun (congrFun h 0) 1
    have e10 := congrFun (congrFun h 1) 0
    simp [Matrix.mul_apply, Fin.sum_univ_two] at e01 e10
    refine ⟨M 0 0, M 1 1, ?_⟩
    ext i j
    fin_cases i <;> fin_cases j <;> simp <;> linarith
  · rintro ⟨a, d, rfl⟩
    constructor <;> ext i j <;> fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two]

/-- **A swap reverses the sense of turning.** Seen through the swap of any polarity, the law
"scale by `a`, turn by `b`" is the law "scale by `a`, turn by `−b`". -/
theorem swap_conj (α a b : ℝ) : swapM α * !![a, -b; b, a] * swapM α = !![a, b; -b, a] := by
  have h := sin_sq_add_cos_sq (2 * α)
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [swapM, Matrix.mul_apply, Fin.sum_univ_two]
  · linear_combination a * h
  · linear_combination b * h
  · linear_combination (-b) * h
  · linear_combination a * h

/-- A linear law that commutes with the swap of every polarity only scales: it turns nothing. -/
theorem commute_all_swaps_iff (M : Matrix (Fin 2) (Fin 2) ℝ) :
    (∀ α : ℝ, M * swapM α = swapM α * M) ↔ ∃ a : ℝ, M = !![a, 0; 0, a] := by
  constructor
  · intro h
    have h0 := h 0
    have h1 := h (π / 4)
    have e01 := congrFun (congrFun h0 0) 1
    have e10 := congrFun (congrFun h0 1) 0
    have f00 := congrFun (congrFun h1 0) 0
    have f01 := congrFun (congrFun h1 0) 1
    have hp : 2 * (π / 4) = π / 2 := by ring
    simp [swapM, Matrix.mul_apply, Fin.sum_univ_two, hp] at e01 e10 f00 f01
    refine ⟨M 0 0, ?_⟩
    ext i j
    fin_cases i <;> fin_cases j <;> simp <;> linarith
  · rintro ⟨a, rfl⟩ α
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [swapM, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

end Plane

/-! ## F. A steadily turning reading (in the plane)

The turning is assumed, not derived; no law of motion is adopted. -/

/-- The reading at the fixed place at distance `r` from the axle and direction `θ`, along the
pole at the angle `φ`. -/
def rd (r θ φ : ℝ) : ℝ := r * cos θ * cos φ + r * sin θ * sin φ

theorem rd_eq (r θ φ : ℝ) : rd r θ φ = r * cos (θ - φ) := by
  unfold rd; rw [cos_sub]; ring

/-- A place's own pole reads its distance from the axle. -/
theorem rd_own (r θ : ℝ) : rd r θ θ = r := by
  rw [rd_eq, sub_self, cos_zero, mul_one]

/-- A pole a quarter-turn from a place's own reads zero: is and isn't in balance. -/
theorem rd_quarter (r θ : ℝ) : rd r θ (θ + π / 2) = 0 := by
  rw [rd_eq]
  have : θ - (θ + π / 2) = -(π / 2) := by ring
  rw [this, cos_neg, cos_pi_div_two, mul_zero]

/-- Half a turn of the polarity exchanges is and isn't. -/
theorem rd_half_turn (r θ φ : ℝ) : rd r θ (φ + π) = -rd r θ φ := by
  unfold rd; rw [cos_add_pi, sin_add_pi]; ring

/-- A whole turn changes nothing. -/
theorem rd_full_turn (r θ φ : ℝ) : rd r θ (φ + 2 * π) = rd r θ φ := by
  unfold rd; rw [cos_add_two_pi, sin_add_two_pi]

theorem rd_abs_le (r θ φ : ℝ) : |rd r θ φ| ≤ |r| := by
  rw [rd_eq, abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg r) (abs_cos_le_one _)

/-- The readings along a pole and along the pole a quarter-turn off: their squares add to the
squared distance from the axle, whichever pole is taken. -/
theorem rd_sq_add (r θ φ : ℝ) : rd r θ φ ^ 2 + rd r θ (φ + π / 2) ^ 2 = r ^ 2 := by
  have h1 := sin_sq_add_cos_sq θ
  have h2 := sin_sq_add_cos_sq φ
  unfold rd
  rw [cos_add_pi_div_two, sin_add_pi_div_two]
  linear_combination (r ^ 2 * (sin θ ^ 2 + cos θ ^ 2)) * h2 + r ^ 2 * h1

/-- **The wave.** The polarity turns about the axle at the steady rate `ω`; the place stays
where it is; this is its reading at the moment `t`. -/
def wave (r θ ω t : ℝ) : ℝ := rd r θ (ω * t)

/-- The pattern travels round the axle at the rate `ω`. -/
theorem wave_travels (r θ ω t s : ℝ) : wave r (θ + ω * s) ω (t + s) = wave r θ ω t := by
  unfold wave
  rw [rd_eq, rd_eq]
  congr 2
  ring

/-- **Each fixed place swings between is and isn't.** The exact difference form of
`z'' = −ω² z`. -/
theorem wave_oscillates (r θ ω t s : ℝ) :
    wave r θ ω (t + s) + wave r θ ω (t - s) = 2 * cos (ω * s) * wave r θ ω t := by
  unfold wave
  rw [rd_eq, rd_eq, rd_eq]
  have e1 : θ - ω * (t + s) = (θ - ω * t) - ω * s := by ring
  have e2 : θ - ω * (t - s) = (θ - ω * t) + ω * s := by ring
  rw [e1, e2, cos_sub, cos_add]
  ring

/-- **The difference form of the wave equation, for this assumed reading.** For places spaced `ω s` apart round the axle and
moments `s` apart: next place plus previous place equals next moment plus previous moment. -/
theorem wave_lattice (r θ ω t s : ℝ) :
    wave r (θ + ω * s) ω t + wave r (θ - ω * s) ω t =
      wave r θ ω (t + s) + wave r θ ω (t - s) := by
  unfold wave
  rw [rd_eq, rd_eq, rd_eq, rd_eq]
  have e1 : θ + ω * s - ω * t = (θ - ω * t) + ω * s := by ring
  have e2 : θ - ω * s - ω * t = (θ - ω * t) - ω * s := by ring
  have e3 : θ - ω * (t + s) = (θ - ω * t) - ω * s := by ring
  have e4 : θ - ω * (t - s) = (θ - ω * t) + ω * s := by ring
  rw [e1, e2, e3, e4]
  ring

/-- The two senses of turning, added, stand still: a swing in place with no travel. -/
theorem counter_rotating (r θ ω t : ℝ) :
    wave r θ ω t + wave r θ (-ω) t = 2 * (r * cos θ) * cos (ω * t) := by
  unfold wave rd
  have : -ω * t = -(ω * t) := by ring
  rw [this, cos_neg, sin_neg]
  ring

/-- A mirror exchanges the two senses of turning. -/
theorem wave_mirror (r θ ω t : ℝ) : wave r (-θ) ω t = wave r θ (-ω) t := by
  unfold wave rd
  have : -ω * t = -(ω * t) := by ring
  rw [this, cos_neg, sin_neg, cos_neg, sin_neg]
  ring

/-- The linear law "scale by `a`, turn by `b`" on the plane (`commute_rot_iff`). -/
def law (a b : ℝ) (v : ℝ × ℝ) : ℝ × ℝ := (a * v.1 - b * v.2, b * v.1 + a * v.2)

/-- Such a law multiplies the squared distance from the axle by `a² + b²`, whatever the
direction. -/
theorem law_norm (a b : ℝ) (v : ℝ × ℝ) :
    (law a b v).1 ^ 2 + (law a b v).2 ^ 2 = (a ^ 2 + b ^ 2) * (v.1 ^ 2 + v.2 ^ 2) := by
  simp only [law]; ring

theorem law_polar (ρ ω R ψ : ℝ) :
    law (ρ * cos ω) (ρ * sin ω) (R * cos ψ, R * sin ψ) =
      (ρ * R * cos (ψ + ω), ρ * R * sin (ψ + ω)) := by
  simp only [law, cos_add, sin_add]
  ext <;> simp <;> ring

/-- **After `T` moments** the state is the present one scaled by `ρ^T` and turned by `Tω`. -/
theorem law_iterate (ρ ω r θ : ℝ) (T : ℕ) :
    (law (ρ * cos ω) (ρ * sin ω))^[T] (r * cos θ, r * sin θ) =
      (ρ ^ T * r * cos (θ + T * ω), ρ ^ T * r * sin (θ + T * ω)) := by
  induction T with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, law_polar]
    have e : θ + (n : ℝ) * ω + ω = θ + ((n + 1 : ℕ) : ℝ) * ω := by push_cast; ring
    rw [e, pow_succ]
    refine Prod.ext ?_ ?_ <;> dsimp only <;> ring

/-- The reading of a state `v` of the plane along the pole at the angle `φ`. -/
def rdv (v : ℝ × ℝ) (φ : ℝ) : ℝ := v.1 * cos φ + v.2 * sin φ

theorem rdv_polar (r θ φ : ℝ) : rdv (r * cos θ, r * sin θ) φ = rd r θ φ := rfl

/-- **Which present reading a future reading rests on.** Under a law that respects turning,
the reading along a pole after `T` moments is `ρ^T` times the present reading along the pole
turned back by `Tω`. -/
theorem horizon_reading (ρ ω r θ φ : ℝ) (T : ℕ) :
    rdv ((law (ρ * cos ω) (ρ * sin ω))^[T] (r * cos θ, r * sin θ)) φ =
      ρ ^ T * rd r θ (φ - T * ω) := by
  rw [law_iterate]
  simp only [rdv]
  rw [rd_eq]
  have e : θ - (φ - T * ω) = (θ + T * ω) - φ := by ring
  rw [e, cos_sub]
  ring

/-- **The split across the present readings.** The future reading along a pole is `ρ^T` times
`cos(Tω)` of the present reading along that pole plus `sin(Tω)` of the present reading along
the pole a quarter-turn back. -/
theorem horizon_split (ρ ω r θ φ : ℝ) (T : ℕ) :
    rdv ((law (ρ * cos ω) (ρ * sin ω))^[T] (r * cos θ, r * sin θ)) φ =
      ρ ^ T * (cos (T * ω) * rd r θ φ + sin (T * ω) * rd r θ (φ - π / 2)) := by
  rw [horizon_reading]
  unfold rd
  rw [cos_sub, sin_sub, cos_sub φ, sin_sub φ, cos_pi_div_two, sin_pi_div_two]
  ring

/-- **The sum rule.** The two shares of `horizon_split` are `cos(Tω)` and `sin(Tω)`: their
squares add to one at every horizon. What one pole's present reading loses in bearing on the
future, the pole a quarter-turn off gains. -/
theorem horizon_sum_rule (ω : ℝ) (T : ℕ) : cos (T * ω) ^ 2 + sin (T * ω) ^ 2 = 1 :=
  cos_sq_add_sin_sq _

/-! ## G. What a reading can and cannot foretell -/

section Foretell

open MeasureTheory

variable {Ω : Type*} [MeasurableSpace Ω]

/-- **Selection rule.** Under a chance law `μ` that a symmetry `τ` leaves unchanged, if `τ`
multiplies `f` by `c` and `g` by `c'` with `c c' ≠ 1`, then `f` and `g` have zero product
moment. -/
theorem selection {𝕜 : Type*} [RCLike 𝕜] (μ : Measure Ω) (τ : Ω ≃ᵐ Ω)
    (hτ : MeasurePreserving τ μ μ) (f g : Ω → 𝕜) (c c' : 𝕜)
    (hf : ∀ ω, f (τ ω) = c * f ω) (hg : ∀ ω, g (τ ω) = c' * g ω) (hc : c * c' ≠ 1) :
    ∫ ω, f ω * g ω ∂μ = 0 := by
  have h := hτ.integral_comp' (fun ω => f ω * g ω)
  simp only [hf, hg] at h
  have h2 : ∫ ω, c * f ω * (c' * g ω) ∂μ = (c * c') * ∫ ω, f ω * g ω ∂μ := by
    rw [← integral_const_mul]
    congr 1
    funext ω
    ring
  rw [h2] at h
  have h3 : (c * c' - 1) * ∫ ω, f ω * g ω ∂μ = 0 := by linear_combination h
  rcases mul_eq_zero.mp h3 with h' | h'
  · exact absurd (sub_eq_zero.mp h') hc
  · exact h'

/-- A quantity that changes sign with the polarity and one that does not are uncorrelated. -/
theorem odd_even_uncorrelated (μ : Measure Ω) (τ : Ω ≃ᵐ Ω) (hτ : MeasurePreserving τ μ μ)
    (Y g : Ω → ℝ) (hY : ∀ ω, Y (τ ω) = -Y ω) (hg : ∀ ω, g (τ ω) = g ω) :
    ∫ ω, Y ω * g ω ∂μ = 0 :=
  selection μ τ hτ Y g (-1) 1 (fun ω => by rw [hY]; ring) (fun ω => by rw [hg]; ring)
    (by norm_num)

/-- **No even feature foretells an odd target.** Under a chance law the polarity leaves
unchanged, forecasting a sign-changing target `Y` by any function `g` of quantities the
polarity does not change has squared error `E[Y²] + E[g²]`: never below that of forecasting
zero. -/
theorem odd_target_even_feature (μ : Measure Ω) (τ : Ω ≃ᵐ Ω) (hτ : MeasurePreserving τ μ μ)
    (Y g : Ω → ℝ) (hY : ∀ ω, Y (τ ω) = -Y ω) (hg : ∀ ω, g (τ ω) = g ω)
    (hY2 : Integrable (fun ω => Y ω ^ 2) μ) (hg2 : Integrable (fun ω => g ω ^ 2) μ)
    (hYg : Integrable (fun ω => Y ω * g ω) μ) :
    ∫ ω, (Y ω - g ω) ^ 2 ∂μ = ∫ ω, Y ω ^ 2 ∂μ + ∫ ω, g ω ^ 2 ∂μ ∧
      ∫ ω, Y ω ^ 2 ∂μ ≤ ∫ ω, (Y ω - g ω) ^ 2 ∂μ := by
  have h0 := odd_even_uncorrelated μ τ hτ Y g hY hg
  have e : (fun ω => (Y ω - g ω) ^ 2) =
      fun ω => (Y ω ^ 2 - 2 * (Y ω * g ω)) + g ω ^ 2 := by
    funext ω; ring
  have hI : Integrable (fun ω => Y ω ^ 2 - 2 * (Y ω * g ω)) μ := hY2.sub (hYg.const_mul 2)
  have key : ∫ ω, (Y ω - g ω) ^ 2 ∂μ = ∫ ω, Y ω ^ 2 ∂μ + ∫ ω, g ω ^ 2 ∂μ := by
    rw [e, integral_add hI hg2, integral_sub hY2 (hYg.const_mul 2), integral_const_mul, h0]
    ring
  refine ⟨key, ?_⟩
  rw [key]
  have : 0 ≤ ∫ ω, g ω ^ 2 ∂μ := integral_nonneg (fun ω => sq_nonneg _)
  linarith

/-- **The value of a reading is the same for every turned copy of it.** If a turn `τ` leaves
the chance law and the target unchanged, any forecast rule applied to a reading `S` has the same
squared error as the same rule applied to `S` turned. -/
theorem value_constant_on_orbits {β : Type*} (μ : Measure Ω) (τ : Ω ≃ᵐ Ω)
    (hτ : MeasurePreserving τ μ μ) (Y : Ω → ℝ) (hY : ∀ ω, Y (τ ω) = Y ω) (S : Ω → β)
    (k : β → ℝ) :
    ∫ ω, (Y ω - k (S (τ ω))) ^ 2 ∂μ = ∫ ω, (Y ω - k (S ω)) ^ 2 ∂μ := by
  have h := hτ.integral_comp' (fun ω => (Y ω - k (S ω)) ^ 2)
  simp only [hY] at h
  exact h

/-- **Order.** A complex reading `f` has order `m` under the turning `ρ` when a turn by `φ`
multiplies it by `e^{i m φ}`. -/
def HasOrder (ρ : ℝ → Ω → Ω) (f : Ω → ℂ) (m : ℤ) : Prop :=
  ∀ (φ : ℝ) (ω : Ω), f (ρ φ ω) = Complex.exp ((m : ℂ) * φ * Complex.I) * f ω

/-- Orders add under products. -/
theorem HasOrder.mul {ρ : ℝ → Ω → Ω} {f g : Ω → ℂ} {m n : ℤ} (hf : HasOrder ρ f m)
    (hg : HasOrder ρ g n) : HasOrder ρ (fun ω => f ω * g ω) (m + n) := by
  intro φ ω
  show f (ρ φ ω) * g (ρ φ ω) = Complex.exp (((m + n : ℤ) : ℂ) * φ * Complex.I) * (f ω * g ω)
  rw [hf φ ω, hg φ ω]
  have : ((m + n : ℤ) : ℂ) * φ * Complex.I = (m : ℂ) * φ * Complex.I + (n : ℂ) * φ * Complex.I := by
    push_cast; ring
  rw [this, Complex.exp_add]
  ring

/-- The conjugate of a reading of order `m` has order `−m`. -/
theorem HasOrder.conj {ρ : ℝ → Ω → Ω} {f : Ω → ℂ} {m : ℤ} (hf : HasOrder ρ f m) :
    HasOrder ρ (fun ω => (starRingEnd ℂ) (f ω)) (-m) := by
  intro φ ω
  show (starRingEnd ℂ) (f (ρ φ ω)) =
    Complex.exp (((-m : ℤ) : ℂ) * φ * Complex.I) * (starRingEnd ℂ) (f ω)
  have e : (starRingEnd ℂ) ((m : ℂ) * φ * Complex.I) = ((-m : ℤ) : ℂ) * φ * Complex.I := by
    rw [map_mul, map_mul, Complex.conj_I, Complex.conj_ofReal, map_intCast]
    push_cast; ring
  rw [hf φ ω, map_mul, ← Complex.exp_conj, e]

/-- A constant has order zero. -/
theorem hasOrder_const (ρ : ℝ → Ω → Ω) (c : ℂ) : HasOrder ρ (fun _ => c) 0 := by
  intro φ ω; simp

/-- Powers multiply the order. -/
theorem HasOrder.pow {ρ : ℝ → Ω → Ω} {f : Ω → ℂ} {m : ℤ} (hf : HasOrder ρ f m) (k : ℕ) :
    HasOrder ρ (fun ω => f ω ^ k) (k * m) := by
  induction k with
  | zero => simpa using hasOrder_const ρ 1
  | succ n ih =>
    have h := ih.mul hf
    have e : (n : ℤ) * m + m = ((n + 1 : ℕ) : ℤ) * m := by push_cast; ring
    rw [e] at h
    convert h using 2
    rw [pow_succ]

/-- **The polarity and the order.** Where a turn by `π` is the polarity, a reading of order `m`
is multiplied by `(−1)^m`: readings of even order do not see the polarity, readings of odd
order change sign. -/
theorem HasOrder.flip {ρ : ℝ → Ω → Ω} {f : Ω → ℂ} {m : ℤ} (hf : HasOrder ρ f m) (ω : Ω) :
    f (ρ π ω) = (-1 : ℂ) ^ m * f ω := by
  rw [hf π ω]
  congr 1
  have : (m : ℂ) * (π : ℝ) * Complex.I = (m : ℂ) * ((π : ℂ) * Complex.I) := by ring
  rw [this, Complex.exp_int_mul, Complex.exp_pi_mul_I]

/-- **Selection by order.** If every turn leaves the chance law unchanged, two readings whose
orders do not cancel have zero product moment. -/
theorem order_selection (μ : Measure Ω) (ρ : ℝ → Ω ≃ᵐ Ω)
    (hρ : ∀ φ, MeasurePreserving (ρ φ) μ μ) (f g : Ω → ℂ) (m n : ℤ)
    (hf : HasOrder (fun φ => ρ φ) f m) (hg : HasOrder (fun φ => ρ φ) g n) (hmn : m + n ≠ 0) :
    ∫ ω, f ω * g ω ∂μ = 0 := by
  have hne : ((m + n : ℤ) : ℂ) ≠ 0 := by exact_mod_cast hmn
  set φ : ℝ := π / ((m + n : ℤ) : ℝ) with hφ
  refine selection μ (ρ φ) (hρ φ) f g _ _ (hf φ) (hg φ) ?_
  rw [← Complex.exp_add]
  have e : (m : ℂ) * φ * Complex.I + (n : ℂ) * φ * Complex.I = (π : ℂ) * Complex.I := by
    rw [hφ]
    push_cast
    push_cast at hne
    field_simp
  rw [e, Complex.exp_pi_mul_I]
  norm_num

/-- The turning of the plane, written as the complex numbers: a turn by `φ` multiplies the
place's coordinate by `e^{iφ}`. -/
def planeTurn (φ : ℝ) (ζ : ℂ) : ℂ := Complex.exp (φ * Complex.I) * ζ

/-- The place's own coordinate has order one. -/
theorem hasOrder_id : HasOrder planeTurn (fun ζ => ζ) 1 := by
  intro φ ζ
  simp [planeTurn]

/-- Its conjugate has order minus one. -/
theorem hasOrder_conj : HasOrder planeTurn (fun ζ => (starRingEnd ℂ) ζ) (-1) :=
  hasOrder_id.conj

/-- **Degree and order.** The product of `k` copies of the coordinate and `l` copies of its
conjugate, a feature of degree `k + l`, has order `k − l`: the same parity as its degree and no
larger in size. -/
theorem hasOrder_monomial (k l : ℕ) :
    HasOrder planeTurn (fun ζ => ζ ^ k * (starRingEnd ℂ) ζ ^ l) ((k : ℤ) - l) := by
  have h := (hasOrder_id.pow k).mul (hasOrder_conj.pow l)
  have e : (k : ℤ) * 1 + (l : ℤ) * (-1) = (k : ℤ) - l := by ring
  rw [e] at h
  exact h

end Foretell

/-- **The worth of one feature.** For a target with mean square `A`, a feature with mean square
`C > 0` and product moment `B`, no straight-line use of the feature has squared error below
`A − B²/C`. -/
theorem best_linear (A B C : ℝ) (hC : 0 < C) (β : ℝ) :
    A - B ^ 2 / C ≤ A - 2 * β * B + β ^ 2 * C := by
  have h : A - 2 * β * B + β ^ 2 * C - (A - B ^ 2 / C) = (β * C - B) ^ 2 / C := by
    field_simp; ring
  have h2 : 0 ≤ (β * C - B) ^ 2 / C := div_nonneg (sq_nonneg _) hC.le
  linarith

/-- The bound is reached: the reduction in squared error from the feature is exactly `B²/C`. -/
theorem best_linear_attained (A B C : ℝ) (hC : 0 < C) :
    A - 2 * (B / C) * B + (B / C) ^ 2 * C = A - B ^ 2 / C := by
  field_simp; ring

end

end ObeliskV1.Polarity
