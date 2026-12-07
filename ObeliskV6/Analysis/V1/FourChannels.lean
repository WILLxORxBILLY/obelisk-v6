import Mathlib
import ObeliskV6.Analysis.V1.ConeMirror
import ObeliskV6.Analysis.V1.Polarity
import ObeliskV6.Analysis.V1.GapSelection
import ObeliskV6.Analysis.V1.Collapse
import ObeliskV6.Analysis.V1.MirrorMeasure

/-! **Carried into v6** from obelisk v1 (GitHub `obelisk-theory`), `theory/proofs/lean/Obelisk/FourChannels.lean` at branch `claude/polarity-axes-488038`, commit `f528f63b`; Lean 4.34. Namespace `Obelisk` is renamed `ObeliskV1`; imports point here. Proofs unchanged except local fixes for Lean 4.36 and the Physlib Mathlib. Quotations of the owner inside comments are replaced by a marker; the words stay in the source repository. v1 has its own geometry; nothing here is stated on the primitives of `Obelisk/Primitives.lean`. Record labels (W-, TC-, R-, S-) are v1's. -/


/-!
# The mirror and the half-turn together: four channels on the cone

Agent-written (Claude Code session `polarity-axes-488038`), 2026-11-15, **tracker #246**. Part C
rests on `Obelisk/MirrorMeasure.lean` (subagent alpha-trion, the same day; compiled and read by
this session).

**The charge.** On 2026-11-15 Will handed this work the arc of a thread of his, with the words
[the owner's words; kept in the source repository] (his paste is filed unedited at
`research/handoffs/chat-arc-20261115/ARC.md` on the branch `claude/land-lanes-20261115`). The
head session relayed the job as building the four channels of the mirror and the half-turn on
the cone. The arc's own question for this piece: [the owner's words; kept in the source repository]

His sentences this rests on:

* [the owner's words; kept in the source repository] (approved text, section 2, W-105)
* [the owner's words; kept in the source repository] (section 2a, W-106)
* [the owner's words; kept in the source repository] (section 2a, W-106)
* [the owner's words; kept in the source repository] (typed to
  this work, 2026-11-15) and [the owner's words; kept in the source repository] (Will, typed in the head
  session, same day)

None of these sentences is proved here as he wrote it; each part below says what is proved.

**What the arc already states.** Its section 2 states the two radii without their order (sum,
product, the squared difference) and that at most one binary distinction is hidden. Its section
3 states the swap and the half-turn as two commuting operations that each undo themselves, the
weight `√(D / r)` under which the swap keeps sizes for the volume `r dr dD dθ`, and the four
projectors `¼ (I + ε U_σ)(I + η U_ρ)`. Parts A to C prove those constructions on the cone as
typed in this repository (`unordered_pair`, `hidden_side`, `chan`, `size_mirror`,
`selfAdjoint_mirror`, `channels_orthogonal`); the arc is their source, not this work. What is
added here: the order rules for a response, the statements at the slanted surface, the power-one
(density) version and the moments, and the count.

**Standing.** On the merits this is about the model as he holds it. The mirror is proved result
4 of the approved text (record C-083, `ObeliskV1.ConeMirror`, there in one flat slice through the
centre line; here it is carried all the way round). The half-turn about the centre line is this
work's encoding (`ObeliskV1.Polarity`), read against his sentence above on a polarity on an axle;
see reading 4 below. Nothing here picks a law of motion, renames a direction or defines an
energy. The module is compiled in the `candidate` build group, the group for
modules `ObeliskV1.lean` does not import. The approved text does not yet state these results.
Will's direction to this work, 2026-11-15, stands: [the owner's words; kept in the source repository]

**Readings by this work, not part of the model.**

1. A field on the places where the mirror acts is taken as one real function there. Its part on
   the solid cone is an inside field and its part on the rest an outside field. Whether his two
   fields are one density or two is not stated by him, and nothing here depends on it.
2. The mirror of a field is defined at every power `s` of the stretch. Which power applies is
   not chosen here. Power zero reads a function at the mirrored place. Power one is the mirror
   of a density: weighing it with any weight is weighing the density with the mirrored weight
   (`pairing_mirror`). Power one half is the arc's, and keeps sizes (`size_mirror`).
3. His words give each field [the owner's words; kept in the source repository]. Nothing says those dynamics commute with the
   mirror. The theorems say what holds in the class of dynamics and gap rules that do, and what
   is left when they do not.
4. His sentence speaks of [the owner's words; kept in the source repository]. Taking the half-turn about the centre line as the exchange of the two ends of that
   polarity is a reading by this work and by `ObeliskV1.Polarity`, not part of the primitive. It is
   the one such exchange that does not depend on which pole is chosen.
5. Radius minus depth (`dep`) is a coordinate of a place: the direction through the slanted
   surface. The older text's word for it is the cell's departure. Will to this work, 2026-11-15:
   [the owner's words; kept in the source repository] Here it is only the direction along which a density's moments are taken.
   It is not treated as a thing of the model, and no reading of it is chosen.

**What is proved, in plain words.**

*Part A, the algebra.* Take two linear operations that each undo themselves and that commute.
Every element splits in exactly one way into four parts: kept by both, reversed by the second
only, reversed by the first only, reversed by both (`chan`, `chan_sum`, `chan_first`,
`chan_second`, `chan_chan`, `chan_chan_other`, `chan_unique`). These are standard facts about
two commuting involutions. A linear rule that commutes with both operations never moves anything
from one part to another, after any number of steps (`chan_commute`, `chan_iterate`). A rule that
is not linear can: the kept sets of each operation are preserved (`kept_stays`), but two reversed
kinds together make the third (`two_make_third`, an example on three numbers).

*The response, at every size and with no smoothness.* If the response is unchanged by both
operations and the base is kept by both, then reversing the signs of any two of the three
reversed parts together leaves the response unchanged (`channel_signs`). Where derivatives
exist: with only two of the three reversed kinds present, every derivative that takes either one
an odd number of times is zero (`pair_orders`), so there is no second-order cross term between
them and no term of any odd total order. `pair_orders` is stated for two operations, each keeping
one of the two kinds and reversing the other. For the kinds reversed by one operation each these
are the two operations themselves; for a pair that includes the kind reversed by both, one of the
two is the two operations taken together, to which the response is also blind. That instantiation
is not written out as its own theorem.

*The response at order `k`, for smooth responses on a normed space.* The response is unchanged
by both operations and the base is kept by both. Then the `k`-th order response to `k`
disturbances, each in one channel, is zero unless the first operation's signs multiply to `+1`
and the second's multiply to `+1` (`four_selection`; for the gap `T` steps on under smooth
dynamics that commute with both and a smooth gap rule blind to both,
`futureGap_four_selection`). In counts: with `a`, `b`, `c` disturbances of the three reversed
kinds, the two products are `+1` exactly when `a`, `b`, `c` are all even or all odd
(`counts_rule`, which is arithmetic and is not tied in Lean to the sign products). **Read off
`four_selection` and `counts_rule` by hand, not one theorem: at first order only the part kept
by both can show. At second order each part can show only through its own square, and no two
different parts can show together. The first order at which the three reversed parts can show
together is the third, one of each.** That they can is shown by an example, the response
`a b c` on three numbers, whose value on `s`, `t`, `u` of the three kinds is `s t u`
(`triple_shows`; it is stated as that value, not as a third derivative). These follow from
`GapSelection.higher_order_selection` applied to each operation; they are corollaries, not new
mathematics. Nothing here proves that any part does show.

*What a broken symmetry lets through* (three examples on three numbers, not theorems about
fields). Keep the second operation and break the first: the part reversed by the first alone
shows at first order (`first_broken_shows`), while everything the second reverses is still held
to the second's own rule, by `GapSelection.higher_order_selection` applied to the second
operation alone (`four_selection` itself needs both). Likewise with
the roles exchanged (`second_broken_shows`). Break both and keep the two together: the part
reversed by both shows at first order, and the response is reversed by each operation alone
(`joint_only`).

*Part B, on the cone.* The mirror on places (`mirrorMap`) is `ConeMirror.mirrorPt` on the places
off the centre line and below the level of the apex, within radius one and at height at least
zero (`dom`); in radius, depth below the apex and direction it swaps radius with depth and keeps
direction (`rd_mirrorMap`, `dirOf_mirror`). There it undoes itself (`mirrorMap_mirrorMap`),
commutes with the half-turn (`mirrorMap_flip`), keeps in place exactly the slanted surface
(`mirrorMap_eq_self_iff`), and exchanges the solid cone with the part on or outside the surface
(`mirrorMap_mem_cone_iff`, `mirrorMap_of_cone`). Neither the half-turn nor the two together keep
any such place (`flip_ne`, `mirror_flip_ne`): a place off the surface has four images, a place
on it two.

*The two radii without their order.* Radius plus depth and radius times depth give the two
numbers and not which is which (`unordered_pair`); what they leave out is radius minus depth
(`dep`, how far a place is through the surface, positive outside) up to its sign (`disc_dep`),
which the mirror reverses and the half-turn keeps (`dep_mirror`, `dep_flip`). Two places with
the same sum, product and direction are the same place or mirror images, with opposite values of
it (`hidden_side`): the one thing hidden is which side of the surface.

*Fields.* The mirror of a field at power `s` (`mirrorPow`) undoes itself and commutes with the
half-turn of a field at every `s` (`mirrorPow_mirrorPow`, `mirrorPow_fieldFlip`), so Part A
gives four channels of every field on the cone (`fieldChan`, `fieldChan_sum`,
`fieldChan_mirror`, `fieldChan_turn`, `fieldChan_idem`, `fieldChan_other`) and the sign rules
for a response on fields (`cone_channel_signs`). The powers differ only by a power of the
radius (`mirrorPow_conj`).

*At the slanted surface.* [the owner's words; kept in the source repository] here is `surf`: the slanted surface where the mirror
acts, so without the apex and with the rim of the base. A field the mirror reverses is zero on
it, at every power (`reversed_zero_on_surface`, `fieldChan_reversed_surface`). **So a rule that
reads a field only on that surface cannot see either channel the mirror reverses, at any size
or order** (`surface_rule_blind`). (At the apex, and everywhere else outside `dom`, such a field
is zero only by the convention that the mirror does nothing there.) Along the line square to the
surface the mirror reverses the offset (`mirror_normalPt`). **At power zero**, away from the
apex and the rim, a field the mirror keeps takes equal values at opposite offsets and has no
slope through the surface where a slope exists (`kept_even_through_surface`,
`kept_flat_through_surface`), and a field it reverses takes opposite values
(`reversed_odd_through_surface`). So at power zero, read off these lemmas and not one theorem,
the kept channels show on the surface as value and the reversed channels as slope through it.
**This is false for a density as it stands.** A density the mirror keeps at power one can have a
slope through the surface (the reviewer's example: one over the radius, kept by both operations,
slope `-1 / a ^ 2`; not in this module). For a density the statement holds for the radius times
the density, the amount for each unit of radius, depth and angle: that product is kept or
reversed at power zero exactly as the density is at power one (`density_times_radius`), so for a
kept density it is the radius times the density that has no slope through the surface
(`kept_density_flat`).

*Part C, volume.* The mirror stretches volume by depth over radius: for every real function,
with no integrability hypothesis, the integral over `dom` of the stretch times the function at
the mirrored place equals the integral of the function (`integral_mirror`, from
`MirrorMeasure.integral_mirror_quarter`). So the mirror at power one keeps the total amount
over `dom` (`mass_mirror`) and weighing the mirrored density is weighing the density with the
mirrored weight (`pairing_mirror`); at power one half it keeps sizes (`size_mirror`), and fields
in different channels at that power have product integral zero (`channels_orthogonal`). Integrals
that do not exist read zero, so each of these says something only where the integrals exist.

*The moments of a density.* `moment2 c w u j k` is the moment of a density of order `j`
through the surface (in radius minus depth) and order `k` round the centre line (in the cosine
of the direction along a pole), with a weight, over `dom`.
The mirror of the density multiplies it by `(-1) ^ j` (weight blind to the mirror) and the
half-turn by `(-1) ^ k` (weight blind to the half-turn) (`moment2_mirror`,
`moment2_fieldFlip`). **So the moments of the `(ε, η)` channel of a density are zero unless
`ε = (-1) ^ j` and `η = (-1) ^ k`** (`moment2_channel_null`, `moment2_fieldChan_null`). Two
things this does not say. It does not say the moment of a density equals the moment of its
matching channel: that needs the four channels' integrals to exist and is not proved. And these
moments do not detect a channel: all of them can be zero while the channel is not (the
reviewer's example, not in this module: with weight one, a density reversed by the reflection
across the pole's line sits in a channel the half-turn reverses and has every such moment
zero).

*Part D, the count.* For four amounts, none negative and each pair with a positive sum, the
Shannon sum is the term of their total plus what telling the pairs apart costs plus what telling
apart the two of each pair costs (`four_split`, from `Collapse.pair_split` used three times;
this is the standard grouping rule of Shannon entropy). What is hidden is at most two bits for
each unit of amount (`four_erased_le`), and, when each pair has a positive sum, exactly two
when and only when the four amounts are equal (`four_erased_eq_iff`). On the surface a place has
two images, not four, and the count there is the pair count of `ObeliskV1.Collapse`.

**What is not established.**

* No law of motion or gap rule in the repository is shown to commute with the mirror or with the
  half-turn.
* `four_selection` and `futureGap_four_selection` need a normed space. The fields typed here (all
  real functions on places) carry none, so for fields only `cone_channel_signs` and
  `pair_orders` apply; the count rule at order `k` is not built for fields.
* The mirror on places is the identity outside `dom` by definition, not by a fact: on the centre
  line, at the level of the apex, beyond radius one and below height zero nothing is paired, and
  the channels the mirror reverses are zero there by that definition. The true mirror has no
  value on the centre line; places nearing it go to places nearing the plane level with the apex
  (`rd_mirrorMap`), where the approved text has no cells (W-020).
* The statements about slope through the surface are at power zero, and for a density they
  are about the radius times the density (`density_times_radius`, `kept_density_flat`), not the
  density. The gradient of a density under the mirror is not treated beyond that one line.
* `moment2` is over `dom` and in the cosine of the direction; `Collapse.moment` is over all
  places and in the reading along the pole. No lemma ties the two.
* The count is at one set of four amounts. Its sum over a whole distribution is not formalized,
  and nothing ties the four amounts to a density's amounts in four mirrored volumes.
* The arc's sections 4 to 7 (a sequence of seams, the running one-bit memory, harmonics,
  cost) are not touched. Its small first model is not built as one object: the hidden side is
  `hidden_side`, the case where it does not matter is `Collapse.futureGap_on_collapsed` (which
  holds for any operation that undoes itself), and the case where it matters is an example on
  three numbers.
-/

namespace ObeliskV1.FourChannels

open ObeliskV1 MeasureTheory Real

noncomputable section

/-! ## Part A. Two operations that each undo themselves and commute: four channels -/

section Algebra

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- The channel with sign `ε` under the first operation `S` and sign `η` under the second
operation `R`: `¼ (1 + ε S)(1 + η R)`. -/
def chan (S R : V →ₗ[ℝ] V) (ε η : ℝ) : V →ₗ[ℝ] V :=
  (1 / 4 : ℝ) • (LinearMap.id + ε • S + η • R + (ε * η) • (S ∘ₗ R))

theorem chan_apply (S R : V →ₗ[ℝ] V) (ε η : ℝ) (f : V) :
    chan S R ε η f = (1 / 4 : ℝ) • (f + ε • S f + η • R f + (ε * η) • S (R f)) := rfl

/-- **The four channels add up to the whole.** -/
theorem chan_sum (S R : V →ₗ[ℝ] V) (f : V) :
    chan S R 1 1 f + chan S R 1 (-1) f + chan S R (-1) 1 f + chan S R (-1) (-1) f = f := by
  simp only [chan_apply]
  module

/-- **The first operation multiplies the `(ε, η)` channel by `ε`.** -/
theorem chan_first (S R : V →ₗ[ℝ] V) (hS : ∀ x, S (S x) = x) (ε η : ℝ) (hε : ε * ε = 1)
    (f : V) : S (chan S R ε η f) = ε • chan S R ε η f := by
  simp only [chan_apply, map_smul, map_add, hS]
  rcases mul_self_eq_one_iff.mp hε with rfl | rfl <;> module

/-- **The second operation multiplies the `(ε, η)` channel by `η`.** -/
theorem chan_second (S R : V →ₗ[ℝ] V) (hR : ∀ x, R (R x) = x) (hSR : ∀ x, S (R x) = R (S x))
    (ε η : ℝ) (hη : η * η = 1) (f : V) : R (chan S R ε η f) = η • chan S R ε η f := by
  have h1 : R (S f) = S (R f) := (hSR f).symm
  have h2 : R (S (R f)) = S f := by rw [← hSR, hR]
  simp only [chan_apply, map_smul, map_add, hR, h1, h2]
  rcases mul_self_eq_one_iff.mp hη with rfl | rfl <;> module

/-- What a channel does to something the two operations multiply by `ε'` and `η'`. -/
theorem chan_of_eigen (S R : V →ₗ[ℝ] V) (ε η ε' η' : ℝ) (f : V) (hSf : S f = ε' • f)
    (hRf : R f = η' • f) : chan S R ε η f = ((1 + ε * ε') * (1 + η * η') / 4) • f := by
  rw [chan_apply, hRf, map_smul, hSf]
  module

/-- A channel keeps what is already in it. -/
theorem chan_self (S R : V →ₗ[ℝ] V) (ε η : ℝ) (hε : ε * ε = 1) (hη : η * η = 1) (f : V)
    (hSf : S f = ε • f) (hRf : R f = η • f) : chan S R ε η f = f := by
  rw [chan_of_eigen S R ε η ε η f hSf hRf, hε, hη]
  norm_num

/-- A channel removes what is in a different channel. -/
theorem chan_other (S R : V →ₗ[ℝ] V) (ε η ε' η' : ℝ) (f : V) (hSf : S f = ε' • f)
    (hRf : R f = η' • f) (h : ε * ε' = -1 ∨ η * η' = -1) : chan S R ε η f = 0 := by
  rw [chan_of_eigen S R ε η ε' η' f hSf hRf]
  rcases h with h | h <;> rw [h] <;> norm_num

/-- **Taking a channel twice is taking it once.** -/
theorem chan_chan (S R : V →ₗ[ℝ] V) (hS : ∀ x, S (S x) = x) (hR : ∀ x, R (R x) = x)
    (hSR : ∀ x, S (R x) = R (S x)) (ε η : ℝ) (hε : ε * ε = 1) (hη : η * η = 1) (f : V) :
    chan S R ε η (chan S R ε η f) = chan S R ε η f :=
  chan_self S R ε η hε hη _ (chan_first S R hS ε η hε f) (chan_second S R hR hSR ε η hη f)

/-- **Two different channels have nothing in common.** -/
theorem chan_chan_other (S R : V →ₗ[ℝ] V) (hS : ∀ x, S (S x) = x) (hR : ∀ x, R (R x) = x)
    (hSR : ∀ x, S (R x) = R (S x)) (ε η ε' η' : ℝ) (hε' : ε' * ε' = 1) (hη' : η' * η' = 1)
    (h : ε * ε' = -1 ∨ η * η' = -1) (f : V) : chan S R ε η (chan S R ε' η' f) = 0 :=
  chan_other S R ε η ε' η' _ (chan_first S R hS ε' η' hε' f) (chan_second S R hR hSR ε' η' hη' f) h

/-- **The split into four channels is the only one.** If `f` is a sum of four parts, one of each
kind, the parts are the four channels of `f`. -/
theorem chan_unique (S R : V →ₗ[ℝ] V) (a b c d : V) (haS : S a = a) (haR : R a = a)
    (hbS : S b = b) (hbR : R b = -b) (hcS : S c = -c) (hcR : R c = c) (hdS : S d = -d)
    (hdR : R d = -d) :
    chan S R 1 1 (a + b + c + d) = a ∧ chan S R 1 (-1) (a + b + c + d) = b ∧
      chan S R (-1) 1 (a + b + c + d) = c ∧ chan S R (-1) (-1) (a + b + c + d) = d := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    simp only [chan_apply, map_add, map_neg, haS, haR, hbS, hbR, hcS, hcR, hdS, hdR] <;> module

/-- **A linear rule that commutes with both operations does not mix channels.** -/
theorem chan_commute (S R T : V →ₗ[ℝ] V) (hTS : ∀ x, T (S x) = S (T x))
    (hTR : ∀ x, T (R x) = R (T x)) (ε η : ℝ) (f : V) :
    T (chan S R ε η f) = chan S R ε η (T f) := by
  simp only [chan_apply, map_smul, map_add, hTS, hTR]

/-- The same after any number of steps of the rule. -/
theorem chan_iterate (S R T : V →ₗ[ℝ] V) (hTS : ∀ x, T (S x) = S (T x))
    (hTR : ∀ x, T (R x) = R (T x)) (ε η : ℝ) (n : ℕ) (f : V) :
    T^[n] (chan S R ε η f) = chan S R ε η (T^[n] f) := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, chan_commute S R T hTS hTR, ih]

/-- **A rule that need not be linear.** If it commutes with an operation, a state the operation
keeps is still kept after any number of steps. -/
theorem kept_stays {X : Type*} (g Φ : X → X) (h : ∀ x, Φ (g x) = g (Φ x)) (x : X)
    (hx : g x = x) (T : ℕ) : g (Φ^[T] x) = Φ^[T] x := by
  rw [← GapSelection.iterate_comm g Φ h T x, hx]

/-! ### The response: exact sign rules, at every size -/

/-- **Sign rules.** The response `F` is unchanged by both operations and the base is kept by
both. `a` is reversed by the second only, `b` by the first only, `c` by both. Then the response
is unchanged when the signs of any two of the three are reversed together. -/
theorem channel_signs (F : V → ℝ) (S R : V →ₗ[ℝ] V) (hFS : ∀ x, F (S x) = F x)
    (hFR : ∀ x, F (R x) = F x) (x₀ a b c : V) (hxS : S x₀ = x₀) (hxR : R x₀ = x₀)
    (haS : S a = a) (haR : R a = -a) (hbS : S b = -b) (hbR : R b = b) (hcS : S c = -c)
    (hcR : R c = -c) (s t u : ℝ) :
    F (x₀ + s • a + t • b + u • c) = F (x₀ + s • a + (-t) • b + (-u) • c) ∧
      F (x₀ + s • a + t • b + u • c) = F (x₀ + (-s) • a + t • b + (-u) • c) ∧
      F (x₀ + s • a + t • b + u • c) = F (x₀ + (-s) • a + (-t) • b + u • c) := by
  have h1 : ∀ s t u : ℝ,
      F (x₀ + s • a + t • b + u • c) = F (x₀ + s • a + (-t) • b + (-u) • c) := by
    intro s t u
    rw [← hFS (x₀ + s • a + t • b + u • c)]
    congr 1
    simp only [map_add, map_smul, hxS, haS, hbS, hcS, smul_neg, neg_smul]
  have h2 : ∀ s t u : ℝ,
      F (x₀ + s • a + t • b + u • c) = F (x₀ + (-s) • a + t • b + (-u) • c) := by
    intro s t u
    rw [← hFR (x₀ + s • a + t • b + u • c)]
    congr 1
    simp only [map_add, map_smul, hxR, haR, hbR, hcR, smul_neg, neg_smul]
  refine ⟨h1 s t u, h2 s t u, ?_⟩
  rw [h1 s t u, h2 s (-t) (-u), neg_neg]

/-- **Two reversed channels alone.** `σ₁` keeps `a` and reverses `b`; `σ₂` keeps `b` and reverses
`a`; the response is unchanged by both and the base is kept by both. Then any derivative that takes
`a` an odd number of times or `b` an odd number of times is zero. (Stated with Mathlib's
derivative, which is zero where no derivative exists.) -/
theorem pair_orders (F : V → ℝ) (σ₁ σ₂ : V →ₗ[ℝ] V) (hF₁ : ∀ x, F (σ₁ x) = F x)
    (hF₂ : ∀ x, F (σ₂ x) = F x) (x₀ a b : V) (hx₁ : σ₁ x₀ = x₀) (hx₂ : σ₂ x₀ = x₀)
    (ha₁ : σ₁ a = a) (hb₁ : σ₁ b = -b) (ha₂ : σ₂ a = -a) (hb₂ : σ₂ b = b) (j k : ℕ)
    (h : Odd j ∨ Odd k) :
    iteratedDeriv j
      (fun s : ℝ => iteratedDeriv k (fun t : ℝ => F (x₀ + s • a + t • b)) 0) 0 = 0 := by
  rcases h with hj | hk
  · set g : ℝ → ℝ := fun s => iteratedDeriv k (fun t : ℝ => F (x₀ + s • a + t • b)) 0 with hg
    have hev : (fun s : ℝ => g (-s)) = g := by
      funext s
      show iteratedDeriv k (fun t : ℝ => F (x₀ + (-s) • a + t • b)) 0 =
        iteratedDeriv k (fun t : ℝ => F (x₀ + s • a + t • b)) 0
      congr 1
      funext t
      have h0 := GapSelection.mirror_law F σ₂ hF₂ x₀ b a hx₂ hb₂ ha₂ t s
      rw [add_right_comm x₀ (t • b) (s • a), add_right_comm x₀ (t • b) ((-s) • a)] at h0
      exact h0.symm
    have h1 := iteratedDeriv_comp_neg j g (0 : ℝ)
    rw [hev, neg_zero, hj.neg_one_pow, neg_one_smul] at h1
    linarith
  · exact GapSelection.mixed_vanish F σ₁ hF₁ x₀ a b hx₁ ha₁ hb₁ j k hk

/-- The count rule in numbers: with `a`, `b`, `c` disturbances of the three reversed kinds, the
two sign products are both `+1` exactly when `a`, `b`, `c` are all even or all odd. -/
theorem counts_rule (a b c : ℕ) :
    (Even (b + c) ∧ Even (a + c)) ↔ (a % 2 = b % 2 ∧ b % 2 = c % 2) := by
  rw [Nat.even_iff, Nat.even_iff]
  omega

end Algebra

/-! ### The same at order `k`, for smooth responses -/

section Smooth

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Selection rule at order `k` for the two operations together.** The response is unchanged by
both and the base is kept by both. Each of `k` disturbances is multiplied by `cs i` by the first
operation and by `cr i` by the second. Unless the `cs i` multiply to one and the `cr i` multiply
to one, the `k`-th order response to those disturbances is zero. -/
theorem four_selection (F : E → ℝ) (S R : E →L[ℝ] E) (hFS : ∀ x, F (S x) = F x)
    (hFR : ∀ x, F (R x) = F x) (x₀ : E) (hxS : S x₀ = x₀) (hxR : R x₀ = x₀) (k : ℕ)
    (hc : ContDiff ℝ k F) (v : Fin k → E) (cs cr : Fin k → ℝ) (hvS : ∀ i, S (v i) = cs i • v i)
    (hvR : ∀ i, R (v i) = cr i • v i) (h : ∏ i, cs i ≠ 1 ∨ ∏ i, cr i ≠ 1) :
    iteratedFDeriv ℝ k F x₀ v = 0 := by
  rcases h with h | h
  · exact GapSelection.higher_order_selection F S hFS x₀ hxS k hc v cs hvS h
  · exact GapSelection.higher_order_selection F R hFR x₀ hxR k hc v cr hvR h

/-- **The rule for the future gap.** Dynamics that commute with both operations, a gap rule blind
to both, both `k` times continuously differentiable, a base kept by both: the `k`-th order
response of the gap `T` steps on obeys `four_selection`. -/
theorem futureGap_four_selection (S R : E →L[ℝ] E) (Φ : E → E) (G : E → ℝ)
    (hΦS : ∀ x, Φ (S x) = S (Φ x)) (hΦR : ∀ x, Φ (R x) = R (Φ x)) (hGS : ∀ x, G (S x) = G x)
    (hGR : ∀ x, G (R x) = G x) (T k : ℕ) (hΦc : ContDiff ℝ k Φ) (hGc : ContDiff ℝ k G) (x₀ : E)
    (hxS : S x₀ = x₀) (hxR : R x₀ = x₀) (v : Fin k → E) (cs cr : Fin k → ℝ)
    (hvS : ∀ i, S (v i) = cs i • v i) (hvR : ∀ i, R (v i) = cr i • v i)
    (h : ∏ i, cs i ≠ 1 ∨ ∏ i, cr i ≠ 1) :
    iteratedFDeriv ℝ k (GapSelection.futureGap Φ G T) x₀ v = 0 :=
  four_selection (GapSelection.futureGap Φ G T) S R
    (fun x => GapSelection.futureGap_blind (fun y => S y) Φ G hΦS hGS T x)
    (fun x => GapSelection.futureGap_blind (fun y => R y) Φ G hΦR hGR T x) x₀ hxS hxR k
    (hGc.comp (GapSelection.contDiff_iterate Φ k hΦc T)) v cs cr hvS hvR h

end Smooth

/-! ### Small examples: the rules are sharp, and what a broken symmetry lets through -/

section Examples

/-- Three numbers, one for each reversed kind. The first operation reverses the second and third. -/
def S3 : ℝ × ℝ × ℝ →ₗ[ℝ] ℝ × ℝ × ℝ where
  toFun x := (x.1, -x.2.1, -x.2.2)
  map_add' x y := by ext <;> simp <;> ring
  map_smul' a x := by ext <;> simp

/-- The second operation reverses the first and third. -/
def R3 : ℝ × ℝ × ℝ →ₗ[ℝ] ℝ × ℝ × ℝ where
  toFun x := (-x.1, x.2.1, -x.2.2)
  map_add' x y := by ext <;> simp <;> ring
  map_smul' a x := by ext <;> simp

theorem S3_S3 (x : ℝ × ℝ × ℝ) : S3 (S3 x) = x := by
  obtain ⟨a, b, c⟩ := x; simp [S3]

theorem R3_R3 (x : ℝ × ℝ × ℝ) : R3 (R3 x) = x := by
  obtain ⟨a, b, c⟩ := x; simp [R3]

theorem S3_R3 (x : ℝ × ℝ × ℝ) : S3 (R3 x) = R3 (S3 x) := by
  obtain ⟨a, b, c⟩ := x; simp [S3, R3]

/-- **The three reversed kinds do show together at third order.** The response `a b c` is
unchanged by both operations, and its value on `s`, `t`, `u` of the three kinds is `s t u`. -/
theorem triple_shows :
    (∀ x, (fun y : ℝ × ℝ × ℝ => y.1 * y.2.1 * y.2.2) (S3 x) = x.1 * x.2.1 * x.2.2) ∧
      (∀ x, (fun y : ℝ × ℝ × ℝ => y.1 * y.2.1 * y.2.2) (R3 x) = x.1 * x.2.1 * x.2.2) ∧
      ∀ s t u : ℝ, (fun y : ℝ × ℝ × ℝ => y.1 * y.2.1 * y.2.2)
        (s • ((1 : ℝ), (0 : ℝ), (0 : ℝ)) + t • ((0 : ℝ), (1 : ℝ), (0 : ℝ)) +
          u • ((0 : ℝ), (0 : ℝ), (1 : ℝ))) = s * t * u := by
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨a, b, c⟩; simp [S3]
  · rintro ⟨a, b, c⟩; simp [R3]
  · intro s t u; simp

/-- **Two reversed kinds make the third under a rule that is not linear.** The step
`(a, b, c) ↦ (a, b, c + a b)` commutes with both operations, and from `(1, 1, 0)` it reaches
`(1, 1, 1)`. -/
theorem two_make_third :
    (∀ x : ℝ × ℝ × ℝ, (fun y : ℝ × ℝ × ℝ => (y.1, y.2.1, y.2.2 + y.1 * y.2.1)) (S3 x) =
        S3 ((fun y : ℝ × ℝ × ℝ => (y.1, y.2.1, y.2.2 + y.1 * y.2.1)) x)) ∧
      (∀ x : ℝ × ℝ × ℝ, (fun y : ℝ × ℝ × ℝ => (y.1, y.2.1, y.2.2 + y.1 * y.2.1)) (R3 x) =
        R3 ((fun y : ℝ × ℝ × ℝ => (y.1, y.2.1, y.2.2 + y.1 * y.2.1)) x)) ∧
      (fun y : ℝ × ℝ × ℝ => (y.1, y.2.1, y.2.2 + y.1 * y.2.1)) ((1 : ℝ), (1 : ℝ), (0 : ℝ)) =
        ((1 : ℝ), (1 : ℝ), (1 : ℝ)) := by
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨a, b, c⟩; simp [S3]; ring
  · rintro ⟨a, b, c⟩; simp [R3]; ring
  · simp

/-- **Break the first operation, keep the second.** The response `b` is unchanged by the second
operation only, and it shows the kind reversed by the first alone at first order. -/
theorem first_broken_shows :
    (∀ x : ℝ × ℝ × ℝ, (R3 x).2.1 = x.2.1) ∧
      ∀ t : ℝ, (t • ((0 : ℝ), (1 : ℝ), (0 : ℝ))).2.1 = t := by
  refine ⟨?_, ?_⟩
  · rintro ⟨a, b, c⟩; simp [R3]
  · intro t; simp

/-- **Break the second operation, keep the first.** The response `a` is unchanged by the first
operation only, and it shows the kind reversed by the second alone at first order. -/
theorem second_broken_shows :
    (∀ x : ℝ × ℝ × ℝ, (S3 x).1 = x.1) ∧ ∀ s : ℝ, (s • ((1 : ℝ), (0 : ℝ), (0 : ℝ))).1 = s := by
  refine ⟨?_, ?_⟩
  · rintro ⟨a, b, c⟩; simp [S3]
  · intro s; simp

/-- **Break both, keep the two together.** The response `c` is reversed by each operation alone
and unchanged by the two together: it shows the kind reversed by both at first order, and its
average over either operation alone is zero. -/
theorem joint_only :
    (∀ x : ℝ × ℝ × ℝ, (S3 x).2.2 = -x.2.2) ∧ (∀ x : ℝ × ℝ × ℝ, (R3 x).2.2 = -x.2.2) ∧
      (∀ x : ℝ × ℝ × ℝ, (S3 (R3 x)).2.2 = x.2.2) ∧
      ∀ u : ℝ, (u • ((0 : ℝ), (0 : ℝ), (1 : ℝ))).2.2 = u := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro ⟨a, b, c⟩; simp [S3]
  · rintro ⟨a, b, c⟩; simp [R3]
  · rintro ⟨a, b, c⟩; simp [S3, R3]
  · intro u; simp

end Examples

/-! ## Part B. The mirror on places, with the half-turn -/

section Places

/-- The places the mirror acts on: off the centre line and below the level of the apex, within
radius one and at height at least zero. This is the solid cone without its centre line, together
with the part outside it where both reference arms land, without the plane level with the apex. -/
def dom : Set Point := {p | 0 < ‖p.1‖ ∧ ‖p.1‖ ≤ 1 ∧ 0 ≤ p.2 ∧ p.2 < 1}

open Classical in
/-- The mirror on places: `ConeMirror.mirrorPt` where it acts, and nothing elsewhere. In
radius, depth and direction it is `(r, D, direction) ↦ (D, r, direction)`. -/
def mirrorMap (p : Point) : Point := if p ∈ dom then ConeMirror.mirrorPt p else p

theorem mirrorPt_eq (p : Point) :
    ConeMirror.mirrorPt p = (((1 - p.2) / ‖p.1‖) • p.1, 1 - ‖p.1‖) := rfl

theorem mirrorMap_of_mem {p : Point} (hp : p ∈ dom) : mirrorMap p = ConeMirror.mirrorPt p := by
  simp [mirrorMap, hp]

theorem mirrorMap_of_not_mem {p : Point} (hp : p ∉ dom) : mirrorMap p = p := by
  simp [mirrorMap, hp]

/-- The mirrored place is as far from the centre line as the place is below the apex. -/
theorem norm_mirrorPt {p : Point} (hp : p ∈ dom) : ‖(ConeMirror.mirrorPt p).1‖ = 1 - p.2 := by
  obtain ⟨hr, -, -, hh⟩ := hp
  have hD : 0 < 1 - p.2 := by linarith
  show ‖((1 - p.2) / ‖p.1‖) • p.1‖ = 1 - p.2
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos hD hr), div_mul_cancel₀ _ hr.ne']

/-- The mirrored place is as far below the apex as the place is from the centre line. -/
theorem height_mirrorPt (p : Point) : (ConeMirror.mirrorPt p).2 = 1 - ‖p.1‖ := rfl

theorem mirrorPt_mem_dom {p : Point} (hp : p ∈ dom) : ConeMirror.mirrorPt p ∈ dom := by
  have hn := norm_mirrorPt hp
  obtain ⟨hr, hr1, h0, hh⟩ := hp
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hn]; linarith
  · rw [hn]; linarith
  · rw [height_mirrorPt]; linarith
  · rw [height_mirrorPt]; linarith

theorem mirrorMap_mem_dom_iff (p : Point) : mirrorMap p ∈ dom ↔ p ∈ dom := by
  by_cases hp : p ∈ dom
  · rw [mirrorMap_of_mem hp]; exact ⟨fun _ => hp, fun _ => mirrorPt_mem_dom hp⟩
  · rw [mirrorMap_of_not_mem hp]

/-- **Two mirrors give the place back.** -/
theorem mirrorMap_mirrorMap (p : Point) : mirrorMap (mirrorMap p) = p := by
  by_cases hp : p ∈ dom
  · rw [mirrorMap_of_mem hp, mirrorMap_of_mem (mirrorPt_mem_dom hp)]
    exact ConeMirror.mirrorPt_mirrorPt hp.1 hp.2.2.2
  · rw [mirrorMap_of_not_mem hp, mirrorMap_of_not_mem hp]

theorem flip_mem_dom (p : Point) : Polarity.flip p ∈ dom ↔ p ∈ dom := by
  simp only [dom, Polarity.flip, Set.mem_ofPred_eq, norm_neg]

theorem mirrorPt_flip (p : Point) :
    ConeMirror.mirrorPt (Polarity.flip p) = Polarity.flip (ConeMirror.mirrorPt p) := by
  simp only [mirrorPt_eq, Polarity.flip, norm_neg, smul_neg]

/-- **The mirror and the half-turn commute.** -/
theorem mirrorMap_flip (p : Point) :
    mirrorMap (Polarity.flip p) = Polarity.flip (mirrorMap p) := by
  by_cases hp : p ∈ dom
  · rw [mirrorMap_of_mem hp, mirrorMap_of_mem ((flip_mem_dom p).2 hp), mirrorPt_flip]
  · rw [mirrorMap_of_not_mem hp, mirrorMap_of_not_mem (fun h => hp ((flip_mem_dom p).1 h))]

/-- In radius and depth the mirror on places is `ConeMirror.mirror`, the swap. -/
theorem rd_mirrorMap {p : Point} (hp : p ∈ dom) :
    ConeMirror.rd (mirrorMap p) = ConeMirror.mirror (ConeMirror.rd p) := by
  rw [mirrorMap_of_mem hp]
  simp only [ConeMirror.rd, ConeMirror.mirror, Prod.swap_prod_mk, norm_mirrorPt hp,
    height_mirrorPt, Prod.mk.injEq]
  exact ⟨trivial, by ring⟩

/-- **What the mirror keeps in place is exactly the slanted surface.** -/
theorem mirrorMap_eq_self_iff {p : Point} (hp : p ∈ dom) :
    mirrorMap p = p ↔ ‖p.1‖ = 1 - p.2 := by
  rw [mirrorMap_of_mem hp]
  constructor
  · intro h
    have h2 := congrArg Prod.snd h
    rw [height_mirrorPt] at h2
    linarith
  · intro h
    have hr := hp.1
    refine Prod.ext ?_ ?_
    · show ((1 - p.2) / ‖p.1‖) • p.1 = p.1
      rw [← h, div_self hr.ne', one_smul]
    · show 1 - ‖p.1‖ = p.2
      linarith

/-- The mirrored place is in the solid cone exactly when the place is on or outside the slanted
surface. -/
theorem mirrorMap_mem_cone_iff {p : Point} (hp : p ∈ dom) :
    mirrorMap p ∈ cone ↔ 1 - p.2 ≤ ‖p.1‖ := by
  rw [mirrorMap_of_mem hp]
  have hn := norm_mirrorPt hp
  obtain ⟨hr, hr1, h0, hh⟩ := hp
  simp only [cone, Set.mem_ofPred_eq, hn, height_mirrorPt]
  constructor
  · rintro ⟨-, -, h⟩; linarith
  · intro h; exact ⟨by linarith, by linarith, by linarith⟩

/-- A place of the solid cone is mirrored to a place on or outside the slanted surface. -/
theorem mirrorMap_of_cone {p : Point} (hp : p ∈ dom) (hc : p ∈ cone) :
    1 - (mirrorMap p).2 ≤ ‖(mirrorMap p).1‖ := by
  rw [mirrorMap_of_mem hp, norm_mirrorPt hp, height_mirrorPt]
  have := hc.2.2
  linarith

/-- Where the mirror acts the half-turn moves every place. -/
theorem flip_ne {p : Point} (hp : p ∈ dom) : Polarity.flip p ≠ p := by
  intro h
  have h0 := (Polarity.flip_eq_self_iff p).1 h
  have := hp.1
  rw [h0, norm_zero] at this
  exact lt_irrefl _ this

/-- Where the mirror acts the mirror and half-turn together move every place. -/
theorem mirror_flip_ne {p : Point} (hp : p ∈ dom) : mirrorMap (Polarity.flip p) ≠ p := by
  intro h
  rw [mirrorMap_flip, mirrorMap_of_mem hp] at h
  have h1 : -(((1 - p.2) / ‖p.1‖) • p.1) = p.1 := congrArg Prod.fst h
  have hk : 0 < (1 - p.2) / ‖p.1‖ := div_pos (by linarith [hp.2.2.2]) hp.1
  have h2 : (1 + (1 - p.2) / ‖p.1‖) • p.1 = 0 := by
    rw [add_smul, one_smul]
    nth_rewrite 1 [← h1]
    exact neg_add_cancel _
  rcases smul_eq_zero.1 h2 with h3 | h3
  · linarith
  · have := hp.1
    rw [h3, norm_zero] at this
    exact lt_irrefl _ this

/-! ### The two radii without their order -/

/-- **Sum and product give the two numbers but not their order.** -/
theorem unordered_pair (r D r' D' : ℝ) :
    (r' + D' = r + D ∧ r' * D' = r * D) ↔ (r' = r ∧ D' = D) ∨ (r' = D ∧ D' = r) := by
  constructor
  · rintro ⟨h1, h2⟩
    have h3 : (r' - r) * (r' - D) = 0 := by linear_combination r' * h1 - h2
    rcases mul_eq_zero.1 h3 with h | h
    · left; exact ⟨by linarith, by linarith⟩
    · right; exact ⟨by linarith, by linarith⟩
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact ⟨rfl, rfl⟩
    · exact ⟨add_comm _ _, mul_comm _ _⟩

/-- Radius plus depth. -/
def sumOf (p : Point) : ℝ := ‖p.1‖ + (1 - p.2)

/-- Radius times depth. -/
def prodOf (p : Point) : ℝ := ‖p.1‖ * (1 - p.2)

/-- Radius minus depth: how far a place is through the slanted surface, positive outside the
cone. A coordinate of a place, the direction along which moments through the surface are taken. -/
def dep (p : Point) : ℝ := ‖p.1‖ - (1 - p.2)

/-- The direction of a place round the centre line, as a unit vector. -/
def dirOf (p : Point) : EuclideanSpace ℝ (Fin 2) := ‖p.1‖⁻¹ • p.1

/-- **What sum and product leave out is radius minus depth up to its sign.** -/
theorem disc_dep (p : Point) : sumOf p ^ 2 - 4 * prodOf p = dep p ^ 2 := by
  unfold sumOf prodOf dep; ring

theorem sumOf_mirror {p : Point} (hp : p ∈ dom) : sumOf (mirrorMap p) = sumOf p := by
  rw [mirrorMap_of_mem hp]; unfold sumOf; rw [norm_mirrorPt hp, height_mirrorPt]; ring

theorem prodOf_mirror {p : Point} (hp : p ∈ dom) : prodOf (mirrorMap p) = prodOf p := by
  rw [mirrorMap_of_mem hp]; unfold prodOf; rw [norm_mirrorPt hp, height_mirrorPt]; ring

/-- **The mirror reverses radius minus depth.** -/
theorem dep_mirror {p : Point} (hp : p ∈ dom) : dep (mirrorMap p) = -dep p := by
  rw [mirrorMap_of_mem hp]; unfold dep; rw [norm_mirrorPt hp, height_mirrorPt]; ring

/-- The mirror keeps the direction round the centre line. -/
theorem dirOf_mirror {p : Point} (hp : p ∈ dom) : dirOf (mirrorMap p) = dirOf p := by
  rw [mirrorMap_of_mem hp]
  unfold dirOf
  rw [norm_mirrorPt hp]
  show (1 - p.2)⁻¹ • (((1 - p.2) / ‖p.1‖) • p.1) = ‖p.1‖⁻¹ • p.1
  have hD : (1 - p.2) ≠ 0 := by linarith [hp.2.2.2]
  have hr : ‖p.1‖ ≠ 0 := hp.1.ne'
  rw [smul_smul]
  congr 1
  field_simp

theorem sumOf_flip (p : Point) : sumOf (Polarity.flip p) = sumOf p := by
  simp [sumOf, Polarity.flip]

theorem prodOf_flip (p : Point) : prodOf (Polarity.flip p) = prodOf p := by
  simp [prodOf, Polarity.flip]

/-- The half-turn keeps radius minus depth. -/
theorem dep_flip (p : Point) : dep (Polarity.flip p) = dep p := by
  simp [dep, Polarity.flip]

/-- The half-turn reverses the direction. -/
theorem dirOf_flip (p : Point) : dirOf (Polarity.flip p) = -dirOf p := by
  simp [dirOf, Polarity.flip]

/-- **One hidden distinction.** Two places where the mirror acts, with the same radius plus
depth, the same radius times depth and the same direction, are the same place or mirror images,
and in the second case their values of radius minus depth are opposite. -/
theorem hidden_side {p q : Point} (hp : p ∈ dom) (hq : q ∈ dom) (hs : sumOf q = sumOf p)
    (hpr : prodOf q = prodOf p) (hd : dirOf q = dirOf p) :
    q = p ∨ (q = mirrorMap p ∧ dep q = -dep p) := by
  have hq1 : q.1 = ‖q.1‖ • dirOf q := by
    unfold dirOf; rw [smul_smul, mul_inv_cancel₀ hq.1.ne', one_smul]
  have hp1 : ‖p.1‖ • dirOf p = p.1 := by
    unfold dirOf; rw [smul_smul, mul_inv_cancel₀ hp.1.ne', one_smul]
  rcases (unordered_pair ‖p.1‖ (1 - p.2) ‖q.1‖ (1 - q.2)).1 ⟨hs, hpr⟩ with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · left
    refine Prod.ext ?_ (by linarith)
    calc q.1 = ‖q.1‖ • dirOf q := hq1
      _ = ‖p.1‖ • dirOf p := by rw [hd, h1]
      _ = p.1 := hp1
  · right
    refine ⟨?_, ?_⟩
    · rw [mirrorMap_of_mem hp]
      refine Prod.ext ?_ ?_
      · show q.1 = ((1 - p.2) / ‖p.1‖) • p.1
        calc q.1 = ‖q.1‖ • dirOf q := hq1
          _ = (1 - p.2) • dirOf p := by rw [hd, h1]
          _ = ((1 - p.2) / ‖p.1‖) • p.1 := by
            unfold dirOf; rw [smul_smul, div_eq_mul_inv]
      · show q.2 = 1 - ‖p.1‖
        linarith
    · unfold dep; linarith

/-! ### Fields -/

/-- The mirror of a field, with a weight: weigh, then read the field at the mirrored place. -/
def mirrorField (w : Point → ℝ) : (Point → ℝ) →ₗ[ℝ] (Point → ℝ) where
  toFun c := fun p => w p * c (mirrorMap p)
  map_add' c d := by funext p; simp only [Pi.add_apply]; ring
  map_smul' a c := by
    funext p; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring

theorem mirrorField_apply (w c : Point → ℝ) (p : Point) :
    mirrorField w c p = w p * c (mirrorMap p) := rfl

theorem mirrorField_mirrorField (w : Point → ℝ) (hw : ∀ p, w p * w (mirrorMap p) = 1)
    (c : Point → ℝ) : mirrorField w (mirrorField w c) = c := by
  funext p
  simp only [mirrorField_apply, mirrorMap_mirrorMap]
  rw [← mul_assoc, hw, one_mul]

theorem mirrorField_fieldFlip (w : Point → ℝ) (hw : ∀ p, w (Polarity.flip p) = w p)
    (c : Point → ℝ) :
    mirrorField w (GapSelection.fieldFlip c) = GapSelection.fieldFlip (mirrorField w c) := by
  funext p
  show w p * c (Polarity.flip (mirrorMap p)) =
    w (Polarity.flip p) * c (mirrorMap (Polarity.flip p))
  rw [hw, mirrorMap_flip]

open Classical in
/-- Depth over radius where the mirror acts, one elsewhere. Part C shows it is the factor by
which the mirror stretches volume. -/
def stretch (p : Point) : ℝ := if p ∈ dom then (1 - p.2) / ‖p.1‖ else 1

theorem stretch_of_mem {p : Point} (hp : p ∈ dom) : stretch p = (1 - p.2) / ‖p.1‖ := by
  simp [stretch, hp]

theorem stretch_of_not_mem {p : Point} (hp : p ∉ dom) : stretch p = 1 := by
  simp [stretch, hp]

theorem stretch_pos (p : Point) : 0 < stretch p := by
  by_cases hp : p ∈ dom
  · rw [stretch_of_mem hp]; exact div_pos (by linarith [hp.2.2.2]) hp.1
  · rw [stretch_of_not_mem hp]; exact one_pos

theorem stretch_mirror (p : Point) : stretch p * stretch (mirrorMap p) = 1 := by
  by_cases hp : p ∈ dom
  · have hp' := mirrorPt_mem_dom hp
    rw [mirrorMap_of_mem hp, stretch_of_mem hp, stretch_of_mem hp', norm_mirrorPt hp,
      height_mirrorPt]
    have hr : ‖p.1‖ ≠ 0 := hp.1.ne'
    have hD : (1 - p.2) ≠ 0 := by linarith [hp.2.2.2]
    field_simp
    ring
  · rw [mirrorMap_of_not_mem hp, stretch_of_not_mem hp, one_mul]

theorem stretch_flip (p : Point) : stretch (Polarity.flip p) = stretch p := by
  by_cases hp : p ∈ dom
  · rw [stretch_of_mem hp, stretch_of_mem ((flip_mem_dom p).2 hp)]
    simp [Polarity.flip]
  · rw [stretch_of_not_mem hp, stretch_of_not_mem (fun h => hp ((flip_mem_dom p).1 h))]

theorem stretch_surface {p : Point} (hp : p ∈ dom) (hs : ‖p.1‖ = 1 - p.2) : stretch p = 1 := by
  rw [stretch_of_mem hp, ← hs, div_self hp.1.ne']

/-- The mirror of a field with the stretch to the power `s`: `s = 0` reads the field at the
mirrored place, `s = 1` is the mirror of a density (Part C), `s = 1/2` keeps sizes (Part C). -/
def mirrorPow (s : ℝ) : (Point → ℝ) →ₗ[ℝ] (Point → ℝ) := mirrorField (fun p => stretch p ^ s)

theorem mirrorPow_apply (s : ℝ) (c : Point → ℝ) (p : Point) :
    mirrorPow s c p = stretch p ^ s * c (mirrorMap p) := rfl

theorem mirrorPow_zero_apply (c : Point → ℝ) (p : Point) : mirrorPow 0 c p = c (mirrorMap p) := by
  rw [mirrorPow_apply, Real.rpow_zero, one_mul]

theorem mirrorPow_one_apply (c : Point → ℝ) (p : Point) :
    mirrorPow 1 c p = stretch p * c (mirrorMap p) := by
  rw [mirrorPow_apply, Real.rpow_one]

/-- **Two mirrors of a field give the field back, at every power.** -/
theorem mirrorPow_mirrorPow (s : ℝ) (c : Point → ℝ) : mirrorPow s (mirrorPow s c) = c :=
  mirrorField_mirrorField _ (fun p => by
    rw [← Real.mul_rpow (stretch_pos p).le (stretch_pos _).le, stretch_mirror, Real.one_rpow]) c

/-- **The mirror of a field commutes with its half-turn, at every power.** -/
theorem mirrorPow_fieldFlip (s : ℝ) (c : Point → ℝ) :
    mirrorPow s (GapSelection.fieldFlip c) = GapSelection.fieldFlip (mirrorPow s c) :=
  mirrorField_fieldFlip _ (fun p => by rw [stretch_flip]) c

/-- The powers differ only by a power of the radius: `r ^ s` times the mirror at power `s` is
`r ^ s` times the field, read at the mirrored place. -/
theorem mirrorPow_conj (s : ℝ) (c : Point → ℝ) {p : Point} (hp : p ∈ dom) :
    ‖p.1‖ ^ s * mirrorPow s c p = ‖(mirrorMap p).1‖ ^ s * c (mirrorMap p) := by
  have hr := hp.1
  have hD : 0 < 1 - p.2 := by linarith [hp.2.2.2]
  have h1 : ‖p.1‖ * ((1 - p.2) / ‖p.1‖) = 1 - p.2 := by field_simp
  rw [mirrorPow_apply, stretch_of_mem hp, ← mul_assoc,
    ← Real.mul_rpow hr.le (div_pos hD hr).le, h1, mirrorMap_of_mem hp, norm_mirrorPt hp]

/-- **The four channels of a field on the cone**, at power `s`: sign `ε` under the mirror and
sign `η` under the half-turn. -/
def fieldChan (s ε η : ℝ) : (Point → ℝ) →ₗ[ℝ] (Point → ℝ) :=
  chan (mirrorPow s) GapSelection.fieldFlip ε η

theorem fieldChan_sum (s : ℝ) (c : Point → ℝ) :
    fieldChan s 1 1 c + fieldChan s 1 (-1) c + fieldChan s (-1) 1 c + fieldChan s (-1) (-1) c
      = c :=
  chan_sum _ _ c

theorem fieldChan_mirror (s ε η : ℝ) (hε : ε * ε = 1) (c : Point → ℝ) :
    mirrorPow s (fieldChan s ε η c) = ε • fieldChan s ε η c :=
  chan_first _ _ (mirrorPow_mirrorPow s) ε η hε c

theorem fieldChan_turn (s ε η : ℝ) (hη : η * η = 1) (c : Point → ℝ) :
    GapSelection.fieldFlip (fieldChan s ε η c) = η • fieldChan s ε η c :=
  chan_second _ _ GapSelection.fieldFlip_fieldFlip (mirrorPow_fieldFlip s) ε η hη c

theorem fieldChan_idem (s ε η : ℝ) (hε : ε * ε = 1) (hη : η * η = 1) (c : Point → ℝ) :
    fieldChan s ε η (fieldChan s ε η c) = fieldChan s ε η c :=
  chan_chan _ _ (mirrorPow_mirrorPow s) GapSelection.fieldFlip_fieldFlip (mirrorPow_fieldFlip s)
    ε η hε hη c

theorem fieldChan_other (s ε η ε' η' : ℝ) (hε' : ε' * ε' = 1) (hη' : η' * η' = 1)
    (h : ε * ε' = -1 ∨ η * η' = -1) (c : Point → ℝ) :
    fieldChan s ε η (fieldChan s ε' η' c) = 0 :=
  chan_chan_other _ _ (mirrorPow_mirrorPow s) GapSelection.fieldFlip_fieldFlip
    (mirrorPow_fieldFlip s) ε η ε' η' hε' hη' h c

/-! ### At the slanted surface -/

/-- **A field the mirror reverses is zero on the slanted surface.** -/
theorem reversed_zero_on_surface (s : ℝ) (c : Point → ℝ) (hc : mirrorPow s c = -c) {p : Point}
    (hp : p ∈ dom) (hs : ‖p.1‖ = 1 - p.2) : c p = 0 := by
  have h := congrFun hc p
  rw [mirrorPow_apply, (mirrorMap_eq_self_iff hp).2 hs, stretch_surface hp hs, Real.one_rpow,
    one_mul] at h
  have h' : c p = -c p := h
  linarith

/-- So both channels the mirror reverses are zero on the slanted surface. -/
theorem fieldChan_reversed_surface (s η : ℝ) (c : Point → ℝ) {p : Point} (hp : p ∈ dom)
    (hs : ‖p.1‖ = 1 - p.2) : fieldChan s (-1) η c p = 0 :=
  reversed_zero_on_surface s _
    (by rw [fieldChan_mirror s (-1) η (by norm_num) c, neg_one_smul]) hp hs

/-- The slanted surface, where the mirror acts. -/
def surf : Set Point := {p | p ∈ dom ∧ ‖p.1‖ = 1 - p.2}

/-- **A rule that reads a field only on the slanted surface cannot see what the mirror
reverses.** Adding a field the mirror reverses changes nothing such a rule gives, at any size. -/
theorem surface_rule_blind {Y : Type*} (G : (Point → ℝ) → Y)
    (hG : ∀ c c' : Point → ℝ, (∀ p ∈ surf, c p = c' p) → G c = G c') (s : ℝ)
    (c d : Point → ℝ) (hd : mirrorPow s d = -d) : G (c + d) = G c :=
  hG _ _ (fun p hp => by
    rw [Pi.add_apply, reversed_zero_on_surface s d hd hp.1 hp.2, add_zero])

/-- **The sign rules on fields on the cone.** A response unchanged by the mirror (at power `s`)
and by the half-turn, a base field kept by both, and the three reversed channels of any
disturbance: the response is unchanged when the signs of any two of the three are reversed
together. -/
theorem cone_channel_signs (F : (Point → ℝ) → ℝ) (s : ℝ)
    (hFS : ∀ c, F (mirrorPow s c) = F c) (hFR : ∀ c, F (GapSelection.fieldFlip c) = F c)
    (c₀ δ : Point → ℝ) (h0S : mirrorPow s c₀ = c₀) (h0R : GapSelection.fieldFlip c₀ = c₀)
    (x y z : ℝ) :
    F (c₀ + x • fieldChan s 1 (-1) δ + y • fieldChan s (-1) 1 δ + z • fieldChan s (-1) (-1) δ) =
        F (c₀ + x • fieldChan s 1 (-1) δ + (-y) • fieldChan s (-1) 1 δ +
          (-z) • fieldChan s (-1) (-1) δ) ∧
      F (c₀ + x • fieldChan s 1 (-1) δ + y • fieldChan s (-1) 1 δ + z • fieldChan s (-1) (-1) δ) =
        F (c₀ + (-x) • fieldChan s 1 (-1) δ + y • fieldChan s (-1) 1 δ +
          (-z) • fieldChan s (-1) (-1) δ) ∧
      F (c₀ + x • fieldChan s 1 (-1) δ + y • fieldChan s (-1) 1 δ + z • fieldChan s (-1) (-1) δ) =
        F (c₀ + (-x) • fieldChan s 1 (-1) δ + (-y) • fieldChan s (-1) 1 δ +
          z • fieldChan s (-1) (-1) δ) :=
  channel_signs F (mirrorPow s) GapSelection.fieldFlip hFS hFR c₀ _ _ _ h0S h0R
    (by rw [fieldChan_mirror s 1 (-1) (by norm_num) δ, one_smul])
    (by rw [fieldChan_turn s 1 (-1) (by norm_num) δ, neg_one_smul])
    (by rw [fieldChan_mirror s (-1) 1 (by norm_num) δ, neg_one_smul])
    (by rw [fieldChan_turn s (-1) 1 (by norm_num) δ, one_smul])
    (by rw [fieldChan_mirror s (-1) (-1) (by norm_num) δ, neg_one_smul])
    (by rw [fieldChan_turn s (-1) (-1) (by norm_num) δ, neg_one_smul]) x y z

/-- The place at offset `t` along the line square to the slanted surface through the surface
place at radius `a` in the direction `e`. -/
def normalPt (e : EuclideanSpace ℝ (Fin 2)) (a t : ℝ) : Point := ((a + t) • e, 1 - a + t)

theorem norm_normalPt {e : EuclideanSpace ℝ (Fin 2)} (he : ‖e‖ = 1) {a t : ℝ} (h1 : |t| < a) :
    ‖(normalPt e a t).1‖ = a + t := by
  have ht := abs_lt.1 h1
  show ‖(a + t) • e‖ = a + t
  rw [norm_smul, he, mul_one, Real.norm_eq_abs, abs_of_pos (by linarith)]

theorem normalPt_mem_dom {e : EuclideanSpace ℝ (Fin 2)} (he : ‖e‖ = 1) {a t : ℝ}
    (h1 : |t| < a) (h2 : a + |t| ≤ 1) : normalPt e a t ∈ dom := by
  have hn := norm_normalPt he h1
  have ht := abs_lt.1 h1
  have ht' := le_abs_self t
  refine ⟨by rw [hn]; linarith, by rw [hn]; linarith, ?_, ?_⟩
  · show 0 ≤ 1 - a + t
    linarith [neg_abs_le t]
  · show 1 - a + t < 1
    linarith

/-- **The mirror reverses the offset through the surface.** -/
theorem mirror_normalPt {e : EuclideanSpace ℝ (Fin 2)} (he : ‖e‖ = 1) {a t : ℝ}
    (h1 : |t| < a) (h2 : a + |t| ≤ 1) : mirrorMap (normalPt e a t) = normalPt e a (-t) := by
  have hp := normalPt_mem_dom he h1 h2
  have hn := norm_normalPt he h1
  have ht := abs_lt.1 h1
  have hat : a + t ≠ 0 := by linarith
  rw [mirrorMap_of_mem hp, mirrorPt_eq, hn]
  refine Prod.ext ?_ ?_
  · show ((1 - (1 - a + t)) / (a + t)) • ((a + t) • e) = (a + -t) • e
    rw [smul_smul]
    congr 1
    field_simp
    ring
  · show 1 - (a + t) = 1 - a + -t
    ring

/-- A field the mirror keeps (read at the mirrored place) takes the same value at opposite
offsets through the surface. -/
theorem kept_even_through_surface (c : Point → ℝ) (hc : mirrorPow 0 c = c)
    {e : EuclideanSpace ℝ (Fin 2)} (he : ‖e‖ = 1) {a t : ℝ} (h1 : |t| < a) (h2 : a + |t| ≤ 1) :
    c (normalPt e a (-t)) = c (normalPt e a t) := by
  have h := congrFun hc (normalPt e a t)
  rw [mirrorPow_zero_apply, mirror_normalPt he h1 h2] at h
  exact h

/-- A field the mirror reverses takes opposite values at opposite offsets through the surface. -/
theorem reversed_odd_through_surface (c : Point → ℝ) (hc : mirrorPow 0 c = -c)
    {e : EuclideanSpace ℝ (Fin 2)} (he : ‖e‖ = 1) {a t : ℝ} (h1 : |t| < a) (h2 : a + |t| ≤ 1) :
    c (normalPt e a (-t)) = -c (normalPt e a t) := by
  have h := congrFun hc (normalPt e a t)
  rw [mirrorPow_zero_apply, mirror_normalPt he h1 h2] at h
  exact h

/-- **A field the mirror keeps has no slope through the surface.** Where its rate of change
along the line square to the surface exists at a surface place, that rate is zero. -/
theorem kept_flat_through_surface (c : Point → ℝ) (hc : mirrorPow 0 c = c)
    {e : EuclideanSpace ℝ (Fin 2)} (he : ‖e‖ = 1) {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (m : ℝ)
    (h : HasDerivAt (fun t : ℝ => c (normalPt e a t)) m 0) : m = 0 := by
  set g : ℝ → ℝ := fun t => c (normalPt e a t) with hg
  have hev : (fun t : ℝ => g (-t)) =ᶠ[nhds 0] g := by
    have hpos : 0 < min a (1 - a) := lt_min ha0 (by linarith)
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hpos] with t ht
    rw [Metric.mem_ball, Real.dist_eq, sub_zero] at ht
    have hta : |t| < a := lt_of_lt_of_le ht (min_le_left _ _)
    have htb : |t| < 1 - a := lt_of_lt_of_le ht (min_le_right _ _)
    exact kept_even_through_surface c hc he hta (by linarith)
  have hneg : HasDerivAt (fun t : ℝ => -t) (-1) 0 := hasDerivAt_neg' 0
  have h' : HasDerivAt g m ((fun t : ℝ => -t) 0) := by simpa using h
  have h2 : HasDerivAt (fun t : ℝ => g (-t)) (m * -1) 0 := HasDerivAt.comp (0 : ℝ) h' hneg
  have h3 : HasDerivAt g (m * -1) 0 := h2.congr_of_eventuallyEq hev.symm
  have := h.unique h3
  linarith

/-! ### A density at the surface -/

open Classical in
/-- The radius where the mirror acts, one elsewhere. -/
def rad (p : Point) : ℝ := if p ∈ dom then ‖p.1‖ else 1

/-- **For a density, the radius times the density is what the mirror reads in place.** If the
mirror at power one multiplies a density by `ε`, the mirror at power zero multiplies the radius
times the density by `ε`. -/
theorem density_times_radius (c : Point → ℝ) (ε : ℝ) (hc : mirrorPow 1 c = ε • c) :
    mirrorPow 0 (fun p => rad p * c p) = ε • fun p => rad p * c p := by
  funext p
  have h := congrFun hc p
  rw [mirrorPow_one_apply] at h
  rw [mirrorPow_zero_apply]
  show rad (mirrorMap p) * c (mirrorMap p) = ε * (rad p * c p)
  have h' : stretch p * c (mirrorMap p) = ε * c p := h
  by_cases hp : p ∈ dom
  · have hp' : mirrorMap p ∈ dom := (mirrorMap_mem_dom_iff p).2 hp
    have hr : ‖p.1‖ ≠ 0 := hp.1.ne'
    have hn : ‖(mirrorMap p).1‖ = 1 - p.2 := by rw [mirrorMap_of_mem hp, norm_mirrorPt hp]
    have e1 : rad (mirrorMap p) = 1 - p.2 := by simp [rad, hp', hn]
    have e2 : rad p = ‖p.1‖ := by simp [rad, hp]
    rw [stretch_of_mem hp] at h'
    rw [e1, e2]
    have h2 : (1 - p.2) * c (mirrorMap p) = ‖p.1‖ * ((1 - p.2) / ‖p.1‖ * c (mirrorMap p)) := by
      field_simp
    rw [h2, h']
    ring
  · have e2 : rad p = 1 := by simp [rad, hp]
    rw [stretch_of_not_mem hp] at h'
    rw [mirrorMap_of_not_mem hp, e2] at *
    linarith

/-- **A density the mirror keeps: the radius times the density has no slope through the
surface**, where that slope exists, away from the apex and the rim of the base. -/
theorem kept_density_flat (c : Point → ℝ) (hc : mirrorPow 1 c = c)
    {e : EuclideanSpace ℝ (Fin 2)} (he : ‖e‖ = 1) {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (m : ℝ)
    (h : HasDerivAt (fun t : ℝ => rad (normalPt e a t) * c (normalPt e a t)) m 0) : m = 0 :=
  kept_flat_through_surface (fun p => rad p * c p)
    (by rw [density_times_radius c 1 (by rw [hc, one_smul]), one_smul]) he ha0 ha1 m h

end Places

/-! ## Part C. Volume: the mirror of a density, and the moments in the four channels -/

section Measure

theorem measurableSet_dom : MeasurableSet dom := by
  have h1 : Measurable fun p : Point => ‖p.1‖ := measurable_fst.norm
  have h2 : Measurable fun p : Point => p.2 := measurable_snd
  simp only [dom, Set.setOf_and]
  exact (measurableSet_lt measurable_const h1).inter ((measurableSet_le h1 measurable_const).inter
    ((measurableSet_le measurable_const h2).inter (measurableSet_lt h2 measurable_const)))

theorem dom_subset_quarter : dom ⊆ MirrorMeasure.quarter := fun _ hp => ⟨hp.1, hp.2.2.2⟩

theorem mem_dom_of_mirrorPt_mem {p : Point} (hp : p ∈ MirrorMeasure.quarter)
    (h : ConeMirror.mirrorPt p ∈ dom) : p ∈ dom := by
  obtain ⟨hr, hh⟩ := hp
  have hD : 0 < 1 - p.2 := by linarith
  have hn : ‖(ConeMirror.mirrorPt p).1‖ = 1 - p.2 := by
    show ‖((1 - p.2) / ‖p.1‖) • p.1‖ = 1 - p.2
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos hD hr), div_mul_cancel₀ _ hr.ne']
  obtain ⟨-, h2, h3, -⟩ := h
  rw [hn] at h2
  rw [height_mirrorPt] at h3
  exact ⟨hr, by linarith, by linarith, hh⟩

/-- **The mirror stretches volume by depth over radius.** For every real function, with no
integrability hypothesis: the integral of the stretch times the function read at the mirrored
place equals the integral of the function, over the places where the mirror acts. -/
theorem integral_mirror (f : Point → ℝ) :
    ∫ p in dom, stretch p * f (mirrorMap p) = ∫ p in dom, f p := by
  have key := MirrorMeasure.integral_mirror_quarter (dom.indicator f)
  rw [setIntegral_indicator measurableSet_dom,
    Set.inter_eq_self_of_subset_right dom_subset_quarter] at key
  rw [← key]
  have e : ∫ p in dom, stretch p * f (mirrorMap p) =
      ∫ p in MirrorMeasure.quarter, dom.indicator (fun p => stretch p * f (mirrorMap p)) p := by
    rw [setIntegral_indicator measurableSet_dom,
      Set.inter_eq_self_of_subset_right dom_subset_quarter]
  rw [e]
  refine setIntegral_congr_fun MirrorMeasure.measurableSet_quarter fun p hp => ?_
  by_cases hd : p ∈ dom
  · rw [Set.indicator_of_mem hd, Set.indicator_of_mem (mirrorPt_mem_dom hd), stretch_of_mem hd,
      mirrorMap_of_mem hd]
  · have hd' : ConeMirror.mirrorPt p ∉ dom := fun h => hd (mem_dom_of_mirrorPt_mem hp h)
    rw [Set.indicator_of_notMem hd, Set.indicator_of_notMem hd', mul_zero]

/-- **The mirror of a density keeps the total amount.** -/
theorem mass_mirror (c : Point → ℝ) : ∫ p in dom, mirrorPow 1 c p = ∫ p in dom, c p := by
  simp only [mirrorPow_one_apply]
  exact integral_mirror c

/-- **Weighing the mirrored density is weighing the density with the mirrored weight.** -/
theorem pairing_mirror (c g : Point → ℝ) :
    ∫ p in dom, mirrorPow 1 c p * g p = ∫ p in dom, c p * mirrorPow 0 g p := by
  have h := integral_mirror (fun q => c q * g (mirrorMap q))
  simp only [mirrorMap_mirrorMap] at h
  simp only [mirrorPow_one_apply, mirrorPow_zero_apply]
  rw [← h]
  have e : (fun p => stretch p * c (mirrorMap p) * g p) =
      fun p => stretch p * (c (mirrorMap p) * g p) := by funext p; ring
  rw [e]

theorem sq_half (p : Point) : (stretch p ^ (1 / 2 : ℝ)) ^ 2 = stretch p := by
  rw [← Real.sqrt_eq_rpow, Real.sq_sqrt (stretch_pos p).le]

theorem half_half (p : Point) :
    stretch p * stretch (mirrorMap p) ^ (1 / 2 : ℝ) = stretch p ^ (1 / 2 : ℝ) := by
  have hx := stretch_pos p
  have hy := stretch_pos (mirrorMap p)
  have h1 : stretch p ^ (1 / 2 : ℝ) * stretch p ^ (1 / 2 : ℝ) = stretch p := by
    rw [← sq, sq_half]
  have h2 : stretch p ^ (1 / 2 : ℝ) * stretch (mirrorMap p) ^ (1 / 2 : ℝ) = 1 := by
    rw [← Real.mul_rpow hx.le hy.le, stretch_mirror, Real.one_rpow]
  calc stretch p * stretch (mirrorMap p) ^ (1 / 2 : ℝ)
      = stretch p ^ (1 / 2 : ℝ) * stretch p ^ (1 / 2 : ℝ) *
          stretch (mirrorMap p) ^ (1 / 2 : ℝ) := by rw [h1]
    _ = stretch p ^ (1 / 2 : ℝ) *
          (stretch p ^ (1 / 2 : ℝ) * stretch (mirrorMap p) ^ (1 / 2 : ℝ)) := by ring
    _ = stretch p ^ (1 / 2 : ℝ) := by rw [h2, mul_one]

/-- **At power one half the mirror keeps sizes.** -/
theorem size_mirror (f : Point → ℝ) :
    ∫ p in dom, mirrorPow (1 / 2) f p ^ 2 = ∫ p in dom, f p ^ 2 := by
  have h := integral_mirror (fun q => f q ^ 2)
  rw [← h]
  have e : (fun p => mirrorPow (1 / 2) f p ^ 2) = fun p => stretch p * f (mirrorMap p) ^ 2 := by
    funext p
    rw [mirrorPow_apply, mul_pow, sq_half]
  rw [e]

/-- At power one half the mirror can be moved from one factor of a product to the other. -/
theorem selfAdjoint_mirror (f g : Point → ℝ) :
    ∫ p in dom, mirrorPow (1 / 2) f p * g p = ∫ p in dom, f p * mirrorPow (1 / 2) g p := by
  have h := integral_mirror (fun q => f q * mirrorPow (1 / 2) g q)
  rw [← h]
  have e : (fun p => mirrorPow (1 / 2) f p * g p) =
      fun p => stretch p * (f (mirrorMap p) * mirrorPow (1 / 2) g (mirrorMap p)) := by
    funext p
    rw [mirrorPow_apply, mirrorPow_apply, mirrorMap_mirrorMap]
    calc stretch p ^ (1 / 2 : ℝ) * f (mirrorMap p) * g p
        = stretch p ^ (1 / 2 : ℝ) * (f (mirrorMap p) * g p) := by ring
      _ = stretch p * stretch (mirrorMap p) ^ (1 / 2 : ℝ) * (f (mirrorMap p) * g p) := by
          rw [half_half]
      _ = stretch p * (f (mirrorMap p) * (stretch (mirrorMap p) ^ (1 / 2 : ℝ) * g p)) := by ring
  rw [e]

/-- The half-turn keeps volume on the places where the mirror acts. -/
theorem integral_flip_dom (f : Point → ℝ) :
    ∫ p in dom, f (Polarity.flip p) = ∫ p in dom, f p := by
  have h := GapSelection.flip_measurePreserving.setIntegral_preimage_emb
    Collapse.flipEquiv.measurableEmbedding f dom
  have hpre : (Polarity.flip : Point → Point) ⁻¹' dom = dom := by
    ext p; exact flip_mem_dom p
  rw [hpre] at h
  exact h

/-- The half-turn can be moved from one factor of a product to the other. -/
theorem selfAdjoint_flip (f g : Point → ℝ) :
    ∫ p in dom, GapSelection.fieldFlip f p * g p =
      ∫ p in dom, f p * GapSelection.fieldFlip g p := by
  have h := integral_flip_dom (fun q => f q * g (Polarity.flip q))
  simp only [Polarity.flip_flip] at h
  exact h

/-- **Fields in different channels (at power one half) have product integral zero.** -/
theorem channels_orthogonal (f g : Point → ℝ) (ε η ε' η' : ℝ)
    (hfS : mirrorPow (1 / 2) f = ε • f) (hfR : GapSelection.fieldFlip f = η • f)
    (hgS : mirrorPow (1 / 2) g = ε' • g) (hgR : GapSelection.fieldFlip g = η' • g)
    (hε' : ε' * ε' = 1) (hη' : η' * η' = 1) (h : ε * ε' = -1 ∨ η * η' = -1) :
    ∫ p in dom, f p * g p = 0 := by
  set I : ℝ := ∫ p in dom, f p * g p with hI
  rcases h with h | h
  · have e := selfAdjoint_mirror f g
    rw [hfS, hgS] at e
    have e1 : (fun p => (ε • f) p * g p) = fun p => ε * (f p * g p) := by
      funext p; simp only [Pi.smul_apply, smul_eq_mul]; ring
    have e2 : (fun p => f p * (ε' • g) p) = fun p => ε' * (f p * g p) := by
      funext p; simp only [Pi.smul_apply, smul_eq_mul]; ring
    rw [e1, e2, integral_const_mul, integral_const_mul] at e
    have h3 : (ε * ε') * I = (ε' * ε') * I := by linear_combination ε' * e
    rw [h, hε'] at h3
    linarith
  · have e := selfAdjoint_flip f g
    rw [hfR, hgR] at e
    have e1 : (fun p => (η • f) p * g p) = fun p => η * (f p * g p) := by
      funext p; simp only [Pi.smul_apply, smul_eq_mul]; ring
    have e2 : (fun p => f p * (η' • g) p) = fun p => η' * (f p * g p) := by
      funext p; simp only [Pi.smul_apply, smul_eq_mul]; ring
    rw [e1, e2, integral_const_mul, integral_const_mul] at e
    have h3 : (η * η') * I = (η' * η') * I := by linear_combination η' * e
    rw [h, hη'] at h3
    linarith

/-! ### The moments of a density in the four channels -/

/-- The reading along a pole divided by the radius: the cosine of the angle between the place's
direction and the pole. -/
def dirCos (u : EuclideanSpace ℝ (Fin 2)) (p : Point) : ℝ := Polarity.reading u p / ‖p.1‖

/-- The half-turn reverses it. -/
theorem dirCos_flip (u : EuclideanSpace ℝ (Fin 2)) (p : Point) :
    dirCos u (Polarity.flip p) = -dirCos u p := by
  unfold dirCos
  rw [Polarity.reading_flip, neg_div]
  simp [Polarity.flip]

/-- The mirror keeps it. -/
theorem dirCos_mirror (u : EuclideanSpace ℝ (Fin 2)) {p : Point} (hp : p ∈ dom) :
    dirCos u (mirrorMap p) = dirCos u p := by
  rw [mirrorMap_of_mem hp]
  unfold dirCos Polarity.reading
  rw [norm_mirrorPt hp]
  show inner ℝ (((1 - p.2) / ‖p.1‖) • p.1) u / (1 - p.2) = inner ℝ p.1 u / ‖p.1‖
  have hD : (1 - p.2) ≠ 0 := by linarith [hp.2.2.2]
  have hr : ‖p.1‖ ≠ 0 := hp.1.ne'
  rw [real_inner_smul_left]
  field_simp

/-- **The moment of order `j` through the surface (in radius minus depth) and order `k` in the
direction along a pole**,
with a weight, over the places where the mirror acts. -/
def moment2 (c w : Point → ℝ) (u : EuclideanSpace ℝ (Fin 2)) (j k : ℕ) : ℝ :=
  ∫ p in dom, c p * w p * dep p ^ j * dirCos u p ^ k

theorem moment2_smul (a : ℝ) (c w : Point → ℝ) (u : EuclideanSpace ℝ (Fin 2)) (j k : ℕ) :
    moment2 (a • c) w u j k = a * moment2 c w u j k := by
  unfold moment2
  rw [← integral_const_mul]
  congr 1
  funext p
  simp only [Pi.smul_apply, smul_eq_mul]
  ring

/-- **The half-turn multiplies the moment by `(-1) ^ k`**, for a weight blind to the half-turn. -/
theorem moment2_fieldFlip (c w : Point → ℝ) (hw : ∀ p, w (Polarity.flip p) = w p)
    (u : EuclideanSpace ℝ (Fin 2)) (j k : ℕ) :
    moment2 (GapSelection.fieldFlip c) w u j k = (-1) ^ k * moment2 c w u j k := by
  have hf : ∀ p, GapSelection.fieldFlip c p = c (Polarity.flip p) := fun p => rfl
  unfold moment2
  have h := integral_flip_dom (fun q => c q * w q * dep q ^ j * dirCos u q ^ k)
  have e : (fun p => c (Polarity.flip p) * w (Polarity.flip p) * dep (Polarity.flip p) ^ j *
      dirCos u (Polarity.flip p) ^ k) =
      fun p => (-1) ^ k * (c (Polarity.flip p) * w p * dep p ^ j * dirCos u p ^ k) := by
    funext p
    rw [hw, dep_flip, dirCos_flip, neg_pow (dirCos u p) k]
    ring
  rw [e, integral_const_mul] at h
  simp only [hf]
  rw [← h, ← mul_assoc, Collapse.neg_one_pow_mul_self, one_mul]

/-- **The mirror of a density multiplies the moment by `(-1) ^ j`**, for a weight blind to the
mirror. -/
theorem moment2_mirror (c w : Point → ℝ) (hw : ∀ p ∈ dom, w (mirrorMap p) = w p)
    (u : EuclideanSpace ℝ (Fin 2)) (j k : ℕ) :
    moment2 (mirrorPow 1 c) w u j k = (-1) ^ j * moment2 c w u j k := by
  unfold moment2
  have h := integral_mirror (fun q => c q * w q * dep q ^ j * dirCos u q ^ k)
  have e : ∫ p in dom, stretch p * (c (mirrorMap p) * w (mirrorMap p) * dep (mirrorMap p) ^ j *
      dirCos u (mirrorMap p) ^ k) =
      ∫ p in dom, (-1) ^ j * (mirrorPow 1 c p * w p * dep p ^ j * dirCos u p ^ k) := by
    refine setIntegral_congr_fun measurableSet_dom fun p hp => ?_
    rw [hw p hp, dep_mirror hp, dirCos_mirror u hp, mirrorPow_one_apply, neg_pow (dep p) j]
    ring
  rw [e, integral_const_mul] at h
  rw [← h, ← mul_assoc, Collapse.neg_one_pow_mul_self, one_mul]

/-- **Each moment reads one channel.** A density the mirror multiplies by `ε` and the half-turn
by `η` has zero moment of orders `j`, `k` unless `ε = (-1) ^ j` and `η = (-1) ^ k`. -/
theorem moment2_channel_null (c w : Point → ℝ) (hwF : ∀ p, w (Polarity.flip p) = w p)
    (hwM : ∀ p ∈ dom, w (mirrorMap p) = w p) (u : EuclideanSpace ℝ (Fin 2)) (j k : ℕ) (ε η : ℝ)
    (hS : mirrorPow 1 c = ε • c) (hR : GapSelection.fieldFlip c = η • c)
    (h : ε * (-1) ^ j = -1 ∨ η * (-1) ^ k = -1) : moment2 c w u j k = 0 := by
  set m : ℝ := moment2 c w u j k with hm
  rcases h with h | h
  · have e : ε * m = (-1) ^ j * m := by
      rw [hm, ← moment2_smul, ← hS, moment2_mirror c w hwM u j k]
    have q := Collapse.neg_one_pow_mul_self j
    have h1 : -m = m := by
      calc -m = (ε * (-1) ^ j) * m := by rw [h]; ring
        _ = (-1) ^ j * (ε * m) := by ring
        _ = (-1) ^ j * ((-1) ^ j * m) := by rw [e]
        _ = ((-1) ^ j * (-1) ^ j) * m := by ring
        _ = m := by rw [q, one_mul]
    linarith
  · have e : η * m = (-1) ^ k * m := by
      rw [hm, ← moment2_smul, ← hR, moment2_fieldFlip c w hwF u j k]
    have q := Collapse.neg_one_pow_mul_self k
    have h1 : -m = m := by
      calc -m = (η * (-1) ^ k) * m := by rw [h]; ring
        _ = (-1) ^ k * (η * m) := by ring
        _ = (-1) ^ k * ((-1) ^ k * m) := by rw [e]
        _ = ((-1) ^ k * (-1) ^ k) * m := by ring
        _ = m := by rw [q, one_mul]
    linarith

/-- So the `(ε, η)` channel of a density has zero moment of orders `j`, `k` unless
`ε = (-1) ^ j` and `η = (-1) ^ k`. -/
theorem moment2_fieldChan_null (c w : Point → ℝ) (hwF : ∀ p, w (Polarity.flip p) = w p)
    (hwM : ∀ p ∈ dom, w (mirrorMap p) = w p) (u : EuclideanSpace ℝ (Fin 2)) (j k : ℕ) (ε η : ℝ)
    (hε : ε * ε = 1) (hη : η * η = 1) (h : ε * (-1) ^ j = -1 ∨ η * (-1) ^ k = -1) :
    moment2 (fieldChan 1 ε η c) w u j k = 0 :=
  moment2_channel_null _ w hwF hwM u j k ε η (fieldChan_mirror 1 ε η hε c)
    (fieldChan_turn 1 ε η hη c) h

end Measure

/-! ## Part D. The count of what is hidden -/

section Count

/-- **Four amounts.** The Shannon sum over the four places of an orbit is the term of their
total, plus what telling the first pair from the second costs, plus what telling apart the two
of each pair costs. -/
theorem four_split (a b c d : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (hab : 0 < a + b) (hcd : 0 < c + d) :
    negMulLog a + negMulLog b + negMulLog c + negMulLog d =
      negMulLog (a + b + c + d) + (a + b + c + d) * binEntropy ((a + b) / (a + b + c + d)) +
        (a + b) * binEntropy (a / (a + b)) + (c + d) * binEntropy (c / (c + d)) := by
  have h1 := Collapse.pair_split a b ha hb hab
  have h2 := Collapse.pair_split c d hc hd hcd
  have h3 := Collapse.pair_split (a + b) (c + d) hab.le hcd.le (by linarith)
  rw [show a + b + (c + d) = a + b + c + d by ring] at h3
  linarith

/-- **At most two bits for each unit of amount.** -/
theorem four_erased_le (a b c d : ℝ) (hab : 0 ≤ a + b) (hcd : 0 ≤ c + d) :
    (a + b + c + d) * binEntropy ((a + b) / (a + b + c + d)) +
        (a + b) * binEntropy (a / (a + b)) + (c + d) * binEntropy (c / (c + d)) ≤
      (a + b + c + d) * (2 * log 2) := by
  have h1 := Collapse.pair_erased_le a b hab
  have h2 := Collapse.pair_erased_le c d hcd
  have h3 := Collapse.pair_erased_le (a + b) (c + d) (by linarith)
  rw [show a + b + (c + d) = a + b + c + d by ring] at h3
  nlinarith [h1, h2, h3]

/-- **Two full bits exactly when the four amounts are equal.** -/
theorem four_erased_eq_iff (a b c d : ℝ) (hab : 0 < a + b) (hcd : 0 < c + d) :
    (a + b + c + d) * binEntropy ((a + b) / (a + b + c + d)) +
        (a + b) * binEntropy (a / (a + b)) + (c + d) * binEntropy (c / (c + d)) =
      (a + b + c + d) * (2 * log 2) ↔ a = b ∧ b = c ∧ c = d := by
  have h1 := Collapse.pair_erased_le a b hab.le
  have h2 := Collapse.pair_erased_le c d hcd.le
  have h3 := Collapse.pair_erased_le (a + b) (c + d) (by linarith)
  have e1 := Collapse.pair_erased_eq_iff a b hab
  have e2 := Collapse.pair_erased_eq_iff c d hcd
  have e3 := Collapse.pair_erased_eq_iff (a + b) (c + d) (by linarith)
  rw [show a + b + (c + d) = a + b + c + d by ring] at h3 e3
  constructor
  · intro h
    have k1 : (a + b) * binEntropy (a / (a + b)) = (a + b) * log 2 := by nlinarith
    have k2 : (c + d) * binEntropy (c / (c + d)) = (c + d) * log 2 := by nlinarith
    have k3 : (a + b + c + d) * binEntropy ((a + b) / (a + b + c + d)) =
        (a + b + c + d) * log 2 := by nlinarith
    have f1 := e1.1 k1
    have f2 := e2.1 k2
    have f3 := e3.1 k3
    exact ⟨f1, by linarith, f2⟩
  · rintro ⟨rfl, rfl, rfl⟩
    have k1 := e1.2 rfl
    have k2 := e2.2 rfl
    have k3 := e3.2 rfl
    nlinarith [k1, k2, k3]

end Count

end

end ObeliskV1.FourChannels
