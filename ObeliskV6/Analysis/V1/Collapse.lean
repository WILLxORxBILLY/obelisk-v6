import Mathlib
import ObeliskV6.Analysis.V1.Geometry
import ObeliskV6.Analysis.V1.Residual
import ObeliskV6.Analysis.V1.StateLaw
import ObeliskV6.Analysis.V1.Polarity
import ObeliskV6.Analysis.V1.GapSelection

/-! **Carried into v6** from obelisk v1 (GitHub `obelisk-theory`), `theory/proofs/lean/Obelisk/Collapse.lean` at branch `claude/polarity-axes-488038`, commit `668ae57d`; Lean 4.34. Namespace `Obelisk` is renamed `ObeliskV1`; imports point here. Proofs unchanged except local fixes for Lean 4.36 and the Physlib Mathlib. Quotations of the owner inside comments are replaced by a marker; the words stay in the source repository. v1 has its own geometry; nothing here is stated on the primitives of `Obelisk/Primitives.lean`. Record labels (W-, TC-, R-, S-) are v1's. -/


/-!
# Collapsing the cone along the half-turn: what is erased, what survives

ADDED candidate encoding, adopts nothing (tracker #246).

**Standing.** Held as a candidate, like `Obelisk/Polarity.lean` and `Obelisk/GapSelection.lean`.
Will's direction to this work, 2026-11-15: [the owner's words; kept in the source repository]
Nothing here renames a direction, picks a law of motion, or defines an energy.

**The charge.** Will's sentences of 2026-11-15, from a conversation of his on Shannon entropy
that he sent to this work the same day (the conversation is not yet filed in the repository):

* [the owner's words; kept in the source repository]
* [the owner's words; kept in the source repository]
* [the owner's words; kept in the source repository]
* [the owner's words; kept in the source repository]
* [the owner's words; kept in the source repository]
* [the owner's words; kept in the source repository]
* [the owner's words; kept in the source repository]
* Typed to this work the same day, after its first report asked him to choose between two
  readings of polarity: [the owner's words; kept in the source repository]

**How that last sentence is taken here** (a reading by this work, not part of the model). A
field is taken as a real function on places: a density, or a disturbance of one. What is read
off it are its moments, order by order, and its gradient. Parts G and H are written on that
footing. Part E is the second moment along a pole with weight one, by definition. Part D ([the owner's words; kept in the source repository]) is of the same odd kind as the first moment but is not a moment in the
sense of Part G, and no lemma here ties the two. Nothing is chosen between moments: each order is
in the field, and the half-turn sorts them.

None of these sentences is proved here as he wrote it. The parts below say what is proved, and
each is narrower than the sentence it sits nearest to: nothing here is about the 45 degree arms
beyond height and distance from the axle; no law of motion or gap rule of the theory is shown to
be in either class; finding a balance is finding a null signal, under an assumed continuity; and
that the side of a tilt is not seen in the future gap holds only under the two classes.

**What is proved, in plain words.**

*Part A, the collapse.* Take any state space with a half-turn (a map that undoes itself). The
collapse treats a state and its half-turn as one. It is two-to-one wherever the half-turn moves
the state and one-to-one where it does not, so it cannot be undone (`collapse_not_injective`,
`fibre_two`, `fibre_one`). **A quantity survives the collapse exactly when it is blind to the
half-turn** (`survives_iff`): this is an [the owner's words; kept in the source repository], so the collapse erases exactly the
difference between a state and its half-turn and nothing else. It is the standard property of a
quotient, stated for the half-turn.

*Part B, with a law of motion and a gap rule in the two classes.* When the law of motion commutes
with the half-turn (class D1 of `GapSelection`) it runs on the collapsed space
(`dynamics_descends`). When the gap rule is also blind to the half-turn (class G1), the gap at
every horizon, the raw change and every approved normalization of it are computed entirely
on the collapsed space (`futureGap_on_collapsed`, `rawChange_survives`,
`normalization_survives`). Nothing about the future gap needs the state before the collapse. The
classes are hypotheses; no law is chosen. Without them blindness to the half-turn can fail
(`GapSelection.dynamics_needed`, `GapSelection.gapRule_needed`, two small examples), and by
`survives_iff` a quantity that is not blind cannot be computed on the collapsed space; that last
step is not stated as a theorem of its own. `normalization_survives` is a corollary of
`rawChange_survives`.

*Part C, on the cone.* The half-turn about the axle gives such a collapse: two-to-one at every
place off the axle, one-to-one on the axle (`cone_fibre_two`, `cone_fibre_one`). Height and
distance from the axle survive it; a reading along a pole does not, but its size does
(`height_survives`, `axisDist_survives`, `reading_reversed`, `abs_reading_survives`).
**Which collapses there are.** Suppose no flat direction is singled out, in this sense: the
pairing commutes with every turn and every mirror about the axle (every distance-keeping linear
map of the flat directions). That is one reading of [the owner's words; kept in the source repository] and it is a
hypothesis here, not part of the model. Then a pairing that also keeps distance from the axle
sends each flat direction to itself or to its opposite (`ring_by_ring`; the pairing is not
assumed linear). So at each height and each distance from the axle there are two options and no
others: leave that ring where it is, or half-turn it. A pairing may half-turn some rings and
leave others, so the cone does not force one collapse; the half-turn of the whole cone is the
option that moves every place off the axle. Among linear maps of the plane that undo themselves
and commute with every turn, the options are the identity and the half-turn (`unique_collapse`).

*Part D, the signal of a spinning axis.* A field is a real function on places. For a pole `u`,
the signal is the amount of the field on the side of `u` less the amount on the opposite side
(`signal`). Amounts are integrals over all places; an amount that is not integrable reads zero in
Lean, so these statements say something only about integrable fields. Turning the pole to its opposite reverses the signal (`signal_neg_pole`). The
half-turn of a field has the opposite signal at every orientation at once (`signal_fieldFlip`).
A field that equals its own half-turn has a null signal at every orientation (`signal_balanced`);
in particular the kept part of any field does (`signal_kept_part_null`). For an integrable field
the signal of its reversed part `c - fieldFlip c` is twice its signal (`signal_reversed_part`), so
the signal is read off the reversed part alone. If the signal varies continuously as the axis
spins, some orientation balances the two sides exactly (`exists_balanced_pole`); the continuity
is a hypothesis and is not proved here for any class of fields, and what is found is a null
signal. With the two classes, a field and its half-turn have opposite signals at every
orientation and the same gap at every horizon (`signal_sign_unseen`, which joins
`signal_fieldFlip` and `GapSelection.futureGap_blind`).

*Part E, opposition along an axis with no tilt.* The amount of the field weighted by the square
of the reading along a pole (`spread`) is the same for a pole and its opposite, and the same for
a field and its half-turn (`spread_neg_pole`, `spread_fieldFlip`). A disturbance of the reversed
kind (its half-turn is its negative) has no spread along any axis (`spread_reversed_null`), and
one of the kept kind has no signal (`signal_balanced`). The first-order rule of `GapSelection`
(`first_order_zero`: at a base that equals its own half-turn, where the response has a
derivative, a reversed disturbance has none at first order) is a rule about reversed
disturbances. That it therefore constrains what carries signal and leaves the spread free is read
off these lemmas; it is not stated as one theorem here.

*Part F, the count at one pair.* If the two places of a pair carry amounts `p` and `q`, the
uncertainty before the collapse is the uncertainty after it plus `(p + q)` times the binary
entropy of the share `p / (p + q)` (`pair_split`). That last term is what the collapse erases at
the pair. It is at most `(p + q) log 2` in natural units, that is, one bit for each unit of
amount at the pair; it reaches that when and only when the two amounts are equal, and it is zero
when and only when one of them is zero (`pair_erased_le`, `pair_erased_eq_iff`,
`pair_erased_zero_iff`). So a whole distribution (amounts adding to one) loses at most one bit
in all, and exactly one bit when every pair is equal; that sum is not formalized. Written with the tilt
`s = (p - q) / (p + q)` it depends only on the size of the tilt (`pair_share_tilt`,
`pair_erased_tilt_even`, a restatement of the library's symmetry of the binary entropy).

*Part G, the moments of the density, every order.* For a density `c`, a weight `w` that is blind
to the half-turn (any function of height and distance from the axle, for instance) and a pole
`u`, the moment of order `k` is the integral of `c` times `w` times the `k`-th power of the
reading along `u` (`moment`). "Order" is the power of the reading along the pole; powers of
height or of distance from the axle sit in the weight and do not count. A moment whose integrand
is not integrable reads zero in Lean, so these statements have content only where the moment
exists. The opposite pole and the half-turned density both give the same moment times `(-1)^k`
(`moment_neg_pole`, `moment_fieldFlip`): **along a pole, moments of even order are kept by the
half-turn and moments of odd order are reversed.** For a density equal to its half-turn every
moment of odd order along any pole is zero; for a disturbance whose half-turn is its negative
every moment of even order is zero (`moment_kept_odd_null`, `moment_reversed_even_null`). For an
integrable moment of order `k`, the density `c + (-1)^k • fieldFlip c` (twice the kept part of
`c` when `k` is even, twice its reversed part when `k` is odd) has twice the moment of `c`
(`moment_part`): the moment is read off that part alone. With the two classes, a density and its
half-turn have the same gap at every horizon while every odd moment has changed sign
(`odd_moments_sign_unseen`, a corollary).

What this gives for the future gap, and what it does not. `GapSelection.first_order_zero` and
`GapSelection.odd_orders_vanish` are about a disturbance whose half-turn is its negative, at a
base equal to its own half-turn, where the response has derivatives: such a disturbance has no
first-order term, and along it every odd-order term is zero. By `moment_reversed_even_null` such
a disturbance changes no even moment. The converse is not proved and is false for moments with
weight one alone: a disturbance can have every such moment zero and still equal its own half-turn
and show at first order. So the rule is stated for [the owner's words; kept in the source repository]. The form with several disturbances at once (`GapSelection.parity_selection`)
needs a normed space of densities, which is not built here. Nothing restricts a disturbance equal
to its own half-turn.

*Part H, the gradient of the density.* If the density has a derivative at the half-turned place,
the half-turned density has one at the place: the same derivative, composed with the half-turn
(`gradient_fieldFlip`). Its rate of change along any fixed flat direction is reversed, its rate
along height is kept, and its rate going away from the axle is the density's own rate going away
from the axle at the half-turned place (`gradient_flat_reversed`, `gradient_height_kept`,
`gradient_outward_kept`, which only unfolds the definition). Each of these compares the
half-turned density at a place with the density at the half-turned place: taking the rate along
height or away from the axle commutes with the half-turn, and taking it along a fixed flat
direction picks up a minus sign. They do not say that the height rate of every disturbance is
kept: the height rate of a disturbance whose half-turn is its negative is itself reversed.

**Not here.** No energy is defined, so nothing is said about energy. Nothing is proved about
which laws of motion or gap rules in the repository belong to the two classes. The converse of
`signal_balanced` (a null signal at every orientation forces the angular amounts to be balanced)
is not proved.
-/

namespace ObeliskV1.Collapse

open ObeliskV1 MeasureTheory Real

set_option linter.unusedSectionVars false

/-! ## Part A: the collapse along a half-turn -/

section Abstract

variable {X : Type*}

/-- Two states are taken as one when the second is the first or its half-turn. -/
def paired (σ : X → X) (x y : X) : Prop := y = x ∨ y = σ x

theorem paired_equivalence (σ : X → X) (hσ : ∀ x, σ (σ x) = x) : Equivalence (paired σ) where
  refl := fun _ => Or.inl rfl
  symm := by
    intro x y h
    rcases h with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr (hσ x).symm
  trans := by
    intro x y z h1 h2
    rcases h1 with rfl | rfl
    · exact h2
    · rcases h2 with rfl | rfl
      · exact Or.inr rfl
      · exact Or.inl (hσ x)

/-- The pairing as an equivalence relation. -/
def pairing (σ : X → X) (hσ : ∀ x, σ (σ x) = x) : Setoid X :=
  ⟨paired σ, paired_equivalence σ hσ⟩

/-- The collapsed space: states up to the half-turn. -/
def Collapsed (σ : X → X) (hσ : ∀ x, σ (σ x) = x) : Type _ := Quotient (pairing σ hσ)

/-- The collapse. -/
def collapse (σ : X → X) (hσ : ∀ x, σ (σ x) = x) (x : X) : Collapsed σ hσ :=
  Quotient.mk (pairing σ hσ) x

/-- Two states collapse to the same thing exactly when one is the other or its half-turn. -/
theorem collapse_eq_iff (σ : X → X) (hσ : ∀ x, σ (σ x) = x) (x y : X) :
    collapse σ hσ x = collapse σ hσ y ↔ y = x ∨ y = σ x := by
  constructor
  · intro h
    have h' : (pairing σ hσ).r x y := Quotient.exact h
    exact h'
  · intro h
    have h' : (pairing σ hσ).r x y := h
    exact Quotient.sound h'

/-- A state and its half-turn collapse to the same thing. -/
theorem collapse_halfTurn (σ : X → X) (hσ : ∀ x, σ (σ x) = x) (x : X) :
    collapse σ hσ (σ x) = collapse σ hσ x :=
  ((collapse_eq_iff σ hσ x (σ x)).2 (Or.inr rfl)).symm

/-- **The collapse cannot be undone** as soon as the half-turn moves one state. -/
theorem collapse_not_injective (σ : X → X) (hσ : ∀ x, σ (σ x) = x) (x : X) (hx : σ x ≠ x) :
    ¬ Function.Injective (collapse σ hσ) :=
  fun hinj => hx (hinj (collapse_halfTurn σ hσ x))

/-- What collapses onto the same thing as `x`: `x` and its half-turn. -/
theorem fibre_eq (σ : X → X) (hσ : ∀ x, σ (σ x) = x) (x : X) :
    {y | collapse σ hσ y = collapse σ hσ x} = {x, σ x} := by
  ext y
  rw [Set.mem_ofPred_eq, eq_comm, collapse_eq_iff]
  simp

/-- Two-to-one where the half-turn moves the state. -/
theorem fibre_two (σ : X → X) (hσ : ∀ x, σ (σ x) = x) (x : X) (hx : σ x ≠ x) :
    {y | collapse σ hσ y = collapse σ hσ x}.encard = 2 := by
  rw [fibre_eq]
  exact Set.encard_pair (Ne.symm hx)

/-- One-to-one where it does not. -/
theorem fibre_one (σ : X → X) (hσ : ∀ x, σ (σ x) = x) (x : X) (hx : σ x = x) :
    {y | collapse σ hσ y = collapse σ hσ x} = {x} := by
  rw [fibre_eq, hx]
  simp

/-- **What survives the collapse.** A quantity can be computed after the collapse exactly when
it is blind to the half-turn. -/
theorem survives_iff {Y : Type*} (σ : X → X) (hσ : ∀ x, σ (σ x) = x) (F : X → Y) :
    (∀ x, F (σ x) = F x) ↔ ∃ F' : Collapsed σ hσ → Y, ∀ x, F x = F' (collapse σ hσ x) := by
  constructor
  · intro hF
    refine ⟨Quotient.lift F ?_, fun x => rfl⟩
    intro a b h
    have h' : paired σ a b := h
    rcases h' with rfl | rfl
    · rfl
    · exact (hF a).symm
  · rintro ⟨F', h⟩ x
    rw [h (σ x), h x, collapse_halfTurn]

/-! ## Part B: with a law of motion and a gap rule in the two classes -/

/-- **A law of motion that commutes with the half-turn runs on the collapsed space.** -/
theorem dynamics_descends (σ Φ : X → X) (hσ : ∀ x, σ (σ x) = x)
    (hΦ : ∀ x, Φ (σ x) = σ (Φ x)) :
    ∃ Φ' : Collapsed σ hσ → Collapsed σ hσ, ∀ x, collapse σ hσ (Φ x) = Φ' (collapse σ hσ x) := by
  refine (survives_iff σ hσ (fun x => collapse σ hσ (Φ x))).1 ?_
  intro x
  show collapse σ hσ (Φ (σ x)) = collapse σ hσ (Φ x)
  rw [hΦ, collapse_halfTurn]

/-- **The future gap is computed entirely on the collapsed space.** With a law of motion that
commutes with the half-turn and a gap rule blind to it, there are a law and a gap rule on the
collapsed space giving the gap at every later moment. -/
theorem futureGap_on_collapsed (σ Φ : X → X) (G : X → ℝ) (hσ : ∀ x, σ (σ x) = x)
    (hΦ : ∀ x, Φ (σ x) = σ (Φ x)) (hG : ∀ x, G (σ x) = G x) :
    ∃ (Φ' : Collapsed σ hσ → Collapsed σ hσ) (G' : Collapsed σ hσ → ℝ), ∀ (T : ℕ) (x : X),
      GapSelection.futureGap Φ G T x = G' (Φ'^[T] (collapse σ hσ x)) := by
  obtain ⟨Φ', hΦ'⟩ := dynamics_descends σ Φ hσ hΦ
  obtain ⟨G', hG'⟩ := (survives_iff σ hσ G).1 hG
  refine ⟨Φ', G', fun T x => ?_⟩
  have hsemi : Function.Semiconj (collapse σ hσ) Φ Φ' := hΦ'
  have hit : collapse σ hσ (Φ^[T] x) = Φ'^[T] (collapse σ hσ x) := (hsemi.iterate_right T).eq x
  unfold GapSelection.futureGap
  rw [hG', hit]

/-- The raw change survives the collapse. -/
theorem rawChange_survives (σ Φ : X → X) (G : X → ℝ) (hσ : ∀ x, σ (σ x) = x)
    (hΦ : ∀ x, Φ (σ x) = σ (Φ x)) (hG : ∀ x, G (σ x) = G x) (T : ℕ) :
    ∃ r : Collapsed σ hσ → ℝ, ∀ x, GapSelection.rawChange Φ G T x = r (collapse σ hσ x) :=
  (survives_iff σ hσ _).1 (fun x => GapSelection.rawChange_blind σ Φ G hΦ hG T x)

/-- Every approved normalization of the raw change survives the collapse. -/
theorem normalization_survives (σ Φ : X → X) (G : X → ℝ) (hσ : ∀ x, σ (σ x) = x)
    (hΦ : ∀ x, Φ (σ x) = σ (Φ x)) (hG : ∀ x, G (σ x) = G x) (n : Normalization) (T : ℕ) :
    ∃ r : Collapsed σ hσ → ℝ,
      ∀ x, n.toFun (GapSelection.rawChange Φ G T x) = r (collapse σ hσ x) :=
  (survives_iff σ hσ _).1 (fun x => GapSelection.normalization_blind σ Φ G hΦ hG n T x)

end Abstract

/-! ## Part C: on the cone -/

section Cone

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Off the axle the collapse along the half-turn is two-to-one. -/
theorem cone_fibre_two (p : E × ℝ) (hp : p.1 ≠ 0) :
    {q | collapse Polarity.flip Polarity.flip_flip q =
      collapse Polarity.flip Polarity.flip_flip p}.encard = 2 :=
  fibre_two Polarity.flip Polarity.flip_flip p
    (fun h => hp ((Polarity.flip_eq_self_iff p).1 h))

/-- On the axle it is one-to-one. -/
theorem cone_fibre_one (p : E × ℝ) (hp : p.1 = 0) :
    {q | collapse Polarity.flip Polarity.flip_flip q =
      collapse Polarity.flip Polarity.flip_flip p} = {p} :=
  fibre_one Polarity.flip Polarity.flip_flip p ((Polarity.flip_eq_self_iff p).2 hp)

/-- Height survives the collapse (by the definition of the half-turn). -/
theorem height_survives (p : E × ℝ) : (Polarity.flip p).2 = p.2 := rfl

/-- Distance from the axle survives the collapse. -/
theorem axisDist_survives (p : E × ℝ) : ‖(Polarity.flip p).1‖ = ‖p.1‖ := by
  simp

/-- A reading along a pole does not survive: wherever it is not zero, the half-turned place
reads differently. -/
theorem reading_reversed (u : E) (p : E × ℝ) (h : Polarity.reading u p ≠ 0) :
    Polarity.reading u (Polarity.flip p) ≠ Polarity.reading u p := by
  rw [Polarity.reading_flip]
  intro h2
  exact h (by linarith)

/-- The size of the reading survives. -/
theorem abs_reading_survives (u : E) (p : E × ℝ) :
    |Polarity.reading u (Polarity.flip p)| = |Polarity.reading u p| := by
  rw [Polarity.reading_flip, abs_neg]

/-- **Ring by ring: itself or its opposite.** A map of the flat directions that commutes with
every distance-keeping linear map (every turn and mirror about the axle) and keeps distance from
the axle sends each direction to itself or to its opposite. It is not assumed linear. -/
theorem ring_by_ring (f : E → E) (hcomm : ∀ (g : E ≃ₗᵢ[ℝ] E) (v : E), f (g v) = g (f v))
    (hnorm : ∀ v, ‖f v‖ = ‖v‖) (v : E) : f v = v ∨ f v = -v := by
  have h1 := hcomm (Submodule.reflection (ℝ ∙ v)) v
  have hv : Submodule.reflection (ℝ ∙ v) v = v :=
    Submodule.reflection_mem_subspace_eq_self (Submodule.mem_span_singleton_self v)
  rw [hv] at h1
  have hmem : f v ∈ (ℝ ∙ v) := (Submodule.reflection_eq_self_iff (f v)).1 h1.symm
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 hmem
  by_cases hv0 : v = 0
  · left
    rw [← hc, hv0, smul_zero]
  have hn := hnorm v
  rw [← hc, norm_smul] at hn
  have hc1 : ‖c‖ = 1 :=
    mul_right_cancel₀ (norm_pos_iff.2 hv0).ne' (by rw [hn, one_mul])
  rw [Real.norm_eq_abs] at hc1
  rcases (abs_eq zero_le_one).1 hc1 with h | h
  · left
    rw [← hc, h, one_smul]
  · right
    rw [← hc, h, neg_one_smul]

end Cone

open Matrix in
/-- **Among linear maps of the plane.** A linear map of the flat plane that undoes itself and
commutes with every turn about the axle is the identity or the half-turn. -/
theorem unique_collapse (M : Matrix (Fin 2) (Fin 2) ℝ)
    (hcomm : ∀ φ : ℝ, M * Polarity.rot φ = Polarity.rot φ * M) (hinv : M * M = 1) :
    M = 1 ∨ M = -1 := by
  obtain ⟨a, b, rfl⟩ := (Polarity.commute_rot_iff M).1 hcomm
  have e00 := congrFun (congrFun hinv 0) 0
  have e10 := congrFun (congrFun hinv 1) 0
  simp [Matrix.mul_apply, Fin.sum_univ_two] at e00 e10
  have hab : a * b = 0 := by linarith
  rcases mul_eq_zero.1 hab with ha | hb
  · exfalso
    subst ha
    nlinarith [sq_nonneg b]
  · subst hb
    have ha2 : a * a = 1 := by linarith
    have : (a - 1) * (a + 1) = 0 := by ring_nf; linarith
    rcases mul_eq_zero.1 this with h1 | h1
    · left
      have : a = 1 := by linarith
      subst this
      ext i j
      fin_cases i <;> fin_cases j <;> simp
    · right
      have : a = -1 := by linarith
      subst this
      ext i j
      fin_cases i <;> fin_cases j <;> simp

/-! ## Part D: the signal of a spinning axis -/

section Signal

/-- The half-turn about the axle as a measurable equivalence of places. -/
noncomputable def flipEquiv : Point ≃ᵐ Point where
  toFun := Polarity.flip
  invFun := Polarity.flip
  left_inv := Polarity.flip_flip
  right_inv := Polarity.flip_flip
  measurable_toFun := GapSelection.flip_measurePreserving.measurable
  measurable_invFun := GapSelection.flip_measurePreserving.measurable

/-- The side of a pole: the places that read positive along it. -/
def side (u : EuclideanSpace ℝ (Fin 2)) : Set Point := {p | 0 < Polarity.reading u p}

/-- The half-turn carries the side of a pole to the side of the opposite pole. -/
theorem flip_preimage_side (u : EuclideanSpace ℝ (Fin 2)) :
    Polarity.flip ⁻¹' side u = side (-u) := by
  ext p
  simp [side, Polarity.reading_flip, Polarity.reading_neg_pole]

/-- The signal of a field at a pole: the amount on the pole's side less the amount on the
opposite side. -/
noncomputable def signal (c : Point → ℝ) (u : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (∫ p in side u, c p) - ∫ p in side (-u), c p

/-- The opposite pole reads the opposite signal. -/
theorem signal_neg_pole (c : Point → ℝ) (u : EuclideanSpace ℝ (Fin 2)) :
    signal c (-u) = -signal c u := by
  unfold signal
  rw [neg_neg]
  ring

/-- The amount of the half-turned field on one side is the amount of the field on the other. -/
theorem setIntegral_fieldFlip (c : Point → ℝ) (u : EuclideanSpace ℝ (Fin 2)) :
    ∫ p in side u, GapSelection.fieldFlip c p = ∫ p in side (-u), c p := by
  have h := GapSelection.flip_measurePreserving.setIntegral_preimage_emb
    flipEquiv.measurableEmbedding c (side (-u))
  rw [flip_preimage_side, neg_neg] at h
  exact h

/-- **The half-turn of a field has the opposite signal at every orientation of the axis.** -/
theorem signal_fieldFlip (c : Point → ℝ) (u : EuclideanSpace ℝ (Fin 2)) :
    signal (GapSelection.fieldFlip c) u = -signal c u := by
  unfold signal
  rw [setIntegral_fieldFlip c u, setIntegral_fieldFlip c (-u), neg_neg]
  ring

/-- **A field that equals its own half-turn gives a null signal at every orientation.** -/
theorem signal_balanced (c : Point → ℝ) (h : GapSelection.fieldFlip c = c)
    (u : EuclideanSpace ℝ (Fin 2)) : signal c u = 0 := by
  have h1 := signal_fieldFlip c u
  rw [h] at h1
  linarith

/-- The kept part of any field gives a null signal. -/
theorem signal_kept_part_null (c : Point → ℝ) (u : EuclideanSpace ℝ (Fin 2)) :
    signal (c + GapSelection.fieldFlip c) u = 0 := by
  apply signal_balanced
  rw [map_add, GapSelection.fieldFlip_fieldFlip, add_comm]

/-- **The signal is read off the reversed part alone.** For an integrable field, the signal of
`c - fieldFlip c` is twice the signal of `c`. -/
theorem signal_reversed_part (c : Point → ℝ) (hc : Integrable c)
    (u : EuclideanSpace ℝ (Fin 2)) :
    signal (c - GapSelection.fieldFlip c) u = 2 * signal c u := by
  have hf : Integrable (GapSelection.fieldFlip c) := by
    show Integrable (c ∘ Polarity.flip) volume
    exact (GapSelection.flip_measurePreserving.integrable_comp_emb
      flipEquiv.measurableEmbedding).2 hc
  have h1 : ∀ s : Set Point, ∫ p in s, (c - GapSelection.fieldFlip c) p =
      (∫ p in s, c p) - ∫ p in s, GapSelection.fieldFlip c p := fun s =>
    integral_sub' hc.integrableOn hf.integrableOn
  unfold signal
  rw [h1, h1, setIntegral_fieldFlip c u, setIntegral_fieldFlip c (-u), neg_neg]
  ring

/-- A quantity that reverses under a half-turn of the axis and varies continuously vanishes at
some orientation. -/
theorem exists_zero_of_reverses (S : ℝ → ℝ) (hS : Continuous S) (h : ∀ a, S (a + π) = -S a) :
    ∃ a, S a = 0 := by
  have hπ : S π = -S 0 := by simpa using h 0
  rcases le_total (S 0) 0 with h0 | h0
  · have hmem : (0 : ℝ) ∈ Set.Icc (S 0) (S π) := ⟨h0, by rw [hπ]; linarith⟩
    obtain ⟨a, -, ha⟩ := intermediate_value_Icc pi_pos.le hS.continuousOn hmem
    exact ⟨a, ha⟩
  · have hmem : (0 : ℝ) ∈ Set.Icc (S π) (S 0) := ⟨by rw [hπ]; linarith, h0⟩
    obtain ⟨a, -, ha⟩ := intermediate_value_Icc' pi_pos.le hS.continuousOn hmem
    exact ⟨a, ha⟩

/-- **Spinning the axis finds an exact balance, if the signal varies continuously.** Let the
pole turn with the angle, a half-turn of the angle giving the opposite pole. If the signal varies
continuously with the angle (a hypothesis), at some orientation the signal is null. -/
theorem exists_balanced_pole (c : Point → ℝ) (u : ℝ → EuclideanSpace ℝ (Fin 2))
    (hu : ∀ a, u (a + π) = -u a) (hcont : Continuous fun a => signal c (u a)) :
    ∃ a, signal c (u a) = 0 :=
  exists_zero_of_reverses (fun a => signal c (u a)) hcont
    (fun a => by show signal c (u (a + π)) = -signal c (u a); rw [hu, signal_neg_pole])

/-- **The side of the tilt is not seen in the future gap** (a corollary joining
`signal_fieldFlip` and `GapSelection.futureGap_blind`). With a law of motion on fields that
commutes with the half-turn and a gap rule blind to it, a field and its half-turn have opposite
signals at every orientation and the same gap at every later moment. -/
theorem signal_sign_unseen (Φ : (Point → ℝ) → (Point → ℝ)) (G : (Point → ℝ) → ℝ)
    (hΦ : ∀ c, Φ (GapSelection.fieldFlip c) = GapSelection.fieldFlip (Φ c))
    (hG : ∀ c, G (GapSelection.fieldFlip c) = G c) (c : Point → ℝ)
    (u : EuclideanSpace ℝ (Fin 2)) (T : ℕ) :
    signal (GapSelection.fieldFlip c) u = -signal c u ∧
      GapSelection.futureGap Φ G T (GapSelection.fieldFlip c) =
        GapSelection.futureGap Φ G T c :=
  ⟨signal_fieldFlip c u,
    GapSelection.futureGap_blind (fun c => GapSelection.fieldFlip c) Φ G hΦ hG T c⟩

/-! ## Part E: opposition along an axis with no tilt -/

/-- The amount of the field weighted by the square of the reading along a pole. -/
noncomputable def spread (c : Point → ℝ) (u : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  ∫ p, c p * (Polarity.reading u p) ^ 2

/-- A pole and its opposite give the same spread: it belongs to the axis, not to one end. -/
theorem spread_neg_pole (c : Point → ℝ) (u : EuclideanSpace ℝ (Fin 2)) :
    spread c (-u) = spread c u := by
  unfold spread
  simp [Polarity.reading_neg_pole]

/-- **The spread is kept by the half-turn.** -/
theorem spread_fieldFlip (c : Point → ℝ) (u : EuclideanSpace ℝ (Fin 2)) :
    spread (GapSelection.fieldFlip c) u = spread c u := by
  unfold spread
  have h := GapSelection.flip_measurePreserving.integral_comp flipEquiv.measurableEmbedding
    (fun p => c p * (Polarity.reading u p) ^ 2)
  rw [← h]
  congr 1
  funext p
  show c (Polarity.flip p) * (Polarity.reading u p) ^ 2 =
    c (Polarity.flip p) * (Polarity.reading u (Polarity.flip p)) ^ 2
  rw [Polarity.reading_flip]
  ring

/-- A disturbance of the reversed kind has no spread along any axis. -/
theorem spread_reversed_null (b : Point → ℝ) (h : GapSelection.fieldFlip b = -b)
    (u : EuclideanSpace ℝ (Fin 2)) : spread b u = 0 := by
  have h1 := spread_fieldFlip b u
  rw [h] at h1
  have h2 : spread (-b) u = -spread b u := by
    unfold spread
    simp [integral_neg]
  linarith

/-! ## Part G: the moments of the density, every order -/

/-- The moment of order `k` of a density `c` along a pole `u`, with a weight `w`. -/
noncomputable def moment (c w : Point → ℝ) (u : EuclideanSpace ℝ (Fin 2)) (k : ℕ) : ℝ :=
  ∫ p, c p * w p * (Polarity.reading u p) ^ k

theorem neg_one_pow_mul_self (k : ℕ) : ((-1 : ℝ) ^ k) * (-1) ^ k = 1 := by
  rw [← mul_pow]
  simp

/-- The opposite pole gives the same moment times `(-1)^k`. -/
theorem moment_neg_pole (c w : Point → ℝ) (u : EuclideanSpace ℝ (Fin 2)) (k : ℕ) :
    moment c w (-u) k = (-1) ^ k * moment c w u k := by
  unfold moment
  rw [← integral_const_mul]
  congr 1
  funext p
  rw [Polarity.reading_neg_pole, neg_pow]
  ring

/-- **Along a pole, even moments are kept by the half-turn and odd moments are reversed.** The
weight is any function blind to the half-turn. (A moment whose integrand is not integrable reads
zero.) -/
theorem moment_fieldFlip (c w : Point → ℝ) (hw : ∀ p, w (Polarity.flip p) = w p)
    (u : EuclideanSpace ℝ (Fin 2)) (k : ℕ) :
    moment (GapSelection.fieldFlip c) w u k = (-1) ^ k * moment c w u k := by
  unfold moment
  have h := GapSelection.flip_measurePreserving.integral_comp flipEquiv.measurableEmbedding
    (fun p => c p * w p * (Polarity.reading u p) ^ k)
  rw [← h, ← integral_const_mul]
  congr 1
  funext p
  show c (Polarity.flip p) * w p * (Polarity.reading u p) ^ k =
    (-1) ^ k * (c (Polarity.flip p) * w (Polarity.flip p) *
      (Polarity.reading u (Polarity.flip p)) ^ k)
  rw [hw, Polarity.reading_flip, neg_pow]
  have e := neg_one_pow_mul_self k
  linear_combination (-(c (Polarity.flip p) * w p * (Polarity.reading u p) ^ k)) * e

/-- For a density equal to its own half-turn every moment of odd order along any pole is zero. -/
theorem moment_kept_odd_null (c w : Point → ℝ) (hw : ∀ p, w (Polarity.flip p) = w p)
    (h : GapSelection.fieldFlip c = c) (u : EuclideanSpace ℝ (Fin 2)) (k : ℕ) (hk : Odd k) :
    moment c w u k = 0 := by
  have h1 := moment_fieldFlip c w hw u k
  rw [h, hk.neg_one_pow] at h1
  linarith

/-- For a disturbance whose half-turn is its negative every moment of even order along any pole
is zero. -/
theorem moment_reversed_even_null (b w : Point → ℝ) (hw : ∀ p, w (Polarity.flip p) = w p)
    (h : GapSelection.fieldFlip b = -b) (u : EuclideanSpace ℝ (Fin 2)) (k : ℕ) (hk : Even k) :
    moment b w u k = 0 := by
  have h1 := moment_fieldFlip b w hw u k
  rw [h, hk.neg_one_pow, one_mul] at h1
  have h2 : moment (-b) w u k = -moment b w u k := by
    unfold moment
    simp [integral_neg]
  linarith

/-- **Each moment is read off one part of the density.** For an integrable moment of order `k`,
the moment of `c + (-1)^k • fieldFlip c` is twice the moment of `c`. That density is twice the
kept part of `c` when `k` is even and twice its reversed part when `k` is odd. -/
theorem moment_part (c w : Point → ℝ) (hw : ∀ p, w (Polarity.flip p) = w p)
    (u : EuclideanSpace ℝ (Fin 2)) (k : ℕ)
    (hc : Integrable (fun p => c p * w p * (Polarity.reading u p) ^ k)) :
    moment (c + ((-1 : ℝ) ^ k) • GapSelection.fieldFlip c) w u k = 2 * moment c w u k := by
  have e := neg_one_pow_mul_self k
  have h0 := (GapSelection.flip_measurePreserving.integrable_comp_emb
    flipEquiv.measurableEmbedding).2 hc
  have h1 := h0.const_mul ((-1 : ℝ) ^ k)
  have hfun : (fun p => GapSelection.fieldFlip c p * w p * (Polarity.reading u p) ^ k) =
      fun x => (-1 : ℝ) ^ k *
        ((fun p => c p * w p * (Polarity.reading u p) ^ k) ∘ flipEquiv) x := by
    funext p
    show c (Polarity.flip p) * w p * (Polarity.reading u p) ^ k =
      (-1) ^ k * (c (Polarity.flip p) * w (Polarity.flip p) *
        (Polarity.reading u (Polarity.flip p)) ^ k)
    rw [hw, Polarity.reading_flip, neg_pow]
    linear_combination (-(c (Polarity.flip p) * w p * (Polarity.reading u p) ^ k)) * e
  have hf : Integrable
      (fun p => GapSelection.fieldFlip c p * w p * (Polarity.reading u p) ^ k) := by
    rw [hfun]
    exact h1
  have hsplit : moment (c + ((-1 : ℝ) ^ k) • GapSelection.fieldFlip c) w u k =
      moment c w u k + (-1) ^ k * moment (GapSelection.fieldFlip c) w u k := by
    unfold moment
    rw [← integral_const_mul, ← integral_add hc (hf.const_mul _)]
    congr 1
    funext p
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  rw [hsplit, moment_fieldFlip c w hw u k, ← mul_assoc, e, one_mul]
  ring

/-- **The sign of every odd moment is not seen in the future gap** (a corollary joining
`moment_fieldFlip` and `GapSelection.futureGap_blind`). With a law on densities that commutes
with the half-turn and a gap rule blind to it, a density and its half-turn have the same gap at
every horizon, and every moment of odd order has changed sign. -/
theorem odd_moments_sign_unseen (Φ : (Point → ℝ) → (Point → ℝ)) (G : (Point → ℝ) → ℝ)
    (hΦ : ∀ c, Φ (GapSelection.fieldFlip c) = GapSelection.fieldFlip (Φ c))
    (hG : ∀ c, G (GapSelection.fieldFlip c) = G c) (c w : Point → ℝ)
    (hw : ∀ p, w (Polarity.flip p) = w p) (u : EuclideanSpace ℝ (Fin 2)) (k : ℕ) (hk : Odd k)
    (T : ℕ) :
    moment (GapSelection.fieldFlip c) w u k = -moment c w u k ∧
      GapSelection.futureGap Φ G T (GapSelection.fieldFlip c) =
        GapSelection.futureGap Φ G T c := by
  refine ⟨?_, GapSelection.futureGap_blind (fun c => GapSelection.fieldFlip c) Φ G hΦ hG T c⟩
  rw [moment_fieldFlip c w hw u k, hk.neg_one_pow]
  ring

/-! ## Part H: the gradient of the density -/

/-- The half-turn about the axle as a continuous linear map of places. -/
noncomputable def flipL : Point →L[ℝ] Point :=
  (-(ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2)))).prodMap (ContinuousLinearMap.id ℝ ℝ)

theorem flipL_apply (p : Point) : flipL p = Polarity.flip p := rfl

/-- **The gradient of the half-turned density.** If the density has a derivative at the
half-turned place, the half-turned density has one at the place: the same derivative composed
with the half-turn. -/
theorem gradient_fieldFlip (c : Point → ℝ) (c' : Point →L[ℝ] ℝ) (p : Point)
    (h : HasFDerivAt c c' (Polarity.flip p)) :
    HasFDerivAt (GapSelection.fieldFlip c) (c'.comp flipL) p := by
  have e : (Polarity.flip : Point → Point) = ⇑flipL := funext fun q => (flipL_apply q).symm
  have hfl : HasFDerivAt (Polarity.flip : Point → Point) flipL p := by
    rw [e]
    exact flipL.hasFDerivAt
  show HasFDerivAt (c ∘ (Polarity.flip : Point → Point)) (c'.comp flipL) p
  exact HasFDerivAt.comp p h hfl

/-- The rate of change along a fixed flat direction is reversed. -/
theorem gradient_flat_reversed (c' : Point →L[ℝ] ℝ) (v : EuclideanSpace ℝ (Fin 2)) :
    (c'.comp flipL) ((v, 0) : Point) = -c' ((v, 0) : Point) := by
  have h : flipL ((v, 0) : Point) = -((v, 0) : Point) := by
    rw [flipL_apply]
    exact Prod.ext rfl (by simp)
  show c' (flipL ((v, 0) : Point)) = _
  rw [h, map_neg]

/-- The rate of change along height is kept. -/
theorem gradient_height_kept (c' : Point →L[ℝ] ℝ) (t : ℝ) :
    (c'.comp flipL) ((0, t) : Point) = c' ((0, t) : Point) := by
  have h : flipL ((0, t) : Point) = ((0, t) : Point) := by
    rw [flipL_apply]
    exact Prod.ext (by simp) rfl
  show c' (flipL ((0, t) : Point)) = _
  rw [h]

/-- The rate of change going away from the axle: for the half-turned density at a place it is
the density's own rate going away from the axle at the half-turned place. This unfolds the
definition of the half-turn. -/
theorem gradient_outward_kept (c' : Point →L[ℝ] ℝ) (p : Point) :
    (c'.comp flipL) ((p.1, 0) : Point) = c' (((Polarity.flip p).1, 0) : Point) := rfl

end Signal

/-! ## Part F: the count at one pair -/

/-- **What the collapse erases at one pair.** If the two places of a pair carry amounts `p` and
`q`, the uncertainty before the collapse is the uncertainty after it plus `(p + q)` times the
binary entropy of the share `p / (p + q)`. -/
theorem pair_split (p q : ℝ) (hp : 0 ≤ p) (hq : 0 ≤ q) (hpq : 0 < p + q) :
    negMulLog p + negMulLog q = negMulLog (p + q) + (p + q) * binEntropy (p / (p + q)) := by
  rcases hp.eq_or_lt with rfl | hp'
  · simp
  rcases hq.eq_or_lt with rfl | hq'
  · have : p / p = 1 := div_self hp'.ne'
    simp [this]
  have hs : p + q ≠ 0 := hpq.ne'
  have h1 : 1 - p / (p + q) = q / (p + q) := by field_simp; ring
  unfold negMulLog binEntropy
  rw [h1, inv_div, inv_div, log_div hs hp'.ne', log_div hs hq'.ne']
  field_simp
  ring

/-- What is erased at a pair is at most one bit for each unit of amount there (the library's
bound on the binary entropy, scaled). -/
theorem pair_erased_le (p q : ℝ) (hpq : 0 ≤ p + q) :
    (p + q) * binEntropy (p / (p + q)) ≤ (p + q) * log 2 :=
  mul_le_mul_of_nonneg_left binEntropy_le_log_two hpq

/-- **That bound is reached at a pair when and only when the two amounts are equal.** -/
theorem pair_erased_eq_iff (p q : ℝ) (hpq : 0 < p + q) :
    (p + q) * binEntropy (p / (p + q)) = (p + q) * log 2 ↔ p = q := by
  rw [mul_right_inj' hpq.ne', binEntropy_eq_log_two, div_eq_iff hpq.ne']
  constructor <;> intro h <;> linarith

/-- Nothing is erased at a pair when and only when one of the two amounts is zero. -/
theorem pair_erased_zero_iff (p q : ℝ) (hpq : 0 < p + q) :
    (p + q) * binEntropy (p / (p + q)) = 0 ↔ p = 0 ∨ q = 0 := by
  have hne := hpq.ne'
  constructor
  · intro h
    rcases mul_eq_zero.1 h with h | h
    · exact absurd h hne
    · rcases binEntropy_eq_zero.1 h with h | h
      · rcases div_eq_zero_iff.1 h with h | h
        · exact Or.inl h
        · exact absurd h hne
      · have := (div_eq_one_iff_eq hne).1 h
        exact Or.inr (by linarith)
  · rintro (h | h)
    · subst h
      simp
    · subst h
      have hp : p ≠ 0 := (by linarith : (0 : ℝ) < p).ne'
      have : p / p = 1 := div_self hp
      simp [this]

/-- The share written with the tilt `s = (p - q) / (p + q)`. -/
theorem pair_share_tilt (p q : ℝ) (hpq : 0 < p + q) :
    p / (p + q) = (1 + (p - q) / (p + q)) / 2 := by
  field_simp
  ring

/-- What is erased depends only on the size of the tilt: opposite tilts erase the same (the
library's symmetry of the binary entropy, restated). -/
theorem pair_erased_tilt_even (s : ℝ) : binEntropy ((1 + -s) / 2) = binEntropy ((1 + s) / 2) := by
  have : (1 + -s) / 2 = 1 - (1 + s) / 2 := by ring
  rw [this, binEntropy_one_sub]

end ObeliskV1.Collapse
