import Mathlib
import ObeliskV6.Analysis.V3.Canon.Geometry

/-! **Carried into v6** from obelisk-v3 `lean/Mathlib/ObeliskMathlib/HalfTurn.lean` (Lean 4.34, Mathlib v4.34.0). Namespaces `Obelisk` and `ObeliskMathlib` are renamed `ObeliskV3` and `ObeliskV3M`; imports point here. Proofs unchanged except where the newer Mathlib and Lean needed a local fix. v3 has its own geometry (`ObeliskV6.Analysis.V3.Canon`); nothing here is stated on the primitives of `Obelisk/Primitives.lean`. Record labels such as `R-026` are v3's. -/


/-!
# The half-turn about the centerline: what the quotient and the merge by the half-turn erase

Nothing here is canon. This file restates and re-proves, on the current canon's terms, the
results of an old module that was never merged.

**Source.** Old repository, branch `claude/polarity-axes-488038`, tip `f528f63b`, file
`theory/proofs/lean/Obelisk/Collapse.lean`. Its statements are rewritten here; none of its
definitions is imported (the old modules it rested on, `Polarity`, `GapSelection`, `Residual`,
`StateLaw`, are not in this repository).

**How the objects are represented.**

* A place is a canon coordinate triple `Pt ℝ Real.Angle` (`Obelisk.Pt`, geometry 1.2): radius
  `r` and height `h` are real, and the angle `θ` is taken in `Real.Angle`, the reals modulo
  `2π`. So `θ + π + π = θ` holds exactly, and no representative in `[0, 2π)` is chosen.
* The half-turn sends `(r, θ, h)` to `(r, θ + π, h)`. It is a map of coordinates, like the
  canon's `swap`; no cell moves. On the centerline `r = 0` two coordinate triples name one
  point (geometry 2.5), so the file also uses the Euclidean position
  `(r cos θ, r sin θ, h)`, on which the half-turn is `(x, y, h) ↦ (-x, -y, h)`.
* A state read at one moment is a finite family of real weights at places: an index type `ι`
  (finite), weights `w : ι → ℝ` and places `pl : ι → Place`. Weights may be signed, so a
  disturbance of a density is covered too; the pair statements use nonnegative amounts. Its
  half-turn keeps the weights and half-turns the places. This is the atomic case of reference
  4.4 (a density with respect to counting measure). One statement is also given for a density on
  the circle, a `2π`-periodic real function.
* Angular moments about the centerline of order `k` are `∑ w cos(kθ)` and `∑ w sin(kθ)`.
  Reading moments along a pole `φ` of order `k` are `∑ w (r cos(θ - φ))^k`: the power of the
  reading along the pole. Any weight that depends only on radius and height can be folded into
  `w`, since the half-turn keeps both.

**What is proved, in plain words.**

Two different operations are kept apart. The **quotient** treats a whole configuration and its
half-turn as one point of a quotient space (Parts A, D). The **place merge** joins each place
with its own half-turn and adds their amounts (Part H); for a state, it carries the same
information as mixing the state with its half-turn at one half each (`mix_moments`).

* *Part A, the quotient.* For any map that undoes itself, treating a state and its image
  as one is two-to-one where the map moves the state and one-to-one where it does not; it
  cannot be undone; and a quantity can be computed on the quotient exactly when it is
  blind to the map (`survives_iff`).
* *Part B, on the cone.* The half-turn undoes itself and keeps radius, height, departure and
  being a cell. It fixes a Euclidean point exactly on the centerline
  (`halfTurn_fixes_point_iff`), so the quotient of positions is two-to-one off the centerline and
  one-to-one on it. A map of the flat directions that commutes with every turn and mirror about
  the centerline and keeps distance from it sends each direction to itself or its opposite
  (`ring_by_ring`). The choice between the two is made separately for each direction; nothing
  here says it is the same along a whole ring.
* *Part C, readings along a pole.* The reading along a pole is reversed by the half-turn and
  by turning the pole to its opposite; its size survives. Reading moments of order `k` pick up
  `(-1)^k` under either; so the signal (order one) reverses and the spread along an axis (order
  two) is kept.
* *Part D, angular moments.* The half-turn multiplies the angular moments of order `k` by
  `(-1)^k`: every even order is kept and every odd order reversed. An odd moment is kept only
  if it is zero. Mixing a state with its half-turn at one half each (the "0.5 probability")
  keeps exactly the even orders and sets every odd order to zero; two states mix to the same
  moments exactly when their even moments agree. The quotient of configurations keeps more:
  every even moment (`evenMoments_survive`) and every product of two odd moments
  (`oddProducts_survive`). Two configurations with the same image in the quotient have odd
  moments that agree up to one common sign, the same for every odd order
  (`odd_moments_common_sign`). A single odd moment survives the quotient only if it is zero for
  every configuration (`oddMoment_survives_iff`).
* *Part E, the axis.* The spread `∑ w cos²(θ - φ)` is the same at `φ` and `φ + π` and under the
  half-turn, and equals `(∑ w + c₂ cos 2φ + s₂ sin 2φ) / 2`, so it is fixed by the orders zero
  and two. When the second-order moment `(c₂, s₂)` is not zero the spread is largest at exactly
  two opposite directions `φ₀` and `φ₀ + π` (`axis_two_ends`): an axis with two ends and no
  preferred end. When it is zero the spread is the same in every direction.
* *Part F, a density on the circle.* The same parity for `∫₀^{2π} f(θ) cos(kθ) dθ` with `f`
  periodic.
* *Part G, the gradient.* For a density on Euclidean positions, the half-turned density has the
  derivative composed with the half-turn. Its directional derivatives (derivatives in a
  direction of space, at one moment; nothing here is a derivative in time) along fixed flat
  directions are reversed and the one along height is kept.
* *Part H, the place merge at one pair of opposite places.* With amounts `p` and `q` at a place
  and at its half-turn, the uncertainty before merging them is the uncertainty after plus `(p + q)`
  times the binary entropy of `p / (p + q)`. That erased amount is at most `(p + q) log 2`
  (one bit per unit of amount), reached exactly when `p = q`, zero exactly when one amount is
  zero, and depends only on the size of the tilt `(p - q)/(p + q)`. This measures the place
  merge (equivalently, the half-and-half mix), not the quotient of configurations.

**Not covered.** The old module's Part B (a law of motion commuting with the half-turn runs on
the quotient, the future gap at every horizon, raw change and normalizations), and the
corollaries `signal_sign_unseen` and `odd_moments_sign_unseen` that joined parity with the
future gap: these depend on a rule of change in time and are left out (rule 2). Its
`exists_balanced_pole` (spinning the axis finds a null signal, under an assumed continuity) is
left out: for finitely many weights the side signal is not continuous, and the continuity was a
bare hypothesis there. Its `unique_collapse` rested on the old `Polarity.rot` encoding;
`ring_by_ring` here is the general form. Its integral versions over the whole of space
(`moment_part` with integrability side conditions) are replaced by the finite-weight and circle
statements. No energy, no law of motion and no field equation is defined. The sum over all pairs
of a distribution (at most one bit in all) is not formalized.
-/

namespace ObeliskV3M.HalfTurn

open ObeliskV3 Real

set_option linter.unusedSectionVars false

/-! ## Part A: the quotient by a map that undoes itself -/

section Abstract

variable {X : Type*}

/-- Two states are taken as one when the second is the first or its image. -/
def paired (σ : X → X) (x y : X) : Prop := y = x ∨ y = σ x

private lemma paired_equivalence (σ : X → X) (hσ : ∀ x, σ (σ x) = x) :
    Equivalence (paired σ) where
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

/-- The quotient: states up to the map. -/
def Collapsed (σ : X → X) (hσ : ∀ x, σ (σ x) = x) : Type _ := Quotient (pairing σ hσ)

/-- The map to the quotient. -/
def collapse (σ : X → X) (hσ : ∀ x, σ (σ x) = x) (x : X) : Collapsed σ hσ :=
  Quotient.mk (pairing σ hσ) x

/-- Two states have the same image in the quotient exactly when one is the other or its image. -/
theorem collapse_eq_iff (σ : X → X) (hσ : ∀ x, σ (σ x) = x) (x y : X) :
    collapse σ hσ x = collapse σ hσ y ↔ y = x ∨ y = σ x :=
  ⟨fun h => Quotient.exact h, fun h => Quotient.sound h⟩

lemma collapse_image (σ : X → X) (hσ : ∀ x, σ (σ x) = x) (x : X) :
    collapse σ hσ (σ x) = collapse σ hσ x :=
  ((collapse_eq_iff σ hσ x (σ x)).2 (Or.inr rfl)).symm

/-- **The quotient map cannot be undone** as soon as the map moves one state. -/
theorem collapse_not_injective (σ : X → X) (hσ : ∀ x, σ (σ x) = x) (x : X) (hx : σ x ≠ x) :
    ¬ Function.Injective (collapse σ hσ) :=
  fun hinj => hx (hinj (collapse_image σ hσ x))

lemma fibre_eq (σ : X → X) (hσ : ∀ x, σ (σ x) = x) (x : X) :
    {y | collapse σ hσ y = collapse σ hσ x} = {x, σ x} := by
  ext y
  rw [Set.mem_ofPred_eq, eq_comm, collapse_eq_iff]
  simp

/-- Two-to-one where the map moves the state. -/
theorem fibre_two (σ : X → X) (hσ : ∀ x, σ (σ x) = x) (x : X) (hx : σ x ≠ x) :
    {y | collapse σ hσ y = collapse σ hσ x}.encard = 2 := by
  rw [fibre_eq]
  exact Set.encard_pair (Ne.symm hx)

/-- One-to-one where it does not. -/
theorem fibre_one (σ : X → X) (hσ : ∀ x, σ (σ x) = x) (x : X) (hx : σ x = x) :
    {y | collapse σ hσ y = collapse σ hσ x} = {x} := by
  rw [fibre_eq, hx]
  simp

/-- **What survives the quotient.** A quantity can be computed on the quotient exactly when the
quantity is blind to the map. So the quotient erases exactly the difference between a
state and its image, and nothing else. -/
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
    rw [h (σ x), h x, collapse_image]

end Abstract

/-! ## Part B: the half-turn on the cone -/

/-- A place: canon coordinates with real radius and height and an angle modulo `2π`. -/
abbrev Place := Pt ℝ Real.Angle

/-- The half-turn about the centerline: `(r, θ, h) ↦ (r, θ + π, h)`. -/
noncomputable def halfTurn (p : Place) : Place := ⟨p.r, p.θ + (π : Real.Angle), p.h⟩

/-- The half-turn undoes itself. -/
theorem halfTurn_halfTurn (p : Place) : halfTurn (halfTurn p) = p := by
  cases p
  simp [halfTurn, add_assoc, Real.Angle.coe_pi_add_coe_pi]

/-- The half-turn keeps radius, height and departure, and sends cells to cells and non-cells to
non-cells. -/
theorem halfTurn_keeps (p : Place) :
    (halfTurn p).r = p.r ∧ (halfTurn p).h = p.h ∧ departure (halfTurn p) = departure p ∧
      (IsCell (halfTurn p) ↔ IsCell p) :=
  ⟨rfl, rfl, rfl, Iff.rfl⟩

/-- The Euclidean position of a place, `(r cos θ, r sin θ, h)`. -/
noncomputable def pos (p : Place) : ℝ × ℝ × ℝ :=
  (p.r * Real.Angle.cos p.θ, p.r * Real.Angle.sin p.θ, p.h)

/-- The half-turn on Euclidean positions: `(x, y, h) ↦ (-x, -y, h)`. -/
def flipE (q : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ := (-q.1, -q.2.1, q.2.2)

lemma flipE_flipE (q : ℝ × ℝ × ℝ) : flipE (flipE q) = q := by
  simp [flipE]

/-- The half-turn of a place sits at the half-turned Euclidean position. -/
theorem pos_halfTurn (p : Place) : pos (halfTurn p) = flipE (pos p) := by
  simp [pos, halfTurn, flipE, Real.Angle.cos_add_pi, Real.Angle.sin_add_pi]

/-- **The half-turn fixes a point exactly on the centerline.** -/
theorem halfTurn_fixes_point_iff (p : Place) : pos (halfTurn p) = pos p ↔ p.r = 0 := by
  rw [pos_halfTurn]
  constructor
  · intro h
    simp only [flipE, pos, Prod.mk.injEq] at h
    obtain ⟨h1, h2, -⟩ := h
    by_contra hr
    have hc : Real.Angle.cos p.θ = 0 :=
      (mul_eq_zero.1 (by linarith : p.r * Real.Angle.cos p.θ = 0)).resolve_left hr
    have hs : Real.Angle.sin p.θ = 0 :=
      (mul_eq_zero.1 (by linarith : p.r * Real.Angle.sin p.θ = 0)).resolve_left hr
    have := Real.Angle.cos_sq_add_sin_sq p.θ
    rw [hc, hs] at this
    norm_num at this
  · intro h
    simp [flipE, pos, h]

/-- **Off the centerline the quotient map is two-to-one** on Euclidean positions. -/
theorem cone_fibre_two (q : ℝ × ℝ × ℝ) (hq : q.1 ≠ 0 ∨ q.2.1 ≠ 0) :
    {y | collapse flipE flipE_flipE y = collapse flipE flipE_flipE q}.encard = 2 := by
  refine fibre_two flipE flipE_flipE q ?_
  intro h
  simp only [flipE, Prod.ext_iff] at h
  obtain ⟨h1, h2, -⟩ := h
  rcases hq with hq | hq
  · exact hq (by linarith)
  · exact hq (by linarith)

/-- **On the centerline it is one-to-one.** -/
theorem cone_fibre_one (q : ℝ × ℝ × ℝ) (hq : q.1 = 0 ∧ q.2.1 = 0) :
    {y | collapse flipE flipE_flipE y = collapse flipE flipE_flipE q} = {q} := by
  refine fibre_one flipE flipE_flipE q ?_
  obtain ⟨q1, q2, q3⟩ := q
  simp only at hq
  simp [flipE, hq.1, hq.2]

/-- **Ring by ring: itself or its opposite.** A map of the flat directions that commutes with
every distance-keeping linear map (every turn and every mirror about the centerline) and keeps
distance from the centerline sends each vector `v` to `v` or to `-v`. The choice is pointwise:
it may differ from one vector to another. `f` is not assumed linear. -/
theorem ring_by_ring {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (f : E → E)
    (hcomm : ∀ (g : E ≃ₗᵢ[ℝ] E) (v : E), f (g v) = g (f v))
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

/-! ## Part C: readings along a pole -/

/-- The reading of a place along the pole at angle `φ`: `r cos(θ - φ)`. -/
noncomputable def reading (φ : Real.Angle) (p : Place) : ℝ := p.r * Real.Angle.cos (p.θ - φ)

lemma cos_sub_angle (a b : Real.Angle) :
    Real.Angle.cos (a - b) = Real.Angle.cos a * Real.Angle.cos b +
      Real.Angle.sin a * Real.Angle.sin b := by
  rw [sub_eq_add_neg, Real.Angle.cos_add, Real.Angle.cos_neg, Real.Angle.sin_neg]
  ring

/-- The reading is the projection of the Euclidean position onto the pole's direction. -/
theorem reading_eq_pos (φ : Real.Angle) (p : Place) :
    reading φ p = (pos p).1 * Real.Angle.cos φ + (pos p).2.1 * Real.Angle.sin φ := by
  simp only [reading, pos, cos_sub_angle]
  ring

/-- **A reading along a pole is erased, its size survives.** The half-turn reverses the reading
along every pole, and so does turning the pole to its opposite; the absolute value is kept by
the half-turn. -/
theorem reading_halfTurn (φ : Real.Angle) (p : Place) :
    reading φ (halfTurn p) = -reading φ p ∧ reading (φ + π) p = -reading φ p ∧
      |reading φ (halfTurn p)| = |reading φ p| := by
  have h1 : reading φ (halfTurn p) = -reading φ p := by
    simp only [reading, halfTurn]
    rw [add_sub_right_comm, Real.Angle.cos_add_pi]
    ring
  refine ⟨h1, ?_, by rw [h1, abs_neg]⟩
  simp only [reading]
  rw [sub_add_eq_sub_sub, Real.Angle.cos_sub_pi]
  ring

variable {ι : Type*} [Fintype ι]

/-- The reading moment of order `k` along the pole `φ`: `∑ w (r cos(θ - φ))^k`. -/
noncomputable def readingMoment (w : ι → ℝ) (pl : ι → Place) (φ : Real.Angle) (k : ℕ) : ℝ :=
  ∑ i, w i * reading φ (pl i) ^ k

/-- **Reading moments have parity `(-1)^k`**, both under the half-turn of the state and under
turning the pole to its opposite. -/
theorem readingMoment_parity (w : ι → ℝ) (pl : ι → Place) (φ : Real.Angle) (k : ℕ) :
    readingMoment w (halfTurn ∘ pl) φ k = (-1) ^ k * readingMoment w pl φ k ∧
      readingMoment w pl (φ + π) k = (-1) ^ k * readingMoment w pl φ k := by
  constructor
  · simp only [readingMoment, Function.comp_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [(reading_halfTurn _ _).1, neg_pow]
    ring
  · simp only [readingMoment, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [(reading_halfTurn _ _).2.1, neg_pow]
    ring

/-- **The signal reverses, the spread along an axis does not.** The signal (reading moment of
order one) of the half-turned state is the negative of the signal, and so is the signal at the
opposite pole; the spread along the axis (order two) is the same for the half-turned state and
for the opposite pole. -/
theorem signal_reverses_spread_kept (w : ι → ℝ) (pl : ι → Place) (φ : Real.Angle) :
    readingMoment w (halfTurn ∘ pl) φ 1 = -readingMoment w pl φ 1 ∧
      readingMoment w pl (φ + π) 1 = -readingMoment w pl φ 1 ∧
      readingMoment w (halfTurn ∘ pl) φ 2 = readingMoment w pl φ 2 ∧
      readingMoment w pl (φ + π) 2 = readingMoment w pl φ 2 := by
  obtain ⟨a1, b1⟩ := readingMoment_parity w pl φ 1
  obtain ⟨a2, b2⟩ := readingMoment_parity w pl φ 2
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp_all

/-! ## Part D: angular moments about the centerline -/

/-- The cosine moment of order `k` about the centerline: `∑ w cos(kθ)`. -/
noncomputable def cosMoment (w : ι → ℝ) (pl : ι → Place) (k : ℕ) : ℝ :=
  ∑ i, w i * Real.Angle.cos (k • (pl i).θ)

/-- The sine moment of order `k` about the centerline: `∑ w sin(kθ)`. -/
noncomputable def sinMoment (w : ι → ℝ) (pl : ι → Place) (k : ℕ) : ℝ :=
  ∑ i, w i * Real.Angle.sin (k • (pl i).θ)

lemma nsmul_pi_cos_sin (k : ℕ) (a : Real.Angle) :
    Real.Angle.cos (k • (a + π)) = (-1) ^ k * Real.Angle.cos (k • a) ∧
      Real.Angle.sin (k • (a + π)) = (-1) ^ k * Real.Angle.sin (k • a) := by
  rw [smul_add, ← Real.Angle.coe_nsmul, nsmul_eq_mul, Real.Angle.cos_add, Real.Angle.sin_add,
    Real.Angle.cos_coe, Real.Angle.sin_coe, Real.cos_nat_mul_pi, Real.sin_nat_mul_pi]
  constructor <;> ring

/-- **The half-turn multiplies the angular moments of order `k` by `(-1)^k`.** -/
theorem angularMoment_halfTurn (w : ι → ℝ) (pl : ι → Place) (k : ℕ) :
    cosMoment w (halfTurn ∘ pl) k = (-1) ^ k * cosMoment w pl k ∧
      sinMoment w (halfTurn ∘ pl) k = (-1) ^ k * sinMoment w pl k := by
  constructor
  · simp only [cosMoment, Function.comp_apply, halfTurn, (nsmul_pi_cos_sin _ _).1,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  · simp only [sinMoment, Function.comp_apply, halfTurn, (nsmul_pi_cos_sin _ _).2,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring

/-- **Every even order is kept and every odd order reversed.** -/
theorem even_kept_odd_reversed (w : ι → ℝ) (pl : ι → Place) (k : ℕ) :
    (Even k → cosMoment w (halfTurn ∘ pl) k = cosMoment w pl k ∧
        sinMoment w (halfTurn ∘ pl) k = sinMoment w pl k) ∧
      (Odd k → cosMoment w (halfTurn ∘ pl) k = -cosMoment w pl k ∧
        sinMoment w (halfTurn ∘ pl) k = -sinMoment w pl k) := by
  obtain ⟨hc, hs⟩ := angularMoment_halfTurn w pl k
  refine ⟨fun hk => ?_, fun hk => ?_⟩
  · rw [hc, hs, hk.neg_one_pow, one_mul, one_mul]
    exact ⟨rfl, rfl⟩
  · rw [hc, hs, hk.neg_one_pow, neg_one_mul, neg_one_mul]
    exact ⟨rfl, rfl⟩

/-- An odd moment is kept by the half-turn exactly when it is zero. -/
theorem odd_kept_iff_zero (w : ι → ℝ) (pl : ι → Place) (k : ℕ) (hk : Odd k) :
    (cosMoment w (halfTurn ∘ pl) k = cosMoment w pl k ↔ cosMoment w pl k = 0) ∧
      (sinMoment w (halfTurn ∘ pl) k = sinMoment w pl k ↔ sinMoment w pl k = 0) := by
  obtain ⟨hc, hs⟩ := (even_kept_odd_reversed w pl k).2 hk
  rw [hc, hs]
  constructor <;> constructor <;> intro h <;> linarith

/-- The weights of the state mixed with its half-turn at one half each. -/
noncomputable def mixW (w : ι → ℝ) : ι ⊕ ι → ℝ := Sum.elim (fun i => w i / 2) (fun i => w i / 2)

/-- The places of the state mixed with its half-turn: each place and its half-turn. -/
noncomputable def mixPl (pl : ι → Place) : ι ⊕ ι → Place := Sum.elim pl (halfTurn ∘ pl)

/-- **Mixing a state with its half-turn at one half each keeps exactly the even part.** Its
angular moments of even order are those of the state, and those of odd order are zero. -/
theorem mix_moments (w : ι → ℝ) (pl : ι → Place) (k : ℕ) :
    cosMoment (mixW w) (mixPl pl) k = (if Even k then cosMoment w pl k else 0) ∧
      sinMoment (mixW w) (mixPl pl) k = (if Even k then sinMoment w pl k else 0) := by
  have hsplitc : cosMoment (mixW w) (mixPl pl) k =
      (cosMoment w pl k + cosMoment w (halfTurn ∘ pl) k) / 2 := by
    simp only [cosMoment, mixW, mixPl, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr]
    rw [add_div, Finset.sum_div, Finset.sum_div]
    congr 1 <;> refine Finset.sum_congr rfl fun i _ => ?_ <;> ring
  have hsplits : sinMoment (mixW w) (mixPl pl) k =
      (sinMoment w pl k + sinMoment w (halfTurn ∘ pl) k) / 2 := by
    simp only [sinMoment, mixW, mixPl, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr]
    rw [add_div, Finset.sum_div, Finset.sum_div]
    congr 1 <;> refine Finset.sum_congr rfl fun i _ => ?_ <;> ring
  rw [hsplitc, hsplits]
  obtain ⟨he, ho⟩ := even_kept_odd_reversed w pl k
  by_cases hk : Even k
  · obtain ⟨h1, h2⟩ := he hk
    simp only [h1, h2, hk, ↓reduceIte]
    constructor <;> ring
  · obtain ⟨h1, h2⟩ := ho (Nat.not_even_iff_odd.1 hk)
    simp only [h1, h2, hk, ↓reduceIte]
    constructor <;> ring

/-- **Two states mix to the same moments exactly when their even moments agree.** -/
theorem mix_moments_eq_iff {κ : Type*} [Fintype κ] (w : ι → ℝ) (pl : ι → Place)
    (w' : κ → ℝ) (pl' : κ → Place) :
    (∀ k, cosMoment (mixW w) (mixPl pl) k = cosMoment (mixW w') (mixPl pl') k ∧
        sinMoment (mixW w) (mixPl pl) k = sinMoment (mixW w') (mixPl pl') k) ↔
      (∀ k, Even k → cosMoment w pl k = cosMoment w' pl' k ∧
        sinMoment w pl k = sinMoment w' pl' k) := by
  constructor
  · intro h k hk
    obtain ⟨h1, h2⟩ := h k
    simp only [(mix_moments w pl k).1, (mix_moments w' pl' k).1, hk, ↓reduceIte] at h1
    simp only [(mix_moments w pl k).2, (mix_moments w' pl' k).2, hk, ↓reduceIte] at h2
    exact ⟨h1, h2⟩
  · intro h k
    rw [(mix_moments w pl k).1, (mix_moments w' pl' k).1, (mix_moments w pl k).2,
      (mix_moments w' pl' k).2]
    by_cases hk : Even k
    · simp only [hk, ↓reduceIte]
      exact h k hk
    · simp [hk]

/-- **Products of moments whose orders add to an even number are blind to the half-turn.** In
particular the product of any two odd moments is. This is invariance under the half-turn; that
such products descend to the quotient is `oddProducts_survive`. -/
theorem even_product_kept (w : ι → ℝ) (pl : ι → Place) (j k : ℕ) (hjk : Even (j + k)) :
    cosMoment w (halfTurn ∘ pl) j * cosMoment w (halfTurn ∘ pl) k =
        cosMoment w pl j * cosMoment w pl k ∧
      cosMoment w (halfTurn ∘ pl) j * sinMoment w (halfTurn ∘ pl) k =
        cosMoment w pl j * sinMoment w pl k ∧
      sinMoment w (halfTurn ∘ pl) j * sinMoment w (halfTurn ∘ pl) k =
        sinMoment w pl j * sinMoment w pl k := by
  obtain ⟨cj, sj⟩ := angularMoment_halfTurn w pl j
  obtain ⟨ck, sk⟩ := angularMoment_halfTurn w pl k
  have e : ((-1 : ℝ) ^ j) * (-1) ^ k = 1 := by rw [← pow_add, hjk.neg_one_pow]
  rw [cj, sj, ck, sk]
  refine ⟨?_, ?_, ?_⟩
  · linear_combination (cosMoment w pl j * cosMoment w pl k) * e
  · linear_combination (cosMoment w pl j * sinMoment w pl k) * e
  · linear_combination (sinMoment w pl j * sinMoment w pl k) * e

/-- The half-turn of a configuration of places, which undoes itself. -/
noncomputable def halfTurnConfig (pl : ι → Place) : ι → Place := halfTurn ∘ pl

lemma halfTurnConfig_involutive (pl : ι → Place) : halfTurnConfig (halfTurnConfig pl) = pl := by
  funext i
  exact halfTurn_halfTurn (pl i)

/-- **The even moments survive the quotient of configurations.** For fixed weights,
there is a function on the quotient of configurations giving every even angular moment
of every configuration. -/
theorem evenMoments_survive (w : ι → ℝ) :
    ∃ F : Collapsed (halfTurnConfig (ι := ι)) halfTurnConfig_involutive → (ℕ → ℝ × ℝ),
      ∀ pl, (fun k => (cosMoment w pl (2 * k), sinMoment w pl (2 * k))) =
        F (collapse halfTurnConfig halfTurnConfig_involutive pl) := by
  refine (survives_iff halfTurnConfig halfTurnConfig_involutive _).1 ?_
  intro pl
  funext k
  obtain ⟨h1, h2⟩ := (even_kept_odd_reversed w pl (2 * k)).1 (even_two_mul k)
  exact Prod.ext h1 h2

/-- **An odd moment survives the quotient only if it is zero everywhere.** For fixed
weights and an odd order `k`, the cosine moment of order `k` can be computed on the quotient of
configurations exactly when it is zero for every configuration. -/
theorem oddMoment_survives_iff (w : ι → ℝ) (k : ℕ) (hk : Odd k) :
    (∃ F : Collapsed (halfTurnConfig (ι := ι)) halfTurnConfig_involutive → ℝ,
      ∀ pl, cosMoment w pl k = F (collapse halfTurnConfig halfTurnConfig_involutive pl)) ↔
      ∀ pl, cosMoment w pl k = 0 := by
  rw [← survives_iff]
  exact forall_congr' fun pl => (odd_kept_iff_zero w pl k hk).1

/-- **Products of two odd moments survive the quotient.** For fixed weights there is a function
on the quotient of configurations giving, for all `j` and `k`, the products of the moments of
odd orders `2j+1` and `2k+1` (cosine with cosine, cosine with sine, sine with sine). -/
theorem oddProducts_survive (w : ι → ℝ) :
    ∃ F : Collapsed (halfTurnConfig (ι := ι)) halfTurnConfig_involutive → (ℕ → ℕ → ℝ × ℝ × ℝ),
      ∀ pl, (fun j k => (cosMoment w pl (2 * j + 1) * cosMoment w pl (2 * k + 1),
          cosMoment w pl (2 * j + 1) * sinMoment w pl (2 * k + 1),
          sinMoment w pl (2 * j + 1) * sinMoment w pl (2 * k + 1))) =
        F (collapse halfTurnConfig halfTurnConfig_involutive pl) := by
  refine (survives_iff halfTurnConfig halfTurnConfig_involutive _).1 ?_
  intro pl
  funext j k
  have hjk : Even (2 * j + 1 + (2 * k + 1)) := ⟨j + k + 1, by ring⟩
  obtain ⟨h1, h2, h3⟩ := even_product_kept w pl (2 * j + 1) (2 * k + 1) hjk
  simp only [halfTurnConfig]
  rw [h1, h2, h3]

/-- **Odd moments agree up to one common sign.** If two configurations have the same image in
the quotient, there is one sign `ε`, either `1` or `-1`, such that every odd-order cosine and
sine moment of the second is `ε` times that of the first. -/
theorem odd_moments_common_sign (w : ι → ℝ) (pl pl' : ι → Place)
    (h : collapse halfTurnConfig halfTurnConfig_involutive pl =
      collapse halfTurnConfig halfTurnConfig_involutive pl') :
    ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧ ∀ k, Odd k →
      cosMoment w pl' k = ε * cosMoment w pl k ∧ sinMoment w pl' k = ε * sinMoment w pl k := by
  rcases (collapse_eq_iff _ _ pl pl').1 h with rfl | rfl
  · exact ⟨1, Or.inl rfl, fun k _ => ⟨(one_mul _).symm, (one_mul _).symm⟩⟩
  · refine ⟨-1, Or.inr rfl, fun k hk => ?_⟩
    obtain ⟨h1, h2⟩ := (even_kept_odd_reversed w pl k).2 hk
    exact ⟨by rw [neg_one_mul]; exact h1, by rw [neg_one_mul]; exact h2⟩

/-! ## Part E: the second order defines an axis with two ends -/

/-- The spread of the state along the axis at angle `φ`: `∑ w cos²(θ - φ)`. -/
noncomputable def axialSpread (w : ι → ℝ) (pl : ι → Place) (φ : Real.Angle) : ℝ :=
  ∑ i, w i * Real.Angle.cos ((pl i).θ - φ) ^ 2

/-- **No preferred end, and kept by the half-turn.** The spread is the same at `φ` and at
`φ + π`, and the same for the state and its half-turn. -/
theorem axialSpread_symm (w : ι → ℝ) (pl : ι → Place) (φ : Real.Angle) :
    axialSpread w pl (φ + π) = axialSpread w pl φ ∧
      axialSpread w (halfTurn ∘ pl) φ = axialSpread w pl φ := by
  constructor
  · simp only [axialSpread, sub_add_eq_sub_sub, Real.Angle.cos_sub_pi, neg_sq]
  · simp only [axialSpread, Function.comp_apply, halfTurn, add_sub_right_comm,
      Real.Angle.cos_add_pi, neg_sq]

lemma two_cos_sq_sub (a b : Real.Angle) :
    2 * Real.Angle.cos (a - b) ^ 2 = 1 + Real.Angle.cos ((2 : ℕ) • a) * Real.Angle.cos ((2 : ℕ) • b) +
      Real.Angle.sin ((2 : ℕ) • a) * Real.Angle.sin ((2 : ℕ) • b) := by
  induction a using Real.Angle.induction_on with
  | _ x =>
  induction b using Real.Angle.induction_on with
  | _ y =>
  rw [← Real.Angle.coe_sub, ← Real.Angle.coe_nsmul, ← Real.Angle.coe_nsmul, Real.Angle.cos_coe,
    Real.Angle.cos_coe, Real.Angle.cos_coe, Real.Angle.sin_coe, Real.Angle.sin_coe, nsmul_eq_mul,
    nsmul_eq_mul]
  have h1 := Real.cos_sub (2 * x) (2 * y)
  have h2 : 2 * x - 2 * y = 2 * (x - y) := by ring
  rw [h2, Real.cos_two_mul] at h1
  push_cast
  linarith

/-- **The spread is fixed by the orders zero and two.**
`2 · spread(φ) = ∑ w + c₂ cos 2φ + s₂ sin 2φ`. -/
theorem axialSpread_formula (w : ι → ℝ) (pl : ι → Place) (φ : Real.Angle) :
    2 * axialSpread w pl φ = (∑ i, w i) + cosMoment w pl 2 * Real.Angle.cos ((2 : ℕ) • φ) +
      sinMoment w pl 2 * Real.Angle.sin ((2 : ℕ) • φ) := by
  simp only [axialSpread, cosMoment, sinMoment, Finset.mul_sum, Finset.sum_mul,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have := two_cos_sq_sub (pl i).θ φ
  linear_combination (w i) * this

/-- When the second-order moment is zero, the spread is the same along every axis. -/
theorem axialSpread_const (w : ι → ℝ) (pl : ι → Place) (hc : cosMoment w pl 2 = 0)
    (hs : sinMoment w pl 2 = 0) (φ ψ : Real.Angle) : axialSpread w pl φ = axialSpread w pl ψ := by
  have h1 := axialSpread_formula w pl φ
  have h2 := axialSpread_formula w pl ψ
  rw [hc, hs] at h1 h2
  linarith

lemma angle_eq_of_cos_sin {a b : Real.Angle} (hc : Real.Angle.cos a = Real.Angle.cos b)
    (hs : Real.Angle.sin a = Real.Angle.sin b) : a = b := by
  rcases Real.Angle.cos_eq_iff_eq_or_eq_neg.1 hc with h | h
  · exact h
  rcases Real.Angle.sin_eq_iff_eq_or_add_eq_pi.1 hs with h' | h'
  · exact h'
  rw [h, neg_add_cancel] at h'
  exact absurd h'.symm Real.Angle.pi_ne_zero

/-- **The second-order moment defines an axis with two ends and no preferred end.** If the
second-order moment `(c₂, s₂)` is not zero, there is a direction `φ₀` such that the spread is
largest at `φ₀`, and a direction gives that largest spread exactly when it is `φ₀` or the
opposite direction `φ₀ + π`. -/
theorem axis_two_ends (w : ι → ℝ) (pl : ι → Place)
    (h : cosMoment w pl 2 ≠ 0 ∨ sinMoment w pl 2 ≠ 0) :
    ∃ φ₀ : Real.Angle, (∀ φ, axialSpread w pl φ ≤ axialSpread w pl φ₀) ∧
      ∀ φ, (axialSpread w pl φ = axialSpread w pl φ₀ ↔ φ = φ₀ ∨ φ = φ₀ + π) := by
  set c := cosMoment w pl 2
  set s := sinMoment w pl 2
  set z : ℂ := ⟨c, s⟩
  have hz : z ≠ 0 := by
    intro hz0
    have hre : c = 0 := congrArg Complex.re hz0
    have him : s = 0 := congrArg Complex.im hz0
    rcases h with h | h
    · exact h hre
    · exact h him
  set R := ‖z‖
  have hR : 0 < R := norm_pos_iff.2 hz
  have hR2 : R ^ 2 = c ^ 2 + s ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    ring
  set α : Real.Angle := ((Complex.arg z : ℝ) : Real.Angle)
  have hcα : Real.Angle.cos α * R = c := by
    rw [Real.Angle.cos_coe, mul_comm]
    exact Complex.norm_mul_cos_arg z
  have hsα : Real.Angle.sin α * R = s := by
    rw [Real.Angle.sin_coe, mul_comm]
    exact Complex.norm_mul_sin_arg z
  set φ₀ : Real.Angle := ((Complex.arg z / 2 : ℝ) : Real.Angle)
  have h2φ₀ : (2 : ℕ) • φ₀ = α := by
    rw [← Real.Angle.coe_nsmul, nsmul_eq_mul]
    congr 1
    push_cast
    ring
  -- the key bound: `c cos x + s sin x ≤ R`, with equality exactly at `x = α`
  have key : ∀ x : Real.Angle, c * Real.Angle.cos x + s * Real.Angle.sin x ≤ R ∧
      (c * Real.Angle.cos x + s * Real.Angle.sin x = R ↔ x = α) := by
    intro x
    have hu := Real.Angle.cos_sq_add_sin_sq x
    have hsq : (c - R * Real.Angle.cos x) ^ 2 + (s - R * Real.Angle.sin x) ^ 2 =
        2 * R * (R - (c * Real.Angle.cos x + s * Real.Angle.sin x)) := by
      linear_combination (-1 : ℝ) * hR2 + R ^ 2 * hu
    have hnn : 0 ≤ 2 * R * (R - (c * Real.Angle.cos x + s * Real.Angle.sin x)) := by
      rw [← hsq]; positivity
    refine ⟨?_, ⟨fun heq => ?_, fun hx => ?_⟩⟩
    · have := nonneg_of_mul_nonneg_right (by linarith : 0 ≤ (2 * R) *
        (R - (c * Real.Angle.cos x + s * Real.Angle.sin x))) (by linarith : (0 : ℝ) < 2 * R)
      linarith
    · have h0 : (c - R * Real.Angle.cos x) ^ 2 + (s - R * Real.Angle.sin x) ^ 2 = 0 := by
        rw [hsq, heq, sub_self, mul_zero]
      have e1 := sq_nonneg (c - R * Real.Angle.cos x)
      have e2 := sq_nonneg (s - R * Real.Angle.sin x)
      have ha : c - R * Real.Angle.cos x = 0 := pow_eq_zero_iff two_ne_zero |>.1 (by linarith)
      have hb : s - R * Real.Angle.sin x = 0 := pow_eq_zero_iff two_ne_zero |>.1 (by linarith)
      refine angle_eq_of_cos_sin ?_ ?_
      · exact mul_right_cancel₀ hR.ne' (by linarith)
      · exact mul_right_cancel₀ hR.ne' (by linarith)
    · rw [hx, ← hcα, ← hsα]
      have := Real.Angle.cos_sq_add_sin_sq α
      linear_combination R * this
  have hform : ∀ φ, 2 * axialSpread w pl φ = (∑ i, w i) + c * Real.Angle.cos ((2 : ℕ) • φ) +
      s * Real.Angle.sin ((2 : ℕ) • φ) := axialSpread_formula w pl
  have hmax : 2 * axialSpread w pl φ₀ = (∑ i, w i) + R := by
    rw [hform, h2φ₀]
    linarith [((key α).2).2 rfl]
  refine ⟨φ₀, fun φ => ?_, fun φ => ?_⟩
  · have h1 := hform φ
    have h2 := (key ((2 : ℕ) • φ)).1
    linarith
  · have h1 := hform φ
    rw [← Real.Angle.two_nsmul_eq_iff, h2φ₀, ← (key _).2]
    constructor <;> intro hh <;> linarith

/-! ## Part F: a density on the circle -/

set_option maxHeartbeats 1600000 in
/-- **On the circle too, the half-turn multiplies the cosine moment of order `k` by `(-1)^k`.**
For a `2π`-periodic density `f` of the angle, `∫₀^{2π} f(θ + π) cos(kθ) dθ` is `(-1)^k` times
`∫₀^{2π} f(θ) cos(kθ) dθ`. The statement needs no integrability hypothesis; it has content
where the integral exists. -/
theorem circle_cosMoment_halfTurn (f : ℝ → ℝ) (hf : Function.Periodic f (2 * π)) (k : ℕ) :
    ∫ x in (0 : ℝ)..(2 * π), f (x + π) * Real.cos (k * x) =
      (-1) ^ k * ∫ x in (0 : ℝ)..(2 * π), f x * Real.cos (k * x) := by
  set g : ℝ → ℝ := fun x => f x * Real.cos (k * (x - π))
  have hg : Function.Periodic g (2 * π) := by
    intro x
    simp only [g]
    rw [hf x]
    congr 1
    have : (k : ℝ) * (x + 2 * π - π) = k * (x - π) + k * (2 * π) := by ring
    rw [this, Real.cos_add_nat_mul_two_pi]
  have h1 : (fun x => f (x + π) * Real.cos (k * x)) = fun x => g (x + π) := by
    funext x
    simp only [g, add_sub_cancel_right]
  rw [h1, intervalIntegral.integral_comp_add_right g π]
  have h2 := hg.intervalIntegral_add_eq π 0
  rw [zero_add] at h2
  rw [zero_add, show 2 * π + π = π + 2 * π by ring, h2, ← intervalIntegral.integral_const_mul]
  congr 1
  funext x
  simp only [g]
  have : (k : ℝ) * (x - π) = k * x - k * π := by ring
  rw [this, Real.cos_sub, Real.cos_nat_mul_pi, Real.sin_nat_mul_pi]
  ring

/-! ## Part G: the gradient of a density -/

/-- The half-turn on Euclidean positions as a continuous linear map. -/
noncomputable def flipL : (ℝ × ℝ × ℝ) →L[ℝ] (ℝ × ℝ × ℝ) :=
  (-(ContinuousLinearMap.id ℝ ℝ)).prodMap
    ((-(ContinuousLinearMap.id ℝ ℝ)).prodMap (ContinuousLinearMap.id ℝ ℝ))

lemma flipL_apply (q : ℝ × ℝ × ℝ) : flipL q = flipE q := rfl

/-- **The gradient of the half-turned density.** If a density `F` of Euclidean position has a
derivative `F'` at the half-turned position, the half-turned density has the derivative
`F'` composed with the half-turn at the position. -/
theorem gradient_halfTurn (F : ℝ × ℝ × ℝ → ℝ) (F' : (ℝ × ℝ × ℝ) →L[ℝ] ℝ) (q : ℝ × ℝ × ℝ)
    (h : HasFDerivAt F F' (flipE q)) : HasFDerivAt (F ∘ flipE) (F'.comp flipL) q := by
  have e : flipE = ⇑flipL := funext fun q => (flipL_apply q).symm
  rw [e] at h ⊢
  exact h.comp q flipL.hasFDerivAt

/-- **Directional derivatives along flat directions are reversed, along height kept.** These
are derivatives in a direction of space at one moment, not in time. For the derivative composed
with the half-turn, its value on any flat direction `(v₁, v₂, 0)` is the negative of the
original, and its value on the height direction `(0, 0, t)` is the original. -/
theorem gradient_flat_reversed_height_kept (F' : (ℝ × ℝ × ℝ) →L[ℝ] ℝ) (v₁ v₂ t : ℝ) :
    (F'.comp flipL) (v₁, v₂, 0) = -F' (v₁, v₂, 0) ∧ (F'.comp flipL) (0, 0, t) = F' (0, 0, t) := by
  constructor
  · rw [ContinuousLinearMap.comp_apply, flipL_apply, ← map_neg]
    all_goals (try congr 1) <;> (try simp [flipE])
  · rw [ContinuousLinearMap.comp_apply, flipL_apply]
    all_goals (try congr 1) <;> (try simp [flipE])

/-! ## Part H: the place merge at one pair of opposite places

Here a place is merged with its own half-turn and their amounts are added. This is the place
merge, which carries the same information as the half-and-half mix of Part D; it is not the
quotient of configurations of Parts A and D. -/

/-- **What the place merge erases at one pair.** If a place and its half-turn carry amounts
`p` and `q`, the uncertainty before merging them is the uncertainty after plus `(p + q)`
times the binary entropy of the share `p / (p + q)`. -/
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

/-- **At most one bit per unit of amount, exactly one when the two amounts are equal.** The
erased amount is at most `(p + q) log 2`, and equals it exactly when `p = q`. -/
theorem pair_erased_le_eq_iff (p q : ℝ) (hpq : 0 < p + q) :
    (p + q) * binEntropy (p / (p + q)) ≤ (p + q) * log 2 ∧
      ((p + q) * binEntropy (p / (p + q)) = (p + q) * log 2 ↔ p = q) := by
  refine ⟨mul_le_mul_of_nonneg_left binEntropy_le_log_two hpq.le, ?_⟩
  rw [mul_right_inj' hpq.ne', binEntropy_eq_log_two, div_eq_iff hpq.ne']
  constructor <;> intro h <;> linarith

/-- **Nothing is erased at a pair exactly when one of the two amounts is zero.** -/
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

/-- **What is erased depends only on the size of the tilt.** The share is `(1 + s)/2` with tilt
`s = (p - q)/(p + q)`, and opposite tilts erase the same amount. -/
theorem pair_erased_tilt (p q : ℝ) (hpq : 0 < p + q) (s : ℝ) :
    p / (p + q) = (1 + (p - q) / (p + q)) / 2 ∧
      binEntropy ((1 + -s) / 2) = binEntropy ((1 + s) / 2) := by
  refine ⟨by field_simp; ring, ?_⟩
  have : (1 + -s) / 2 = 1 - (1 + s) / 2 := by ring
  rw [this, binEntropy_one_sub]

end ObeliskV3M.HalfTurn

#print axioms ObeliskV3M.HalfTurn.survives_iff
#print axioms ObeliskV3M.HalfTurn.halfTurn_fixes_point_iff
#print axioms ObeliskV3M.HalfTurn.angularMoment_halfTurn
#print axioms ObeliskV3M.HalfTurn.mix_moments
#print axioms ObeliskV3M.HalfTurn.even_product_kept
#print axioms ObeliskV3M.HalfTurn.oddProducts_survive
#print axioms ObeliskV3M.HalfTurn.odd_moments_common_sign
#print axioms ObeliskV3M.HalfTurn.oddMoment_survives_iff
#print axioms ObeliskV3M.HalfTurn.axis_two_ends
#print axioms ObeliskV3M.HalfTurn.signal_reverses_spread_kept
#print axioms ObeliskV3M.HalfTurn.circle_cosMoment_halfTurn
#print axioms ObeliskV3M.HalfTurn.pair_split
