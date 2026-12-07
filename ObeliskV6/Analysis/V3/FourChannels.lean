import Mathlib
import ObeliskV6.Analysis.V3.GapSelection
import ObeliskV6.Analysis.V3.ConeMirror
import ObeliskV6.Analysis.V3.MirrorMeasure

/-! **Carried into v6** from obelisk-v3 `lean/Mathlib/ObeliskMathlib/FourChannels.lean` (Lean 4.34, Mathlib v4.34.0). Namespaces `Obelisk` and `ObeliskMathlib` are renamed `ObeliskV3` and `ObeliskV3M`; imports point here. Proofs unchanged except where the newer Mathlib and Lean needed a local fix. v3 has its own geometry (`ObeliskV6.Analysis.V3.Canon`); nothing here is stated on the primitives of `Obelisk/Primitives.lean`. Record labels such as `R-026` are v3's. -/


/-!
# Four channels of two commuting involutions

Nothing here is canon. The algebra is the part of `StrandedV1/FourChannels.lean` that does not
need the v1 place encoding.

Two linear involutions `S` and `R` that commute give four projectors
`chan S R ε η = ¼ (I + ε S)(I + η R)` for `ε, η ∈ {+1, −1}`. They sum to the identity, are
idempotent, and kill each other.

They are orthogonal for an inner product when `S` and `R` are self-adjoint for that inner
product. The bare swap of radius and depth is an involution of coordinates. On the region off
the axis and below the top its Jacobian determinant has absolute value `D/r`
(`MirrorMeasure.det_mirrorDeriv`). The half-density weight `√(D/r)` turns that Jacobian into
an isometry of square integrals. An unweighted substitution does not.

A smooth response fixed by both involutions, at a base both fix, has vanishing order-`k`
derivative on joint eigenvectors unless each involution's eigenvalues multiply to `1`.
The three nontrivial sign patterns multiply to the trivial character, so a term that uses one
of each can appear at order 3 (`triple_shows`). A square of one odd pattern is invariant and
not the zero function (`one_channel_square`).
-/

namespace ObeliskV3M.FourChannels

open scoped BigOperators InnerProductSpace

noncomputable section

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
  rw [← ObeliskV3M.GapSelection.iterate_comm g Φ h T x, hx]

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
      have h0 := ObeliskV3M.GapSelection.mirror_law F σ₂ hF₂ x₀ b a hx₂ hb₂ ha₂ t s
      rw [add_right_comm x₀ (t • b) (s • a), add_right_comm x₀ (t • b) ((-s) • a)] at h0
      exact h0.symm
    have h1 := iteratedDeriv_comp_neg j g (0 : ℝ)
    rw [hev, neg_zero, hj.neg_one_pow, neg_one_smul] at h1
    linarith
  · exact ObeliskV3M.GapSelection.mixed_vanish F σ₁ hF₁ x₀ a b hx₁ ha₁ hb₁ j k hk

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
  · exact ObeliskV3M.GapSelection.higher_order_selection F S hFS x₀ hxS k hc v cs hvS h
  · exact ObeliskV3M.GapSelection.higher_order_selection F R hFR x₀ hxR k hc v cr hvR h

/-- **The rule for the future gap.** Dynamics that commute with both operations, a gap rule blind
to both, both `k` times continuously differentiable, a base kept by both: the `k`-th order
response of the gap `T` steps on obeys `four_selection`. -/
theorem futureGap_four_selection (S R : E →L[ℝ] E) (Φ : E → E) (G : E → ℝ)
    (hΦS : ∀ x, Φ (S x) = S (Φ x)) (hΦR : ∀ x, Φ (R x) = R (Φ x)) (hGS : ∀ x, G (S x) = G x)
    (hGR : ∀ x, G (R x) = G x) (T k : ℕ) (hΦc : ContDiff ℝ k Φ) (hGc : ContDiff ℝ k G) (x₀ : E)
    (hxS : S x₀ = x₀) (hxR : R x₀ = x₀) (v : Fin k → E) (cs cr : Fin k → ℝ)
    (hvS : ∀ i, S (v i) = cs i • v i) (hvR : ∀ i, R (v i) = cr i • v i)
    (h : ∏ i, cs i ≠ 1 ∨ ∏ i, cr i ≠ 1) :
    iteratedFDeriv ℝ k (ObeliskV3M.GapSelection.futureGap Φ G T) x₀ v = 0 :=
  four_selection (ObeliskV3M.GapSelection.futureGap Φ G T) S R
    (fun x => ObeliskV3M.GapSelection.futureGap_blind (fun y => S y) Φ G hΦS hGS T x)
    (fun x => ObeliskV3M.GapSelection.futureGap_blind (fun y => R y) Φ G hΦR hGR T x) x₀ hxS hxR k
    (hGc.comp (ObeliskV3M.GapSelection.contDiff_iterate Φ k hΦc T)) v cs cr hvS hvR h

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

/-- A square of the coordinate reversed by `S` alone and kept by `R`. Both operations leave it
unchanged, and it is not the zero function. -/
theorem one_channel_square (t : ℝ) :
    let F : ℝ × ℝ × ℝ → ℝ := fun y => y.2.1 ^ 2
    F (S3 (0, t, 0)) = F (0, t, 0) ∧ F (R3 (0, t, 0)) = F (0, t, 0) ∧ F (0, 1, 0) = 1 := by
  refine ⟨?_, ?_, ?_⟩
  · simp [S3]
  · simp [R3]
  · simp

end Examples

section Orthogonal

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

theorem ortho_eigenspaces (S : V →ₗ[ℝ] V) (hS : ∀ x y, inner ℝ (S x) y = inner ℝ x (S y))
    {v w : V} (hv : S v = v) (hw : S w = -w) : inner ℝ v w = 0 := by
  have h1 : inner ℝ v w = -inner ℝ v w := by
    calc
      inner ℝ v w = inner ℝ (S v) w := by rw [hv]
      _ = inner ℝ v (S w) := by rw [hS]
      _ = inner ℝ v (-w) := by rw [hw]
      _ = -inner ℝ v w := by rw [inner_neg_right]
  have h2 : (2 : ℝ) * inner ℝ v w = 0 := by linear_combination h1
  exact (mul_eq_zero.mp h2).resolve_left (by norm_num)

/-- Different channels of two commuting self-adjoint involutions are orthogonal. -/
theorem chan_orthogonal (S R : V →ₗ[ℝ] V) (hS2 : ∀ x, S (S x) = x) (hR2 : ∀ x, R (R x) = x)
    (hSR : ∀ x, S (R x) = R (S x))
    (hSad : ∀ x y, inner ℝ (S x) y = inner ℝ x (S y))
    (hRad : ∀ x y, inner ℝ (R x) y = inner ℝ x (R y))
    (ε η ε' η' : ℝ) (hε : ε * ε = 1) (hη : η * η = 1) (hε' : ε' * ε' = 1) (hη' : η' * η' = 1)
    (hdiff : ε ≠ ε' ∨ η ≠ η') (f g : V) :
    inner ℝ (chan S R ε η f) (chan S R ε' η' g) = 0 := by
  have hSf := chan_first S R hS2 ε η hε f
  have hSg := chan_first S R hS2 ε' η' hε' g
  have hRf := chan_second S R hR2 hSR ε η hη f
  have hRg := chan_second S R hR2 hSR ε' η' hη' g
  rcases hdiff with h | h
  · rcases mul_self_eq_one_iff.mp hε with hε1 | hε1 <;>
      rcases mul_self_eq_one_iff.mp hε' with hε'1 | hε'1
    · exact absurd (hε1.trans hε'1.symm) h
    · have hv : S (chan S R ε η f) = chan S R ε η f := by simpa [hε1, one_smul] using hSf
      have hw : S (chan S R ε' η' g) = -chan S R ε' η' g := by simpa [hε'1] using hSg
      exact ortho_eigenspaces S hSad hv hw
    · have hv : S (chan S R ε' η' g) = chan S R ε' η' g := by simpa [hε'1, one_smul] using hSg
      have hw : S (chan S R ε η f) = -chan S R ε η f := by simpa [hε1] using hSf
      rw [real_inner_comm]
      exact ortho_eigenspaces S hSad hv hw
    · exact absurd (hε1.trans hε'1.symm) h
  · rcases mul_self_eq_one_iff.mp hη with hη1 | hη1 <;>
      rcases mul_self_eq_one_iff.mp hη' with hη'1 | hη'1
    · exact absurd (hη1.trans hη'1.symm) h
    · have hv : R (chan S R ε η f) = chan S R ε η f := by simpa [hη1, one_smul] using hRf
      have hw : R (chan S R ε' η' g) = -chan S R ε' η' g := by simpa [hη'1] using hRg
      exact ortho_eigenspaces R hRad hv hw
    · have hv : R (chan S R ε' η' g) = chan S R ε' η' g := by simpa [hη'1, one_smul] using hRg
      have hw : R (chan S R ε η f) = -chan S R ε η f := by simpa [hη1] using hRf
      rw [real_inner_comm]
      exact ortho_eigenspaces R hRad hv hw
    · exact absurd (hη1.trans hη'1.symm) h

end Orthogonal

section Weight

open MeasureTheory ObeliskV3M.ConeMirror ObeliskV3M.MirrorMeasure

/-- Jacobian weight `D / r` on the off-axis, below-the-top region. -/
def stretch (p : Point) : ℝ := (1 - p.2) / ‖p.1‖

theorem stretch_pos {p : Point} (hp : p ∈ quarter) : 0 < stretch p := by
  have hD : 0 < 1 - p.2 := by linarith [hp.2]
  exact div_pos hD hp.1

theorem stretch_mirror {p : Point} (hp : p ∈ quarter) :
    stretch p * stretch (mirrorPt p) = 1 := by
  have hD : 0 < 1 - p.2 := by linarith [hp.2]
  have hn : ‖(mirrorPt p).1‖ = 1 - p.2 := by
    rw [mirrorPt_apply, norm_smul_of_nonneg (div_nonneg hD.le hp.1.le), div_mul_cancel₀ _ hp.1.ne']
  rw [stretch, stretch, mirrorPt_snd, hn, sub_sub_cancel]
  field_simp [hD.ne', hp.1.ne']

/-- The half-density weight makes the mirror preserve integrals of squares. -/
theorem half_density_preserves_square (f : Point → ℝ) :
    ∫ p in quarter, (Real.sqrt (stretch p) * f (mirrorPt p)) ^ 2 = ∫ p in quarter, f p ^ 2 := by
  have key := integral_mirror_quarter fun p => f p ^ 2
  rw [← key]
  refine setIntegral_congr_fun measurableSet_quarter fun p hp => ?_
  rw [mul_pow, Real.sq_sqrt (stretch_pos hp).le, stretch]

end Weight

section SurfaceReadout

open ObeliskV3M.ConeMirror ObeliskV3M.MirrorMeasure

/-- A surface point, off the axis, is fixed by the radius-depth mirror. -/
theorem mirrorPt_fixed_on_surface {p : Point} (hr : 0 < ‖p.1‖) (hs : ‖p.1‖ = 1 - p.2) :
    mirrorPt p = p := by
  apply Prod.ext
  · have hdiv : (1 - p.2) / ‖p.1‖ = 1 := by
      rw [hs]
      exact div_self (hs ▸ hr.ne')
    simp [mirrorPt, hdiv, one_smul]
  · simp [mirrorPt, hs]

/-- On the mirror's fixed set the weight `D/r` is 1, so every power of the weighted pullback
agrees with the raw value. A field odd under that pullback is therefore zero on the surface.
This is `reversed_zero_on_surface` and `fieldChan_reversed_surface` without the old channel names. -/
theorem weighted_odd_vanishes_on_surface (s : ℝ) (d : Point → ℝ)
    (hodd : ∀ p, p ∈ quarter → stretch p ^ s * d (mirrorPt p) = -d p)
    {p : Point} (hp : p ∈ quarter) (hs : ‖p.1‖ = 1 - p.2) : d p = 0 := by
  have h := hodd p hp
  rw [mirrorPt_fixed_on_surface hp.1 hs] at h
  have hst : stretch p = 1 := by
    simp only [stretch]
    rw [hs]
    exact div_self (hs ▸ hp.1.ne')
  rw [hst, Real.one_rpow, one_mul] at h
  linarith

/-- A readout that uses only the field's values on the mirror-fixed surface cannot see a field
that is odd under the weighted mirror. This is `surface_rule_blind`. -/
theorem surface_value_readout_blind {Y : Type*} (G : (Point → ℝ) → Y) (s : ℝ)
    (hG : ∀ c c', (∀ p, p ∈ quarter → ‖p.1‖ = 1 - p.2 → c p = c' p) → G c = G c')
    (c d : Point → ℝ)
    (hodd : ∀ p, p ∈ quarter → stretch p ^ s * d (mirrorPt p) = -d p) :
    G (c + d) = G c :=
  hG _ _ fun p hp hs => by
    rw [Pi.add_apply, weighted_odd_vanishes_on_surface s d hodd hp hs, add_zero]

/-- If a linear readout misses a subspace and the generator leaves that subspace invariant,
every later time still misses it. Waiting does not create visibility. -/
theorem hidden_component_stays_hidden {n : Type*} [Fintype n] [DecidableEq n]
    (B G P : Matrix n n ℂ) (t : ℂ) (hB : B * P = 0) (hC : Commute G P) :
    B * NormedSpace.exp (t • G) * P = 0 := by
  have hc : Commute (t • G) P := by
    rw [Commute, SemiconjBy, Matrix.smul_mul, Matrix.mul_smul, hC.eq]
  have hexp : Commute (NormedSpace.exp (t • G)) P := hc.exp_left
  rw [Matrix.mul_assoc, hexp.eq, ← Matrix.mul_assoc, hB, Matrix.zero_mul]

end SurfaceReadout

end

end ObeliskV3M.FourChannels
