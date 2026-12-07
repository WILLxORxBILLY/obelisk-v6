import ObeliskV6.Analysis.V1.DriftDiffusionConvergence

/-! **Carried into v6** from obelisk v1 (GitHub `obelisk-theory`), `theory/proofs/lean/Obelisk/BalancedOrDriven.lean` at main `3a067ad6` (contained in obelisk-theory main `6eb1683`); Lean 4.34. Namespace `Obelisk` is renamed `ObeliskV1`; imports point here. Proofs unchanged except local fixes for Lean 4.36 and the Physlib Mathlib. Quotations of the owner inside comments are replaced by a marker; the words stay in the source repository. v1 has its own geometry; nothing here is stated on the primitives of `Obelisk/Primitives.lean`. Record labels (W-, TC-, R-, S-) are v1's. -/


/-!
# What tells a balanced law from a driven one at fixed places

ADDED candidate encoding, adopts nothing.

Agent-written (Claude Code session `e13cf057`, alpha-trion, 2026-11-12), **tracker #164**
(`records/runs/20261112-balanced-or-driven/`). In the build root since 2026-11-13 (imported by
`Obelisk.lean` as a module the trunk uses, tracker #211; outside it before): `lake build` builds it,
as does `lake build ObeliskV1.BalancedOrDriven`; axioms in `check/BalancedOrDrivenAxioms.lean`. It imports
`Obelisk.DriftDiffusionConvergence` (hence `Obelisk.DriftDiffusion`), uses their definitions
(`netFlow`, `flowStep`, `flowRun`, `total`, `Settled`, `Balanced`, `Linked`, `Connected`,
`easeRate`, `weightedSq`, `stepWeight`) unchanged, and changes neither module. Nothing here is
Will's, nothing here is theory text, no law is chosen, and nothing here is read as activation.

The laws studied are the first-order flow laws of `Obelisk.DriftDiffusion`: amounts `u i` at the
places of a finite type, passing along links at fixed rates `k i j`, one step of size `τ` being
`flowStep τ k`. "Balanced" is `Balanced k π` (pairwise balance against `π`). "Driven" means
settled but not balanced.

## Contents (plain words)

1. *Net current.* `current k v i j` is what passes from `i` to `j` minus what passes back, at
   the state `v`. Balance against `v` is exactly zero current on every pair
   (`balanced_iff_current_zero`). A settled state that is not balanced has a closed loop of places
   round which the current is positive on every link (`settled_not_balanced_loop`), so its net
   current round that loop is positive (`loop_current_pos`); for a settled state, balance is the
   same as having no such loop (`settled_balanced_iff_no_loop`). No sign condition on the rates
   or the state is needed.
2. *The settled pattern does not show balance.* The triangle with rate `3/2` one way round and `1`
   the other way: the even pattern is settled (`tri_settled_even`), and the law is balanced against
   no pattern but zero (`tri_balanced_eq_zero`). In general, adding a small circulation round any
   three places of a balanced law keeps its settled pattern and breaks balance
   (`driveLoop_settled`, `driveLoop_not_balanced`; against every positive pattern when connected,
   `driveLoop_not_balanced_any`).
3. *Self-adjointness.* Under balance against a positive `π`, the gain map and the step are
   symmetric for the `π`-weighted product (`wInner_netFlow_symm`, `wInner_flowStep_symm`).
   Consequences: a rotation pattern (a non-real eigenvalue) cannot occur under any balanced law
   (`rotation_not_balanced`, `rotation_not_balanced_step`), and the triangle has one
   (`tri_rotation`); a driven law can still fade with no rotation (`real_driven_*`).
4. *Easing.* Three places in a line, eases `(1,1)` against `(1,2)`: both settle even, the slowest
   fading pattern and its rate differ (`line_*`).
5. *Step size.* The ring of four at step `0.49` (`ring_*`); a balanced law cycling with period two
   at the boundary step (`swap_*`); every periodic run of a balanced law at or below the boundary
   step has period dividing two (`balanced_periodic_two`); a driven law cycling with period three
   at the boundary step (`oneway_*`); divergence beyond it (`swap3_*`).
6. *Driven laws converge too.* On a connected set, with non-negative rates and the strict step
   condition of `flowRun_tendsto`, every run of every law of this kind, balanced or not, converges
   to the one settled pattern with its total (`flowRun_tendsto_any`); that pattern is positive and
   the settled states are exactly its multiples (both inside `flowRun_tendsto_any`).
7. *Loop products.* Balance against a positive pattern makes the product of the rates round every
   closed loop the same both ways (`balanced_loop_product`); on a triangle with positive rates the
   converse holds (`triangle_balanced_iff_loop`). The general converse on a connected finite set
   (Kolmogorov's criterion) is **not proved here**. The triangle of item 2 has loop products
   `27/8` and `1` (`tri_loop_products`).
-/

namespace ObeliskV1.DriftDiffusion.BalancedOrDriven

open Finset Filter Topology

noncomputable section

variable {ι : Type*} [Fintype ι]

/-! ## 1. Net current, and the loop it must have when a settled law is not balanced -/

/-- ADDED candidate encoding, adopts nothing. A tool only. The net current from `i` to `j` at the
state `v`: what passes from `i` to `j` minus what passes back. -/
def current (k : ι → ι → ℝ) (v : ι → ℝ) (i j : ι) : ℝ := k i j * v i - k j i * v j

omit [Fintype ι] in
theorem current_antisymm (k : ι → ι → ℝ) (v : ι → ℝ) (i j : ι) :
    current k v j i = -current k v i j := by
  unfold current; ring

omit [Fintype ι] in
/-- Balance against `v` is exactly zero net current on every pair. -/
theorem balanced_iff_current_zero (k : ι → ι → ℝ) (v : ι → ℝ) :
    Balanced k v ↔ ∀ i j, current k v i j = 0 := by
  unfold Balanced current
  simp only [sub_eq_zero]

/-- The gain at a place is minus the total current out of it. -/
theorem netFlow_eq_neg_sum_current (k : ι → ι → ℝ) (v : ι → ℝ) (i : ι) :
    netFlow k v i = -∑ j, current k v i j := by
  simp only [netFlow, current, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun j _ => by ring

omit [Fintype ι] in
/-- A closed loop of places, `p 0, p 1, …, p L = p 0`, along which the current at `v` is
positive on every link. -/
def PositiveLoop (k : ι → ι → ℝ) (v : ι → ℝ) (p : ℕ → ι) (L : ℕ) : Prop :=
  0 < L ∧ p L = p 0 ∧ ∀ t < L, 0 < current k v (p t) (p (t + 1))

/-- **A settled law that is not balanced has a loop of positive current.** If `v` is settled
under `k` and `k` is not balanced against `v`, there is a closed loop of places along which the
net current is positive on every link. No sign condition on `k` or `v` is used. -/
theorem settled_not_balanced_loop {k : ι → ι → ℝ} {v : ι → ℝ} (hv : Settled k v)
    (hnb : ¬ Balanced k v) : ∃ p L, PositiveLoop k v p L := by
  classical
  have hout : ∀ i j, 0 < current k v i j → ∃ l, 0 < current k v j l := by
    intro i j hij
    by_contra h
    push Not at h
    have hsum : ∑ l, current k v j l = 0 := by
      have := hv j
      rw [netFlow_eq_neg_sum_current] at this
      linarith
    have hlt : ∑ l, current k v j l < ∑ _l : ι, (0 : ℝ) :=
      Finset.sum_lt_sum (fun l _ => h l)
        ⟨i, Finset.mem_univ _, by rw [current_antisymm]; linarith⟩
    simp at hlt
    linarith
  obtain ⟨i0, j0, h0⟩ : ∃ i j, 0 < current k v i j := by
    rw [balanced_iff_current_zero] at hnb
    push Not at hnb
    obtain ⟨i, j, hij⟩ := hnb
    rcases lt_or_gt_of_ne hij with h | h
    · exact ⟨j, i, by rw [current_antisymm]; linarith⟩
    · exact ⟨i, j, h⟩
  let S := {i : ι // ∃ j, 0 < current k v i j}
  have hsucc : ∀ s : S, ∃ s' : S, 0 < current k v s.1 s'.1 := fun s => by
    obtain ⟨i, j, hij⟩ := s
    exact ⟨⟨j, hout i j hij⟩, hij⟩
  choose f hf using hsucc
  let a : ℕ → S := fun n => f^[n] ⟨i0, j0, h0⟩
  have ha : ∀ n, a (n + 1) = f (a n) := fun n => Function.iterate_succ_apply' f n _
  have key : ∀ m n, m < n → a m = a n → ∃ p L, PositiveLoop k v p L := by
    intro m n hmn heq
    refine ⟨fun t => (a (m + t)).1, n - m, by omega, ?_, fun t _ => ?_⟩
    · show (a (m + (n - m))).1 = (a (m + 0)).1
      rw [show m + (n - m) = n by omega, add_zero, heq]
    · show 0 < current k v (a (m + t)).1 (a (m + (t + 1))).1
      rw [show m + (t + 1) = m + t + 1 by omega, ha]
      exact hf _
  obtain ⟨m, n, hmn, heq⟩ := Finite.exists_ne_map_eq_of_infinite a
  rcases lt_or_gt_of_ne hmn with h | h
  · exact key m n h heq
  · exact key n m h heq.symm

omit [Fintype ι] in
/-- The net current round a loop of positive current is positive. -/
theorem loop_current_pos {k : ι → ι → ℝ} {v : ι → ℝ} {p : ℕ → ι} {L : ℕ}
    (h : PositiveLoop k v p L) : 0 < ∑ t ∈ Finset.range L, current k v (p t) (p (t + 1)) :=
  Finset.sum_pos (fun t ht => h.2.2 t (Finset.mem_range.mp ht))
    ⟨0, Finset.mem_range.mpr h.1⟩

/-- **For a settled state, balance is the same as having no loop of positive current.** -/
theorem settled_balanced_iff_no_loop {k : ι → ι → ℝ} {v : ι → ℝ} (hv : Settled k v) :
    Balanced k v ↔ ¬ ∃ p L, PositiveLoop k v p L := by
  constructor
  · rintro hb ⟨p, L, hL⟩
    have := hL.2.2 0 hL.1
    rw [(balanced_iff_current_zero k v).mp hb] at this
    exact lt_irrefl _ this
  · intro h
    by_contra hnb
    exact h (settled_not_balanced_loop hv hnb)

/-! ## 2. The weighted product and self-adjointness under balance -/

/-- A tool only: the product weighted against the profile, `∑ u i * w i / π i`. -/
def wInner (π : ι → ℝ) (u w : ι → ℝ) : ℝ := ∑ i, u i * w i / π i

theorem wInner_self (π u : ι → ℝ) : wInner π u u = weightedSq π u := by
  unfold wInner weightedSq
  exact Finset.sum_congr rfl fun i _ => by ring

theorem wInner_comm (π u w : ι → ℝ) : wInner π u w = wInner π w u := by
  unfold wInner
  exact Finset.sum_congr rfl fun i _ => by ring

/-- **The gain map is symmetric** for the weighted product, under balance against a positive
profile. -/
theorem wInner_netFlow_symm {k : ι → ι → ℝ} {π : ι → ℝ} (hπ : ∀ i, 0 < π i)
    (hb : Balanced k π) (u w : ι → ℝ) :
    wInner π (netFlow k u) w = wInner π u (netFlow k w) := by
  have hrow : ∀ (a b : ι → ℝ) (i : ι), a i * netFlow k b i / π i
      = ∑ j, (k i j * π i * (a i / π i) * (b j / π j) - k i j * π i * (a i / π i) * (b i / π i)) := by
    intro a b i
    rw [netFlow_eq_ratio hπ hb, Finset.mul_sum, Finset.sum_div]
    have hi := (hπ i).ne'
    refine Finset.sum_congr rfl fun j _ => ?_
    have hj := (hπ j).ne'
    field_simp
  have h1 : wInner π (netFlow k u) w = wInner π w (netFlow k u) := wInner_comm π _ _
  unfold wInner at h1 ⊢
  rw [h1]
  simp only [hrow, Finset.sum_sub_distrib]
  congr 1
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [hb i j]
    ring
  · refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    ring

theorem wInner_add_smul_left (π u q w : ι → ℝ) (τ : ℝ) :
    wInner π (fun i => u i + τ * q i) w = wInner π u w + τ * wInner π q w := by
  unfold wInner
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

/-- **The step is symmetric** for the weighted product, under balance against a positive profile. -/
theorem wInner_flowStep_symm {k : ι → ι → ℝ} {π : ι → ℝ} (hπ : ∀ i, 0 < π i)
    (hb : Balanced k π) (τ : ℝ) (u w : ι → ℝ) :
    wInner π (flowStep τ k u) w = wInner π u (flowStep τ k w) := by
  have e1 : wInner π (flowStep τ k u) w = wInner π u w + τ * wInner π (netFlow k u) w :=
    wInner_add_smul_left π u (netFlow k u) w τ
  have e2 : wInner π (flowStep τ k w) u = wInner π w u + τ * wInner π (netFlow k w) u :=
    wInner_add_smul_left π w (netFlow k w) u τ
  rw [wInner_comm π u (flowStep τ k w), e1, e2, wInner_netFlow_symm hπ hb, wInner_comm π w u,
    wInner_comm π (netFlow k w) u]

/-- A state whose weighted mean square is zero is the zero state. -/
theorem weightedSq_eq_zero {π : ι → ℝ} (hπ : ∀ i, 0 < π i) {z : ι → ℝ}
    (hz : weightedSq π z = 0) : z = 0 := by
  funext i
  have hterm : ∀ j ∈ Finset.univ, 0 ≤ z j ^ 2 / π j := fun j _ => div_nonneg (sq_nonneg _) (hπ j).le
  have := (Finset.sum_eq_zero_iff_of_nonneg hterm).mp hz i (Finset.mem_univ i)
  rw [div_eq_zero_iff] at this
  rcases this with h | h
  · simpa using h
  · exact absurd h (hπ i).ne'

/-- **A rotation pattern rules out balance.** If two patterns `x`, `y` turn into each other under
the gain map as the real and imaginary parts of a non-real eigenvalue `a + b i` do
(`b ≠ 0`), the law is balanced against no positive profile unless both are zero. -/
theorem rotation_not_balanced {k : ι → ι → ℝ} {π : ι → ℝ} (hπ : ∀ i, 0 < π i)
    (hb : Balanced k π) {x y : ι → ℝ} {a b : ℝ} (hb0 : b ≠ 0)
    (hx : ∀ i, netFlow k x i = a * x i - b * y i) (hy : ∀ i, netFlow k y i = b * x i + a * y i) :
    x = 0 ∧ y = 0 := by
  have hs := wInner_netFlow_symm hπ hb x y
  have hl : wInner π (netFlow k x) y = a * wInner π x y - b * weightedSq π y := by
    rw [← wInner_self]
    unfold wInner
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => by rw [hx i]; ring
  have hr : wInner π x (netFlow k y) = b * weightedSq π x + a * wInner π x y := by
    rw [← wInner_self]
    unfold wInner
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by rw [hy i]; ring
  have hsum : b * (weightedSq π x + weightedSq π y) = 0 := by
    rw [hl, hr] at hs; linarith
  have h0 : weightedSq π x + weightedSq π y = 0 := (mul_eq_zero.mp hsum).resolve_left hb0
  have hx0 := weightedSq_nonneg hπ x
  have hy0 := weightedSq_nonneg hπ y
  exact ⟨weightedSq_eq_zero hπ (by linarith), weightedSq_eq_zero hπ (by linarith)⟩

/-- The same for one step: a step that turns two patterns into each other as a non-real eigenvalue
does rules out balance. -/
theorem rotation_not_balanced_step {k : ι → ι → ℝ} {π : ι → ℝ} (hπ : ∀ i, 0 < π i)
    (hb : Balanced k π) {τ : ℝ} (hτ : τ ≠ 0) {x y : ι → ℝ} {a b : ℝ} (hb0 : b ≠ 0)
    (hx : ∀ i, flowStep τ k x i = a * x i - b * y i)
    (hy : ∀ i, flowStep τ k y i = b * x i + a * y i) : x = 0 ∧ y = 0 := by
  refine rotation_not_balanced hπ hb (a := (a - 1) / τ) (b := b / τ) (div_ne_zero hb0 hτ)
    (fun i => ?_) (fun i => ?_)
  · have := hx i
    simp only [flowStep] at this
    field_simp
    linarith
  · have := hy i
    simp only [flowStep] at this
    field_simp
    linarith

/-! ## 3. Periodic runs of a balanced law have period dividing two -/

theorem flowStep_sub' (τ : ℝ) (k : ι → ι → ℝ) (u w : ι → ℝ) :
    flowStep τ k (fun j => u j - w j) = fun j => flowStep τ k u j - flowStep τ k w j := by
  funext i
  simp only [flowStep, netFlow_sub]
  ring

theorem weightedSq_sub (π u w : ι → ℝ) :
    weightedSq π (fun j => u j - w j) = weightedSq π u - 2 * wInner π u w + weightedSq π w := by
  unfold weightedSq wInner
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

theorem flowRun_add (τ : ℝ) (k : ι → ι → ℝ) (x : ι → ℝ) (m n : ℕ) :
    flowRun τ k x (m + n) = flowRun τ k (flowRun τ k x n) m := by
  induction m with
  | zero => simp [flowRun]
  | succ m ih =>
    rw [show m + 1 + n = (m + n) + 1 by omega]
    simp only [flowRun, ih]

/-- **Every periodic run of a balanced law at or below the boundary step has period dividing
two.** If the rates are non-negative and balanced against a positive profile, no place sends out
more than it holds in one step (`τ * ∑ j, k i j ≤ 1`, equality allowed), and a run returns to its
start after `n ≥ 1` steps, then it already returns after two. So a balanced law of this kind can
cycle for ever only by alternating; a rotation round a loop is impossible for it. -/
theorem balanced_periodic_two {τ : ℝ} {k : ι → ι → ℝ} {π : ι → ℝ} (hτ : 0 ≤ τ)
    (hk : ∀ i j, 0 ≤ k i j) (hπ : ∀ i, 0 < π i) (hb : Balanced k π)
    (hsmall : ∀ i, τ * ∑ j, k i j ≤ 1) {x : ι → ℝ} {n : ℕ} (hn : 0 < n)
    (hper : flowRun τ k x n = x) : flowRun τ k x 2 = x := by
  set N : ℕ → ℝ := fun m => weightedSq π (flowRun τ k x m) with hN
  have hanti : Antitone N :=
    antitone_nat_of_succ_le fun m => weightedSq_flowStep_le hτ hk hπ hb hsmall _
  have h2n : flowRun τ k x (n + n) = x := by rw [flowRun_add, hper, hper]
  have hN2n : N (n + n) = N 0 := by simp only [hN, h2n]; rfl
  have hN1 : N 1 = N 0 :=
    le_antisymm (hanti (Nat.zero_le 1)) (hN2n ▸ hanti (by omega))
  have hN2 : N 2 = N 0 :=
    le_antisymm (hanti (Nat.zero_le 2)) (hN2n ▸ hanti (by omega))
  have hinner : wInner π (flowRun τ k x 2) x = N 1 := by
    show wInner π (flowStep τ k (flowStep τ k x)) x = weightedSq π (flowStep τ k x)
    rw [wInner_flowStep_symm hπ hb, wInner_comm, wInner_self]
  have hzero : weightedSq π (fun j => flowRun τ k x 2 j - x j) = 0 := by
    rw [weightedSq_sub, hinner]
    have : weightedSq π (flowRun τ k x 2) = N 2 := rfl
    have h0 : weightedSq π x = N 0 := rfl
    rw [this, h0, hN1, hN2]
    ring
  have := weightedSq_eq_zero hπ hzero
  funext j
  have := congrFun this j
  simp only [Pi.zero_apply] at this
  linarith

/-! ## 4. Every law of this kind converges under the strict step condition, balanced or not -/

section Converge

variable [DecidableEq ι]

/-- A tool only: the backward step. Each place takes the weighted average of what the places it
sends to hold, with the one-step weights `stepWeight`. -/
def backStep (τ : ℝ) (k : ι → ι → ℝ) (g : ι → ℝ) : ι → ℝ :=
  fun j => ∑ l, stepWeight τ k j l * g l

/-- A tool only: the kernel of `n` backward steps from the pattern that is one at `i`. -/
def kern (τ : ℝ) (k : ι → ι → ℝ) (n : ℕ) (i : ι) : ι → ℝ :=
  (backStep τ k)^[n] (fun l => if l = i then 1 else 0)

theorem flowStep_eq_weights (τ : ℝ) (k : ι → ι → ℝ) (u : ι → ℝ) (i : ι) :
    flowStep τ k u i = ∑ j, stepWeight τ k j i * u j := by
  rw [flowStep_eq]
  simp only [stepWeight, add_mul, Finset.sum_add_distrib, ite_mul, zero_mul, Finset.sum_ite_eq,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true, mul_assoc, ← Finset.mul_sum]
  ring

/-- One forward step paired with a pattern is the pattern's backward step paired with the state. -/
theorem sum_mul_flowStep (τ : ℝ) (k : ι → ι → ℝ) (g u : ι → ℝ) :
    ∑ i, g i * flowStep τ k u i = ∑ j, backStep τ k g j * u j := by
  simp only [flowStep_eq_weights, backStep, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by ring

omit [DecidableEq ι] in
theorem flowRun_eq_iterate (τ : ℝ) (k : ι → ι → ℝ) (u : ι → ℝ) (n : ℕ) :
    flowRun τ k u n = (flowStep τ k)^[n] u := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', ← ih]; rfl

theorem sum_mul_flowRun (τ : ℝ) (k : ι → ι → ℝ) (g u : ι → ℝ) (n : ℕ) :
    ∑ i, g i * flowRun τ k u n i = ∑ j, (backStep τ k)^[n] g j * u j := by
  induction n generalizing u with
  | zero => rfl
  | succ n ih =>
    rw [flowRun_eq_iterate, Function.iterate_succ_apply, ← flowRun_eq_iterate, ih,
      Function.iterate_succ_apply', ← sum_mul_flowStep]

theorem flowRun_eq_kern (τ : ℝ) (k : ι → ι → ℝ) (u : ι → ℝ) (n : ℕ) (i : ι) :
    flowRun τ k u n i = ∑ j, kern τ k n i j * u j := by
  rw [kern, ← sum_mul_flowRun]
  simp

theorem iterate_backStep_eq_sum (τ : ℝ) (k : ι → ι → ℝ) (g : ι → ℝ) (n : ℕ) (j : ι) :
    (backStep τ k)^[n] g j = ∑ i, g i * kern τ k n i j := by
  induction n generalizing j with
  | zero => simp [kern]
  | succ n ih =>
    simp only [kern, Function.iterate_succ_apply', backStep]
    simp only [ih, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun l _ => ?_
    simp only [kern]
    ring

theorem backStep_le {τ : ℝ} {k : ι → ι → ℝ} (hτ : 0 ≤ τ) (hk : ∀ i j, 0 ≤ k i j)
    (hsmall : ∀ i, τ * ∑ j, k i j ≤ 1) {g : ι → ℝ} {M : ℝ} (hg : ∀ l, g l ≤ M) (j : ι) :
    backStep τ k g j ≤ M := by
  have h : backStep τ k g j ≤ ∑ l, stepWeight τ k j l * M :=
    Finset.sum_le_sum fun l _ => mul_le_mul_of_nonneg_left (hg l) (stepWeight_nonneg hτ hk hsmall j l)
  rwa [← Finset.sum_mul, stepWeight_sum, one_mul] at h

theorem le_backStep {τ : ℝ} {k : ι → ι → ℝ} (hτ : 0 ≤ τ) (hk : ∀ i j, 0 ≤ k i j)
    (hsmall : ∀ i, τ * ∑ j, k i j ≤ 1) {g : ι → ℝ} {m : ℝ} (hg : ∀ l, m ≤ g l) (j : ι) :
    m ≤ backStep τ k g j := by
  have h : ∑ l, stepWeight τ k j l * m ≤ backStep τ k g j :=
    Finset.sum_le_sum fun l _ => mul_le_mul_of_nonneg_left (hg l) (stepWeight_nonneg hτ hk hsmall j l)
  rwa [← Finset.sum_mul, stepWeight_sum, one_mul] at h

theorem iterate_backStep_le {τ : ℝ} {k : ι → ι → ℝ} (hτ : 0 ≤ τ) (hk : ∀ i j, 0 ≤ k i j)
    (hsmall : ∀ i, τ * ∑ j, k i j ≤ 1) {g : ι → ℝ} {M : ℝ} (hg : ∀ l, g l ≤ M) (n : ℕ) (j : ι) :
    (backStep τ k)^[n] g j ≤ M := by
  induction n generalizing j with
  | zero => exact hg j
  | succ n ih => rw [Function.iterate_succ_apply']; exact backStep_le hτ hk hsmall ih j

theorem le_iterate_backStep {τ : ℝ} {k : ι → ι → ℝ} (hτ : 0 ≤ τ) (hk : ∀ i j, 0 ≤ k i j)
    (hsmall : ∀ i, τ * ∑ j, k i j ≤ 1) {g : ι → ℝ} {m : ℝ} (hg : ∀ l, m ≤ g l) (n : ℕ) (j : ι) :
    m ≤ (backStep τ k)^[n] g j := by
  induction n generalizing j with
  | zero => exact hg j
  | succ n ih => rw [Function.iterate_succ_apply']; exact le_backStep hτ hk hsmall ih j

theorem kern_nonneg {τ : ℝ} {k : ι → ι → ℝ} (hτ : 0 ≤ τ) (hk : ∀ i j, 0 ≤ k i j)
    (hsmall : ∀ i, τ * ∑ j, k i j ≤ 1) (n : ℕ) (i j : ι) : 0 ≤ kern τ k n i j :=
  le_iterate_backStep hτ hk hsmall (fun l => by split_ifs <;> norm_num) n j

theorem kern_sum {τ : ℝ} {k : ι → ι → ℝ} (hτ : 0 ≤ τ) (hk : ∀ i j, 0 ≤ k i j)
    (hsmall : ∀ i, τ * ∑ j, k i j ≤ 1) (n : ℕ) (j : ι) : ∑ i, kern τ k n i j = 1 := by
  have h := iterate_backStep_eq_sum τ k (fun _ => 1) n j
  have h1 : (backStep τ k)^[n] (fun _ => (1 : ℝ)) j = 1 :=
    le_antisymm (iterate_backStep_le hτ hk hsmall (fun _ => le_rfl) n j)
      (le_iterate_backStep hτ hk hsmall (fun _ => le_rfl) n j)
  rw [h1] at h
  simpa using h.symm

theorem stepWeight_self_pos {τ : ℝ} {k : ι → ι → ℝ} (hτ : 0 ≤ τ) (hk : ∀ i j, 0 ≤ k i j)
    (hsmall : ∀ i, τ * ∑ j, k i j < 1) (j : ι) : 0 < stepWeight τ k j j := by
  unfold stepWeight
  have := mul_nonneg hτ (hk j j)
  simp only [ite_true]
  linarith [hsmall j]

theorem stepWeight_link_pos {τ : ℝ} {k : ι → ι → ℝ} (hτ : 0 < τ) (hk : ∀ i j, 0 ≤ k i j)
    (hsmall : ∀ i, τ * ∑ j, k i j < 1) {j l : ι} (hjl : Linked k j l) : 0 < stepWeight τ k j l := by
  unfold stepWeight
  have h := mul_pos hτ hjl
  split_ifs
  · linarith [hsmall j]
  · linarith

theorem kern_succ (τ : ℝ) (k : ι → ι → ℝ) (n : ℕ) (i j : ι) :
    kern τ k (n + 1) i j = ∑ l, stepWeight τ k j l * kern τ k n i l := by
  simp only [kern, Function.iterate_succ_apply', backStep]

theorem kern_succ_pos {τ : ℝ} {k : ι → ι → ℝ} (hτ : 0 ≤ τ) (hk : ∀ i j, 0 ≤ k i j)
    (hsmall : ∀ i, τ * ∑ j, k i j ≤ 1) {n : ℕ} {i j l : ι} (hw : 0 < stepWeight τ k j l)
    (hl : 0 < kern τ k n i l) : 0 < kern τ k (n + 1) i j := by
  rw [kern_succ]
  have hterm : ∀ l' ∈ Finset.univ, 0 ≤ stepWeight τ k j l' * kern τ k n i l' := fun l' _ =>
    mul_nonneg (stepWeight_nonneg hτ hk hsmall j l') (kern_nonneg hτ hk hsmall n i l')
  exact lt_of_lt_of_le (mul_pos hw hl) (Finset.single_le_sum hterm (Finset.mem_univ l))

theorem kern_pos_mono {τ : ℝ} {k : ι → ι → ℝ} (hτ : 0 ≤ τ) (hk : ∀ i j, 0 ≤ k i j)
    (hsmall : ∀ i, τ * ∑ j, k i j < 1) {n : ℕ} {i j : ι} (h : 0 < kern τ k n i j) {m : ℕ}
    (hm : n ≤ m) : 0 < kern τ k m i j := by
  induction m, hm using Nat.le_induction with
  | base => exact h
  | succ m _ ih =>
    exact kern_succ_pos hτ hk (fun i => (hsmall i).le) (stepWeight_self_pos hτ hk hsmall j) ih

theorem kern_pos_of_path {τ : ℝ} {k : ι → ι → ℝ} (hτ : 0 < τ) (hk : ∀ i j, 0 ≤ k i j)
    (hsmall : ∀ i, τ * ∑ j, k i j < 1) {i j : ι} (h : Relation.ReflTransGen (Linked k) j i) :
    ∃ n, 0 < kern τ k n i j := by
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl => exact ⟨0, by simp [kern]⟩
  | head hjl _ ih =>
    obtain ⟨n, hn⟩ := ih
    exact ⟨n + 1, kern_succ_pos hτ.le hk (fun i => (hsmall i).le)
      (stepWeight_link_pos hτ hk hsmall hjl) hn⟩

/-- On a connected set, some number `N ≥ 1` of backward steps gives every pair a positive
kernel. -/
theorem kern_pos_uniform {τ : ℝ} {k : ι → ι → ℝ} (hτ : 0 < τ) (hk : ∀ i j, 0 ≤ k i j)
    (hc : Connected k) (hsmall : ∀ i, τ * ∑ j, k i j < 1) :
    ∃ N, 1 ≤ N ∧ ∀ i j, 0 < kern τ k N i j := by
  have h : ∀ p : ι × ι, ∃ n, 0 < kern τ k n p.1 p.2 := fun p =>
    kern_pos_of_path hτ hk hsmall (hc p.2 p.1)
  choose nf hnf using h
  refine ⟨(Finset.univ.sup nf) + 1, by omega, fun i j => ?_⟩
  have hle : nf (i, j) ≤ Finset.univ.sup nf := Finset.le_sup (Finset.mem_univ _)
  exact kern_pos_mono hτ.le hk hsmall (hnf (i, j)) (by omega)

variable [Nonempty ι]

/-- A tool only: the largest value of a pattern. -/
def hiv (g : ι → ℝ) : ℝ := Finset.univ.sup' Finset.univ_nonempty g

/-- A tool only: the smallest value of a pattern. -/
def lov (g : ι → ℝ) : ℝ := Finset.univ.inf' Finset.univ_nonempty g

omit [DecidableEq ι] in
theorem le_hiv (g : ι → ℝ) (j : ι) : g j ≤ hiv g := Finset.le_sup' g (Finset.mem_univ j)

omit [DecidableEq ι] in
theorem lov_le (g : ι → ℝ) (j : ι) : lov g ≤ g j := Finset.inf'_le g (Finset.mem_univ j)

omit [DecidableEq ι] in
theorem lov_le_hiv (g : ι → ℝ) : lov g ≤ hiv g := by
  obtain ⟨j⟩ := ‹Nonempty ι›
  exact (lov_le g j).trans (le_hiv g j)


/-- **Contraction of the spread.** If every entry of the `N`-step kernel is at least `ε ≥ 0`, `N`
backward steps shrink the spread of any pattern by at least the factor `1 − ε`. -/
theorem spread_contract {τ : ℝ} {k : ι → ι → ℝ} (hτ : 0 ≤ τ) (hk : ∀ i j, 0 ≤ k i j)
    (hsmall : ∀ i, τ * ∑ j, k i j ≤ 1) {N : ℕ} {ε : ℝ} (hε : ∀ i j, ε ≤ kern τ k N i j)
    (hε0 : 0 ≤ ε) (g : ι → ℝ) :
    hiv ((backStep τ k)^[N] g) - lov ((backStep τ k)^[N] g) ≤ (1 - ε) * (hiv g - lov g) := by
  obtain ⟨i0, -, hi0⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty g
  obtain ⟨i1, -, hi1⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty g
  have hlo : lov g = g i0 := hi0
  have hhi : hiv g = g i1 := hi1
  have hspread := lov_le_hiv g
  have hKn := kern_nonneg hτ hk hsmall N
  have hup : ∀ j, (backStep τ k)^[N] g j ≤ hiv g - ε * (hiv g - lov g) := fun j => by
    rw [iterate_backStep_eq_sum]
    have e : ∑ i, g i * kern τ k N i j
        = hiv g * ∑ i, kern τ k N i j - ∑ i, (hiv g - g i) * kern τ k N i j := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [kern_sum hτ hk hsmall, mul_one] at e
    have hterm : ∀ i ∈ Finset.univ, 0 ≤ (hiv g - g i) * kern τ k N i j := fun i _ =>
      mul_nonneg (sub_nonneg.mpr (le_hiv g i)) (hKn i j)
    have h1 : (hiv g - lov g) * ε ≤ (hiv g - g i0) * kern τ k N i0 j := by
      rw [hlo]; exact mul_le_mul_of_nonneg_left (hε i0 j) (sub_nonneg.mpr (le_hiv g i0))
    have h2 := Finset.single_le_sum hterm (Finset.mem_univ i0)
    rw [e]; nlinarith
  have hdn : ∀ j, lov g + ε * (hiv g - lov g) ≤ (backStep τ k)^[N] g j := fun j => by
    rw [iterate_backStep_eq_sum]
    have e : ∑ i, g i * kern τ k N i j
        = lov g * ∑ i, kern τ k N i j + ∑ i, (g i - lov g) * kern τ k N i j := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [kern_sum hτ hk hsmall, mul_one] at e
    have hterm : ∀ i ∈ Finset.univ, 0 ≤ (g i - lov g) * kern τ k N i j := fun i _ =>
      mul_nonneg (sub_nonneg.mpr (lov_le g i)) (hKn i j)
    have h1 : (hiv g - lov g) * ε ≤ (g i1 - lov g) * kern τ k N i1 j := by
      rw [hhi]; exact mul_le_mul_of_nonneg_left (hε i1 j) (sub_nonneg.mpr (lov_le g i1))
    have h2 := Finset.single_le_sum hterm (Finset.mem_univ i1)
    rw [e]; nlinarith
  have hH : hiv ((backStep τ k)^[N] g) ≤ hiv g - ε * (hiv g - lov g) :=
    Finset.sup'_le _ _ fun j _ => hup j
  have hL : lov g + ε * (hiv g - lov g) ≤ lov ((backStep τ k)^[N] g) :=
    Finset.le_inf' _ _ fun j _ => hdn j
  have := mul_nonneg hε0 (sub_nonneg.mpr hspread)
  nlinarith

/-- **Backward runs converge to a constant** on a connected set under the strict step
condition. -/
theorem backRun_tendsto {τ : ℝ} {k : ι → ι → ℝ} (hτ : 0 < τ) (hk : ∀ i j, 0 ≤ k i j)
    (hc : Connected k) (hsmall : ∀ i, τ * ∑ j, k i j < 1) (g : ι → ℝ) :
    ∃ A, ∀ j, Tendsto (fun n => (backStep τ k)^[n] g j) atTop (𝓝 A) := by
  have hs' : ∀ i, τ * ∑ j, k i j ≤ 1 := fun i => (hsmall i).le
  obtain ⟨N, -, hpos⟩ := kern_pos_uniform hτ hk hc hsmall
  set ε := Finset.univ.inf' Finset.univ_nonempty (fun p : ι × ι => kern τ k N p.1 p.2) with hεdef
  have hεle : ∀ i j, ε ≤ kern τ k N i j := fun i j =>
    Finset.inf'_le (fun p : ι × ι => kern τ k N p.1 p.2) (Finset.mem_univ (i, j))
  have hεpos : 0 < ε := by
    obtain ⟨p, -, hp⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty
      (fun p : ι × ι => kern τ k N p.1 p.2)
    rw [hεdef, hp]; exact hpos _ _
  have hε1 : ε ≤ 1 := by
    obtain ⟨j⟩ := ‹Nonempty ι›
    have h1 : kern τ k N j j ≤ ∑ i, kern τ k N i j :=
      Finset.single_le_sum (fun i _ => kern_nonneg hτ.le hk hs' N i j) (Finset.mem_univ j)
    rw [kern_sum hτ.le hk hs'] at h1
    exact (hεle j j).trans h1
  set x : ℕ → ι → ℝ := fun n => (backStep τ k)^[n] g with hxdef
  have hxs : ∀ n, x (n + 1) = backStep τ k (x n) := fun n => Function.iterate_succ_apply' _ _ _
  set H : ℕ → ℝ := fun n => hiv (x n) with hHdef
  set Lo : ℕ → ℝ := fun n => lov (x n) with hLodef
  have hHanti : Antitone H := antitone_nat_of_succ_le fun n => by
    show hiv (x (n + 1)) ≤ hiv (x n)
    rw [hxs]
    exact Finset.sup'_le _ _ fun j _ => backStep_le hτ.le hk hs' (le_hiv (x n)) j
  have hLmono : Monotone Lo := monotone_nat_of_le_succ fun n => by
    show lov (x n) ≤ lov (x (n + 1))
    rw [hxs]
    exact Finset.le_inf' _ _ fun j _ => le_backStep hτ.le hk hs' (lov_le (x n)) j
  have hgeo : ∀ m, H (N * m) - Lo (N * m) ≤ (1 - ε) ^ m * (H 0 - Lo 0) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      have hx : x (N * (m + 1)) = (backStep τ k)^[N] (x (N * m)) := by
        simp only [hxdef]
        rw [show N * (m + 1) = N + N * m by ring, Function.iterate_add_apply]
      have hc' := spread_contract hτ.le hk hs' hεle hεpos.le (x (N * m))
      show hiv (x (N * (m + 1))) - lov (x (N * (m + 1))) ≤ _
      rw [hx]
      calc _ ≤ (1 - ε) * (H (N * m) - Lo (N * m)) := hc'
        _ ≤ (1 - ε) * ((1 - ε) ^ m * (H 0 - Lo 0)) :=
            mul_le_mul_of_nonneg_left ih (by linarith)
        _ = _ := by ring
  set osc : ℕ → ℝ := fun n => H n - Lo n with hoscdef
  have hosc_anti : Antitone osc := fun a b hab => by
    show H b - Lo b ≤ H a - Lo a
    linarith [hHanti hab, hLmono hab]
  have hosc_nonneg : ∀ n, 0 ≤ osc n := fun n => sub_nonneg.mpr (lov_le_hiv _)
  have hbdd : BddBelow (Set.range osc) := ⟨0, by rintro _ ⟨n, rfl⟩; exact hosc_nonneg n⟩
  have hosc_lim : Tendsto osc atTop (𝓝 0) := by
    have h1 := tendsto_atTop_ciInf hosc_anti hbdd
    have hI0 : 0 ≤ ⨅ n, osc n := le_ciInf hosc_nonneg
    have hgeo_lim : Tendsto (fun m : ℕ => (1 - ε) ^ m * (H 0 - Lo 0)) atTop (𝓝 0) := by
      have := (tendsto_pow_atTop_nhds_zero_of_lt_one (by linarith : (0 : ℝ) ≤ 1 - ε)
        (by linarith : 1 - ε < 1)).mul_const (H 0 - Lo 0)
      simpa using this
    have hI : ⨅ n, osc n ≤ 0 :=
      ge_of_tendsto' hgeo_lim fun m => (ciInf_le hbdd (N * m)).trans (hgeo m)
    have h0 : ⨅ n, osc n = 0 := le_antisymm hI hI0
    rwa [h0] at h1
  have hLo_lim : Tendsto Lo atTop (𝓝 (⨆ n, Lo n)) :=
    tendsto_atTop_ciSup hLmono ⟨H 0, by
      rintro _ ⟨n, rfl⟩
      exact (lov_le_hiv _).trans (hHanti (Nat.zero_le n))⟩
  have hH_lim : Tendsto H atTop (𝓝 (⨆ n, Lo n)) := by
    have := hLo_lim.add hosc_lim
    simp only [add_zero] at this
    refine this.congr fun n => ?_
    show Lo n + (H n - Lo n) = H n
    ring
  exact ⟨⨆ n, Lo n, fun j => tendsto_of_tendsto_of_tendsto_of_le_of_le hLo_lim hH_lim
    (fun n => lov_le (x n) j) (fun n => le_hiv (x n) j)⟩

/-- **Every law of this kind converges, balanced or driven.** On a connected finite set of
places, with non-negative rates and the strict step condition of `flowRun_tendsto`
(`τ * ∑ j, k i j < 1`), but with no balance assumed, there is one pattern `c`: it is settled,
positive, of total one; every run from every start converges place by place to its total times
`c`; and every settled state is its total times `c`. -/
theorem flowRun_tendsto_any {τ : ℝ} {k : ι → ι → ℝ} (hτ : 0 < τ) (hk : ∀ i j, 0 ≤ k i j)
    (hc : Connected k) (hsmall : ∀ i, τ * ∑ j, k i j < 1) :
    ∃ c : ι → ℝ, Settled k c ∧ total c = 1 ∧ (∀ i, 0 < c i) ∧
      (∀ u0 i, Tendsto (fun n => flowRun τ k u0 n i) atTop (𝓝 (total u0 * c i))) ∧
      (∀ v, Settled k v → ∀ i, v i = total v * c i) := by
  have hs' : ∀ i, τ * ∑ j, k i j ≤ 1 := fun i => (hsmall i).le
  have hA : ∀ i, ∃ A, ∀ j, Tendsto (fun n => kern τ k n i j) atTop (𝓝 A) := fun i =>
    backRun_tendsto hτ hk hc hsmall _
  choose c hc' using hA
  have hconv : ∀ u0 i, Tendsto (fun n => flowRun τ k u0 n i) atTop (𝓝 (total u0 * c i)) := by
    intro u0 i
    have h : Tendsto (fun n => ∑ j, kern τ k n i j * u0 j) atTop (𝓝 (∑ j, c i * u0 j)) :=
      tendsto_finsetSum _ fun j _ => (hc' i j).mul_const _
    rw [← Finset.mul_sum] at h
    have e : (fun n => flowRun τ k u0 n i) = fun n => ∑ j, kern τ k n i j * u0 j :=
      funext fun n => flowRun_eq_kern τ k u0 n i
    rw [e, mul_comm]
    exact h
  obtain ⟨i0⟩ := ‹Nonempty ι›
  set u0 : ι → ℝ := fun l => if l = i0 then 1 else 0 with hu0
  have htot0 : total u0 = 1 := by simp [total, hu0]
  have hlim : Tendsto (fun n => flowRun τ k u0 n) atTop (𝓝 c) :=
    tendsto_pi_nhds.mpr fun i => by simpa [htot0] using hconv u0 i
  have hsettled : Settled k c := by
    have hstep : Tendsto (fun n => flowStep τ k (flowRun τ k u0 n)) atTop (𝓝 (flowStep τ k c)) :=
      ((continuous_flowStep τ k).tendsto c).comp hlim
    have hshift : Tendsto (fun n => flowRun τ k u0 (n + 1)) atTop (𝓝 c) :=
      (tendsto_add_atTop_iff_nat 1).mpr hlim
    have hfix : flowStep τ k c = c := tendsto_nhds_unique hstep hshift
    exact (flowStep_eq_self_iff hτ.ne' k c).mp hfix
  have htotc : total c = 1 := by
    have h : Tendsto (fun n => ∑ i, flowRun τ k u0 n i) atTop (𝓝 (∑ i, c i)) :=
      tendsto_finsetSum _ fun i _ => (continuous_apply i).continuousAt.tendsto.comp hlim
    have hconst : (fun n => ∑ i, flowRun τ k u0 n i) = fun _ => (1 : ℝ) := funext fun n => by
      have := total_flowRun τ k u0 n
      simp only [total] at this htot0
      rw [this, htot0]
    rw [hconst] at h
    exact (tendsto_nhds_unique tendsto_const_nhds h).symm
  have hnonneg : ∀ i, 0 ≤ c i := fun i =>
    ge_of_tendsto' (hc' i i0) fun n => kern_nonneg hτ.le hk hs' n i i0
  have hpos : ∀ i, 0 < c i := by
    intro i
    by_contra hle
    push Not at hle
    have hci : c i = 0 := le_antisymm hle (hnonneg i)
    have hall : ∀ j, c j = 0 := fun j => by
      have h := hc j i
      induction h using Relation.ReflTransGen.head_induction_on with
      | refl => exact hci
      | @head a b hjl _ ih =>
        have hs := hsettled b
        simp only [netFlow, ih, mul_zero, sub_zero] at hs
        have hterm : ∀ m ∈ Finset.univ, 0 ≤ k m b * c m := fun m _ =>
          mul_nonneg (hk m b) (hnonneg m)
        have := (Finset.sum_eq_zero_iff_of_nonneg hterm).mp hs a (Finset.mem_univ a)
        rcases mul_eq_zero.mp this with h | h
        · exact absurd h hjl.ne'
        · exact h
    have : total c = 0 := by simp [total, hall]
    linarith
  refine ⟨c, hsettled, htotc, hpos, hconv, fun v hv i => ?_⟩
  have h1 := hconv v i
  have h2 : (fun n => flowRun τ k v n i) = fun _ => v i := funext fun n => by
    rw [Settled.flowRun_eq hv n]
  rw [h2] at h1
  exact tendsto_nhds_unique tendsto_const_nhds h1

omit [DecidableEq ι] [Nonempty ι] in
/-- A step small enough for the strict condition exists for any non-negative rates. -/
theorem exists_small_step {k : ι → ι → ℝ} (hk : ∀ i j, 0 ≤ k i j) :
    ∃ τ : ℝ, 0 < τ ∧ ∀ i, τ * ∑ j, k i j < 1 := by
  set T : ℝ := ∑ i, ∑ j, k i j
  have hT : 0 ≤ T := Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => hk i j
  refine ⟨1 / (T + 1), by positivity, fun i => ?_⟩
  have hle : ∑ j, k i j ≤ T :=
    Finset.single_le_sum (f := fun i => ∑ j, k i j)
      (fun i _ => Finset.sum_nonneg fun j _ => hk i j) (Finset.mem_univ i)
  rw [one_div, inv_mul_lt_iff₀ (by linarith)]
  linarith

end Converge

/-! ## 5. A driven law with any given settled pattern -/

section Drive

variable [DecidableEq ι]

/-- ADDED candidate encoding, adopts nothing. A tool only. The law `k` with a circulation of
strength `ε` added round the three places `a → b → c → a`, scaled so that at the pattern `π`
what it adds is the same current `ε` on each of the three links. -/
def driveLoop (k : ι → ι → ℝ) (π : ι → ℝ) (ε : ℝ) (a b c : ι) : ι → ι → ℝ := fun i j =>
  k i j + (if i = a ∧ j = b then ε / π a else 0) + (if i = b ∧ j = c then ε / π b else 0)
    + (if i = c ∧ j = a then ε / π c else 0)

omit [DecidableEq ι] in
theorem netFlow_add (k k' : ι → ι → ℝ) (u : ι → ℝ) (i : ι) :
    netFlow (fun i j => k i j + k' i j) u i = netFlow k u i + netFlow k' u i := by
  simp only [netFlow, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ => by ring

theorem netFlow_single (r : ℝ) (a b : ι) (u : ι → ℝ) (i : ι) :
    netFlow (fun i j => if i = a ∧ j = b then r else 0) u i
      = (if i = b then r * u a else 0) - (if i = a then r * u i else 0) := by
  simp only [netFlow, Finset.sum_sub_distrib]
  congr 1
  · by_cases hib : i = b
    · simp [hib, ite_mul, Finset.sum_ite_eq']
    · simp [hib]
  · by_cases hia : i = a
    · simp [hia, ite_mul, Finset.sum_ite_eq']
    · simp [hia]

/-- **Adding a circulation keeps the settled pattern.** -/
theorem driveLoop_settled {k : ι → ι → ℝ} {π : ι → ℝ} (hv : Settled k π) (ε : ℝ) {a b c : ι}
    (ha : π a ≠ 0) (hb : π b ≠ 0) (hc : π c ≠ 0) : Settled (driveLoop k π ε a b c) π := by
  intro i
  have e : driveLoop k π ε a b c = fun i j => ((fun i j => (fun i j => k i j
      + (fun i j => if i = a ∧ j = b then ε / π a else 0) i j) i j
      + (fun i j => if i = b ∧ j = c then ε / π b else 0) i j) i j
      + (fun i j => if i = c ∧ j = a then ε / π c else 0) i j) := rfl
  rw [e, netFlow_add, netFlow_add, netFlow_add, netFlow_single, netFlow_single, netFlow_single,
    hv i]
  have h1 : ε / π a * π a = ε := div_mul_cancel₀ ε ha
  have h2 : ε / π b * π b = ε := div_mul_cancel₀ ε hb
  have h3 : ε / π c * π c = ε := div_mul_cancel₀ ε hc
  by_cases hia : i = a <;> by_cases hib : i = b <;> by_cases hic : i = c <;>
    simp only [hia, hib, hic, ite_true, ite_false] <;> subst_vars <;> simp_all

/-- **Adding a circulation breaks balance** against the pattern. -/
theorem driveLoop_not_balanced {k : ι → ι → ℝ} {π : ι → ℝ} (hbal : Balanced k π) {ε : ℝ}
    (hε : ε ≠ 0) {a b c : ι} (hab : a ≠ b) (hbc : b ≠ c) (hca : c ≠ a) (ha : π a ≠ 0) :
    ¬ Balanced (driveLoop k π ε a b c) π := by
  intro h
  have h1 := h a b
  have h0 := hbal a b
  simp only [driveLoop, hab, hbc, hca, hab.symm, hbc.symm, hca.symm, and_self, and_true,
    true_and, and_false, false_and, ite_true, ite_false, add_zero] at h1
  have : ε / π a * π a = ε := div_mul_cancel₀ ε ha
  apply hε
  nlinarith

omit [DecidableEq ι] in
theorem balanced_smul {k : ι → ι → ℝ} {σ : ι → ℝ} (h : Balanced k σ) {a : ℝ} (ha : a ≠ 0) :
    Balanced k (fun i => a⁻¹ * σ i) := by
  intro i j
  have := h i j
  calc k i j * (a⁻¹ * σ i) = a⁻¹ * (k i j * σ i) := by ring
    _ = a⁻¹ * (k j i * σ j) := by rw [this]
    _ = _ := by ring

/-- **The settled pattern does not show balance, in general.** Take any law balanced against a
positive pattern `π` with non-negative rates on a connected set, and add a circulation of
strength `ε > 0` round three distinct places. The new law has the same settled pattern `π`
(`driveLoop_settled`) and is balanced against no positive pattern at all. -/
theorem driveLoop_not_balanced_any [Nonempty ι] {k : ι → ι → ℝ} {π : ι → ℝ}
    (hk : ∀ i j, 0 ≤ k i j) (hπ : ∀ i, 0 < π i) (hbal : Balanced k π) (hconn : Connected k)
    {ε : ℝ} (hε : 0 < ε) {a b c : ι} (hab : a ≠ b) (hbc : b ≠ c) (hca : c ≠ a) {σ : ι → ℝ}
    (hσ : ∀ i, 0 < σ i) : ¬ Balanced (driveLoop k π ε a b c) σ := by
  intro hσb
  set k' := driveLoop k π ε a b c
  have hk' : ∀ i j, 0 ≤ k' i j := fun i j => by
    simp only [k', driveLoop]
    have := hk i j
    have h1 : 0 ≤ ε / π a := div_nonneg hε.le (hπ a).le
    have h2 : 0 ≤ ε / π b := div_nonneg hε.le (hπ b).le
    have h3 : 0 ≤ ε / π c := div_nonneg hε.le (hπ c).le
    split_ifs <;> linarith
  have hlink : ∀ i j, Linked k i j → Linked k' i j := fun i j h => by
    simp only [Linked, k', driveLoop] at h ⊢
    have h1 : 0 ≤ ε / π a := div_nonneg hε.le (hπ a).le
    have h2 : 0 ≤ ε / π b := div_nonneg hε.le (hπ b).le
    have h3 : 0 ≤ ε / π c := div_nonneg hε.le (hπ c).le
    split_ifs <;> linarith
  have hconn' : Connected k' := fun i j => Relation.ReflTransGen.mono (fun a b h => hlink a b h) i j (hconn i j)
  obtain ⟨τ, hτ, hsmall⟩ := exists_small_step hk'
  obtain ⟨c0, -, -, -, -, huniq⟩ := flowRun_tendsto_any hτ hk' hconn' hsmall
  have hπs : Settled k' π :=
    driveLoop_settled hbal.settled ε (hπ a).ne' (hπ b).ne' (hπ c).ne'
  have hσs : Settled k' σ := hσb.settled
  have htπ : 0 < total π := Finset.sum_pos (fun i _ => hπ i) Finset.univ_nonempty
  have htσ : 0 < total σ := Finset.sum_pos (fun i _ => hσ i) Finset.univ_nonempty
  have hratio : ∀ i, π i = (total π / total σ) * σ i := fun i => by
    rw [huniq π hπs i, huniq σ hσs i]
    field_simp
  have hne : total π / total σ ≠ 0 := (div_pos htπ htσ).ne'
  have hπb : Balanced k' π := by
    have := balanced_smul hσb (inv_ne_zero hne)
    have e : (fun i => (total π / total σ)⁻¹⁻¹ * σ i) = π := funext fun i => by
      rw [inv_inv, ← hratio]
    rw [inv_inv] at this
    simpa [← hratio] using this
  exact driveLoop_not_balanced hbal hε.ne' hab hbc hca (hπ a).ne' hπb

end Drive

/-! ## 6. The small examples, by exact arithmetic -/

open Fin.NatCast in
/-- Places round a cycle `i → i + 1` that are each linked to the next form a connected set. -/
theorem connected_of_cycle {n : ℕ} [NeZero n] (k : Fin n → Fin n → ℝ)
    (h : ∀ i, Linked k i (i + 1)) : Connected k := by
  have hm : ∀ (i : Fin n) (m : ℕ), Relation.ReflTransGen (Linked k) i (i + (m : Fin n)) := by
    intro i m
    induction m with
    | zero => simpa using Relation.ReflTransGen.refl
    | succ m ih =>
      have := h (i + (m : Fin n))
      rw [Nat.cast_succ, ← add_assoc]
      exact ih.tail this
  intro i j
  have := hm i (j - i).val
  rwa [Fin.cast_val_eq_self, add_sub_cancel] at this

/-- A tool only: the plain sum of squares. -/
def sqNorm (u : ι → ℝ) : ℝ := ∑ i, u i ^ 2

/-- A run from a pattern the gain map scales by `μ` scales by `1 + τ μ` at each step. -/
theorem flowRun_eigen {τ : ℝ} {k : ι → ι → ℝ} {x : ι → ℝ} {μ : ℝ}
    (hx : ∀ i, netFlow k x i = μ * x i) (n : ℕ) :
    flowRun τ k x n = fun i => (1 + τ * μ) ^ n * x i := by
  induction n with
  | zero => funext i; simp [flowRun]
  | succ n ih =>
    rw [flowRun, ih]
    have h := flowStep_smul τ k ((1 + τ * μ) ^ n) x
    have e : (fun i => (1 + τ * μ) ^ n * x i) = (1 + τ * μ) ^ n • x := by
      funext i; simp
    rw [e, h]
    funext i
    simp only [Pi.smul_apply, smul_eq_mul, flowStep, hx i, pow_succ]
    ring

/-! ### The triangle with a circulating bias (statements 1 and 2) -/

/-- ADDED candidate encoding, adopts nothing. Three places in a triangle; the rate is `3/2` one way
round (`0 → 1 → 2 → 0`) and `1` the other way (the reviewer's example). -/
def triRate : Fin 3 → Fin 3 → ℝ := ![![0, 3/2, 1], ![1, 0, 3/2], ![3/2, 1, 0]]

theorem tri_nonneg : ∀ i j, 0 ≤ triRate i j := by
  intro i j; fin_cases i <;> fin_cases j <;> norm_num [triRate]

theorem tri_connected : Connected triRate :=
  connected_of_cycle _ fun i => by fin_cases i <;> norm_num [Linked, triRate]

/-- **The even pattern is settled** under the triangle law. -/
theorem tri_settled_even : Settled triRate (fun _ => 1) := by
  intro i; fin_cases i <;> norm_num [netFlow, Fin.sum_univ_three, triRate]

/-- The settled states of the triangle law are exactly the even ones. -/
theorem tri_settled_iff (v : Fin 3 → ℝ) : Settled triRate v ↔ ∀ i j, v i = v j := by
  constructor
  · intro hv
    have h0 := hv 0
    have h1 := hv 1
    norm_num [netFlow, Fin.sum_univ_three, triRate] at h0 h1
    have e01 : v 0 = v 1 := by linarith
    have e12 : v 1 = v 2 := by linarith
    intro i j; fin_cases i <;> fin_cases j <;> simp <;> linarith
  · intro h
    have e : v = fun _ => v 0 * 1 := funext fun i => by rw [h i 0]; ring
    rw [e]
    exact tri_settled_even.smul (v 0)

/-- **The triangle law is balanced against no pattern but zero**, in particular against no
positive pattern, though its settled pattern is even. -/
theorem tri_balanced_eq_zero {π : Fin 3 → ℝ} (hb : Balanced triRate π) : π = 0 := by
  have h01 := hb 0 1
  have h12 := hb 1 2
  have h20 := hb 2 0
  norm_num [triRate] at h01 h12 h20
  have h0 : π 0 = 0 := by nlinarith
  funext i; fin_cases i <;> simp <;> nlinarith

theorem tri_not_balanced {π : Fin 3 → ℝ} (hπ : ∀ i, 0 < π i) : ¬ Balanced triRate π := by
  intro hb
  have := congrFun (tri_balanced_eq_zero hb) 0
  have := hπ 0
  simp_all

/-- The net current at the even pattern is `1/2` on each link of the loop `0 → 1 → 2 → 0`. -/
theorem tri_current :
    current triRate (fun _ => 1) 0 1 = 1/2 ∧ current triRate (fun _ => 1) 1 2 = 1/2 ∧
      current triRate (fun _ => 1) 2 0 = 1/2 := by
  norm_num [current, triRate]

/-- **The triangle has a rotation pattern**: the gain map turns `x = (2, −1, −1)` and
`y = (0, √3, −√3)` into each other as the eigenvalue `−15/4 ± (√3/4) i` does. -/
theorem tri_rotation :
    (∀ i, netFlow triRate ![2, -1, -1] i
        = (-15/4) * ![2, -1, -1] i - (-(Real.sqrt 3) / 4) * ![0, Real.sqrt 3, -Real.sqrt 3] i) ∧
      (∀ i, netFlow triRate ![0, Real.sqrt 3, -Real.sqrt 3] i
        = (-(Real.sqrt 3) / 4) * ![2, -1, -1] i + (-15/4) * ![0, Real.sqrt 3, -Real.sqrt 3] i) := by
  have hs : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  constructor <;> intro i <;> fin_cases i <;>
    simp [netFlow, Fin.sum_univ_three, triRate] <;> nlinarith [hs]

/-- The rotation alone already shows the triangle law is balanced against no positive pattern. -/
theorem tri_not_balanced_by_rotation {π : Fin 3 → ℝ} (hπ : ∀ i, 0 < π i) :
    ¬ Balanced triRate π := by
  intro hb
  have h3 : Real.sqrt 3 ≠ 0 := by positivity
  obtain ⟨hx, -⟩ := rotation_not_balanced hπ hb (by
    intro h; apply h3; linarith) tri_rotation.1 tri_rotation.2
  have := congrFun hx 0
  norm_num at this

/-! ### A driven law that fades with no rotation (statement 5, the reviewer's example) -/

/-- ADDED candidate encoding, adopts nothing. Rates `1` each way between places 0 and 1 and
between 1 and 2, and `1` one way from 2 to 0. -/
def realRate : Fin 3 → Fin 3 → ℝ := ![![0, 1, 0], ![1, 0, 1], ![1, 1, 0]]

theorem real_nonneg : ∀ i j, 0 ≤ realRate i j := by
  intro i j; fin_cases i <;> fin_cases j <;> norm_num [realRate]

theorem real_connected : Connected realRate :=
  connected_of_cycle _ fun i => by fin_cases i <;> norm_num [Linked, realRate]

theorem real_settled : Settled realRate ![3, 2, 1] := by
  intro i; fin_cases i <;> norm_num [netFlow, Fin.sum_univ_three, realRate]

theorem real_current :
    current realRate ![3, 2, 1] 0 1 = 1 ∧ current realRate ![3, 2, 1] 1 2 = 1 ∧
      current realRate ![3, 2, 1] 2 0 = 1 := by
  norm_num [current, realRate]

theorem real_balanced_eq_zero {π : Fin 3 → ℝ} (hb : Balanced realRate π) : π = 0 := by
  have h01 := hb 0 1
  have h12 := hb 1 2
  have h02 := hb 0 2
  norm_num [realRate] at h01 h12 h02
  funext i; fin_cases i <;> simp <;> linarith

/-- **A driven law that fades with no rotation.** Every disturbance (total zero) of this driven
law is the sum of two patterns that shrink by the real factors `1 − 2τ` and `1 − 3τ` at each
step. -/
theorem real_run (τ : ℝ) {e : Fin 3 → ℝ} (he : total e = 0) (n : ℕ) :
    flowRun τ realRate e n
      = fun i => (1 - 2 * τ) ^ n * e 0 * ![1, 0, -1] i + (1 - 3 * τ) ^ n * e 1 * ![0, 1, -1] i := by
  have h2 : e 2 = -e 0 - e 1 := by
    simp only [total, Fin.sum_univ_three] at he; linarith
  induction n with
  | zero => funext i; fin_cases i <;> simp [flowRun, h2]; ring
  | succ n ih =>
    rw [flowRun, ih]
    funext i
    fin_cases i <;> simp [flowStep, netFlow, Fin.sum_univ_three, realRate, pow_succ] <;> ring

/-! ### Easing: three places in a line (statement 3) -/

/-- ADDED candidate encoding, adopts nothing. Three places in a line, rate `1` each way between
places 0 and 1 and rate `b` each way between places 1 and 2. -/
def lineRate (b : ℝ) : Fin 3 → Fin 3 → ℝ := ![![0, 1, 0], ![1, 0, b], ![0, b, 0]]

/-- The line law is the easing law (reading (b)) with unit links on the path and eases `(1, b)`. -/
theorem line_eq_ease (b : ℝ) :
    lineRate b = easeRate ![![0, 1, 0], ![1, 0, 1], ![0, 1, 0]] ![![1, 1, 1], ![1, 1, b], ![1, b, 1]] := by
  funext i j; fin_cases i <;> fin_cases j <;> simp [lineRate, easeRate]

/-- **Easing leaves the settled pattern even**, for every positive ease `b`. -/
theorem line_settled_even {b : ℝ} (hb : 0 < b) {v : Fin 3 → ℝ} (hv : Settled (lineRate b) v)
    (i j : Fin 3) : v i = v j := by
  have h0 := hv 0
  have h2 := hv 2
  norm_num [netFlow, Fin.sum_univ_three, lineRate] at h0 h2
  have e01 : v 0 = v 1 := by linarith
  have e12 : v 1 = v 2 := by
    have : b * (v 1 - v 2) = 0 := by linarith
    rcases mul_eq_zero.mp this with h | h
    · linarith
    · linarith
  fin_cases i <;> fin_cases j <;> simp <;> linarith

theorem line_even_settled (b : ℝ) : Settled (lineRate b) (fun _ => 1) := by
  intro i; fin_cases i <;> norm_num [netFlow, Fin.sum_univ_three, lineRate]

/-- Eases `(1, 1)`: the gain map's fading patterns `(1, 0, −1)` (rate 1) and `(1, −2, 1)`
(rate 3). -/
theorem line11_modes :
    (∀ i, netFlow (lineRate 1) ![1, 0, -1] i = -1 * ![1, 0, -1] i) ∧
      (∀ i, netFlow (lineRate 1) ![1, -2, 1] i = -3 * ![1, -2, 1] i) := by
  constructor <;> intro i <;> fin_cases i <;> norm_num [netFlow, Fin.sum_univ_three, lineRate]

/-- Eases `(1, 2)`: the fading patterns `(1, √3 − 2, 1 − √3)` (rate `3 − √3`) and
`(1, −2 − √3, 1 + √3)` (rate `3 + √3`). -/
theorem line12_modes :
    (∀ i, netFlow (lineRate 2) ![1, Real.sqrt 3 - 2, 1 - Real.sqrt 3] i
        = (Real.sqrt 3 - 3) * ![1, Real.sqrt 3 - 2, 1 - Real.sqrt 3] i) ∧
      (∀ i, netFlow (lineRate 2) ![1, -2 - Real.sqrt 3, 1 + Real.sqrt 3] i
        = (-3 - Real.sqrt 3) * ![1, -2 - Real.sqrt 3, 1 + Real.sqrt 3] i) := by
  have hs : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  constructor <;> intro i <;> fin_cases i <;>
    simp [netFlow, Fin.sum_univ_three, lineRate] <;> nlinarith [hs]

/-- The slowest pattern of eases `(1, 1)` fades by exactly `1 − τ` per step. -/
theorem line11_slow_run (τ : ℝ) (n : ℕ) :
    flowRun τ (lineRate 1) ![1, 0, -1] n = fun i => (1 - τ) ^ n * ![1, 0, -1] i := by
  rw [flowRun_eigen line11_modes.1]
  funext i; congr 2; ring

/-- The slowest pattern of eases `(1, 2)` fades by exactly `1 − (3 − √3) τ` per step. -/
theorem line12_slow_run (τ : ℝ) (n : ℕ) :
    flowRun τ (lineRate 2) ![1, Real.sqrt 3 - 2, 1 - Real.sqrt 3] n
      = fun i => (1 - (3 - Real.sqrt 3) * τ) ^ n * ![1, Real.sqrt 3 - 2, 1 - Real.sqrt 3] i := by
  rw [flowRun_eigen line12_modes.1]
  funext i; congr 2; ring

/-- No disturbance under eases `(1, 1)` fades slower than `1 − τ` per step, for `0 ≤ τ ≤ 1/2`
(the strict step condition of this law is `τ < 1/2`). -/
theorem line11_step_bound {τ : ℝ} (h0 : 0 ≤ τ) (h1 : τ ≤ 1/2) {e : Fin 3 → ℝ}
    (he : total e = 0) :
    sqNorm (flowStep τ (lineRate 1) e) ≤ (1 - τ) ^ 2 * sqNorm e := by
  have h2 : e 2 = -e 0 - e 1 := by
    simp only [total, Fin.sum_univ_three] at he; linarith
  have key : 6 * ((1 - τ) ^ 2 * sqNorm e - sqNorm (flowStep τ (lineRate 1) e))
      = 4 * τ * (1 - 2 * τ) * (e 0 - 2 * e 1 + e 2) ^ 2 := by
    simp only [sqNorm, flowStep, netFlow, Fin.sum_univ_three, lineRate]
    norm_num
    rw [h2]
    ring
  have : 0 ≤ 4 * τ * (1 - 2 * τ) * (e 0 - 2 * e 1 + e 2) ^ 2 :=
    mul_nonneg (mul_nonneg (by linarith) (by linarith)) (sq_nonneg _)
  linarith

/-- No disturbance under eases `(1, 2)` fades slower than `1 − (3 − √3) τ` per step, for
`0 ≤ τ ≤ 1/3` (the strict step condition of this law is `τ < 1/3`). -/
theorem line12_step_bound {τ : ℝ} (h0 : 0 ≤ τ) (h1 : τ ≤ 1/3) {e : Fin 3 → ℝ}
    (he : total e = 0) :
    sqNorm (flowStep τ (lineRate 2) e) ≤ (1 - (3 - Real.sqrt 3) * τ) ^ 2 * sqNorm e := by
  set s := Real.sqrt 3 with hsdef
  have hs : s ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hs0 : 0 < s := by positivity
  have h2 : e 2 = -e 0 - e 1 := by
    simp only [total, Fin.sum_univ_three] at he; linarith
  have key : (12 + 6 * s) * ((1 - (3 - s) * τ) ^ 2 * sqNorm e - sqNorm (flowStep τ (lineRate 2) e))
      = 4 * s * τ * (1 - 3 * τ) * (e 0 - (2 + s) * e 1 + (1 + s) * e 2) ^ 2 := by
    simp only [sqNorm, flowStep, netFlow, Fin.sum_univ_three, lineRate]
    norm_num
    rw [h2]
    linear_combination ((-24)*τ*(e 1)^2 + (24)*τ*(e 0)^2 + (96)*τ^2*(e 1)^2 + (24)*τ^2*(e 0)*(e 1)
      + (-48)*τ^2*(e 0)^2 + (-16)*s*τ*(e 1)^2 + (-16)*s*τ*(e 0)*(e 1) + (-4)*s*τ*(e 0)^2
      + (60)*s*τ^2*(e 1)^2 + (60)*s*τ^2*(e 0)*(e 1) + (24)*s*τ^2*(e 0)^2) * hs
  have hr : 0 ≤ 4 * s * τ * (1 - 3 * τ) * (e 0 - (2 + s) * e 1 + (1 + s) * e 2) ^ 2 :=
    mul_nonneg (mul_nonneg (mul_nonneg (by linarith) h0) (by linarith)) (sq_nonneg _)
  have hpos : 0 < 12 + 6 * s := by linarith
  have : 0 ≤ (1 - (3 - s) * τ) ^ 2 * sqNorm e - sqNorm (flowStep τ (lineRate 2) e) := by
    by_contra h
    push Not at h
    nlinarith
  linarith

/-- Iterating the one-step bounds: every disturbance's run is bounded by the slowest rate. -/
theorem sqNorm_run_bound {τ ρ : ℝ} {k : Fin 3 → Fin 3 → ℝ}
    (hstep : ∀ e : Fin 3 → ℝ, total e = 0 → sqNorm (flowStep τ k e) ≤ ρ ^ 2 * sqNorm e)
    {e : Fin 3 → ℝ} (he : total e = 0) (n : ℕ) :
    sqNorm (flowRun τ k e n) ≤ ρ ^ (2 * n) * sqNorm e := by
  induction n with
  | zero => simp [flowRun]
  | succ n ih =>
    have ht : total (flowRun τ k e n) = 0 := by rw [total_flowRun, he]
    calc sqNorm (flowRun τ k e (n + 1)) ≤ ρ ^ 2 * sqNorm (flowRun τ k e n) := hstep _ ht
      _ ≤ ρ ^ 2 * (ρ ^ (2 * n) * sqNorm e) := mul_le_mul_of_nonneg_left ih (sq_nonneg _)
      _ = ρ ^ (2 * (n + 1)) * sqNorm e := by ring

/-- **Easing changes how a disturbance fades.** At every step `τ > 0`, the slowest rate of
eases `(1, 2)` is strictly faster than that of eases `(1, 1)`: `1 − (3 − √3) τ < 1 − τ`; and the
slowest pattern changes, since `(1, √3 − 2, 1 − √3)` is not a multiple of `(1, 0, −1)`. -/
theorem line_slowest_differ {τ : ℝ} (hτ : 0 < τ) :
    1 - (3 - Real.sqrt 3) * τ < 1 - τ ∧
      ¬ ∃ a : ℝ, ∀ i, ![1, Real.sqrt 3 - 2, 1 - Real.sqrt 3] i = a * ![1, 0, -1] i := by
  have hs : Real.sqrt 3 < 2 := by
    rw [show (2 : ℝ) = Real.sqrt 4 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  refine ⟨by nlinarith, ?_⟩
  rintro ⟨a, ha⟩
  have h1 := ha 1
  simp at h1
  linarith

/-! ### Step size (statement 4) -/

/-- ADDED candidate encoding, adopts nothing. Four places on a ring, rate `1` each way between
neighbours. -/
def ringRate : Fin 4 → Fin 4 → ℝ :=
  ![![0, 1, 0, 1], ![1, 0, 1, 0], ![0, 1, 0, 1], ![1, 0, 1, 0]]

theorem ring_nonneg : ∀ i j, 0 ≤ ringRate i j := by
  intro i j; fin_cases i <;> fin_cases j <;> norm_num [ringRate]

theorem ring_connected : Connected ringRate :=
  connected_of_cycle _ fun i => by fin_cases i <;> norm_num [Linked, ringRate]

theorem ring_balanced : Balanced ringRate (fun _ => 1) := by
  intro i j; fin_cases i <;> fin_cases j <;> norm_num [ringRate]

/-- Step `0.49` satisfies the strict step condition of `flowRun_tendsto` (`0.49 · 2 < 1`). -/
theorem ring_step_condition : ∀ i, (49/100 : ℝ) * ∑ j, ringRate i j < 1 := by
  intro i; fin_cases i <;> norm_num [Fin.sum_univ_four, ringRate]

/-- **The ring at step `0.49`, exactly.** Every disturbance (total zero) is the sum of a part
that shrinks by `1/50` per step and the alternating pattern `(1, −1, 1, −1)`, which is multiplied
by `−24/25` per step: it flips sign at every step while it fades, and it is the slowest. -/
theorem ring_run {e : Fin 4 → ℝ} (he : total e = 0) (n : ℕ) :
    flowRun (49/100) ringRate e n = fun i =>
      (1/50 : ℝ) ^ n * ((e 0 - e 2) / 2 * ![1, 0, -1, 0] i + (e 1 - e 3) / 2 * ![0, 1, 0, -1] i)
        + (-24/25 : ℝ) ^ n * ((e 0 - e 1 + e 2 - e 3) / 4 * ![1, -1, 1, -1] i) := by
  have h3 : e 3 = -e 0 - e 1 - e 2 := by
    simp only [total, Fin.sum_univ_four] at he; linarith
  induction n with
  | zero => funext i; fin_cases i <;> simp [flowRun] <;> linarith
  | succ n ih =>
    rw [flowRun, ih]
    funext i
    fin_cases i <;> simp [flowStep, netFlow, Fin.sum_univ_four, ringRate, pow_succ] <;> ring

/-- The alternating pattern on the ring at step `0.49`: multiplied by `(−24/25)^n`. -/
theorem ring_alternating (n : ℕ) :
    flowRun (49/100) ringRate ![1, -1, 1, -1] n = fun i => (-24/25 : ℝ) ^ n * ![1, -1, 1, -1] i := by
  rw [ring_run (by simp [total, Fin.sum_univ_four])]
  funext i; fin_cases i <;> simp <;> norm_num

/-- Its value at place 0 is positive after an even number of steps, negative after an odd number,
and tends to zero. -/
theorem ring_alternating_sign (n : ℕ) :
    (Even n → 0 < flowRun (49/100) ringRate ![1, -1, 1, -1] n 0) ∧
      (Odd n → flowRun (49/100) ringRate ![1, -1, 1, -1] n 0 < 0) := by
  rw [ring_alternating]
  simp only [Matrix.cons_val_zero, mul_one]
  exact ⟨fun h => h.pow_pos (by norm_num), fun h => h.pow_neg (by norm_num)⟩

theorem ring_alternating_tendsto :
    Tendsto (fun n => flowRun (49/100) ringRate ![1, -1, 1, -1] n 0) atTop (𝓝 0) := by
  have h : (fun n => flowRun (49/100) ringRate ![1, -1, 1, -1] n 0) = fun n => (-24/25 : ℝ) ^ n := by
    funext n; rw [ring_alternating]; simp
  rw [h]
  exact tendsto_pow_atTop_nhds_zero_of_abs_lt_one (by norm_num [abs_div])

/-- ADDED candidate encoding, adopts nothing. Two places, rate `1` each way. -/
def swapRate : Fin 2 → Fin 2 → ℝ := ![![0, 1], ![1, 0]]

theorem swap_balanced : Balanced swapRate (fun _ => 1) := by
  intro i j; fin_cases i <;> fin_cases j <;> norm_num [swapRate]

theorem swap_connected : Connected swapRate :=
  connected_of_cycle _ fun i => by fin_cases i <;> norm_num [Linked, swapRate]

/-- Step `1` is the boundary: each place sends out exactly what it holds. -/
theorem swap_boundary : ∀ i, (1 : ℝ) * ∑ j, swapRate i j = 1 := by
  intro i; fin_cases i <;> norm_num [Fin.sum_univ_two, swapRate]

theorem swap_run (n : ℕ) :
    flowRun 1 swapRate ![1, 0] n = ![(1 + (-1) ^ n) / 2, (1 - (-1) ^ n) / 2] := by
  induction n with
  | zero => funext i; fin_cases i <;> simp [flowRun]
  | succ n ih =>
    rw [flowRun, ih]
    funext i
    fin_cases i <;> simp [flowStep, netFlow, Fin.sum_univ_two, swapRate, pow_succ] <;> ring

/-- **A balanced law that cycles for ever with period two at the boundary step.** -/
theorem swap_period_two (n : ℕ) : flowRun 1 swapRate ![1, 0] (n + 2) = flowRun 1 swapRate ![1, 0] n ∧
    flowRun 1 swapRate ![1, 0] 1 ≠ ![1, 0] := by
  refine ⟨by rw [swap_run, swap_run, pow_add]; norm_num, fun h => ?_⟩
  have := congrFun h 0
  rw [swap_run] at this
  norm_num at this

theorem swap_not_tendsto : ¬ ∃ L, Tendsto (fun n => flowRun 1 swapRate ![1, 0] n 0) atTop (𝓝 L) := by
  rintro ⟨L, hL⟩
  have hev : Tendsto (fun n : ℕ => 2 * n) atTop atTop :=
    Filter.tendsto_atTop_atTop.mpr fun b => ⟨b, fun a ha => by omega⟩
  have hod : Tendsto (fun n : ℕ => 2 * n + 1) atTop atTop :=
    Filter.tendsto_atTop_atTop.mpr fun b => ⟨b, fun a ha => by omega⟩
  have h1 := hL.comp hev
  have h0 := hL.comp hod
  have e1 : ((fun n => flowRun 1 swapRate ![1, 0] n 0) ∘ fun n : ℕ => 2 * n) = fun _ => 1 := by
    funext n; simp [swap_run, pow_mul]
  have e0 : ((fun n => flowRun 1 swapRate ![1, 0] n 0) ∘ fun n : ℕ => 2 * n + 1) = fun _ => 0 := by
    funext n; simp [swap_run, pow_succ, pow_mul]
  rw [e1] at h1
  rw [e0] at h0
  have := tendsto_nhds_unique tendsto_const_nhds h1
  have := tendsto_nhds_unique tendsto_const_nhds h0
  linarith

/-- **Beyond the boundary a run can diverge**: two places, rate `1` each way, step `3`. -/
theorem swap3_run (n : ℕ) : flowRun 3 swapRate ![1, -1] n = fun i => (-5 : ℝ) ^ n * ![1, -1] i := by
  rw [flowRun_eigen (μ := -2) (by intro i; fin_cases i <;> norm_num [netFlow, Fin.sum_univ_two, swapRate])]
  funext i; congr 2; norm_num

theorem swap3_unbounded (B : ℝ) : ∃ n, B < |flowRun 3 swapRate ![1, -1] n 0| := by
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt B (by norm_num : (1 : ℝ) < 5)
  refine ⟨n, ?_⟩
  rw [swap3_run]
  simp [abs_pow]
  exact hn

/-- ADDED candidate encoding, adopts nothing. Three places with rate `1` one way round
(`0 → 1 → 2 → 0`) and nothing back. -/
def onewayRate : Fin 3 → Fin 3 → ℝ := ![![0, 1, 0], ![0, 0, 1], ![1, 0, 0]]

theorem oneway_connected : Connected onewayRate :=
  connected_of_cycle _ fun i => by fin_cases i <;> norm_num [Linked, onewayRate]

theorem oneway_boundary : ∀ i, (1 : ℝ) * ∑ j, onewayRate i j = 1 := by
  intro i; fin_cases i <;> norm_num [Fin.sum_univ_three, onewayRate]

theorem oneway_balanced_eq_zero {π : Fin 3 → ℝ} (hb : Balanced onewayRate π) : π = 0 := by
  have h01 := hb 0 1
  have h12 := hb 1 2
  have h20 := hb 2 0
  norm_num [onewayRate] at h01 h12 h20
  funext i; fin_cases i <;> simp <;> linarith

/-- At the boundary step the one-way loop moves everything one place on. -/
theorem oneway_step (u : Fin 3 → ℝ) : flowStep 1 onewayRate u = ![u 2, u 0, u 1] := by
  funext i; fin_cases i <;> simp [flowStep, netFlow, Fin.sum_univ_three, onewayRate]

/-- **A driven law that cycles for ever with period three at the boundary step**: a rotation
round the loop, which no balanced law can do (`balanced_periodic_two`). -/
theorem oneway_period_three (u : Fin 3 → ℝ) :
    flowRun 1 onewayRate u 3 = u ∧
      (flowRun 1 onewayRate ![1, 0, 0] 1 ≠ ![1, 0, 0]) ∧
      (flowRun 1 onewayRate ![1, 0, 0] 2 ≠ ![1, 0, 0]) := by
  refine ⟨?_, ?_, ?_⟩
  · simp only [flowRun, oneway_step]
    funext i; fin_cases i <;> simp
  · intro h; have := congrFun h 0; simp [flowRun, oneway_step] at this
  · intro h; have := congrFun h 0; simp [flowRun, oneway_step] at this

/-! ## 7. The pattern-free form of balance: products round loops (Kolmogorov's criterion) -/

/-- **Balance makes every loop product agree (the easy direction of Kolmogorov's criterion).**
If the rates are balanced against a positive pattern, then round every closed loop of places
`p 0, p 1, …, p L = p 0` the product of the rates going round one way equals the product going
round the other way. No sign condition on the rates is used. -/
theorem balanced_loop_product {k : ι → ι → ℝ} {π : ι → ℝ} (hπ : ∀ i, 0 < π i)
    (hb : Balanced k π) (p : ℕ → ι) (L : ℕ) (hL : p L = p 0) :
    ∏ t ∈ Finset.range L, k (p t) (p (t + 1)) = ∏ t ∈ Finset.range L, k (p (t + 1)) (p t) := by
  have hprod : (∏ t ∈ Finset.range L, k (p t) (p (t + 1))) * ∏ t ∈ Finset.range L, π (p t)
      = (∏ t ∈ Finset.range L, k (p (t + 1)) (p t)) * ∏ t ∈ Finset.range L, π (p (t + 1)) := by
    rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun t _ => hb _ _
  have hshift : ∏ t ∈ Finset.range L, π (p (t + 1)) = ∏ t ∈ Finset.range L, π (p t) := by
    have h1 := Finset.prod_range_succ (fun t => π (p t)) L
    have h2 := Finset.prod_range_succ' (fun t => π (p t)) L
    rw [hL] at h1
    exact mul_right_cancel₀ (hπ (p 0)).ne' (h2.symm.trans h1)
  rw [hshift] at hprod
  exact mul_right_cancel₀ (Finset.prod_pos fun t _ => hπ (p t)).ne' hprod

/-- **The converse on a triangle.** Three places with every rate between distinct places
positive: if the product of the rates round the loop one way equals the product the other way,
the law is balanced against a positive pattern. -/
theorem triangle_balanced_of_loop {k : Fin 3 → Fin 3 → ℝ} (hpos : ∀ i j, i ≠ j → 0 < k i j)
    (hcyc : k 0 1 * k 1 2 * k 2 0 = k 1 0 * k 2 1 * k 0 2) :
    ∃ π : Fin 3 → ℝ, (∀ i, 0 < π i) ∧ Balanced k π := by
  have h01 := hpos 0 1 (by decide)
  have h10 := hpos 1 0 (by decide)
  have h12 := hpos 1 2 (by decide)
  have h21 := hpos 2 1 (by decide)
  have h02 := hpos 0 2 (by decide)
  have h20 := hpos 2 0 (by decide)
  refine ⟨![1, k 0 1 / k 1 0, k 0 1 * k 1 2 / (k 1 0 * k 2 1)], ?_, ?_⟩
  · intro i; fin_cases i <;> simp <;> positivity
  · intro i j
    fin_cases i <;> fin_cases j <;> simp <;> field_simp <;> linarith

/-- The loop `0 → 1 → 2 → 0` as a sequence of places. -/
def triLoop : ℕ → Fin 3 := fun t => if t = 1 then 1 else if t = 2 then 2 else 0

/-- **Kolmogorov's criterion on a triangle**: with every rate between distinct places positive,
the law is balanced against some positive pattern exactly when its two loop products agree. -/
theorem triangle_balanced_iff_loop {k : Fin 3 → Fin 3 → ℝ} (hpos : ∀ i j, i ≠ j → 0 < k i j) :
    (∃ π : Fin 3 → ℝ, (∀ i, 0 < π i) ∧ Balanced k π) ↔
      k 0 1 * k 1 2 * k 2 0 = k 1 0 * k 2 1 * k 0 2 := by
  constructor
  · rintro ⟨π, hπ, hb⟩
    have h := balanced_loop_product hπ hb triLoop 3 (by simp [triLoop])
    simp [Finset.prod_range_succ, triLoop] at h
    linarith
  · exact triangle_balanced_of_loop hpos

/-- The triangle of statement 1 in this form: its loop product one way is `27/8`, the other way
`1`; their ratio is not one, so it is balanced against no positive pattern. -/
theorem tri_loop_products :
    triRate 0 1 * triRate 1 2 * triRate 2 0 = 27/8 ∧ triRate 1 0 * triRate 2 1 * triRate 0 2 = 1 := by
  norm_num [triRate]

end

end ObeliskV1.DriftDiffusion.BalancedOrDriven
