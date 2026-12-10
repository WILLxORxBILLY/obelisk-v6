import Mathlib
import ObeliskV6.Analysis.Information.Conditional

/-!
# The entropy test for strong lumpability

Mathlib, natural logarithm. Uses `Shannon` (`relEnt`, `gibbs_pt`, `gibbs_pt_strict`) and
`Conditional` (`condEnt`, `coarse`, `glue`, `condEnt_coarse_sub`). The reading is that of
`Obelisk.Readings.Dynamics.Lumpable`: a chain on the fine states `I` with step `K x y` (the chance
of `y` next given `x` now, nonnegative, each row summing to one), a reduction `q : I → B`, and
`blockM x b`, the chance that the next state lies in block `b`. The chain is **strongly lumpable**
(Kemeny–Snell) when `blockM x b` depends on `x` only through `q x` (`StrongLump`).

Take any law `p` of the present state with every `p x > 0`, and let `joint (x, b) = p x · blockM x b`
be the law of the present fine state and the next block. Then `H(Z_{t+1} | X_t)` is
`condEnt joint` and `H(Z_{t+1} | Z_t)` is `condEnt (coarse q joint)`.

**Proved.**
* `relEnt_eq_zero_nonneg`: Gibbs's equality case for nonnegative laws with equal totals and
  `q > 0` wherever `p > 0`: `relEnt p q = 0` forces `p = q`.
* `entropy_test`: **`H(Z_{t+1} | Z_t) = H(Z_{t+1} | X_t)` exactly when the chain is strongly
  lumpable for `q`**, for any one present law with full support; no aperiodicity, no stationarity.
  Coarsening the condition from `X_t` to `Z_t` loses exactly the conditional mutual information
  `I(Z_{t+1} ; X_t | Z_t)` (`Conditional.condEnt_coarse_sub`), and it vanishes exactly when the
  next block's law reads the present state only through its block.
-/

namespace ObeliskV6.Analysis.Information.LumpEntropy

open Real Finset ObeliskV6.Analysis.Information.Shannon ObeliskV6.Analysis.Information.Conditional

noncomputable section

/-! ## Gibbs's equality case for nonnegative laws -/

section Gibbs

variable {ι : Type*} [Fintype ι]

theorem relEnt_eq_zero_nonneg {p q : ι → ℝ} (hp : ∀ i, 0 ≤ p i) (hq : ∀ i, 0 ≤ q i)
    (hpq : ∀ i, 0 < p i → 0 < q i) (htot : ∑ i, p i = ∑ i, q i) (h : relEnt p q = 0) : p = q := by
  -- each `p log (p/q) − (p − q)` is `≥ 0`, and they sum to `0`
  have hd : ∀ i, 0 ≤ p i * Real.log (p i / q i) - (p i - q i) := fun i => by
    have := gibbs_pt (hp i) (hq i) (hpq i); linarith
  have hsum : ∑ i, (p i * Real.log (p i / q i) - (p i - q i)) = 0 := by
    rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, htot]
    unfold relEnt at h; rw [h]; ring
  have hz := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => hd i)).mp hsum
  funext i
  have hi := hz i (Finset.mem_univ i)
  rcases (hp i).lt_or_eq with h1 | h1
  · by_contra hne
    have := gibbs_pt_strict h1 (hpq i h1) hne
    linarith
  · rw [← h1] at hi ⊢; simp at hi; linarith

end Gibbs

/-! ## The chain, the reduction, the test -/

variable {I B : Type*} [Fintype I] [Fintype B] [DecidableEq B]

/-- The chance that the next state lies in block `b`. -/
def blockM (K : I → I → ℝ) (q : I → B) (x : I) (b : B) : ℝ :=
  ∑ y ∈ univ.filter (fun y => q y = b), K x y

/-- **Strong lumpability** (Kemeny–Snell). -/
def StrongLump (K : I → I → ℝ) (q : I → B) : Prop :=
  ∀ x x' b, q x = q x' → blockM K q x b = blockM K q x' b

/-- The law of the present fine state and the next block. -/
def joint (p : I → ℝ) (K : I → I → ℝ) (q : I → B) : I × B → ℝ :=
  fun z => p z.1 * blockM K q z.1 z.2

omit [Fintype B] in
theorem blockM_nonneg {K : I → I → ℝ} (hK : ∀ x y, 0 ≤ K x y) (q : I → B) (x : I) (b : B) :
    0 ≤ blockM K q x b := Finset.sum_nonneg fun _ _ => hK _ _

theorem blockM_sum {K : I → I → ℝ} (hrow : ∀ x, ∑ y, K x y = 1) (q : I → B) (x : I) :
    ∑ b, blockM K q x b = 1 := by
  unfold blockM
  rw [Finset.sum_fiberwise univ q (K x)]; exact hrow x

omit [Fintype B] in
theorem joint_nonneg {p : I → ℝ} (hp : ∀ x, 0 < p x) {K : I → I → ℝ} (hK : ∀ x y, 0 ≤ K x y)
    (q : I → B) (z : I × B) : 0 ≤ joint p K q z :=
  mul_nonneg (hp _).le (blockM_nonneg hK q _ _)

theorem rowTot_joint {p : I → ℝ} {K : I → I → ℝ} (hrow : ∀ x, ∑ y, K x y = 1) (q : I → B) (x : I) :
    rowTot (joint p K q) x = p x := by
  simp only [rowTot, joint]; rw [← Finset.mul_sum, blockM_sum hrow, mul_one]

/-- The mass of the present block `k`. -/
def blockP (p : I → ℝ) (q : I → B) (k : B) : ℝ := ∑ x ∈ univ.filter (fun x => q x = k), p x

omit [Fintype B] in
theorem blockP_pos {p : I → ℝ} (hp : ∀ x, 0 < p x) (q : I → B) (x : I) : 0 < blockP p q (q x) :=
  lt_of_lt_of_le (hp x) (Finset.single_le_sum (f := p) (fun _ _ => (hp _).le)
    (Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩))

theorem rowTot_coarse_joint {p : I → ℝ} {K : I → I → ℝ} (hrow : ∀ x, ∑ y, K x y = 1) (q : I → B)
    (k : B) : rowTot (coarse q (joint p K q)) k = blockP p q k := by
  rw [rowTot_coarse]; unfold blockP
  exact Finset.sum_congr rfl fun x _ => rowTot_joint hrow q x

/-- **The entropy test for strong lumpability.** -/
theorem entropy_test {p : I → ℝ} (hp : ∀ x, 0 < p x) {K : I → I → ℝ} (hK : ∀ x y, 0 ≤ K x y)
    (hrow : ∀ x, ∑ y, K x y = 1) (q : I → B) :
    condEnt (coarse q (joint p K q)) = condEnt (joint p K q) ↔ StrongLump K q := by
  have hJ := joint_nonneg hp hK q
  rw [← sub_eq_zero, condEnt_coarse_sub q hJ]
  -- `glue (x, b) = p x · coarse (q x, b) / blockP (q x)`
  have hglue : ∀ z : I × B, glue q (joint p K q) z =
      p z.1 * coarse q (joint p K q) (q z.1, z.2) / blockP p q (q z.1) := by
    intro z; simp only [glue, rowTot_joint hrow, rowTot_coarse_joint hrow]
  constructor
  · intro h
    have heq := relEnt_eq_zero_nonneg hJ (glue_nonneg q hJ) (fun z hz => glue_pos_of q hJ hz)
      (sum_glue q hJ).symm h
    -- so `blockM x b = coarse (q x, b) / blockP (q x)`, a function of `q x`
    have hb : ∀ x b, blockM K q x b = coarse q (joint p K q) (q x, b) / blockP p q (q x) := by
      intro x b
      have e := congrFun heq (x, b)
      rw [hglue] at e
      simp only [joint] at e
      have hpx := (hp x).ne'
      rw [mul_div_assoc] at e
      exact mul_left_cancel₀ hpx e
    intro x x' b hxx'
    rw [hb x b, hb x' b, hxx']
  · intro hL
    -- lumpable: `joint = glue`
    have heq : joint p K q = glue q (joint p K q) := by
      funext z
      rw [hglue]
      have hc : coarse q (joint p K q) (q z.1, z.2) = blockP p q (q z.1) * blockM K q z.1 z.2 := by
        simp only [coarse, joint, blockP, Finset.sum_mul]
        refine Finset.sum_congr rfl fun x hx => ?_
        rw [hL x z.1 z.2 (Finset.mem_filter.mp hx).2]
      rw [hc]
      have := (blockP_pos hp q z.1).ne'
      simp only [joint]; field_simp
    rw [← heq]
    unfold relEnt
    refine Finset.sum_eq_zero fun z _ => ?_
    rcases (hJ z).lt_or_eq with h | h
    · rw [div_self h.ne', Real.log_one, mul_zero]
    · rw [← h, zero_mul]

end

end ObeliskV6.Analysis.Information.LumpEntropy
