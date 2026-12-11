import ObeliskV6.Analysis.Substrate.CliffordRetentionHierarchy
import ObeliskV6.Analysis.Substrate.CliffordChoiSignLaw
import Mathlib.Analysis.SpecialFunctions.BinaryEntropy

/-!
# Entropy bounds for Clifford sign laws

Mathlib (`ObeliskV6.Analysis.Substrate`). CLASSICAL, on the finite sign laws of
`CliffordSignLaw`; for the sign law of a normalized Choi matrix (`channelSignLaw`) these are
statements about a channel.

Entropies are in nats (`Real.negMulLog`, `Real.binEntropy`); dividing by `log 2` gives bits.
The information of a sign law is `I(μ) = d log 2 − H(μ)`, its distance from the uniform law; for
the sign law of a Choi state it is the information the doubled Clifford words carry between
input and output.

**Proved.**
* `marginal`: the mass of `s_i = b` is `(1 + sign b · v_i) / 2`, `v_i` the first moment.
* `cross_entropy_product`: `−Σ_s μ(s) log Π_i P_i(s_i) = Σ_i h((1 + v_i)/2)` for every law.
* `entropy_le_sum`: `H(μ) ≤ Σ_i h((1 + |v_i|)/2)` (Gibbs' inequality against the product of the
  marginals).
* `information_lower`: `I(μ) ≥ Σ_i (log 2 − h((1 + |v_i|)/2))`; in particular for the sign law of
  every CPTP channel (`channel_information_lower`).
* `productLaw`, `productLaw_entropy`: the product sign law with first moments `v` (`|v_i| ≤ 1`)
  exists and attains the bound with equality.
* `collision_lower`: `Σ_s μ(s)² ≥ exp(−H(μ))` (Jensen for `log`).
* `active_word_bound`: if `RetentionFeasible d k p`, the number of words of degree `≤ k`
  satisfies `log #{a | deg a ≤ k} ≥ d (log 2 − h((1 + p)/2))`, i.e.
  `#{a | deg a ≤ k} ≥ 2^{d (1 − h₂((1 + p)/2))}` (`active_word_bound_rpow`).
-/

namespace Obelisk.Substrate.CliffordSign

open scoped BigOperators
open Real

noncomputable section

variable {d : Nat}

/-- Shannon entropy of a sign law, in nats. -/
def entropy (μ : Law d) : ℝ := ∑ s, negMulLog (μ.mass s)

/-- The marginal mass of bit `i` at the value `b`. -/
def marg (μ : Law d) (i : Fin d) (b : Bool) : ℝ := ∑ s, if s i = b then μ.mass s else 0

theorem indicator_sign (b c : Bool) :
    (if c = b then (1 : ℝ) else 0) = (1 + sign b * sign c) / 2 := by
  cases b <;> cases c <;> norm_num [sign]

/-- **The marginals are fixed by the first moments.** -/
theorem marginal (μ : Law d) (i : Fin d) (b : Bool) :
    marg μ i b = (1 + sign b * moment μ.mass (singletonMask i)) / 2 := by
  unfold marg moment
  simp_rw [chi_single]
  have h : ∀ s : Mask d, (if s i = b then μ.mass s else 0) =
      (1 / 2) * μ.mass s + (sign b / 2) * (sign (s i) * μ.mass s) := by
    intro s
    have := indicator_sign b (s i)
    rw [show (if s i = b then μ.mass s else 0) = (if s i = b then (1 : ℝ) else 0) * μ.mass s by
      split_ifs <;> simp, this]
    ring
  simp_rw [h, Finset.sum_add_distrib, ← Finset.mul_sum, μ.total]
  ring

theorem mass_le_marg (μ : Law d) (s : Mask d) (i : Fin d) : μ.mass s ≤ marg μ i (s i) := by
  unfold marg
  have := Finset.single_le_sum (f := fun t : Mask d => if t i = s i then μ.mass t else 0)
    (fun t _ => by split_ifs; exact μ.nonneg t; exact le_rfl) (Finset.mem_univ s)
  simpa using this

theorem marg_nonneg (μ : Law d) (i : Fin d) (b : Bool) : 0 ≤ marg μ i b :=
  Finset.sum_nonneg fun s _ => by split_ifs; exact μ.nonneg s; exact le_rfl

theorem marg_sum (μ : Law d) (i : Fin d) : marg μ i false + marg μ i true = 1 := by
  rw [marginal, marginal]
  simp [sign]
  ring

/-- The product of the marginals. -/
def prodMarg (μ : Law d) (s : Mask d) : ℝ := ∏ i, marg μ i (s i)

theorem sum_prodMarg (μ : Law d) : (∑ s, prodMarg μ s) = 1 := by
  unfold prodMarg
  rw [← Fintype.prod_sum (fun i b => marg μ i b)]
  simp [Fintype.sum_bool, add_comm, marg_sum]

theorem sum_mul_marg_fn (μ : Law d) (i : Fin d) (f : Bool → ℝ) :
    (∑ s, μ.mass s * f (s i)) = ∑ b, marg μ i b * f b := by
  unfold marg
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro s _
  rw [Fintype.sum_bool]
  cases s i <;> simp

theorem binEntropy_marg (μ : Law d) (i : Fin d) :
    negMulLog (marg μ i true) + negMulLog (marg μ i false) =
      binEntropy ((1 + |moment μ.mass (singletonMask i)|) / 2) := by
  rw [binEntropy_eq_negMulLog_add_negMulLog_one_sub, marginal, marginal]
  simp only [sign_true, sign_false, neg_one_mul, one_mul]
  rcases abs_cases (moment μ.mass (singletonMask i)) with ⟨h, _⟩ | ⟨h, _⟩
  · rw [h, add_comm]
    congr 2
    ring
  · rw [h]
    congr 2 <;> ring

/-- **Cross entropy against the product of the marginals.** -/
theorem cross_entropy_product (μ : Law d) :
    -(∑ s, μ.mass s * log (prodMarg μ s)) =
      ∑ i, binEntropy ((1 + |moment μ.mass (singletonMask i)|) / 2) := by
  have hlog : ∀ s, μ.mass s * log (prodMarg μ s) = ∑ i, μ.mass s * log (marg μ i (s i)) := by
    intro s
    rcases (μ.nonneg s).eq_or_lt with h | h
    · rw [← h]
      simp
    · rw [← Finset.mul_sum]
      congr 1
      unfold prodMarg
      rw [Real.log_prod]
      intro i _
      exact ne_of_gt (lt_of_lt_of_le h (mass_le_marg μ s i))
  simp_rw [hlog]
  rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [sum_mul_marg_fn μ i (fun b => log (marg μ i b)), ← binEntropy_marg, Fintype.sum_bool]
  simp only [negMulLog]
  ring

/-- Gibbs' inequality against any `q ≥ 0` of total mass at most `1` that is positive on the
support of `μ`. -/
theorem gibbs (μ : Law d) (q : Mask d → ℝ) (hnn : ∀ s, 0 ≤ q s)
    (hq : ∀ s, 0 < μ.mass s → 0 < q s)
    (hsum : (∑ s, q s) ≤ 1) :
    (∑ s, μ.mass s * log (q s)) ≤ ∑ s, μ.mass s * log (μ.mass s) := by
  have hpt : ∀ s, μ.mass s * log (q s) - μ.mass s * log (μ.mass s) ≤ q s - μ.mass s := by
    intro s
    rcases (μ.nonneg s).eq_or_lt with h | h
    · rw [← h]
      simp only [zero_mul, sub_zero, sub_self]
      exact hnn s
    · have hqs := hq s h
      have := Real.log_le_sub_one_of_pos (div_pos hqs h)
      rw [Real.log_div (ne_of_gt hqs) (ne_of_gt h)] at this
      have h2 := mul_le_mul_of_nonneg_left this h.le
      rw [mul_sub, mul_sub, mul_div_cancel₀ _ (ne_of_gt h), mul_one] at h2
      linarith
  have := Finset.sum_le_sum fun s (_ : s ∈ Finset.univ) => hpt s
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, μ.total] at this
  linarith

theorem entropy_eq (μ : Law d) : entropy μ = -(∑ s, μ.mass s * log (μ.mass s)) := by
  unfold entropy negMulLog
  rw [← Finset.sum_neg_distrib]
  simp

theorem prodMarg_nonneg (μ : Law d) (s : Mask d) : 0 ≤ prodMarg μ s :=
  Finset.prod_nonneg fun i _ => marg_nonneg μ i (s i)

/-- **Subadditivity**: `H(μ) ≤ Σ_i h((1 + |v_i|)/2)`. -/
theorem entropy_le_sum (μ : Law d) :
    entropy μ ≤ ∑ i, binEntropy ((1 + |moment μ.mass (singletonMask i)|) / 2) := by
  rw [entropy_eq, ← cross_entropy_product]
  have := gibbs μ (prodMarg μ) (prodMarg_nonneg μ)
    (fun s hs => Finset.prod_pos fun i _ => lt_of_lt_of_le hs (mass_le_marg μ s i))
    (sum_prodMarg μ).le
  linarith

/-- The information of a sign law, `d log 2 − H(μ)`. -/
def information (μ : Law d) : ℝ := d * log 2 - entropy μ

/-- **The information lower bound** `I(μ) ≥ Σ_i (log 2 − h((1 + |v_i|)/2))`. -/
theorem information_lower (μ : Law d) :
    (∑ i, (log 2 - binEntropy ((1 + |moment μ.mass (singletonMask i)|) / 2))) ≤
      information μ := by
  unfold information
  rw [Finset.sum_sub_distrib]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  linarith [entropy_le_sum μ]

/-- **For the sign law of a channel.** -/
theorem channel_information_lower {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (D F : CliffordCarrier.BalancedData d ι) (L : ChannelMap ι) (h : CPTP L) :
    (∑ i, (log 2 - binEntropy ((1 + |transfer D F L (singletonMask i)|) / 2))) ≤
      information (channelSignLaw D F L h) := by
  have := information_lower (channelSignLaw D F L h)
  simp_rw [channelSignLaw_transfer] at this
  exact this

/-! ## The product sign law attains the bound -/

def prodFactor (v : Fin d → ℝ) (i : Fin d) (b : Bool) : ℝ := (1 + sign b * v i) / 2

theorem prodFactor_nonneg (v : Fin d → ℝ) (hv : ∀ i, |v i| ≤ 1) (i : Fin d) (b : Bool) :
    0 ≤ prodFactor v i b := by
  unfold prodFactor
  have := abs_le.mp (hv i)
  cases b <;> simp [sign] <;> linarith

theorem prodFactor_sum (v : Fin d → ℝ) (i : Fin d) : (∑ b, prodFactor v i b) = 1 := by
  simp [prodFactor, Fintype.sum_bool, sign]
  ring

theorem prodFactor_moment (v : Fin d → ℝ) (i : Fin d) :
    (∑ b, sign b * prodFactor v i b) = v i := by
  simp [prodFactor, Fintype.sum_bool, sign]
  ring

/-- The product sign law with first moments `v`. -/
def productLaw (v : Fin d → ℝ) (hv : ∀ i, |v i| ≤ 1) : Law d where
  mass s := ∏ i, prodFactor v i (s i)
  nonneg s := Finset.prod_nonneg fun i _ => prodFactor_nonneg v hv i (s i)
  total := by
    rw [← Fintype.prod_sum (fun i b => prodFactor v i b)]
    exact Finset.prod_eq_one fun i _ => prodFactor_sum v i

theorem productLaw_moment (v : Fin d → ℝ) (hv : ∀ i, |v i| ≤ 1) (i : Fin d) :
    moment (productLaw v hv).mass (singletonMask i) = v i := by
  classical
  unfold moment productLaw
  simp_rw [chi_single]
  have h : ∀ s : Mask d, sign (s i) * ∏ j, prodFactor v j (s j) =
      ∏ j, ((if j = i then sign (s j) else 1) * prodFactor v j (s j)) := by
    intro s
    rw [Finset.prod_mul_distrib, Finset.prod_ite_eq']
    simp
  simp_rw [h]
  rw [← Fintype.prod_sum (fun j b => (if j = i then sign b else 1) * prodFactor v j b)]
  rw [Finset.prod_eq_single i]
  · simpa using prodFactor_moment v i
  · intro j _ hj
    simpa [hj] using prodFactor_sum v j
  · simp

theorem productLaw_marg (v : Fin d → ℝ) (hv : ∀ i, |v i| ≤ 1) (i : Fin d) (b : Bool) :
    marg (productLaw v hv) i b = prodFactor v i b := by
  rw [marginal, productLaw_moment]
  rfl

/-- **Equality for product laws.** -/
theorem productLaw_entropy (v : Fin d → ℝ) (hv : ∀ i, |v i| ≤ 1) :
    entropy (productLaw v hv) = ∑ i, binEntropy ((1 + |v i|) / 2) := by
  have h := cross_entropy_product (productLaw v hv)
  have hp : ∀ s, prodMarg (productLaw v hv) s = (productLaw v hv).mass s := by
    intro s
    unfold prodMarg
    simp_rw [productLaw_marg]
    rfl
  simp_rw [hp, productLaw_moment] at h
  rw [entropy_eq, h]

theorem productLaw_information (v : Fin d → ℝ) (hv : ∀ i, |v i| ≤ 1) :
    information (productLaw v hv) = ∑ i, (log 2 - binEntropy ((1 + |v i|) / 2)) := by
  unfold information
  rw [productLaw_entropy, Finset.sum_sub_distrib]
  simp

/-! ## Collision entropy and the number of active words -/

/-- **Jensen**: `Σ_s μ(s)² ≥ exp(−H(μ))`. -/
theorem collision_lower (μ : Law d) : exp (-entropy μ) ≤ ∑ s, μ.mass s ^ 2 := by
  have hex : ∃ s, 0 < μ.mass s := by
    by_contra h
    push Not at h
    have : (∑ s, μ.mass s) ≤ 0 := Finset.sum_nonpos fun s _ => h s
    rw [μ.total] at this
    norm_num at this
  obtain ⟨s0, hs0⟩ := hex
  set y := ∑ s, μ.mass s ^ 2 with hy
  have hypos : 0 < y := lt_of_lt_of_le (pow_pos hs0 2)
    (Finset.single_le_sum (f := fun s => μ.mass s ^ 2) (fun s _ => sq_nonneg _)
      (Finset.mem_univ s0))
  have hpt : ∀ s, μ.mass s * log (μ.mass s) - μ.mass s * log y ≤ μ.mass s ^ 2 / y - μ.mass s := by
    intro s
    rcases (μ.nonneg s).eq_or_lt with h | h
    · rw [← h]
      simp
    · have := Real.log_le_sub_one_of_pos (div_pos h hypos)
      rw [Real.log_div (ne_of_gt h) (ne_of_gt hypos)] at this
      have h2 := mul_le_mul_of_nonneg_left this h.le
      have : μ.mass s * (μ.mass s / y - 1) = μ.mass s ^ 2 / y - μ.mass s := by ring
      linarith
  have hs := Finset.sum_le_sum fun s (_ : s ∈ Finset.univ) => hpt s
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul, μ.total, one_mul,
    ← Finset.sum_div, ← hy, div_self (ne_of_gt hypos)] at hs
  have hle : -entropy μ ≤ log y := by
    rw [entropy_eq, neg_neg]
    linarith
  calc exp (-entropy μ) ≤ exp (log y) := exp_le_exp.mpr hle
    _ = y := exp_log hypos

/-- The words of degree at most `k`. -/
def activeCount (d k : Nat) : ℝ := ((Finset.univ.filter fun a : Mask d => degree a ≤ k).card : ℝ)

theorem activeCount_pos (d k : Nat) : 0 < activeCount d k := by
  unfold activeCount
  have : zeroMask d ∈ Finset.univ.filter fun a : Mask d => degree a ≤ k := by simp
  exact_mod_cast Finset.card_pos.mpr ⟨_, this⟩

theorem binEntropy_abs (p : ℝ) : binEntropy ((1 + |p|) / 2) = binEntropy ((1 + p) / 2) := by
  rcases abs_cases p with ⟨h, _⟩ | ⟨h, _⟩
  · rw [h]
  · rw [h, ← binEntropy_one_sub ((1 + p) / 2)]
    congr 1
    ring

/-- **The exponential active-word bound**, in nats:
`log #{a | deg a ≤ k} ≥ d (log 2 − h((1 + p)/2))`. -/
theorem active_word_bound {k : Nat} {p : ℝ} (h : RetentionFeasible d k p) :
    (d : ℝ) * (log 2 - binEntropy ((1 + p) / 2)) ≤ log (activeCount d k) := by
  classical
  obtain ⟨μ, h1, hh⟩ := h
  have hpars := parseval μ.mass
  have hsq : (∑ a, moment μ.mass a ^ 2) ≤ activeCount d k := by
    unfold activeCount
    rw [Finset.card_filter]
    push_cast
    apply Finset.sum_le_sum
    intro a _
    split_ifs with ha
    · have := μ.moment_bounds a
      nlinarith
    · rw [hh a (by omega)]
      norm_num
  have hcoll := collision_lower μ
  have hent := entropy_le_sum μ
  simp_rw [h1, binEntropy_abs] at hent
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hent
  have hsc : scale d = exp (d * log 2) := by
    unfold scale
    rw [← Real.exp_log (by positivity : (0 : ℝ) < 2 ^ d), Real.log_pow]
  have hy : exp ((d : ℝ) * (log 2 - binEntropy ((1 + p) / 2))) ≤ activeCount d k := by
    calc exp ((d : ℝ) * (log 2 - binEntropy ((1 + p) / 2)))
        ≤ exp (d * log 2) * exp (-entropy μ) := by
          rw [← Real.exp_add]
          apply exp_le_exp.mpr
          linarith
      _ ≤ scale d * ∑ s, μ.mass s ^ 2 := by
          rw [hsc]
          exact mul_le_mul_of_nonneg_left hcoll (exp_pos _).le
      _ = ∑ a, moment μ.mass a ^ 2 := hpars.symm
      _ ≤ activeCount d k := hsq
  have := Real.log_le_log (exp_pos _) hy
  rwa [Real.log_exp] at this

/-- The same bound in bits: `#{a | deg a ≤ k} ≥ 2^{d (1 − h₂((1 + p)/2))}`. -/
theorem active_word_bound_rpow {k : Nat} {p : ℝ} (h : RetentionFeasible d k p) :
    (2 : ℝ) ^ ((d : ℝ) * (1 - binEntropy ((1 + p) / 2) / log 2)) ≤ activeCount d k := by
  have hb := active_word_bound h
  have hl2 : 0 < log 2 := Real.log_pos (by norm_num)
  rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
  have : log 2 * ((d : ℝ) * (1 - binEntropy ((1 + p) / 2) / log 2)) =
      (d : ℝ) * (log 2 - binEntropy ((1 + p) / 2)) := by
    field_simp
  rw [this, ← Real.exp_log (activeCount_pos d k)]
  exact exp_le_exp.mpr hb

/-! ## Counting the active words -/

theorem card_degree_eq (d j : Nat) :
    (Finset.univ.filter fun a : Mask d => degree a = j).card = d.choose j := by
  classical
  have h : (Finset.univ.filter fun a : Mask d => degree a = j).card =
      (Finset.powersetCard j (Finset.univ : Finset (Fin d))).card := by
    refine Finset.card_bij' (fun a _ => Finset.univ.filter fun i => a i = true)
      (fun S _ => fun i => decide (i ∈ S)) ?hi ?hj ?left_inv ?right_inv
    case hi =>
      intro a ha
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha
      rw [Finset.mem_powersetCard]
      exact ⟨Finset.subset_univ _, ha⟩
    case hj =>
      intro S hS
      rw [Finset.mem_powersetCard] at hS
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      unfold degree
      simpa using hS.2
    case left_inv =>
      intro a _
      funext i
      simp
    case right_inv =>
      intro S _
      ext i
      simp
  rw [h, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

/-- **`#{a | deg a ≤ k} = Σ_{j ≤ k} C(d, j)`.** -/
theorem activeCount_eq (d k : Nat) :
    activeCount d k = ∑ j ∈ Finset.range (k + 1), (d.choose j : ℝ) := by
  classical
  unfold activeCount
  rw [Finset.card_filter]
  push_cast
  simp_rw [← card_degree_eq, Finset.card_filter]
  push_cast
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  rw [Finset.sum_ite_eq]
  simp only [Finset.mem_range]
  split_ifs <;> first | rfl | (exfalso; omega)

end
end Obelisk.Substrate.CliffordSign
