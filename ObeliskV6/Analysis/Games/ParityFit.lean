import ObeliskV6.Analysis.Information.Shannon

/-!
# Games — the parity relation costs one bit to every model of lower order

Mathlib. Natural logarithm (one bit is `log 2`). The finite law is
`ObeliskV6.Bridges.Games.SharedParity.law`; here it is a real function on `Fin n → Bool`.

**The law.** `parity ρ s = (1 + ρ χ(s)) / 2ⁿ`, with `χ(s) = ∏ᵢ (±1)` the product of the answers.
Changing one answer negates `χ` (`chi_flip`), so `parity ρ s + parity ρ (flip k s) = 2 / 2ⁿ`
(`parity_pair`): every proper marginal is uniform.

**Lower order sees only the uniform law.** A model of order below `n` is a positive law `Q` whose
logarithm is a sum `Σₖ gₖ` where `gₖ` does not depend on answer `k` (every interaction among fewer
than all `n` agents leaves some agent out). For every law `P` whose one-answer flips pair to the
uniform weight:
* `cross_eq`: `Σ P log Q = Σ U log Q`;
* `pythagoras`: `D(P‖Q) = D(P‖U) + D(U‖Q)`;
* `best_fit`: `D(P‖U) ≤ D(P‖Q)`: the best model of lower order is the uniform law, at any `ρ`.

**The gap.** `binEnt a = −a log a − (1 − a) log(1 − a)`.
* `ent_parity`: `H(P_ρ) = (n − 1) log 2 + binEnt((1 + ρ)/2)`.
* `gap_parity`: `D(P_ρ‖U) = log 2 − binEnt((1 + ρ)/2)`: at `|ρ| = 1` it is exactly one bit
  (`gap_sharp`).
-/

namespace ObeliskV6.Analysis.Games.ParityFit

open Finset Real ObeliskV6.Analysis.Information.Shannon

/-- A sum over a type is unchanged by pairing each point with its image under a permutation;
so if `P s + P (σ s) = 2c` and `g` is `σ`-invariant, then `Σ P g = c Σ g`. -/
theorem mean_of_pair {Ω : Type*} [Fintype Ω] (σ : Equiv.Perm Ω) {P g : Ω → ℝ} {c : ℝ}
    (hP : ∀ s, P s + P (σ s) = 2 * c) (hg : ∀ s, g (σ s) = g s) :
    ∑ s, P s * g s = c * ∑ s, g s := by
  have h1 : ∑ s, P s * g s = ∑ s, P (σ s) * g s := by
    rw [← Equiv.sum_comp σ (fun s => P s * g s)]
    simp [hg]
  have h2 : ∑ s, (P s + P (σ s)) * g s = ∑ s, 2 * c * g s :=
    sum_congr rfl fun s _ => by rw [hP]
  rw [← Finset.mul_sum] at h2
  simp only [add_mul, sum_add_distrib] at h2
  rw [← h1] at h2
  linarith

variable {n : ℕ}

/-- Change answer `k`. -/
def flip (k : Fin n) (s : Fin n → Bool) : Fin n → Bool := Function.update s k (!s k)

theorem flip_flip (k : Fin n) (s : Fin n → Bool) : flip k (flip k s) = s := by
  unfold flip
  simp

/-- `flip k` as a permutation. -/
def flipPerm (k : Fin n) : Equiv.Perm (Fin n → Bool) :=
  Function.Involutive.toPerm (flip k) (flip_flip k)

def sgn (b : Bool) : ℝ := if b then -1 else 1

/-- The product of the answers. -/
def chi (s : Fin n → Bool) : ℝ := ∏ i, sgn (s i)

theorem chi_flip (k : Fin n) (s : Fin n → Bool) : chi (flip k s) = -chi s := by
  unfold chi flip
  have : (fun i => sgn (Function.update s k (!s k) i)) =
      Function.update (fun i => sgn (s i)) k (sgn (!s k)) := by
    funext i; by_cases h : i = k <;> simp [Function.update, h]
  rw [this, Finset.prod_update_of_mem (mem_univ k),
    ← Finset.mul_prod_erase univ (fun i => sgn (s i)) (mem_univ k)]
  cases s k <;> simp [sgn, Finset.sdiff_singleton_eq_erase]

theorem chi_sq (s : Fin n → Bool) : chi s = 1 ∨ chi s = -1 := by
  unfold chi
  induction (univ : Finset (Fin n)) using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
      rcases ih with ih | ih <;> rw [prod_insert ha, ih] <;> cases s a <;> simp [sgn]

/-- **The parity law** on `n` answers. -/
noncomputable def parity (ρ : ℝ) (s : Fin n → Bool) : ℝ := (1 + ρ * chi s) / 2 ^ n

/-- The uniform law. -/
noncomputable def unif (_ : Fin n → Bool) : ℝ := 1 / 2 ^ n

theorem parity_pair (ρ : ℝ) (k : Fin n) (s : Fin n → Bool) :
    parity ρ s + parity ρ (flipPerm k s) = 2 * (1 / 2 ^ n) := by
  show parity ρ s + parity ρ (flip k s) = _
  unfold parity
  rw [chi_flip]
  field_simp
  ring

theorem card_conf : (Fintype.card (Fin n → Bool) : ℝ) = 2 ^ n := by simp

theorem sum_unif : ∑ s : Fin n → Bool, unif s = 1 := by
  simp [unif]

/-- With at least one answer, a law whose flips pair to the uniform weight has total `1`. -/
theorem sum_of_pair (hn : 0 < n) {P : (Fin n → Bool) → ℝ}
    (hP : ∀ k s, P s + P (flipPerm k s) = 2 * (1 / 2 ^ n)) : ∑ s, P s = 1 := by
  have := mean_of_pair (flipPerm ⟨0, hn⟩) (g := fun _ => (1 : ℝ)) (hP ⟨0, hn⟩) (fun _ => rfl)
  simp only [mul_one] at this
  rw [this]
  simp

/-! ## Lower order sees only the uniform law -/

/-- **Cross-entropy.** If `log Q = Σₖ gₖ` with `gₖ` blind to answer `k`, then
`Σ P log Q = Σ U log Q`. -/
theorem cross_eq {P Q : (Fin n → Bool) → ℝ} (hP : ∀ k s, P s + P (flipPerm k s) = 2 * (1 / 2 ^ n))
    (g : Fin n → (Fin n → Bool) → ℝ) (hg : ∀ k s, g k (flipPerm k s) = g k s)
    (hQ : ∀ s, Real.log (Q s) = ∑ k, g k s) :
    ∑ s, P s * Real.log (Q s) = ∑ s, unif s * Real.log (Q s) := by
  simp only [hQ, Finset.mul_sum]
  rw [Finset.sum_comm, Finset.sum_comm (f := fun s k => unif s * g k s)]
  refine sum_congr rfl fun k _ => ?_
  rw [mean_of_pair (flipPerm k) (hP k) (hg k), Finset.mul_sum]
  rfl

theorem ent_unif : ent (unif : (Fin n → Bool) → ℝ) = -Real.log (1 / 2 ^ n) := by
  unfold ent unif
  simp only [sum_const, card_univ, nsmul_eq_mul, card_conf, negMulLog]
  field_simp

/-- **Pythagoras.** `D(P‖Q) = D(P‖U) + D(U‖Q)` for every positive model `Q` of order below `n`. -/
theorem pythagoras (hn : 0 < n) {P Q : (Fin n → Bool) → ℝ} (hP0 : ∀ s, 0 ≤ P s)
    (hP : ∀ k s, P s + P (flipPerm k s) = 2 * (1 / 2 ^ n)) (hQ0 : ∀ s, 0 < Q s)
    (g : Fin n → (Fin n → Bool) → ℝ) (hg : ∀ k s, g k (flipPerm k s) = g k s)
    (hQ : ∀ s, Real.log (Q s) = ∑ k, g k s) :
    relEnt P Q = relEnt P unif + relEnt unif Q := by
  have hU : ∀ s : Fin n → Bool, 0 < unif s := fun _ => by unfold unif; positivity
  rw [relEnt_eq_sub hP0 (fun s _ => hQ0 s), relEnt_eq_sub hP0 (fun s _ => hU s),
    relEnt_eq_sub (fun s => (hU s).le) (fun s _ => hQ0 s), cross_eq hP g hg hQ, ent_unif]
  have : ∑ s, P s * Real.log (unif s) = Real.log (1 / 2 ^ n) := by
    simp only [unif, ← Finset.sum_mul, sum_of_pair hn hP, one_mul]
  rw [this]
  ring

/-- **The best model of lower order is the uniform law.** -/
theorem best_fit (hn : 0 < n) {P Q : (Fin n → Bool) → ℝ} (hP0 : ∀ s, 0 ≤ P s)
    (hP : ∀ k s, P s + P (flipPerm k s) = 2 * (1 / 2 ^ n)) (hQ0 : ∀ s, 0 < Q s)
    (hQ1 : ∑ s, Q s = 1)
    (g : Fin n → (Fin n → Bool) → ℝ) (hg : ∀ k s, g k (flipPerm k s) = g k s)
    (hQ : ∀ s, Real.log (Q s) = ∑ k, g k s) :
    relEnt P unif ≤ relEnt P Q := by
  rw [pythagoras hn hP0 hP hQ0 g hg hQ]
  have hU : ∀ s : Fin n → Bool, 0 < unif s := fun _ => by unfold unif; positivity
  have := relEnt_nonneg (fun s => (hU s).le) (fun s => (hQ0 s).le) (fun s _ => hQ0 s)
    (by rw [sum_unif, hQ1])
  linarith

/-! ## The gap -/

/-- Binary entropy in nats. -/
noncomputable def binEnt (a : ℝ) : ℝ := negMulLog a + negMulLog (1 - a)

theorem negMulLog_div (a m : ℝ) (hm : 0 < m) :
    negMulLog (a / m) = negMulLog a / m + a / m * Real.log m := by
  rcases eq_or_ne a 0 with rfl | ha
  · simp
  · unfold negMulLog
    rw [Real.log_div ha hm.ne']
    field_simp
    ring

/-- **The entropy of the parity law**: `(n − 1) log 2 + binEnt((1 + ρ)/2)`. -/
theorem ent_parity (hn : 0 < n) (ρ : ℝ) :
    ent (parity ρ : (Fin n → Bool) → ℝ) = (n - 1) * Real.log 2 + binEnt ((1 + ρ) / 2) := by
  -- pair each configuration with its flip at answer 0: the summand depends only on `χ = ±1`
  set F : ℝ → ℝ := fun x => negMulLog ((1 + ρ * x) / 2 ^ n)
  have hpair : ∀ s : Fin n → Bool,
      F (chi s) + F (chi (flipPerm ⟨0, hn⟩ s)) = 2 * ((F 1 + F (-1)) / 2) := by
    intro s
    show F (chi s) + F (chi (flip _ s)) = _
    rw [chi_flip]
    rcases chi_sq s with h | h <;> rw [h] <;> ring_nf
  have hsum := mean_of_pair (flipPerm ⟨0, hn⟩) (g := fun _ => (1 : ℝ)) hpair (fun _ => rfl)
  simp only [mul_one] at hsum
  unfold ent parity
  change ∑ s, F (chi s) = _
  rw [hsum]
  simp only [sum_const, card_univ, nsmul_eq_mul, mul_one, card_conf]
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hm : (0 : ℝ) < 2 ^ m := by positivity
  have e1 : F 1 = negMulLog (((1 + ρ) / 2) / 2 ^ m) := by
    simp only [F]; congr 1; rw [pow_succ]; field_simp
  have e2 : F (-1) = negMulLog ((1 - (1 + ρ) / 2) / 2 ^ m) := by
    simp only [F]; congr 1; rw [pow_succ]; field_simp; ring
  rw [e1, e2, negMulLog_div _ _ hm, negMulLog_div _ _ hm, Real.log_pow]
  unfold binEnt
  push_cast
  rw [pow_succ]
  field_simp
  ring

/-- **The gap is one bit at the sharp limit.** `D(P_ρ‖U) = log 2 − binEnt((1 + ρ)/2)`. -/
theorem gap_parity (hn : 0 < n) (ρ : ℝ) (h1 : -1 ≤ ρ) (h2 : ρ ≤ 1) :
    relEnt (parity ρ : (Fin n → Bool) → ℝ) unif = Real.log 2 - binEnt ((1 + ρ) / 2) := by
  have hU : ∀ s : Fin n → Bool, 0 < unif s := fun _ => by unfold unif; positivity
  have hP0 : ∀ s : Fin n → Bool, 0 ≤ parity ρ s := fun s => by
    unfold parity
    rcases chi_sq s with h | h <;> rw [h] <;> apply div_nonneg <;> [linarith; positivity; linarith;
      positivity]
  rw [relEnt_eq_sub hP0 (fun s _ => hU s), ent_parity hn]
  have : ∑ s : Fin n → Bool, parity ρ s * Real.log (unif s) = Real.log (1 / 2 ^ n) := by
    simp only [unif, ← Finset.sum_mul, sum_of_pair hn (parity_pair ρ), one_mul]
  rw [this, one_div, Real.log_inv, Real.log_pow]
  have : (n : ℝ) * Real.log 2 = ((n : ℝ) - 1) * Real.log 2 + Real.log 2 := by ring
  linarith

theorem gap_sharp (hn : 0 < n) :
    relEnt (parity 1 : (Fin n → Bool) → ℝ) unif = Real.log 2 := by
  rw [gap_parity hn 1 (by norm_num) le_rfl]
  simp [binEnt]

end ObeliskV6.Analysis.Games.ParityFit
