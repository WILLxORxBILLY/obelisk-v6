import Mathlib
import ObeliskV6.Analysis.Games.Replicator

/-!
# Shannon on finite sets: relative entropy, data processing, shared information, and the loss
# of a coarse-graining along a chain

Mathlib. Natural logarithm throughout (the unit is the nat; one bit is `log 2`). Does not import
`Obelisk`: the statements are about finite laws, and the joins to the invariants and to the
sandwich are in the other modules of `ObeliskV6/Analysis/Information/` and `ObeliskV6/Bridges/`.

**What one field can read of the other.** A law `P` on a rectangle `I × J` is read as a joint law of
a reading on one field (`I`) and a reading on the other (`J`). Its *shared information*
`sharedInfo P` is the relative entropy of `P` from the product of its margins: the mutual
information between the two readings.

Proved (sections 1, 2, 4 restate the archive module `ObeliskV6/Analysis/V1/HiddenInformation.lean`
§§1, 2, 4 live, on finite types rather than on the v1 geometry; the proofs follow the archive's):
1. `relEnt_nonneg`, `relEnt_eq_zero_iff`: Gibbs's inequality and its equality case.
   `relEnt_eq_games`: the relative entropy conserved by the zero-sum replicator
   (`ObeliskV6.Analysis.Games.relEntropy`) is `relEnt`, by definition.
2. `relEnt_push_le`: **data processing.** A stochastic map never raises relative entropy.
3. `ent`: Shannon entropy `Σ −p log p` (`Real.negMulLog`); `relEnt_eq_ent_sub` when the reference
   is constant on the places where it is used.
4. `sharedInfo_push_le`, `sharedInfo_antitone`: independent stochastic maps on the two arms never
   raise shared information: **what one field can read of the other does not grow under
   processing done on each field separately.** `sharedInfo_nonneg`, `sharedInfo_eq_zero_iff`
   (zero exactly on products).
5. **The loss of a coarse-graining, and how it composes along a chain.** A coarse-graining is a map
   `f : ι → κ`; its conditional expectation `avg f p` spreads the mass of each fibre of `f`
   evenly over the fibre (with the counting measure as reference, so it preserves the trace). Its
   *loss* on `p` is `loss f p = relEnt p (avg f p)`.
   * `loss_eq_ent_sub`: `loss f p = ent (avg f p) − ent p` (the classical case of
     `S(φ | φ ∘ E) = S(φ ∘ E) − S(φ)`, JHEP06(2026)083 eq. 2.7).
   * `loss_nonneg`.
   * `avg_avg_comp`: averaging over the fibres of `f`, then over the fibres of `g ∘ f`, is
     averaging over the fibres of `g ∘ f`.
   * `loss_comp`: **the chain rule.** `loss (g ∘ f) p = loss f p + loss (g ∘ f) (avg f p)`. The
     loss of a composite coarse-graining is the loss of the first step plus the loss of the second
     step on what the first step returned; both are `≥ 0`, so loss only accumulates along a chain.
   * `loss_chain`: for a chain `f₁, f₂, …, f_k` of successive coarse-grainings, the total loss is
     the sum of the step losses.
6. **The fold.** For an involution `σ` of `ι`, averaging over each pair `{x, σ x}` is
   `(p + p ∘ σ) / 2` (`avg_pair`). Its loss on a two-point set with `σ` the swap is
   `log 2 − H(p)` (`fold_loss_two`), i.e. `1 − H(p)` bits; on a point mass it is exactly one bit
   (`fold_loss_point`), the `ℤ/2` value `log 2` of the entropic order parameter
   (JHEP06(2026)083 eq. 4.10).
-/

namespace ObeliskV6.Analysis.Information.Shannon

open Finset Real

noncomputable section

/-! ## 1. Relative entropy and Gibbs's inequality -/

section Gibbs

variable {ι : Type*} [Fintype ι]

/-- The relative entropy `Σ p log (p / q)` (`Real.log 0 = 0`, so places with `p = 0` add nothing). -/
def relEnt (p q : ι → ℝ) : ℝ := ∑ i, p i * Real.log (p i / q i)

theorem gibbs_pt {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (hst : 0 < s → 0 < t) :
    s - t ≤ s * Real.log (s / t) := by
  rcases hs.lt_or_eq with hs' | hs'
  · have ht' := hst hs'
    have h1 : Real.log (t / s) ≤ t / s - 1 := Real.log_le_sub_one_of_pos (div_pos ht' hs')
    have h2 : Real.log (s / t) = - Real.log (t / s) := by
      rw [← Real.log_inv, inv_div]
    have h3 := mul_le_mul_of_nonneg_left h1 hs'.le
    have h4 : s * (t / s - 1) = t - s := by field_simp
    rw [h2, mul_neg]
    linarith
  · subst hs'
    simp only [zero_sub, zero_mul, neg_nonpos]
    exact ht

theorem gibbs_pt_strict {s t : ℝ} (hs : 0 < s) (ht : 0 < t) (hne : s ≠ t) :
    s - t < s * Real.log (s / t) := by
  have hx : t / s ≠ 1 := by
    intro h
    apply hne
    field_simp at h
    linarith
  have h1 : Real.log (t / s) < t / s - 1 := Real.log_lt_sub_one_of_pos (div_pos ht hs) hx
  have h2 : Real.log (s / t) = - Real.log (t / s) := by
    rw [← Real.log_inv, inv_div]
  have h3 := mul_lt_mul_of_pos_left h1 hs
  have h4 : s * (t / s - 1) = t - s := by field_simp
  rw [h2, mul_neg]
  linarith

theorem relEnt_ge_sub {p q : ι → ℝ} (hp : ∀ i, 0 ≤ p i) (hq : ∀ i, 0 ≤ q i)
    (hpq : ∀ i, 0 < p i → 0 < q i) : ∑ i, p i - ∑ i, q i ≤ relEnt p q := by
  rw [← Finset.sum_sub_distrib]
  exact Finset.sum_le_sum fun i _ => gibbs_pt (hp i) (hq i) (hpq i)

/-- **Gibbs.** Nonnegative `p`, `q` with equal totals and `q > 0` wherever `p > 0`. -/
theorem relEnt_nonneg {p q : ι → ℝ} (hp : ∀ i, 0 ≤ p i) (hq : ∀ i, 0 ≤ q i)
    (hpq : ∀ i, 0 < p i → 0 < q i) (htot : ∑ i, p i = ∑ i, q i) : 0 ≤ relEnt p q := by
  have := relEnt_ge_sub hp hq hpq
  linarith

/-- The equality case, for positive laws with equal totals. -/
theorem relEnt_eq_zero_iff {p q : ι → ℝ} (hp : ∀ i, 0 < p i) (hq : ∀ i, 0 < q i)
    (htot : ∑ i, p i = ∑ i, q i) : relEnt p q = 0 ↔ p = q := by
  constructor
  · intro h
    by_contra hne
    obtain ⟨i, hi⟩ : ∃ i, p i ≠ q i := by
      by_contra h'
      push Not at h'
      exact hne (funext h')
    have hlt : ∑ j, (p j - q j) < ∑ j, p j * Real.log (p j / q j) :=
      Finset.sum_lt_sum (fun j _ => gibbs_pt (hp j).le (hq j).le (fun _ => hq j))
        ⟨i, Finset.mem_univ _, gibbs_pt_strict (hp i) (hq i) hi⟩
    rw [Finset.sum_sub_distrib, htot, sub_self] at hlt
    unfold relEnt at h
    linarith
  · rintro rfl
    unfold relEnt
    exact Finset.sum_eq_zero fun i _ => by rw [div_self (hp i).ne', Real.log_one, mul_zero]

/-- The relative entropy of the Games lane's replicator module is this one: the replicator's
conserved quantity (`Games.relEntropy_const`) is `relEnt`. -/
theorem relEnt_eq_games {n : ℕ} (p x : Fin n → ℝ) :
    ObeliskV6.Analysis.Games.relEntropy p x = relEnt p x := rfl

end Gibbs

/-! ## 2. Data processing -/

section DataProcessing

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- A stochastic map: nonnegative entries, each row adds to one. -/
def Stochastic (M : ι → κ → ℝ) : Prop := (∀ i k, 0 ≤ M i k) ∧ ∀ i, ∑ k, M i k = 1

/-- The push of `p` by `M`: `(push M p) k = Σ_i p i · M i k`. -/
def push (M : ι → κ → ℝ) (p : ι → ℝ) : κ → ℝ := fun k => ∑ i, p i * M i k

omit [Fintype κ] in
theorem push_nonneg {M : ι → κ → ℝ} (hM : ∀ i k, 0 ≤ M i k) {p : ι → ℝ} (hp : ∀ i, 0 ≤ p i)
    (k : κ) : 0 ≤ push M p k :=
  Finset.sum_nonneg fun i _ => mul_nonneg (hp i) (hM i k)

theorem sum_push {M : ι → κ → ℝ} (hM : ∀ i, ∑ k, M i k = 1) (p : ι → ℝ) :
    ∑ k, push M p k = ∑ i, p i := by
  simp only [push]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => by rw [← Finset.mul_sum, hM i, mul_one]

omit [Fintype κ] in
theorem push_pos_of {M : ι → κ → ℝ} (hM : ∀ i k, 0 ≤ M i k) {p : ι → ℝ} (hp : ∀ i, 0 ≤ p i)
    {i : ι} {k : κ} (hpi : 0 < p i) (hik : 0 < M i k) : 0 < push M p k := by
  have : p i * M i k ≤ push M p k :=
    Finset.single_le_sum (f := fun j => p j * M j k) (fun j _ => mul_nonneg (hp j) (hM j k))
      (Finset.mem_univ i)
  linarith [mul_pos hpi hik]

omit [Fintype κ] in
theorem push_ac {M : ι → κ → ℝ} (hM : ∀ i k, 0 ≤ M i k) {p q : ι → ℝ} (hp : ∀ i, 0 ≤ p i)
    (hq : ∀ i, 0 ≤ q i) (hpq : ∀ i, 0 < p i → 0 < q i) (k : κ) :
    0 < push M p k → 0 < push M q k := by
  intro hk
  have h0 : ∑ _i : ι, (0 : ℝ) < ∑ i, p i * M i k := by simpa [push] using hk
  obtain ⟨i, _, hi⟩ := Finset.exists_lt_of_sum_lt h0
  have hpi : 0 < p i := by
    rcases (hp i).lt_or_eq with h | h
    · exact h
    · rw [← h, zero_mul] at hi; exact absurd hi (lt_irrefl 0)
  have hMi : 0 < M i k := by
    rcases (hM i k).lt_or_eq with h | h
    · exact h
    · rw [← h, mul_zero] at hi; exact absurd hi (lt_irrefl 0)
  exact push_pos_of hM hq (hpq i hpi) hMi

theorem dpi_term {a b m c d : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : 0 < a → 0 < b) (hm : 0 ≤ m)
    (hc : 0 ≤ c) (hd : 0 ≤ d) (hcd : 0 < a → 0 < m → 0 < c ∧ 0 < d) :
    a * m - b * m * (c / d) ≤ a * m * (Real.log (a / b) - Real.log (c / d)) := by
  rcases ha.lt_or_eq with ha' | ha'
  · rcases hm.lt_or_eq with hm' | hm'
    · obtain ⟨hc', hd'⟩ := hcd ha' hm'
      have hb' := hab ha'
      have key := gibbs_pt (s := a * m) (t := b * m * (c / d)) (mul_nonneg ha hm)
        (mul_nonneg (mul_nonneg hb hm) (div_nonneg hc hd))
        (fun _ => mul_pos (mul_pos hb' hm') (div_pos hc' hd'))
      have hlog : Real.log (a * m / (b * m * (c / d))) = Real.log (a / b) - Real.log (c / d) := by
        rw [← Real.log_div (div_pos ha' hb').ne' (div_pos hc' hd').ne']
        congr 1
        field_simp
      rw [hlog] at key
      exact key
    · subst hm'
      simp
  · subst ha'
    simp only [zero_mul, zero_sub]
    exact neg_nonpos.2 (mul_nonneg (mul_nonneg hb hm) (div_nonneg hc hd))

/-- **Data processing.** A stochastic map never raises the relative entropy. -/
theorem relEnt_push_le {M : ι → κ → ℝ} (hM : Stochastic M) {p q : ι → ℝ} (hp : ∀ i, 0 ≤ p i)
    (hq : ∀ i, 0 ≤ q i) (hpq : ∀ i, 0 < p i → 0 < q i) :
    relEnt (push M p) (push M q) ≤ relEnt p q := by
  have hP : ∀ k, 0 ≤ push M p k := push_nonneg hM.1 hp
  have hQ : ∀ k, 0 ≤ push M q k := push_nonneg hM.1 hq
  have hPQ0 : ∀ k, push M q k = 0 → push M p k = 0 := by
    intro k h
    by_contra hne
    have := push_ac hM.1 hp hq hpq k (lt_of_le_of_ne (hP k) (Ne.symm hne))
    rw [h] at this
    exact lt_irrefl 0 this
  have hL : relEnt (push M p) (push M q) =
      ∑ i, ∑ k, p i * M i k * Real.log (push M p k / push M q k) := by
    unfold relEnt
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← Finset.sum_mul]
    rfl
  have hR : relEnt p q = ∑ i, ∑ k, p i * M i k * Real.log (p i / q i) := by
    unfold relEnt
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_mul, ← Finset.mul_sum, hM.2 i, mul_one]
  have hlow : ∑ i, ∑ k, (p i * M i k - q i * M i k * (push M p k / push M q k)) = 0 := by
    simp only [Finset.sum_sub_distrib]
    have h1 : ∑ i, ∑ k, p i * M i k = ∑ i, p i :=
      Finset.sum_congr rfl fun i _ => by rw [← Finset.mul_sum, hM.2 i, mul_one]
    have h2 : ∑ i, ∑ k, q i * M i k * (push M p k / push M q k) = ∑ k, push M p k := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [← Finset.sum_mul]
      change push M q k * (push M p k / push M q k) = push M p k
      by_cases h : push M q k = 0
      · rw [h, hPQ0 k h]; simp
      · field_simp
    rw [h1, h2, sum_push hM.2, sub_self]
  have hterm : ∀ i k, p i * M i k - q i * M i k * (push M p k / push M q k) ≤
      p i * M i k * (Real.log (p i / q i) - Real.log (push M p k / push M q k)) := fun i k =>
    dpi_term (hp i) (hq i) (hpq i) (hM.1 i k) (hP k) (hQ k)
      (fun hpi hm => ⟨push_pos_of hM.1 hp hpi hm, push_pos_of hM.1 hq (hpq i hpi) hm⟩)
  have hsum := Finset.sum_le_sum fun i (_ : i ∈ (univ : Finset ι)) =>
    Finset.sum_le_sum fun k (_ : k ∈ (univ : Finset κ)) => hterm i k
  rw [hlow] at hsum
  simp only [mul_sub, Finset.sum_sub_distrib] at hsum
  rw [hL, hR]
  linarith

end DataProcessing

/-! ## 3. Shannon entropy -/

section Entropy

variable {ι : Type*} [Fintype ι]

/-- Shannon entropy `Σ −p log p`. -/
def ent (p : ι → ℝ) : ℝ := ∑ i, negMulLog (p i)

/-- `relEnt p q = Σ p log p − Σ p log q` when `q > 0` wherever `p > 0` (no positivity of `p`
needed: places with `p = 0` add nothing to either side). -/
theorem relEnt_eq_sub {p q : ι → ℝ} (hp : ∀ i, 0 ≤ p i) (hpq : ∀ i, 0 < p i → 0 < q i) :
    relEnt p q = -ent p - ∑ i, p i * Real.log (q i) := by
  unfold relEnt ent
  rw [← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rcases (hp i).lt_or_eq with h | h
  · rw [Real.log_div h.ne' (hpq i h).ne', negMulLog]; ring
  · rw [← h]; simp

end Entropy

/-! ## 4. Shared information under independent processing of the two fields -/

section Shared

variable {I J K L : Type*} [Fintype I] [Fintype J] [Fintype K] [Fintype L]

/-- Row total of a pattern on `I × J`. -/
def rowTot (P : I × J → ℝ) (i : I) : ℝ := ∑ j, P (i, j)

/-- Column total. -/
def colTot (P : I × J → ℝ) (j : J) : ℝ := ∑ i, P (i, j)

/-- Grand total. -/
def grand (P : I × J → ℝ) : ℝ := ∑ z, P z

/-- The product with the same margins and total. -/
def productPart (P : I × J → ℝ) : I × J → ℝ := fun z => rowTot P z.1 * colTot P z.2 / grand P

/-- **Shared information**: the relative entropy of a pattern from its product part. For a law
(total one) it is the mutual information of the two readings. -/
def sharedInfo (P : I × J → ℝ) : ℝ := relEnt P (productPart P)

/-- Two maps acting independently on the two arms. -/
def kron (M₁ : I → K → ℝ) (M₂ : J → L → ℝ) : I × J → K × L → ℝ :=
  fun a k => M₁ a.1 k.1 * M₂ a.2 k.2

omit [Fintype I] [Fintype J] in
theorem stochastic_kron {M₁ : I → K → ℝ} {M₂ : J → L → ℝ} (h1 : Stochastic M₁)
    (h2 : Stochastic M₂) : Stochastic (kron M₁ M₂) := by
  refine ⟨fun a k => mul_nonneg (h1.1 _ _) (h2.1 _ _), fun a => ?_⟩
  simp only [kron, Fintype.sum_prod_type]
  simp_rw [← Finset.mul_sum, h2.2, mul_one, h1.2]

omit [Fintype K] in
theorem rowTot_push_kron {M₁ : I → K → ℝ} {M₂ : J → L → ℝ} (h2 : ∀ b, ∑ j, M₂ b j = 1)
    (P : I × J → ℝ) (i : K) : rowTot (push (kron M₁ M₂) P) i = push M₁ (rowTot P) i := by
  simp only [rowTot, push, kron]
  rw [Finset.sum_comm]
  have e1 : ∀ x : I × J, ∑ j, P x * (M₁ x.1 i * M₂ x.2 j) = P x * M₁ x.1 i := fun x => by
    rw [show (∑ j, P x * (M₁ x.1 i * M₂ x.2 j)) = P x * M₁ x.1 i * ∑ j, M₂ x.2 j by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring, h2, mul_one]
  rw [Finset.sum_congr rfl fun x _ => e1 x, Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun a _ => by rw [Finset.sum_mul]

omit [Fintype L] in
theorem colTot_push_kron {M₁ : I → K → ℝ} {M₂ : J → L → ℝ} (h1 : ∀ a, ∑ i, M₁ a i = 1)
    (P : I × J → ℝ) (j : L) : colTot (push (kron M₁ M₂) P) j = push M₂ (colTot P) j := by
  simp only [colTot, push, kron]
  rw [Finset.sum_comm]
  have e1 : ∀ x : I × J, ∑ i, P x * (M₁ x.1 i * M₂ x.2 j) = P x * M₂ x.2 j := fun x => by
    rw [show (∑ i, P x * (M₁ x.1 i * M₂ x.2 j)) = P x * M₂ x.2 j * ∑ i, M₁ x.1 i by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring, h1, mul_one]
  rw [Finset.sum_congr rfl fun x _ => e1 x, Fintype.sum_prod_type, Finset.sum_comm]
  exact Finset.sum_congr rfl fun b _ => by rw [Finset.sum_mul]

theorem grand_push_kron {M₁ : I → K → ℝ} {M₂ : J → L → ℝ} (h1 : Stochastic M₁)
    (h2 : Stochastic M₂) (P : I × J → ℝ) : grand (push (kron M₁ M₂) P) = grand P :=
  sum_push (stochastic_kron h1 h2).2 P

theorem productPart_push_kron {M₁ : I → K → ℝ} {M₂ : J → L → ℝ} (h1 : Stochastic M₁)
    (h2 : Stochastic M₂) (P : I × J → ℝ) :
    productPart (push (kron M₁ M₂) P) = push (kron M₁ M₂) (productPart P) := by
  funext k
  simp only [productPart]
  rw [rowTot_push_kron h2.2, colTot_push_kron h1.2, grand_push_kron h1 h2]
  simp only [push, kron]
  rw [Finset.sum_mul_sum, Finset.sum_div, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_div]
  exact Finset.sum_congr rfl fun b _ => by simp only [productPart]; ring

omit [Fintype I] in
theorem le_rowTot {P : I × J → ℝ} (hP : ∀ z, 0 ≤ P z) (z : I × J) : P z ≤ rowTot P z.1 :=
  Finset.single_le_sum (f := fun j => P (z.1, j)) (fun _ _ => hP _) (Finset.mem_univ z.2)

omit [Fintype J] in
theorem le_colTot {P : I × J → ℝ} (hP : ∀ z, 0 ≤ P z) (z : I × J) : P z ≤ colTot P z.2 :=
  Finset.single_le_sum (f := fun i => P (i, z.2)) (fun _ _ => hP _) (Finset.mem_univ z.1)

theorem le_grand {P : I × J → ℝ} (hP : ∀ z, 0 ≤ P z) (z : I × J) : P z ≤ grand P :=
  Finset.single_le_sum (f := P) (fun x _ => hP x) (Finset.mem_univ z)

theorem productPart_nonneg {P : I × J → ℝ} (hP : ∀ z, 0 ≤ P z) (z : I × J) :
    0 ≤ productPart P z :=
  div_nonneg (mul_nonneg (Finset.sum_nonneg fun _ _ => hP _) (Finset.sum_nonneg fun _ _ => hP _))
    (Finset.sum_nonneg fun x _ => hP x)

theorem productPart_pos_of {P : I × J → ℝ} (hP : ∀ z, 0 ≤ P z) {z : I × J} (hz : 0 < P z) :
    0 < productPart P z :=
  div_pos (mul_pos (lt_of_lt_of_le hz (le_rowTot hP z)) (lt_of_lt_of_le hz (le_colTot hP z)))
    (lt_of_lt_of_le hz (le_grand hP z))

theorem grand_productPart (P : I × J → ℝ) : grand (productPart P) = grand P := by
  have hr : ∑ i, rowTot P i = grand P := by
    simp only [rowTot, grand, Fintype.sum_prod_type]
  have hc : ∑ j, colTot P j = grand P := by
    simp only [colTot, grand, Fintype.sum_prod_type]; rw [Finset.sum_comm]
  have e : grand (productPart P) = (∑ i, rowTot P i) * (∑ j, colTot P j) / grand P := by
    simp only [grand, productPart]
    rw [← Finset.sum_div, Fintype.sum_prod_type, Finset.sum_mul_sum]
  rw [e, hr, hc]
  by_cases h : grand P = 0
  · rw [h]; simp
  · field_simp

/-- Shared information is never negative. -/
theorem sharedInfo_nonneg {P : I × J → ℝ} (hP : ∀ z, 0 ≤ P z) : 0 ≤ sharedInfo P :=
  relEnt_nonneg hP (productPart_nonneg hP) (fun _ hz => productPart_pos_of hP hz)
    (grand_productPart P).symm

/-- **Independent processing of the two fields never raises what one can read of the other.** -/
theorem sharedInfo_push_le {M₁ : I → K → ℝ} {M₂ : J → L → ℝ} (h1 : Stochastic M₁)
    (h2 : Stochastic M₂) {P : I × J → ℝ} (hP : ∀ z, 0 ≤ P z) :
    sharedInfo (push (kron M₁ M₂) P) ≤ sharedInfo P := by
  unfold sharedInfo
  rw [productPart_push_kron h1 h2]
  exact relEnt_push_le (stochastic_kron h1 h2) hP (productPart_nonneg hP)
    (fun _ hz => productPart_pos_of hP hz)

/-- Along any run of independent processing, shared information never increases. -/
theorem sharedInfo_antitone {M₁ : I → I → ℝ} {M₂ : J → J → ℝ} (h1 : Stochastic M₁)
    (h2 : Stochastic M₂) (Ps : ℕ → I × J → ℝ) (h0 : ∀ z, 0 ≤ Ps 0 z)
    (hstep : ∀ t, Ps (t + 1) = push (kron M₁ M₂) (Ps t)) :
    Antitone fun t => sharedInfo (Ps t) := by
  have hnn : ∀ t z, 0 ≤ Ps t z := by
    intro t
    induction t with
    | zero => exact h0
    | succ t ih =>
      intro z
      rw [hstep t]
      exact push_nonneg (stochastic_kron h1 h2).1 ih z
  refine antitone_nat_of_succ_le fun t => ?_
  rw [hstep t]
  exact sharedInfo_push_le h1 h2 (hnn t)

/-- Zero exactly on products, for a pattern positive at every place. -/
theorem sharedInfo_eq_zero_iff {P : I × J → ℝ} (hP : ∀ z, 0 < P z) :
    sharedInfo P = 0 ↔ ∃ (a : I → ℝ) (b : J → ℝ), ∀ z, P z = a z.1 * b z.2 := by
  have hP' : ∀ z, 0 ≤ P z := fun z => (hP z).le
  unfold sharedInfo
  rw [relEnt_eq_zero_iff hP (fun z => productPart_pos_of hP' (hP z)) (grand_productPart P).symm]
  constructor
  · intro h
    refine ⟨fun i => rowTot P i / grand P, colTot P, fun z => ?_⟩
    have hz := congrFun h z
    simp only [productPart] at hz
    rw [hz]; ring
  · rintro ⟨a, b, hab⟩
    funext z
    rcases isEmpty_or_nonempty (I × J) with hE | ⟨⟨z0⟩⟩
    · exact (IsEmpty.false z).elim
    have hg : grand P = (∑ i, a i) * ∑ j, b j := by
      simp only [grand, Fintype.sum_prod_type, hab, Finset.sum_mul_sum]
    have hr : rowTot P z.1 = a z.1 * ∑ j, b j := by
      simp only [rowTot, hab, Finset.mul_sum]
    have hc : colTot P z.2 = (∑ i, a i) * b z.2 := by
      simp only [colTot, hab, Finset.sum_mul]
    have hg0 : grand P ≠ 0 := (lt_of_lt_of_le (hP z0) (le_grand hP' z0)).ne'
    simp only [productPart]
    rw [hr, hc, hab z]
    rw [hg] at hg0 ⊢
    have ha : (∑ i, a i) ≠ 0 := left_ne_zero_of_mul hg0
    have hb : (∑ j, b j) ≠ 0 := right_ne_zero_of_mul hg0
    field_simp

end Shared

/-! ## 5. The loss of a coarse-graining, and the chain rule -/

section Coarse

variable {ι κ μ : Type*} [Fintype ι] [Fintype κ] [Fintype μ] [DecidableEq κ] [DecidableEq μ]

/-- The fibre of `f` through `x`. -/
def fibre (f : ι → κ) (x : ι) : Finset ι := univ.filter fun y => f y = f x

/-- **The conditional expectation of a coarse-graining** `f`: each fibre's mass spread evenly over
the fibre. -/
def avg (f : ι → κ) (p : ι → ℝ) : ι → ℝ :=
  fun x => (∑ y ∈ fibre f x, p y) / (fibre f x).card

/-- **The loss** of the coarse-graining `f` on `p`. -/
def loss (f : ι → κ) (p : ι → ℝ) : ℝ := relEnt p (avg f p)

theorem mem_fibre_self (f : ι → κ) (x : ι) : x ∈ fibre f x := by simp [fibre]

theorem fibre_eq {f : ι → κ} {x y : ι} (h : f y = f x) : fibre f y = fibre f x := by
  ext z; simp [fibre, h]

theorem card_fibre_pos (f : ι → κ) (x : ι) : (0 : ℝ) < (fibre f x).card := by
  exact_mod_cast Finset.card_pos.mpr ⟨x, mem_fibre_self f x⟩

/-- `avg f p` is constant on each fibre. -/
theorem avg_const {f : ι → κ} (p : ι → ℝ) {x y : ι} (h : f y = f x) : avg f p y = avg f p x := by
  simp only [avg, fibre_eq h]

/-- The mass of `avg f p` over a fibre is the mass of `p` over it. -/
theorem sum_avg_fibre (f : ι → κ) (p : ι → ℝ) (x : ι) :
    ∑ y ∈ fibre f x, avg f p y = ∑ y ∈ fibre f x, p y := by
  have : ∀ y ∈ fibre f x, avg f p y = avg f p x := fun y hy =>
    avg_const p (by simpa [fibre] using hy)
  rw [Finset.sum_congr rfl this, Finset.sum_const, nsmul_eq_mul, avg]
  field_simp [(card_fibre_pos f x).ne']

/-- Summing against a function constant on fibres cannot tell `p` from `avg f p`. -/
theorem sum_mul_avg (f : ι → κ) (p : ι → ℝ) (h : κ → ℝ) :
    ∑ x, p x * h (f x) = ∑ x, avg f p x * h (f x) := by
  rw [← Finset.sum_fiberwise univ f (fun x => p x * h (f x)),
    ← Finset.sum_fiberwise univ f (fun x => avg f p x * h (f x))]
  refine Finset.sum_congr rfl fun k _ => ?_
  by_cases hk : ∃ x, f x = k
  · obtain ⟨x, rfl⟩ := hk
    have e : univ.filter (fun y => f y = f x) = fibre f x := rfl
    rw [e]
    have h1 : ∀ y ∈ fibre f x, p y * h (f y) = p y * h (f x) := fun y hy => by
      rw [show f y = f x by simpa [fibre] using hy]
    have h2 : ∀ y ∈ fibre f x, avg f p y * h (f y) = avg f p y * h (f x) := fun y hy => by
      rw [show f y = f x by simpa [fibre] using hy]
    rw [Finset.sum_congr rfl h1, Finset.sum_congr rfl h2, ← Finset.sum_mul, ← Finset.sum_mul,
      sum_avg_fibre]
  · push Not at hk
    have e : univ.filter (fun y => f y = k) = ∅ := by
      ext y; simp [hk y]
    rw [e]; simp

theorem avg_nonneg (f : ι → κ) {p : ι → ℝ} (hp : ∀ x, 0 ≤ p x) (x : ι) : 0 ≤ avg f p x :=
  div_nonneg (Finset.sum_nonneg fun y _ => hp y) (card_fibre_pos f x).le

theorem avg_pos_of (f : ι → κ) {p : ι → ℝ} (hp : ∀ x, 0 ≤ p x) {x : ι} (hx : 0 < p x) :
    0 < avg f p x := by
  refine div_pos ?_ (card_fibre_pos f x)
  exact lt_of_lt_of_le hx
    (Finset.single_le_sum (f := p) (fun y _ => hp y) (mem_fibre_self f x))

theorem sum_avg (f : ι → κ) (p : ι → ℝ) : ∑ x, avg f p x = ∑ x, p x := by
  have := sum_mul_avg f p (fun _ => 1)
  simpa using this.symm

/-- **The loss is the entropy gained:** `loss f p = ent (avg f p) − ent p`. -/
theorem loss_eq_ent_sub (f : ι → κ) {p : ι → ℝ} (hp : ∀ x, 0 ≤ p x) :
    loss f p = ent (avg f p) - ent p := by
  unfold loss
  rw [relEnt_eq_sub hp (fun x hx => avg_pos_of f hp hx)]
  have key : ∑ x, p x * Real.log (avg f p x) = ∑ x, avg f p x * Real.log (avg f p x) := by
    have hfib : ∀ x, avg f p x = (fun k => (∑ y ∈ univ.filter (fun y => f y = k), p y) /
        (univ.filter (fun y => f y = k)).card) (f x) := fun x => rfl
    simp_rw [hfib]
    exact sum_mul_avg f p (fun k => Real.log ((∑ y ∈ univ.filter (fun y => f y = k), p y) /
        (univ.filter (fun y => f y = k)).card))
  rw [key]
  unfold ent
  have : ∑ x, avg f p x * Real.log (avg f p x) = -∑ x, negMulLog (avg f p x) := by
    rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun x _ => by rw [negMulLog]; ring
  rw [this]; ring

theorem loss_nonneg (f : ι → κ) {p : ι → ℝ} (hp : ∀ x, 0 ≤ p x) : 0 ≤ loss f p :=
  relEnt_nonneg hp (avg_nonneg f hp) (fun _ hx => avg_pos_of f hp hx) (sum_avg f p).symm

/-- Averaging over the fibres of `f`, then over the coarser fibres of `g ∘ f`, is averaging over
the fibres of `g ∘ f`. -/
theorem avg_avg_comp (f : ι → κ) (g : κ → μ) (p : ι → ℝ) :
    avg (g ∘ f) (avg f p) = avg (g ∘ f) p := by
  funext x
  show (∑ y ∈ fibre (g ∘ f) x, avg f p y) / ((fibre (g ∘ f) x).card : ℝ) =
    (∑ y ∈ fibre (g ∘ f) x, p y) / ((fibre (g ∘ f) x).card : ℝ)
  congr 1
  rw [← Finset.sum_fiberwise (fibre (g ∘ f) x) f (avg f p),
    ← Finset.sum_fiberwise (fibre (g ∘ f) x) f p]
  refine Finset.sum_congr rfl fun k _ => ?_
  by_cases hk : ∃ y ∈ fibre (g ∘ f) x, f y = k
  · obtain ⟨y, hy, rfl⟩ := hk
    have e : (fibre (g ∘ f) x).filter (fun z => f z = f y) = fibre f y := by
      ext z
      simp only [fibre, Finset.mem_filter, Finset.mem_univ, true_and, Function.comp]
      constructor
      · exact fun h => h.2
      · intro h; refine ⟨?_, h⟩
        have : g (f y) = g (f x) := by simpa [fibre] using hy
        rw [h]; exact this
    rw [e, sum_avg_fibre]
  · push Not at hk
    have e : (fibre (g ∘ f) x).filter (fun z => f z = k) = ∅ := by
      ext z; simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
      exact hk z
    rw [e, Finset.sum_empty, Finset.sum_empty]

/-- **The chain rule for the loss of a coarse-graining.** -/
theorem loss_comp (f : ι → κ) (g : κ → μ) {p : ι → ℝ} (hp : ∀ x, 0 ≤ p x) :
    loss (g ∘ f) p = loss f p + loss (g ∘ f) (avg f p) := by
  rw [loss_eq_ent_sub _ hp, loss_eq_ent_sub _ hp, loss_eq_ent_sub _ (avg_nonneg f hp),
    avg_avg_comp]
  ring

/-- Each step of the chain rule is nonnegative, so the composite loss is at least each step. -/
theorem loss_le_comp (f : ι → κ) (g : κ → μ) {p : ι → ℝ} (hp : ∀ x, 0 ≤ p x) :
    loss f p ≤ loss (g ∘ f) p := by
  rw [loss_comp f g hp]
  linarith [loss_nonneg (g ∘ f) (avg_nonneg f hp)]

end Coarse

/-! ### Chains of any length -/

section Chain

variable {ι : Type*} [Fintype ι]

/-- A chain of successive coarse-grainings of `ι`, all landing in one finite type `κ`: each
`c (k+1)` factors through `c k`. -/
def Refines {κ : Type*} (c : ℕ → ι → κ) : Prop :=
  ∀ k, ∃ g : κ → κ, c (k + 1) = g ∘ c k

theorem avg_avg_of_refines {κ : Type*} [Fintype κ] [DecidableEq κ] {c : ℕ → ι → κ}
    (hc : Refines c) (k : ℕ) (p : ι → ℝ) : avg (c (k + 1)) (avg (c k) p) = avg (c (k + 1)) p := by
  obtain ⟨g, hg⟩ := hc k
  rw [hg, avg_avg_comp]

/-- **The total loss along a chain is the sum of the step losses.** Start at `p₀ = p`, and at step
`k` average over the fibres of `c k`; the loss of averaging straight over `c n` is the sum of the
losses of the `n` steps (`c 0` is the first step). -/
theorem loss_chain {κ : Type*} [Fintype κ] [DecidableEq κ] {c : ℕ → ι → κ} (hc : Refines c)
    {p : ι → ℝ} (hp : ∀ x, 0 ≤ p x) (n : ℕ) :
    loss (c n) p = loss (c 0) p +
      ∑ k ∈ Finset.range n, loss (c (k + 1)) (avg (c k) p) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ← add_assoc, ← ih]
    rw [loss_eq_ent_sub _ hp, loss_eq_ent_sub _ hp, loss_eq_ent_sub _ (avg_nonneg _ hp),
      avg_avg_of_refines hc]
    ring

end Chain

/-! ## 6. The fold -/

section Fold

/-- Two points, swapped by the fold; the coarse-graining forgets which. -/
def forget : Fin 2 → Unit := fun _ => ()

/-- On two points, the fold returns the even law `(½, ½)`. -/
theorem avg_pair (p : Fin 2 → ℝ) (x : Fin 2) : avg forget p x = (p 0 + p 1) / 2 := by
  simp [avg, fibre, forget, Fin.sum_univ_two]

/-- **The fold loses `log 2 − H(p)`**: one bit minus the entropy of the law, for any law
`(p₀, p₁)` with `p₀ + p₁ = 1`. -/
theorem fold_loss_two {p : Fin 2 → ℝ} (hp : ∀ x, 0 ≤ p x) (h1 : p 0 + p 1 = 1) :
    loss forget p = Real.log 2 - ent p := by
  rw [loss_eq_ent_sub _ hp]
  congr 1
  simp only [ent, Fin.sum_univ_two, avg_pair, h1, negMulLog]
  rw [one_div, Real.log_inv]; ring

/-- On a point mass the fold loses exactly one bit, `log 2`: the `ℤ/2` value of the entropic order
parameter. -/
theorem fold_loss_point : loss forget (fun x : Fin 2 => if x = 0 then 1 else 0) = Real.log 2 := by
  rw [fold_loss_two (fun x => by split_ifs <;> norm_num) (by simp)]
  simp [ent, Fin.sum_univ_two]

end Fold

end

end ObeliskV6.Analysis.Information.Shannon
