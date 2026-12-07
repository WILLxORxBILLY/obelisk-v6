import Mathlib
import ObeliskV6.Analysis.V1.OutAndBack
import ObeliskV6.Analysis.V1.TheWall

/-! **Carried into v6** from obelisk v1 (GitHub `obelisk-theory`), `theory/proofs/lean/Obelisk/HiddenInformation.lean` at main `3a067ad6` (contained in obelisk-theory main `6eb1683`); Lean 4.34. Namespace `Obelisk` is renamed `ObeliskV1`; imports point here. Proofs unchanged except local fixes for Lean 4.36 and the Physlib Mathlib. Quotations of the owner inside comments are replaced by a marker; the words stay in the source repository. v1 has its own geometry; nothing here is stated on the primitives of `Obelisk/Primitives.lean`. Record labels (W-, TC-, R-, S-) are v1's. -/


/-!
ADDED candidate encoding, adopts nothing.

# Hidden information: out and back as a projection, and shared information under steps

Agent-written (Claude Code subagent alpha-trion, for the worker session on branch
`claude/cone-state-space-af3d66`), 2026-11-12, **tracker #203** (Gate 0, targets T5 and the Lean
core of T1). Brief: `records/runs/20261113-cone-state-space/brief.md`; notes:
`records/runs/20261113-cone-state-space/T1-T5-NOTES.md`. Outside the build root (not imported by
`Obelisk.lean`); compiled standalone against the main checkout's existing build. No existing
module is changed.

**ADDED candidate encoding, adopts nothing.** Every definition below is an agent's encoding.
Relative entropy, the data-processing inequality and the Pythagorean identity of the information
projection are classical mathematics (Gibbs; Csiszár; Kullback); this module applies them to the
records' objects and states the bridges. Nothing here gives a meaning to any held item (the third
reading, its product with activation, the residual space, the density line, the
approached-never-reached hypothesis), nothing here chooses a law of motion, and nothing here is
read as, or measures, activation. "Shared information" is a name for a number computed from a
pattern on a square of cells, nothing more. No definition is motivated by Canonicle or any other
application.

Sections.
1. (a) Relative entropy `relEnt p q = Σ p log (p / q)` on a finite set, and Gibbs's inequality
   (`relEnt_ge_sub`, `relEnt_nonneg`, `relEnt_nonneg_of_pos`, `relEnt_eq_zero_iff`).
2. (c) Data processing for finite stochastic maps (`relEnt_push_le`), for nonnegative patterns
   with `p` zero wherever `q` is zero; no positivity of the pushes is assumed.
3. (b) T5 on the cone's lattice region (`ConeSwitch.Place n`): out and back is the
   relative-entropy projection onto products (`pythagoras`, `proj_le_same_total`,
   `pythagorasG`, `projG_le`, `relEnt_outBack_eq_zero_iff`; the dual reading `iproj_le`,
   `maxent_outBack`), with the statement that the plain
   `relEnt` is *not* minimised over all products without fixing the total (`plain_not_min`).
4. (d) T1 core on a full rectangle: shared information `sharedInfo P = relEnt P (productPart P)`
   (`RectangleSplit.productPart`), never raised by independent stochastic maps on the two arms
   (`sharedInfo_push_le`, `sharedInfo_antitone`), zero exactly on products
   (`sharedInfo_eq_zero_iff`).
5. (e) The connection to the fold (C-072 item 5): the sequential sweep of the records' step is a
   product of stochastic maps, so it never raises shared information (`sharedInfo_sweeps_le`),
   and under item 5's conditions it carries unfoldings to unfoldings (`cone_sweep_le`);
   the records' step with all links at once is not, and under item 5's own conditions it raises
   the shared information of the unfolded pattern from zero (`records_step_creates`,
   `cone_step_creates`, with an exact two-cell instance in which every step table is
   nonnegative, `two_cell_instance`).
-/

namespace ObeliskV1.HiddenInformation

open Finset

noncomputable section

/-! ## 1. Relative entropy and Gibbs's inequality -/

section Gibbs

variable {ι : Type*} [Fintype ι]

/-- ADDED candidate encoding, adopts nothing. The relative entropy of `p` from `q` on a finite set,
`Σ_i p i · log (p i / q i)` (natural logarithm; Lean's `Real.log 0 = 0`, so a place with
`p i = 0` contributes nothing). -/
def relEnt (p q : ι → ℝ) : ℝ := ∑ i, p i * Real.log (p i / q i)

/-- A tool only. The pointwise inequality `s log (s / t) ≥ s − t`. -/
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

/-- A tool only. The strict pointwise inequality, for `s ≠ t`. -/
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

/-- **(a) Gibbs, with totals.** For nonnegative `p`, `q` with `q` positive wherever `p` is,
`relEnt p q ≥ Σ p − Σ q`. -/
theorem relEnt_ge_sub {p q : ι → ℝ} (hp : ∀ i, 0 ≤ p i) (hq : ∀ i, 0 ≤ q i)
    (hpq : ∀ i, 0 < p i → 0 < q i) : ∑ i, p i - ∑ i, q i ≤ relEnt p q := by
  rw [← Finset.sum_sub_distrib]
  exact Finset.sum_le_sum fun i _ => gibbs_pt (hp i) (hq i) (hpq i)

/-- **(a) Gibbs.** For nonnegative `p`, `q` with equal totals and `q` positive wherever `p` is,
`relEnt p q ≥ 0`. -/
theorem relEnt_nonneg {p q : ι → ℝ} (hp : ∀ i, 0 ≤ p i) (hq : ∀ i, 0 ≤ q i)
    (hpq : ∀ i, 0 < p i → 0 < q i) (htot : ∑ i, p i = ∑ i, q i) : 0 ≤ relEnt p q := by
  have := relEnt_ge_sub hp hq hpq
  linarith

/-- **(a) Gibbs, as the brief states it**: positive `p`, `q` with equal totals. -/
theorem relEnt_nonneg_of_pos {p q : ι → ℝ} (hp : ∀ i, 0 < p i) (hq : ∀ i, 0 < q i)
    (htot : ∑ i, p i = ∑ i, q i) : 0 ≤ relEnt p q :=
  relEnt_nonneg (fun i => (hp i).le) (fun i => (hq i).le) (fun i _ => hq i) htot

/-- **(a) The equality case.** For positive `p`, `q` with equal totals, `relEnt p q = 0` exactly
when `p = q`. -/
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

/-- With positive entries the relative entropy is `Σ p (log p − log q)`. -/
theorem relEnt_eq_sub_log {p q : ι → ℝ} (hp : ∀ i, 0 < p i) (hq : ∀ i, 0 < q i) :
    relEnt p q = ∑ i, p i * (Real.log (p i) - Real.log (q i)) :=
  Finset.sum_congr rfl fun i _ => by rw [Real.log_div (hp i).ne' (hq i).ne']

end Gibbs

/-! ## 2. Data processing for finite stochastic maps -/

section DataProcessing

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- ADDED candidate encoding, adopts nothing. A finite map `M` (`M i k` is the share of what is at
`i` sent to `k`) is stochastic when its entries are nonnegative and each row adds to one. -/
def Stochastic (M : ι → κ → ℝ) : Prop := (∀ i k, 0 ≤ M i k) ∧ ∀ i, ∑ k, M i k = 1

/-- ADDED candidate encoding, adopts nothing. The push of a pattern by a finite map:
`(push M p) k = Σ_i p i · M i k`. -/
def push (M : ι → κ → ℝ) (p : ι → ℝ) : κ → ℝ := fun k => ∑ i, p i * M i k

omit [Fintype κ] in
theorem push_nonneg {M : ι → κ → ℝ} (hM : ∀ i k, 0 ≤ M i k) {p : ι → ℝ} (hp : ∀ i, 0 ≤ p i)
    (k : κ) : 0 ≤ push M p k :=
  Finset.sum_nonneg fun i _ => mul_nonneg (hp i) (hM i k)

/-- A stochastic map keeps the total. -/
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
/-- The push keeps "`q` positive wherever `p` is". -/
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

/-- A tool only. The term-by-term bound of the data-processing proof. -/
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

/-- **(c) Data processing.** A stochastic map never raises the relative entropy: for nonnegative
`p`, `q` with `q` positive wherever `p` is, `relEnt (push M p) (push M q) ≤ relEnt p q`. No
positivity of the pushes is assumed. -/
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

/-! ## 3. T5: out and back is the relative-entropy projection onto products -/

section Projection

open ObeliskV1.ConeSwitch ObeliskV1.LandingKernel ObeliskV1.OutAndBack

variable {n : ℕ}

/-- A tool only. A pattern whose two readings are those of another pattern is orthogonal, against
the difference, to every "down profile plus across profile". -/
theorem sum_sub_mul_split {e q : ConeSwitch.Place n → ℝ} (hd : dnR e = dnR q) (ha : acR e = acR q)
    (F G : Fin n → ℝ) : ∑ z, (e z - q z) * (F z.1.1 + G z.1.2) = 0 := by
  have h1 := sum_weight_dn F e
  have h2 := sum_weight_dn F q
  have h3 := sum_weight_ac G e
  have h4 := sum_weight_ac G q
  have hd' : ∀ k, dnL k e = dnL k q := fun k => congrFun hd k
  have ha' : ∀ k, acL k e = acL k q := fun k => congrFun ha k
  have hsplit : ∑ z, (e z - q z) * (F z.1.1 + G z.1.2) =
      (∑ z, F z.1.1 * e z - ∑ z, F z.1.1 * q z) + (∑ z, G z.1.2 * e z - ∑ z, G z.1.2 * q z) := by
    rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun z _ => by ring
  rw [hsplit, h1, h2, h3, h4]
  simp only [hd', ha', sub_self, add_zero]

/-- The logarithm of a positive product is a down profile plus an across profile. -/
theorem log_prodPat {α β : Fin n → ℝ} (hr : ∀ z, 0 < prodPat α β z) (z : ConeSwitch.Place n) :
    Real.log (prodPat α β z) = Real.log (α z.1.1) + Real.log (β z.1.2) :=
  Real.log_mul (left_ne_zero_of_mul (hr z).ne') (right_ne_zero_of_mul (hr z).ne')

/-- Out and back keeps the total. -/
theorem total_outBack {e : ConeSwitch.Place n → ℝ} (he : ∀ z, 0 < e z) :
    ∑ z, outBack e z = ∑ z, e z := by
  rw [total_eq_sum_dnR, total_eq_sum_dnR e, dnR_outBack he]

/-- **(b) T5, the Pythagorean identity.** For a pattern `e` positive at every place, its out and
back `q* = outBack e`, and every product `r = prodPat α β` positive at every place:
`relEnt e r = relEnt e q* + relEnt q* r`. -/
theorem pythagoras {e : ConeSwitch.Place n → ℝ} (he : ∀ z, 0 < e z) {α β : Fin n → ℝ}
    (hr : ∀ z, 0 < prodPat α β z) :
    relEnt e (prodPat α β) = relEnt e (outBack e) + relEnt (outBack e) (prodPat α β) := by
  have hq := outBack_pos he
  rw [relEnt_eq_sub_log he hr, relEnt_eq_sub_log he hq, relEnt_eq_sub_log hq hr]
  have key : ∑ z, (e z - outBack e z) * (Real.log (outBack e z) - Real.log (prodPat α β z)) = 0 :=
    (Finset.sum_congr rfl fun z _ => by rw [log_outBack he z, log_prodPat hr z]; ring).trans
      (sum_sub_mul_split (dnR_outBack he).symm (acR_outBack he).symm
        (fun k => Real.log (fitA (dnR e) (acR e) k) - Real.log (α k))
        (fun k => Real.log (fitB (dnR e) (acR e) k) - Real.log (β k)))
  have expand : ∑ z, e z * (Real.log (e z) - Real.log (prodPat α β z)) -
      (∑ z, e z * (Real.log (e z) - Real.log (outBack e z)) +
        ∑ z, outBack e z * (Real.log (outBack e z) - Real.log (prodPat α β z))) =
      ∑ z, (e z - outBack e z) * (Real.log (outBack e z) - Real.log (prodPat α β z)) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun z _ => by ring
  linarith

/-- **(b) Corollary: the projection, at a fixed total.** Among products positive at every place
with the same total as `e`, out and back is nearest to `e` in relative entropy. -/
theorem proj_le_same_total {e : ConeSwitch.Place n → ℝ} (he : ∀ z, 0 < e z) {α β : Fin n → ℝ}
    (hr : ∀ z, 0 < prodPat α β z) (htot : ∑ z, prodPat α β z = ∑ z, e z) :
    relEnt e (outBack e) ≤ relEnt e (prodPat α β) := by
  rw [pythagoras he hr]
  have := relEnt_nonneg_of_pos (outBack_pos he) hr (by rw [total_outBack he, htot])
  linarith

/-- **(b) The dual reading of the same identity.** Among all patterns positive at every place with
the readings of `e`, out and back is the one nearest, in relative entropy taken from the pattern,
to any fixed product positive at every place. -/
theorem iproj_le {e e' : ConeSwitch.Place n → ℝ} (he : ∀ z, 0 < e z) (he' : ∀ z, 0 < e' z)
    (hd : dnR e' = dnR e) (ha : acR e' = acR e) {α β : Fin n → ℝ}
    (hr : ∀ z, 0 < prodPat α β z) :
    relEnt (outBack e) (prodPat α β) ≤ relEnt e' (prodPat α β) := by
  have hq : outBack e' = outBack e := outBack_congr hd ha
  have h := pythagoras he' hr
  rw [hq] at h
  have h0 := relEnt_nonneg_of_pos he' (outBack_pos he)
    (by rw [total_outBack he, total_eq_sum_dnR, total_eq_sum_dnR e, hd])
  linarith

/-- **(b) The largest entropy.** Among all patterns positive at every place with the readings of
`e`, out and back has the smallest `Σ x log x` (the largest entropy). The case of `iproj_le` with
every factor one. -/
theorem maxent_outBack {e e' : ConeSwitch.Place n → ℝ} (he : ∀ z, 0 < e z) (he' : ∀ z, 0 < e' z)
    (hd : dnR e' = dnR e) (ha : acR e' = acR e) :
    ∑ z, outBack e z * Real.log (outBack e z) ≤ ∑ z, e' z * Real.log (e' z) := by
  have h := iproj_le he he' hd ha (α := fun _ => 1) (β := fun _ => 1) (fun z => by
    show (0 : ℝ) < 1 * 1; norm_num)
  simpa [relEnt, prodPat] using h

/-- **(b) What the brief's plain statement misses.** Without fixing the total, the plain `relEnt`
is not minimised by out and back: for `n ≥ 1` the product `2 · q*` (positive at every place) is
strictly nearer, `relEnt e (2 q*) = relEnt e q* − (Σ e) log 2`. -/
theorem plain_not_min {e : ConeSwitch.Place n → ℝ} (he : ∀ z, 0 < e z) (hn : 0 < n) :
    ∃ α β : Fin n → ℝ, (∀ z, 0 < prodPat α β z) ∧
      relEnt e (prodPat α β) < relEnt e (outBack e) := by
  refine ⟨fun k => 2 * fitA (dnR e) (acR e) k, fitB (dnR e) (acR e), fun z => ?_, ?_⟩
  · have := outBack_pos he z
    show 0 < 2 * fitA (dnR e) (acR e) z.1.1 * fitB (dnR e) (acR e) z.1.2
    have h2 : outBack e z = fitA (dnR e) (acR e) z.1.1 * fitB (dnR e) (acR e) z.1.2 := rfl
    rw [mul_assoc]; rw [h2] at this; positivity
  · have hq := outBack_pos he
    have hr : ∀ z, prodPat (fun k => 2 * fitA (dnR e) (acR e) k) (fitB (dnR e) (acR e)) z =
        2 * outBack e z := fun z => by
      show 2 * fitA (dnR e) (acR e) z.1.1 * fitB (dnR e) (acR e) z.1.2 =
        2 * (fitA (dnR e) (acR e) z.1.1 * fitB (dnR e) (acR e) z.1.2)
      ring
    have hsum : relEnt e (prodPat (fun k => 2 * fitA (dnR e) (acR e) k) (fitB (dnR e) (acR e))) =
        relEnt e (outBack e) - (∑ z, e z) * Real.log 2 := by
      unfold relEnt
      rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun z _ => ?_
      rw [hr z, Real.log_div (he z).ne' (by have := hq z; positivity),
        Real.log_div (he z).ne' (hq z).ne', Real.log_mul (by norm_num) (hq z).ne']
      ring
    rw [hsum]
    have hpos : 0 < ∑ z, e z := by
      have : Nonempty (ConeSwitch.Place n) := ⟨dg ⟨0, hn⟩⟩
      exact Finset.sum_pos (fun z _ => he z) Finset.univ_nonempty
    have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
    nlinarith

/-- ADDED candidate encoding, adopts nothing. The relative entropy with the totals' correction,
`relEnt p q − Σ p + Σ q` (nonnegative for every pair of positive patterns, `relEnt_ge_sub`). -/
def relEntG {ι : Type*} [Fintype ι] (p q : ι → ℝ) : ℝ := relEnt p q - ∑ i, p i + ∑ i, q i

/-- **(b) T5, the Pythagorean identity for the corrected relative entropy.** -/
theorem pythagorasG {e : ConeSwitch.Place n → ℝ} (he : ∀ z, 0 < e z) {α β : Fin n → ℝ}
    (hr : ∀ z, 0 < prodPat α β z) :
    relEntG e (prodPat α β) = relEntG e (outBack e) + relEntG (outBack e) (prodPat α β) := by
  unfold relEntG
  rw [pythagoras he hr, total_outBack he]
  ring

/-- **(b) Corollary: the projection onto all products.** In the corrected relative entropy, out
and back is nearest to `e` among all products positive at every place, whatever their total. -/
theorem projG_le {e : ConeSwitch.Place n → ℝ} (he : ∀ z, 0 < e z) {α β : Fin n → ℝ}
    (hr : ∀ z, 0 < prodPat α β z) :
    relEntG e (outBack e) ≤ relEntG e (prodPat α β) := by
  rw [pythagorasG he hr]
  have := relEnt_ge_sub (fun z => (outBack_pos he z).le) (fun z => (hr z).le) (fun z _ => hr z)
  unfold relEntG
  linarith

/-- At out and back the two relative entropies agree (equal totals). -/
theorem relEntG_outBack {e : ConeSwitch.Place n → ℝ} (he : ∀ z, 0 < e z) :
    relEntG e (outBack e) = relEnt e (outBack e) := by
  unfold relEntG; rw [total_outBack he]; ring

/-- **(b) Corollary: zero exactly on products.** For a pattern positive at every place, the
relative entropy from its out and back is zero exactly when it is itself a product with positive
factors. -/
theorem relEnt_outBack_eq_zero_iff {e : ConeSwitch.Place n → ℝ} (he : ∀ z, 0 < e z) :
    relEnt e (outBack e) = 0 ↔
      ∃ α β : Fin n → ℝ, (∀ k, 0 < α k) ∧ (∀ k, 0 < β k) ∧ e = prodPat α β := by
  rw [relEnt_eq_zero_iff he (outBack_pos he) (total_outBack he).symm]
  constructor
  · intro h
    exact ⟨fitA (dnR e) (acR e), fitB (dnR e) (acR e), fitA_pos (good_of_pos he),
      fitB_pos (good_of_pos he), h⟩
  · rintro ⟨α, β, hα, hβ, rfl⟩
    exact (outBack_prodPat hα hβ).symm

end Projection

/-! ## 4. T1 core: shared information under independent stochastic maps -/

section Shared

open ObeliskV1.RectangleSplit

variable {I J K L : Type*} [Fintype I] [Fintype J] [Fintype K] [Fintype L]

/-- ADDED candidate encoding, adopts nothing. **Shared information** of a pattern on a full
rectangle: the relative entropy of the pattern from its product part
`productPart P (i, j) = rowTot P i · colTot P j / grand P` (`RectangleSplit.productPart`, the
product with the same readings and total). Normalisation: this is the total `grand P` times the
classical mutual information (in nats) of the normalised pattern `P / grand P`; for `grand P = 1`
it is that mutual information (`sharedInfo_of_grand_one`). -/
def sharedInfo (P : I × J → ℝ) : ℝ := relEnt P (productPart P)

/-- **Normalisation.** For a pattern of total one, shared information is the classical mutual
information `Σ P log (P / (row total · column total))`. -/
theorem sharedInfo_of_grand_one {P : I × J → ℝ} (h1 : grand P = 1) :
    sharedInfo P = ∑ z, P z * Real.log (P z / (rowTot P z.1 * colTot P z.2)) := by
  unfold sharedInfo relEnt
  exact Finset.sum_congr rfl fun z _ => by rw [productPart_apply, h1, div_one]

/-- ADDED candidate encoding, adopts nothing. Two maps acting independently on the two arms,
`(kron M₁ M₂) (a, b) (i, j) = M₁ a i · M₂ b j`. -/
def kron (M₁ : I → K → ℝ) (M₂ : J → L → ℝ) : I × J → K × L → ℝ :=
  fun a k => M₁ a.1 k.1 * M₂ a.2 k.2

/-- ADDED candidate encoding, adopts nothing. The brief's form of the independent push:
`(push2 M₁ M₂ P) (i, j) = Σ_a Σ_b P (a, b) · M₁ a i · M₂ b j`. -/
def push2 (M₁ : I → K → ℝ) (M₂ : J → L → ℝ) (P : I × J → ℝ) : K × L → ℝ :=
  fun k => ∑ a, ∑ b, P (a, b) * M₁ a k.1 * M₂ b k.2

omit [Fintype K] [Fintype L] in
theorem push2_eq (M₁ : I → K → ℝ) (M₂ : J → L → ℝ) (P : I × J → ℝ) :
    push2 M₁ M₂ P = push (kron M₁ M₂) P := by
  funext k
  simp only [push2, push, kron, Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring

omit [Fintype I] [Fintype J] in
theorem stochastic_kron {M₁ : I → K → ℝ} {M₂ : J → L → ℝ} (h1 : Stochastic M₁)
    (h2 : Stochastic M₂) : Stochastic (kron M₁ M₂) := by
  refine ⟨fun a k => mul_nonneg (h1.1 _ _) (h2.1 _ _), fun a => ?_⟩
  simp only [kron, Fintype.sum_prod_type]
  simp_rw [← Finset.mul_sum, h2.2, mul_one, h1.2]

omit [Fintype K] in
/-- The pushed pattern's row totals are the push of the row totals. -/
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
/-- The pushed pattern's column totals are the push of the column totals. -/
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

/-- **The product part of the push is the push of the product part.** -/
theorem productPart_push_kron {M₁ : I → K → ℝ} {M₂ : J → L → ℝ} (h1 : Stochastic M₁)
    (h2 : Stochastic M₂) (P : I × J → ℝ) :
    productPart (push (kron M₁ M₂) P) = push (kron M₁ M₂) (productPart P) := by
  funext k
  rw [productPart_apply, rowTot_push_kron h2.2, colTot_push_kron h1.2, grand_push_kron h1 h2]
  simp only [push, kron, productPart_apply]
  rw [Finset.sum_mul_sum, Finset.sum_div, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_div]
  exact Finset.sum_congr rfl fun b _ => by ring

omit [Fintype I] in
theorem rowTot_nonneg {P : I × J → ℝ} (hP : ∀ z, 0 ≤ P z) (i : I) : 0 ≤ rowTot P i :=
  Finset.sum_nonneg fun _ _ => hP _

omit [Fintype J] in
theorem colTot_nonneg {P : I × J → ℝ} (hP : ∀ z, 0 ≤ P z) (j : J) : 0 ≤ colTot P j :=
  Finset.sum_nonneg fun _ _ => hP _

omit [Fintype I] in
theorem le_rowTot {P : I × J → ℝ} (hP : ∀ z, 0 ≤ P z) (z : I × J) : P z ≤ rowTot P z.1 :=
  Finset.single_le_sum (f := fun j => P (z.1, j)) (fun _ _ => hP _) (Finset.mem_univ z.2)

omit [Fintype J] in
theorem le_colTot {P : I × J → ℝ} (hP : ∀ z, 0 ≤ P z) (z : I × J) : P z ≤ colTot P z.2 :=
  Finset.single_le_sum (f := fun i => P (i, z.2)) (fun _ _ => hP _) (Finset.mem_univ z.1)

theorem le_grand {P : I × J → ℝ} (hP : ∀ z, 0 ≤ P z) (z : I × J) : P z ≤ grand P :=
  Finset.single_le_sum (f := P) (fun x _ => hP x) (Finset.mem_univ z)

theorem productPart_nonneg {P : I × J → ℝ} (hP : ∀ z, 0 ≤ P z) (z : I × J) :
    0 ≤ productPart P z := by
  rw [productPart_apply]
  exact div_nonneg (mul_nonneg (rowTot_nonneg hP _) (colTot_nonneg hP _))
    (Finset.sum_nonneg fun x _ => hP x)

theorem productPart_pos_of {P : I × J → ℝ} (hP : ∀ z, 0 ≤ P z) {z : I × J} (hz : 0 < P z) :
    0 < productPart P z := by
  rw [productPart_apply]
  exact div_pos (mul_pos (lt_of_lt_of_le hz (le_rowTot hP z)) (lt_of_lt_of_le hz (le_colTot hP z)))
    (lt_of_lt_of_le hz (le_grand hP z))

theorem grand_productPart (P : I × J → ℝ) : grand (productPart P) = grand P := by
  have h := grand_remainder P
  simp only [remainder, grand, Pi.sub_apply, Finset.sum_sub_distrib] at h
  unfold grand
  linarith

/-- Shared information is never negative, for a nonnegative pattern. -/
theorem sharedInfo_nonneg {P : I × J → ℝ} (hP : ∀ z, 0 ≤ P z) : 0 ≤ sharedInfo P :=
  relEnt_nonneg hP (productPart_nonneg hP) (fun _ hz => productPart_pos_of hP hz)
    (grand_productPart P).symm

/-- **(d) T1 core.** Independent stochastic maps on the two arms never raise shared information,
for every nonnegative pattern. -/
theorem sharedInfo_push_le {M₁ : I → K → ℝ} {M₂ : J → L → ℝ} (h1 : Stochastic M₁)
    (h2 : Stochastic M₂) {P : I × J → ℝ} (hP : ∀ z, 0 ≤ P z) :
    sharedInfo (push2 M₁ M₂ P) ≤ sharedInfo P := by
  unfold sharedInfo
  rw [push2_eq, productPart_push_kron h1 h2]
  exact relEnt_push_le (stochastic_kron h1 h2) hP (productPart_nonneg hP)
    (fun _ hz => productPart_pos_of hP hz)

/-- **(d) T1 core, along a run.** Along any sequence `P (t + 1) = push2 M₁ M₂ (P t)` from a
nonnegative start, shared information never increases. -/
theorem sharedInfo_antitone {M₁ : I → I → ℝ} {M₂ : J → J → ℝ} (h1 : Stochastic M₁)
    (h2 : Stochastic M₂) (Ps : ℕ → I × J → ℝ) (h0 : ∀ z, 0 ≤ Ps 0 z)
    (hstep : ∀ t, Ps (t + 1) = push2 M₁ M₂ (Ps t)) : Antitone fun t => sharedInfo (Ps t) := by
  have hnn : ∀ t z, 0 ≤ Ps t z := by
    intro t
    induction t with
    | zero => exact h0
    | succ t ih =>
      intro z
      rw [hstep t, push2_eq]
      exact push_nonneg (stochastic_kron h1 h2).1 ih z
  refine antitone_nat_of_succ_le fun t => ?_
  rw [hstep t]
  exact sharedInfo_push_le h1 h2 (hnn t)

/-- **(d) Zero exactly on products.** For a pattern positive at every place, shared information is
zero exactly when the pattern is a product. -/
theorem sharedInfo_eq_zero_iff {P : I × J → ℝ} (hP : ∀ z, 0 < P z) :
    sharedInfo P = 0 ↔ ∃ (a : I → ℝ) (b : J → ℝ), P = prod a b := by
  have hP' : ∀ z, 0 ≤ P z := fun z => (hP z).le
  unfold sharedInfo
  rw [relEnt_eq_zero_iff hP (fun z => productPart_pos_of hP' (hP z)) (grand_productPart P).symm]
  constructor
  · intro h
    refine ⟨fun i => rowTot P i / grand P, colTot P, ?_⟩
    conv_lhs => rw [h]
    funext z
    rw [productPart_apply]
    simp only [prod]
    ring
  · rintro ⟨a, b, hab⟩
    rcases isEmpty_or_nonempty (I × J) with hE | hE
    · funext z; exact (IsEmpty.false z).elim
    · obtain ⟨z⟩ := hE
      have hT : grand (prod a b) ≠ 0 := by
        rw [← hab]; exact (lt_of_lt_of_le (hP z) (le_grand hP' z)).ne'
      rw [hab, productPart_prod hT]

/-- Shared information of a product is zero (no positivity needed beyond a nonzero total). -/
theorem sharedInfo_prod {a : I → ℝ} {b : J → ℝ} (hT : grand (prod a b) ≠ 0) :
    sharedInfo (prod a b) = 0 := by
  unfold sharedInfo
  rw [productPart_prod hT]
  unfold relEnt
  refine Finset.sum_eq_zero fun z _ => ?_
  by_cases h : prod a b z = 0
  · rw [h, zero_mul]
  · rw [div_self h, Real.log_one, mul_zero]

end Shared

/-! ## 5. (e) The fold of C-072 item 5: what the records' step does to shared information -/

section Fold

open ObeliskV1.RectangleSplit ObeliskV1.DriftDiffusion ObeliskV1.TheWall

variable {I J : Type*} [Fintype I] [Fintype J]

/-- The tick of `RectangleSplit` (a conserving table along each direction) is the independent push
of the transposed tables. -/
theorem tick_eq_push2 (A : I → I → ℝ) (B : J → J → ℝ) (u : I × J → ℝ) :
    tick A B u = push2 (fun a i => A i a) (fun b j => B j b) u := by
  funext p
  simp only [tick, push2, Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring

/-- A conserving table with nonnegative entries is, transposed, a stochastic map. -/
theorem stochastic_of_conserving {A : I → I → ℝ} (hA : ∀ i i', 0 ≤ A i i') (hc : Conserving A) :
    Stochastic (fun a i => A i a) :=
  ⟨fun a i => hA i a, hc⟩

/-- **(e) The tick never raises shared information.** -/
theorem sharedInfo_tick_le {A : I → I → ℝ} {B : J → J → ℝ} (hA : ∀ i i', 0 ≤ A i i')
    (hAc : Conserving A) (hB : ∀ j j', 0 ≤ B j j') (hBc : Conserving B) {u : I × J → ℝ}
    (hu : ∀ z, 0 ≤ u z) : sharedInfo (tick A B u) ≤ sharedInfo u := by
  rw [tick_eq_push2]
  exact sharedInfo_push_le (stochastic_of_conserving hA hAc) (stochastic_of_conserving hB hBc) hu

/-- The records' one-line step table is nonnegative when the step is small enough for the rates. -/
theorem stepMat_nonneg [DecidableEq I] {τ : ℝ} {k : I → I → ℝ} (hτ : 0 ≤ τ)
    (hk : ∀ i j, 0 ≤ k i j) (hsmall : ∀ i, τ * ∑ l, k i l ≤ 1) (i i' : I) :
    0 ≤ stepMat τ k i i' := by
  unfold stepMat
  split_ifs with h
  · subst h
    have := hsmall i
    have := mul_nonneg hτ (hk i i)
    linarith
  · simpa using mul_nonneg hτ (hk i' i)

/-- **(e) The sequential sweep never raises shared information.** The records' step along `I` in
every column, then along `J` in every row (`RectangleSplit.sweepJ ∘ sweepI`, which is a tick,
`sweeps_eq_tick`), with nonnegative step tables, never raises the shared information of a
nonnegative pattern. -/
theorem sharedInfo_sweeps_le [DecidableEq I] [DecidableEq J] {τ : ℝ} {kI : I → I → ℝ}
    {kJ : J → J → ℝ} (hI : ∀ i i', 0 ≤ stepMat τ kI i i') (hJ : ∀ j j', 0 ≤ stepMat τ kJ j j')
    {u : I × J → ℝ} (hu : ∀ z, 0 ≤ u z) :
    sharedInfo (sweepJ τ kJ (sweepI τ kI u)) ≤ sharedInfo u := by
  rw [sweeps_eq_tick]
  exact sharedInfo_tick_le hI (stepMat_conserving τ kI) hJ (stepMat_conserving τ kJ) hu

/-- A tool only. The entries of the records' all-at-once step of a product `u ⊗ u` on the square
with one profile along both directions. -/
theorem flowStep_prod_self_apply [DecidableEq I] (τ : ℝ) (k : I → I → ℝ) (u : I → ℝ) (i j : I) :
    flowStep τ (rectRate k k) (prod u u) (i, j) =
      flowStep τ k u i * flowStep τ k u j - τ ^ 2 * (netFlow k u i * netFlow k u j) := by
  rw [flowStep_rect_prod]
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, prod]

/-- **(e) The records' step with all links at once can create shared information.** On the full
square with the same rates along both directions, start from a product `u ⊗ u` with `u` positive
and not at rest. For every nonzero step size at which the next pattern is positive, its shared
information is strictly positive, while the start's is zero. -/
theorem records_step_creates [DecidableEq I] {τ : ℝ} (hτ : τ ≠ 0) (k : I → I → ℝ) {u : I → ℝ}
    (hu : ∀ i, 0 < u i) (hmove : ∃ i, netFlow k u i ≠ 0)
    (hpos : ∀ z, 0 < flowStep τ (rectRate k k) (prod u u) z) :
    sharedInfo (prod u u) = 0 ∧ 0 < sharedInfo (flowStep τ (rectRate k k) (prod u u)) := by
  obtain ⟨i0, hi0⟩ := hmove
  have hsu : 0 < ∑ i, u i := Finset.sum_pos (fun i _ => hu i) ⟨i0, Finset.mem_univ _⟩
  refine ⟨sharedInfo_prod ?_, ?_⟩
  · rw [grand_prod]; exact (mul_pos hsu hsu).ne'
  set X := flowStep τ (rectRate k k) (prod u u) with hX
  set a := flowStep τ k u with ha
  set c := netFlow k u with hc
  -- a and c are not proportional
  have hnp : ∃ i i', a i * c i' ≠ a i' * c i := by
    by_contra h
    push Not at h
    have hca : ∀ i, (∑ i', a i') * c i = 0 := by
      intro i
      have hs : ∑ i', a i * c i' = ∑ i', a i' * c i := Finset.sum_congr rfl fun i' _ => h i i'
      rw [← Finset.mul_sum, ← Finset.sum_mul] at hs
      have h0 : ∑ i', c i' = 0 := sum_netFlow k u
      rw [h0, mul_zero] at hs
      exact hs.symm
    have hsa : ∑ i', a i' = ∑ i, u i := total_flowStep τ k u
    have := hca i0
    rw [hsa] at this
    exact hi0 (by
      rcases mul_eq_zero.1 this with h1 | h1
      · exact absurd h1 hsu.ne'
      · exact h1)
  obtain ⟨i, i', hii⟩ := hnp
  refine lt_of_le_of_ne (sharedInfo_nonneg fun z => (hpos z).le) fun h0 => ?_
  obtain ⟨α, β, hab⟩ := (sharedInfo_eq_zero_iff hpos).1 h0.symm
  have hm : X (i, i) * X (i', i') - X (i, i') * X (i', i) = 0 := by
    rw [hab]; simp only [prod]; ring
  rw [hX, flowStep_prod_self_apply, flowStep_prod_self_apply, flowStep_prod_self_apply,
    flowStep_prod_self_apply, ← ha, ← hc] at hm
  have hid : (a i * a i - τ ^ 2 * (c i * c i)) * (a i' * a i' - τ ^ 2 * (c i' * c i')) -
      (a i * a i' - τ ^ 2 * (c i * c i')) * (a i' * a i - τ ^ 2 * (c i' * c i)) =
      -(τ ^ 2 * (a i * c i' - a i' * c i) ^ 2) := by ring
  rw [hid, neg_eq_zero] at hm
  have h1 : τ ^ 2 ≠ 0 := pow_ne_zero 2 hτ
  have h2 : (a i * c i' - a i' * c i) ^ 2 ≠ 0 := pow_ne_zero 2 (sub_ne_zero.2 hii)
  exact mul_ne_zero h1 h2 hm

variable {n : ℕ}

/-- A cone pattern whose unfolding is positive is positive. -/
theorem pos_of_fold_pos {v : ConeSwitch.Place n → ℝ} (h : ∀ z, 0 < fold v z)
    (x : ConeSwitch.Place n) : 0 < v x := by
  have hx := h (x.1.1, x.1.2)
  have hpl : ConeFolds.pl x.1.1 x.1.2 = x :=
    Subtype.ext (Prod.ext (max_eq_left x.2) (min_eq_right x.2))
  simp only [TheWall.fold, hpl] at hx
  split_ifs at hx <;> linarith

/-- **(e) Under C-072 item 5's own conditions** (surface places as half cells, one profile of
forward rates `p` and one of back rates `q` used along both kinds of link): if a cone pattern `v`
unfolds to a product `u ⊗ u` with `u` positive and not at rest under the one-line law, then for
every nonzero step size at which the next unfolding is positive, one step of the half-cell law
raises the shared information of the unfolding from zero to a positive number. -/
theorem cone_step_creates (p q : ℕ → ℝ) {τ : ℝ} (hτ : τ ≠ 0) {v : ConeSwitch.Place n → ℝ}
    {u : Fin n → ℝ} (hu : ∀ i, 0 < u i) (hfold : fold v = prod u u)
    (hmove : ∃ i, netFlow (nbRate p q) u i ≠ 0)
    (hpos : ∀ z, 0 < fold (flowStep τ (halfRate p q) v) z) :
    sharedInfo (fold v) = 0 ∧ 0 < sharedInfo (fold (flowStep τ (halfRate p q) v)) := by
  rw [fold_flowStep, hfold] at hpos ⊢
  exact records_step_creates hτ (nbRate p q) hu hmove hpos

/-- The unfolding of a pattern equals its mirror image. -/
theorem fold_symm (v : ConeSwitch.Place n → ℝ) (i j : Fin n) :
    fold v (i, j) = fold v (j, i) := by
  simp only [TheWall.fold]
  rw [ConeFolds.pl_comm i j]
  by_cases h : i = j
  · subst h; rfl
  · simp only [h, Ne.symm h, ite_false]

theorem fold_nonneg {v : ConeSwitch.Place n → ℝ} (hv : ∀ x, 0 ≤ v x) (z : Fin n × Fin n) :
    0 ≤ fold v z := by
  simp only [TheWall.fold]
  split_ifs
  · exact hv _
  · exact div_nonneg (hv _) (by norm_num)

/-- The tick with one table along both directions keeps a pattern equal to its mirror image. -/
theorem tick_symm (S : Fin n → Fin n → ℝ) {U : Fin n × Fin n → ℝ}
    (hU : ∀ i j, U (i, j) = U (j, i)) (i j : Fin n) : tick S S U (i, j) = tick S S U (j, i) := by
  simp only [tick]
  refine Fintype.sum_equiv (Equiv.prodComm _ _) _ _ fun q => ?_
  obtain ⟨a, b⟩ := q
  simp only [Equiv.prodComm_apply, Prod.swap_prod_mk]
  rw [hU a b]
  ring

/-- **(e) What does carry over to the cone.** Under item 5's conditions, the sequential sweep on
the square (the records' step along one direction in every column, then along the other in every
row, with the same rates) sends every unfolding to an unfolding; so it defines a step on the
cone's region, and that step never raises the shared information of the unfolding when the
one-line step table is nonnegative. It is not the records' half-cell step (`cone_step_creates`). -/
theorem cone_sweep_le (p q : ℕ → ℝ) {τ : ℝ}
    (hS : ∀ i i', 0 ≤ stepMat τ (nbRate (n := n) p q) i i') {v : ConeSwitch.Place n → ℝ}
    (hv : ∀ x, 0 ≤ v x) :
    ∃ v' : ConeSwitch.Place n → ℝ,
      fold v' = sweepJ τ (nbRate p q) (sweepI τ (nbRate p q) (fold v)) ∧
        sharedInfo (fold v') ≤ sharedInfo (fold v) := by
  have hsym : ∀ i j : Fin n, sweepJ τ (nbRate p q) (sweepI τ (nbRate p q) (fold v)) (i, j) =
      sweepJ τ (nbRate p q) (sweepI τ (nbRate p q) (fold v)) (j, i) := by
    intro i j
    rw [sweeps_eq_tick]
    exact tick_symm _ (fold_symm v) i j
  obtain ⟨v', hv'⟩ := fold_surj_symm _ hsym
  refine ⟨v', hv', ?_⟩
  rw [hv']
  exact sharedInfo_sweeps_le hS hS (fold_nonneg hv)

/-- A tool only. The two-cell profile `(1, 2)`. -/
def u12 : Fin 2 → ℝ := ![1, 2]

theorem netFlow_u12 :
    netFlow (nbRate (n := 2) (fun _ => 1) (fun _ => 1)) u12 0 = 1 ∧
      netFlow (nbRate (n := 2) (fun _ => 1) (fun _ => 1)) u12 1 = -1 := by
  simp only [netFlow, Fin.sum_univ_two]
  simp [nbRate, u12]
  norm_num

/-- **(e) An exact instance.** On two cells, every rate one, step size `1/10`: there is a cone
pattern `v`, positive at every place, whose unfolding has shared information zero, and after one
step of the half-cell law the unfolding has positive shared information. At this step size the
one-line step table and the square's step table both have every entry nonnegative, so the square's
step is a genuine stochastic map; it is not a product of two. -/
theorem two_cell_instance :
    ∃ v : ConeSwitch.Place 2 → ℝ, (∀ z, 0 < v z) ∧ sharedInfo (fold v) = 0 ∧
      0 < sharedInfo (fold (flowStep (1 / 10) (halfRate (fun _ => 1) (fun _ => 1)) v)) ∧
      (∀ i i', 0 ≤ stepMat (1 / 10) (nbRate (n := 2) (fun _ => 1) (fun _ => 1)) i i') ∧
      (∀ z z', 0 ≤ stepMat (1 / 10) (sqRate (n := 2) (fun _ => 1) (fun _ => 1)) z z') := by
  have hsym : ∀ i j : Fin 2, prod u12 u12 (i, j) = prod u12 u12 (j, i) := fun i j => by
    simp only [prod]; ring
  obtain ⟨v, hv⟩ := fold_surj_symm (prod u12 u12) hsym
  have hu : ∀ i, 0 < u12 i := by
    intro i; fin_cases i <;> simp [u12]
  have hfpos : ∀ z, 0 < fold v z := by
    intro z; rw [hv]; exact mul_pos (hu _) (hu _)
  have hnf := netFlow_u12
  have hX : ∀ z, 0 < flowStep (1 / 10) (rectRate (nbRate (n := 2) (fun _ => 1) (fun _ => 1))
      (nbRate (n := 2) (fun _ => 1) (fun _ => 1))) (prod u12 u12) z := by
    have key : ∀ i j : Fin 2, 0 < flowStep (1 / 10) (rectRate (nbRate (n := 2) (fun _ => 1)
        (fun _ => 1)) (nbRate (n := 2) (fun _ => 1) (fun _ => 1))) (prod u12 u12) (i, j) := by
      simp only [Fin.forall_fin_two]
      refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;>
        (rw [flowStep_prod_self_apply]
         simp only [flowStep, hnf.1, hnf.2]
         simp [u12]
         norm_num)
    rintro ⟨i, j⟩
    exact key i j
  have hstep : fold (flowStep (1 / 10) (halfRate (fun _ => 1) (fun _ => 1)) v) =
      flowStep (1 / 10) (rectRate (nbRate (n := 2) (fun _ => 1) (fun _ => 1))
        (nbRate (n := 2) (fun _ => 1) (fun _ => 1))) (prod u12 u12) := by
    rw [fold_flowStep, hv]; rfl
  have hc := cone_step_creates (n := 2) (fun _ => 1) (fun _ => 1) (τ := 1 / 10) (by norm_num) hu hv
    ⟨0, by rw [hnf.1]; norm_num⟩ (by rw [hstep]; exact hX)
  refine ⟨v, pos_of_fold_pos hfpos, hc.1, hc.2, ?_, ?_⟩
  · intro i i'
    simp only [stepMat, Fin.sum_univ_two]
    fin_cases i <;> fin_cases i' <;> simp [nbRate] <;> norm_num
  · rintro ⟨i, j⟩ ⟨i', j'⟩
    fin_cases i <;> fin_cases j <;> fin_cases i' <;> fin_cases j' <;>
      simp [stepMat, sqRate, rectRate, nbRate, Fintype.sum_prod_type, Fin.sum_univ_two] <;>
      norm_num

end Fold

end

end ObeliskV1.HiddenInformation

/-! ## Axiom report (every main theorem) -/

#print axioms ObeliskV1.HiddenInformation.relEnt_ge_sub
#print axioms ObeliskV1.HiddenInformation.relEnt_nonneg
#print axioms ObeliskV1.HiddenInformation.relEnt_nonneg_of_pos
#print axioms ObeliskV1.HiddenInformation.relEnt_eq_zero_iff
#print axioms ObeliskV1.HiddenInformation.relEnt_push_le
#print axioms ObeliskV1.HiddenInformation.pythagoras
#print axioms ObeliskV1.HiddenInformation.proj_le_same_total
#print axioms ObeliskV1.HiddenInformation.iproj_le
#print axioms ObeliskV1.HiddenInformation.maxent_outBack
#print axioms ObeliskV1.HiddenInformation.plain_not_min
#print axioms ObeliskV1.HiddenInformation.pythagorasG
#print axioms ObeliskV1.HiddenInformation.projG_le
#print axioms ObeliskV1.HiddenInformation.relEnt_outBack_eq_zero_iff
#print axioms ObeliskV1.HiddenInformation.sharedInfo_of_grand_one
#print axioms ObeliskV1.HiddenInformation.sharedInfo_nonneg
#print axioms ObeliskV1.HiddenInformation.sharedInfo_push_le
#print axioms ObeliskV1.HiddenInformation.sharedInfo_antitone
#print axioms ObeliskV1.HiddenInformation.sharedInfo_eq_zero_iff
#print axioms ObeliskV1.HiddenInformation.sharedInfo_prod
#print axioms ObeliskV1.HiddenInformation.sharedInfo_tick_le
#print axioms ObeliskV1.HiddenInformation.sharedInfo_sweeps_le
#print axioms ObeliskV1.HiddenInformation.records_step_creates
#print axioms ObeliskV1.HiddenInformation.cone_step_creates
#print axioms ObeliskV1.HiddenInformation.cone_sweep_le
#print axioms ObeliskV1.HiddenInformation.two_cell_instance
