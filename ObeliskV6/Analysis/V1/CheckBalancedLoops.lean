import ObeliskV6.Analysis.V1.RecordSharpenings

/-! **Carried into v6** from obelisk v1 (GitHub `obelisk-theory`), `theory/proofs/lean/Obelisk/CheckBalancedLoops.lean` at main `3a067ad6` (contained in obelisk-theory main `6eb1683`); Lean 4.34. Namespace `Obelisk` is renamed `ObeliskV1`; imports point here. Proofs unchanged except local fixes for Lean 4.36 and the Physlib Mathlib. Quotations of the owner inside comments are replaced by a marker; the words stay in the source repository. v1 has its own geometry; nothing here is stated on the primitives of `Obelisk/Primitives.lean`. Record labels (W-, TC-, R-, S-) are v1's. -/


/-!
ADDED candidate encoding, adopts nothing. Taken into the proof tree on 2026-11-12 by the Claude Code
session `e13cf057` (tracker #171) from the research session's file `T4_BalancedLoops.lean`
(tracker #163; pinned copy and SHA-256 in `records/runs/20261112-theorist-check-intake/input/`).
Nothing in the definitions, statements or proofs is changed. The only edits are this note and the
removal of the file's 68 `#print axioms` lines; the axiom report is `check/CheckBalancedLoopsAxioms.lean`.
This module is outside the build root: build it with `lake build ObeliskV1.CheckBalancedLoops`.

# T4: balanced laws, loops and descent (theorist check of candidate sharpenings)

Agent-written 2026-11-11 by alpha-trion for **tracker #163**, run folder
`records/runs/20261111-theorist-check/`. Candidate checks kept outside the theory tree; nothing
here is adopted, nothing here is theory text, no law of change is chosen, and nothing here is read
as activation. It states results on the record's own definitions (`Obelisk.DriftDiffusion`,
`Obelisk.DriftDiffusionConvergence`, `Obelisk.BalancedOrDriven`, `Obelisk.RecordSharpenings`, read
at branch `claude/session-e13cf057-20261111`, commit `c2a9ea2e`) and changes none of them. Every
definition added here is marked ADDED candidate encoding, adopts nothing.

Contents, by candidate of the brief:
1. Kolmogorov's criterion in general (both directions) and the change of units on places.
2. A field read at the two ends: when it balances (exactly), and the cubic example that does not.
3. Balance and the weighted one-step table; a single later lag is not enough; when the weighted
   one-step table is positive semi-definite.
4. A decreasing quantity: relative entropy (continuous time, any law; balanced identity) and one
   step (any law); the exact fall of the weighted square distance under balance.
5. The entropy production rate at a state (an ADDED encoding from another field): non-negative,
   zero exactly at balance.
6. Traffic on links bounds the transport distance from below (dual form).
7. The one-way ring of `n` places at the boundary step repeats with period exactly `n`.
-/

namespace ObeliskV1.TheoristCheck.T4

open Finset Filter Topology
open ObeliskV1.DriftDiffusion ObeliskV1.DriftDiffusion.BalancedOrDriven

noncomputable section

/-! ## 1. Loop products: Kolmogorov's criterion, and the change of units at places -/

section Loops

variable {ι : Type*}

/-- ADDED candidate encoding, adopts nothing. A tool only. The product of the rates round the walk
`p 0, …, p L` going forward. -/
def fwdProd (k : ι → ι → ℝ) (p : ℕ → ι) (L : ℕ) : ℝ := ∏ t ∈ range L, k (p t) (p (t + 1))

/-- ADDED candidate encoding, adopts nothing. A tool only. The product of the rates round the same
walk going back. -/
def bwdProd (k : ι → ι → ℝ) (p : ℕ → ι) (L : ℕ) : ℝ := ∏ t ∈ range L, k (p (t + 1)) (p t)

/-- Round a closed walk, a product of values at the places does not see the shift by one. -/
theorem prod_shift_closed {f : ι → ℝ} (hf : ∀ i, f i ≠ 0) {p : ℕ → ι} {L : ℕ} (hL : p L = p 0) :
    ∏ t ∈ range L, f (p (t + 1)) = ∏ t ∈ range L, f (p t) := by
  have h1 := Finset.prod_range_succ (fun t => f (p t)) L
  have h2 := Finset.prod_range_succ' (fun t => f (p t)) L
  rw [hL] at h1
  exact mul_right_cancel₀ (hf (p 0)) (h2.symm.trans h1)

variable [Fintype ι]

/-- **Kolmogorov's criterion, the converse, on any connected finite set of places.** With
non-negative rates, every place reachable from every other along links (`Connected`, in the
direction of flow), and the product of the rates round every closed walk equal to the product
round its reverse, the law is balanced against a positive pattern. No assumption that every link
carries a rate both ways is needed: it follows (see `kolmogorov_iff`). The proof uses the positive
settled pattern of `flowRun_tendsto_any` and the loop of positive current of
`settled_not_balanced_loop`; it needs no choice of paths. -/
theorem kolmogorov_converse [Nonempty ι] {k : ι → ι → ℝ} (hk : ∀ i j, 0 ≤ k i j)
    (hc : Connected k) (hloop : ∀ (p : ℕ → ι) (L : ℕ), p L = p 0 → fwdProd k p L = bwdProd k p L) :
    ∃ π : ι → ℝ, (∀ i, 0 < π i) ∧ Balanced k π := by
  classical
  obtain ⟨τ, hτ, hs⟩ := exists_small_step hk
  obtain ⟨v, hv, -, hvpos, -, -⟩ := flowRun_tendsto_any hτ hk hc hs
  refine ⟨v, hvpos, ?_⟩
  by_contra hnb
  obtain ⟨p, L, hL0, hLc, hcur⟩ := settled_not_balanced_loop hv hnb
  set a : ℕ → ℝ := fun t => k (p t) (p (t + 1)) * v (p t) with ha
  set b : ℕ → ℝ := fun t => k (p (t + 1)) (p t) * v (p (t + 1)) with hb
  have hab : ∀ t ∈ range L, b t < a t := fun t ht => by
    have := hcur t (Finset.mem_range.mp ht)
    simp only [current] at this
    simp only [ha, hb]; linarith
  have hb0 : ∀ t ∈ range L, 0 ≤ b t := fun t _ => mul_nonneg (hk _ _) (hvpos _).le
  have hne : (range L).Nonempty := ⟨0, Finset.mem_range.mpr hL0⟩
  have hlt : ∏ t ∈ range L, b t < ∏ t ∈ range L, a t := by
    by_cases hz : ∃ t ∈ range L, b t = 0
    · obtain ⟨t, ht, hbt⟩ := hz
      rw [Finset.prod_eq_zero ht hbt]
      exact Finset.prod_pos fun s hs => lt_of_le_of_lt (hb0 s hs) (hab s hs)
    · push Not at hz
      exact Finset.prod_lt_prod_of_nonempty₀ (fun t ht => lt_of_le_of_ne (hb0 t ht) (hz t ht).symm)
        hab hne
  have hA : ∏ t ∈ range L, a t = fwdProd k p L * ∏ t ∈ range L, v (p t) := by
    simp only [ha, fwdProd, Finset.prod_mul_distrib]
  have hB : ∏ t ∈ range L, b t = bwdProd k p L * ∏ t ∈ range L, v (p t) := by
    simp only [hb, bwdProd, Finset.prod_mul_distrib, prod_shift_closed (fun i => (hvpos i).ne') hLc]
  have hV : 0 < ∏ t ∈ range L, v (p t) := Finset.prod_pos fun t _ => hvpos _
  rw [hA, hB, hloop p L hLc] at hlt
  exact lt_irrefl _ hlt

/-- **Kolmogorov's criterion, both directions.** On a connected finite set of places with
non-negative rates: the law is balanced against some positive pattern exactly when, round every
closed walk, the product of the rates one way equals the product the other way. The forward
direction is C-050's `balanced_loop_product`. -/
theorem kolmogorov_iff [Nonempty ι] {k : ι → ι → ℝ} (hk : ∀ i j, 0 ≤ k i j) (hc : Connected k) :
    (∃ π : ι → ℝ, (∀ i, 0 < π i) ∧ Balanced k π) ↔
      ∀ (p : ℕ → ι) (L : ℕ), p L = p 0 → fwdProd k p L = bwdProd k p L := by
  constructor
  · rintro ⟨π, hπ, hb⟩ p L hL
    exact balanced_loop_product hπ hb p L hL
  · exact kolmogorov_converse hk hc

/-- The pattern is unique up to a positive factor: two positive patterns that the same connected
law balances against are proportional. -/
theorem balanced_pattern_unique [Nonempty ι] {k : ι → ι → ℝ} (hk : ∀ i j, 0 ≤ k i j)
    (hc : Connected k) {π σ : ι → ℝ} (hπ : ∀ i, 0 < π i) (hσ : ∀ i, 0 < σ i)
    (hbπ : Balanced k π) (hbσ : Balanced k σ) : ∃ a : ℝ, 0 < a ∧ ∀ i, σ i = a * π i := by
  obtain ⟨a, ha⟩ := (settled_iff_smul hk hπ hbπ hc).mp hbσ.settled
  obtain ⟨i0⟩ := ‹Nonempty ι›
  refine ⟨a, ?_, ha⟩
  have h := ha i0
  have := hσ i0
  have := hπ i0
  by_contra hle
  push Not at hle
  nlinarith

omit [Fintype ι] in
/-- Balance against a positive pattern forces a rate both ways on every link: if `k i j > 0` then
`k j i > 0`. -/
theorem balanced_two_way {k : ι → ι → ℝ} {π : ι → ℝ}
    (hπ : ∀ i, 0 < π i) (hb : Balanced k π) {i j : ι} (hij : 0 < k i j) : 0 < k j i := by
  have h := hb i j
  have h1 : 0 < k i j * π i := mul_pos hij (hπ i)
  rw [h] at h1
  exact pos_of_mul_pos_left h1 (hπ j).le

end Loops

section Units

variable {ι : Type*}

/-! ### Change of units at places -/

/-- ADDED candidate encoding, adopts nothing. A tool only. The rates re-expressed when the amount
at each place is measured in a unit `c i` (`u i = c i * ũ i`), keeping what passes along each link:
`k̂ i j = c i * k i j`, so that `k̂ i j * ũ i = k i j * u i`. -/
def unitRate (c : ι → ℝ) (k : ι → ι → ℝ) : ι → ι → ℝ := fun i j => c i * k i j

/-- **The change of units, exactly.** In the new units the gain at a place is the gain of the
re-expressed law: `netFlow k (c * ũ) = netFlow (unitRate c k) ũ`. So the law for `ũ` is
`c i * (change of ũ i) = netFlow (unitRate c k) ũ i`; it is not itself a law of the record's form
unless every `c i` is the same, because the unit sits in front of the change. -/
theorem netFlow_unit [Fintype ι] (c : ι → ℝ) (k : ι → ι → ℝ) (w : ι → ℝ) (i : ι) :
    netFlow k (fun j => c j * w j) i = netFlow (unitRate c k) w i := by
  simp only [netFlow, unitRate]
  exact Finset.sum_congr rfl fun j _ => by ring

theorem flowStep_unit [Fintype ι] (τ : ℝ) (c : ι → ℝ) (k : ι → ι → ℝ) (w : ι → ℝ) (i : ι) :
    flowStep τ k (fun j => c j * w j) i = c i * w i + τ * netFlow (unitRate c k) w i := by
  simp only [flowStep, netFlow_unit]

/-- Balance moves with the units: `k` is balanced against `π` exactly when the re-expressed law is
balanced against `π / c`. -/
theorem balanced_unit {c : ι → ℝ} (hc : ∀ i, c i ≠ 0) (k : ι → ι → ℝ) (π : ι → ℝ) :
    Balanced k π ↔ Balanced (unitRate c k) (fun i => π i / c i) := by
  unfold DriftDiffusion.Balanced unitRate
  constructor
  · intro h i j
    have hi := hc i; have hj := hc j
    field_simp
    linarith [h i j]
  · intro h i j
    have hi := hc i; have hj := hc j
    have := h i j
    field_simp at this
    linarith

/-- **Loop products do not see a change of units** (the flux-keeping re-expression): round a closed
walk both products are multiplied by the same positive number, so their equality and their ratio
are unchanged. -/
theorem loop_unit {c : ι → ℝ} (hc : ∀ i, c i ≠ 0) (k : ι → ι → ℝ) {p : ℕ → ι} {L : ℕ}
    (hL : p L = p 0) :
    fwdProd (unitRate c k) p L = (∏ t ∈ range L, c (p t)) * fwdProd k p L ∧
      bwdProd (unitRate c k) p L = (∏ t ∈ range L, c (p t)) * bwdProd k p L := by
  constructor
  · simp only [fwdProd, unitRate, Finset.prod_mul_distrib]
  · simp only [bwdProd, unitRate, Finset.prod_mul_distrib, prod_shift_closed hc hL]

theorem loop_unit_iff {c : ι → ℝ} (hc : ∀ i, c i ≠ 0) (k : ι → ι → ℝ) {p : ℕ → ι} {L : ℕ}
    (hL : p L = p 0) :
    fwdProd (unitRate c k) p L = bwdProd (unitRate c k) p L ↔ fwdProd k p L = bwdProd k p L := by
  obtain ⟨h1, h2⟩ := loop_unit hc k hL
  rw [h1, h2]
  have : (∏ t ∈ range L, c (p t)) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun t _ => hc _
  exact ⟨fun h => mul_left_cancel₀ this h, fun h => by rw [h]⟩

/-- ADDED candidate encoding, adopts nothing. A tool only. The similarity re-expression
`k̃ i j = k i j * c i / c j`: the off-diagonal entries of the generator for `ũ = u / c`. -/
def simRate (c : ι → ℝ) (k : ι → ι → ℝ) : ι → ι → ℝ := fun i j => k i j * c i / c j

/-- Under the similarity re-expression each loop product is unchanged outright. -/
theorem loop_sim {c : ι → ℝ} (hc : ∀ i, c i ≠ 0) (k : ι → ι → ℝ) {p : ℕ → ι} {L : ℕ}
    (hL : p L = p 0) :
    fwdProd (simRate c k) p L = fwdProd k p L ∧ bwdProd (simRate c k) p L = bwdProd k p L := by
  have hC : (∏ t ∈ range L, c (p t)) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun t _ => hc _
  have hs := prod_shift_closed hc hL
  constructor
  · simp only [fwdProd, simRate, div_eq_mul_inv, Finset.prod_mul_distrib, Finset.prod_inv_distrib,
      hs]
    rw [mul_assoc, mul_inv_cancel₀ hC, mul_one]
  · simp only [bwdProd, simRate, div_eq_mul_inv, Finset.prod_mul_distrib, Finset.prod_inv_distrib,
      hs]
    rw [mul_assoc, mul_inv_cancel₀ hC, mul_one]

end Units

/-! ## 2. A field read at the two ends: rates `c i j · exp (h (Φ i, Φ j) / 2)` -/

section Field

variable {ι : Type*}

/-- ADDED candidate encoding, adopts nothing. A tool only, an example family and not a candidate
law. Rates read from a field `Φ` at the two ends of a link through a function `h` of two values:
`c i j * exp (h (Φ i) (Φ j) / 2)`. With `c` symmetric and `h` antisymmetric the forward-to-backward
ratio on a link is `exp (h (Φ i) (Φ j))`. -/
def fieldRate (c : ι → ι → ℝ) (h : ℝ → ℝ → ℝ) (Φ : ι → ℝ) : ι → ι → ℝ :=
  fun i j => c i j * Real.exp (h (Φ i) (Φ j) / 2)

/-- The record's collecting law is the case `h x y = β (y − x)`. -/
theorem driftRate_eq_fieldRate (c : ι → ι → ℝ) (β : ℝ) (Φ : ι → ℝ) :
    driftRate c β Φ = fieldRate c (fun x y => β * (y - x)) Φ := rfl

/-- **(a) A difference of one function gives balance.** If `h x y = g y − g x`, the law is
balanced against `exp (g ∘ Φ)`. With `g = β · id` this is `DriftDiffusion.driftRate_balanced`
(`collectProfile`). -/
theorem field_gradient_balanced {c : ι → ι → ℝ} (hc : ∀ i j, c i j = c j i) (g : ℝ → ℝ)
    (Φ : ι → ℝ) :
    Balanced (fieldRate c (fun x y => g y - g x) Φ) (fun i => Real.exp (g (Φ i))) := by
  intro i j
  simp only [fieldRate]
  rw [hc i j, mul_assoc, mul_assoc, ← Real.exp_add, ← Real.exp_add]
  congr 2; ring

/-- **When a law of this family is balanced, exactly.** With `c` symmetric and non-negative and
`h` antisymmetric, the law is balanced against a positive pattern `π` exactly when, on every link
(`c i j ≠ 0`), `h (Φ i) (Φ j) = log π j − log π i`. So balance needs the ratio on each link to be
a difference of one function on the places; the function is `log π`, a function of the place,
which is a function of the field value only where distinct places have distinct field values. -/
theorem fieldRate_balanced_iff {c : ι → ι → ℝ} (hc : ∀ i j, c i j = c j i)
    {h : ℝ → ℝ → ℝ} (hh : ∀ x y, h y x = -h x y) (Φ : ι → ℝ) {π : ι → ℝ} (hπ : ∀ i, 0 < π i) :
    Balanced (fieldRate c h Φ) π ↔
      ∀ i j, c i j ≠ 0 → h (Φ i) (Φ j) = Real.log (π j) - Real.log (π i) := by
  constructor
  · intro hb i j hcij
    have e := hb i j
    simp only [fieldRate] at e
    rw [hc j i, hh (Φ i) (Φ j), mul_assoc, mul_assoc] at e
    have e2 := mul_left_cancel₀ hcij e
    have e3 := congrArg Real.log e2
    rw [Real.log_mul (Real.exp_pos _).ne' (hπ i).ne', Real.log_mul (Real.exp_pos _).ne' (hπ j).ne',
      Real.log_exp, Real.log_exp] at e3
    linarith
  · intro hcond i j
    simp only [fieldRate]
    by_cases hcij : c i j = 0
    · rw [hcij, ← hc i j, hcij]; ring
    · rw [hc j i, hh (Φ i) (Φ j), hcond i j hcij, mul_assoc, mul_assoc]
      congr 1
      rw [← Real.exp_log (hπ i), ← Real.exp_log (hπ j), ← Real.exp_add, ← Real.exp_add,
        Real.log_exp, Real.log_exp]
      congr 1; ring

/-- On a triangle with every link strength positive: the law is balanced against some positive
pattern exactly when the values of `h` round the loop sum to zero. -/
theorem triangle_field_iff {c : Fin 3 → Fin 3 → ℝ} (hc : ∀ i j, c i j = c j i)
    (hcpos : ∀ i j, i ≠ j → 0 < c i j) {h : ℝ → ℝ → ℝ} (hh : ∀ x y, h y x = -h x y)
    (Φ : Fin 3 → ℝ) :
    (∃ π : Fin 3 → ℝ, (∀ i, 0 < π i) ∧ Balanced (fieldRate c h Φ) π) ↔
      h (Φ 0) (Φ 1) + h (Φ 1) (Φ 2) + h (Φ 2) (Φ 0) = 0 := by
  have hpos : ∀ i j, i ≠ j → 0 < fieldRate c h Φ i j := fun i j hij =>
    mul_pos (hcpos i j hij) (Real.exp_pos _)
  rw [triangle_balanced_iff_loop hpos]
  simp only [fieldRate]
  rw [hc 1 0, hc 2 1, hc 0 2, hh (Φ 0) (Φ 1), hh (Φ 1) (Φ 2), hh (Φ 2) (Φ 0)]
  set S := h (Φ 0) (Φ 1) + h (Φ 1) (Φ 2) + h (Φ 2) (Φ 0)
  have hC : 0 < c 0 1 * c 1 2 * c 2 0 :=
    mul_pos (mul_pos (hcpos 0 1 (by decide)) (hcpos 1 2 (by decide))) (hcpos 2 0 (by decide))
  have eL : c 0 1 * Real.exp (h (Φ 0) (Φ 1) / 2) * (c 1 2 * Real.exp (h (Φ 1) (Φ 2) / 2)) *
      (c 2 0 * Real.exp (h (Φ 2) (Φ 0) / 2)) = (c 0 1 * c 1 2 * c 2 0) * Real.exp (S / 2) := by
    rw [show S / 2 = h (Φ 0) (Φ 1) / 2 + h (Φ 1) (Φ 2) / 2 + h (Φ 2) (Φ 0) / 2 by ring,
      Real.exp_add, Real.exp_add]; ring
  have eR : c 0 1 * Real.exp (-h (Φ 0) (Φ 1) / 2) * (c 1 2 * Real.exp (-h (Φ 1) (Φ 2) / 2)) *
      (c 2 0 * Real.exp (-h (Φ 2) (Φ 0) / 2)) = (c 0 1 * c 1 2 * c 2 0) * Real.exp (-S / 2) := by
    rw [show -S / 2 = -h (Φ 0) (Φ 1) / 2 + -h (Φ 1) (Φ 2) / 2 + -h (Φ 2) (Φ 0) / 2 by ring,
      Real.exp_add, Real.exp_add]; ring
  rw [eL, eR]
  constructor
  · intro e
    have := Real.exp_injective (mul_left_cancel₀ hC.ne' e)
    linarith
  · intro e
    rw [e]; norm_num

/-- ADDED candidate encoding, adopts nothing. A tool only, an example and not a candidate law. The
cubic antisymmetric function `h x y = x² y − x y²`. -/
def cubicH (x y : ℝ) : ℝ := x ^ 2 * y - x * y ^ 2

theorem cubicH_antisymm (x y : ℝ) : cubicH y x = -cubicH x y := by unfold cubicH; ring

/-- **(b) The loop sum of the cubic round a triangle** with field values `a, b, c`. -/
theorem cubicH_loop (a b c : ℝ) :
    cubicH a b + cubicH b c + cubicH c a = -((a - b) * (b - c) * (c - a)) := by
  unfold cubicH; ring

theorem cubicH_loop_012 : cubicH 0 1 + cubicH 1 2 + cubicH 2 0 = -2 := by
  norm_num [cubicH]

/-- **The cubic law on the triangle with field `(0, 1, 2)` is balanced against no positive
pattern.** All link strengths one. -/
theorem cubic_not_balanced :
    ¬ ∃ π : Fin 3 → ℝ, (∀ i, 0 < π i) ∧
      Balanced (fieldRate (fun _ _ => 1) cubicH ObeliskV1.RecordSharpenings.field3) π := by
  rw [triangle_field_iff (fun _ _ => rfl) (fun _ _ _ => one_pos) cubicH_antisymm]
  norm_num [cubicH, ObeliskV1.RecordSharpenings.field3]

/-- The same through C-050's loop products: round `0 → 1 → 2 → 0` the products are `e⁻¹` one way
and `e` the other. -/
theorem cubic_loop_products :
    fieldRate (fun _ _ => 1) cubicH ObeliskV1.RecordSharpenings.field3 0 1 *
        fieldRate (fun _ _ => 1) cubicH ObeliskV1.RecordSharpenings.field3 1 2 *
        fieldRate (fun _ _ => 1) cubicH ObeliskV1.RecordSharpenings.field3 2 0 = Real.exp (-1) ∧
      fieldRate (fun _ _ => 1) cubicH ObeliskV1.RecordSharpenings.field3 1 0 *
        fieldRate (fun _ _ => 1) cubicH ObeliskV1.RecordSharpenings.field3 2 1 *
        fieldRate (fun _ _ => 1) cubicH ObeliskV1.RecordSharpenings.field3 0 2 = Real.exp 1 := by
  norm_num [fieldRate, cubicH, ObeliskV1.RecordSharpenings.field3]

/-- For the cubic, on any triangle with positive link strengths: balanced against some positive
pattern exactly when two of the three field values coincide. -/
theorem cubic_triangle_iff {c : Fin 3 → Fin 3 → ℝ} (hc : ∀ i j, c i j = c j i)
    (hcpos : ∀ i j, i ≠ j → 0 < c i j) (Φ : Fin 3 → ℝ) :
    (∃ π : Fin 3 → ℝ, (∀ i, 0 < π i) ∧ Balanced (fieldRate c cubicH Φ) π) ↔
      (Φ 0 = Φ 1 ∨ Φ 1 = Φ 2 ∨ Φ 2 = Φ 0) := by
  rw [triangle_field_iff hc hcpos cubicH_antisymm, cubicH_loop]
  constructor
  · intro e
    have : (Φ 0 - Φ 1) * (Φ 1 - Φ 2) * (Φ 2 - Φ 0) = 0 := by linarith
    rcases mul_eq_zero.mp this with h | h
    · rcases mul_eq_zero.mp h with h | h
      · exact Or.inl (sub_eq_zero.mp h)
      · exact Or.inr (Or.inl (sub_eq_zero.mp h))
    · exact Or.inr (Or.inr (sub_eq_zero.mp h))
  · rintro (h | h | h) <;> rw [h] <;> ring

/-- **Rates through the difference alone: the exact condition on a triangle.** Places with field
values `0, a, a + b`, rate `G (Φ j − Φ i)` with `G` positive. The law is balanced against a
positive pattern exactly when `G a · G b · G (−(a+b)) = G (−a) · G (−b) · G (a+b)`, that is, with
`R d = G d / G (−d)`, exactly when `R a · R b = R (a + b)`. The ratio condition
`G d = G (−d) e^{β d}` (C-051's `diffRate_balanced`) makes `R` exponential and so satisfies it
for all `a`, `b`; the lead's rate `1 + max d 0` gives `4 ≠ 3` at `a = b = 1` (C-051's
`diffRate1_balanced_eq_zero`). -/
theorem triangle_diff_iff {G : ℝ → ℝ} (hG : ∀ d, 0 < G d) (a b : ℝ) :
    (∃ π : Fin 3 → ℝ, (∀ i, 0 < π i) ∧
      Balanced (fun i j => G ((![0, a, a + b] : Fin 3 → ℝ) j - (![0, a, a + b] : Fin 3 → ℝ) i)) π) ↔
      G a * G b * G (-(a + b)) = G (-a) * G (-b) * G (a + b) := by
  rw [triangle_balanced_iff_loop (fun i j _ => hG _)]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons]
  have e1 : a - 0 = a := by ring
  have e2 : a + b - a = b := by ring
  have e3 : (0 : ℝ) - (a + b) = -(a + b) := by ring
  have e4 : (0 : ℝ) - a = -a := by ring
  have e5 : a - (a + b) = -b := by ring
  have e6 : a + b - 0 = a + b := by ring
  rw [e1, e2, e3, e4, e5, e6]

theorem lead_counterexample_triangle :
    (2 : ℝ) * 2 * 1 = 4 ∧ (1 : ℝ) * 1 * 3 = 3 ∧
      (1 + max (1 : ℝ) 0) * (1 + max (1 : ℝ) 0) * (1 + max (-(1 + 1) : ℝ) 0) ≠
        (1 + max (-1 : ℝ) 0) * (1 + max (-1 : ℝ) 0) * (1 + max ((1 : ℝ) + 1) 0) := by
  norm_num

end Field

/-! ## 3. Balance and the weighted one-step table -/

section Table

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

open ObeliskV1.RecordSharpenings

/-- The two index conventions: C-051's `stepTable τ k i j` (what one step puts at `i` from each
unit at `j`; it acts on amounts, `u' = P u`, columns summing to one) is the transpose of
`stepWeight τ k` (rows summing to one; it acts on ratios to a pattern). -/
theorem stepTable_eq_stepWeight (τ : ℝ) (k : ι → ι → ℝ) (i j : ι) :
    stepTable τ k i j = stepWeight τ k j i := by
  unfold stepTable stepWeight
  by_cases hij : i = j
  · subst hij; ring
  · simp [hij, Ne.symm hij]

/-- **Balance as symmetry, in the row convention.** For any step `τ ≠ 0`: balanced against `π`
exactly when `π i · W i j` is symmetric, `W = stepWeight τ k`. (C-051's
`balanced_iff_table_symm` is the same statement in the column convention, `P i j · π j`.) -/
theorem balanced_iff_weight_symm {τ : ℝ} (hτ : τ ≠ 0) (k : ι → ι → ℝ) (π : ι → ℝ) :
    Balanced k π ↔ ∀ i j, π i * stepWeight τ k i j = π j * stepWeight τ k j i := by
  rw [balanced_iff_table_symm hτ k π]
  constructor
  · intro h i j
    have := h j i
    rw [stepTable_eq_stepWeight, stepTable_eq_stepWeight] at this
    linarith
  · intro h i j
    have := h j i
    rw [stepTable_eq_stepWeight, stepTable_eq_stepWeight]
    linarith

/-- ADDED candidate encoding, adopts nothing. A tool only. Two places, rate `1` from the first to
the second and `2` back. -/
def twoRate : Fin 2 → Fin 2 → ℝ := ![![0, 1], ![2, 0]]

theorem two_balanced : Balanced twoRate ![2/3, 1/3] := by
  intro i j; fin_cases i <;> fin_cases j <;> norm_num [twoRate]

/-- **The convention matters.** Weighting the column-convention table on the wrong side,
`π i · P i j`, does not give a symmetric table for this balanced law at any step `τ ≠ 0`. -/
theorem two_wrong_side {τ : ℝ} (hτ : τ ≠ 0) :
    ¬ ∀ i j, (![2/3, 1/3] : Fin 2 → ℝ) i * stepTable τ twoRate i j =
      (![2/3, 1/3] : Fin 2 → ℝ) j * stepTable τ twoRate j i := by
  intro h
  have := h 0 1
  simp [stepTable, twoRate] at this
  apply hτ
  linarith

/-- ADDED candidate encoding, adopts nothing. A tool only. The `n`-step table: entry `(i, j)` is
what `n` steps put at `i` from one unit at `j`. -/
def lagTable (τ : ℝ) (k : ι → ι → ℝ) (n : ℕ) (i j : ι) : ℝ :=
  flowRun τ k (fun l => if l = j then 1 else 0) n i

/-- The one-way loop of three places at the step `1/2`, strictly inside the step condition: three
steps send `2/8` of each unit back to where it started and `3/8` to each other place. -/
theorem oneway_half_three (u : Fin 3 → ℝ) :
    flowRun (1/2) onewayRate u 3 = fun i => (2 * u i + 3 * (total u - u i)) / 8 := by
  funext i
  fin_cases i <;>
    simp [flowRun, flowStep, netFlow, Fin.sum_univ_three, onewayRate, total] <;> ring

theorem oneway_half_step_condition : ∀ i, (1/2 : ℝ) * ∑ j, onewayRate i j < 1 := by
  intro i; fin_cases i <;> norm_num [Fin.sum_univ_three, onewayRate]

/-- **Symmetry at one later lag does not give balance.** For the one-way loop of three at step
`1/2` the three-step table is symmetric (weighted by the even pattern, which is settled), while the
law is balanced against no positive pattern and its one-step table, so weighted, is not symmetric. -/
theorem lag_symm_not_balanced :
    (∀ i j : Fin 3, lagTable (1/2) onewayRate 3 i j = lagTable (1/2) onewayRate 3 j i) ∧
      Settled onewayRate (fun _ => 1) ∧
      (¬ ∃ π : Fin 3 → ℝ, (∀ i, 0 < π i) ∧ Balanced onewayRate π) ∧
      ¬ (∀ i j : Fin 3, stepTable (1/2) onewayRate i j = stepTable (1/2) onewayRate j i) := by
  refine ⟨fun i j => ?_, ?_, ?_, ?_⟩
  · simp only [lagTable, oneway_half_three, total]
    fin_cases i <;> fin_cases j <;> norm_num [Fin.sum_univ_three]
  · intro i; fin_cases i <;> simp [netFlow, Fin.sum_univ_three, onewayRate]
  · rintro ⟨π, hπ, hb⟩
    have := oneway_balanced_eq_zero hb
    have h0 := hπ 0
    rw [this] at h0
    simp at h0
  · intro h
    have := h 1 0
    norm_num [stepTable, onewayRate, Fin.sum_univ_three] at this

/-- The reviewer's form at the boundary step: three steps are the identity. -/
theorem oneway_boundary_three (i j : Fin 3) :
    lagTable 1 onewayRate 3 i j = if i = j then 1 else 0 := by
  simp only [lagTable, (oneway_period_three _).1]

/-- **Each place keeping at least half makes the weighted one-step table positive
semi-definite.** Under balance against a positive `π`, with non-negative rates and
`τ · ∑ j, k i j ≤ 1/2` (so `1 − τ ∑ j k i j ≥ 1/2`: each place keeps at least half of what it
holds), the quadratic form of the symmetric table `π i · W i j` is never negative. The exact
identity behind it: the form equals
`∑ i, π i (1 − 2 τ ∑ j k i j) x i² + (τ/2) ∑ i j, π i k i j (x i + x j)²`. -/
theorem weight_quad_identity {τ : ℝ} {k : ι → ι → ℝ} {π : ι → ℝ} (hb : Balanced k π)
    (x : ι → ℝ) :
    ∑ i, ∑ j, x i * (π i * stepWeight τ k i j) * x j =
      ∑ i, π i * (1 - 2 * τ * ∑ j, k i j) * x i ^ 2 +
        τ / 2 * ∑ i, ∑ j, π i * k i j * (x i + x j) ^ 2 := by
  -- the swapped sum of `w i j x j²` equals that of `w i j x i²`, by balance
  have hswap : ∑ i, ∑ j, π i * k i j * x j ^ 2 = ∑ i, ∑ j, π i * k i j * x i ^ 2 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [mul_comm (π j) (k j i), ← hb i j]; ring
  have hL : ∑ i, ∑ j, x i * (π i * stepWeight τ k i j) * x j =
      τ * ∑ i, ∑ j, π i * k i j * (x i * x j) + ∑ i, π i * (1 - τ * ∑ j, k i j) * x i ^ 2 := by
    simp only [stepWeight, mul_add, add_mul, Finset.sum_add_distrib, mul_ite, ite_mul, mul_zero,
      zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true, Finset.mul_sum]
    congr 1
    · exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    · exact Finset.sum_congr rfl fun i _ => by ring
  have hR : τ / 2 * ∑ i, ∑ j, π i * k i j * (x i + x j) ^ 2 =
      τ / 2 * (∑ i, ∑ j, π i * k i j * x i ^ 2 + 2 * ∑ i, ∑ j, π i * k i j * (x i * x j)
        + ∑ i, ∑ j, π i * k i j * x j ^ 2) := by
    congr 1
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  have hrow : ∑ i, ∑ j, π i * k i j * x i ^ 2 = ∑ i, π i * (∑ j, k i j) * x i ^ 2 := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum, Finset.sum_mul]
  rw [hL, hR, hswap, hrow]
  have : ∑ i, π i * (1 - 2 * τ * ∑ j, k i j) * x i ^ 2 =
      ∑ i, π i * (1 - τ * ∑ j, k i j) * x i ^ 2 - τ * ∑ i, π i * (∑ j, k i j) * x i ^ 2 := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [this]; ring

theorem weight_psd {τ : ℝ} {k : ι → ι → ℝ} {π : ι → ℝ} (hτ : 0 ≤ τ) (hk : ∀ i j, 0 ≤ k i j)
    (hπ : ∀ i, 0 < π i) (hb : Balanced k π) (hhalf : ∀ i, τ * ∑ j, k i j ≤ 1/2) (x : ι → ℝ) :
    0 ≤ ∑ i, ∑ j, x i * (π i * stepWeight τ k i j) * x j := by
  rw [weight_quad_identity hb x]
  refine add_nonneg (Finset.sum_nonneg fun i _ => ?_) (mul_nonneg (by linarith) ?_)
  · have := hhalf i
    exact mul_nonneg (mul_nonneg (hπ i).le (by linarith)) (sq_nonneg _)
  · exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
      mul_nonneg (mul_nonneg (hπ i).le (hk i j)) (sq_nonneg _)

/-- The ring of four places, all rates one, even pattern: the form at the alternating pattern
`(1, −1, 1, −1)` is `4 (1 − 4 τ)`. -/
theorem ring_quad_alt (τ : ℝ) :
    ∑ i, ∑ j, (![1, -1, 1, -1] : Fin 4 → ℝ) i * ((1 : ℝ) * stepWeight τ ringRate i j) *
      (![1, -1, 1, -1] : Fin 4 → ℝ) j = 4 * (1 - 4 * τ) := by
  simp [Fin.sum_univ_four, stepWeight, ringRate]
  ring

/-- **The ring of four: positive semi-definite exactly when `τ ≤ 1/4`**, that is, exactly when each
place keeps at least half of what it holds. At the step `0.49` of C-050 item 8 (inside the step
condition) it fails: the form at the alternating pattern is `4 · (1 − 1.96) < 0`, the factor
`−0.96 = −24/25` of `ring_alternating`. -/
theorem ring_psd_iff {τ : ℝ} (hτ : 0 ≤ τ) :
    (∀ x : Fin 4 → ℝ, 0 ≤ ∑ i, ∑ j, x i * ((1 : ℝ) * stepWeight τ ringRate i j) * x j) ↔
      τ ≤ 1/4 := by
  constructor
  · intro h
    have := h ![1, -1, 1, -1]
    rw [ring_quad_alt] at this
    linarith
  · intro hτ4 x
    refine weight_psd (π := fun _ => 1) hτ ring_nonneg (fun _ => one_pos) ring_balanced
      (fun i => ?_) x
    fin_cases i <;> norm_num [Fin.sum_univ_four, ringRate] <;> linarith

theorem ring_not_psd_049 :
    ∑ i, ∑ j, (![1, -1, 1, -1] : Fin 4 → ℝ) i * ((1 : ℝ) * stepWeight (49/100) ringRate i j) *
      (![1, -1, 1, -1] : Fin 4 → ℝ) j < 0 := by
  rw [ring_quad_alt]; norm_num

end Table

/-! ## 4. A decreasing quantity: relative entropy, and the weighted square distance -/

/-- `(a − b)(log a − log b) ≥ 0` for positive `a`, `b`. -/
theorem sub_mul_log_sub_nonneg {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    0 ≤ (a - b) * (Real.log a - Real.log b) := by
  rcases le_total a b with h | h
  · have := Real.log_le_log ha h
    exact mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)
  · have := Real.log_le_log hb h
    exact mul_nonneg (by linarith) (by linarith)

/-- It is zero only when `a = b`. -/
theorem eq_of_sub_mul_log_sub_eq_zero {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (h : (a - b) * (Real.log a - Real.log b) = 0) : a = b := by
  rcases mul_eq_zero.mp h with h | h
  · linarith
  · by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · have := Real.log_lt_log ha hlt; linarith
    · have := Real.log_lt_log hb hlt; linarith

/-- `a (log a − log c) ≥ a − c` for `a, c > 0` (the inequality behind the log-sum inequality). -/
theorem mul_log_sub_ge {a c : ℝ} (ha : 0 < a) (hc : 0 < c) :
    a - c ≤ a * (Real.log a - Real.log c) := by
  have h := Real.log_le_sub_one_of_pos (div_pos hc ha)
  rw [Real.log_div hc.ne' ha.ne'] at h
  have h2 : a * (Real.log c - Real.log a) ≤ a * (c / a - 1) := mul_le_mul_of_nonneg_left h ha.le
  have h3 : a * (c / a - 1) = c - a := by field_simp
  linarith

section Entropy

variable {ι : Type*} [Fintype ι]

/-- ADDED candidate encoding, adopts nothing. A tool only, from information theory; not an
energy, a cost or anything of Will's. The relative entropy of the amounts `u` against a pattern
`v`, `∑ i, u i (log u i − log v i)`, which is `∑ u i log (u i / v i)` for positive amounts. It is
not a distance, and it is non-negative only when `u` and `v` have the same total. -/
def relEnt (v u : ι → ℝ) : ℝ := ∑ i, u i * (Real.log (u i) - Real.log (v i))

/-- **Under balance, the pairing of the gain with any function of the places is symmetric**:
`∑ i, netFlow k u i · ℓ i = −½ ∑ i j, k i j π i (x i − x j)(ℓ i − ℓ j)`, `x = u / π`. -/
theorem netFlow_pair_balanced {k : ι → ι → ℝ} {π : ι → ℝ} (hπ : ∀ i, 0 < π i)
    (hb : Balanced k π) (u ℓ : ι → ℝ) :
    ∑ i, netFlow k u i * ℓ i =
      -(1/2) * ∑ i, ∑ j, k i j * π i * (u i / π i - u j / π j) * (ℓ i - ℓ j) := by
  set x : ι → ℝ := fun i => u i / π i with hx
  have h1 : ∑ i, netFlow k u i * ℓ i = ∑ i, ∑ j, k i j * π i * (x j - x i) * ℓ i := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [netFlow_eq_ratio hπ hb, Finset.sum_mul]
  have h2 : ∑ i, ∑ j, k i j * π i * (x j - x i) * ℓ i =
      ∑ i, ∑ j, k i j * π i * (x i - x j) * ℓ j := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [hb j i]
  have h3 : ∑ i, ∑ j, k i j * π i * (x i - x j) * (ℓ i - ℓ j) =
      -(∑ i, ∑ j, k i j * π i * (x j - x i) * ℓ i) - ∑ i, ∑ j, k i j * π i * (x i - x j) * ℓ j := by
    rw [← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [h1]
  linarith

/-- **The derivative of the relative entropy along any path of positive amounts.** -/
theorem hasDerivAt_relEnt (v : ι → ℝ) {u : ℝ → ι → ℝ} {u' : ι → ℝ} {t : ℝ}
    (hu : ∀ i, HasDerivAt (fun s => u s i) (u' i) t) (hpos : ∀ i, 0 < u t i) :
    HasDerivAt (fun s => relEnt v (u s))
      (∑ i, u' i * (Real.log (u t i) - Real.log (v i)) + ∑ i, u' i) t := by
  have hterm : ∀ i ∈ (Finset.univ : Finset ι),
      HasDerivAt (fun s => u s i * (Real.log (u s i) - Real.log (v i)))
        (u' i * (Real.log (u t i) - Real.log (v i)) + u t i * (u' i / u t i)) t := by
    intro i _
    exact (hu i).mul (((hu i).log (hpos i).ne').sub_const _)
  have h := HasDerivAt.fun_sum hterm
  unfold relEnt
  refine h.congr_deriv ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have := (hpos i).ne'
  field_simp

/-- **Continuous time, any law of the kind (balanced or driven).** With non-negative rates and a
positive settled pattern `v`, the relative entropy of positive amounts against `v` has
non-positive rate of change under `du/dt = netFlow k u`:
`∑ i, netFlow k u i · (log u i − log v i) ≤ 0`. No balance is used. -/
theorem netFlow_log_nonpos {k : ι → ι → ℝ} (hk : ∀ i j, 0 ≤ k i j) {v : ι → ℝ}
    (hv : Settled k v) (hvpos : ∀ i, 0 < v i) {u : ι → ℝ} (hu : ∀ i, 0 < u i) :
    ∑ i, netFlow k u i * (Real.log (u i) - Real.log (v i)) ≤ 0 := by
  set ℓ : ι → ℝ := fun i => Real.log (u i) - Real.log (v i) with hℓ
  set x : ι → ℝ := fun i => u i / v i with hx
  have hxpos : ∀ i, 0 < x i := fun i => div_pos (hu i) (hvpos i)
  have hℓx : ∀ i, ℓ i = Real.log (x i) := fun i => by
    simp only [hℓ, hx, Real.log_div (hu i).ne' (hvpos i).ne']
  -- rewrite the pairing as a double sum of `k j i u j (ℓ i − ℓ j)`
  have e1 : ∑ i, netFlow k u i * ℓ i = ∑ i, ∑ j, k j i * u j * (ℓ i - ℓ j) := by
    have a1 : ∑ i, netFlow k u i * ℓ i =
        ∑ i, ∑ j, k j i * u j * ℓ i - ∑ i, ∑ j, k i j * u i * ℓ i := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [netFlow, Finset.sum_mul, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun j _ => by ring
    have a2 : ∑ i, ∑ j, k i j * u i * ℓ i = ∑ i, ∑ j, k j i * u j * ℓ j := Finset.sum_comm
    rw [a1, a2, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ => by ring
  -- each term is at most `k j i v j x i − k j i u j`
  have hterm : ∀ i j, k j i * u j * (ℓ i - ℓ j) ≤ k j i * v j * x i - k j i * u j := by
    intro i j
    have hl : ℓ i - ℓ j ≤ x i / x j - 1 := by
      rw [hℓx, hℓx, ← Real.log_div (hxpos i).ne' (hxpos j).ne']
      exact Real.log_le_sub_one_of_pos (div_pos (hxpos i) (hxpos j))
    have hm : k j i * u j * (ℓ i - ℓ j) ≤ k j i * u j * (x i / x j - 1) :=
      mul_le_mul_of_nonneg_left hl (mul_nonneg (hk j i) (hu j).le)
    have he : k j i * u j * (x i / x j - 1) = k j i * v j * x i - k j i * u j := by
      have := (hu j).ne'; have := (hvpos j).ne'
      simp only [hx]; field_simp
    linarith
  have hsum := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) =>
    Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) => hterm i j
  -- the bound sums to zero, by the settled condition
  have hT1 : ∑ i, ∑ j, (k j i * v j * x i - k j i * u j) =
      ∑ i, x i * ∑ j, k j i * v j - ∑ i, ∑ j, k j i * u j := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ => by ring
  have hset : ∀ i, ∑ j, k j i * v j = v i * ∑ j, k i j := fun i => by
    have := hv i
    simp only [netFlow, Finset.sum_sub_distrib] at this
    rw [Finset.mul_sum]
    have e : ∑ j, k i j * v i = ∑ j, v i * k i j := Finset.sum_congr rfl fun j _ => by ring
    linarith
  have hA : ∑ i, x i * ∑ j, k j i * v j = ∑ i, u i * ∑ j, k i j := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hset i]
    have := (hvpos i).ne'
    simp only [hx]; field_simp
  have hB : ∑ i, ∑ j, k j i * u j = ∑ i, u i * ∑ j, k i j := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [e1]
  rw [hT1, hA, hB, sub_self] at hsum
  exact hsum

/-- **Continuous time, the relative entropy never rises along a positive solution**, for any law of
the kind with a positive settled pattern (balanced or driven). The solution is assumed: a path of
positive amounts with `d u i / dt = netFlow k (u t) i` for `t ≥ 0`. -/
theorem relEnt_antitoneOn {k : ι → ι → ℝ} (hk : ∀ i j, 0 ≤ k i j) {v : ι → ℝ}
    (hv : Settled k v) (hvpos : ∀ i, 0 < v i) {u : ℝ → ι → ℝ}
    (hsol : ∀ t, 0 ≤ t → ∀ i, HasDerivAt (fun s => u s i) (netFlow k (u t) i) t)
    (hpos : ∀ t, 0 ≤ t → ∀ i, 0 < u t i) :
    AntitoneOn (fun t => relEnt v (u t)) (Set.Ici 0) := by
  have hd : ∀ t, 0 ≤ t → HasDerivAt (fun s => relEnt v (u s))
      (∑ i, netFlow k (u t) i * (Real.log (u t i) - Real.log (v i))) t := fun t ht => by
    have h := hasDerivAt_relEnt v (hsol t ht) (hpos t ht)
    rw [sum_netFlow, add_zero] at h
    exact h
  refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici 0)
    (f' := fun t => ∑ i, netFlow k (u t) i * (Real.log (u t i) - Real.log (v i))) ?_ ?_ ?_
  · exact fun t ht => (hd t ht).continuousAt.continuousWithinAt
  · intro t ht
    rw [interior_Ici] at ht ⊢
    exact (hd t (le_of_lt ht)).hasDerivWithinAt
  · intro t ht
    rw [interior_Ici] at ht
    exact netFlow_log_nonpos hk hv hvpos (hpos t (le_of_lt ht))

/-- **Under balance, the rate of change in closed form**:
`−½ ∑ i j, k i j π i (x i − x j)(log x i − log x j)` with `x = u / π`, each term non-negative. -/
theorem relEnt_deriv_balanced {k : ι → ι → ℝ} {π : ι → ℝ} (hπ : ∀ i, 0 < π i)
    (hb : Balanced k π) {u : ℝ → ι → ℝ} {t : ℝ}
    (hsol : ∀ i, HasDerivAt (fun s => u s i) (netFlow k (u t) i) t) (hpos : ∀ i, 0 < u t i) :
    HasDerivAt (fun s => relEnt π (u s))
      (-(1/2) * ∑ i, ∑ j, k i j * π i * (u t i / π i - u t j / π j) *
        (Real.log (u t i / π i) - Real.log (u t j / π j))) t := by
  have h := hasDerivAt_relEnt π hsol hpos
  rw [sum_netFlow, add_zero, netFlow_pair_balanced hπ hb] at h
  refine h.congr_deriv ?_
  congr 1
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [Real.log_div (hpos i).ne' (hπ i).ne', Real.log_div (hpos j).ne' (hπ j).ne']

theorem balanced_dissipation_nonneg {k : ι → ι → ℝ} (hk : ∀ i j, 0 ≤ k i j) {π : ι → ℝ}
    (hπ : ∀ i, 0 < π i) {u : ι → ℝ} (hu : ∀ i, 0 < u i) :
    0 ≤ ∑ i, ∑ j, k i j * π i * (u i / π i - u j / π j) *
        (Real.log (u i / π i) - Real.log (u j / π j)) :=
  Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => by
    rw [mul_assoc]
    exact mul_nonneg (mul_nonneg (hk i j) (hπ i).le)
      (sub_mul_log_sub_nonneg (div_pos (hu i) (hπ i)) (div_pos (hu j) (hπ j)))

/-! ### One step: relative entropy contracts under any stochastic step, balanced or not -/

/-- A stochastic map keeps amounts positive when the image of a positive pattern is positive. -/
theorem stoch_pos {P : ι → ι → ℝ} (hP : ∀ j i, 0 ≤ P j i) {u v : ι → ℝ} (hu : ∀ j, 0 < u j)
    (hPv : ∀ i, 0 < ∑ j, P j i * v j) (i : ι) : 0 < ∑ j, P j i * u j := by
  by_contra hle
  push Not at hle
  have hz : ∀ j ∈ Finset.univ, P j i * u j = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun j _ => mul_nonneg (hP j i) (hu j).le).mp
      (le_antisymm hle (Finset.sum_nonneg fun j _ => mul_nonneg (hP j i) (hu j).le))
  have hP0 : ∀ j, P j i = 0 := fun j => by
    rcases mul_eq_zero.mp (hz j (Finset.mem_univ j)) with h | h
    · exact h
    · exact absurd h (hu j).ne'
  have := hPv i
  simp [hP0] at this

/-- **The relative entropy contracts under any stochastic map (data processing).** `P j i ≥ 0` is
the share of what is at `j` that goes to `i`, each `j` sending out all it holds
(`∑ i, P j i = 1`). For positive `u`, `v` with `P v` positive:
`relEnt (P v) (P u) ≤ relEnt v u`. Proof by the log-sum inequality, from `mul_log_sub_ge`. -/
theorem relEnt_stoch_le {P : ι → ι → ℝ} (hP : ∀ j i, 0 ≤ P j i) (hrow : ∀ j, ∑ i, P j i = 1)
    {u v : ι → ℝ} (hu : ∀ j, 0 < u j) (hv : ∀ j, 0 < v j) (hPv : ∀ i, 0 < ∑ j, P j i * v j) :
    relEnt (fun i => ∑ j, P j i * v j) (fun i => ∑ j, P j i * u j) ≤ relEnt v u := by
  set U : ι → ℝ := fun i => ∑ j, P j i * u j with hU
  set V : ι → ℝ := fun i => ∑ j, P j i * v j with hV
  have hUpos : ∀ i, 0 < U i := stoch_pos hP hu hPv
  have hVpos : ∀ i, 0 < V i := hPv
  set ℓ : ι → ℝ := fun j => Real.log (u j) - Real.log (v j) with hℓ
  have hi : ∀ i, U i * (Real.log (U i) - Real.log (V i)) ≤ ∑ j, P j i * (u j * ℓ j) := by
    intro i
    set L := Real.log (U i) - Real.log (V i) with hL
    set ρ := U i / V i with hρ
    have hρpos : 0 < ρ := div_pos (hUpos i) (hVpos i)
    have key : ∀ j, u j * L + u j - ρ * v j ≤ u j * ℓ j := fun j => by
      have hc : 0 < ρ * v j := mul_pos hρpos (hv j)
      have h := mul_log_sub_ge (hu j) hc
      have hlog : Real.log (ρ * v j) = L + Real.log (v j) := by
        rw [Real.log_mul hρpos.ne' (hv j).ne', hρ, Real.log_div (hUpos i).ne' (hVpos i).ne']
      rw [hlog] at h
      simp only [hℓ]
      linarith
    have hs := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) =>
      mul_le_mul_of_nonneg_left (key j) (hP j i)
    have e : ∑ j, P j i * (u j * L + u j - ρ * v j) = U i * L + U i - ρ * V i := by
      simp only [hU, hV, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib,
        ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun j _ => by ring
    have e2 : ρ * V i = U i := by simp only [hρ]; field_simp [(hVpos i).ne']
    rw [e, e2] at hs
    linarith
  have htot := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => hi i
  have hswap : ∑ i, ∑ j, P j i * (u j * ℓ j) = relEnt v u := by
    rw [Finset.sum_comm]
    simp only [relEnt]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Finset.sum_mul, hrow j, one_mul]
  rw [hswap] at htot
  exact htot

/-- **One step of any law of the kind, balanced or driven**, with non-negative rates and the step
at or inside the boundary (`τ ∑ j k i j ≤ 1`): the relative entropy of positive amounts against a
positive settled pattern does not rise. -/
theorem relEnt_flowStep_le [DecidableEq ι] {τ : ℝ} {k : ι → ι → ℝ} (hτ : 0 ≤ τ)
    (hk : ∀ i j, 0 ≤ k i j) (hsmall : ∀ i, τ * ∑ j, k i j ≤ 1) {v : ι → ℝ} (hv : Settled k v)
    (hvpos : ∀ i, 0 < v i) {u : ι → ℝ} (hu : ∀ i, 0 < u i) :
    relEnt v (flowStep τ k u) ≤ relEnt v u := by
  have hU : (fun i => ∑ j, stepWeight τ k j i * u j) = flowStep τ k u :=
    funext fun i => (flowStep_eq_weights τ k u i).symm
  have hV : (fun i => ∑ j, stepWeight τ k j i * v j) = v := funext fun i => by
    rw [← flowStep_eq_weights]; simp [flowStep, hv i]
  have h := relEnt_stoch_le (P := stepWeight τ k) (stepWeight_nonneg hτ hk hsmall)
    (stepWeight_sum τ k) hu hvpos (fun i => by rw [congrFun hV i]; exact hvpos i)
  rw [hU, hV] at h
  exact h

theorem flowStep_pos [DecidableEq ι] {τ : ℝ} {k : ι → ι → ℝ} (hτ : 0 ≤ τ)
    (hk : ∀ i j, 0 ≤ k i j) (hsmall : ∀ i, τ * ∑ j, k i j ≤ 1) {v : ι → ℝ} (hv : Settled k v)
    (hvpos : ∀ i, 0 < v i) {u : ι → ℝ} (hu : ∀ i, 0 < u i) (i : ι) : 0 < flowStep τ k u i := by
  rw [flowStep_eq_weights]
  refine stoch_pos (stepWeight_nonneg hτ hk hsmall) hu (v := v) (fun i => ?_) i
  rw [← flowStep_eq_weights]; simpa [flowStep, hv i] using hvpos i

/-- Along a whole run the relative entropy never rises. -/
theorem relEnt_flowRun_antitone [DecidableEq ι] {τ : ℝ} {k : ι → ι → ℝ} (hτ : 0 ≤ τ)
    (hk : ∀ i j, 0 ≤ k i j) (hsmall : ∀ i, τ * ∑ j, k i j ≤ 1) {v : ι → ℝ} (hv : Settled k v)
    (hvpos : ∀ i, 0 < v i) {u : ι → ℝ} (hu : ∀ i, 0 < u i) :
    Antitone (fun n => relEnt v (flowRun τ k u n)) := by
  have hpos : ∀ n i, 0 < flowRun τ k u n i := by
    intro n
    induction n with
    | zero => exact hu
    | succ n ih => exact flowStep_pos hτ hk hsmall hv hvpos ih
  exact antitone_nat_of_succ_le fun n => relEnt_flowStep_le hτ hk hsmall hv hvpos (hpos n)

/-! ### The weighted square distance under balance: the exact fall per step -/

/-- **The exact fall of `∑ (u i − π i)² / π i` in one step, under balance against a positive `π`**:
it is `∑ i, π i ∑ j, W i j (u j / π j − u' i / π i)²`, `u' = flowStep τ k u`, `W = stepWeight`.
No step condition is needed for the identity. -/
theorem weightedSq_dist_fall [DecidableEq ι] {τ : ℝ} {k : ι → ι → ℝ} {π : ι → ℝ}
    (hπ : ∀ i, 0 < π i) (hb : Balanced k π) (u : ι → ℝ) :
    weightedSq π (fun i => u i - π i) - weightedSq π (fun i => flowStep τ k u i - π i) =
      ∑ i, π i * ∑ j, stepWeight τ k i j * (u j / π j - flowStep τ k u i / π i) ^ 2 := by
  have e := weightedSq_sub_flowStep (τ := τ) hπ hb (fun j => u j - π j)
  rw [flowStep_sub_settled τ k hb.settled u] at e
  rw [e]
  refine Finset.sum_congr rfl fun i _ => ?_
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  have hi := (hπ i).ne'; have hj := (hπ j).ne'
  congr 1
  field_simp
  ring

/-- With non-negative rates and the step at or inside the boundary, the fall is never negative. -/
theorem weightedSq_dist_le [DecidableEq ι] {τ : ℝ} {k : ι → ι → ℝ} {π : ι → ℝ} (hτ : 0 ≤ τ)
    (hk : ∀ i j, 0 ≤ k i j) (hπ : ∀ i, 0 < π i) (hb : Balanced k π)
    (hsmall : ∀ i, τ * ∑ j, k i j ≤ 1) (u : ι → ℝ) :
    weightedSq π (fun i => flowStep τ k u i - π i) ≤ weightedSq π (fun i => u i - π i) := by
  have h := weightedSq_dist_fall (τ := τ) hπ hb u
  have h0 : 0 ≤ ∑ i, π i * ∑ j, stepWeight τ k i j * (u j / π j - flowStep τ k u i / π i) ^ 2 :=
    Finset.sum_nonneg fun i _ => mul_nonneg (hπ i).le (Finset.sum_nonneg fun j _ =>
      mul_nonneg (stepWeight_nonneg hτ hk hsmall i j) (sq_nonneg _))
  linarith

end Entropy

/-! ## 5. The entropy production rate at a state (an ADDED encoding from stochastic
thermodynamics) -/

section Upkeep

variable {ι : Type*} [Fintype ι]

/-- ADDED candidate encoding, adopts nothing. A tool only, taken from the accounting of stochastic
thermodynamics; calling it a cost, an upkeep or a work is that field's reading and gives no meaning
to any held item of the theory. At a state `v`:
`σ = ½ ∑ i j, (k i j v i − k j i v j)(log (k i j v i) − log (k j i v j))`. It is meant only where
every link carries a rate both ways and `v` is positive (with a one-way link the field's quantity
is infinite; Lean's conventions `log 0 = 0` would give a meaningless finite number there). -/
def entProd (k : ι → ι → ℝ) (v : ι → ℝ) : ℝ :=
  1/2 * ∑ i, ∑ j, (k i j * v i - k j i * v j) * (Real.log (k i j * v i) - Real.log (k j i * v j))

omit [Fintype ι] in
theorem entProd_term_nonneg {k : ι → ι → ℝ} (hk : ∀ i j, 0 ≤ k i j)
    (h2 : ∀ i j, 0 < k i j → 0 < k j i) {v : ι → ℝ} (hv : ∀ i, 0 < v i) (i j : ι) :
    0 ≤ (k i j * v i - k j i * v j) * (Real.log (k i j * v i) - Real.log (k j i * v j)) ∧
      ((k i j * v i - k j i * v j) * (Real.log (k i j * v i) - Real.log (k j i * v j)) = 0 →
        k i j * v i = k j i * v j) := by
  by_cases hij : k i j = 0
  · have hji : k j i = 0 := by
      by_contra hne
      have := h2 j i (lt_of_le_of_ne (hk j i) (Ne.symm hne))
      rw [hij] at this; exact lt_irrefl _ this
    simp [hij, hji]
  · have hpij : 0 < k i j := lt_of_le_of_ne (hk i j) (Ne.symm hij)
    have hpji := h2 i j hpij
    exact ⟨sub_mul_log_sub_nonneg (mul_pos hpij (hv i)) (mul_pos hpji (hv j)),
      eq_of_sub_mul_log_sub_eq_zero (mul_pos hpij (hv i)) (mul_pos hpji (hv j))⟩

/-- **The rate is never negative.** -/
theorem entProd_nonneg {k : ι → ι → ℝ} (hk : ∀ i j, 0 ≤ k i j)
    (h2 : ∀ i j, 0 < k i j → 0 < k j i) {v : ι → ℝ} (hv : ∀ i, 0 < v i) : 0 ≤ entProd k v :=
  mul_nonneg (by norm_num) (Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
    (entProd_term_nonneg hk h2 hv i j).1)

/-- **It is zero exactly at balance**: exactly when the net current vanishes on every pair
(C-050's `balanced_iff_current_zero`). -/
theorem entProd_eq_zero_iff {k : ι → ι → ℝ} (hk : ∀ i j, 0 ≤ k i j)
    (h2 : ∀ i j, 0 < k i j → 0 < k j i) {v : ι → ℝ} (hv : ∀ i, 0 < v i) :
    entProd k v = 0 ↔ Balanced k v := by
  constructor
  · intro h i j
    have hs : ∑ i, ∑ j, (k i j * v i - k j i * v j) *
        (Real.log (k i j * v i) - Real.log (k j i * v j)) = 0 := by
      unfold entProd at h; linarith
    have hi := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
      (entProd_term_nonneg hk h2 hv i j).1).mp hs i (Finset.mem_univ i)
    have hij := (Finset.sum_eq_zero_iff_of_nonneg fun j _ =>
      (entProd_term_nonneg hk h2 hv i j).1).mp hi j (Finset.mem_univ j)
    exact (entProd_term_nonneg hk h2 hv i j).2 hij
  · intro hb
    unfold entProd
    rw [Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => by rw [hb i j, sub_self, zero_mul],
      mul_zero]

theorem entProd_eq_zero_iff_current {k : ι → ι → ℝ} (hk : ∀ i j, 0 ≤ k i j)
    (h2 : ∀ i j, 0 < k i j → 0 < k j i) {v : ι → ℝ} (hv : ∀ i, 0 < v i) :
    entProd k v = 0 ↔ ∀ i j, current k v i j = 0 := by
  rw [entProd_eq_zero_iff hk h2 hv, balanced_iff_current_zero]

/-- C-050's driven triangle at its settled even pattern has a positive rate. -/
theorem tri_entProd_pos : 0 < entProd triRate (fun _ => 1) := by
  have hk := tri_nonneg
  have h2 : ∀ i j, 0 < triRate i j → 0 < triRate j i := by
    intro i j; fin_cases i <;> fin_cases j <;> norm_num [triRate]
  refine lt_of_le_of_ne (entProd_nonneg hk h2 fun _ => one_pos) fun h => ?_
  exact tri_not_balanced (fun _ => one_pos) ((entProd_eq_zero_iff hk h2 fun _ => one_pos).mp h.symm)

end Upkeep

/-! ## 6. Traffic along links bounds the transport distance from below (dual form) -/

section Traffic

variable {ι : Type*} [Fintype ι]

/-- **Traffic is at least the transport distance, dual form.** A flow `J ≥ 0` moves amounts along
links `E` only (`J i j ≠ 0 → E i j`) and changes `u` into `u'`,
`u' i = u i + ∑ j (J j i − J i j)`. Then for every function `φ` on the places that changes by at
most one across each link, `∑ i, φ i (u' i − u i) ≤ ∑ i j, J i j`. (The supremum over such `φ` is
the transport distance for the graph metric when totals agree: the Kantorovich–Rubinstein
duality, which is not proved here.) -/
theorem traffic_dual {E : ι → ι → Prop} {J : ι → ι → ℝ} (hJ : ∀ i j, 0 ≤ J i j)
    (hJE : ∀ i j, J i j ≠ 0 → E i j) {φ : ι → ℝ} (hφ : ∀ i j, E i j → |φ i - φ j| ≤ 1)
    {u u' : ι → ℝ} (hu' : ∀ i, u' i = u i + ∑ j, (J j i - J i j)) :
    ∑ i, φ i * (u' i - u i) ≤ ∑ i, ∑ j, J i j := by
  have e1 : ∑ i, φ i * (u' i - u i) = ∑ i, ∑ j, φ i * J j i - ∑ i, ∑ j, φ i * J i j := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hu' i, add_sub_cancel_left, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ => by ring
  have e2 : ∑ i, ∑ j, φ i * J j i = ∑ i, ∑ j, φ j * J i j := Finset.sum_comm
  have e3 : ∑ i, φ i * (u' i - u i) = ∑ i, ∑ j, J i j * (φ j - φ i) := by
    rw [e1, e2, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [e3]
  refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
  by_cases hz : J i j = 0
  · rw [hz]; simp
  · have h := hφ i j (hJE i j hz)
    have h' : φ j - φ i ≤ 1 := by
      rw [abs_sub_comm] at h; exact (le_abs_self _).trans h
    calc J i j * (φ j - φ i) ≤ J i j * 1 := mul_le_mul_of_nonneg_left h' (hJ i j)
      _ = J i j := mul_one _

/-- **For one step of the record's law**: what passes along links in one step is
`J i j = τ k i j u i`, and `∑ i, φ i (flowStep τ k u i − u i) ≤ τ ∑ i j, k i j u i` for every `φ`
changing by at most one across each link. -/
theorem flowStep_traffic {τ : ℝ} {k : ι → ι → ℝ} (hτ : 0 ≤ τ) (hk : ∀ i j, 0 ≤ k i j)
    {u : ι → ℝ} (hu : ∀ i, 0 ≤ u i) {φ : ι → ℝ} (hφ : ∀ i j, Linked k i j → |φ i - φ j| ≤ 1) :
    ∑ i, φ i * (flowStep τ k u i - u i) ≤ ∑ i, ∑ j, τ * k i j * u i := by
  refine traffic_dual (E := Linked k) (J := fun i j => τ * k i j * u i)
    (fun i j => mul_nonneg (mul_nonneg hτ (hk i j)) (hu i)) (fun i j hne => ?_) hφ (fun i => ?_)
  · have : k i j ≠ 0 := fun h => hne (by simp [h])
    exact lt_of_le_of_ne (hk i j) (Ne.symm this)
  · simp only [flowStep, netFlow, Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun j _ => by ring

/-- Over a run of `n` steps, with the step at or inside the boundary: the change paired with `φ`
is at most the traffic summed over the steps. -/
theorem flowRun_traffic {τ : ℝ} {k : ι → ι → ℝ} (hτ : 0 ≤ τ) (hk : ∀ i j, 0 ≤ k i j)
    (hsmall : ∀ i, τ * ∑ j, k i j ≤ 1) {u0 : ι → ℝ} (hu : ∀ i, 0 ≤ u0 i) {φ : ι → ℝ}
    (hφ : ∀ i j, Linked k i j → |φ i - φ j| ≤ 1) (n : ℕ) :
    ∑ i, φ i * (flowRun τ k u0 n i - u0 i) ≤
      ∑ m ∈ range n, ∑ i, ∑ j, τ * k i j * flowRun τ k u0 m i := by
  induction n with
  | zero => simp [flowRun]
  | succ n ih =>
    have hs := flowStep_traffic hτ hk (flowRun_nonneg hτ hk hsmall hu n) hφ
    have e : ∑ i, φ i * (flowRun τ k u0 (n + 1) i - u0 i) =
        ∑ i, φ i * (flowStep τ k (flowRun τ k u0 n) i - flowRun τ k u0 n i) +
          ∑ i, φ i * (flowRun τ k u0 n i - u0 i) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => by simp only [flowRun]; ring
    rw [e, Finset.sum_range_succ]
    linarith

end Traffic

/-! ## 7. The one-way ring of `n` places at the boundary step repeats with period exactly `n` -/

section Ring

open Fin.NatCast

/-- ADDED candidate encoding, adopts nothing. An example only. `n` places on a ring, rate `1` from
each place to the next, nothing back. -/
def onewayRing (n : ℕ) [NeZero n] : Fin n → Fin n → ℝ := fun i j => if j = i + 1 then 1 else 0

variable {n : ℕ} [NeZero n]

/-- At the boundary step each place passes all it holds to the next. -/
theorem onewayRing_step (u : Fin n → ℝ) : flowStep 1 (onewayRing n) u = fun i => u (i - 1) := by
  funext i
  have hiff : ∀ j : Fin n, (i = j + 1) ↔ (j = i - 1) := fun j => by
    rw [eq_sub_iff_add_eq, eq_comm]
  simp only [flowStep, netFlow, onewayRing, Finset.sum_sub_distrib, ite_mul, one_mul, zero_mul,
    hiff, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  ring

theorem onewayRing_run (u : Fin n → ℝ) (m : ℕ) :
    flowRun 1 (onewayRing n) u m = fun i => u (i - (m : Fin n)) := by
  induction m with
  | zero => funext i; simp [flowRun]
  | succ m ih =>
    rw [flowRun, ih, onewayRing_step]
    funext i
    congr 1
    push_cast
    abel

/-- **Period `n`**: after `n` steps every run is back where it started. -/
theorem onewayRing_period (u : Fin n → ℝ) : flowRun 1 (onewayRing n) u n = u := by
  rw [onewayRing_run]
  funext i
  simp

/-- **And not before**: the run from one unit at place `0` is not back after `m` steps,
`0 < m < n`. -/
theorem onewayRing_not_before {m : ℕ} (h0 : 0 < m) (hm : m < n) :
    flowRun 1 (onewayRing n) (fun l => if l = 0 then 1 else 0) m ≠
      (fun l => if l = 0 then 1 else 0) := by
  intro h
  have := congrFun h (m : Fin n)
  rw [onewayRing_run] at this
  have hne : (m : Fin n) ≠ 0 := by
    rw [Ne, Fin.natCast_eq_zero]
    intro hd
    exact absurd (Nat.eq_zero_of_dvd_of_lt hd hm) h0.ne'
  simp [hne] at this

theorem onewayRing_boundary (i : Fin n) : (1 : ℝ) * ∑ j, onewayRing n i j = 1 := by
  simp [onewayRing, Finset.sum_ite_eq']

theorem onewayRing_connected : Connected (onewayRing n) :=
  connected_of_cycle _ fun i => by simp [Linked, onewayRing]

theorem onewayRing_settled_even : Settled (onewayRing n) (fun _ => 1) := by
  intro i
  have h := congrFun (onewayRing_step (n := n) (fun _ => (1 : ℝ))) i
  simp only [flowStep] at h
  linarith

/-- With three or more places the one-way ring is balanced against no positive pattern: it is
driven. -/
theorem onewayRing_not_balanced (m : ℕ) {π : Fin (m + 3) → ℝ} (hπ : ∀ i, 0 < π i) :
    ¬ Balanced (onewayRing (m + 3)) π := by
  intro hb
  have h := hb 0 1
  have h2 : (0 : Fin (m + 3)) ≠ 1 + 1 := by
    intro e
    have := congrArg Fin.val e
    rw [Fin.val_add, Fin.val_zero, Fin.val_one, Nat.mod_eq_of_lt (by omega)] at this
    omega
  simp only [onewayRing, zero_add, ite_true, one_mul, h2, ite_false, zero_mul] at h
  exact (hπ 0).ne' h

end Ring

end

end ObeliskV1.TheoristCheck.T4

/-! Axiom report: every theorem of this file. -/
