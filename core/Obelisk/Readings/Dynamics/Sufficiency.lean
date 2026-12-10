import Obelisk.Readings.Dynamics.Policy

/-!
# Reading: response sufficiency forces a scalar anticommutator

Lean core only, over `ℚ`, in any finite dimension `n`. Uses the tables of `Dynamics.Divisible` as
matrices (`tmul n`). The added structure is the reading: the basis is one in which the first sharp
`±1` observable `U` is diagonal, `U = diag s` with every `s i = ±1` (`diagT s`); the second, `V`,
is any matrix with `V² = I`. No map here is a process; the statement is about one transition, from
a `U` outcome to a `V` outcome.

**Sufficiency.** The `U` outcome `a` is *sufficient* for the next `V` reading when every state
supported on the sector `s = a` gives `V` the same mean. In this basis that says the `a`-block of
`V` is a multiple `κ(a)` of the identity (`Sufficient`); then a state `ρ` on the sector `a` with
trace one has `tr(ρ V) = κ(a)` (`sector_mean`), so the chance of `V = b` is `(1 + b κ(a))/2`.

**Proved.**
* `anticomm_entry`: `(UV + VU)ᵢⱼ = (s i + s j) Vᵢⱼ`.
* `sufficient_forces_anticomm`: if `V² = I`, `V` is not a multiple of `I`, and both outcomes of `U`
  are sufficient, then `UV + VU = 2 κ₀ I` for one number `κ₀`, and `κ(a) = a κ₀`. The proof: a
  nonzero entry of `V` between the two sectors forces `κ(+) + κ(−) = 0` through `(V²)ᵢⱼ = 0`
  (`cross_entry`); with no such entry `V` is diagonal with entries `±1`, and not being a multiple of
  `I` makes the two signs opposite.
* `anticomm_gives_sufficient`: conversely `UV + VU = 2 κ₀ I` makes both outcomes sufficient with
  `κ(a) = a κ₀`.
* `response_law`: then a state on the sector `a` gives `V = b` with chance `(1 + a b κ₀)/2`, which is
  symmetric in `a` and `b`: the transition is reciprocal.
-/

namespace Obelisk.Readings.Dynamics.Sufficiency

open Obelisk Obelisk.Readings.ProductChannel Obelisk.Readings.Dynamics
open Obelisk.Readings.Dynamics.Policy (sumTo_mul_left)

/-- Every reading carries a sign `±1`: the `U` outcome of that basis direction. -/
def Signs (s : Nat → Rat) : Prop := ∀ i, s i = 1 ∨ s i = -1

/-- `U = diag s`. -/
def diagT (s : Nat → Rat) : ChanceTable := fun i j => if i = j then s i else 0

/-- `V = c I` on the `n` readings. -/
def Scalar (n : Nat) (V : ChanceTable) : Prop := ∃ c, ∀ i j, i < n → j < n → V i j = if i = j then c else 0

/-- Both outcomes of `U` are sufficient for `V`: each block `s i = s j` of `V` is `κ(s i) I`. -/
def Sufficient (n : Nat) (s : Nat → Rat) (V : ChanceTable) (κ : Rat → Rat) : Prop :=
  ∀ i j, i < n → j < n → s i = s j → V i j = if i = j then κ (s i) else 0

private theorem sumTo_cong (n : Nat) (f g : Nat → Rat) (h : ∀ i, i < n → f i = g i) :
    sumTo n f = sumTo n g := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [sumTo]; rw [ih (fun i hi => h i (by omega)), h n (by omega)]

private theorem sign_sq (s : Nat → Rat) (hs : Signs s) (i : Nat) : s i * s i = 1 := by
  rcases hs i with h | h <;> rw [h] <;> grind

theorem anticomm_entry (n : Nat) (s : Nat → Rat) (V : ChanceTable) (i j : Nat) (hi : i < n)
    (hj : j < n) :
    tmul n (diagT s) V i j + tmul n V (diagT s) i j = (s i + s j) * V i j := by
  have h1 : tmul n (diagT s) V i j = s i * V i j := by
    simp only [tmul]
    rw [sumTo_single n i _ hi (fun k _ hk => by simp [diagT, Ne.symm hk])]
    simp [diagT]
  have h2 : tmul n V (diagT s) i j = V i j * s j := by
    simp only [tmul]
    rw [sumTo_single n j _ hj (fun k _ hk => by simp [diagT, hk])]
    simp [diagT]
  rw [h1, h2]; grind

/-- **A cross entry.** If `V² = I` and both outcomes are sufficient, a nonzero entry of `V` between
the two sectors forces `κ(s i) + κ(s j) = 0`. -/
theorem cross_entry (n : Nat) (s : Nat → Rat) (hs : Signs s) (V : ChanceTable) (κ : Rat → Rat)
    (hV : TEq n (tmul n V V) idT) (hsuf : Sufficient n s V κ) (i j : Nat) (hi : i < n) (hj : j < n)
    (hij : s i ≠ s j) (hne : V i j ≠ 0) : κ (s i) + κ (s j) = 0 := by
  have hneq : i ≠ j := by intro h; exact hij (by rw [h])
  have e := hV i j hi hj
  simp only [idT, hneq, ite_false] at e
  have other : ∀ k, s k = s i ∨ s k = s j := by
    intro k
    rcases hs k with h | h <;> rcases hs i with h' | h' <;> rcases hs j with h'' | h''
    all_goals first | (left; grind) | (right; grind) | (exfalso; apply hij; grind)
  have split : ∀ k, k < n → V i k * V k j =
      (if k = i then κ (s i) * V i j else 0) + (if k = j then V i j * κ (s j) else 0) := by
    intro k hk
    rcases other k with h | h
    · have hkj : k ≠ j := fun e => hij (by rw [← h, e])
      have hv := hsuf i k hi hk h.symm
      by_cases hki : k = i
      · subst hki; simp [hkj] at hv ⊢; rw [hv]
      · rw [hv]; simp [hki, Ne.symm hki, hkj]
    · have hki : k ≠ i := fun e => hij (by rw [← e, h])
      have hv := hsuf k j hk hj h
      by_cases hkj : k = j
      · subst hkj; simp [hki] at hv ⊢; rw [hv]
      · rw [hv]; simp [hki, hkj]
  simp only [tmul] at e
  rw [sumTo_cong n _ _ split, sumTo_add_eq,
    sumTo_single n i _ hi (fun k _ hk => by simp [hk]),
    sumTo_single n j _ hj (fun k _ hk => by simp [hk])] at e
  simp only [ite_true] at e
  have h : (κ (s i) + κ (s j)) * V i j = 0 := by grind
  rcases Rat.mul_eq_zero.mp h with h | h
  · exact h
  · exact absurd h hne

/-- **Sufficiency forces the scalar anticommutator.** -/
theorem sufficient_forces_anticomm (n : Nat) (s : Nat → Rat) (hs : Signs s) (V : ChanceTable)
    (κ : Rat → Rat) (hV : TEq n (tmul n V V) idT) (hsuf : Sufficient n s V κ)
    (hns : ¬ Scalar n V) :
    ∃ κ₀, (∀ i, i < n → κ (s i) = s i * κ₀) ∧
      ∀ i j, i < n → j < n →
        tmul n (diagT s) V i j + tmul n V (diagT s) i j = if i = j then 2 * κ₀ else 0 := by
  -- first find two readings in opposite sectors with `κ` of opposite signs
  have key : ∃ i j, i < n ∧ j < n ∧ s i ≠ s j ∧ κ (s i) + κ (s j) = 0 := by
    by_cases hc : ∃ i j, i < n ∧ j < n ∧ s i ≠ s j ∧ V i j ≠ 0
    · obtain ⟨i, j, hi, hj, hij, hne⟩ := hc
      exact ⟨i, j, hi, hj, hij, cross_entry n s hs V κ hV hsuf i j hi hj hij hne⟩
    · have hdiag : ∀ i j, i < n → j < n → V i j = if i = j then κ (s i) else 0 := by
        intro i j hi hj
        by_cases hij : s i = s j
        · exact hsuf i j hi hj hij
        · have hneq : i ≠ j := by intro h; exact hij (by rw [h])
          simp only [hneq, ite_false]
          exact Classical.byContradiction fun h => hc ⟨i, j, hi, hj, hij, h⟩
      have hsq : ∀ i, i < n → κ (s i) * κ (s i) = 1 := by
        intro i hi
        have e := hV i i hi hi
        simp only [idT, ite_true, tmul] at e
        rw [sumTo_single n i _ hi (fun k hk hki => by rw [hdiag i k hi hk]; simp [Ne.symm hki])] at e
        rw [hdiag i i hi hi] at e; simpa using e
      have : ∃ i j, i < n ∧ j < n ∧ κ (s i) ≠ κ (s j) := by
        refine Classical.byContradiction fun hall => ?_
        apply hns
        by_cases hn : n = 0
        · exact ⟨0, fun i _ hi _ => by omega⟩
        · refine ⟨κ (s 0), fun i j hi hj => ?_⟩
          rw [hdiag i j hi hj]
          by_cases hij : i = j
          · simp only [hij, ite_true]
            exact Classical.byContradiction fun h => hall ⟨j, 0, hj, by omega, h⟩
          · simp [hij]
      obtain ⟨i, j, hi, hj, hk⟩ := this
      have hij : s i ≠ s j := by intro h; exact hk (by rw [h])
      refine ⟨i, j, hi, hj, hij, ?_⟩
      have a := hsq i hi; have b := hsq j hj
      have h : (κ (s i) - 1) * (κ (s i) + 1) = 0 := by grind
      have h' : (κ (s j) - 1) * (κ (s j) + 1) = 0 := by grind
      rcases Rat.mul_eq_zero.mp h with h | h <;> rcases Rat.mul_eq_zero.mp h' with h' | h'
      all_goals first | (exfalso; apply hk; grind) | grind
  obtain ⟨i, j, hi, hj, hij, hsum⟩ := key
  have hsi := sign_sq s hs i
  have hκ : ∀ k, k < n → κ (s k) = s k * (s i * κ (s i)) := by
    intro k hk
    have hji : s j = - s i := by
      rcases hs i with h' | h' <;> rcases hs j with h'' | h''
      all_goals first | grind | (exfalso; apply hij; grind)
    have hsk : s k = s i ∨ s k = s j := by
      rcases hs k with h | h <;> rcases hs i with h' | h' <;> rcases hs j with h'' | h''
      all_goals first | (left; grind) | (right; grind) | (exfalso; apply hij; grind)
    rcases hsk with h | h
    · rw [h, ← Rat.mul_assoc, hsi]; grind
    · rw [h, hji]
      have : κ (- s i) = - κ (s i) := by rw [← hji]; grind
      rw [this, show -s i * (s i * κ (s i)) = - ((s i * s i) * κ (s i)) by grind, hsi]; grind
  refine ⟨s i * κ (s i), hκ, fun k l hk hl => ?_⟩
  rw [anticomm_entry n s V k l hk hl]
  by_cases hkl : s k = s l
  · rw [hsuf k l hk hl hkl, ← hkl]
    by_cases h : k = l
    · simp only [h, ite_true]
      rw [hκ l hl, ← Rat.mul_assoc, show (s l + s l) * s l = 2 * (s l * s l) by grind,
        sign_sq s hs l]; grind
    · simp [h]
  · have hneq : k ≠ l := by intro h; exact hkl (by rw [h])
    have : s k + s l = 0 := by
      rcases hs k with h | h <;> rcases hs l with h' | h'
      all_goals first | grind | (exfalso; apply hkl; grind)
    rw [this]; simp [hneq]

/-- **Conversely**, `UV + VU = 2 κ₀ I` makes both outcomes sufficient, with `κ(a) = a κ₀`. -/
theorem anticomm_gives_sufficient (n : Nat) (s : Nat → Rat) (hs : Signs s) (V : ChanceTable)
    (κ₀ : Rat)
    (h : ∀ i j, i < n → j < n →
      tmul n (diagT s) V i j + tmul n V (diagT s) i j = if i = j then 2 * κ₀ else 0) :
    Sufficient n s V (fun a => a * κ₀) := by
  intro i j hi hj hij
  have e := h i j hi hj
  rw [anticomm_entry n s V i j hi hj, ← hij] at e
  have hsi := sign_sq s hs i
  have : V i j = s i * ((s i + s i) * V i j) / 2 := by
    rw [show s i * ((s i + s i) * V i j) = 2 * (s i * s i) * V i j by grind, hsi]; grind
  rw [this, e]
  by_cases hq : i = j
  · simp only [hq, ite_true]; grind
  · simp only [hq, ite_false]; grind

/-- **The mean of `V` on a sector.** A state `ρ` supported on the sector `a` with trace one has
`tr(ρ V) = κ(a)` when the outcome `a` is sufficient. -/
theorem sector_mean (n : Nat) (s : Nat → Rat) (V ρ : ChanceTable) (κ : Rat → Rat) (a : Rat)
    (hsuf : Sufficient n s V κ)
    (hρ : ∀ i j, i < n → j < n → ¬ (s i = a ∧ s j = a) → ρ i j = 0)
    (htr : sumTo n (fun i => ρ i i) = 1) :
    sumTo n (fun i => sumTo n (fun j => ρ j i * V i j)) = κ a := by
  have inner : ∀ i, i < n → sumTo n (fun j => ρ j i * V i j) = κ a * ρ i i := by
    intro i hi
    rw [sumTo_single n i _ hi (fun j hj hji => by
      by_cases hsa : s i = a ∧ s j = a
      · rw [hsuf i j hi hj (by rw [hsa.1, hsa.2])]; simp [Ne.symm hji]
      · rw [hρ j i hj hi (fun h => hsa ⟨h.2, h.1⟩)]; grind)]
    by_cases hsa : s i = a
    · rw [hsuf i i hi hi rfl]; simp only [ite_true, hsa]; grind
    · rw [hρ i i hi hi (fun h => hsa h.1)]; grind
  rw [sumTo_cong n _ _ inner, sumTo_mul_left, htr]; grind

/-- **The response law.** With `UV + VU = 2 κ₀ I`, a state on the sector `a` (`a = ±1`) gives
`V = b` with chance `(1 + b · tr(ρ V))/2 = (1 + a b κ₀)/2`, symmetric in `a` and `b`. -/
theorem response_law (n : Nat) (s : Nat → Rat) (hs : Signs s) (V ρ : ChanceTable) (κ₀ a b : Rat)
    (h : ∀ i j, i < n → j < n →
      tmul n (diagT s) V i j + tmul n V (diagT s) i j = if i = j then 2 * κ₀ else 0)
    (hρ : ∀ i j, i < n → j < n → ¬ (s i = a ∧ s j = a) → ρ i j = 0)
    (htr : sumTo n (fun i => ρ i i) = 1) :
    (1 + b * sumTo n (fun i => sumTo n (fun j => ρ j i * V i j))) / 2 = (1 + a * b * κ₀) / 2 := by
  rw [sector_mean n s V ρ (fun a => a * κ₀) a (anticomm_gives_sufficient n s hs V κ₀ h) hρ htr]
  grind

end Obelisk.Readings.Dynamics.Sufficiency
