import Obelisk.Research

/-!
# L09 (deep pass, wave 1): windows, gluing and scale

Status: PROPOSED research results. Nothing here is Obelisk theory. Every condition that no ruling
supplies is a hypothesis of the theorem that uses it (ADDED in the companion markdown,
`deep-pass/W1/L09-windows.md`). No existing file is changed.

Contents:
* gluing of raw change and of L3 over two chained windows (telescoping; the n-sum);
* the no-go: no admissible normalization makes L3 additive over chained windows;
* chain laws: the readings of a chain under the cylinder candidate sum into `[−1,1]`; a chain of
  windows each shrinking the gap by at least `δ` has at most `gap/δ` windows;
* the log-gap measure: additive over chained windows, unit-free, sign-equal to L3 for every
  admissible n, and E4's retention bound is a linear bound on it; across two disjoint regions the
  whole's retention ratio lies between the regions' ratios (mediant);
* gluing of "L1 = 1 throughout" over chained windows.
-/

namespace Obelisk.Deep.L09

open Obelisk Real

/-! ## 1. Raw change and L3 over chained windows -/

/-- Raw change from two gap values, earlier minus later (G12, G16). -/
def raw (g₀ g₁ : ℝ) : ℝ := g₀ - g₁

/-- Raw change telescopes over chained windows. -/
theorem raw_glue (g₀ g₁ g₂ : ℝ) : raw g₀ g₂ = raw g₀ g₁ + raw g₁ g₂ := by
  unfold raw; ring

/-- The same, for the State Law's window data: two windows chained through a shared record. -/
theorem rawChange_glue {M Ax : Type*} [LinearOrder M] (D D₁ D₂ : WindowData M Ax)
    (g₀ g₁ g₂ : ℝ)
    (h₁ : D₁.gapStart = some g₀) (h₁' : D₁.gapStop = some g₁)
    (h₂ : D₂.gapStart = some g₁) (h₂' : D₂.gapStop = some g₂)
    (h : D.gapStart = some g₀) (h' : D.gapStop = some g₂) :
    D₁.rawChange = some (g₀ - g₁) ∧ D₂.rawChange = some (g₁ - g₂) ∧
      D.rawChange = some ((g₀ - g₁) + (g₁ - g₂)) := by
  refine ⟨?_, ?_, ?_⟩
  · simp [WindowData.rawChange, h₁, h₁']
  · simp [WindowData.rawChange, h₂, h₂']
  · simp [WindowData.rawChange, h, h']

/-- **Gluing law.** The glued L3 is determined by the parts' L3 values alone (n is injective):
two chains whose parts read the same L3 values read the same L3 on their unions. -/
theorem L3_glue_determined (n : Normalization) {r₁ r₂ s₁ s₂ : ℝ}
    (h₁ : n.toFun r₁ = n.toFun s₁) (h₂ : n.toFun r₂ = n.toFun s₂) :
    n.toFun (r₁ + r₂) = n.toFun (s₁ + s₂) := by
  rw [n.strictMono.injective h₁, n.strictMono.injective h₂]

theorem nonneg_iff (n : Normalization) (x : ℝ) : 0 ≤ n.toFun x ↔ 0 ≤ x := by
  have h := n.strictMono.le_iff_le (a := 0) (b := x); rwa [n.map_zero] at h

/-- Sign gluing: parts that did not grow the gap glue to a union that did not grow it. -/
theorem L3_glue_nonneg (n : Normalization) {r₁ r₂ : ℝ}
    (h₁ : 0 ≤ n.toFun r₁) (h₂ : 0 ≤ n.toFun r₂) : 0 ≤ n.toFun (r₁ + r₂) := by
  rw [nonneg_iff] at *; linarith

/-- Strict sign gluing. -/
theorem L3_glue_pos (n : Normalization) {r₁ r₂ : ℝ}
    (h₁ : 0 < n.toFun r₁) (h₂ : 0 ≤ n.toFun r₂) : 0 < n.toFun (r₁ + r₂) := by
  rw [n.pos_iff] at *; rw [nonneg_iff] at h₂; linarith

/-- V-sign gluing: with any positive L2 on the union, nonnegative parts give a nonnegative V. -/
theorem V_glue_nonneg (n : Normalization) {r₁ r₂ x : ℝ} (hx : 0 < x)
    (h₁ : 0 ≤ n.toFun r₁) (h₂ : 0 ≤ n.toFun r₂) : 0 ≤ x * n.toFun (r₁ + r₂) :=
  mul_nonneg hx.le (L3_glue_nonneg n h₁ h₂)

/-- **No-go.** No admissible normalization (A11 on all of ℝ) is additive over chained windows. -/
theorem no_additive_normalization (n : Normalization) :
    ¬ ∀ a b, n.toFun (a + b) = n.toFun a + n.toFun b := by
  intro hadd
  have h1 : 0 < n.toFun 1 := (n.pos_iff 1).mpr one_pos
  have hk : ∀ k : ℕ, n.toFun (k : ℝ) = k * n.toFun 1 := by
    intro k
    induction k with
    | zero => simp [n.map_zero]
    | succ k ih => push_cast; rw [hadd, ih]; ring
  obtain ⟨k, hk'⟩ := exists_nat_gt (1 / n.toFun 1)
  have hb := (n.bounded (k : ℝ)).2
  rw [hk k] at hb
  rw [div_lt_iff₀ h1] at hk'
  linarith

/-! ## 2. Chain laws -/

/-- Raw changes along a chain of windows sum to the end-to-end raw change. -/
theorem chain_raw_sum (g : ℕ → ℝ) (k : ℕ) :
    ∑ i ∈ Finset.range k, raw (g i) (g (i + 1)) = raw (g 0) (g k) := by
  unfold raw; exact Finset.sum_range_sub' g k

/-- Under a container with room `R` (every recorded gap in `[0, R]`), the cylinder-type readings
`raw / R` of any chain sum into `[−1, 1]`. -/
theorem chain_sum_container (g : ℕ → ℝ) (R : ℝ) (hR : 0 < R) (hg : ∀ i, 0 ≤ g i ∧ g i ≤ R)
    (k : ℕ) :
    -1 ≤ ∑ i ∈ Finset.range k, raw (g i) (g (i + 1)) / R ∧
      ∑ i ∈ Finset.range k, raw (g i) (g (i + 1)) / R ≤ 1 := by
  rw [← Finset.sum_div, chain_raw_sum]
  unfold raw
  obtain ⟨a0, b0⟩ := hg 0
  obtain ⟨ak, bk⟩ := hg k
  constructor
  · rw [le_div_iff₀ hR]; linarith
  · rw [div_le_iff₀ hR]; linarith

/-- **Shrink bound.** With gaps never negative (T9), a chain of `k` windows each shrinking the
gap by at least `δ` has `k · δ ≤` the starting gap. -/
theorem chain_shrink_bound (g : ℕ → ℝ) (hg : ∀ i, 0 ≤ g i) (δ : ℝ) (k : ℕ)
    (hδ : ∀ i < k, δ ≤ raw (g i) (g (i + 1))) : (k : ℝ) * δ ≤ g 0 := by
  have hsum : ∑ _i ∈ Finset.range k, δ ≤ ∑ i ∈ Finset.range k, raw (g i) (g (i + 1)) :=
    Finset.sum_le_sum (fun i hi => hδ i (Finset.mem_range.mp hi))
  rw [chain_raw_sum, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hsum
  unfold raw at hsum
  linarith [hg k]

/-! ## 3. The log-gap measure (PROPOSED companion to L3, not L3) -/

/-- Log-gap change over a window: `ln(gap at t′) − ln(gap at t)`. Defined as a real number for
positive gaps (H1 on the two records). -/
noncomputable def logGap (g₀ g₁ : ℝ) : ℝ := Real.log g₀ - Real.log g₁

/-- Additive over chained windows. -/
theorem logGap_glue (g₀ g₁ g₂ : ℝ) : logGap g₀ g₂ = logGap g₀ g₁ + logGap g₁ g₂ := by
  unfold logGap; ring

/-- Unit-free: rescaling every gap by the same factor leaves it unchanged. -/
theorem logGap_scale (c g₀ g₁ : ℝ) (hc : 0 < c) (h₀ : 0 < g₀) (h₁ : 0 < g₁) :
    logGap (c * g₀) (c * g₁) = logGap g₀ g₁ := by
  unfold logGap
  rw [Real.log_mul hc.ne' h₀.ne', Real.log_mul hc.ne' h₁.ne']; ring

/-- Positive exactly when the gap shrank. -/
theorem logGap_pos_iff (g₀ g₁ : ℝ) (h₀ : 0 < g₀) (h₁ : 0 < g₁) :
    0 < logGap g₀ g₁ ↔ g₁ < g₀ := by
  unfold logGap; rw [sub_pos]; exact Real.log_lt_log_iff h₁ h₀

/-- **Sign agreement.** For every admissible n, the log-gap and L3 have the same sign and vanish
together: the two never disagree about direction. -/
theorem logGap_sign_eq_L3 (n : Normalization) (g₀ g₁ : ℝ) (h₀ : 0 < g₀) (h₁ : 0 < g₁) :
    (0 < logGap g₀ g₁ ↔ 0 < n.toFun (g₀ - g₁)) ∧
      (logGap g₀ g₁ = 0 ↔ n.toFun (g₀ - g₁) = 0) := by
  constructor
  · rw [logGap_pos_iff g₀ g₁ h₀ h₁, n.pos_iff]
    constructor <;> intro h <;> linarith
  · rw [n.eq_zero_iff]
    unfold logGap
    rw [sub_eq_zero, sub_eq_zero]
    constructor
    · intro h; exact Real.log_injOn_pos (Set.mem_Ioi.mpr h₀) (Set.mem_Ioi.mpr h₁) h
    · intro h; rw [h]

/-- **E4 / HY1 as a linear bound.** The retention bound `gap(t) ≥ gap(t′)·e^{−Lτ}` is exactly
`logGap ≤ L·τ`. -/
theorem logGap_le_iff_retention (g₀ g₁ L τ : ℝ) (h₀ : 0 < g₀) (h₁ : 0 < g₁) :
    logGap g₀ g₁ ≤ L * τ ↔ g₀ * Real.exp (-(L * τ)) ≤ g₁ := by
  unfold logGap
  rw [← Real.log_le_log_iff (mul_pos h₀ (Real.exp_pos _)) h₁,
    Real.log_mul h₀.ne' (Real.exp_pos _).ne', Real.log_exp]
  constructor <;> intro h <;> linarith

/-- **Spatial gluing (two disjoint regions).** The whole's retention ratio lies between the
regions' retention ratios: the mediant inequality. Hence the whole's log-gap lies between the
regions' log-gaps. -/
theorem mediant_between {a₀ a₁ b₀ b₁ : ℝ} (ha : 0 < a₀) (hb : 0 < b₀)
    (h : a₁ / a₀ ≤ b₁ / b₀) :
    a₁ / a₀ ≤ (a₁ + b₁) / (a₀ + b₀) ∧ (a₁ + b₁) / (a₀ + b₀) ≤ b₁ / b₀ := by
  rw [div_le_div_iff₀ ha hb] at h
  have hab : 0 < a₀ + b₀ := add_pos ha hb
  constructor
  · rw [div_le_div_iff₀ ha hab]; nlinarith
  · rw [div_le_div_iff₀ hab hb]; nlinarith

/-- Raw change is additive over disjoint regions too (volumes add). -/
theorem raw_regions (a₀ a₁ b₀ b₁ : ℝ) : raw (a₀ + b₀) (a₁ + b₁) = raw a₀ a₁ + raw b₀ b₁ := by
  unfold raw; ring

/-! ## 4. Operativity glues over chained windows -/

theorem mem_glue {M : Type*} [LinearOrder M] {t₀ t₁ t₂ s : M} (h₀ : t₀ < t₁) (h₁ : t₁ < t₂) :
    (t₀ < s ∧ s ≤ t₂) ↔ (t₀ < s ∧ s ≤ t₁) ∨ (t₁ < s ∧ s ≤ t₂) := by
  constructor
  · rintro ⟨a, b⟩
    rcases le_or_gt s t₁ with c | c
    · exact Or.inl ⟨a, c⟩
    · exact Or.inr ⟨c, b⟩
  · rintro (⟨a, b⟩ | ⟨a, b⟩)
    · exact ⟨a, b.trans h₁.le⟩
    · exact ⟨h₀.trans a, b⟩

/-- A property holds throughout a chained union iff it holds throughout both parts. Applied to
`L1 a s = true` it gives: OpThroughout glues; applied to `L1 a s = false`, so does inoperation. -/
theorem throughout_glue {M : Type*} [LinearOrder M] (P : M → Prop) {t₀ t₁ t₂ : M}
    (h₀ : t₀ < t₁) (h₁ : t₁ < t₂) :
    (∀ s, t₀ < s ∧ s ≤ t₂ → P s) ↔
      (∀ s, t₀ < s ∧ s ≤ t₁ → P s) ∧ (∀ s, t₁ < s ∧ s ≤ t₂ → P s) := by
  constructor
  · intro h
    exact ⟨fun s hs => h s ((mem_glue h₀ h₁).mpr (Or.inl hs)),
      fun s hs => h s ((mem_glue h₀ h₁).mpr (Or.inr hs))⟩
  · rintro ⟨a, b⟩ s hs
    rcases (mem_glue h₀ h₁).mp hs with c | c
    · exact a s c
    · exact b s c

end Obelisk.Deep.L09

#print axioms Obelisk.Deep.L09.rawChange_glue
#print axioms Obelisk.Deep.L09.L3_glue_determined
#print axioms Obelisk.Deep.L09.no_additive_normalization
#print axioms Obelisk.Deep.L09.chain_sum_container
#print axioms Obelisk.Deep.L09.chain_shrink_bound
#print axioms Obelisk.Deep.L09.logGap_sign_eq_L3
#print axioms Obelisk.Deep.L09.logGap_le_iff_retention
#print axioms Obelisk.Deep.L09.mediant_between
#print axioms Obelisk.Deep.L09.throughout_glue
