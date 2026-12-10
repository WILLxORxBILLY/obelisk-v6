/-
ObeliskV1.CandidateLawFacts

fold-in 2026-11-10 (no tracker issue; lead session 346801cb). Revised after the
independent review `research/proposals/standing-2026-11-10/readers/R5-review-new-lean.md`.

STATUS: this module states consequences of a CANDIDATE law and adopts nothing.
The law in question is the agent-written cone-dynamics law of 2026-11-09
(`research/handoffs/cone-dynamics-20261109/py/integrated_law.py`,
`py/field_law.py`, `proofs/UNIFIED-MODEL-20261109.md` §5) and the audit of it
(`research/handoffs/obelisk-lead-handoff-20261109/AUDIT-REPORT.md`). None of
these definitions is theory of record; none is approved by Will; nothing here
is imported by `Obelisk.lean`. A theorem here says only [the owner's words; kept in the source repository].

LABELS. Every definition in this file is an ADDED encoding: the prover's own
Lean rendering, not an Obelisk object. Each docstring also says whether it is
FAITHFUL to the Python (same formula, ℝ in place of floating point) or
SIMPLIFIED (and what is dropped), or an ENCODING not present in the Python.

SCOPE OF THE STEP AND TRAJECTORY RESULTS (`lawStep`, `IsLawTraj`). They model
`IntegratedField.step` with: β = ∞ (no noise); ONE nearest-neighbour link with
weights `wf`, `wb`; endogenous π, close-then-open, multiplicative excitation;
two species; `register_unpersuadable=True`; per-cell θ, G, π₀; any gate.
Dropped: finite β, the clock, calendar relaxation, links d > 1, the exogenous-π
branch, `register_unpersuadable=False`. The MIRROR theorems (T6) further need
χ = 0 (`wf = wb`), while the Python default is χ = 0.5, and need θ, G, π₀
mirror-symmetric (true for the scalar defaults; false for generic quadrant
values under `j ↦ −j`). Proposition 2 of the source is an ensemble statement at
finite β; only its deterministic analogue is proved here.

Contents:
* T1  one-step facts: `piStep`, the calendar relaxation; counterexamples when
      E < 0 or λ > 1. (Composed along a run in E1.)
* T2  the product gate; the gate hypotheses of UNIFIED §5.4, repaired by adding
      g ≥ 0; the exchange cut-off at fixed π (not isolation along a run).
* T3  one-quantity facts: fatigue 0 ≤ F ≤ max(F₀, c·τ); a refractory counter
      in {0..R} and R moments of silence after a firing.
* T4  the share "ratchet" of AUDIT §4.5 on abstract finite sets over ℚ.
* T5  Theorem 1's algebra (PROOF-DYNAMICS §2) for a 4-state circulant; not
      about the coded field.
* T6  deterministic analogue of Proposition 2 (scope above).
* E1  the invariants chained along any trajectory, with E ≥ 0 derived.
* E2  existence and uniqueness of trajectories.
* E3  the cut-off for every admissible gate, and along a run.
* E4  an unpersuadable cell still fires and changes a neighbour's later π.
* E5  with χ = 1/2 and mirror-symmetric data, the flow is nonzero.

Imports Mathlib only.
-/
import Mathlib

/-! **Carried into v6** from obelisk v1 (GitHub `obelisk-theory`), `theory/proofs/lean/Obelisk/CandidateLawFacts.lean` at main `3a067ad6` (contained in obelisk-theory main `6eb1683`); Lean 4.34. Namespace `Obelisk` is renamed `ObeliskV1`; imports point here. Proofs unchanged except local fixes for Lean 4.36 and the Physlib Mathlib. Quotations of the owner inside comments are replaced by a marker; the words stay in the source repository. v1 has its own geometry; nothing here is stated on the primitives of `Obelisk/Primitives.lean`. Record labels (W-, TC-, R-, S-) are v1's. -/


namespace ObeliskV1.CandidateLawFacts

open Set Finset

/-! ## T1. Persuadability stays in [0,1] -/

/-- `a + t·(b − a)` stays in [0,1] (a convex mix). -/
theorem mix_mem_Icc {a b t : ℝ} (ha : a ∈ Icc (0:ℝ) 1) (hb : b ∈ Icc (0:ℝ) 1)
    (ht : t ∈ Icc (0:ℝ) 1) : a + t * (b - a) ∈ Icc (0:ℝ) 1 := by
  obtain ⟨ha0, ha1⟩ := ha; obtain ⟨hb0, hb1⟩ := hb; obtain ⟨ht0, ht1⟩ := ht
  constructor
  · nlinarith [mul_nonneg ht0 hb0, mul_nonneg (sub_nonneg.2 ht1) ha0]
  · nlinarith [mul_nonneg ht0 (sub_nonneg.2 hb1), mul_nonneg (sub_nonneg.2 ht1) (sub_nonneg.2 ha1)]

/-- ADDED encoding, FAITHFUL to `IntegratedField.update_pi`
(`order="close_then_open"`), one cell, one moment: `F` is the summed fatigue `F_M + F_K`, `E` the
excitation, `π₀` the cell's resting gate.
  pr = π·exp(−γF);  pr ← pr + λ(π₀ − pr);  π' = pr + (1 − exp(−αE))(1 − pr). -/
noncomputable def piStep (γ lam α π₀ F E π : ℝ) : ℝ :=
  let pb := π * Real.exp (-(γ * F))
  let pr := pb + lam * (π₀ - pb)
  pr + (1 - Real.exp (-(α * E))) * (1 - pr)

lemma exp_neg_mem_Icc {x : ℝ} (hx : 0 ≤ x) : Real.exp (-x) ∈ Icc (0:ℝ) 1 :=
  ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.2 (neg_nonpos.2 hx)⟩

lemma one_sub_exp_neg_mem_Icc {x : ℝ} (hx : 0 ≤ x) : 1 - Real.exp (-x) ∈ Icc (0:ℝ) 1 :=
  ⟨sub_nonneg.2 (exp_neg_mem_Icc hx).2, by linarith [Real.exp_pos (-x)]⟩

/-- **T1 (one step, given the hypotheses listed).** One close-then-open step lands in [0,1], provided γ·F ≥ 0,
α·E ≥ 0, λ ∈ [0,1], π₀ ∈ [0,1], π ∈ [0,1]. -/
theorem piStep_mem_Icc {γ lam α π₀ F E π : ℝ}
    (hγF : 0 ≤ γ * F) (hαE : 0 ≤ α * E)
    (hlam : lam ∈ Icc (0:ℝ) 1) (hπ₀ : π₀ ∈ Icc (0:ℝ) 1) (hπ : π ∈ Icc (0:ℝ) 1) :
    piStep γ lam α π₀ F E π ∈ Icc (0:ℝ) 1 := by
  have hc := exp_neg_mem_Icc hγF
  have ho := one_sub_exp_neg_mem_Icc hαE
  have hb : π * Real.exp (-(γ * F)) ∈ Icc (0:ℝ) 1 :=
    ⟨mul_nonneg hπ.1 hc.1, by nlinarith [hπ.1, hπ.2, hc.1, hc.2]⟩
  exact mix_mem_Icc (mix_mem_Icc hb hπ₀ hlam) ⟨zero_le_one, le_refl 1⟩ ho

/-- The convenient sufficient hypotheses: γ, F, α, E all ≥ 0. -/
theorem piStep_mem_Icc' {γ lam α π₀ F E π : ℝ}
    (hγ : 0 ≤ γ) (hF : 0 ≤ F) (hα : 0 ≤ α) (hE : 0 ≤ E)
    (hlam : lam ∈ Icc (0:ℝ) 1) (hπ₀ : π₀ ∈ Icc (0:ℝ) 1) (hπ : π ∈ Icc (0:ℝ) 1) :
    piStep γ lam α π₀ F E π ∈ Icc (0:ℝ) 1 :=
  piStep_mem_Icc (mul_nonneg hγ hF) (mul_nonneg hα hE) hlam hπ₀ hπ

/-- ADDED encoding, FAITHFUL to the record order (`order="open_then_close"`, 13:56). -/
noncomputable def piStepOpenThenClose (γ lam α π₀ F E π : ℝ) : ℝ :=
  let pa := π + (1 - Real.exp (-(α * E))) * (1 - π)
  let pb := pa * Real.exp (-(γ * F))
  pb + lam * (π₀ - pb)

theorem piStepOpenThenClose_mem_Icc {γ lam α π₀ F E π : ℝ}
    (hγF : 0 ≤ γ * F) (hαE : 0 ≤ α * E)
    (hlam : lam ∈ Icc (0:ℝ) 1) (hπ₀ : π₀ ∈ Icc (0:ℝ) 1) (hπ : π ∈ Icc (0:ℝ) 1) :
    piStepOpenThenClose γ lam α π₀ F E π ∈ Icc (0:ℝ) 1 := by
  have hc := exp_neg_mem_Icc hγF
  have ho := one_sub_exp_neg_mem_Icc hαE
  have ha := mix_mem_Icc hπ ⟨zero_le_one, le_refl 1⟩ ho
  have hb : (π + (1 - Real.exp (-(α * E))) * (1 - π)) * Real.exp (-(γ * F)) ∈ Icc (0:ℝ) 1 :=
    ⟨mul_nonneg ha.1 hc.1, by nlinarith [ha.1, ha.2, hc.1, hc.2]⟩
  exact mix_mem_Icc hb hπ₀ hlam

/-- ADDED encoding, FAITHFUL to `IntegratedField.excitation` (multiplicative form only):
`E = (lit + I)·(1 + κ_π·n_all)`. -/
def excitation (lit I κπ nAll : ℝ) : ℝ := (lit + I) * (1 + κπ * nAll)

/-- One-step fact (along a run E ≥ 0 is derived in `lawTraj_excitation_nonneg`). E ≥ 0 when the lit count plus outside amplitude is ≥ 0, κ_π ≥ 0 and the newly
read amount is ≥ 0 (the order only gains). The code does not force `lit + I ≥ 0`:
a negative outside amplitude is accepted by `IntegratedField.extra`. -/
theorem excitation_nonneg {lit I κπ nAll : ℝ} (h : 0 ≤ lit + I) (hκ : 0 ≤ κπ)
    (hn : 0 ≤ nAll) : 0 ≤ excitation lit I κπ nAll :=
  mul_nonneg h (by nlinarith)

/-- Counterexample: with negative excitation (α = 1, E = −1, π = 0, λ = 0, no
fatigue) the coded step leaves [0,1] from below. -/
theorem piStep_neg_excitation_escapes :
    piStep 0 0 1 0 0 (-1) 0 < 0 := by
  simp only [piStep]
  have : (2:ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1:ℝ)]
  norm_num

/-- Counterexample: with λ = 2 (outside [0,1]) the coded step leaves [0,1] from
above (π = 0, π₀ = 1, no fatigue, no excitation gives π' = 2). -/
theorem piStep_lam_gt_one_escapes : 1 < piStep 0 2 0 1 0 0 0 := by
  simp only [piStep]; norm_num

/-- ADDED encoding, FAITHFUL to the π part of `calendar_relax` (not part of `lawStep`):
`π ← π₀ + q·(π − π₀)` with `q = (1 − λ_cal)^dt`. -/
def calRelax (π₀ q π : ℝ) : ℝ := π₀ + q * (π - π₀)

theorem calRelax_mem_Icc {π₀ q π : ℝ} (hπ₀ : π₀ ∈ Icc (0:ℝ) 1) (hq : q ∈ Icc (0:ℝ) 1)
    (hπ : π ∈ Icc (0:ℝ) 1) : calRelax π₀ q π ∈ Icc (0:ℝ) 1 :=
  mix_mem_Icc hπ₀ hπ hq

theorem one_sub_pow_mem_Icc {lam : ℝ} (hlam : lam ∈ Icc (0:ℝ) 1) (dt : ℕ) :
    (1 - lam) ^ dt ∈ Icc (0:ℝ) 1 :=
  ⟨pow_nonneg (by linarith [hlam.2]) _, pow_le_one₀ (by linarith [hlam.2]) (by linarith [hlam.1])⟩

/-- **T1 (calendar, one step).** For λ_cal ∈ [0,1] and any number of windows `dt`, the coded
calendar relaxation keeps π in [0,1]. -/
theorem calRelax_pow_mem_Icc {π₀ lam π : ℝ} (dt : ℕ) (hπ₀ : π₀ ∈ Icc (0:ℝ) 1)
    (hlam : lam ∈ Icc (0:ℝ) 1) (hπ : π ∈ Icc (0:ℝ) 1) :
    calRelax π₀ ((1 - lam) ^ dt) π ∈ Icc (0:ℝ) 1 :=
  calRelax_mem_Icc hπ₀ (one_sub_pow_mem_Icc hlam dt) hπ

/-! ## T2. The gate -/

/-- ADDED encoding, FAITHFUL to `product_gate`. -/
def productGate (a b : ℝ) : ℝ := a * b

theorem productGate_mem_Icc {a b : ℝ} (ha : a ∈ Icc (0:ℝ) 1) (hb : b ∈ Icc (0:ℝ) 1) :
    productGate a b ∈ Icc (0:ℝ) 1 :=
  ⟨mul_nonneg ha.1 hb.1, by unfold productGate; nlinarith [ha.1, ha.2, hb.1, hb.2]⟩

theorem productGate_le_left {a b : ℝ} (ha : 0 ≤ a) (hb : b ≤ 1) : productGate a b ≤ a := by
  unfold productGate; nlinarith

theorem productGate_le_right {a b : ℝ} (ha : a ≤ 1) (hb : 0 ≤ b) : productGate a b ≤ b := by
  unfold productGate; nlinarith

theorem productGate_zero_left (b : ℝ) : productGate 0 b = 0 := by simp [productGate]
theorem productGate_zero_right (a : ℝ) : productGate a 0 = 0 := by simp [productGate]
theorem productGate_comm (a b : ℝ) : productGate a b = productGate b a := by
  simp [productGate, mul_comm]
theorem productGate_one_one : productGate 1 1 = 1 := by simp [productGate]

/-- ADDED encoding of the hypotheses UNIFIED §5.4 names for a general gate: symmetric, `g ≤ min`
on [0,1]², and `g(1,1) = 1`. -/
structure StatedGate (g : ℝ → ℝ → ℝ) : Prop where
  symm : ∀ a b, g a b = g b a
  le_min : ∀ a b, a ∈ Icc (0:ℝ) 1 → b ∈ Icc (0:ℝ) 1 → g a b ≤ min a b
  one_one : g 1 1 = 1

/-- ADDED: the prover's repair of UNIFIED §5.4. It adds `g ≥ 0` on [0,1]², which the
source's word "conductance" implies but does not state. -/
structure AdmissibleGate (g : ℝ → ℝ → ℝ) : Prop extends StatedGate g where
  nonneg : ∀ a b, a ∈ Icc (0:ℝ) 1 → b ∈ Icc (0:ℝ) 1 → 0 ≤ g a b

theorem productGate_admissible : AdmissibleGate productGate where
  symm := productGate_comm
  le_min _ _ ha hb := le_min (productGate_le_left ha.1 hb.2) (productGate_le_right ha.2 hb.1)
  one_one := productGate_one_one
  nonneg _ _ ha hb := (productGate_mem_Icc ha hb).1

/-- **T2 (general, corrected).** An admissible gate is zero when either side is
unpersuadable, lies in [0,1] and below each side. -/
theorem AdmissibleGate.zero_left {g : ℝ → ℝ → ℝ} (hg : AdmissibleGate g) {b : ℝ}
    (hb : b ∈ Icc (0:ℝ) 1) : g 0 b = 0 := by
  have h0 : (0:ℝ) ∈ Icc (0:ℝ) 1 := ⟨le_refl 0, zero_le_one⟩
  have h1 := hg.le_min 0 b h0 hb
  have h2 := hg.nonneg 0 b h0 hb
  have : min 0 b = (0:ℝ) := min_eq_left hb.1
  linarith

theorem AdmissibleGate.zero_right {g : ℝ → ℝ → ℝ} (hg : AdmissibleGate g) {a : ℝ}
    (ha : a ∈ Icc (0:ℝ) 1) : g a 0 = 0 := by
  rw [hg.symm]; exact hg.zero_left ha

theorem AdmissibleGate.mem_Icc {g : ℝ → ℝ → ℝ} (hg : AdmissibleGate g) {a b : ℝ}
    (ha : a ∈ Icc (0:ℝ) 1) (hb : b ∈ Icc (0:ℝ) 1) : g a b ∈ Icc (0:ℝ) 1 :=
  ⟨hg.nonneg a b ha hb, (hg.le_min a b ha hb).trans ((min_le_left _ _).trans ha.2)⟩

/-- ADDED (counterexample). `g a b = 2·min(a,b) − 1` meets every hypothesis UNIFIED
§5.4 states, yet `g 0 (1/2) = −1 ≠ 0`. It is negative, so it is not a conductance:
it refutes the LETTER of §5.4, not its intent. §5.4 does not state g ≥ 0, which
"conductance" implies; without it P1(ii) fails. -/
def badGate (a b : ℝ) : ℝ := 2 * min a b - 1

theorem badGate_stated : StatedGate badGate where
  symm a b := by simp [badGate, min_comm]
  le_min a b ha _ := by
    unfold badGate
    have : min a b ≤ 1 := (min_le_left _ _).trans ha.2
    linarith
  one_one := by norm_num [badGate]

theorem badGate_not_zero : badGate 0 (1/2) = -1 := by norm_num [badGate]

/-- ADDED encoding, FAITHFUL to `IntegratedField.exchange` for the single link
`(1, w_f, w_b)` (dropped: links d > 1, `ConeField.exchange`):
`gate(p_i, p_{i+1})·w_f·a_{i+1} + gate(p_{i−1}, p_i)·w_b·a_{i−1}`. -/
def exchange {N : ℕ} (g : ℝ → ℝ → ℝ) (wf wb : ℝ) (p a : ZMod N → ℝ) (i : ZMod N) : ℝ :=
  g (p i) (p (i + 1)) * wf * a (i + 1) + g (p (i - 1)) (p i) * wb * a (i - 1)

/-- **T2, the direct-link cut-off (P1(ii) of the exchange term only).** For any gate
with `g 0 b = g a 0 = 0` for ALL reals (e.g. the product): given the
persuadabilities `p`, if `p j = 0` the exchange current into any cell does not
depend on `a_j`. This is about the exchange term at FIXED π. It is NOT isolation
along a run: `j`'s firing still reaches neighbours through the ungated lit count
in their excitation (hence their π and gates) and through the order. See E4.
For an `AdmissibleGate` see `exchange_indep_of_unpersuadable_adm` (E3). -/
theorem exchange_indep_of_unpersuadable {N : ℕ} {g : ℝ → ℝ → ℝ}
    (hl : ∀ b, g 0 b = 0) (hr : ∀ a, g a 0 = 0) (wf wb : ℝ) (p a a' : ZMod N → ℝ)
    (j : ZMod N) (hj : p j = 0) (ha : ∀ k, k ≠ j → a k = a' k) (i : ZMod N) :
    exchange g wf wb p a i = exchange g wf wb p a' i := by
  unfold exchange
  congr 1
  · by_cases h : i + 1 = j
    · rw [h, hj, hr]; ring
    · rw [ha _ h]
  · by_cases h : i - 1 = j
    · rw [h, hj, hl]; ring
    · rw [ha _ h]

/-- **T2, P1(i) (exchange part, fixed π).** An unpersuadable cell takes up no exchange. -/
theorem exchange_self_zero {N : ℕ} {g : ℝ → ℝ → ℝ}
    (hl : ∀ b, g 0 b = 0) (hr : ∀ a, g a 0 = 0) (wf wb : ℝ) (p a : ZMod N → ℝ)
    (j : ZMod N) (hj : p j = 0) : exchange g wf wb p a j = 0 := by
  simp [exchange, hj, hl, hr]

/-- With the stated (uncorrected) hypotheses P1(ii) fails: on the ring of 3 cells
with `badGate`, an unpersuadable cell 1 still changes cell 0's exchange. -/
theorem exchange_badGate_depends :
    exchange (N := 3) badGate 1 1 (fun k => if k = 1 then 0 else 1/2)
      (fun _ => 0) 0 ≠
    exchange (N := 3) badGate 1 1 (fun k => if k = 1 then 0 else 1/2)
      (fun k => if k = 1 then 1 else 0) 0 := by
  unfold exchange badGate
  have h1 : (0:ZMod 3) + 1 = 1 := by decide
  have h2 : (0:ZMod 3) - 1 ≠ 1 := by decide
  have h3 : (0:ZMod 3) ≠ 1 := by decide
  simp only [h1, h2, h3, ite_true, ite_false]
  norm_num

/-! ## T3. Fatigue and refractoriness -/

/-- ADDED encoding, FAITHFUL to the fatigue line of `step`: `F' = F·(1 − 1/τ) + c·a`, `a` the activity at the start of the moment. -/
noncomputable def fatigueStep (τ c a F : ℝ) : ℝ := F * (1 - 1 / τ) + c * a

lemma fatigue_q {τ : ℝ} (hτ : 1 ≤ τ) : 0 ≤ 1 - 1 / τ ∧ 1 - 1 / τ ≤ 1 := by
  have hτ0 : 0 < τ := by linarith
  refine ⟨?_, ?_⟩
  · rw [sub_nonneg, div_le_one hτ0]; exact hτ
  · have : 0 ≤ 1 / τ := by positivity
    linarith

/-- One fatigue step preserves `0 ≤ F ≤ M` whenever `c·τ ≤ M`, `τ ≥ 1`, `c ≥ 0`,
`a ∈ [0,1]`. -/
theorem fatigueStep_mem {τ c a F M : ℝ} (hτ : 1 ≤ τ) (hc : 0 ≤ c) (ha : a ∈ Icc (0:ℝ) 1)
    (hM : c * τ ≤ M) (hF : F ∈ Icc 0 M) : fatigueStep τ c a F ∈ Icc 0 M := by
  obtain ⟨hq0, hq1⟩ := fatigue_q hτ
  have hτ0 : 0 < τ := by linarith
  have hc' : c = (1 - (1 - 1 / τ)) * (c * τ) := by field_simp; ring
  unfold fatigueStep
  refine ⟨by nlinarith [mul_nonneg hF.1 hq0, mul_nonneg hc ha.1], ?_⟩
  have e1 : F * (1 - 1 / τ) ≤ M * (1 - 1 / τ) := mul_le_mul_of_nonneg_right hF.2 hq0
  have e2 : c * a ≤ c := by nlinarith [ha.2]
  have e3 : c ≤ (1 - (1 - 1 / τ)) * M := by
    rw [hc']; exact mul_le_mul_of_nonneg_left hM (by linarith)
  nlinarith

/-- A calendar decay `F ← q·F`, `q ∈ [0,1]`, also preserves `[0, M]`. -/
theorem decay_mem {q F M : ℝ} (hq : q ∈ Icc (0:ℝ) 1) (hF : F ∈ Icc 0 M) :
    q * F ∈ Icc 0 M :=
  ⟨mul_nonneg hq.1 hF.1, by nlinarith [hq.1, hq.2, hF.1, hF.2]⟩

/-- **T3 (fatigue, one quantity).** For one unit's F obeying the coded recursion with firings
`a n ∈ [0,1]` (in particular `a n ∈ {0,1}`), `τ ≥ 1`, `c ≥ 0`, `F 0 ≥ 0`:
`0 ≤ F n ≤ max (F 0) (c·τ)` for every `n`. -/
theorem fatigue_bounded {τ c : ℝ} (hτ : 1 ≤ τ) (hc : 0 ≤ c) (a F : ℕ → ℝ)
    (ha : ∀ n, a n ∈ Icc (0:ℝ) 1) (hF0 : 0 ≤ F 0)
    (hstep : ∀ n, F (n + 1) = fatigueStep τ c (a n) (F n)) :
    ∀ n, F n ∈ Icc 0 (max (F 0) (c * τ)) := by
  intro n
  induction n with
  | zero => exact ⟨hF0, le_max_left _ _⟩
  | succ n ih => rw [hstep]; exact fatigueStep_mem hτ hc (ha n) (le_max_right _ _) ih

/-- **T3 (fatigue, one quantity, with calendar windows interleaved).** If each step is either a
coded moment step or a decay by some `q ∈ [0,1]` (as `calendar_relax` does with
`q = (1 − 1/τ_cal)^dt`), the same invariant holds. -/
theorem fatigue_bounded_interleaved {τ c : ℝ} (hτ : 1 ≤ τ) (hc : 0 ≤ c) (a F : ℕ → ℝ)
    (ha : ∀ n, a n ∈ Icc (0:ℝ) 1) (hF0 : 0 ≤ F 0)
    (hstep : ∀ n, F (n + 1) = fatigueStep τ c (a n) (F n) ∨
      ∃ q ∈ Icc (0:ℝ) 1, F (n + 1) = q * F n) :
    ∀ n, F n ∈ Icc 0 (max (F 0) (c * τ)) := by
  intro n
  induction n with
  | zero => exact ⟨hF0, le_max_left _ _⟩
  | succ n ih =>
    rcases hstep n with h | ⟨q, hq, h⟩
    · rw [h]; exact fatigueStep_mem hτ hc (ha n) (le_max_right _ _) ih
    · rw [h]; exact decay_mem hq ih

/-- ADDED encoding, FAITHFUL to the refractory lines of `step`, for one unit: given the firing decision `d` (the
threshold test at β = ∞, or the random draw at finite β), a unit fires only if
its count is 0; firing sets the count to `R`, otherwise it falls by one, floored
at 0 (ℕ subtraction is `max(0, r − 1)`). Returns (fired, new count). -/
def refStep (R : ℕ) (d : Bool) (r : ℕ) : Bool × ℕ :=
  if r = 0 ∧ d = true then (true, R) else (false, r - 1)

/-- ADDED encoding: one unit's refractory record under an arbitrary decision stream `d n`. Tied to `lawStep` by `lawStep_ref_le` and E1, not by this structure. -/
structure RefTraj (R : ℕ) (d : ℕ → Bool) (fired : ℕ → Bool) (r : ℕ → ℕ) : Prop where
  step : ∀ n, (fired (n + 1), r (n + 1)) = refStep R (d n) (r n)

theorem refStep_snd_le {R : ℕ} {d : Bool} {r : ℕ} (hr : r ≤ R) : (refStep R d r).2 ≤ R := by
  unfold refStep; split_ifs
  · simp
  · simp; omega

/-- **T3 (refractory range).** The count stays in {0..R}. -/
theorem RefTraj.le {R : ℕ} {d fired : ℕ → Bool} {r : ℕ → ℕ} (h : RefTraj R d fired r)
    (h0 : r 0 ≤ R) : ∀ n, r n ≤ R := by
  intro n
  induction n with
  | zero => exact h0
  | succ n ih =>
    have := congrArg Prod.snd (h.step n)
    simp only at this
    rw [this]; exact refStep_snd_le ih

theorem RefTraj.fired_count {R : ℕ} {d fired : ℕ → Bool} {r : ℕ → ℕ} (h : RefTraj R d fired r)
    {n : ℕ} (hf : fired (n + 1) = true) : r (n + 1) = R ∧ r n = 0 := by
  have h1 := h.step n
  unfold refStep at h1
  split_ifs at h1 with hc
  · simp only [Prod.mk.injEq] at h1; exact ⟨h1.2, hc.1⟩
  · simp only [Prod.mk.injEq] at h1; rw [hf] at h1; exact absurd h1.1 (by decide)

theorem RefTraj.count_after {R : ℕ} {d fired : ℕ → Bool} {r : ℕ → ℕ} (h : RefTraj R d fired r)
    {m : ℕ} (hf : fired (m + 1) = true) : ∀ k, k ≤ R → r (m + 1 + k) = R - k := by
  intro k
  induction k with
  | zero => intro _; simpa using (h.fired_count hf).1
  | succ k ih =>
    intro hk
    have hr := ih (by omega)
    have h1 := h.step (m + 1 + k)
    unfold refStep at h1
    rw [show m + 1 + (k + 1) = m + 1 + k + 1 by ring]
    split_ifs at h1 with hc
    · omega
    · simp only [Prod.mk.injEq] at h1; rw [h1.2, hr]; omega

/-- **T3 (refractory silence).** A unit that fired at moment `m + 1` cannot fire
at moments `m + 1 + k` for `1 ≤ k ≤ R`, whatever the decisions. -/
theorem RefTraj.silent {R : ℕ} {d fired : ℕ → Bool} {r : ℕ → ℕ} (h : RefTraj R d fired r)
    {m : ℕ} (hf : fired (m + 1) = true) {k : ℕ} (hk1 : 1 ≤ k) (hkR : k ≤ R) :
    fired (m + 1 + k) = false := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  have hr := h.count_after hf j (by omega)
  have h1 := h.step (m + 1 + j)
  unfold refStep at h1
  split_ifs at h1 with hc
  · omega
  · simp only [Prod.mk.injEq] at h1
    rw [show m + 1 + (j + 1) = m + 1 + j + 1 by ring]; exact h1.1

/-- The bound is sharp: after `R` moments the count is 0, so the unit fires at
moment `m + 1 + R + 1` if the decision there is to fire. -/
theorem RefTraj.can_fire_again {R : ℕ} {d fired : ℕ → Bool} {r : ℕ → ℕ}
    (h : RefTraj R d fired r) {m : ℕ} (hf : fired (m + 1) = true)
    (hd : d (m + 1 + R) = true) : fired (m + 1 + R + 1) = true := by
  have hr := h.count_after hf R le_rfl
  simp only [Nat.sub_self] at hr
  have h1 := h.step (m + 1 + R)
  unfold refStep at h1
  simp only [hr, hd, and_self, ↓reduceIte, Prod.mk.injEq] at h1; exact h1.1

/-! ## T4. The share "ratchet" (AUDIT §4.5) -/

section Ratchet

variable {F : Type*} [DecidableEq F] (rests : F → F → Prop) [DecidableRel rests]

/-- ADDED ENCODING (not in the Python): `share S f = |{g ∈ S : g rests on f}| / |S|`
(in ℚ; 0 for empty `S`), for an abstract relation `rests`. The source's
y = 2m/M − 1 is a monotone transform of this. Not Obelisk's interior share. -/
def share (S : Finset F) (f : F) : ℚ :=
  ((S.filter (fun g => rests g f)).card : ℚ) / S.card

variable {rests}

/-- Inserting a fact that does not rest on `f`: `m/M` becomes `m/(M+1)`. -/
theorem share_insert_not (S : Finset F) {f g : F} (hg : g ∉ S) (hgf : ¬ rests g f) :
    share rests (insert g S) f =
      ((S.filter (fun h => rests h f)).card : ℚ) / (S.card + 1) := by
  unfold share
  simp only [Finset.filter_insert, hgf, ↓reduceIte]
  rw [Finset.card_insert_of_notMem hg]
  push_cast; ring

/-- Inserting a fact that rests on `f`: `m/M` becomes `(m+1)/(M+1)`. -/
theorem share_insert_rests (S : Finset F) {f g : F} (hg : g ∉ S) (hgf : rests g f) :
    share rests (insert g S) f =
      (((S.filter (fun h => rests h f)).card : ℚ) + 1) / (S.card + 1) := by
  unfold share
  have : g ∉ S.filter (fun h => rests h f) := fun h => hg (Finset.mem_filter.1 h).1
  simp only [Finset.filter_insert, hgf, ↓reduceIte]
  rw [Finset.card_insert_of_notMem this, Finset.card_insert_of_notMem hg]
  push_cast; ring

/-- **T4 (a).** A new fact that does not rest on `f` strictly lowers a positive share. -/
theorem share_insert_not_lt (S : Finset F) {f g : F} (hg : g ∉ S) (hgf : ¬ rests g f)
    (hpos : 0 < share rests S f) : share rests (insert g S) f < share rests S f := by
  rw [share_insert_not S hg hgf]
  unfold share at hpos ⊢
  have hM : (0:ℚ) < S.card := by
    rcases Nat.eq_zero_or_pos S.card with h | h
    · rw [h] at hpos; simp at hpos
    · exact_mod_cast h
  have hm : (0:ℚ) < (S.filter (fun h => rests h f)).card := by
    by_contra hc; rw [not_lt] at hc
    have : ((S.filter (fun h => rests h f)).card : ℚ) / S.card ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg hc hM.le
    linarith
  exact div_lt_div_of_pos_left hm hM (by linarith)

/-- **T4 (b).** A new fact that rests on `f` strictly raises the share unless it was
already 1 (here: unless every fact of `S` rests on `f`; for nonempty `S`). -/
theorem share_insert_rests_gt (S : Finset F) {f g : F} (hg : g ∉ S) (hgf : rests g f)
    (hlt : share rests S f < 1) : share rests S f < share rests (insert g S) f := by
  rw [share_insert_rests S hg hgf]
  unfold share at hlt ⊢
  have hmM : ((S.filter (fun h => rests h f)).card : ℚ) ≤ S.card := by
    exact_mod_cast Finset.card_filter_le _ _
  have hm0 : (0:ℚ) ≤ (S.filter (fun h => rests h f)).card := by positivity
  rcases Nat.eq_zero_or_pos S.card with h0 | h0
  · have hm : (S.filter (fun h => rests h f)).card = 0 :=
      Nat.eq_zero_of_le_zero (h0 ▸ Finset.card_filter_le _ _)
    rw [h0, hm]; norm_num
  · have hM : (0:ℚ) < S.card := by exact_mod_cast h0
    rw [div_lt_div_iff₀ hM (by linarith)]
    have : ((S.filter (fun h => rests h f)).card : ℚ) < S.card := by
      by_contra hc
      have he : ((S.filter (fun h => rests h f)).card : ℚ) = S.card := le_antisymm hmM (not_lt.1 hc)
      rw [he, div_self hM.ne'] at hlt; exact lt_irrefl _ hlt
    nlinarith

/-- When the share is already 1 (all of nonempty `S` rests on `f`), inserting a fact
resting on `f` keeps it at 1. -/
theorem share_insert_rests_eq_one (S : Finset F) {f g : F} (hg : g ∉ S) (hgf : rests g f)
    (h1 : share rests S f = 1) : share rests (insert g S) f = 1 := by
  rw [share_insert_rests S hg hgf]
  unfold share at h1
  have hM : (S.card : ℚ) ≠ 0 := by
    intro h; rw [h, div_zero] at h1; exact zero_ne_one h1
  rw [div_eq_one_iff_eq hM] at h1
  rw [h1, div_self]; positivity

omit [DecidableEq F] in
/-- **T4 (c), the vertical half.** Under transitivity, if `g` rests on `f` then
`share S g ≤ share S f`. -/
theorem share_mono [IsTrans F rests] (S : Finset F) {f g : F} (hgf : rests g f) :
    share rests S g ≤ share rests S f := by
  unfold share
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  exact_mod_cast Finset.card_le_card (fun x hx => by
    rw [Finset.mem_filter] at hx ⊢; exact ⟨hx.1, _root_.trans hx.2 hgf⟩)

end Ratchet

/-- **T4 (not a ratchet), concrete.** With `rests = (· = ·)` on `Fin 2`, the share of
fact 0 in {0} is 1 and falls to 1/2 when fact 1 is registered. -/
theorem share_not_ratchet :
    share (fun a b : Fin 2 => a = b) {0} 0 = 1 ∧
    share (fun a b : Fin 2 => a = b) (insert 1 {0}) 0 = 1 / 2 := by
  have h1 : ({0} : Finset (Fin 2)).filter (fun g => g = 0) = {0} := by decide
  have h2 : (insert 1 {0} : Finset (Fin 2)).filter (fun g => g = 0) = {0} := by decide
  have h3 : (insert 1 {0} : Finset (Fin 2)).card = 2 := by decide
  refine ⟨?_, ?_⟩
  · unfold share; rw [h1]; simp
  · unfold share; rw [h2, h3]; simp

/-! ## T5. Theorem 1's algebra (PROOF-DYNAMICS §2) -/

/-- ADDED encoding (PROOF-DYNAMICS Thm 1; not about the coded field). The compass arrow of part `j` in loop order E = 0, S = 1, I = 2, O = 3:
`u_j = (−i)^j`, so E = 1, S = −i, I = −1, O = i (the source's convention). -/
noncomputable def arrow (j : Fin 4) : ℂ := (-Complex.I) ^ (j : ℕ)

/-- ADDED encoding: the chain's compass lean `ℓ(p) = Σ_j p_j u_j = (p_E − p_I) + i (p_O − p_S)`
of a 4-state probability vector. Named `chainLean` so as not to be confused
with a cell's lean (distance from the axis) elsewhere. -/
noncomputable def chainLean (p : Fin 4 → ℝ) : ℂ := ∑ j, (p j : ℂ) * arrow j

theorem chainLean_eq (p : Fin 4 → ℝ) :
    chainLean p = ((p 0 - p 2 : ℝ) : ℂ) + Complex.I * ((p 3 - p 1 : ℝ) : ℂ) := by
  simp only [chainLean, arrow, Fin.sum_univ_four]
  push_cast
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two]
  have h3 : ((3 : Fin 4) : ℕ) = 3 := rfl
  rw [h3]
  ring_nf
  simp only [Complex.I_sq, Complex.I_pow_three]
  ring

/-- ADDED encoding of PROOF-DYNAMICS Thm 1's circulant rate law (not the coded field): forward along the loop (j → j+1) at `kp`, back
(j → j−1) at `km`: `(Q p)_j = kp·p_{j−1} + km·p_{j+1} − (kp + km)·p_j`. -/
def rateQ (kp km : ℝ) (p : Fin 4 → ℝ) (j : Fin 4) : ℝ :=
  kp * p (j - 1) + km * p (j + 1) - (kp + km) * p j

/-- **T5.** `ℓ(Q p) = −((k⁺ + k⁻) + i(k⁺ − k⁻))·ℓ(p)`. -/
theorem chainLean_rateQ (kp km : ℝ) (p : Fin 4 → ℝ) :
    chainLean (rateQ kp km p) = -(((kp + km : ℝ) : ℂ) + Complex.I * ((kp - km : ℝ) : ℂ)) * chainLean p := by
  rw [chainLean_eq, chainLean_eq]
  simp only [rateQ]
  have e1 : (0 : Fin 4) - 1 = 3 := by decide
  have e2 : (0 : Fin 4) + 1 = 1 := by decide
  have e3 : (2 : Fin 4) - 1 = 1 := by decide
  have e4 : (2 : Fin 4) + 1 = 3 := by decide
  have e5 : (3 : Fin 4) - 1 = 2 := by decide
  have e6 : (3 : Fin 4) + 1 = 0 := by decide
  have e7 : (1 : Fin 4) - 1 = 0 := by decide
  have e8 : (1 : Fin 4) + 1 = 2 := by decide
  rw [e1, e2, e3, e4, e5, e6, e7, e8]
  push_cast
  ring_nf
  simp only [Complex.I_sq]
  ring

/-- **T5 (ODE corollary).** If `p' = Q p` then `ℓ' = −((k⁺+k⁻) + i(k⁺−k⁻))·ℓ`. -/
theorem chainLean_hasDerivAt (kp km : ℝ) (p : ℝ → Fin 4 → ℝ) (s : ℝ)
    (hp : ∀ j, HasDerivAt (fun t => p t j) (rateQ kp km (p s) j) s) :
    HasDerivAt (fun t => chainLean (p t))
      (-(((kp + km : ℝ) : ℂ) + Complex.I * ((kp - km : ℝ) : ℂ)) * chainLean (p s)) s := by
  rw [← chainLean_rateQ]
  unfold chainLean
  have : ∀ j ∈ (Finset.univ : Finset (Fin 4)),
      HasDerivAt (fun t => ((p t j : ℝ) : ℂ) * arrow j)
        (((rateQ kp km (p s) j : ℝ) : ℂ) * arrow j) s :=
    fun j _ => ((hp j).ofReal_comp).mul_const (arrow j)
  have h := HasDerivAt.fun_sum this
  simpa using h

/-! ## T6. Mirror symmetry of the deterministic law at χ = 0

What is formalized: the one-moment update of `IntegratedField.step` at β = ∞
(`beta=None`: fire iff margin ≥ 0) with one nearest-neighbour link of weights
`wf`, `wb`; endogenous persuadability in close-then-open order with the
multiplicative excitation; two species M and K; refractoriness; fatigue;
`register_unpersuadable=True`; the order read retarded by ring distance.
Per-cell θ, G, π₀ and an arbitrary gate are parameters.

The mirror theorems additionally assume χ = 0 (`wf = wb`). The Python default is
χ = 0.5, so they are about a non-default configuration. They also assume θ, G,
π₀ are mirror-symmetric: true for the scalar defaults; for quadrant values
(Ruling 3) the declared quadrants are symmetric about `j ↦ −1 − j`, not `j ↦ −j`,
and the mirror also needs equal input and output values.

Not formalized: finite β (the noisy law and the source's ensemble statement),
the clock and calendar relaxation, longer links (Ruling 4),
`register_unpersuadable=False`.

The reflection is `j ↦ c − j` for any `c`: `c = 2t` is Proposition 2's mirror
about cell `t`, `c = −1` is the half-cell mirror of "Fix 2". A single-cell
trigger is symmetric under `c = 0` (at cell 0) but not under `c = −1`, which
needs a symmetric pair of cells. -/

/-- ADDED encoding, FAITHFUL: the two species, movement and counter. -/
inductive Sp | M | K
  deriving DecidableEq

/-- ADDED encoding: parameters of the deterministic integrated law with one
nearest-neighbour link. `wf = w(1 + χ)`, `wb = w(1 − χ)`. SIMPLIFIED: no β,
no clock or calendar constants, no longer links, one gate function. -/
structure LawParams (N : ℕ) where
  g : ℝ → ℝ → ℝ
  wf : ℝ
  wb : ℝ
  kE : ℝ
  kK : ℝ
  kMK : ℝ
  κπ : ℝ
  α : ℝ
  γ : ℝ
  lam : ℝ
  τ : ℝ
  φ : ℝ
  R : ℕ
  θ : ZMod N → ℝ
  G : ZMod N → ℝ
  π₀ : ZMod N → ℝ

/-- ADDED encoding, FAITHFUL: the per-cell state (`a`, `ref`, `F`, endogenous `pi`). Activity is real-valued; the law keeps it in {0,1} (E1). -/
structure LawState (N : ℕ) where
  a : Sp → ZMod N → ℝ
  ref : Sp → ZMod N → ℕ
  F : Sp → ZMod N → ℝ
  pi : ZMod N → ℝ

/-- ADDED encoding: what a moment's decisions read besides the state: newly read order content
(`n_all`, `n_M`, `n_K`) and the outside amplitude into each species (trigger plus
events). -/
structure LawInput (N : ℕ) where
  nAll : ZMod N → ℝ
  nM : ZMod N → ℝ
  nK : ZMod N → ℝ
  ext : Sp → ZMod N → ℝ

variable {N : ℕ}

/-- ADDED encoding, FAITHFUL to `lit_neighbours` for the single link (UNGATED). Lit units of either species among the two neighbours (`lit_neighbours` with
the default link; the link counts only when its weight is nonzero). -/
noncomputable def litN (P : LawParams N) (x : LawState N) (i : ZMod N) : ℝ :=
  if P.wf = 0 ∧ P.wb = 0 then 0 else
    (x.a .M (i + 1) + x.a .M (i - 1)) + (x.a .K (i + 1) + x.a .K (i - 1))

/-- ADDED encoding, FAITHFUL to `update_pi` (close-then-open, multiplicative). -/
noncomputable def newPi (P : LawParams N) (x : LawState N) (I : LawInput N) (i : ZMod N) : ℝ :=
  piStep P.γ P.lam P.α (P.π₀ i) (x.F .M i + x.F .K i)
    (excitation (litN P x i) (I.ext .M i + I.ext .K i) P.κπ (I.nAll i)) (x.pi i)

/-- ADDED encoding, FAITHFUL to `IntegratedField.drive`: everything but exchange and load reaching species X at cell i. -/
def drive (P : LawParams N) (I : LawInput N) : Sp → ZMod N → ℝ
  | .M, i => P.kE * I.nAll i + P.kMK * I.nK i + I.ext .M i
  | .K, i => P.kK * I.nM i + I.ext .K i

/-- ADDED encoding, FAITHFUL to `IntegratedField.margin`, gates at the new persuadability. -/
noncomputable def margin (P : LawParams N) (x : LawState N) (I : LawInput N) (X : Sp)
    (i : ZMod N) : ℝ :=
  exchange P.g P.wf P.wb (newPi P x I) (x.a X) i + P.G i + newPi P x I i * drive P I X i
    - (P.θ i + x.F X i)

open Classical in
/-- ADDED encoding, SIMPLIFIED from `IntegratedField.step`: β = ∞ (fire iff margin
≥ 0), one nearest-neighbour link, endogenous π. The order within a moment is the
Python's. Dropped: noise, clock, calendar relaxation, links d > 1, exogenous π,
`register_unpersuadable=False`. -/
noncomputable def lawStep (P : LawParams N) (x : LawState N) (I : LawInput N) : LawState N where
  a X i := if x.ref X i = 0 ∧ 0 ≤ margin P x I X i then 1 else 0
  ref X i := if x.ref X i = 0 ∧ 0 ≤ margin P x I X i then P.R else x.ref X i - 1
  F X i := fatigueStep P.τ P.φ (x.a X i) (x.F X i)
  pi := newPi P x I

/-- ADDED encoding: the reflection `j ↦ c − j` on functions of a cell. -/
def rf {α : Type*} (c : ZMod N) (f : ZMod N → α) : ZMod N → α := fun i => f (c - i)

/-- ADDED encoding: reflect every per-cell field of a `LawParams`. -/
def LawParams.refl (c : ZMod N) (P : LawParams N) : LawParams N :=
  { P with θ := rf c P.θ, G := rf c P.G, π₀ := rf c P.π₀ }

/-- ADDED encoding: reflect every per-cell field of a `LawState`. -/
def LawState.refl (c : ZMod N) (x : LawState N) : LawState N :=
  ⟨fun X => rf c (x.a X), fun X => rf c (x.ref X), fun X => rf c (x.F X), rf c x.pi⟩

/-- ADDED encoding: reflect every per-cell field of a `LawInput`. -/
def LawInput.refl (c : ZMod N) (I : LawInput N) : LawInput N :=
  ⟨rf c I.nAll, rf c I.nM, rf c I.nK, fun X => rf c (I.ext X)⟩

lemma refl_add_one (c i : ZMod N) : c - (i + 1) = (c - i) - 1 := by ring
lemma refl_sub_one (c i : ZMod N) : c - (i - 1) = (c - i) + 1 := by ring

theorem litN_refl (c : ZMod N) (P : LawParams N) (x : LawState N) (i : ZMod N) :
    litN (P.refl c) (x.refl c) i = litN P x (c - i) := by
  simp only [litN, LawParams.refl, LawState.refl, rf, refl_add_one, refl_sub_one]
  split_ifs <;> ring

theorem newPi_refl (c : ZMod N) (P : LawParams N) (x : LawState N) (I : LawInput N) :
    newPi (P.refl c) (x.refl c) (I.refl c) = rf c (newPi P x I) := by
  funext i
  simp only [newPi, litN_refl, rf]
  rfl

/-- With equal forward and backward weights (χ = 0) and a symmetric gate, the exchange
commutes with the reflection. -/
theorem exchange_refl {g : ℝ → ℝ → ℝ} (hg : ∀ a b, g a b = g b a) (c : ZMod N) (w : ℝ)
    (p a : ZMod N → ℝ) (i : ZMod N) :
    exchange g w w (rf c p) (rf c a) i = exchange g w w p a (c - i) := by
  simp only [exchange, rf, refl_add_one, refl_sub_one]
  rw [hg (p (c - i)) (p (c - i - 1)), hg (p (c - i + 1)) (p (c - i))]
  ring

theorem drive_refl (c : ZMod N) (P : LawParams N) (I : LawInput N) (X : Sp) (i : ZMod N) :
    drive (P.refl c) (I.refl c) X i = drive P I X (c - i) := by
  cases X <;> rfl

theorem margin_refl {P : LawParams N} (hg : ∀ a b, P.g a b = P.g b a) (hw : P.wf = P.wb)
    (c : ZMod N)
    (x : LawState N) (I : LawInput N) (X : Sp) (i : ZMod N) :
    margin (P.refl c) (x.refl c) (I.refl c) X i = margin P x I X (c - i) := by
  simp only [margin, newPi_refl, drive_refl]
  have : (x.refl c).a X = rf c (x.a X) := rfl
  rw [this]
  have hg' : ∀ a b, (P.refl c).g a b = (P.refl c).g b a := hg
  rw [show (P.refl c).g = P.g from rfl, show (P.refl c).wf = P.wf from rfl,
    show (P.refl c).wb = P.wb from rfl, ← hw, exchange_refl hg c P.wf]
  rfl

/-- **T6 (one moment; scope in the header).** At χ = 0 (NOT the Python default 0.5), with a symmetric gate, the noise-free, nearest-neighbour
one-moment update commutes with every reflection `j ↦ c − j`. -/
theorem lawStep_refl {P : LawParams N} (hg : ∀ a b, P.g a b = P.g b a) (hw : P.wf = P.wb)
    (c : ZMod N)
    (x : LawState N) (I : LawInput N) :
    lawStep (P.refl c) (x.refl c) (I.refl c) = (lawStep P x I).refl c := by
  have hm := margin_refl hg hw c x I
  simp only [LawState.refl] at hm
  simp only [lawStep, LawState.refl, LawState.mk.injEq]
  refine ⟨?_, ?_, ?_, ?_⟩
  · funext X i; simp only [rf, hm]
  · funext X i; simp only [rf, hm]; rfl
  · funext X i; rfl
  · exact newPi_refl c P x I

/-! ### The retarded read -/

/-- ADDED encoding, FAITHFUL to `field_law.ring_dist`. -/
def ringDist (i j : ZMod N) : ℕ := min (i - j).val (j - i).val

theorem ringDist_refl (c i j : ZMod N) : ringDist (c - i) (c - j) = ringDist i j := by
  unfold ringDist
  rw [show c - i - (c - j) = j - i by ring, show c - j - (c - i) = i - j by ring, min_comm]

/-- ADDED encoding, FAITHFUL to `Order.cum`: `C_j(u) = Σ_{v ≤ u} dep v j`. -/
def cum (dep : ℕ → ZMod N → ℝ) (u : ℕ) (j : ZMod N) : ℝ :=
  ∑ v ∈ Finset.range (u + 1), dep v j

/-- ADDED encoding, FAITHFUL to `Order.read`: what cell `i` has read by moment `s`,
`Q + Σ_j C_j(s − d(i,j))`, terms with negative argument omitted. -/
noncomputable def readR [NeZero N] (Q : ℝ) (dep : ℕ → ZMod N → ℝ) (i : ZMod N) (s : ℕ) : ℝ :=
  Q + ∑ j, if ringDist i j ≤ s then cum dep (s - ringDist i j) j else 0

/-- If every deposit up to moment `s` is mirror-symmetric, so is the read at `s`. -/
theorem readR_refl [NeZero N] (c : ZMod N) (Q : ℝ) (dep : ℕ → ZMod N → ℝ) (s : ℕ)
    (hdep : ∀ v ≤ s, ∀ j, dep v (c - j) = dep v j) (i : ZMod N) :
    readR Q dep (c - i) s = readR Q dep i s := by
  unfold readR
  congr 1
  let e : ZMod N ≃ ZMod N :=
    ⟨fun j => c - j, fun j => c - j, fun j => by simp, fun j => by simp⟩
  rw [← e.sum_comp]
  apply Finset.sum_congr rfl
  intro j _
  show (if ringDist (c - i) (c - j) ≤ s then cum dep (s - ringDist (c - i) (c - j)) (c - j)
      else 0) = _
  rw [ringDist_refl]
  split_ifs with h
  · unfold cum
    apply Finset.sum_congr rfl
    intro v hv
    exact hdep v (by simp at hv; omega) j
  · rfl

/-! ### The whole deterministic trajectory -/

/-- ADDED encoding, FAITHFUL (`register_unpersuadable=True`). Deposits at moment `u`: none at moment 0, and every firing of species `X`
at moment `u ≥ 1` (`register_unpersuadable=True`). -/
def depX (S : ℕ → LawState N) (X : Sp) (u : ℕ) : ZMod N → ℝ :=
  if u = 0 then 0 else (S u).a X

/-- ADDED encoding, FAITHFUL: deposits under the tag "all" (M + K). -/
def depAll (S : ℕ → LawState N) (u : ℕ) : ZMod N → ℝ :=
  if u = 0 then 0 else (S u).a .M + (S u).a .K

/-- ADDED encoding, FAITHFUL. Newly read: read at `s` minus read at `s − 1`, with the code's initial
`read_prev` (`Q_A` for "all", `0` for M and K). -/
noncomputable def newRead [NeZero N] (Q : ℝ) (dep : ℕ → ZMod N → ℝ) (s : ℕ) (i : ZMod N) : ℝ :=
  readR Q dep i s - (if s = 0 then Q else readR Q dep i (s - 1))

/-- ADDED encoding, FAITHFUL: the inputs of moment `s` computed from the trajectory so far. -/
noncomputable def lawInputs [NeZero N] (QA : ℝ) (ext : ℕ → Sp → ZMod N → ℝ)
    (S : ℕ → LawState N) (s : ℕ) : LawInput N :=
  ⟨newRead QA (depAll S) s, newRead 0 (depX S .M) s, newRead 0 (depX S .K) s, ext s⟩

/-- ADDED encoding, FAITHFUL to the recursion of `step` (scope of `lawStep`). One
generalisation: any start `S 0` is allowed, while the Python starts quiet.
Existence and uniqueness: E2. -/
def IsLawTraj [NeZero N] (P : LawParams N) (QA : ℝ) (ext : ℕ → Sp → ZMod N → ℝ)
    (S : ℕ → LawState N) : Prop :=
  ∀ s, S (s + 1) = lawStep P (S s) (lawInputs QA ext S s)

lemma newRead_refl [NeZero N] (c : ZMod N) (Q : ℝ) (dep : ℕ → ZMod N → ℝ) (s : ℕ)
    (hdep : ∀ v ≤ s, ∀ j, dep v (c - j) = dep v j) :
    rf c (newRead Q dep s) = newRead Q dep s := by
  funext i
  simp only [rf, newRead]
  rw [readR_refl c Q dep s hdep]
  split_ifs
  · rfl
  · rw [readR_refl c Q dep (s - 1) (fun v hv => hdep v (by omega))]

/-- **T6 (deterministic analogue of Proposition 2; scope in the header).** The source's
Proposition 2 is an ensemble statement at finite β, NOT proved here. This is the
noise-free, nearest-neighbour law at χ = 0 (`hw : wf = wb`; the Python default
is χ = 0.5), with a symmetric gate,
mirror-symmetric per-cell constants θ, G, π₀, a mirror-symmetric start and
mirror-symmetric outside inputs at every moment, every state of the trajectory
is mirror-symmetric about `j ↦ c − j`. -/
theorem lawTraj_symmetric [NeZero N] {P : LawParams N} (hg : ∀ a b, P.g a b = P.g b a)
    (hw : P.wf = P.wb) (c : ZMod N) (hP : P.refl c = P) {QA : ℝ} {ext : ℕ → Sp → ZMod N → ℝ}
    (hext : ∀ s X, rf c (ext s X) = ext s X) {S : ℕ → LawState N}
    (hS : IsLawTraj P QA ext S) (h0 : (S 0).refl c = S 0) :
    ∀ n, (S n).refl c = S n := by
  have key : ∀ n, ∀ u ≤ n, (S u).refl c = S u := by
    intro n
    induction n with
    | zero => intro u hu; rw [Nat.le_zero.1 hu]; exact h0
    | succ n ih =>
      intro u hu
      rcases Nat.lt_or_eq_of_le hu with hlt | rfl
      · exact ih u (by omega)
      · have hsymA : ∀ v ≤ n, ∀ X j, (S v).a X (c - j) = (S v).a X j := by
          intro v hv X j
          have := congrArg (fun y => y.a X j) (ih v hv)
          simpa [LawState.refl, rf] using this
        have hdX : ∀ X, ∀ v ≤ n, ∀ j, depX S X v (c - j) = depX S X v j := by
          intro X v hv j; unfold depX; split_ifs
          · rfl
          · exact hsymA v hv X j
        have hdA : ∀ v ≤ n, ∀ j, depAll S v (c - j) = depAll S v j := by
          intro v hv j; unfold depAll; split_ifs
          · rfl
          · simp only [Pi.add_apply]; rw [hsymA v hv .M j, hsymA v hv .K j]
        have hI : (lawInputs QA ext S n).refl c = lawInputs QA ext S n := by
          simp only [lawInputs, LawInput.refl, LawInput.mk.injEq]
          refine ⟨newRead_refl c _ _ n hdA, newRead_refl c _ _ n (hdX .M),
            newRead_refl c _ _ n (hdX .K), ?_⟩
          funext X; exact hext n X
        rw [hS n, ← lawStep_refl hg hw c, hP, ih n le_rfl, hI]
  exact fun n => key n n le_rfl

/-- ADDED ENCODING (not in the Python): the spatial flow `Σ_j a_j (a'_{j−1} − a'_{j+1})` of Proposition 2's statement. -/
noncomputable def flow [NeZero N] (a a' : ZMod N → ℝ) : ℝ :=
  ∑ j, a j * (a' (j - 1) - a' (j + 1))

/-- Mirror-symmetric (about `j ↦ −j`) activity at two moments has zero flow. -/
theorem flow_eq_zero_of_symm [NeZero N] (a a' : ZMod N → ℝ) (ha : rf 0 a = a)
    (ha' : rf 0 a' = a') : flow a a' = 0 := by
  have hA : ∀ j, a (-j) = a j := fun j => by
    simpa [rf] using congrFun ha j
  have hA' : ∀ j, a' (-j) = a' j := fun j => by
    simpa [rf] using congrFun ha' j
  have h : flow a a' = -flow a a' := by
    unfold flow
    calc ∑ j, a j * (a' (j - 1) - a' (j + 1))
        = ∑ j, a (-j) * (a' (-j - 1) - a' (-j + 1)) :=
          (Equiv.sum_comp (Equiv.neg (ZMod N)) (fun j => a j * (a' (j - 1) - a' (j + 1)))).symm
      _ = ∑ j, -(a j * (a' (j - 1) - a' (j + 1))) := by
          apply Finset.sum_congr rfl
          intro j _
          rw [show -j - 1 = -(j + 1) by ring, show -j + 1 = -(j - 1) by ring, hA, hA', hA']
          ring
      _ = -∑ j, a j * (a' (j - 1) - a' (j + 1)) := Finset.sum_neg_distrib _
  linarith

/-- **T6 (zero flow).** This adds nothing dynamical: it is the symmetry of `lawTraj_symmetric` plus an algebraic identity. Along a trajectory as in `lawTraj_symmetric` with the mirror
`j ↦ −j`, each species' flow between consecutive moments is exactly 0. -/
theorem lawTraj_flow_zero [NeZero N] {P : LawParams N} (hg : ∀ a b, P.g a b = P.g b a)
    (hw : P.wf = P.wb) (hP : P.refl 0 = P) {QA : ℝ} {ext : ℕ → Sp → ZMod N → ℝ}
    (hext : ∀ s X, rf 0 (ext s X) = ext s X) {S : ℕ → LawState N}
    (hS : IsLawTraj P QA ext S) (h0 : (S 0).refl 0 = S 0) (s : ℕ) (X : Sp) :
    flow ((S s).a X) ((S (s + 1)).a X) = 0 := by
  have hs := lawTraj_symmetric hg hw 0 hP hext hS h0
  apply flow_eq_zero_of_symm
  · exact congrArg (fun y => y.a X) (hs s)
  · exact congrArg (fun y => y.a X) (hs (s + 1))

/-- The symmetry hypothesis on the per-cell constants is needed: a law whose
threshold is not mirror-symmetric need not commute with the mirror. Here, on 3
cells, from a quiet, fully persuadable state with the same outside input 1 into M
at every cell (a mirror-symmetric input), threshold 0 at cell 1 and 2 elsewhere:
cell 1 fires and its mirror image, cell 2, does not. -/
theorem lawStep_asymmetric_threshold :
    ∃ (P : LawParams 3) (x : LawState 3) (I : LawInput 3),
      (P.refl 0).θ ≠ P.θ ∧ (lawStep P x I).a .M 1 ≠ (lawStep P x I).a .M (0 - 1) := by
  refine ⟨⟨productGate, 1, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0,
    fun k => if k = 1 then 0 else 2, fun _ => 0, fun _ => 1⟩,
    ⟨fun _ _ => 0, fun _ _ => 0, fun _ _ => 0, fun _ => 1⟩,
    ⟨fun _ => 0, fun _ => 0, fun _ => 0, fun X k => if X = .M then 1 else 0⟩, ?_, ?_⟩
  · intro h
    have := congrFun h 1
    simp only [LawParams.refl, rf] at this
    have e : (0 : ZMod 3) - 1 = 2 := by decide
    rw [e] at this
    simp at this
    exact absurd this (by decide)
  · have e : (0 : ZMod 3) - 1 = 2 := by decide
    rw [e]
    simp only [lawStep, margin, exchange, drive, newPi, piStep, excitation, litN]
    have h21 : (2 : ZMod 3) ≠ 1 := by decide
    norm_num [h21]

/-! ## E1. The one-step invariants chained along a whole trajectory

ADDED encodings: `LawAdmissible`, `StartAdmissible`. Hypotheses are the least
the proofs need. Admissible parameters: π₀ ∈ [0,1], λ ∈ [0,1], γ, α, κ_π, φ ≥ 0,
τ ≥ 1. Admissible start: π ∈ [0,1], a ∈ [0,1], F ≥ 0, counts ≤ R. The Python
starts at a = 0, count 0, F = 0, π = π₀, which is admissible when π₀ ∈ [0,1].
E ≥ 0 is DERIVED, given one further hypothesis the code does not enforce: every
outside amplitude (trigger and events) is ≥ 0. `piStep_neg_excitation_escapes`
shows why it is needed: a negative amplitude can push π below 0. -/

/-- ADDED: admissible parameters for the invariants. -/
structure LawAdmissible (P : LawParams N) : Prop where
  π₀_mem : ∀ i, P.π₀ i ∈ Icc (0:ℝ) 1
  lam_mem : P.lam ∈ Icc (0:ℝ) 1
  γ_nonneg : 0 ≤ P.γ
  α_nonneg : 0 ≤ P.α
  κπ_nonneg : 0 ≤ P.κπ
  φ_nonneg : 0 ≤ P.φ
  τ_ge : 1 ≤ P.τ

/-- ADDED: an admissible start state. -/
structure StartAdmissible (P : LawParams N) (x : LawState N) : Prop where
  pi_mem : ∀ i, x.pi i ∈ Icc (0:ℝ) 1
  a_mem : ∀ X i, x.a X i ∈ Icc (0:ℝ) 1
  F_nonneg : ∀ X i, 0 ≤ x.F X i
  ref_le : ∀ X i, x.ref X i ≤ P.R

theorem lawStep_a_mem (P : LawParams N) (x : LawState N) (I : LawInput N) (X : Sp)
    (i : ZMod N) : (lawStep P x I).a X i ∈ Icc (0:ℝ) 1 := by
  simp only [lawStep]; split_ifs <;> norm_num

theorem lawStep_ref_le (P : LawParams N) (x : LawState N) (I : LawInput N) (X : Sp)
    (i : ZMod N) (h : x.ref X i ≤ P.R) : (lawStep P x I).ref X i ≤ P.R := by
  simp only [lawStep]; split_ifs
  · exact le_rfl
  · omega

theorem litN_nonneg (P : LawParams N) (x : LawState N) (i : ZMod N)
    (ha : ∀ X j, 0 ≤ x.a X j) : 0 ≤ litN P x i := by
  unfold litN; split_ifs
  · exact le_rfl
  · have := ha .M (i + 1); have := ha .M (i - 1); have := ha .K (i + 1); have := ha .K (i - 1)
    linarith

lemma cum_nonneg {dep : ℕ → ZMod N → ℝ} (hdep : ∀ v j, 0 ≤ dep v j) (u : ℕ) (j : ZMod N) :
    0 ≤ cum dep u j :=
  Finset.sum_nonneg (fun v _ => hdep v j)

lemma cum_mono {dep : ℕ → ZMod N → ℝ} (hdep : ∀ v j, 0 ≤ dep v j) {u u' : ℕ} (h : u ≤ u')
    (j : ZMod N) : cum dep u j ≤ cum dep u' j :=
  Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_subset_range.2 (by omega))
    (fun v _ _ => hdep v j)

/-- With non-negative deposits the retarded read only grows (the order only gains). -/
theorem readR_le_succ [NeZero N] {dep : ℕ → ZMod N → ℝ} (hdep : ∀ v j, 0 ≤ dep v j)
    (Q : ℝ) (i : ZMod N) (s : ℕ) : readR Q dep i s ≤ readR Q dep i (s + 1) := by
  unfold readR
  apply add_le_add le_rfl
  apply Finset.sum_le_sum
  intro j _
  split_ifs with h1 h2 h2
  · exact cum_mono hdep (by omega) j
  · omega
  · exact cum_nonneg hdep _ j
  · exact le_rfl

/-- Newly read content is ≥ 0 when deposits are. -/
theorem newRead_nonneg [NeZero N] {dep : ℕ → ZMod N → ℝ} (hdep : ∀ v j, 0 ≤ dep v j)
    (Q : ℝ) (s : ℕ) (i : ZMod N) : 0 ≤ newRead Q dep s i := by
  unfold newRead
  split_ifs with hs
  · subst hs
    unfold readR
    have : 0 ≤ ∑ j, (if ringDist i j ≤ 0 then cum dep (0 - ringDist i j) j else 0) :=
      Finset.sum_nonneg (fun j _ => by split_ifs; exact cum_nonneg hdep _ j; exact le_rfl)
    linarith
  · obtain ⟨t, rfl⟩ : ∃ t, s = t + 1 := ⟨s - 1, by omega⟩
    have := readR_le_succ hdep Q i t
    simp only [Nat.add_sub_cancel]
    linarith

/-- Activity stays in [0,1] along any trajectory from a start with `a ∈ [0,1]`. -/
theorem lawTraj_a_mem [NeZero N] {P : LawParams N} {QA : ℝ} {ext : ℕ → Sp → ZMod N → ℝ}
    {S : ℕ → LawState N} (hS : IsLawTraj P QA ext S) (h0 : ∀ X i, (S 0).a X i ∈ Icc (0:ℝ) 1) :
    ∀ s X i, (S s).a X i ∈ Icc (0:ℝ) 1 := by
  intro s
  cases s with
  | zero => exact h0
  | succ s => intro X i; rw [hS s]; exact lawStep_a_mem _ _ _ X i

/-- **E1 (E ≥ 0, derived).** Along a trajectory from a start with `a ∈ [0,1]`, with
κ_π ≥ 0 and non-negative outside amplitudes, the excitation each cell reads at
each moment is ≥ 0. Deposits are the activities, hence ≥ 0; so newly read
content is ≥ 0 and the lit count is ≥ 0. -/
theorem lawTraj_excitation_nonneg [NeZero N] {P : LawParams N} {QA : ℝ}
    {ext : ℕ → Sp → ZMod N → ℝ} {S : ℕ → LawState N} (hS : IsLawTraj P QA ext S)
    (h0 : ∀ X i, (S 0).a X i ∈ Icc (0:ℝ) 1) (hκ : 0 ≤ P.κπ)
    (hext : ∀ s X i, 0 ≤ ext s X i) (s : ℕ) (i : ZMod N) :
    0 ≤ excitation (litN P (S s) i) ((lawInputs QA ext S s).ext .M i +
      (lawInputs QA ext S s).ext .K i) P.κπ ((lawInputs QA ext S s).nAll i) := by
  have ha := lawTraj_a_mem hS h0
  have hdep : ∀ v j, 0 ≤ depAll S v j := by
    intro v j; unfold depAll; split_ifs
    · exact le_rfl
    · simp only [Pi.add_apply]; linarith [(ha v .M j).1, (ha v .K j).1]
  apply excitation_nonneg _ hκ (newRead_nonneg hdep QA s i)
  have := litN_nonneg P (S s) i (fun X j => (ha s X j).1)
  show 0 ≤ litN P (S s) i + (ext s .M i + ext s .K i)
  linarith [hext s .M i, hext s .K i]

/-- **E1 (all invariants along a trajectory).** For admissible parameters, an
admissible start and non-negative outside amplitudes, at every moment `s`: every
π lies in [0,1], every activity in [0,1], every refractory count is ≤ R, and
every fatigue lies in [0, max(F₀, φ·τ)] for that unit's own F₀.
Activity is real-valued here and shown to lie in [0,1]; the code's {0,1} is the
special case reached after the first moment. The hypothesis `hext` (every
outside amplitude ≥ 0) is NOT enforced by the code, which accepts negative
amplitudes; without it E, and then π, can leave range
(`piStep_neg_excitation_escapes`). -/
theorem lawTraj_invariants [NeZero N] {P : LawParams N} (hP : LawAdmissible P) {QA : ℝ}
    {ext : ℕ → Sp → ZMod N → ℝ} (hext : ∀ s X i, 0 ≤ ext s X i) {S : ℕ → LawState N}
    (hS : IsLawTraj P QA ext S) (h0 : StartAdmissible P (S 0)) (s : ℕ) :
    (∀ i, (S s).pi i ∈ Icc (0:ℝ) 1) ∧ (∀ X i, (S s).a X i ∈ Icc (0:ℝ) 1) ∧
    (∀ X i, (S s).ref X i ≤ P.R) ∧
    (∀ X i, (S s).F X i ∈ Icc 0 (max ((S 0).F X i) (P.φ * P.τ))) := by
  have ha := lawTraj_a_mem hS h0.a_mem
  have hF : ∀ X i n, (S n).F X i ∈ Icc 0 (max ((S 0).F X i) (P.φ * P.τ)) := by
    intro X i
    apply fatigue_bounded hP.τ_ge hP.φ_nonneg (fun n => (S n).a X i) (fun n => (S n).F X i)
      (fun n => ha n X i) (h0.F_nonneg X i)
    intro n; rw [hS n]; rfl
  refine ⟨?_, fun X i => ha s X i, ?_, fun X i => hF X i s⟩
  · induction s with
    | zero => exact h0.pi_mem
    | succ n ih =>
      intro i
      rw [hS n]
      show newPi P (S n) _ i ∈ _
      unfold newPi
      apply piStep_mem_Icc
      · exact mul_nonneg hP.γ_nonneg (add_nonneg (hF .M i n).1 (hF .K i n).1)
      · exact mul_nonneg hP.α_nonneg
          (lawTraj_excitation_nonneg hS h0.a_mem hP.κπ_nonneg hext n i)
      · exact hP.lam_mem
      · exact hP.π₀_mem i
      · exact ih i
  · induction s with
    | zero => exact h0.ref_le
    | succ n ih => intro X i; rw [hS n]; exact lawStep_ref_le _ _ _ X i (ih X i)

/-! ## E2. Every parameter set has exactly one trajectory from each start

This is causality of the encoding (a moment's inputs depend only on earlier
states, so `IsLawTraj` is a well-founded recursion), not determinism of the law
at finite β, which is not modelled. -/

theorem readR_congr [NeZero N] (Q : ℝ) {dep dep' : ℕ → ZMod N → ℝ} (s : ℕ)
    (h : ∀ v ≤ s, dep v = dep' v) (i : ZMod N) : readR Q dep i s = readR Q dep' i s := by
  unfold readR
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  split_ifs
  · unfold cum
    apply Finset.sum_congr rfl
    intro v hv
    rw [h v (by simp at hv; omega)]
  · rfl

theorem newRead_congr [NeZero N] (Q : ℝ) {dep dep' : ℕ → ZMod N → ℝ} (s : ℕ)
    (h : ∀ v ≤ s, dep v = dep' v) : newRead Q dep s = newRead Q dep' s := by
  funext i
  unfold newRead
  rw [readR_congr Q s h]
  split_ifs
  · rfl
  · rw [readR_congr Q (s - 1) (fun v hv => h v (by omega))]

/-- The inputs at moment `s` depend only on the states at moments `≤ s`. -/
theorem lawInputs_congr [NeZero N] (QA : ℝ) (ext : ℕ → Sp → ZMod N → ℝ)
    {S S' : ℕ → LawState N} (s : ℕ) (h : ∀ u ≤ s, S u = S' u) :
    lawInputs QA ext S s = lawInputs QA ext S' s := by
  have hA : ∀ v ≤ s, depAll S v = depAll S' v := by
    intro v hv; unfold depAll; rw [h v hv]
  have hX : ∀ X, ∀ v ≤ s, depX S X v = depX S' X v := by
    intro X v hv; unfold depX; rw [h v hv]
  simp only [lawInputs]
  rw [newRead_congr QA s hA, newRead_congr 0 s (hX .M), newRead_congr 0 s (hX .K)]

/-- ADDED: the prefix construction. `lawPre n` agrees with the trajectory up to `n`. -/
noncomputable def lawPre [NeZero N] (P : LawParams N) (QA : ℝ) (ext : ℕ → Sp → ZMod N → ℝ)
    (x0 : LawState N) : ℕ → ℕ → LawState N
  | 0 => fun _ => x0
  | n + 1 => fun u => if u ≤ n then lawPre P QA ext x0 n u else
      lawStep P (lawPre P QA ext x0 n n) (lawInputs QA ext (lawPre P QA ext x0 n) n)

/-- ADDED: the trajectory from `x0`. -/
noncomputable def lawRun [NeZero N] (P : LawParams N) (QA : ℝ) (ext : ℕ → Sp → ZMod N → ℝ)
    (x0 : LawState N) (u : ℕ) : LawState N := lawPre P QA ext x0 u u

theorem lawPre_stable [NeZero N] (P : LawParams N) (QA : ℝ) (ext : ℕ → Sp → ZMod N → ℝ)
    (x0 : LawState N) : ∀ n u, u ≤ n → lawPre P QA ext x0 n u = lawPre P QA ext x0 u u := by
  intro n
  induction n with
  | zero => intro u hu; rw [Nat.le_zero.1 hu]
  | succ n ih =>
    intro u hu
    rcases Nat.lt_or_eq_of_le hu with hlt | rfl
    · show (if u ≤ n then _ else _) = _
      have hu' : u ≤ n := by omega
      simp only [hu', ↓reduceIte]; exact ih u hu'
    · rfl

/-- **E2 (existence).** For every parameter set, start state, imprint and input
sequence, `lawRun` is a trajectory starting at `x0`. No admissibility is needed:
the law is a deterministic recursion. -/
theorem lawRun_isLawTraj [NeZero N] (P : LawParams N) (QA : ℝ) (ext : ℕ → Sp → ZMod N → ℝ)
    (x0 : LawState N) : lawRun P QA ext x0 0 = x0 ∧ IsLawTraj P QA ext (lawRun P QA ext x0) := by
  refine ⟨rfl, ?_⟩
  intro s
  show (if s + 1 ≤ s then _ else _) = _
  have hs : ¬ s + 1 ≤ s := by omega
  simp only [hs, ↓reduceIte]
  congr 1
  exact lawInputs_congr QA ext s (fun u hu => lawPre_stable P QA ext x0 s u hu)

theorem lawTraj_exists [NeZero N] (P : LawParams N) (QA : ℝ) (ext : ℕ → Sp → ZMod N → ℝ)
    (x0 : LawState N) : ∃ S, S 0 = x0 ∧ IsLawTraj P QA ext S :=
  ⟨_, lawRun_isLawTraj P QA ext x0⟩

/-- **E2 (uniqueness).** Two trajectories with the same start agree at every moment. -/
theorem lawTraj_unique [NeZero N] {P : LawParams N} {QA : ℝ} {ext : ℕ → Sp → ZMod N → ℝ}
    {S S' : ℕ → LawState N} (hS : IsLawTraj P QA ext S) (hS' : IsLawTraj P QA ext S')
    (h0 : S 0 = S' 0) : S = S' := by
  have key : ∀ n, ∀ u ≤ n, S u = S' u := by
    intro n
    induction n with
    | zero => intro u hu; rw [Nat.le_zero.1 hu]; exact h0
    | succ n ih =>
      intro u hu
      rcases Nat.lt_or_eq_of_le hu with hlt | rfl
      · exact ih u (by omega)
      · rw [hS n, hS' n, ih n le_rfl, lawInputs_congr QA ext n ih]
  funext n; exact key n n le_rfl

/-! ## E3. The general (admissible) gate joined to the cut-off result -/

/-- **E3.** The cut-off of the direct exchange link holds for every
`AdmissibleGate` (ADDED repair of UNIFIED §5.4), provided every π lies in
[0,1]. Given the persuadabilities `p`, the exchange current into any cell does
not depend on `a_j` when `p_j = 0`. This is about the exchange term at fixed π;
it is NOT isolation along a run (see E4). -/
theorem exchange_indep_of_unpersuadable_adm {N : ℕ} {g : ℝ → ℝ → ℝ} (hg : AdmissibleGate g)
    (wf wb : ℝ) (p a a' : ZMod N → ℝ) (hp : ∀ k, p k ∈ Icc (0:ℝ) 1)
    (j : ZMod N) (hj : p j = 0) (ha : ∀ k, k ≠ j → a k = a' k) (i : ZMod N) :
    exchange g wf wb p a i = exchange g wf wb p a' i := by
  unfold exchange
  congr 1
  · by_cases h : i + 1 = j
    · rw [h, hj, hg.zero_right (hp i)]; ring
    · rw [ha _ h]
  · by_cases h : i - 1 = j
    · rw [h, hj, hg.zero_left (hp i)]; ring
    · rw [ha _ h]

theorem exchange_self_zero_adm {N : ℕ} {g : ℝ → ℝ → ℝ} (hg : AdmissibleGate g)
    (wf wb : ℝ) (p a : ZMod N → ℝ) (hp : ∀ k, p k ∈ Icc (0:ℝ) 1)
    (j : ZMod N) (hj : p j = 0) : exchange g wf wb p a j = 0 := by
  simp [exchange, hj, hg.zero_left (hp _), hg.zero_right (hp _)]

/-- **E3 along a run.** For admissible parameters with an admissible gate, an
admissible start and non-negative outside amplitudes, at every moment `s` the
gates use π = `(S (s+1)).pi`, which E1 puts in [0,1]. So a cell `j` with
`(S (s+1)).pi j = 0` has no direct exchange link at moment `s`: the exchange
current into any cell, computed with those gates, does not depend on `a_j`.
This is about the exchange function at the moment's π with ARBITRARY activity
vectors `a`, `a'`. That `margin` uses exactly this term, with `a` the state's
activity, is proved by `lawTraj_margin_eq` below. -/
theorem lawTraj_exchange_cutoff [NeZero N] {P : LawParams N} (hP : LawAdmissible P)
    (hg : AdmissibleGate P.g) {QA : ℝ} {ext : ℕ → Sp → ZMod N → ℝ}
    (hext : ∀ s X i, 0 ≤ ext s X i) {S : ℕ → LawState N} (hS : IsLawTraj P QA ext S)
    (h0 : StartAdmissible P (S 0)) (s : ℕ) (j : ZMod N) (hj : (S (s + 1)).pi j = 0)
    (a a' : ZMod N → ℝ) (ha : ∀ k, k ≠ j → a k = a' k) (i : ZMod N) :
    exchange P.g P.wf P.wb (S (s + 1)).pi a i = exchange P.g P.wf P.wb (S (s + 1)).pi a' i :=
  exchange_indep_of_unpersuadable_adm hg _ _ _ _ _
    (lawTraj_invariants hP hext hS h0 (s + 1)).1 j hj ha i

/-- **E3 (the link to `margin`).** Along any trajectory, the margin each unit's
decision uses at moment `s` is the exchange term with the gates at
`(S (s+1)).pi` (the π the moment's decisions use) and the activity of moment
`s`, plus the ungated load, the π-scaled drive, minus threshold and fatigue. -/
theorem lawTraj_margin_eq [NeZero N] {P : LawParams N} {QA : ℝ} {ext : ℕ → Sp → ZMod N → ℝ}
    {S : ℕ → LawState N} (hS : IsLawTraj P QA ext S) (s : ℕ) (X : Sp) (i : ZMod N) :
    margin P (S s) (lawInputs QA ext S s) X i =
      exchange P.g P.wf P.wb (S (s + 1)).pi ((S s).a X) i + P.G i
        + (S (s + 1)).pi i * drive P (lawInputs QA ext S s) X i - (P.θ i + (S s).F X i) := by
  rw [hS s]; rfl

/-! ## E4. What an unpersuadable cell still does along a run

On 3 cells: cell 0 has π = 0 throughout the first moment, its load exceeds its
threshold (the load is not gated), so it fires; at the next moment its neighbour
cell 1 counts it in its ungated lit-neighbour excitation, so cell 1's
persuadability opens. The counterfactual run (cell 0's load set to 0) has cell 0
silent and cell 1's π unchanged. All read coefficients are 0 and the inputs are
arbitrary apart from zero outside amplitude, so the example does not use the
order at all: it holds whatever the order records, hence, within the
endogenous-π law modelled here, also under `register_unpersuadable=False`. In
that endogenous-π law no `register_unpersuadable` setting gates the lit count in
E, so such a cell still changes its neighbours' π. With exogenous π
(`pi_law=None`) and `register_unpersuadable=False` the Python does isolate a
π = 0 cell (reviewer's run, 2026-11-10); that branch is not modelled here. -/

/-- ADDED: the parameters of the E4 example (`G0` is cell 0's load). -/
noncomputable def e4Params (G0 : ℝ) : LawParams 3 :=
  ⟨productGate, 1, 1, 0, 0, 0, 0, 1, 0, 0, 1, 0, 0,
    fun k => if k = 0 then 1/2 else 10, fun k => if k = 0 then G0 else 0, fun _ => 0⟩

/-- ADDED: the E4 start: quiet, cell 0 unpersuadable, the others at π = 1/2. -/
noncomputable def e4Start : LawState 3 :=
  ⟨fun _ _ => 0, fun _ _ => 0, fun _ _ => 0, fun k => if k = 0 then 0 else 1/2⟩

lemma zmod3_facts : (0:ZMod 3) + 1 = 1 ∧ (0:ZMod 3) - 1 = 2 ∧ (1:ZMod 3) + 1 = 2 ∧
    (1:ZMod 3) - 1 = 0 ∧ (2:ZMod 3) + 1 = 0 ∧ (2:ZMod 3) - 1 = 1 ∧
    (1:ZMod 3) ≠ 0 ∧ (2:ZMod 3) ≠ 0 := by decide

/-- **E4.** For any inputs with zero outside amplitude: (i) cell 0 is unpersuadable
at moments 0 and 1 and fires at moment 1; (ii) cell 1's persuadability at moment 2
differs from the counterfactual run in which cell 0 does not fire. -/
theorem unpersuadable_still_acts (I0 I1 : LawInput 3) (h0 : I0.ext = fun _ _ => 0)
    (h1 : I1.ext = fun _ _ => 0) :
    let x1 := lawStep (e4Params 1) e4Start I0
    let x2 := lawStep (e4Params 1) x1 I1
    let y1 := lawStep (e4Params 0) e4Start I0
    let y2 := lawStep (e4Params 0) y1 I1
    e4Start.pi 0 = 0 ∧ x1.pi 0 = 0 ∧ x1.a .M 0 = 1 ∧ y1.a .M 0 = 0 ∧ x2.pi 1 ≠ y2.pi 1 := by
  obtain ⟨f1, f2, f3, f4, f5, f6, f7, f8⟩ := zmod3_facts
  have hexp : Real.exp (-2) < 1 := by
    have := Real.exp_lt_exp.2 (show (-2:ℝ) < 0 by norm_num)
    rwa [Real.exp_zero] at this
  simp only [lawStep, newPi, piStep, excitation, litN, margin, exchange, drive, e4Params,
    e4Start, productGate, h0, h1, f1, f2, f3, f4, f5, f6, f7, f8, ite_true, ite_false]
  norm_num
  intro h
  have : Real.exp (-2) = 1 := by linarith
  linarith

/-! ## E5. With χ ≠ 0, mirror-symmetric data give a nonzero flow

On 4 cells with w_f = 3/2, w_b = 1/2 (χ = 1/2, the Python default), uniform
constants, gates fully open and π fixed, and a single lit M unit at cell 0
(mirror-symmetric about j ↦ −j): only cell 3 = −1 fires next, so the flow is 1.

The two halves have different strength. Necessity is general: under the
hypotheses of `lawTraj_flow_zero` (χ = 0, symmetric gate, mirror-symmetric
constants, start and inputs) the flow is zero at every moment, so a nonzero flow
needs wf ≠ wb or asymmetric data. Sufficiency is one example: N = 4, one moment.
Code defaults used: w_f = 3/2, w_b = 1/2 (χ = 0.5, w = 1) and load G = 0.
NOT the code's defaults: θ = 1 (default 0.9), R = 0 (default 3), κ_E = κ_K =
κ_MK = 0 and κ_π = 0 (no order coupling; defaults 0.05, 0.5, κ_K, 0.1), α = γ =
λ = 0 so π stays fixed (defaults 3, 0.05, 0.05), π₀ = 1 (default 0.3), τ = 1 and
φ = 0 (defaults 100, 0.15). `LawParams.refl` reflects only θ, G, π₀ and leaves
wf, wb unchanged (a true mirror of a chiral law would swap them), which is why
`e5_symmetric_data` holds by `rfl` for the parameters. -/

/-- ADDED: the E5 parameters. -/
noncomputable def e5Params : LawParams 4 :=
  ⟨productGate, 3/2, 1/2, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0,
    fun _ => 1, fun _ => 0, fun _ => 1⟩

/-- ADDED: the E5 start: one lit M unit at cell 0, all gates open. -/
noncomputable def e5Start : LawState 4 :=
  ⟨fun X k => if X = .M ∧ k = 0 then 1 else 0, fun _ _ => 0, fun _ _ => 0, fun _ => 1⟩

theorem e5_symmetric_data : e5Params.refl 0 = e5Params ∧ e5Start.refl 0 = e5Start := by
  refine ⟨rfl, ?_⟩
  simp only [LawState.refl, e5Start, LawState.mk.injEq]
  refine ⟨?_, rfl, rfl, rfl⟩
  funext X k
  show (if X = .M ∧ (0 - k) = 0 then (1:ℝ) else 0) = if X = .M ∧ k = 0 then 1 else 0
  simp only [zero_sub, neg_eq_zero]

/-- **E5.** For any inputs with zero outside amplitude, the M flow of one moment
of the χ = 1/2 law from the mirror-symmetric start is 1, not 0. -/
theorem chiral_flow_nonzero (I : LawInput 4) (hI : I.ext = fun _ _ => 0) :
    flow (e5Start.a .M) ((lawStep e5Params e5Start I).a .M) = 1 := by
  have hu : (Finset.univ : Finset (ZMod 4)) = {0, 1, 2, 3} := by decide
  unfold flow
  rw [hu]
  simp (config := { decide := true }) [lawStep, newPi, piStep, excitation,
    litN, margin, exchange, drive, e5Params, e5Start, productGate, hI]
  norm_num

end ObeliskV1.CandidateLawFacts
