import Mathlib
import ObeliskV6.Analysis.V1.WholeSystemExistence

/-! **Carried into v6** from obelisk v1 (GitHub `obelisk-theory`), `theory/proofs/lean/Obelisk/MemoryDivide.lean` at main `3a067ad6` (contained in obelisk-theory main `6eb1683`); Lean 4.34. Namespace `Obelisk` is renamed `ObeliskV1`; imports point here. Proofs unchanged except local fixes for Lean 4.36 and the Physlib Mathlib. Quotations of the owner inside comments are replaced by a marker; the words stay in the source repository. v1 has its own geometry; nothing here is stated on the primitives of `Obelisk/Primitives.lean`. Record labels (W-, TC-, R-, S-) are v1's. -/


/-!
# The memory example's divide (ADDED candidate encoding, adopts nothing)

Agent-written (Claude Code subagent alpha-trion for the session `e13cf057`, 2026-11-12),
**tracker #179**. Brief and results: `records/runs/20261112-memory-divide/brief.md`,
`records/runs/20261112-memory-divide/RESULTS.md`. Outside the build root (not imported by
`Obelisk.lean`): build it with `lake build ObeliskV1.MemoryDivide`; axioms in
`check/MemoryDivideAxioms.lean`. It brings in `Obelisk.WholeSystemExistence` (C-063) and through
it `Obelisk.WholeSystemFlow` (C-060), `Obelisk.WholeSystemRuns` (C-056), `Obelisk.WholeSystem`
(C-052) and `Obelisk.CoupledMemory` (C-049), and changes none of them.

## Standing of everything here

Every definition is an **ADDED candidate encoding and adopts nothing**. The rates are C-052's
joined rates as C-060 states them; the relaxation law, the store law and the answer law are
encoding choices, not laws of the theory, and nothing here chooses one. `EndsAt` is a name for
"the solution from this start converges to that state"; it is a tool. Every theorem is a research
consequence with proof status only. No definition is motivated by Canonicle or any other
application. Nothing here is read as, or measures, activation; no meaning is proposed for any held
item.

## Before and after, in plain words

Before (C-049, C-056, C-060, C-063): for one place and one hardening patch above the fold, a
start above the middle state in both the sending and the store ends lit, one below in both ends
silent, and the two mixed quarters were undecided.
After: every solution in the box converges, to silence, the middle state or the lit state; the
starts that end lit are closed upward and open in the box, those that end silent closed downward
and open in the box; along any continuous path of starts from one that ends silent to one that
ends lit some start ends at the middle state. For C-049's worked example (any positive rate) no
two distinct ordered starts both end at the middle state, so a non-decreasing path that never
repeats a start meets the divide exactly once: silent before, lit after.
-/

namespace ObeliskV1.MemoryDivide

open Finset Filter Topology Set Real Metric
open ObeliskV1.InteriorStore ObeliskV1.WholeSystem ObeliskV1.WholeSystemRuns ObeliskV1.WholeSystemFlow
open ObeliskV1.WholeSystemExistence

set_option linter.unusedSectionVars false

noncomputable section

/-! ## 0. Tools (mathematics only) -/

/-- A function with a non-negative derivative at every `t ≥ 0` never decreases on `[0, ∞)`. -/
theorem monotoneOn_of_deriv_nonneg' {f f' : ℝ → ℝ} (hf : ∀ t, 0 ≤ t → HasDerivAt f (f' t) t)
    (hpos : ∀ t, 0 ≤ t → 0 ≤ f' t) : MonotoneOn f (Ici 0) := by
  intro a ha b hb hab
  rw [Set.mem_Ici] at ha hb
  have := nonneg_of_deriv_ge (f := fun t => f (t + a) - f a) (f' := fun t => f' (t + a)) (a := 0)
    (fun t ht => by
      have h := (hf (t + a) (by linarith)).comp_add_const t a
      simpa using h.sub_const (f a))
    (fun t ht => by simpa using hpos (t + a) (by linarith)) (by simp) (b - a) (by linarith)
  simp only [sub_add_cancel] at this
  linarith

/-- A function with a non-positive derivative at every `t ≥ 0` never increases on `[0, ∞)`. -/
theorem antitoneOn_of_deriv_nonpos' {f f' : ℝ → ℝ} (hf : ∀ t, 0 ≤ t → HasDerivAt f (f' t) t)
    (hneg : ∀ t, 0 ≤ t → f' t ≤ 0) : AntitoneOn f (Ici 0) := by
  have := monotoneOn_of_deriv_nonneg' (f := fun t => -f t) (f' := fun t => -f' t)
    (fun t ht => (hf t ht).neg) (fun t ht => by linarith [hneg t ht])
  intro a ha b hb hab
  have := this ha hb hab
  simp only at this
  linarith

/-- **Constant sign.** A function continuous on `[0, ∞)` that is never `0` there is either
positive throughout or negative throughout (intermediate values). -/
theorem const_sign {g : ℝ → ℝ} (hg : ContinuousOn g (Ici 0)) (hne : ∀ t, 0 ≤ t → g t ≠ 0) :
    (∀ t, 0 ≤ t → 0 < g t) ∨ (∀ t, 0 ≤ t → g t < 0) := by
  rcases (hne 0 le_rfl).lt_or_gt with h0 | h0
  · right
    intro t ht
    rcases (hne t ht).lt_or_gt with h | h
    · exact h
    · exfalso
      obtain ⟨s, hs, hs0⟩ := intermediate_value_Icc ht (hg.mono (Icc_subset_Ici_self))
        ⟨h0.le, h.le⟩
      exact hne s hs.1 hs0
  · left
    intro t ht
    rcases (hne t ht).lt_or_gt with h | h
    · exfalso
      obtain ⟨s, hs, hs0⟩ := intermediate_value_Icc' ht (hg.mono (Icc_subset_Ici_self))
        ⟨h.le, h0.le⟩
      exact hne s hs.1 hs0
    · exact h

/-- A bounded function on `[0, ∞)` whose derivative keeps one sign converges. -/
theorem tendsto_of_deriv_sign {f f' : ℝ → ℝ} {U : ℝ} (hf : ∀ t, 0 ≤ t → HasDerivAt f (f' t) t)
    (hs : (∀ t, 0 ≤ t → 0 < f' t) ∨ (∀ t, 0 ≤ t → f' t < 0))
    (h0 : ∀ t, 0 ≤ t → 0 ≤ f t) (hU : ∀ t, 0 ≤ t → f t ≤ U) :
    ∃ l, Tendsto f atTop (𝓝 l) := by
  rcases hs with hp | hn
  · obtain ⟨l, hl, -⟩ := ObeliskV1.CoupledMemory.tendsto_of_monotoneOn_Ici
      (monotoneOn_of_deriv_nonneg' hf fun t ht => (hp t ht).le) hU
    exact ⟨l, hl⟩
  · obtain ⟨l, hl, -⟩ := ObeliskV1.CoupledMemory.tendsto_of_antitoneOn_Ici
      (antitoneOn_of_deriv_nonpos' hf fun t ht => (hn t ht).le) h0
    exact ⟨l, hl⟩

/-- A function of time converges if its shift by `T` converges. -/
theorem tendsto_of_shift {α : Type*} [TopologicalSpace α] {v : ℝ → α} {p : α} (T : ℝ)
    (h : Tendsto (fun t => v (t + T)) atTop (𝓝 p)) : Tendsto v atTop (𝓝 p) := by
  have := h.comp (tendsto_atTop_add_const_right atTop (-T) tendsto_id)
  refine this.congr fun t => ?_
  simp

/-! ## 1. Statement 1: every solution converges (one place, one patch) -/

section Converge

variable {W : System Unit Unit} {G : Unit → ℝ} {c Lg : Unit → ℝ} {Lr : Unit → ℝ}

/-- A solution is continuous at every `t ≥ 0`, and so is its field. -/
theorem field_flow_continuousOn (hgc : ∀ x, Continuous (W.g x)) {z : ℝ → Unit ⊕ Unit → ℝ}
    (hz : IsFlow W c z) (i : Unit ⊕ Unit) :
    ContinuousOn (fun t => field W c (z t) i) (Ici 0) := fun _t ht =>
  (((continuous_apply i).comp (field_continuous (c := c) hgc)).continuousAt.comp
    (isFlow_hasDerivAt hz ht).continuousAt).continuousWithinAt

/-- **Statement 1, general one-place one-patch form.** Under C-052's `Hyp`, C-060's `FlowLip`, a
positive rate and a continuous answer, every solution that starts in the box converges, and its
limit is a resting state. Proof: if at some time both rates are at least `0` (or both at most
`0`), the solution from then on never decreases (never increases) and C-060 applies; otherwise at
every time the two rates are non-zero, so each keeps its sign for ever, so each coordinate is
monotone and bounded. -/
theorem flow_converges (H : W.Hyp G) (L : FlowLip W G c Lg Lr) (hc : ∀ x, 0 < c x)
    (hgc : ∀ x, Continuous (W.g x)) {z : ℝ → Unit ⊕ Unit → ℝ} (hz : IsFlow W c z)
    (h0 : InBox W G (z 0)) :
    ∃ Lim, Tendsto z atTop (𝓝 Lim) ∧ W.AtRest c (sendOf Lim) (storeOf Lim) := by
  have hb := flow_inBox H L.c_nonneg hz h0
  by_cases hA : ∃ s, 0 ≤ s ∧ (0 ≤ field W c (z s) ∨ field W c (z s) ≤ 0)
  · obtain ⟨s, hs, hud⟩ := hA
    have hz' := hz.shift hs
    have hb' : InBox W G ((fun t => z (t + s)) 0) := by simpa using hb s hs
    rcases hud with hup | hdown
    · obtain ⟨-, Lim, ht, hr, -⟩ := flow_up_limit H L hc hgc hz' hb' (by simpa using hup)
      exact ⟨Lim, tendsto_of_shift s ht, hr⟩
    · obtain ⟨-, Lim, ht, hr, -⟩ := flow_down_limit H L hc hgc hz' hb' (by simpa using hdown)
      exact ⟨Lim, tendsto_of_shift s ht, hr⟩
  · push Not at hA
    have hne : ∀ i, ∀ t, 0 ≤ t → field W c (z t) i ≠ 0 := by
      intro i t ht h
      obtain ⟨h1, h2⟩ := hA t ht
      apply h1
      cases i with
      | inl u =>
        cases u
        rcases le_total 0 (field W c (z t) (Sum.inr ())) with k | k
        · exact absurd (le_iff2.2 ⟨by rw [h]; rfl, k⟩) h1
        · exact absurd (le_iff2.2 ⟨by rw [h]; rfl, k⟩) h2
      | inr u =>
        cases u
        rcases le_total 0 (field W c (z t) (Sum.inl ())) with k | k
        · exact absurd (le_iff2.2 ⟨k, by rw [h]; rfl⟩) h1
        · exact absurd (le_iff2.2 ⟨k, by rw [h]; rfl⟩) h2
    have key : ∀ i, ∃ l, Tendsto (fun t => z t i) atTop (𝓝 l) := fun i =>
      tendsto_of_deriv_sign (f' := fun t => field W c (z t) i) (U := top W G i)
        (fun t ht => hz t ht i)
        (const_sign (field_flow_continuousOn hgc hz i) (hne i))
        (fun t ht => (hb t ht).1 i) (fun t ht => (hb t ht).2 i)
    choose l hl using key
    have ht : Tendsto z atTop (𝓝 l) := tendsto_pi_nhds.2 hl
    exact ⟨l, ht, (field_eq_zero_iff l).1 (flow_limit_field_zero hgc hz ht)⟩

end Converge

/-! ## 2. Fates of starts for the memory family -/

/-- ADDED candidate encoding, adopts nothing (a tool). **A start ends at `p`**: some solution from
it converges to `p`. In the box there is exactly one solution from each start (C-063), so this is
the fate of the start. -/
def EndsAt {X S : Type*} [Fintype X] [Fintype S] (W : System X S) (c : X → ℝ)
    (z0 p : X ⊕ S → ℝ) : Prop :=
  ∃ z, IsFlow W c z ∧ z 0 = z0 ∧ Tendsto z atTop (𝓝 p)

section Fates

variable {X S : Type*} [Fintype X] [Fintype S]
variable {W : System X S} {G : X → ℝ} {c Lg : X → ℝ} {Lr : S → ℝ}

/-- **The fate binds every solution from the start**: if a start in the box ends at `p`, every
solution from it converges to `p` (uniqueness, C-063). -/
theorem EndsAt.tendsto (H : W.Hyp G) (L : FlowLip W G c Lg Lr) {z0 p : X ⊕ S → ℝ}
    (h0 : InBox W G z0) (he : EndsAt W c z0 p) {w : ℝ → X ⊕ S → ℝ} (hw : IsFlow W c w)
    (hw0 : w 0 = z0) : Tendsto w atTop (𝓝 p) := by
  obtain ⟨z, hz, hz0, ht⟩ := he
  refine ht.congr' ?_
  filter_upwards [eventually_ge_atTop 0] with t htt
  exact (flow_unique H L hw hz (hw0 ▸ h0) (hw0.trans hz0.symm) t htt).symm

/-- **A start has one fate.** -/
theorem EndsAt.unique (H : W.Hyp G) (L : FlowLip W G c Lg Lr) {z0 p q : X ⊕ S → ℝ}
    (h0 : InBox W G z0) (hp : EndsAt W c z0 p) (hq : EndsAt W c z0 q) : p = q := by
  obtain ⟨z, hz, hz0, ht⟩ := hp
  exact tendsto_nhds_unique ht (hq.tendsto H L h0 hz hz0)

end Fates

section Family

open ObeliskV1.CoupledMemory

variable {κ lam γ : ℝ} (hκ : 0 < κ) (hl : 0 < lam) (hγ : 1 ≤ γ) (hD : 4 * lam / κ < (γ - 1) ^ 2)
variable {c : Unit → ℝ}

include hκ hl in
theorem plainRest_strictMono {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) :
    plainRest κ a lam < plainRest κ b lam := by
  unfold plainRest
  have hb : 0 < κ * b + lam := by nlinarith
  rw [div_lt_div_iff₀ (by positivity) hb]
  nlinarith [mul_pos (mul_pos hκ hl) (sub_pos.2 hab)]

include hκ hl hγ hD in
/-- **The middle state is strictly below the lit state and strictly above silence, in both
coordinates.** -/
theorem mid_strict :
    0 < zMid hκ hl γ (Sum.inl ()) ∧ 0 < zMid hκ hl γ (Sum.inr ()) ∧
      zMid hκ hl γ (Sum.inl ()) < zUp hκ hl γ (Sum.inl ()) ∧
      zMid hκ hl γ (Sum.inr ()) < zUp hκ hl γ (Sum.inr ()) := by
  obtain ⟨hm0, hmu⟩ := fold_facts hκ hl hγ hD
  obtain ⟨m1, m2⟩ := zMid_coords hκ hl hγ hD
  obtain ⟨u1, u2⟩ := zUp_coords hκ hl hγ hD
  rw [m1, m2, u1, u2]
  refine ⟨hm0, ?_, hmu, plainRest_strictMono hκ hl hm0.le hmu⟩
  unfold plainRest
  exact div_pos (mul_pos hκ hm0) (by positivity)

include hκ hl hγ hD in
/-- The three resting states are distinct. -/
theorem rests_ne : (0 : Unit ⊕ Unit → ℝ) ≠ zMid hκ hl γ ∧ (0 : Unit ⊕ Unit → ℝ) ≠ zUp hκ hl γ ∧
    zMid hκ hl γ ≠ zUp hκ hl γ := by
  obtain ⟨a, -, b, -⟩ := mid_strict hκ hl hγ hD
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
  · have := congrFun h (Sum.inl ()); simp at this; linarith
  · have := congrFun h (Sum.inl ()); simp at this; linarith
  · have := congrFun h (Sum.inl ()); linarith

include hκ hl hγ hD in
/-- **Statement 1 for the memory family.** Above the fold, with gain at least one and a positive
rate, every solution starting in the box converges to silence, the middle state or the lit
state. -/
theorem fam_converges (hc : 0 < c ()) {z : ℝ → Unit ⊕ Unit → ℝ}
    (hz : IsFlow (famSystem hκ hl γ) c z) (h0 : InBox (famSystem hκ hl γ) (fun _ => γ) (z 0)) :
    Tendsto z atTop (𝓝 0) ∨ Tendsto z atTop (𝓝 (zMid hκ hl γ)) ∨
      Tendsto z atTop (𝓝 (zUp hκ hl γ)) := by
  have hγ0 := gamma_pos hκ hl hγ hD
  have hcp : ∀ x, 0 < c x := fun x => by cases x; exact hc
  obtain ⟨Lim, ht, hr⟩ := flow_converges (famHyp hκ hl hγ0) (fam_flowLip hκ hl hγ0 hc.le) hcp
    (fun _ => answer_continuous γ) hz h0
  rcases fam_flow_rest hκ hl hγ hD (fun x => (hcp x).ne') hr with h | h | h <;> rw [h] at ht
  · exact Or.inl ht
  · exact Or.inr (Or.inl ht)
  · exact Or.inr (Or.inr ht)

include hκ hl hγ hD in
/-- **Every start in the box has one of the three fates.** -/
theorem fam_fate (hc : 0 < c ()) {z0 : Unit ⊕ Unit → ℝ}
    (h0 : InBox (famSystem hκ hl γ) (fun _ => γ) z0) :
    EndsAt (famSystem hκ hl γ) c z0 0 ∨ EndsAt (famSystem hκ hl γ) c z0 (zMid hκ hl γ) ∨
      EndsAt (famSystem hκ hl γ) c z0 (zUp hκ hl γ) := by
  obtain ⟨z, hz, hz0⟩ := fam_hex hκ hl (gamma_pos hκ hl hγ hD) hc.le z0 h0
  rcases fam_converges hκ hl hγ hD hc hz (hz0 ▸ h0) with h | h | h
  · exact Or.inl ⟨z, hz, hz0, h⟩
  · exact Or.inr (Or.inl ⟨z, hz, hz0, h⟩)
  · exact Or.inr (Or.inr ⟨z, hz, hz0, h⟩)

/-! ## 3. Statement 2: the lit starts are an upper set, the silent starts a lower set -/

include hκ hl hγ hD in
/-- **Statement 2, lit.** If a start in the box ends lit, so does every start in the box at or
above it in both coordinates. -/
theorem lit_upper (hc : 0 < c ()) {a b : Unit ⊕ Unit → ℝ}
    (ha : InBox (famSystem hκ hl γ) (fun _ => γ) a) (hb : InBox (famSystem hκ hl γ) (fun _ => γ) b)
    (hab : a ≤ b) (hlit : EndsAt (famSystem hκ hl γ) c a (zUp hκ hl γ)) :
    EndsAt (famSystem hκ hl γ) c b (zUp hκ hl γ) := by
  have hγ0 := gamma_pos hκ hl hγ hD
  have H := famHyp hκ hl hγ0
  have L := fam_flowLip hκ hl hγ0 hc.le
  obtain ⟨u, hu, hu0, hut⟩ := hlit
  obtain ⟨v, hv, hv0⟩ := fam_hex hκ hl hγ0 hc.le b hb
  obtain ⟨w, hw, hw0⟩ := fam_hex hκ hl hγ0 hc.le _ (⟨top_nonneg H, le_rfl⟩ :
    InBox (famSystem hκ hl γ) (fun _ => γ) (top (famSystem hκ hl γ) (fun _ => γ)))
  have hwt := fam_flow_top hκ hl hγ hD hc hw hw0
  refine ⟨v, hv, hv0, tendsto_squeeze_flow hut hwt ?_ ?_⟩
  · exact flow_compare H L hv hu (hv0 ▸ hb) (hu0 ▸ ha) (by rw [hu0, hv0]; exact hab)
  · exact flow_compare H L hw hv (hw0 ▸ ⟨top_nonneg H, le_rfl⟩) (hv0 ▸ hb)
      (by rw [hw0, hv0]; exact hb.2)

include hκ hl hγ hD in
/-- **Statement 2, silent.** If a start in the box ends silent, so does every start in the box at
or below it in both coordinates. -/
theorem silent_lower (hc : 0 < c ()) {a b : Unit ⊕ Unit → ℝ}
    (ha : InBox (famSystem hκ hl γ) (fun _ => γ) a) (hb : InBox (famSystem hκ hl γ) (fun _ => γ) b)
    (hba : b ≤ a) (hsil : EndsAt (famSystem hκ hl γ) c a 0) :
    EndsAt (famSystem hκ hl γ) c b 0 := by
  have hγ0 := gamma_pos hκ hl hγ hD
  have H := famHyp hκ hl hγ0
  have L := fam_flowLip hκ hl hγ0 hc.le
  obtain ⟨u, hu, hu0, hut⟩ := hsil
  obtain ⟨v, hv, hv0⟩ := fam_hex hκ hl hγ0 hc.le b hb
  obtain ⟨w, hw, hw0⟩ := fam_hex hκ hl hγ0 hc.le 0 (⟨le_rfl, top_nonneg H⟩ :
    InBox (famSystem hκ hl γ) (fun _ => γ) 0)
  have hwt := fam_flow_bottom hκ hl hγ hD hc hw hw0
  refine ⟨v, hv, hv0, tendsto_squeeze_flow hwt hut ?_ ?_⟩
  · exact flow_compare H L hv hw (hv0 ▸ hb) (hw0 ▸ ⟨le_rfl, top_nonneg H⟩)
      (by rw [hw0, hv0]; exact hb.1)
  · exact flow_compare H L hu hv (hu0 ▸ ha) (hv0 ▸ hb) (by rw [hu0, hv0]; exact hba)

/-! ## 4. Statement 3: each fate is open in the box -/

include hκ hl hγ hD in
/-- **Statement 3, lit.** The starts in the box that end lit form a set open in the box: around
each there is a distance `ε > 0` within which every start in the box also ends lit. Proof: the
run reaches, at some time `T`, a state strictly above the middle state in both coordinates; runs
from starts closer than `ε = (margin) e^{-K T}` are then within the margin at `T` (C-063's
continuity in the start), hence strictly above the middle state too, and C-063 item 5 applies. -/
theorem lit_open (hc : 0 < c ()) {a : Unit ⊕ Unit → ℝ}
    (ha : InBox (famSystem hκ hl γ) (fun _ => γ) a)
    (hlit : EndsAt (famSystem hκ hl γ) c a (zUp hκ hl γ)) :
    ∃ ε > 0, ∀ b, InBox (famSystem hκ hl γ) (fun _ => γ) b → dist b a < ε →
      EndsAt (famSystem hκ hl γ) c b (zUp hκ hl γ) := by
  have hγ0 := gamma_pos hκ hl hγ hD
  have H := famHyp hκ hl hγ0
  have L := fam_flowLip hκ hl hγ0 hc.le
  obtain ⟨-, -, m1, m2⟩ := mid_strict hκ hl hγ hD
  obtain ⟨u, hu, hu0, hut⟩ := hlit
  set δ := min (zUp hκ hl γ (Sum.inl ()) - zMid hκ hl γ (Sum.inl ()))
    (zUp hκ hl γ (Sum.inr ()) - zMid hκ hl γ (Sum.inr ())) with hδ
  have hδ0 : 0 < δ := lt_min (by linarith) (by linarith)
  have hδi : ∀ i, δ ≤ zUp hκ hl γ i - zMid hκ hl γ i := by
    intro i; rcases i with ⟨⟩ | ⟨⟩
    · exact min_le_left _ _
    · exact min_le_right _ _
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 hut (δ / 2) (by linarith)
  set T := max N 0
  have hT0 : 0 ≤ T := le_max_right _ _
  have huT := hN T (le_max_left _ _)
  set K := lipK (famSystem hκ hl γ) (fun _ => γ) c (fun _ => γ) (fun _ => 1)
  refine ⟨δ / 2 / exp (K * T), div_pos (by linarith) (exp_pos _), fun b hb hba => ?_⟩
  obtain ⟨v, hv, hv0⟩ := fam_hex hκ hl hγ0 hc.le b hb
  have hd := flow_dist_le H L hv hu (hv0 ▸ hb) (hu0 ▸ ha) T hT0
  rw [hv0, hu0] at hd
  have hd' : dist (v T) (u T) < δ / 2 := by
    calc dist (v T) (u T) ≤ dist b a * exp (K * T) := hd
      _ < δ / 2 / exp (K * T) * exp (K * T) :=
          mul_lt_mul_of_pos_right hba (exp_pos _)
      _ = δ / 2 := by field_simp
  have hvT : ∀ i, zMid hκ hl γ i < v T i := by
    intro i
    have h1 := dist_le_pi_dist (v T) (u T) i
    have h2 := dist_le_pi_dist (u T) (zUp hκ hl γ) i
    rw [Real.dist_eq] at h1 h2
    have := hδi i
    have k1 := (abs_le.1 (h1.trans hd'.le)).1
    have k2 := (abs_lt.1 (h2.trans_lt huT)).1
    linarith
  have hvb := flow_inBox H L.c_nonneg hv (hv0 ▸ hb) T hT0
  have hlim := fam_flow_upper_quarter' hκ hl hγ hD hc (hv.shift hT0) (by simpa using hvb)
    (by simpa [(zMid_coords hκ hl hγ hD).1] using hvT (Sum.inl ()))
    (by simpa [(zMid_coords hκ hl hγ hD).2] using hvT (Sum.inr ()))
  exact ⟨v, hv, hv0, tendsto_of_shift T hlim⟩

include hκ hl hγ hD in
/-- **Statement 3, silent.** The starts in the box that end silent form a set open in the box. -/
theorem silent_open (hc : 0 < c ()) {a : Unit ⊕ Unit → ℝ}
    (ha : InBox (famSystem hκ hl γ) (fun _ => γ) a)
    (hsil : EndsAt (famSystem hκ hl γ) c a 0) :
    ∃ ε > 0, ∀ b, InBox (famSystem hκ hl γ) (fun _ => γ) b → dist b a < ε →
      EndsAt (famSystem hκ hl γ) c b 0 := by
  have hγ0 := gamma_pos hκ hl hγ hD
  have H := famHyp hκ hl hγ0
  have L := fam_flowLip hκ hl hγ0 hc.le
  obtain ⟨m1, m2, -, -⟩ := mid_strict hκ hl hγ hD
  obtain ⟨u, hu, hu0, hut⟩ := hsil
  set δ := min (zMid hκ hl γ (Sum.inl ())) (zMid hκ hl γ (Sum.inr ())) with hδ
  have hδ0 : 0 < δ := lt_min m1 m2
  have hδi : ∀ i, δ ≤ zMid hκ hl γ i := by
    intro i; rcases i with ⟨⟩ | ⟨⟩
    · exact min_le_left _ _
    · exact min_le_right _ _
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 hut (δ / 2) (by linarith)
  set T := max N 0
  have hT0 : 0 ≤ T := le_max_right _ _
  have huT := hN T (le_max_left _ _)
  set K := lipK (famSystem hκ hl γ) (fun _ => γ) c (fun _ => γ) (fun _ => 1)
  refine ⟨δ / 2 / exp (K * T), div_pos (by linarith) (exp_pos _), fun b hb hba => ?_⟩
  obtain ⟨v, hv, hv0⟩ := fam_hex hκ hl hγ0 hc.le b hb
  have hd := flow_dist_le H L hv hu (hv0 ▸ hb) (hu0 ▸ ha) T hT0
  rw [hv0, hu0] at hd
  have hd' : dist (v T) (u T) < δ / 2 := by
    calc dist (v T) (u T) ≤ dist b a * exp (K * T) := hd
      _ < δ / 2 / exp (K * T) * exp (K * T) :=
          mul_lt_mul_of_pos_right hba (exp_pos _)
      _ = δ / 2 := by field_simp
  have hvT : ∀ i, v T i < zMid hκ hl γ i := by
    intro i
    have h1 := dist_le_pi_dist (v T) (u T) i
    have h2 := dist_le_pi_dist (u T) 0 i
    rw [Real.dist_eq] at h1 h2
    have := hδi i
    have k1 := (abs_le.1 (h1.trans hd'.le)).2
    have k2 := (abs_lt.1 (h2.trans_lt huT)).2
    simp only [Pi.zero_apply, sub_zero] at k2
    linarith
  have hvb := flow_inBox H L.c_nonneg hv (hv0 ▸ hb) T hT0
  have hlim := fam_flow_lower_quarter' hκ hl hγ hD hc (hv.shift hT0) (by simpa using hvb)
    (by simpa [(zMid_coords hκ hl hγ hD).1] using hvT (Sum.inl ()))
    (by simpa [(zMid_coords hκ hl hγ hD).2] using hvT (Sum.inr ()))
  exact ⟨v, hv, hv0, tendsto_of_shift T hlim⟩

/-! ## 5. Statement 4: the divide is met on every path from a silent start to a lit start -/

include hκ hl hγ hD in
/-- **Statement 4, the divide is crossed.** Along any path of starts in the box, continuous on
`[0, 1]`, from a start that ends silent (at `0`) to one that ends lit (at `1`), some start strictly
between ends at the middle state. No monotonicity of the path is needed for this part: the silent
starts and the lit starts are both open (statement 3), and an interval cannot be split into two
disjoint non-empty open pieces. The witness is the least upper bound of the silent parameters. -/
theorem path_meets_mid (hc : 0 < c ()) {p : ℝ → Unit ⊕ Unit → ℝ}
    (hp : ContinuousOn p (Icc 0 1))
    (hbox : ∀ s ∈ Icc (0 : ℝ) 1, InBox (famSystem hκ hl γ) (fun _ => γ) (p s))
    (h0 : EndsAt (famSystem hκ hl γ) c (p 0) 0)
    (h1 : EndsAt (famSystem hκ hl γ) c (p 1) (zUp hκ hl γ)) :
    ∃ s ∈ Ioo (0 : ℝ) 1, EndsAt (famSystem hκ hl γ) c (p s) (zMid hκ hl γ) := by
  have hγ0 := gamma_pos hκ hl hγ hD
  have H := famHyp hκ hl hγ0
  have L := fam_flowLip hκ hl hγ0 hc.le
  obtain ⟨n0m, n0u, nmu⟩ := rests_ne hκ hl hγ hD
  set Sx := {s | s ∈ Icc (0 : ℝ) 1 ∧ EndsAt (famSystem hκ hl γ) c (p s) 0} with hSx
  have h0S : (0 : ℝ) ∈ Sx := ⟨⟨le_rfl, zero_le_one⟩, h0⟩
  have hbdd : BddAbove Sx := ⟨1, fun s hs => hs.1.2⟩
  set s' := sSup Sx with hs'
  have hs'0 : 0 ≤ s' := le_csSup hbdd h0S
  have hs'1 : s' ≤ 1 := csSup_le ⟨0, h0S⟩ fun s hs => hs.1.2
  have hs'I : s' ∈ Icc (0 : ℝ) 1 := ⟨hs'0, hs'1⟩
  have hpb := hbox 1 ⟨zero_le_one, le_rfl⟩
  have hp0 := hbox 0 ⟨le_rfl, zero_le_one⟩
  -- nearby parameters give nearby starts
  have hnear : ∀ ε > 0, ∃ η > 0, ∀ s ∈ Icc (0 : ℝ) 1, dist s s' < η → dist (p s) (p s') < ε :=
    fun ε hε => Metric.continuousWithinAt_iff.1 (hp s' hs'I) ε hε
  rcases fam_fate hκ hl hγ hD hc (hbox s' hs'I) with hS | hM | hU
  · exfalso
    have hne1 : s' ≠ 1 := by
      intro h; rw [h] at hS; exact n0u (EndsAt.unique H L hpb hS h1)
    have hlt : s' < 1 := lt_of_le_of_ne hs'1 hne1
    obtain ⟨ε, hε, hεb⟩ := silent_open hκ hl hγ hD hc (hbox s' hs'I) hS
    obtain ⟨η, hη, hηb⟩ := hnear ε hε
    set s := min (s' + η / 2) 1
    have hsI : s ∈ Icc (0 : ℝ) 1 := ⟨by positivity, min_le_right _ _⟩
    have hss : s' < s := lt_min (by linarith) hlt
    have hds : dist s s' < η := by
      rw [Real.dist_eq, abs_of_pos (by linarith)]
      have : s ≤ s' + η / 2 := min_le_left _ _
      linarith
    have hsS : s ∈ Sx := ⟨hsI, hεb _ (hbox s hsI) (hηb s hsI hds)⟩
    exact absurd (le_csSup hbdd hsS) (not_le.2 hss)
  · refine ⟨s', ⟨lt_of_le_of_ne hs'0 ?_, lt_of_le_of_ne hs'1 ?_⟩, hM⟩
    · intro h; rw [← h] at hM; exact n0m (EndsAt.unique H L hp0 h0 hM)
    · intro h; rw [h] at hM; exact nmu (EndsAt.unique H L hpb hM h1)
  · exfalso
    have hne0 : s' ≠ 0 := by
      intro h; rw [h] at hU; exact n0u (EndsAt.unique H L hp0 h0 hU)
    obtain ⟨ε, hε, hεb⟩ := lit_open hκ hl hγ hD hc (hbox s' hs'I) hU
    obtain ⟨η, hη, hηb⟩ := hnear ε hε
    obtain ⟨s, hsS, hsl⟩ := exists_lt_of_lt_csSup ⟨0, h0S⟩ (show s' - η < s' by linarith)
    have hsle : s ≤ s' := le_csSup hbdd hsS
    have hds : dist s s' < η := by
      rw [Real.dist_eq, abs_lt]; constructor <;> linarith
    have hlit := hεb _ (hbox s hsS.1) (hηb s hsS.1 hds)
    exact n0u (EndsAt.unique H L (hbox s hsS.1) hsS.2 hlit)

include hκ hl hγ hD in
/-- **Statement 4, the order of the pieces.** Along a path of starts in the box that is
non-decreasing in both coordinates, the parameters whose start ends silent form an initial piece
(closed downward) and those whose start ends lit a final piece (closed upward). -/
theorem path_pieces (hc : 0 < c ()) {p : ℝ → Unit ⊕ Unit → ℝ}
    (hmono : MonotoneOn p (Icc 0 1))
    (hbox : ∀ s ∈ Icc (0 : ℝ) 1, InBox (famSystem hκ hl γ) (fun _ => γ) (p s))
    {s t : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (ht : t ∈ Icc (0 : ℝ) 1) (hst : s ≤ t) :
    (EndsAt (famSystem hκ hl γ) c (p t) 0 → EndsAt (famSystem hκ hl γ) c (p s) 0) ∧
      (EndsAt (famSystem hκ hl γ) c (p s) (zUp hκ hl γ) →
        EndsAt (famSystem hκ hl γ) c (p t) (zUp hκ hl γ)) :=
  ⟨silent_lower hκ hl hγ hD hc (hbox t ht) (hbox s hs) (hmono hs ht hst),
    lit_upper hκ hl hγ hD hc (hbox s hs) (hbox t ht) (hmono hs ht hst)⟩

end Family

/-! ## 6. Two different starts never meet (backward uniqueness on the box) -/

section NoMerge

variable {X S : Type*} [Fintype X] [Fintype S]
variable {W : System X S} {G : X → ℝ} {c Lg : X → ℝ} {Lr : S → ℝ}

/-- **Two solutions from different starts in the box never meet** (`Hyp`, `FlowLip`): the sum of
squared gaps falls at most exponentially, `ψ t ≥ ψ 0 · e^{-2 n K t}` with `K = lipK` and `n` the
number of coordinates. -/
theorem flow_ne_of_ne (H : W.Hyp G) (L : FlowLip W G c Lg Lr) {u v : ℝ → X ⊕ S → ℝ}
    (hu : IsFlow W c u) (hv : IsFlow W c v) (hu0 : InBox W G (u 0)) (hv0 : InBox W G (v 0))
    (hne : u 0 ≠ v 0) : ∀ t, 0 ≤ t → u t ≠ v t := by
  have hub := flow_inBox H L.c_nonneg hu hu0
  have hvb := flow_inBox H L.c_nonneg hv hv0
  set K := lipK W G c Lg Lr
  have hK : 0 ≤ K := lipK_nonneg H L
  set n : ℝ := (Fintype.card (X ⊕ S) : ℝ)
  set a := 2 * n * K
  have ha : 0 ≤ a := by positivity
  set ψ : ℝ → ℝ := fun t => ∑ i, (u t i - v t i) ^ 2 with hψ
  set ψ' : ℝ → ℝ := fun t => ∑ i, 2 * (u t i - v t i) *
    (field W c (u t) i - field W c (v t) i) with hψ'
  have hd : ∀ t, 0 ≤ t → HasDerivAt ψ (ψ' t) t := fun t ht =>
    HasDerivAt.fun_sum (u := Finset.univ) (A := fun i s => (u s i - v s i) ^ 2)
      (A' := fun i => 2 * (u t i - v t i) * (field W c (u t) i - field W c (v t) i)) (x := t)
      (fun i _ => by
        have := ((hu t ht i).fun_sub (hv t ht i)).fun_pow 2
        convert this using 1; push_cast; ring)
  have hsq : ∀ t, 0 ≤ t → dist (u t) (v t) ^ 2 ≤ ψ t := by
    intro t ht
    have hle : dist (u t) (v t) ≤ Real.sqrt (ψ t) := by
      refine (dist_pi_le_iff (Real.sqrt_nonneg _)).2 fun i => ?_
      rw [Real.dist_eq]
      exact Real.abs_le_sqrt (single_le_sum (f := fun i => (u t i - v t i) ^ 2)
        (fun j _ => sq_nonneg _) (mem_univ i))
    have hψ0 : 0 ≤ ψ t := sum_nonneg fun i _ => sq_nonneg _
    calc dist (u t) (v t) ^ 2 ≤ Real.sqrt (ψ t) ^ 2 := pow_le_pow_left₀ dist_nonneg hle 2
      _ = ψ t := Real.sq_sqrt hψ0
  have hlow : ∀ t, 0 ≤ t → -(a * ψ t) ≤ ψ' t := by
    intro t ht
    have hF := field_dist_le H L (c := c) (hvb t ht) (hub t ht)
    have each : ∀ i, -(2 * K * dist (u t) (v t) ^ 2) ≤
        2 * (u t i - v t i) * (field W c (u t) i - field W c (v t) i) := by
      intro i
      have h1 : |u t i - v t i| ≤ dist (u t) (v t) := by
        rw [← Real.dist_eq]; exact dist_le_pi_dist _ _ i
      have h2 : |field W c (u t) i - field W c (v t) i| ≤ K * dist (u t) (v t) := by
        rw [← Real.dist_eq]; exact (dist_le_pi_dist _ _ i).trans hF
      have h3 : |2 * (u t i - v t i) * (field W c (u t) i - field W c (v t) i)| ≤
          2 * K * dist (u t) (v t) ^ 2 := by
        rw [abs_mul, abs_mul, abs_two]
        have := mul_le_mul h1 h2 (abs_nonneg _) dist_nonneg
        nlinarith [abs_nonneg (u t i - v t i)]
      exact (abs_le.1 h3).1
    have hsum := sum_le_sum fun i (_ : i ∈ (univ : Finset (X ⊕ S))) => each i
    rw [sum_const, card_univ, nsmul_eq_mul] at hsum
    have h4 := mul_le_mul_of_nonneg_left (hsq t ht) (by positivity : 0 ≤ 2 * n * K)
    show -(a * ψ t) ≤ ψ' t
    have : -(a * ψ t) ≤ ↑(Fintype.card (X ⊕ S)) * -(2 * K * dist (u t) (v t) ^ 2) := by
      show -(2 * n * K * ψ t) ≤ n * -(2 * K * dist (u t) (v t) ^ 2)
      nlinarith
    exact this.trans hsum
  -- ψ t ≥ ψ 0 e^{-a t}
  have hg := nonneg_of_deriv_ge (f := fun t => ψ t - ψ 0 * exp (-a * t))
    (f' := fun t => ψ' t - ψ 0 * (exp (-a * t) * -a)) (a := a)
    (fun t ht => (hd t ht).sub (((hasDerivAt_id t).const_mul (-a)).exp.const_mul (ψ 0) |>.congr_deriv
      (by simp)))
    (fun t ht => by have := hlow t ht; nlinarith [exp_pos (-a * t)]) (by simp)
  have hψ0 : 0 < ψ 0 := by
    obtain ⟨i, hi⟩ := Function.ne_iff.1 hne
    have : 0 < (u 0 i - v 0 i) ^ 2 := by
      have : u 0 i - v 0 i ≠ 0 := sub_ne_zero.2 hi
      positivity
    exact this.trans_le (single_le_sum (f := fun i => (u 0 i - v 0 i) ^ 2)
      (fun j _ => sq_nonneg _) (mem_univ i))
  intro t ht heq
  have h1 := hg t ht
  have h2 : ψ t = 0 := by simp [hψ, heq]
  simp only [h2] at h1
  have := mul_pos hψ0 (exp_pos (-a * t))
  linarith

end NoMerge

/-! ## 7. Statement 5 for C-049's worked example: the divide is met exactly once

The middle state `(sending 1/2, store 2/5)` repels along the increasing direction: with the weights
`1` on the sending and `τ/2` on the store, the weighted gap between two ordered states near the
middle state never shrinks (the weights are a positive left vector of the linearised law there,
`w J = (2τ/15, 5τ/12)` with both entries positive). So two ordered runs that both go to the middle
state would keep a positive weighted gap, which is impossible. -/

section C049

open ObeliskV1.CoupledMemory

/-- **The weighted gap grows near the middle state** (worked example, any rate `τ > 0`). For two
ordered states with sendings in `[49/100, 51/100]` and stores in `[39/100, 41/100]`, the rate of
`gap(sending) + (τ/2) · gap(store)` is at least `0`. -/
theorem c049_weighted_gap_rate {τ : ℝ} (hτ : 0 < τ) {z z' : Unit ⊕ Unit → ℝ} (hzz : z ≤ z')
    (hx : 49 / 100 ≤ z (Sum.inl ())) (hx' : z' (Sum.inl ()) ≤ 51 / 100)
    (hy : 39 / 100 ≤ z (Sum.inr ())) (hy' : z' (Sum.inr ()) ≤ 41 / 100) :
    0 ≤ (field c049W (fun _ => τ) z' (Sum.inl ()) - field c049W (fun _ => τ) z (Sum.inl ())) +
      τ / 2 * (field c049W (fun _ => τ) z' (Sum.inr ()) -
        field c049W (fun _ => τ) z (Sum.inr ())) := by
  have hle := le_iff2.1 hzz
  set x := z (Sum.inl ()) with hxd
  set x' := z' (Sum.inl ()) with hx'd
  set y := z (Sum.inr ()) with hyd
  set y' := z' (Sum.inr ()) with hy'd
  obtain ⟨hdx, hdy⟩ := hle
  obtain ⟨a1, a2⟩ := c049_field τ z (by linarith) (by linarith)
  obtain ⟨b1, b2⟩ := c049_field τ z' (by linarith) (by linarith)
  rw [a1, a2, b1, b2]
  unfold placeRate
  rw [patchE_eq, patchE_eq, answer_of_pos (by nlinarith), answer_of_pos (by nlinarith)]
  have hb : 0 ≤ y * x := by nlinarith
  have hb' : 0 ≤ y' * x' := by nlinarith
  set D := (y * x + 1) * (y' * x' + 1) with hD
  have hD0 : 0 < D := by positivity
  have hDle : D ≤ 147 / 100 := by
    have h1 : y * x ≤ 41 / 100 * (51 / 100) := by nlinarith
    have h2 : y' * x' ≤ 41 / 100 * (51 / 100) := by nlinarith
    have := mul_le_mul (by linarith : y * x + 1 ≤ 41 / 100 * (51 / 100) + 1)
      (by linarith : y' * x' + 1 ≤ 41 / 100 * (51 / 100) + 1) (by linarith) (by norm_num)
    linarith
  have hA : 0 ≤ 3 * y' / D - 1 + (1 - y') / 2 := by
    have : (1 + y') / 2 ≤ 3 * y' / D := by
      rw [le_div_iff₀ hD0]; nlinarith
    linarith
  have hB : 0 ≤ 3 * x / D - (x + 3 / 4) / 2 := by
    have : (x + 3 / 4) / 2 ≤ 3 * x / D := by
      rw [le_div_iff₀ hD0]; nlinarith
    linarith
  have key : τ * (3 * (y' * x') / (y' * x' + 1) - x') - τ * (3 * (y * x) / (y * x + 1) - x) +
      τ / 2 * ((1 - y') * x' - 3 / 4 * y' - ((1 - y) * x - 3 / 4 * y)) =
      τ * ((x' - x) * (3 * y' / D - 1 + (1 - y') / 2) + (y' - y) * (3 * x / D - (x + 3 / 4) / 2)) := by
    rw [hD]; field_simp; ring
  rw [key]
  exact mul_nonneg hτ.le (add_nonneg (mul_nonneg (by linarith) hA) (mul_nonneg (by linarith) hB))

theorem c049_mid_coords : zMid one_pos h34 3 (Sum.inl ()) = 1 / 2 ∧
    zMid one_pos h34 3 (Sum.inr ()) = 2 / 5 := by
  obtain ⟨a, b⟩ := zMid_coords one_pos h34 c049_fold.1 c049_fold.2
  rw [a, b, c049_mid_store, c049_values.1]; exact ⟨rfl, rfl⟩

/-- **Statement 5 (worked example): no two distinct ordered starts both end at the middle state.**
For C-049's example with any rate `τ > 0`: if two solutions start in the box, one at or below the
other in both coordinates and not equal, they do not both converge to the middle state. -/
theorem c049_mid_not_twice {τ : ℝ} (hτ : 0 < τ) {u v : ℝ → Unit ⊕ Unit → ℝ}
    (hu : IsFlow c049W (fun _ => τ) u) (hv : IsFlow c049W (fun _ => τ) v)
    (hu0 : InBox c049W (fun _ => 3) (u 0)) (hv0 : InBox c049W (fun _ => 3) (v 0))
    (huv : u 0 ≤ v 0) (hne : u 0 ≠ v 0)
    (hut : Tendsto u atTop (𝓝 (zMid one_pos h34 3)))
    (hvt : Tendsto v atTop (𝓝 (zMid one_pos h34 3))) : False := by
  have H := famHyp one_pos h34 (by norm_num : (0 : ℝ) < 3)
  have L := fam_flowLip one_pos h34 (by norm_num : (0 : ℝ) < 3) (c := fun _ => τ) hτ.le
  obtain ⟨m1, m2⟩ := c049_mid_coords
  have hord : ∀ t, 0 ≤ t → u t ≤ v t := flow_compare (W := c049W) H L hv hu hv0 hu0 huv
  have hnm := flow_ne_of_ne (W := c049W) H L hu hv hu0 hv0 hne
  -- near the middle state from some time on
  have ev : ∀ (w : ℝ → Unit ⊕ Unit → ℝ), Tendsto w atTop (𝓝 (zMid one_pos h34 3)) →
      ∀ᶠ t in atTop, w t (Sum.inl ()) ∈ Ioo (49 / 100 : ℝ) (51 / 100) ∧
        w t (Sum.inr ()) ∈ Ioo (39 / 100 : ℝ) (41 / 100) := by
    intro w hw
    have h1 := tendsto_pi_nhds.1 hw (Sum.inl ())
    have h2 := tendsto_pi_nhds.1 hw (Sum.inr ())
    rw [m1] at h1; rw [m2] at h2
    exact (h1.eventually (Ioo_mem_nhds (by norm_num) (by norm_num))).and
      (h2.eventually (Ioo_mem_nhds (by norm_num) (by norm_num)))
  obtain ⟨T, hT⟩ := eventually_atTop.1 (((ev u hut).and (ev v hvt)).and
    (eventually_ge_atTop (0 : ℝ)))
  have hT0 : 0 ≤ T := (hT T le_rfl).2
  -- the weighted gap
  set φ : ℝ → ℝ := fun t => (v t (Sum.inl ()) - u t (Sum.inl ())) +
    τ / 2 * (v t (Sum.inr ()) - u t (Sum.inr ())) with hφ
  have hφd : ∀ t, 0 ≤ t → HasDerivAt φ
      ((field c049W (fun _ => τ) (v t) (Sum.inl ()) - field c049W (fun _ => τ) (u t) (Sum.inl ())) +
        τ / 2 * (field c049W (fun _ => τ) (v t) (Sum.inr ()) -
          field c049W (fun _ => τ) (u t) (Sum.inr ()))) t := fun t ht =>
    ((hv t ht _).sub (hu t ht _)).add (((hv t ht _).sub (hu t ht _)).const_mul (τ / 2))
  have hgrow := nonneg_of_deriv_ge (f := fun t => φ (t + T) - φ T) (a := 0)
    (f' := fun t => (field c049W (fun _ => τ) (v (t + T)) (Sum.inl ()) -
        field c049W (fun _ => τ) (u (t + T)) (Sum.inl ())) +
        τ / 2 * (field c049W (fun _ => τ) (v (t + T)) (Sum.inr ()) -
          field c049W (fun _ => τ) (u (t + T)) (Sum.inr ())))
    (fun t ht => by
      have := (hφd (t + T) (by linarith)).comp_add_const t T
      simpa using this.sub_const (φ T))
    (fun t ht => by
      obtain ⟨⟨⟨hu1, hu2⟩, ⟨hv1, hv2⟩⟩, -⟩ := hT (t + T) (by linarith)
      have := c049_weighted_gap_rate hτ (hord (t + T) (by linarith)) hu1.1.le hv1.2.le hu2.1.le
        hv2.2.le
      simpa using this)
    (by simp)
  -- the weighted gap is positive at `T`
  have hφT : 0 < φ T := by
    have hle := le_iff2.1 (hord T hT0)
    have hne' := hnm T hT0
    by_contra hcon; push Not at hcon
    have hc' : (v T (Sum.inl ()) - u T (Sum.inl ())) +
        τ / 2 * (v T (Sum.inr ()) - u T (Sum.inr ())) ≤ 0 := hcon
    have hB : 0 ≤ τ / 2 * (v T (Sum.inr ()) - u T (Sum.inr ())) :=
      mul_nonneg (by linarith) (sub_nonneg.2 hle.2)
    apply hne'
    refine eq_iff2.2 ⟨by linarith, ?_⟩
    have h2 : v T (Sum.inr ()) - u T (Sum.inr ()) ≤ 0 := by
      by_contra h; push Not at h
      have := mul_pos (by linarith : (0:ℝ) < τ / 2) h; linarith
    linarith
  -- but it tends to `0`
  have hφt : Tendsto φ atTop (𝓝 0) := by
    have h1 := (tendsto_pi_nhds.1 hvt (Sum.inl ())).sub (tendsto_pi_nhds.1 hut (Sum.inl ()))
    have h2 := (tendsto_pi_nhds.1 hvt (Sum.inr ())).sub (tendsto_pi_nhds.1 hut (Sum.inr ()))
    have := h1.add (h2.const_mul (τ / 2))
    simpa using this
  have hlim : φ T ≤ 0 := by
    refine ge_of_tendsto hφt ?_
    filter_upwards [eventually_ge_atTop T] with t ht
    have := hgrow (t - T) (by linarith)
    simp only [sub_add_cancel] at this
    linarith
  linarith

/-- Statement 5 in the language of fates. -/
theorem c049_mid_not_twice' {τ : ℝ} (hτ : 0 < τ) {a b : Unit ⊕ Unit → ℝ}
    (ha : InBox c049W (fun _ => 3) a) (hb : InBox c049W (fun _ => 3) b) (hab : a ≤ b)
    (hne : a ≠ b) (hma : EndsAt c049W (fun _ => τ) a (zMid one_pos h34 3))
    (hmb : EndsAt c049W (fun _ => τ) b (zMid one_pos h34 3)) : False := by
  obtain ⟨u, hu, hu0, hut⟩ := hma
  obtain ⟨v, hv, hv0, hvt⟩ := hmb
  exact c049_mid_not_twice hτ hu hv (hu0 ▸ ha) (hv0 ▸ hb) (by rw [hu0, hv0]; exact hab)
    (by rw [hu0, hv0]; exact hne) hut hvt

/-- **Statement 5, on a path (worked example, any rate `τ > 0`).** Along a path of starts in the
box, continuous on `[0, 1]`, non-decreasing in both coordinates and never repeating a start (for
instance strictly increasing in both coordinates), from a start that ends silent to one that ends
lit: exactly one parameter `s` has its start end at the middle state; every start before it ends
silent and every start after it ends lit. -/
theorem c049_path_exactly_once {τ : ℝ} (hτ : 0 < τ) {p : ℝ → Unit ⊕ Unit → ℝ}
    (hp : ContinuousOn p (Icc 0 1)) (hmono : MonotoneOn p (Icc 0 1)) (hinj : InjOn p (Icc 0 1))
    (hbox : ∀ s ∈ Icc (0 : ℝ) 1, InBox c049W (fun _ => 3) (p s))
    (h0 : EndsAt c049W (fun _ => τ) (p 0) 0)
    (h1 : EndsAt c049W (fun _ => τ) (p 1) (zUp one_pos h34 3)) :
    ∃ s ∈ Ioo (0 : ℝ) 1, EndsAt c049W (fun _ => τ) (p s) (zMid one_pos h34 3) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, t < s → EndsAt c049W (fun _ => τ) (p t) 0) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, s < t → EndsAt c049W (fun _ => τ) (p t) (zUp one_pos h34 3)) ∧
      ∀ t ∈ Icc (0 : ℝ) 1, EndsAt c049W (fun _ => τ) (p t) (zMid one_pos h34 3) → t = s := by
  have hf := c049_fold
  have H := famHyp one_pos h34 (by norm_num : (0 : ℝ) < 3)
  have L := fam_flowLip one_pos h34 (by norm_num : (0 : ℝ) < 3) (c := fun _ => τ) hτ.le
  obtain ⟨n0m, n0u, nmu⟩ := rests_ne one_pos h34 hf.1 hf.2
  obtain ⟨s, hs, hsm⟩ := path_meets_mid one_pos h34 hf.1 hf.2 (c := fun _ => τ) hτ hp hbox h0 h1
  have hsI : s ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self hs
  have hnot : ∀ t ∈ Icc (0 : ℝ) 1, t ≠ s →
      ¬ EndsAt c049W (fun _ => τ) (p t) (zMid one_pos h34 3) := by
    intro t ht hts hm
    rcases lt_or_gt_of_ne hts with h | h
    · exact c049_mid_not_twice' hτ (hbox t ht) (hbox s hsI) (hmono ht hsI h.le)
        (fun e => hts (hinj ht hsI e)) hm hsm
    · exact c049_mid_not_twice' hτ (hbox s hsI) (hbox t ht) (hmono hsI ht h.le)
        (fun e => hts (hinj ht hsI e.symm)) hsm hm
  refine ⟨s, hs, hsm, fun t ht hts => ?_, fun t ht hts => ?_, fun t ht hm => ?_⟩
  · rcases fam_fate one_pos h34 hf.1 hf.2 (c := fun _ => τ) hτ (hbox t ht) with h | h | h
    · exact h
    · exact absurd h (hnot t ht hts.ne)
    · exfalso
      have := lit_upper one_pos h34 hf.1 hf.2 (c := fun _ => τ) hτ (hbox t ht) (hbox s hsI)
        (hmono ht hsI hts.le) h
      exact nmu (EndsAt.unique H L (hbox s hsI) hsm this)
  · rcases fam_fate one_pos h34 hf.1 hf.2 (c := fun _ => τ) hτ (hbox t ht) with h | h | h
    · exfalso
      have := silent_lower one_pos h34 hf.1 hf.2 (c := fun _ => τ) hτ (hbox t ht) (hbox s hsI)
        (hmono hsI ht hts.le) h
      exact n0m (EndsAt.unique H L (hbox s hsI) this hsm)
    · exact absurd h (hnot t ht hts.ne')
    · exact h
  · by_contra hts; exact hnot t ht hts hm

/-! ## 8. Statement 7: C-049's own runs (share in `[0, 1]`, sending in `[0, 3]`) -/

/-- A C-049 run with start in range is a flow whose fate is its limit. -/
theorem c049_run_tendsto_iff {τ : ℝ} (hτ : 0 < τ) {ρ e : ℝ → ℝ} (hrun : IsRun τ ρ e)
    (hρ0 : 0 ≤ ρ 0) (hρ1 : ρ 0 ≤ 1) (he0 : 0 ≤ e 0) (he3 : e 0 ≤ 3) (p : Unit ⊕ Unit → ℝ) :
    Tendsto (ofRun ρ e) atTop (𝓝 p) ↔ EndsAt c049W (fun _ => τ) (ofRun ρ e 0) p := by
  have H := famHyp one_pos h34 (by norm_num : (0 : ℝ) < 3)
  have L := fam_flowLip one_pos h34 (by norm_num : (0 : ℝ) < 3) (c := fun _ => τ) hτ.le
  have hf := ofRun_isFlow hτ.le hrun hρ0 hρ1 he0
  constructor
  · exact fun h => ⟨_, hf, rfl, h⟩
  · exact fun h => h.tendsto H L (ofRun_inBox hρ0 hρ1 he0 he3) hf rfl

theorem ofRun_tendsto_iff {ρ e : ℝ → ℝ} {a b : ℝ} :
    Tendsto (ofRun ρ e) atTop (𝓝 (Sum.elim (fun _ => b) (fun _ => a))) ↔
      Tendsto ρ atTop (𝓝 a) ∧ Tendsto e atTop (𝓝 b) := by
  rw [tendsto_pi_nhds]
  constructor
  · intro h; exact ⟨h (Sum.inr ()), h (Sum.inl ())⟩
  · rintro ⟨h1, h2⟩ i; rcases i with ⟨⟩ | ⟨⟩
    · exact h2
    · exact h1

theorem c049_zero_eq : (0 : Unit ⊕ Unit → ℝ) = Sum.elim (fun _ => 0) (fun _ => 0) := by
  funext i; rcases i with ⟨⟩ | ⟨⟩ <;> rfl

theorem c049_zMid_eq : zMid one_pos h34 3 = Sum.elim (fun _ => 1 / 2) (fun _ => 2 / 5) := by
  funext i; rcases i with ⟨⟨⟩⟩ | ⟨⟨⟩⟩
  · exact c049_mid_coords.1
  · exact c049_mid_coords.2

theorem c049_zUp_eq : zUp one_pos h34 3 = Sum.elim (fun _ => 3 / 2) (fun _ => 2 / 3) := by
  funext i; rcases i with ⟨⟨⟩⟩ | ⟨⟨⟩⟩
  · exact c049_zUp.1
  · exact c049_zUp.2

/-- **Statement 7, every run converges.** For C-049's example with any rate `τ > 0`, every run
whose share starts in `[0, 1]` and whose sending starts in `[0, 3]` converges to silence `(0, 0)`,
the middle state `(2/5, 1/2)` or the lit state `(2/3, 3/2)` (share, sending). -/
theorem c049_run_converges {τ : ℝ} (hτ : 0 < τ) {ρ e : ℝ → ℝ} (hrun : IsRun τ ρ e)
    (hρ0 : 0 ≤ ρ 0) (hρ1 : ρ 0 ≤ 1) (he0 : 0 ≤ e 0) (he3 : e 0 ≤ 3) :
    (Tendsto ρ atTop (𝓝 0) ∧ Tendsto e atTop (𝓝 0)) ∨
      (Tendsto ρ atTop (𝓝 (2 / 5)) ∧ Tendsto e atTop (𝓝 (1 / 2))) ∨
      (Tendsto ρ atTop (𝓝 (2 / 3)) ∧ Tendsto e atTop (𝓝 (3 / 2))) := by
  have hf := ofRun_isFlow hτ.le hrun hρ0 hρ1 he0
  rcases fam_converges one_pos h34 c049_fold.1 c049_fold.2 (c := fun _ => τ) hτ hf
    (ofRun_inBox hρ0 hρ1 he0 he3) with h | h | h
  · rw [c049_zero_eq] at h; exact Or.inl (ofRun_tendsto_iff.1 h)
  · rw [c049_zMid_eq] at h; exact Or.inr (Or.inl (ofRun_tendsto_iff.1 h))
  · rw [c049_zUp_eq] at h; exact Or.inr (Or.inr (ofRun_tendsto_iff.1 h))

/-- **Statement 7, the lit starts are an upper set.** If a run (share and sending starting in
range) tends to the lit state, every run starting in range at or above it in both share and
sending does too. -/
theorem c049_run_lit_upper {τ : ℝ} (hτ : 0 < τ) {ρ e ρ' e' : ℝ → ℝ} (hrun : IsRun τ ρ e)
    (hrun' : IsRun τ ρ' e') (hρ0 : 0 ≤ ρ 0) (he0 : 0 ≤ e 0) (hρ1' : ρ' 0 ≤ 1) (he3' : e' 0 ≤ 3)
    (hρ : ρ 0 ≤ ρ' 0) (he : e 0 ≤ e' 0)
    (hlit : Tendsto ρ atTop (𝓝 (2 / 3)) ∧ Tendsto e atTop (𝓝 (3 / 2))) :
    Tendsto ρ' atTop (𝓝 (2 / 3)) ∧ Tendsto e' atTop (𝓝 (3 / 2)) := by
  have hb := ofRun_inBox hρ0 (hρ.trans hρ1') he0 (he.trans he3')
  have hb' := ofRun_inBox (hρ0.trans hρ) hρ1' (he0.trans he) he3'
  have h1 := (c049_run_tendsto_iff hτ hrun hρ0 (hρ.trans hρ1') he0 (he.trans he3') (zUp one_pos h34 3)).1
    (by rw [c049_zUp_eq]; exact ofRun_tendsto_iff.2 hlit)
  have h2 := lit_upper one_pos h34 c049_fold.1 c049_fold.2 (c := fun _ => τ) hτ hb hb'
    (le_iff2.2 ⟨he, hρ⟩) h1
  have := (c049_run_tendsto_iff hτ hrun' (hρ0.trans hρ) hρ1' (he0.trans he) he3' _).2 h2
  rw [c049_zUp_eq] at this
  exact ofRun_tendsto_iff.1 this

/-- **Statement 7, the silent starts are a lower set.** -/
theorem c049_run_silent_lower {τ : ℝ} (hτ : 0 < τ) {ρ e ρ' e' : ℝ → ℝ} (hrun : IsRun τ ρ e)
    (hrun' : IsRun τ ρ' e') (hρ0' : 0 ≤ ρ' 0) (he0' : 0 ≤ e' 0) (hρ1 : ρ 0 ≤ 1) (he3 : e 0 ≤ 3)
    (hρ : ρ' 0 ≤ ρ 0) (he : e' 0 ≤ e 0)
    (hsil : Tendsto ρ atTop (𝓝 0) ∧ Tendsto e atTop (𝓝 0)) :
    Tendsto ρ' atTop (𝓝 0) ∧ Tendsto e' atTop (𝓝 0) := by
  have hb := ofRun_inBox (hρ0'.trans hρ) hρ1 (he0'.trans he) he3
  have hb' := ofRun_inBox hρ0' (hρ.trans hρ1) he0' (he.trans he3)
  have h1 := (c049_run_tendsto_iff hτ hrun (hρ0'.trans hρ) hρ1 (he0'.trans he) he3 0).1
    (by rw [c049_zero_eq]; exact ofRun_tendsto_iff.2 hsil)
  have h2 := silent_lower one_pos h34 c049_fold.1 c049_fold.2 (c := fun _ => τ) hτ hb hb'
    (le_iff2.2 ⟨he, hρ⟩) h1
  have := (c049_run_tendsto_iff hτ hrun' hρ0' (hρ.trans hρ1) he0' (he.trans he3) _).2 h2
  rw [c049_zero_eq] at this
  exact ofRun_tendsto_iff.1 this

/-- **Statement 7 with statement 5: two different ordered runs do not both tend to the middle
state.** -/
theorem c049_run_mid_not_twice {τ : ℝ} (hτ : 0 < τ) {ρ e ρ' e' : ℝ → ℝ} (hrun : IsRun τ ρ e)
    (hrun' : IsRun τ ρ' e') (hρ0 : 0 ≤ ρ 0) (he0 : 0 ≤ e 0) (hρ1' : ρ' 0 ≤ 1) (he3' : e' 0 ≤ 3)
    (hρ : ρ 0 ≤ ρ' 0) (he : e 0 ≤ e' 0) (hne : ρ 0 ≠ ρ' 0 ∨ e 0 ≠ e' 0)
    (hm : Tendsto ρ atTop (𝓝 (2 / 5)) ∧ Tendsto e atTop (𝓝 (1 / 2)))
    (hm' : Tendsto ρ' atTop (𝓝 (2 / 5)) ∧ Tendsto e' atTop (𝓝 (1 / 2))) : False := by
  have hf := ofRun_isFlow hτ.le hrun hρ0 (hρ.trans hρ1') he0
  have hf' := ofRun_isFlow hτ.le hrun' (hρ0.trans hρ) hρ1' (he0.trans he)
  refine c049_mid_not_twice hτ hf hf' (ofRun_inBox hρ0 (hρ.trans hρ1') he0 (he.trans he3'))
    (ofRun_inBox (hρ0.trans hρ) hρ1' (he0.trans he) he3') (le_iff2.2 ⟨he, hρ⟩) ?_
    (by rw [c049_zMid_eq]; exact ofRun_tendsto_iff.2 hm)
    (by rw [c049_zMid_eq]; exact ofRun_tendsto_iff.2 hm')
  intro h
  have h1 := congrFun h (Sum.inl ())
  have h2 := congrFun h (Sum.inr ())
  rcases hne with k | k
  · exact k h2
  · exact k h1

/-- **Statement 7, the lit starts are open.** If a run starting in range tends to the lit state,
there is `ε > 0` such that every run starting in range with share and sending each within `ε` of
its starts tends to the lit state too. -/
theorem c049_run_lit_open {τ : ℝ} (hτ : 0 < τ) {ρ e : ℝ → ℝ} (hrun : IsRun τ ρ e)
    (hρ0 : 0 ≤ ρ 0) (hρ1 : ρ 0 ≤ 1) (he0 : 0 ≤ e 0) (he3 : e 0 ≤ 3)
    (hlit : Tendsto ρ atTop (𝓝 (2 / 3)) ∧ Tendsto e atTop (𝓝 (3 / 2))) :
    ∃ ε > 0, ∀ ρ' e' : ℝ → ℝ, IsRun τ ρ' e' → 0 ≤ ρ' 0 → ρ' 0 ≤ 1 → 0 ≤ e' 0 → e' 0 ≤ 3 →
      |ρ' 0 - ρ 0| < ε → |e' 0 - e 0| < ε →
      Tendsto ρ' atTop (𝓝 (2 / 3)) ∧ Tendsto e' atTop (𝓝 (3 / 2)) := by
  have h1 := (c049_run_tendsto_iff hτ hrun hρ0 hρ1 he0 he3 (zUp one_pos h34 3)).1
    (by rw [c049_zUp_eq]; exact ofRun_tendsto_iff.2 hlit)
  obtain ⟨ε, hε, hb⟩ := lit_open one_pos h34 c049_fold.1 c049_fold.2 (c := fun _ => τ) hτ
    (ofRun_inBox hρ0 hρ1 he0 he3) h1
  refine ⟨ε, hε, fun ρ' e' hrun' a0 a1 b0 b3 hdρ hde => ?_⟩
  have hd : dist (ofRun ρ' e' 0) (ofRun ρ e 0) < ε := by
    refine (dist_pi_lt_iff hε).2 fun i => ?_
    rcases i with ⟨⟩ | ⟨⟩
    · rw [Real.dist_eq]; exact hde
    · rw [Real.dist_eq]; exact hdρ
  have := (c049_run_tendsto_iff hτ hrun' a0 a1 b0 b3 _).2 (hb _ (ofRun_inBox a0 a1 b0 b3) hd)
  rw [c049_zUp_eq] at this
  exact ofRun_tendsto_iff.1 this

/-- **Statement 7, the silent starts are open.** -/
theorem c049_run_silent_open {τ : ℝ} (hτ : 0 < τ) {ρ e : ℝ → ℝ} (hrun : IsRun τ ρ e)
    (hρ0 : 0 ≤ ρ 0) (hρ1 : ρ 0 ≤ 1) (he0 : 0 ≤ e 0) (he3 : e 0 ≤ 3)
    (hsil : Tendsto ρ atTop (𝓝 0) ∧ Tendsto e atTop (𝓝 0)) :
    ∃ ε > 0, ∀ ρ' e' : ℝ → ℝ, IsRun τ ρ' e' → 0 ≤ ρ' 0 → ρ' 0 ≤ 1 → 0 ≤ e' 0 → e' 0 ≤ 3 →
      |ρ' 0 - ρ 0| < ε → |e' 0 - e 0| < ε →
      Tendsto ρ' atTop (𝓝 0) ∧ Tendsto e' atTop (𝓝 0) := by
  have h1 := (c049_run_tendsto_iff hτ hrun hρ0 hρ1 he0 he3 0).1
    (by rw [c049_zero_eq]; exact ofRun_tendsto_iff.2 hsil)
  obtain ⟨ε, hε, hb⟩ := silent_open one_pos h34 c049_fold.1 c049_fold.2 (c := fun _ => τ) hτ
    (ofRun_inBox hρ0 hρ1 he0 he3) h1
  refine ⟨ε, hε, fun ρ' e' hrun' a0 a1 b0 b3 hdρ hde => ?_⟩
  have hd : dist (ofRun ρ' e' 0) (ofRun ρ e 0) < ε := by
    refine (dist_pi_lt_iff hε).2 fun i => ?_
    rcases i with ⟨⟩ | ⟨⟩
    · rw [Real.dist_eq]; exact hde
    · rw [Real.dist_eq]; exact hdρ
  have := (c049_run_tendsto_iff hτ hrun' a0 a1 b0 b3 _).2 (hb _ (ofRun_inBox a0 a1 b0 b3) hd)
  rw [c049_zero_eq] at this
  exact ofRun_tendsto_iff.1 this

end C049

end

end ObeliskV1.MemoryDivide
