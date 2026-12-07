import Mathlib
import ObeliskV6.Analysis.V1.MemoryDivide
import ObeliskV6.Analysis.V1.ConeWithStores
import ObeliskV6.Analysis.V1.StoresRoundTheAxis

/-! **Carried into v6** from obelisk v1 (GitHub `obelisk-theory`), `theory/proofs/lean/Obelisk/ConeFlow.lean` at main `3a067ad6` (contained in obelisk-theory main `6eb1683`); Lean 4.34. Namespace `Obelisk` is renamed `ObeliskV1`; imports point here. Proofs unchanged except local fixes for Lean 4.36 and the Physlib Mathlib. Quotations of the owner inside comments are replaced by a marker; the words stay in the source repository. v1 has its own geometry; nothing here is stated on the primitives of `Obelisk/Primitives.lean`. Record labels (W-, TC-, R-, S-) are v1's. -/


/-!
# The cone with its stores in continuous time (ADDED candidate encoding, adopts nothing)

Agent-written (Claude Code subagent alpha-trion for the session `e13cf057`, 2026-11-12),
**tracker #180**. Brief and results: `records/runs/20261112-cone-flow/brief.md`,
`records/runs/20261112-cone-flow/RESULTS.md`. Outside the build root (not brought in by
`Obelisk.lean`): build it with `lake build ObeliskV1.ConeFlow`; axioms in
`check/ConeFlowAxioms.lean`. It uses `Obelisk.MemoryDivide` (C-065, and through it C-063's
`WholeSystemExistence`, C-060's `WholeSystemFlow`, C-056's `WholeSystemRuns` and C-052's
`WholeSystem`), `Obelisk.ConeWithStores` (C-058) and `Obelisk.StoresRoundTheAxis` (C-061), and
changes none of them.

## Standing of everything here

Every definition is an **ADDED candidate encoding and adopts nothing**; the only new definition is
`unlift`, a tool that reads a family state back off a level state of the cone. The relaxation law,
the store law, the answer law, the two counts and the scale are encoding choices, not laws of the
theory, and nothing here chooses one. Every theorem is a research consequence with proof status
only. No definition is motivated by Canonicle or any other application. Nothing here is read as,
or measures, activation; no meaning is proposed for any held item, for the 45° angle or for A.

## Before and after, in plain words

Before: the cone with a hardening store beneath every patch had resting states (C-058, C-061) and
level runs in discrete steps (C-058); the continuous-time theorems (C-060, C-063, C-065) were
stated for systems in the abstract and for one place and one patch.
After: the cone (flat slice, any split; round the axis, both counts, with or without the cut-off)
meets the hypotheses of C-063 with explicit slopes, so every start in the box has exactly one
solution for all time. At an even split with every place the same rate, the solution from a level
start is the lift of the memory family's solution (sending doubled, constants `κ' = sc n κ`, loss
`λ`, gain `γ/2`), so it ends at silence, the middle level state or the upper level state. A start
that is not level but lies at or above a level start ending at the upper level state ends there
too; one at or below a level start ending silent ends silent. Below the fold every solution ends
silent, at any positive rates. Round the axis, below the conditions of C-061 every solution ends
silent; above `lit_dens`'s, the solution from the top ends at a resting state that is not silence,
and no solution starting at or above the column pattern (with its stores at rest) ever falls below
it. Away from an even split, a solution that stays level for all time sends nothing.
-/

namespace ObeliskV1.ConeFlow

open Finset Filter Topology Set
open ObeliskV1.InteriorStore ObeliskV1.WholeSystem ObeliskV1.WholeSystemRuns ObeliskV1.WholeSystemFlow
  ObeliskV1.WholeSystemExistence ObeliskV1.MemoryDivide ObeliskV1.CoupledMemory ObeliskV1.ConeWithStores

set_option linter.unusedSectionVars false

noncomputable section

/-! ## 0. Fates in a general system (mathematics of C-060 and C-063 only) -/

section General

variable {X S : Type*} [Fintype X] [Fintype S]
variable {W : System X S} {G : X → ℝ} {c Lg : X → ℝ} {Lr : S → ℝ}

/-- **A start at or above one that ends at the loudest resting state ends there too** (squeezed
between that solution and the solution from the top of the box). Hypotheses: C-052's `Hyp`,
C-060's `FlowLip`, rates `c > 0`, answers continuous, both starts in the box. -/
theorem endsAt_greatest_upper (H : W.Hyp G) (L : FlowLip W G c Lg Lr) (hc : ∀ x, 0 < c x)
    (hgc : ∀ x, Continuous (W.g x)) {a b : X ⊕ S → ℝ} (ha : InBox W G a) (hb : InBox W G b)
    (hab : a ≤ b) (hlit : EndsAt W c a (restState W (W.greatest G))) :
    EndsAt W c b (restState W (W.greatest G)) := by
  obtain ⟨u, hu, hu0, hut⟩ := hlit
  obtain ⟨v, hv, hv0⟩ := flow_exists H L hb
  obtain ⟨w, hw, hw0, -, hwt⟩ := exists_flow_from_top H L hc hgc
  refine ⟨v, hv, hv0, tendsto_squeeze_flow hut hwt ?_ ?_⟩
  · exact flow_compare H L hv hu (hv0 ▸ hb) (hu0 ▸ ha) (by rw [hu0, hv0]; exact hab)
  · exact flow_compare H L hw hv (by rw [hw0]; exact ⟨top_nonneg H, le_rfl⟩) (hv0 ▸ hb)
      (by rw [hw0, hv0]; exact hb.2)

/-- **A start at or below one that ends at the quietest resting state ends there too.** -/
theorem endsAt_least_lower (H : W.Hyp G) (L : FlowLip W G c Lg Lr) (hc : ∀ x, 0 < c x)
    (hgc : ∀ x, Continuous (W.g x)) {a b : X ⊕ S → ℝ} (ha : InBox W G a) (hb : InBox W G b)
    (hba : b ≤ a) (hsil : EndsAt W c a (restState W (W.least G))) :
    EndsAt W c b (restState W (W.least G)) := by
  obtain ⟨u, hu, hu0, hut⟩ := hsil
  obtain ⟨v, hv, hv0⟩ := flow_exists H L hb
  obtain ⟨w, hw, hw0, -, hwt⟩ := exists_flow_from_bottom H L hc hgc
  refine ⟨v, hv, hv0, tendsto_squeeze_flow hwt hut ?_ ?_⟩
  · exact flow_compare H L hv hw (hv0 ▸ hb) (by rw [hw0]; exact ⟨le_rfl, top_nonneg H⟩)
      (by rw [hw0, hv0]; exact hb.1)
  · exact flow_compare H L hu hv (hu0 ▸ ha) (hv0 ▸ hb) (by rw [hu0, hv0]; exact hba)

/-- **With one resting sending pattern, every start in the box ends at it.** -/
theorem endsAt_of_unique (H : W.Hyp G) (L : FlowLip W G c Lg Lr) (hc : ∀ x, 0 < c x)
    (hgc : ∀ x, Continuous (W.g x)) (huniq : W.least G = W.greatest G) {z0 : X ⊕ S → ℝ}
    (h0 : InBox W G z0) : EndsAt W c z0 (restState W (W.least G)) := by
  obtain ⟨z, hz, hz0⟩ := flow_exists H L h0
  exact ⟨z, hz, hz0, flow_tendsto_of_unique' H L hc hgc huniq hz (hz0 ▸ h0)⟩

/-- **If no sending is answered, the solution from silence stays silent at every time.**
Hypotheses: `Hyp`, `FlowLip`, rates non-zero, and C-052's map sends no sending to no sending. -/
theorem flow_from_silence (H : W.Hyp G) (L : FlowLip W G c Lg Lr) (hc : ∀ x, c x ≠ 0)
    (hrest : W.sendMap 0 = 0) {z : ℝ → X ⊕ S → ℝ} (hz : IsFlow W c z) (h0 : z 0 = 0) :
    ∀ t, 0 ≤ t → z t = 0 := by
  have hy := restState_atRest H hc hrest
  rw [restState_zero] at hy
  have hb : InBox W G (z 0) := by rw [h0]; exact ⟨le_rfl, top_nonneg H⟩
  intro t ht
  exact le_antisymm (flow_le_rest H L hc hy hz hb h0.le t ht)
    (flow_inBox H L.c_nonneg hz hb t ht).1

/-- The state with sendings `e` and stores at rest is not silence when `e` is not. -/
theorem restState_ne_zero {e : X → ℝ} (he : e ≠ 0) : restState W e ≠ 0 := by
  intro h
  apply he
  funext x
  have := congrFun h (Sum.inl x)
  exact this

end General

/-! ## 1. Statement 1: the cone meets the hypotheses of C-063 -/

variable {n : ℕ} {κ lam γ sc : ℝ}

/-- **Statement 1, flat slice: the slope bounds of C-060 hold for the cone**, at every split, with
answer slope `γ` and share slope `1`, for any non-negative place rates. -/
theorem coneFlowLip (hκ : 0 < κ) (hl : 0 < lam) (hγ : 0 ≤ γ) {p : ℝ}
    {c : ConeSwitch.Place n → ℝ} (hc : ∀ x, 0 ≤ c x) :
    FlowLip (coneSys n p sc (famPatch hκ hl) (answer γ)) (fun _ => γ) c (fun _ => γ)
      (fun _ => 1) where
  c_nonneg := hc
  Lg_nonneg _ := hγ
  Lr_nonneg _ := zero_le_one
  g_lip _ _ _ _ hab _ := answer_lip hγ hab
  r_lip _ _ _ _ hab _ := clamp01_lip' hab

/-- **Statement 1, flat slice: exactly one solution for all time from every start in the box**
(C-063's `flow_existsUnique` with C-058's `coneHyp`). Hypotheses: `sc > 0`, `0 ≤ p ≤ 1`,
`κ, λ, γ > 0`, place rates `≥ 0`. -/
theorem cone_flow_existsUnique (hsc : 0 < sc) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hκ : 0 < κ)
    (hl : 0 < lam) (hγ : 0 < γ) {c : ConeSwitch.Place n → ℝ} (hc : ∀ x, 0 ≤ c x)
    {z0 : ConeSwitch.Place n ⊕ Fin n → ℝ}
    (h0 : InBox (coneSys n p sc (famPatch hκ hl) (answer γ)) (fun _ => γ) z0) :
    ∃ z, IsFlow (coneSys n p sc (famPatch hκ hl) (answer γ)) c z ∧ z 0 = z0 ∧
      ∀ w, IsFlow (coneSys n p sc (famPatch hκ hl) (answer γ)) c w → w 0 = z0 →
        ∀ t, 0 ≤ t → w t = z t :=
  flow_existsUnique (coneHyp hsc hp0 hp1 hκ hl hγ) (coneFlowLip hκ hl hγ.le hc) h0

/-- **Statement 1, round the axis: the slope bounds hold**, for every count `ω` and every weight
`χ` of the bands sent back (both counts, with and without the cut-off). -/
theorem axisFlowLip (hκ : 0 < κ) (hl : 0 < lam) (hγ : 0 ≤ γ) {p : ℝ} {ω χ : Fin n → ℝ}
    {c : ConeSwitch.Place n → ℝ} (hc : ∀ x, 0 ≤ c x) :
    FlowLip (StoresRoundTheAxis.axisSys n p sc ω χ (famPatch hκ hl) (answer γ)) (fun _ => γ) c
      (fun _ => γ) (fun _ => 1) where
  c_nonneg := hc
  Lg_nonneg _ := hγ
  Lr_nonneg _ := zero_le_one
  g_lip _ _ _ _ hab _ := answer_lip hγ hab
  r_lip _ _ _ _ hab _ := clamp01_lip' hab

/-- **Statement 1, round the axis: exactly one solution for all time from every start in the
box**, for every positive count `ω` (the density count `dens`, the total count `total`) and every
non-negative weight `χ` (`keep`, `cutχ δ`). -/
theorem axis_flow_existsUnique {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hsc : 0 < sc)
    {ω χ : Fin n → ℝ} (hω : ∀ k, 0 < ω k) (hχ0 : ∀ k, 0 ≤ χ k) (hκ : 0 < κ) (hl : 0 < lam)
    (hγ : 0 < γ) {c : ConeSwitch.Place n → ℝ} (hc : ∀ x, 0 ≤ c x)
    {z0 : ConeSwitch.Place n ⊕ Fin n → ℝ}
    (h0 : InBox (StoresRoundTheAxis.axisSys n p sc ω χ (famPatch hκ hl) (answer γ))
      (fun _ => γ) z0) :
    ∃ z, IsFlow (StoresRoundTheAxis.axisSys n p sc ω χ (famPatch hκ hl) (answer γ)) c z ∧
      z 0 = z0 ∧ ∀ w, IsFlow (StoresRoundTheAxis.axisSys n p sc ω χ (famPatch hκ hl)
        (answer γ)) c w → w 0 = z0 → ∀ t, 0 ≤ t → w t = z t :=
  flow_existsUnique (StoresRoundTheAxis.axisHyp hp0 hp1 hsc hω hχ0 hκ hl hγ)
    (axisFlowLip hκ hl hγ.le hc) h0

theorem cutχ_nonneg (δ : ℝ) (k : Fin n) : 0 ≤ StoresRoundTheAxis.cutχ n δ k := by
  unfold StoresRoundTheAxis.cutχ; split_ifs <;> norm_num

/-! ## 2. Statement 2: level starts at an even split are the memory family's -/

theorem lift_zero : lift n (0 : Unit ⊕ Unit → ℝ) = 0 := by
  funext i
  cases i with
  | inl z => show 2 * (0 : ℝ) = 0; ring
  | inr k => rfl

/-- **The rates of the cone at a level state are the lift of the family's rates** (even split,
every place the same rate `c0`; family constants `κ' = sc n κ`, `λ`, `γ/2`). -/
theorem field_lift (hn : 0 < n) (hsc : 0 < sc) (hκ : 0 < κ) (hl : 0 < lam) (γ c0 : ℝ)
    (w : Unit ⊕ Unit → ℝ) :
    field (coneSys n (1 / 2) sc (famPatch hκ hl) (answer γ)) (fun _ => c0) (lift n w) =
      lift n (field (famSystem (kEff_pos hn hsc hκ) hl (γ / 2)) (fun _ => c0) w) := by
  have h := step_lift hn hsc hκ hl γ 1 c0 w
  funext i
  have e1 := step_eq_add_field (W := coneSys n (1 / 2) sc (famPatch hκ hl) (answer γ))
    (c := fun _ => c0) 1 (lift n w) i
  rw [h] at e1
  cases i with
  | inl z =>
    have e2 := step_eq_add_field (W := famSystem (kEff_pos hn hsc hκ) hl (γ / 2))
      (c := fun _ => c0) 1 w (Sum.inl ())
    have a : lift n (step (famSystem (kEff_pos hn hsc hκ) hl (γ / 2)) 1 (fun _ => c0) w)
        (Sum.inl z) = 2 * step (famSystem (kEff_pos hn hsc hκ) hl (γ / 2)) 1 (fun _ => c0) w
          (Sum.inl ()) := rfl
    have b : lift n w (Sum.inl z) = 2 * w (Sum.inl ()) := rfl
    rw [a, b, e2] at e1
    show _ = 2 * field (famSystem (kEff_pos hn hsc hκ) hl (γ / 2)) (fun _ => c0) w (Sum.inl ())
    linarith
  | inr k =>
    have e2 := step_eq_add_field (W := famSystem (kEff_pos hn hsc hκ) hl (γ / 2))
      (c := fun _ => c0) 1 w (Sum.inr ())
    have a : lift n (step (famSystem (kEff_pos hn hsc hκ) hl (γ / 2)) 1 (fun _ => c0) w)
        (Sum.inr k) = step (famSystem (kEff_pos hn hsc hκ) hl (γ / 2)) 1 (fun _ => c0) w
          (Sum.inr ()) := rfl
    have b : lift n w (Sum.inr k) = w (Sum.inr ()) := rfl
    rw [a, b, e2] at e1
    show _ = field (famSystem (kEff_pos hn hsc hκ) hl (γ / 2)) (fun _ => c0) w (Sum.inr ())
    linarith

/-- **Statement 2: the lift of a solution of the family is a solution of the cone** (even split,
every place the same rate `c0`). The lift doubles the sending and copies the store to every
patch. -/
theorem isFlow_lift (hn : 0 < n) (hsc : 0 < sc) (hκ : 0 < κ) (hl : 0 < lam) (γ c0 : ℝ)
    {z : ℝ → Unit ⊕ Unit → ℝ} (hz : IsFlow (famSystem (kEff_pos hn hsc hκ) hl (γ / 2))
      (fun _ => c0) z) :
    IsFlow (coneSys n (1 / 2) sc (famPatch hκ hl) (answer γ)) (fun _ => c0)
      (fun t => lift n (z t)) := by
  intro t ht i
  rw [field_lift hn hsc hκ hl γ c0 (z t)]
  cases i with
  | inl x => exact (hz t ht (Sum.inl ())).const_mul 2
  | inr k => exact hz t ht (Sum.inr ())

/-- **The lift of a state in the family's box is in the cone's box.** -/
theorem inBox_lift (hn : 0 < n) (hsc : 0 < sc) (hκ : 0 < κ) (hl : 0 < lam)
    {w : Unit ⊕ Unit → ℝ}
    (hw : InBox (famSystem (kEff_pos hn hsc hκ) hl (γ / 2)) (fun _ => γ / 2) w) :
    InBox (coneSys n (1 / 2) sc (famPatch hκ hl) (answer γ)) (fun _ => γ) (lift n w) := by
  obtain ⟨h0, h1⟩ := hw
  refine ⟨fun i => ?_, fun i => ?_⟩
  · cases i with
    | inl z =>
      have : (0 : ℝ) ≤ w (Sum.inl ()) := h0 (Sum.inl ())
      show (0 : ℝ) ≤ 2 * w (Sum.inl ())
      linarith
    | inr k => exact h0 (Sum.inr ())
  · cases i with
    | inl z =>
      have : w (Sum.inl ()) ≤ γ / 2 := h1 (Sum.inl ())
      show 2 * w (Sum.inl ()) ≤ γ
      linarith
    | inr k =>
      have : w (Sum.inr ()) ≤ System.topStore (famSystem (kEff_pos hn hsc hκ) hl (γ / 2))
          (fun _ => γ / 2) () := h1 (Sum.inr ())
      show w (Sum.inr ()) ≤ System.topStore (coneSys n (1 / 2) sc (famPatch hκ hl) (answer γ))
        (fun _ => γ) k
      rw [topStore_eq hn hsc hκ hl γ k]
      exact this

/-- ADDED candidate encoding, adopts nothing (a tool). **The family state read off a cone state**:
half the sending at the corner place `(0, 0)`, the store of cell `0`. On level states it undoes
`lift`. -/
def unlift (hn : 0 < n) (Z : ConeSwitch.Place n ⊕ Fin n → ℝ) : Unit ⊕ Unit → ℝ :=
  Sum.elim (fun _ => Z (Sum.inl ⟨(⟨0, hn⟩, ⟨0, hn⟩), le_rfl⟩) / 2) (fun _ => Z (Sum.inr ⟨0, hn⟩))

theorem unlift_lift (hn : 0 < n) (w : Unit ⊕ Unit → ℝ) : unlift hn (lift n w) = w := by
  funext i
  rcases i with ⟨⟨⟩⟩ | ⟨⟨⟩⟩
  · show 2 * w (Sum.inl ()) / 2 = w (Sum.inl ()); ring
  · rfl

theorem continuous_unlift (hn : 0 < n) : Continuous (unlift hn) := by
  refine continuous_pi fun i => ?_
  rcases i with ⟨⟨⟩⟩ | ⟨⟨⟩⟩
  · exact (continuous_apply _).div_const 2
  · exact continuous_apply _

/-- **Statement 2: the solution of the cone from a level start is the lift of the family's
solution** (by uniqueness, C-063). Hypotheses: `n ≥ 1`, `sc, κ, λ, γ > 0`, even split, every place
the same rate `c0 ≥ 0`, the family start in the family's box (sending at most `γ/2`). -/
theorem level_flow_eq (hn : 0 < n) (hsc : 0 < sc) (hκ : 0 < κ) (hl : 0 < lam) (hγ : 0 < γ)
    {c0 : ℝ} (hc0 : 0 ≤ c0) {w0 : Unit ⊕ Unit → ℝ}
    (hw0 : InBox (famSystem (kEff_pos hn hsc hκ) hl (γ / 2)) (fun _ => γ / 2) w0)
    {Z : ℝ → ConeSwitch.Place n ⊕ Fin n → ℝ}
    (hZ : IsFlow (coneSys n (1 / 2) sc (famPatch hκ hl) (answer γ)) (fun _ => c0) Z)
    (hZ0 : Z 0 = lift n w0) :
    ∃ z, IsFlow (famSystem (kEff_pos hn hsc hκ) hl (γ / 2)) (fun _ => c0) z ∧ z 0 = w0 ∧
      ∀ t, 0 ≤ t → Z t = lift n (z t) := by
  obtain ⟨z, hz, hz0⟩ := fam_hex (kEff_pos hn hsc hκ) hl (by positivity : 0 < γ / 2)
    (c := fun _ => c0) hc0 w0 hw0
  have H := coneHyp (n := n) (p := 1 / 2) hsc (by norm_num) (by norm_num) hκ hl hγ
  have L := coneFlowLip (n := n) (sc := sc) (p := 1 / 2) hκ hl hγ.le
    (c := fun _ => c0) (fun _ => hc0)
  refine ⟨z, hz, hz0, fun t ht => ?_⟩
  have hb : InBox (coneSys n (1 / 2) sc (famPatch hκ hl) (answer γ)) (fun _ => γ) (Z 0) := by
    rw [hZ0]; exact inBox_lift hn hsc hκ hl hw0
  exact flow_unique H L hZ (isFlow_lift hn hsc hκ hl γ c0 hz) hb
    (by rw [hZ0]; show lift n w0 = lift n (z 0); rw [hz0]) t ht

/-- **Statement 2, fates: a level start ends at `lift q` in the cone exactly when the family start
ends at `q`.** -/
theorem endsAt_lift_iff (hn : 0 < n) (hsc : 0 < sc) (hκ : 0 < κ) (hl : 0 < lam) (hγ : 0 < γ)
    {c0 : ℝ} (hc0 : 0 ≤ c0) {w0 q : Unit ⊕ Unit → ℝ}
    (hw0 : InBox (famSystem (kEff_pos hn hsc hκ) hl (γ / 2)) (fun _ => γ / 2) w0) :
    EndsAt (coneSys n (1 / 2) sc (famPatch hκ hl) (answer γ)) (fun _ => c0) (lift n w0)
        (lift n q) ↔
      EndsAt (famSystem (kEff_pos hn hsc hκ) hl (γ / 2)) (fun _ => c0) w0 q := by
  constructor
  · rintro ⟨Z, hZ, hZ0, hZt⟩
    obtain ⟨z, hz, hz0, heq⟩ := level_flow_eq hn hsc hκ hl hγ hc0 hw0 hZ hZ0
    refine ⟨z, hz, hz0, ?_⟩
    have ht : Tendsto (fun t => unlift hn (Z t)) atTop (𝓝 (unlift hn (lift n q))) :=
      ((continuous_unlift hn).tendsto _).comp hZt
    rw [unlift_lift] at ht
    refine ht.congr' ?_
    filter_upwards [eventually_ge_atTop 0] with t htt
    rw [heq t htt, unlift_lift]
  · rintro ⟨z, hz, hz0, hzt⟩
    exact ⟨fun t => lift n (z t), isFlow_lift hn hsc hκ hl γ c0 hz,
      by show lift n (z 0) = lift n w0; rw [hz0], (continuous_lift.tendsto _).comp hzt⟩

/-- The upper (or any) level state with stores at rest is the lift of the family's: sending `2 v`,
stores `plainRest κ' v λ`. -/
theorem lift_restState (hn : 0 < n) (hsc : 0 < sc) (hκ : 0 < κ) (hl : 0 < lam) (γ : ℝ) {v : ℝ}
    (hv : 0 ≤ v) :
    lift n (restState (famSystem (kEff_pos hn hsc hκ) hl (γ / 2)) (fun _ => v)) =
      restState (coneSys n (1 / 2) sc (famPatch hκ hl) (answer γ)) (fun _ => 2 * v) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  funext i
  cases i with
  | inl z => rfl
  | inr k =>
    show restState (famSystem (kEff_pos hn hsc hκ) hl (γ / 2)) (fun _ => v) (Sum.inr ()) =
      (famPatch hκ hl).restStore
        ((coneSys n (1 / 2) sc (famPatch hκ hl) (answer γ)).arrivals (fun _ => 2 * v) k)
    rw [restState_inr_fam (kEff_pos hn hsc hκ) hl hv, arrivals_level hn, sharpDensity_half,
      famPatch_restStore hκ hl (by positivity)]
    unfold plainRest kEff
    rw [show κ * (sc * n * (2 * v) * (1 / 2)) = sc * n * κ * v by ring]

/-- **The cone's loudest resting state above the fold, with its stores at rest, is the lift of the
family's upper state.** -/
theorem restState_greatest_eq (hn : 0 < n) (hsc : 0 < sc) (hκ : 0 < κ) (hl : 0 < lam)
    (hγ : 2 ≤ γ) (hD : 4 * lam / kEff n sc κ < (γ / 2 - 1) ^ 2) :
    restState (coneSys n (1 / 2) sc (famPatch hκ hl) (answer γ))
        ((coneSys n (1 / 2) sc (famPatch hκ hl) (answer γ)).greatest (fun _ => γ)) =
      lift n (zUp (kEff_pos hn hsc hκ) hl (γ / 2)) := by
  rw [cone_greatest_above hn hsc hκ hl hγ hD]
  obtain ⟨hm0, hmu⟩ := fold_facts (kEff_pos hn hsc hκ) hl (by linarith : 1 ≤ γ / 2) hD
  exact (lift_restState hn hsc hκ hl γ (by linarith)).symm

/-- **The cone's quietest resting state, with its stores at rest, is silence** (any split). -/
theorem restState_least_eq (hsc : 0 < sc) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hκ : 0 < κ)
    (hl : 0 < lam) (hγ : 0 < γ) :
    restState (coneSys n p sc (famPatch hκ hl) (answer γ))
        ((coneSys n p sc (famPatch hκ hl) (answer γ)).least (fun _ => γ)) = 0 := by
  rw [cone_least hsc hp0 hp1 hκ hl hγ, restState_zero]

/-- **Statement 2: every level start in the box ends at silence, the middle level state or the
upper level state** (C-065 item 1 carried over). Hypotheses: `n ≥ 1`, `sc, κ, λ > 0`, gain
`γ ≥ 2` above the fold `4λ/κ' < (γ/2 − 1)²` with `κ' = sc n κ`, even split, every place the same
rate `c0 > 0`, the family start `w0` in the family's box. -/
theorem cone_level_fate (hn : 0 < n) (hsc : 0 < sc) (hκ : 0 < κ) (hl : 0 < lam) (hγ : 2 ≤ γ)
    (hD : 4 * lam / kEff n sc κ < (γ / 2 - 1) ^ 2) {c0 : ℝ} (hc0 : 0 < c0)
    {w0 : Unit ⊕ Unit → ℝ}
    (hw0 : InBox (famSystem (kEff_pos hn hsc hκ) hl (γ / 2)) (fun _ => γ / 2) w0) :
    EndsAt (coneSys n (1 / 2) sc (famPatch hκ hl) (answer γ)) (fun _ => c0) (lift n w0) 0 ∨
    EndsAt (coneSys n (1 / 2) sc (famPatch hκ hl) (answer γ)) (fun _ => c0) (lift n w0)
      (lift n (zMid (kEff_pos hn hsc hκ) hl (γ / 2))) ∨
    EndsAt (coneSys n (1 / 2) sc (famPatch hκ hl) (answer γ)) (fun _ => c0) (lift n w0)
      (lift n (zUp (kEff_pos hn hsc hκ) hl (γ / 2))) := by
  have hγ0 : 0 < γ := by linarith
  rcases fam_fate (kEff_pos hn hsc hκ) hl (by linarith : 1 ≤ γ / 2) hD (c := fun _ => c0) hc0
    hw0 with h | h | h
  · left; rw [← lift_zero]; exact (endsAt_lift_iff hn hsc hκ hl hγ0 hc0.le hw0).2 h
  · right; left; exact (endsAt_lift_iff hn hsc hκ hl hγ0 hc0.le hw0).2 h
  · right; right; exact (endsAt_lift_iff hn hsc hκ hl hγ0 hc0.le hw0).2 h

/-- **Statement 2, C-065 item 3 for level starts: the level starts that end at the upper level state
are open among level starts.** -/
theorem cone_level_lit_open (hn : 0 < n) (hsc : 0 < sc) (hκ : 0 < κ) (hl : 0 < lam) (hγ : 2 ≤ γ)
    (hD : 4 * lam / kEff n sc κ < (γ / 2 - 1) ^ 2) {c0 : ℝ} (hc0 : 0 < c0)
    {a : Unit ⊕ Unit → ℝ}
    (ha : InBox (famSystem (kEff_pos hn hsc hκ) hl (γ / 2)) (fun _ => γ / 2) a)
    (hlit : EndsAt (coneSys n (1 / 2) sc (famPatch hκ hl) (answer γ)) (fun _ => c0) (lift n a)
      (lift n (zUp (kEff_pos hn hsc hκ) hl (γ / 2)))) :
    ∃ ε > 0, ∀ b, InBox (famSystem (kEff_pos hn hsc hκ) hl (γ / 2)) (fun _ => γ / 2) b →
      dist b a < ε →
      EndsAt (coneSys n (1 / 2) sc (famPatch hκ hl) (answer γ)) (fun _ => c0) (lift n b)
        (lift n (zUp (kEff_pos hn hsc hκ) hl (γ / 2))) := by
  have hγ0 : 0 < γ := by linarith
  obtain ⟨ε, hε, hb⟩ := lit_open (kEff_pos hn hsc hκ) hl (by linarith : 1 ≤ γ / 2) hD
    (c := fun _ => c0) hc0 ha ((endsAt_lift_iff hn hsc hκ hl hγ0 hc0.le ha).1 hlit)
  exact ⟨ε, hε, fun b hbb hd => (endsAt_lift_iff hn hsc hκ hl hγ0 hc0.le hbb).2 (hb b hbb hd)⟩

/-- **Statement 2, C-065 item 3 for level starts: the level starts that end silent are open among
level starts.** -/
theorem cone_level_silent_open (hn : 0 < n) (hsc : 0 < sc) (hκ : 0 < κ) (hl : 0 < lam)
    (hγ : 2 ≤ γ) (hD : 4 * lam / kEff n sc κ < (γ / 2 - 1) ^ 2) {c0 : ℝ} (hc0 : 0 < c0)
    {a : Unit ⊕ Unit → ℝ}
    (ha : InBox (famSystem (kEff_pos hn hsc hκ) hl (γ / 2)) (fun _ => γ / 2) a)
    (hsil : EndsAt (coneSys n (1 / 2) sc (famPatch hκ hl) (answer γ)) (fun _ => c0) (lift n a) 0) :
    ∃ ε > 0, ∀ b, InBox (famSystem (kEff_pos hn hsc hκ) hl (γ / 2)) (fun _ => γ / 2) b →
      dist b a < ε →
      EndsAt (coneSys n (1 / 2) sc (famPatch hκ hl) (answer γ)) (fun _ => c0) (lift n b) 0 := by
  have hγ0 : 0 < γ := by linarith
  rw [← lift_zero] at hsil
  obtain ⟨ε, hε, hb⟩ := silent_open (kEff_pos hn hsc hκ) hl (by linarith : 1 ≤ γ / 2) hD
    (c := fun _ => c0) hc0 ha ((endsAt_lift_iff hn hsc hκ hl hγ0 hc0.le ha).1 hsil)
  refine ⟨ε, hε, fun b hbb hd => ?_⟩
  rw [← lift_zero]
  exact (endsAt_lift_iff hn hsc hκ hl hγ0 hc0.le hbb).2 (hb b hbb hd)

/-- **Statement 2, C-065 item 4 for level starts: every continuous path of level starts from one
that ends silent to one that ends at the upper level state meets a level start that ends at the
middle level state.** -/
theorem cone_level_path_meets_mid (hn : 0 < n) (hsc : 0 < sc) (hκ : 0 < κ) (hl : 0 < lam)
    (hγ : 2 ≤ γ) (hD : 4 * lam / kEff n sc κ < (γ / 2 - 1) ^ 2) {c0 : ℝ} (hc0 : 0 < c0)
    {q : ℝ → Unit ⊕ Unit → ℝ} (hq : ContinuousOn q (Icc 0 1))
    (hbox : ∀ s ∈ Icc (0 : ℝ) 1,
      InBox (famSystem (kEff_pos hn hsc hκ) hl (γ / 2)) (fun _ => γ / 2) (q s))
    (h0 : EndsAt (coneSys n (1 / 2) sc (famPatch hκ hl) (answer γ)) (fun _ => c0) (lift n (q 0)) 0)
    (h1 : EndsAt (coneSys n (1 / 2) sc (famPatch hκ hl) (answer γ)) (fun _ => c0) (lift n (q 1))
      (lift n (zUp (kEff_pos hn hsc hκ) hl (γ / 2)))) :
    ∃ s ∈ Ioo (0 : ℝ) 1,
      EndsAt (coneSys n (1 / 2) sc (famPatch hκ hl) (answer γ)) (fun _ => c0) (lift n (q s))
        (lift n (zMid (kEff_pos hn hsc hκ) hl (γ / 2))) := by
  have hγ0 : 0 < γ := by linarith
  have hb0 := hbox 0 ⟨le_rfl, zero_le_one⟩
  have hb1 := hbox 1 ⟨zero_le_one, le_rfl⟩
  rw [← lift_zero] at h0
  obtain ⟨s, hs, hm⟩ := path_meets_mid (kEff_pos hn hsc hκ) hl (by linarith : 1 ≤ γ / 2) hD
    (c := fun _ => c0) hc0 hq hbox ((endsAt_lift_iff hn hsc hκ hl hγ0 hc0.le hb0).1 h0)
    ((endsAt_lift_iff hn hsc hκ hl hγ0 hc0.le hb1).1 h1)
  exact ⟨s, hs, (endsAt_lift_iff hn hsc hκ hl hγ0 hc0.le (hbox s (Ioo_subset_Icc_self hs))).2 hm⟩

/-! ## 3. Statement 3: starts that are not level, above a lit level start or below a silent one -/

/-- **Statement 3, lit: a start at or above a level start that ends at the upper level state ends
there too.** Hypotheses: `n ≥ 1`, `sc, κ, λ > 0`, even split, `γ ≥ 2` above the fold, every place
the same rate `c0 > 0`, the start `Z0` in the cone's box, the family start `w0` in the family's box,
`lift w0 ≤ Z0` at every place and every patch, and the family start ends at its upper state. -/
theorem cone_above_lit (hn : 0 < n) (hsc : 0 < sc) (hκ : 0 < κ) (hl : 0 < lam) (hγ : 2 ≤ γ)
    (hD : 4 * lam / kEff n sc κ < (γ / 2 - 1) ^ 2) {c0 : ℝ} (hc0 : 0 < c0)
    {w0 : Unit ⊕ Unit → ℝ} {Z0 : ConeSwitch.Place n ⊕ Fin n → ℝ}
    (hw0 : InBox (famSystem (kEff_pos hn hsc hκ) hl (γ / 2)) (fun _ => γ / 2) w0)
    (hZ0 : InBox (coneSys n (1 / 2) sc (famPatch hκ hl) (answer γ)) (fun _ => γ) Z0)
    (hle : lift n w0 ≤ Z0)
    (hlit : EndsAt (famSystem (kEff_pos hn hsc hκ) hl (γ / 2)) (fun _ => c0) w0
      (zUp (kEff_pos hn hsc hκ) hl (γ / 2))) :
    EndsAt (coneSys n (1 / 2) sc (famPatch hκ hl) (answer γ)) (fun _ => c0) Z0
      (lift n (zUp (kEff_pos hn hsc hκ) hl (γ / 2))) := by
  have hγ0 : 0 < γ := by linarith
  have H := coneHyp (n := n) (p := 1 / 2) hsc (by norm_num) (by norm_num) hκ hl hγ0
  have L := coneFlowLip (n := n) (sc := sc) (p := 1 / 2) hκ hl hγ0.le
    (c := fun _ => c0) (fun _ => hc0.le)
  rw [← restState_greatest_eq hn hsc hκ hl hγ hD]
  refine endsAt_greatest_upper H L (fun _ => hc0) (fun _ => answer_continuous γ)
    (inBox_lift hn hsc hκ hl hw0) hZ0 hle ?_
  rw [restState_greatest_eq hn hsc hκ hl hγ hD]
  exact (endsAt_lift_iff hn hsc hκ hl hγ0 hc0.le hw0).2 hlit

/-- **Statement 3, silent: a start at or below a level start that ends silent ends silent.** -/
theorem cone_below_silent (hn : 0 < n) (hsc : 0 < sc) (hκ : 0 < κ) (hl : 0 < lam) (hγ : 0 < γ)
    {c0 : ℝ} (hc0 : 0 < c0) {w0 : Unit ⊕ Unit → ℝ} {Z0 : ConeSwitch.Place n ⊕ Fin n → ℝ}
    (hw0 : InBox (famSystem (kEff_pos hn hsc hκ) hl (γ / 2)) (fun _ => γ / 2) w0)
    (hZ0 : InBox (coneSys n (1 / 2) sc (famPatch hκ hl) (answer γ)) (fun _ => γ) Z0)
    (hle : Z0 ≤ lift n w0)
    (hsil : EndsAt (famSystem (kEff_pos hn hsc hκ) hl (γ / 2)) (fun _ => c0) w0 0) :
    EndsAt (coneSys n (1 / 2) sc (famPatch hκ hl) (answer γ)) (fun _ => c0) Z0 0 := by
  have H := coneHyp (n := n) (p := 1 / 2) hsc (by norm_num) (by norm_num) hκ hl hγ
  have L := coneFlowLip (n := n) (sc := sc) (p := 1 / 2) hκ hl hγ.le
    (c := fun _ => c0) (fun _ => hc0.le)
  have e := restState_least_eq (n := n) hsc (p := 1 / 2) (by norm_num) (by norm_num) hκ hl hγ
  rw [← e]
  refine endsAt_least_lower H L (fun _ => hc0) (fun _ => answer_continuous γ)
    (inBox_lift hn hsc hκ hl hw0) hZ0 hle ?_
  rw [e, ← lift_zero]
  exact (endsAt_lift_iff hn hsc hκ hl hγ hc0.le hw0).2 hsil

/-- **Statement 3, lit, in particular: every start strictly above the middle level state at every
place and every patch ends at the upper level state.** The middle level state sends `2 e_mid` from
every place and holds `plainRest κ' e_mid λ` in every store. Hypotheses as `cone_above_lit`; no
level start need be given. -/
theorem cone_upper_quarter_flow (hn : 0 < n) (hsc : 0 < sc) (hκ : 0 < κ) (hl : 0 < lam)
    (hγ : 2 ≤ γ) (hD : 4 * lam / kEff n sc κ < (γ / 2 - 1) ^ 2) {c0 : ℝ} (hc0 : 0 < c0)
    {Z0 : ConeSwitch.Place n ⊕ Fin n → ℝ}
    (hZ0 : InBox (coneSys n (1 / 2) sc (famPatch hκ hl) (answer γ)) (fun _ => γ) Z0)
    (hgt : ∀ i, lift n (zMid (kEff_pos hn hsc hκ) hl (γ / 2)) i < Z0 i) :
    EndsAt (coneSys n (1 / 2) sc (famPatch hκ hl) (answer γ)) (fun _ => c0) Z0
      (lift n (zUp (kEff_pos hn hsc hκ) hl (γ / 2))) := by
  have hγ' : 1 ≤ γ / 2 := by linarith
  have := place_nonempty hn
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  obtain ⟨x0, -, hx0⟩ := Finset.exists_min_image Finset.univ (fun x => Z0 (Sum.inl x))
    Finset.univ_nonempty
  obtain ⟨k0, -, hk0⟩ := Finset.exists_min_image Finset.univ (fun k => Z0 (Sum.inr k))
    Finset.univ_nonempty
  set w0 : Unit ⊕ Unit → ℝ := Sum.elim (fun _ => Z0 (Sum.inl x0) / 2) (fun _ => Z0 (Sum.inr k0))
    with hw0def
  have hw0 : InBox (famSystem (kEff_pos hn hsc hκ) hl (γ / 2)) (fun _ => γ / 2) w0 := by
    refine ⟨fun i => ?_, fun i => ?_⟩
    · rcases i with ⟨⟨⟩⟩ | ⟨⟨⟩⟩
      · have : (0 : ℝ) ≤ Z0 (Sum.inl x0) := hZ0.1 (Sum.inl x0)
        show (0 : ℝ) ≤ Z0 (Sum.inl x0) / 2; linarith
      · exact hZ0.1 (Sum.inr k0)
    · rcases i with ⟨⟨⟩⟩ | ⟨⟨⟩⟩
      · have : Z0 (Sum.inl x0) ≤ γ := hZ0.2 (Sum.inl x0)
        show Z0 (Sum.inl x0) / 2 ≤ γ / 2; linarith
      · have : Z0 (Sum.inr k0) ≤ System.topStore
            (coneSys n (1 / 2) sc (famPatch hκ hl) (answer γ)) (fun _ => γ) k0 := hZ0.2 (Sum.inr k0)
        rw [topStore_eq hn hsc hκ hl γ k0] at this
        exact this
  have hle : lift n w0 ≤ Z0 := by
    intro i
    cases i with
    | inl x =>
      have := hx0 x (Finset.mem_univ x)
      show 2 * (Z0 (Sum.inl x0) / 2) ≤ Z0 (Sum.inl x)
      linarith
    | inr k => exact hk0 k (Finset.mem_univ k)
  obtain ⟨m1, m2⟩ := zMid_coords (kEff_pos hn hsc hκ) hl hγ' hD
  have h1 : eMid (kEff n sc κ) lam (γ / 2) < w0 (Sum.inl ()) := by
    have := hgt (Sum.inl x0)
    change 2 * zMid (kEff_pos hn hsc hκ) hl (γ / 2) (Sum.inl ()) < Z0 (Sum.inl x0) at this
    rw [m1] at this
    show _ < Z0 (Sum.inl x0) / 2
    linarith
  have h2 : plainRest (kEff n sc κ) (eMid (kEff n sc κ) lam (γ / 2)) lam < w0 (Sum.inr ()) := by
    have := hgt (Sum.inr k0)
    change zMid (kEff_pos hn hsc hκ) hl (γ / 2) (Sum.inr ()) < Z0 (Sum.inr k0) at this
    rw [m2] at this
    exact this
  obtain ⟨z, hz, hz0⟩ := fam_hex (kEff_pos hn hsc hκ) hl (by linarith : 0 < γ / 2)
    (c := fun _ => c0) hc0.le w0 hw0
  have hlit : EndsAt (famSystem (kEff_pos hn hsc hκ) hl (γ / 2)) (fun _ => c0) w0
      (zUp (kEff_pos hn hsc hκ) hl (γ / 2)) :=
    ⟨z, hz, hz0, fam_flow_upper_quarter' (kEff_pos hn hsc hκ) hl hγ' hD (c := fun _ => c0) hc0 hz
      (hz0 ▸ hw0) (by rw [hz0]; exact h1) (by rw [hz0]; exact h2)⟩
  exact cone_above_lit hn hsc hκ hl hγ hD hc0 hw0 hZ0 hle hlit

/-- **Statement 3, silent, in particular: every start strictly below the middle level state at every
place and every patch ends silent.** -/
theorem cone_lower_quarter_flow (hn : 0 < n) (hsc : 0 < sc) (hκ : 0 < κ) (hl : 0 < lam)
    (hγ : 2 ≤ γ) (hD : 4 * lam / kEff n sc κ < (γ / 2 - 1) ^ 2) {c0 : ℝ} (hc0 : 0 < c0)
    {Z0 : ConeSwitch.Place n ⊕ Fin n → ℝ}
    (hZ0 : InBox (coneSys n (1 / 2) sc (famPatch hκ hl) (answer γ)) (fun _ => γ) Z0)
    (hlt : ∀ i, Z0 i < lift n (zMid (kEff_pos hn hsc hκ) hl (γ / 2)) i) :
    EndsAt (coneSys n (1 / 2) sc (famPatch hκ hl) (answer γ)) (fun _ => c0) Z0 0 := by
  have hγ' : 1 ≤ γ / 2 := by linarith
  have hγ0 : 0 < γ := by linarith
  have := place_nonempty hn
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  obtain ⟨x1, -, hx1⟩ := Finset.exists_max_image Finset.univ (fun x => Z0 (Sum.inl x))
    Finset.univ_nonempty
  obtain ⟨k1, -, hk1⟩ := Finset.exists_max_image Finset.univ (fun k => Z0 (Sum.inr k))
    Finset.univ_nonempty
  set w0 : Unit ⊕ Unit → ℝ := Sum.elim (fun _ => Z0 (Sum.inl x1) / 2) (fun _ => Z0 (Sum.inr k1))
    with hw0def
  have hw0 : InBox (famSystem (kEff_pos hn hsc hκ) hl (γ / 2)) (fun _ => γ / 2) w0 := by
    refine ⟨fun i => ?_, fun i => ?_⟩
    · rcases i with ⟨⟨⟩⟩ | ⟨⟨⟩⟩
      · have : (0 : ℝ) ≤ Z0 (Sum.inl x1) := hZ0.1 (Sum.inl x1)
        show (0 : ℝ) ≤ Z0 (Sum.inl x1) / 2; linarith
      · exact hZ0.1 (Sum.inr k1)
    · rcases i with ⟨⟨⟩⟩ | ⟨⟨⟩⟩
      · have : Z0 (Sum.inl x1) ≤ γ := hZ0.2 (Sum.inl x1)
        show Z0 (Sum.inl x1) / 2 ≤ γ / 2; linarith
      · have : Z0 (Sum.inr k1) ≤ System.topStore
            (coneSys n (1 / 2) sc (famPatch hκ hl) (answer γ)) (fun _ => γ) k1 := hZ0.2 (Sum.inr k1)
        rw [topStore_eq hn hsc hκ hl γ k1] at this
        exact this
  have hle : Z0 ≤ lift n w0 := by
    intro i
    cases i with
    | inl x =>
      have := hx1 x (Finset.mem_univ x)
      show Z0 (Sum.inl x) ≤ 2 * (Z0 (Sum.inl x1) / 2)
      linarith
    | inr k => exact hk1 k (Finset.mem_univ k)
  obtain ⟨m1, m2⟩ := zMid_coords (kEff_pos hn hsc hκ) hl hγ' hD
  have h1 : w0 (Sum.inl ()) < eMid (kEff n sc κ) lam (γ / 2) := by
    have := hlt (Sum.inl x1)
    change Z0 (Sum.inl x1) < 2 * zMid (kEff_pos hn hsc hκ) hl (γ / 2) (Sum.inl ()) at this
    rw [m1] at this
    show Z0 (Sum.inl x1) / 2 < _
    linarith
  have h2 : w0 (Sum.inr ()) < plainRest (kEff n sc κ) (eMid (kEff n sc κ) lam (γ / 2)) lam := by
    have := hlt (Sum.inr k1)
    change Z0 (Sum.inr k1) < zMid (kEff_pos hn hsc hκ) hl (γ / 2) (Sum.inr ()) at this
    rw [m2] at this
    exact this
  obtain ⟨z, hz, hz0⟩ := fam_hex (kEff_pos hn hsc hκ) hl (by linarith : 0 < γ / 2)
    (c := fun _ => c0) hc0.le w0 hw0
  have hsil : EndsAt (famSystem (kEff_pos hn hsc hκ) hl (γ / 2)) (fun _ => c0) w0 0 :=
    ⟨z, hz, hz0, fam_flow_lower_quarter' (kEff_pos hn hsc hκ) hl hγ' hD (c := fun _ => c0) hc0 hz
      (hz0 ▸ hw0) (by rw [hz0]; exact h1) (by rw [hz0]; exact h2)⟩
  exact cone_below_silent hn hsc hκ hl hγ0 hc0 hw0 hZ0 hle hsil

/-! ## 4. Statement 4: below the fold every solution ends silent -/

/-- **Statement 4: below the fold (or at low gain) every solution of the cone from the box converges
to silence**, at an even split, with **any** positive place rates (equal rates are not needed).
The condition is C-058's: `γ ≤ 2`, or `γ ≥ 2` with `(γ/2 − 1)² < 4λ/κ'`, `κ' = sc n κ`.
Hypotheses: `n ≥ 1`, `sc, κ, λ, γ > 0`. -/
theorem cone_below_fold_tendsto (hn : 0 < n) (hsc : 0 < sc) (hκ : 0 < κ) (hl : 0 < lam)
    (hγ : 0 < γ) (hD : γ ≤ 2 ∨ (2 ≤ γ ∧ (γ / 2 - 1) ^ 2 < 4 * lam / kEff n sc κ))
    {c : ConeSwitch.Place n → ℝ} (hc : ∀ x, 0 < c x) {z : ℝ → ConeSwitch.Place n ⊕ Fin n → ℝ}
    (hz : IsFlow (coneSys n (1 / 2) sc (famPatch hκ hl) (answer γ)) c z)
    (h0 : InBox (coneSys n (1 / 2) sc (famPatch hκ hl) (answer γ)) (fun _ => γ) (z 0)) :
    Tendsto z atTop (𝓝 0) := by
  have H := coneHyp (n := n) (p := 1 / 2) hsc (by norm_num) (by norm_num) hκ hl hγ
  have L := coneFlowLip (n := n) (sc := sc) (p := 1 / 2) hκ hl hγ.le (c := c)
    (fun x => (hc x).le)
  have huniq : (coneSys n (1 / 2) sc (famPatch hκ hl) (answer γ)).least (fun _ => γ) =
      (coneSys n (1 / 2) sc (famPatch hκ hl) (answer γ)).greatest (fun _ => γ) := by
    rw [cone_least (n := n) (p := 1 / 2) hsc (by norm_num) (by norm_num) hκ hl hγ,
      cone_greatest_below hn hsc hκ hl hγ hD]
  have := flow_tendsto_of_unique' H L hc (fun _ => answer_continuous γ) huniq hz h0
  rwa [restState_least_eq hsc (by norm_num) (by norm_num) hκ hl hγ] at this

/-- **Statement 4 as fates: below the fold every start in the box ends silent.** -/
theorem cone_below_fold_endsAt (hn : 0 < n) (hsc : 0 < sc) (hκ : 0 < κ) (hl : 0 < lam)
    (hγ : 0 < γ) (hD : γ ≤ 2 ∨ (2 ≤ γ ∧ (γ / 2 - 1) ^ 2 < 4 * lam / kEff n sc κ))
    {c : ConeSwitch.Place n → ℝ} (hc : ∀ x, 0 < c x) {z0 : ConeSwitch.Place n ⊕ Fin n → ℝ}
    (h0 : InBox (coneSys n (1 / 2) sc (famPatch hκ hl) (answer γ)) (fun _ => γ) z0) :
    EndsAt (coneSys n (1 / 2) sc (famPatch hκ hl) (answer γ)) c z0 0 := by
  obtain ⟨z, hz, hz0, -⟩ := cone_flow_existsUnique (p := 1 / 2) hsc (by norm_num) (by norm_num)
    hκ hl hγ (fun x => (hc x).le) h0
  exact ⟨z, hz, hz0, cone_below_fold_tendsto hn hsc hκ hl hγ hD hc hz (hz0 ▸ h0)⟩

/-! ## 5. Statement 5: what holds for every start above the fold -/

/-- **Statement 5: the solution from the top of the box ends at the upper level state** (even split,
above the fold, any positive rates). -/
theorem cone_top_endsAt (hn : 0 < n) (hsc : 0 < sc) (hκ : 0 < κ) (hl : 0 < lam) (hγ : 2 ≤ γ)
    (hD : 4 * lam / kEff n sc κ < (γ / 2 - 1) ^ 2) {c : ConeSwitch.Place n → ℝ}
    (hc : ∀ x, 0 < c x) :
    EndsAt (coneSys n (1 / 2) sc (famPatch hκ hl) (answer γ)) c
      (top (coneSys n (1 / 2) sc (famPatch hκ hl) (answer γ)) (fun _ => γ))
      (lift n (zUp (kEff_pos hn hsc hκ) hl (γ / 2))) := by
  have hγ0 : 0 < γ := by linarith
  have H := coneHyp (n := n) (p := 1 / 2) hsc (by norm_num) (by norm_num) hκ hl hγ0
  have L := coneFlowLip (n := n) (sc := sc) (p := 1 / 2) hκ hl hγ0.le (c := c)
    (fun x => (hc x).le)
  obtain ⟨z, hz, hz0, -, ht⟩ := exists_flow_from_top H L hc (fun _ => answer_continuous γ)
  rw [restState_greatest_eq hn hsc hκ hl hγ hD] at ht
  exact ⟨z, hz, hz0, ht⟩

/-- **Statement 5: every state a solution keeps returning near lies between silence and the upper
level state** (even split, above the fold, any positive rates; C-063's `flow_limit_between'`). For
starts that are neither above a lit level start nor below a silent one, nothing more is proved
here: not that they converge, nor where. -/
theorem cone_limit_between (hn : 0 < n) (hsc : 0 < sc) (hκ : 0 < κ) (hl : 0 < lam) (hγ : 2 ≤ γ)
    (hD : 4 * lam / kEff n sc κ < (γ / 2 - 1) ^ 2) {c : ConeSwitch.Place n → ℝ}
    (hc : ∀ x, 0 < c x) {z : ℝ → ConeSwitch.Place n ⊕ Fin n → ℝ}
    (hz : IsFlow (coneSys n (1 / 2) sc (famPatch hκ hl) (answer γ)) c z)
    (h0 : InBox (coneSys n (1 / 2) sc (famPatch hκ hl) (answer γ)) (fun _ => γ) (z 0))
    {φ : ℕ → ℝ} (hφ : Tendsto φ atTop atTop) {q : ConeSwitch.Place n ⊕ Fin n → ℝ}
    (hq : Tendsto (z ∘ φ) atTop (𝓝 q)) :
    0 ≤ q ∧ q ≤ lift n (zUp (kEff_pos hn hsc hκ) hl (γ / 2)) := by
  have hγ0 : 0 < γ := by linarith
  have H := coneHyp (n := n) (p := 1 / 2) hsc (by norm_num) (by norm_num) hκ hl hγ0
  have L := coneFlowLip (n := n) (sc := sc) (p := 1 / 2) hκ hl hγ0.le (c := c)
    (fun x => (hc x).le)
  have := flow_limit_between' H L hc (fun _ => answer_continuous γ) hz h0 hφ hq
  rwa [restState_least_eq hsc (by norm_num) (by norm_num) hκ hl hγ0,
    restState_greatest_eq hn hsc hκ hl hγ hD] at this

/-! ## 6. Statement 6: round the axis -/

section Axis

open ObeliskV1.StoresRoundTheAxis ObeliskV1.RoundTheAxis

/-- **Round the axis: when silence is the only resting sending pattern, every start in the box ends
silent**, at any positive place rates, for every positive count and non-negative band weight. -/
theorem axis_endsAt_silent_of_only {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hsc : 0 < sc)
    {ω χ : Fin n → ℝ} (hω : ∀ k, 0 < ω k) (hχ0 : ∀ k, 0 ≤ χ k) (hκ : 0 < κ) (hl : 0 < lam)
    (hγ : 0 < γ)
    (honly : ∀ e, (axisSys n p sc ω χ (famPatch hκ hl) (answer γ)).sendMap e = e ↔ e = 0)
    {c : ConeSwitch.Place n → ℝ} (hc : ∀ x, 0 < c x) {z0 : ConeSwitch.Place n ⊕ Fin n → ℝ}
    (h0 : InBox (axisSys n p sc ω χ (famPatch hκ hl) (answer γ)) (fun _ => γ) z0) :
    EndsAt (axisSys n p sc ω χ (famPatch hκ hl) (answer γ)) c z0 0 := by
  have H := axisHyp hp0 hp1 hsc hω hχ0 hκ hl hγ
  have L := axisFlowLip (n := n) (p := p) (sc := sc) (ω := ω) (χ := χ) hκ hl hγ.le (c := c)
    (fun x => (hc x).le)
  obtain ⟨hlf, hgf, -⟩ := System.least_greatest H
  have hl0 := (honly _).1 hlf
  have hg0 := (honly _).1 hgf
  have := endsAt_of_unique H L hc (fun _ => answer_continuous γ) (hl0.trans hg0.symm) h0
  rwa [hl0, restState_zero] at this

/-- **Statement 6, density count (and any count that sees no more, the total count included),
below `no_lit_dens`'s condition: every start in the box ends silent.** -/
theorem axis_no_lit_dens_endsAt (hn : 0 < n) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hsc : 0 < sc)
    (hκ : 0 < κ) (hl : 0 < lam) (hγ : 0 < γ) {ω : Fin n → ℝ} (hω : ∀ k, 0 < ω k)
    (hωa : ∀ k, ω k * area n k ≤ 1)
    (h : γ * Mbar n p < 1 + 2 * Real.sqrt (lam / (κ * sc))) {c : ConeSwitch.Place n → ℝ}
    (hc : ∀ x, 0 < c x) {z0 : ConeSwitch.Place n ⊕ Fin n → ℝ}
    (h0 : InBox (axisSys n p sc ω (keep n) (famPatch hκ hl) (answer γ)) (fun _ => γ) z0) :
    EndsAt (axisSys n p sc ω (keep n) (famPatch hκ hl) (answer γ)) c z0 0 :=
  axis_endsAt_silent_of_only hp0 hp1 hsc hω (fun _ => zero_le_one) hκ hl hγ
    (no_lit_dens hn hp0 hp1 hsc hκ hl hγ hω hωa h) hc h0

/-- **Statement 6, total count, below `no_lit_total`'s condition `γ² (1 + p) κ sc < 8λ`: every
start in the box ends silent**, on every lattice. -/
theorem axis_no_lit_total_endsAt (hn : 0 < n) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hsc : 0 < sc)
    (hκ : 0 < κ) (hl : 0 < lam) (hγ : 0 < γ) (h : γ ^ 2 * (1 + p) * κ * sc < 8 * lam)
    {c : ConeSwitch.Place n → ℝ} (hc : ∀ x, 0 < c x) {z0 : ConeSwitch.Place n ⊕ Fin n → ℝ}
    (h0 : InBox (axisSys n p sc (total n) (keep n) (famPatch hκ hl) (answer γ)) (fun _ => γ) z0) :
    EndsAt (axisSys n p sc (total n) (keep n) (famPatch hκ hl) (answer γ)) c z0 0 :=
  axis_endsAt_silent_of_only hp0 hp1 hsc (fun _ => one_pos) (fun _ => zero_le_one) hκ hl hγ
    (no_lit_total hn hp0 hp1 hsc hκ hl hγ h) hc h0

/-- **Statement 6, cut-off near A, below `no_lit_cut`'s condition: every start in the box ends
silent**, on every lattice. -/
theorem axis_no_lit_cut_endsAt {p δ : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hsc : 0 < sc) (hδ : 0 < δ)
    (hκ : 0 < κ) (hl : 0 < lam) (hγ : 0 < γ) {ω : Fin n → ℝ} (hω : ∀ k, 0 < ω k)
    (hωa : ∀ k, ω k * area n k ≤ 1)
    (h : γ * (p + (1 - p) / (2 * δ)) < 1 + 2 * Real.sqrt (lam / (κ * sc)))
    {c : ConeSwitch.Place n → ℝ} (hc : ∀ x, 0 < c x) {z0 : ConeSwitch.Place n ⊕ Fin n → ℝ}
    (h0 : InBox (axisSys n p sc ω (cutχ n δ) (famPatch hκ hl) (answer γ)) (fun _ => γ) z0) :
    EndsAt (axisSys n p sc ω (cutχ n δ) (famPatch hκ hl) (answer γ)) c z0 0 :=
  axis_endsAt_silent_of_only hp0 hp1 hsc hω (cutχ_nonneg δ) hκ hl hγ
    (no_lit_cut hp0 hp1 hsc hδ hκ hl hγ hω hωa h) hc h0

/-- The two conditions of `colPat_le` from `lit_dens`'s condition (the computation of `lit_dens`). -/
theorem lit_dens_conds (hn : 0 < n) {p : ℝ} (hp1 : p < 1) (hsc : 0 < sc) (hκ : 0 < κ)
    (hl : 0 < lam)
    (h : 1 + 2 * Real.sqrt ((1 - p) * lam / (κ * sc)) ≤ γ * ((1 - p) ^ 2 * ((n:ℝ) - 1 / (2 * n)))) :
    1 < γ * ((1 - p) ^ 2 * ((n:ℝ) - 1 / (2 * n))) ∧
      4 * ((1 - p) ^ 2 * ((n:ℝ) - 1 / (2 * n))) * lam ≤
        κ * (sc * StoresRoundTheAxis.dens n ⟨0, hn⟩ * (1 - p) * Vcol n) *
          (γ * ((1 - p) ^ 2 * ((n:ℝ) - 1 / (2 * n))) - 1) ^ 2 := by
  have h1p : 0 < 1 - p := by linarith
  have hAQ : (1 - p) ^ 2 * ((n:ℝ) - 1 / (2 * n)) * lam ≤
      κ * (sc * StoresRoundTheAxis.dens n ⟨0, hn⟩ * (1 - p) * Vcol n) * ((1 - p) * lam / (κ * sc)) := by
    have hw := wA_Vcol hn
    unfold StoresRoundTheAxis.dens
    apply le_of_eq
    have e : κ * (sc * wA n ⟨0, hn⟩ * (1 - p) * Vcol n) * ((1 - p) * lam / (κ * sc)) =
        (1 - p) ^ 2 * (wA n ⟨0, hn⟩ * Vcol n) * lam := by field_simp
    rw [e, hw]
  exact sqrt_big (a := sc * StoresRoundTheAxis.dens n ⟨0, hn⟩ * (1 - p) * Vcol n)
    (by positivity : 0 < (1 - p) * lam / (κ * sc))
    (by have := Vcol_pos hn; have := dens_pos (⟨0, hn⟩ : Fin n); positivity) hκ h hAQ

/-- **Statement 6, density count, above `lit_dens`'s condition: the column pattern with its stores
at rest is a floor.** Every solution starting in the box at or above the state that sends
`x = (γ A − 1)/(2A)`, `A = (1 − p)² (n − 1/(2n))`, from every place casting across onto the band
nearest A (nothing elsewhere), with every store at rest for what that brings, stays at or above that
state for ever, so it does not converge to silence. Hypotheses: `n ≥ 1`, `0 ≤ p < 1`,
`sc, κ, λ, γ > 0`, place rates `≥ 0`, every band kept. -/
theorem axis_lit_dens_floor (hn : 0 < n) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p < 1) (hsc : 0 < sc)
    (hκ : 0 < κ) (hl : 0 < lam) (hγ : 0 < γ)
    (h : 1 + 2 * Real.sqrt ((1 - p) * lam / (κ * sc)) ≤ γ * ((1 - p) ^ 2 * ((n:ℝ) - 1 / (2 * n))))
    {c : ConeSwitch.Place n → ℝ} (hc : ∀ x, 0 ≤ c x) {u : ℝ → ConeSwitch.Place n ⊕ Fin n → ℝ}
    (hu : IsFlow (axisSys n p sc (StoresRoundTheAxis.dens n) (keep n) (famPatch hκ hl) (answer γ)) c u)
    (hu0 : InBox (axisSys n p sc (StoresRoundTheAxis.dens n) (keep n) (famPatch hκ hl) (answer γ)) (fun _ => γ) (u 0))
    (hle : restState (axisSys n p sc (StoresRoundTheAxis.dens n) (keep n) (famPatch hκ hl) (answer γ))
      (colPat hn ((γ * ((1 - p) ^ 2 * ((n:ℝ) - 1 / (2 * n))) - 1) /
        (2 * ((1 - p) ^ 2 * ((n:ℝ) - 1 / (2 * n)))))) ≤ u 0) :
    (∀ t, 0 ≤ t → restState (axisSys n p sc (StoresRoundTheAxis.dens n) (keep n) (famPatch hκ hl) (answer γ))
      (colPat hn ((γ * ((1 - p) ^ 2 * ((n:ℝ) - 1 / (2 * n))) - 1) /
        (2 * ((1 - p) ^ 2 * ((n:ℝ) - 1 / (2 * n)))))) ≤ u t) ∧
    ¬ Tendsto u atTop (𝓝 0) := by
  obtain ⟨h1, h2⟩ := lit_dens_conds hn hp1 hsc hκ hl h
  have H := axisHyp (n := n) hp0 hp1.le hsc dens_pos (fun _ => zero_le_one) hκ hl hγ
  have L := axisFlowLip (n := n) (p := p) (sc := sc) (ω := dens n) (χ := keep n) hκ hl hγ.le
    (c := c) hc
  have hup := colPat_le hn hp0 hp1 hsc hκ hl hγ dens_pos h1 h2
  set A := (1 - p) ^ 2 * ((n:ℝ) - 1 / (2 * n)) with hA
  set x := (γ * A - 1) / (2 * A) with hx
  have hA0 : 0 < A := by
    have := cn_ge hn; have : 0 < 1 - p := by linarith
    positivity
  have hx0 : 0 < x := by rw [hx]; apply div_pos (by linarith) (by positivity)
  have he0 : 0 ≤ colPat hn x := fun y => by
    simp only [colPat, Pi.zero_apply]; split_ifs <;> linarith
  have hbox := restState_inBox H he0 (hup.trans fun y => H.g_le y _)
  have hfield := field_restState_up H hc he0 hup
  have hfloor := le_flow_of_up H L hbox hfield hu hu0 hle
  refine ⟨hfloor, fun ht => ?_⟩
  set z00 : ConeSwitch.Place n := ⟨(⟨0, hn⟩, ⟨0, hn⟩), le_rfl⟩ with hz00
  have hcoord : Tendsto (fun t => u t (Sum.inl z00)) atTop (𝓝 0) :=
    ((continuous_apply (Sum.inl z00)).tendsto _).comp ht
  have hge : ∀ t, 0 ≤ t → x ≤ u t (Sum.inl z00) := fun t ht' => by
    have := hfloor t ht' (Sum.inl z00)
    have e : restState (axisSys n p sc (StoresRoundTheAxis.dens n) (keep n) (famPatch hκ hl) (answer γ))
        (colPat hn x) (Sum.inl z00) = x := by
      show (if z00.1.2 = (⟨0, hn⟩ : Fin n) then x else 0) = x
      simp [z00]
    exact e.symm.le.trans this
  have : x ≤ 0 := ge_of_tendsto hcoord
    (by filter_upwards [eventually_ge_atTop 0] with t ht'; exact hge t ht')
  linarith

/-- **Statement 6, density count, above `lit_dens`'s condition: the solution from the top of the box
falls to the loudest resting state, which is not silence and lies at or above the column pattern
with its stores at rest.** Hypotheses as `axis_lit_dens_floor`, with positive place rates. -/
theorem axis_lit_dens_top (hn : 0 < n) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p < 1) (hsc : 0 < sc)
    (hκ : 0 < κ) (hl : 0 < lam) (hγ : 0 < γ)
    (h : 1 + 2 * Real.sqrt ((1 - p) * lam / (κ * sc)) ≤ γ * ((1 - p) ^ 2 * ((n:ℝ) - 1 / (2 * n))))
    {c : ConeSwitch.Place n → ℝ} (hc : ∀ x, 0 < c x) :
    ∃ z, IsFlow (axisSys n p sc (StoresRoundTheAxis.dens n) (keep n) (famPatch hκ hl) (answer γ)) c z ∧
      z 0 = top (axisSys n p sc (StoresRoundTheAxis.dens n) (keep n) (famPatch hκ hl) (answer γ)) (fun _ => γ) ∧
      AntitoneOn z (Ici 0) ∧
      Tendsto z atTop (𝓝 (restState (axisSys n p sc (StoresRoundTheAxis.dens n) (keep n) (famPatch hκ hl) (answer γ))
        ((axisSys n p sc (StoresRoundTheAxis.dens n) (keep n) (famPatch hκ hl) (answer γ)).greatest (fun _ => γ)))) ∧
      restState (axisSys n p sc (StoresRoundTheAxis.dens n) (keep n) (famPatch hκ hl) (answer γ))
        ((axisSys n p sc (StoresRoundTheAxis.dens n) (keep n) (famPatch hκ hl) (answer γ)).greatest (fun _ => γ)) ≠ 0 ∧
      restState (axisSys n p sc (StoresRoundTheAxis.dens n) (keep n) (famPatch hκ hl) (answer γ))
        (colPat hn ((γ * ((1 - p) ^ 2 * ((n:ℝ) - 1 / (2 * n))) - 1) /
          (2 * ((1 - p) ^ 2 * ((n:ℝ) - 1 / (2 * n)))))) ≤
      restState (axisSys n p sc (StoresRoundTheAxis.dens n) (keep n) (famPatch hκ hl) (answer γ))
        ((axisSys n p sc (StoresRoundTheAxis.dens n) (keep n) (famPatch hκ hl) (answer γ)).greatest (fun _ => γ)) := by
  obtain ⟨h1, h2⟩ := lit_dens_conds hn hp1 hsc hκ hl h
  have H := axisHyp (n := n) hp0 hp1.le hsc dens_pos (fun _ => zero_le_one) hκ hl hγ
  have L := axisFlowLip (n := n) (p := p) (sc := sc) (ω := dens n) (χ := keep n) hκ hl hγ.le
    (c := c) (fun x => (hc x).le)
  obtain ⟨z, hz, hz0, hanti, ht⟩ := exists_flow_from_top H L hc (fun _ => answer_continuous γ)
  have hup := colPat_le hn hp0 hp1 hsc hκ hl hγ dens_pos h1 h2
  set A := (1 - p) ^ 2 * ((n:ℝ) - 1 / (2 * n)) with hA
  set x := (γ * A - 1) / (2 * A) with hx
  have hA0 : 0 < A := by
    have := cn_ge hn; have : 0 < 1 - p := by linarith
    positivity
  have hx0 : 0 < x := by rw [hx]; apply div_pos (by linarith) (by positivity)
  have he0 : 0 ≤ colPat hn x := fun y => by
    simp only [colPat, Pi.zero_apply]; split_ifs <;> linarith
  have hbox := restState_inBox H he0 (hup.trans fun y => H.g_le y _)
  have hfloor := le_flow_of_up H L hbox (field_restState_up H (fun x => (hc x).le) he0 hup) hz
    (by rw [hz0]; exact ⟨top_nonneg H, le_rfl⟩) (by rw [hz0]; exact hbox.2)
  refine ⟨z, hz, hz0, hanti, ht, restState_ne_zero (lit_dens hn hp0 hp1 hsc hκ hl hγ h).2,
    ge_of_tendsto_flow ht hfloor⟩

/-- **Correction to the brief's statement 6: the column pattern with empty stores is not a floor.**
Round the axis, with any count, any band weight, any split and any scale: a solution that starts
sending `x > 0` from the places casting across onto the band nearest A (nothing elsewhere) with
every store empty has, at some positive time, the corner place `(0, 0)` sending less than `x`
(its rate at the start is `−c x`: with empty stores nothing is sent back). So "at or above the
column pattern" has to include the stores at rest for that sending, as in `axis_lit_dens_floor`. -/
theorem axis_colPat_empty_falls (hn : 0 < n) {p : ℝ} {ω χ : Fin n → ℝ} (hκ : 0 < κ)
    (hl : 0 < lam) {x : ℝ} (hx : 0 < x) {c : ConeSwitch.Place n → ℝ}
    (hcz : 0 < c ⟨(⟨0, hn⟩, ⟨0, hn⟩), le_rfl⟩) {u : ℝ → ConeSwitch.Place n ⊕ Fin n → ℝ}
    (hu : IsFlow (axisSys n p sc ω χ (famPatch hκ hl) (answer γ)) c u)
    (hu0 : u 0 = pack (colPat hn x) 0) :
    ∃ t > 0, u t (Sum.inl ⟨(⟨0, hn⟩, ⟨0, hn⟩), le_rfl⟩) < x := by
  set z00 : ConeSwitch.Place n := ⟨(⟨0, hn⟩, ⟨0, hn⟩), le_rfl⟩ with hz00
  set W := axisSys n p sc ω χ (famPatch hκ hl) (answer γ) with hW
  have hcol : colPat hn x z00 = x := by simp [colPat, z00]
  have hr : W.retState (colPat hn x) 0 z00 = 0 := by
    unfold System.retState
    refine Finset.sum_eq_zero fun k _ => ?_
    show _ * (clamp01 ((0 : Fin n → ℝ) k) * _) = 0
    simp [clamp01]
  have hf : field W c (u 0) (Sum.inl z00) = -(c z00 * x) := by
    rw [hu0, field_inl]
    show c z00 * (answer γ (W.retState (colPat hn x) 0 z00 + 0) - colPat hn x z00) = _
    rw [hr, zero_add, answer_of_nonpos le_rfl, hcol]; ring
  have hd := hu 0 le_rfl (Sum.inl z00)
  rw [hf] at hd
  have hneg : -(c z00 * x) < 0 := by nlinarith
  have hev := hd.tendsto_slope_zero_right.eventually (gt_mem_nhds hneg)
  obtain ⟨t, ht1, ht2⟩ := (hev.and self_mem_nhdsWithin).exists
  refine ⟨t, ht2, ?_⟩
  have hu00 : u 0 (Sum.inl z00) = x := by rw [hu0]; exact hcol
  simp only [zero_add, smul_eq_mul] at ht1
  rw [hu00] at ht1
  have htp : (0 : ℝ) < t := ht2
  rcases mul_neg_iff.1 ht1 with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · linarith
  · exact absurd h1 (not_lt.2 (inv_pos.2 htp).le)

end Axis

/-! ## 7. Statement 7: an uneven split -/

/-- **Statement 7: at any split the solution from the top of the box falls to the loudest resting
state** (C-063's `exists_flow_from_top` for the cone; any positive rates). -/
theorem cone_flow_from_top (hsc : 0 < sc) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hκ : 0 < κ)
    (hl : 0 < lam) (hγ : 0 < γ) {c : ConeSwitch.Place n → ℝ} (hc : ∀ x, 0 < c x) :
    ∃ z, IsFlow (coneSys n p sc (famPatch hκ hl) (answer γ)) c z ∧
      z 0 = top (coneSys n p sc (famPatch hκ hl) (answer γ)) (fun _ => γ) ∧ AntitoneOn z (Ici 0) ∧
      Tendsto z atTop (𝓝 (restState (coneSys n p sc (famPatch hκ hl) (answer γ))
        ((coneSys n p sc (famPatch hκ hl) (answer γ)).greatest (fun _ => γ)))) :=
  exists_flow_from_top (coneHyp hsc hp0 hp1 hκ hl hγ)
    (coneFlowLip hκ hl hγ.le (fun x => (hc x).le)) hc (fun _ => answer_continuous γ)

/-- **Statement 7: at any split the solution from silence stays silent at every time** (any
non-zero rates with `c ≥ 0`). -/
theorem cone_flow_from_silence (hsc : 0 < sc) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hκ : 0 < κ)
    (hl : 0 < lam) (hγ : 0 < γ) {c : ConeSwitch.Place n → ℝ} (hc : ∀ x, 0 < c x)
    {z : ℝ → ConeSwitch.Place n ⊕ Fin n → ℝ}
    (hz : IsFlow (coneSys n p sc (famPatch hκ hl) (answer γ)) c z) (h0 : z 0 = 0) :
    ∀ t, 0 ≤ t → z t = 0 := by
  have H := coneHyp (n := n) hsc hp0 hp1 hκ hl hγ
  have hrest : (coneSys n p sc (famPatch hκ hl) (answer γ)).sendMap 0 = 0 := by
    have := (System.least_greatest H).1
    rwa [cone_least hsc hp0 hp1 hκ hl hγ] at this
  exact flow_from_silence H (coneFlowLip hκ hl hγ.le (fun x => (hc x).le)) (fun x => (hc x).ne')
    hrest hz h0

/-- What returns to place `z` at level sendings `u` and level stores `σ`, at any split. -/
theorem retState_level (hn : 0 < n) {p : ℝ} (hsc : sc ≠ 0) (P : Patch) (g : ℝ → ℝ) (u σ : ℝ)
    (z : ConeSwitch.Place n) :
    (coneSys n p sc P g).retState (fun _ => u) (fun _ => σ) z =
      P.r σ * u * (p * ObeliskV1.ArrivalProfile.sharpDensity p (ConeSwitch.mid n z.1.1) +
        (1 - p) * ObeliskV1.ArrivalProfile.sharpDensity p (ConeSwitch.mid n z.1.2)) := by
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  unfold System.retState
  simp only [arrivals_level hn]
  simp only [coneSys]
  rw [show ∑ k, ConeSwitch.coneK p z k / (sc * n) * (P.r σ * (sc * n * u *
      ObeliskV1.ArrivalProfile.sharpDensity p (ConeSwitch.mid n k))) =
      ∑ k, ConeSwitch.coneK p z k * (P.r σ * u *
        ObeliskV1.ArrivalProfile.sharpDensity p (ConeSwitch.mid n k)) from
    Finset.sum_congr rfl fun k _ => by field_simp]
  rw [coneK_apply]; ring

/-- **Statement 7: away from an even split, a solution that stays level for all time sends nothing.**
Hypotheses: `n ≥ 2`; `0 < p < 1`, `p ≠ 1/2`; `sc, κ, λ, γ > 0`; every place the same rate
`c0 > 0`; the start in the box; at every time `t ≥ 0` every place sends the same and every store
holds the same. Conclusion: at every time every place sends `0`. (The stores may still be non-zero;
with no sending they drain.) Proof: at a level state the two corner places `(0, 0)` and `(1, 1)`
receive `r(σ) u D₀` and `r(σ) u D₁`, and the stores of cells `0` and `1` fill at
`κ (1 − r(σ)) sc n u Dₖ − λ σ`, with `D₁ − D₀ = (2p − 1)/n ≠ 0`; a level solution has equal rates at
equal coordinates, so `r(σ) u = 0` and `(1 − r(σ)) u = 0`. -/
theorem uneven_level_flow_silent (hn : 2 ≤ n) {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (hp : p ≠ 1 / 2) (hsc : 0 < sc) (hκ : 0 < κ) (hl : 0 < lam) (hγ : 0 < γ) {c0 : ℝ}
    (hc0 : 0 < c0) {Z : ℝ → ConeSwitch.Place n ⊕ Fin n → ℝ}
    (hZ : IsFlow (coneSys n p sc (famPatch hκ hl) (answer γ)) (fun _ => c0) Z)
    (hZ0 : InBox (coneSys n p sc (famPatch hκ hl) (answer γ)) (fun _ => γ) (Z 0))
    (hlev : ∀ t, 0 ≤ t → (∀ x y, Z t (Sum.inl x) = Z t (Sum.inl y)) ∧
      ∀ k l, Z t (Sum.inr k) = Z t (Sum.inr l)) :
    ∀ t, 0 ≤ t → ∀ x, Z t (Sum.inl x) = 0 := by
  have hn0 : 0 < n := by omega
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn0
  set W := coneSys n p sc (famPatch hκ hl) (answer γ) with hW
  have H := coneHyp (n := n) hsc hp0.le hp1.le hκ hl hγ
  have L := coneFlowLip (n := n) (sc := sc) (p := p) hκ hl hγ.le (c := fun _ => c0)
    (fun _ => hc0.le)
  have hbox := flow_inBox H L.c_nonneg hZ hZ0
  set i0 : Fin n := ⟨0, by omega⟩
  set i1 : Fin n := ⟨1, by omega⟩
  set q0 : ConeSwitch.Place n := ⟨(i0, i0), le_rfl⟩
  set q1 : ConeSwitch.Place n := ⟨(i1, i1), le_rfl⟩
  set D0 := ObeliskV1.ArrivalProfile.sharpDensity p (ConeSwitch.mid n i0) with hD0
  set D1 := ObeliskV1.ArrivalProfile.sharpDensity p (ConeSwitch.mid n i1) with hD1
  have hdiff : D1 - D0 = (2 * p - 1) / n := by
    rw [hD0, hD1]
    unfold ObeliskV1.ArrivalProfile.sharpDensity ConeSwitch.mid
    simp only [i0, i1, Nat.cast_zero, Nat.cast_one]
    field_simp
    ring
  have hdne : D1 - D0 ≠ 0 := by
    rw [hdiff]
    exact div_ne_zero (fun h' => hp (by linarith)) hn'.ne'
  have hDpos : ∀ k : Fin n, 0 < ObeliskV1.ArrivalProfile.sharpDensity p (ConeSwitch.mid n k) :=
    fun k => by
      obtain ⟨m0, m1⟩ := ConeSwitch.mid_mem hn0 k
      unfold ObeliskV1.ArrivalProfile.sharpDensity
      have : 0 < 1 - p := by linarith
      have : 0 < 1 - ConeSwitch.mid n k := by linarith
      positivity
  -- at each positive time the sending is zero
  have hpos : ∀ t, 0 < t → ∀ x, Z t (Sum.inl x) = 0 := by
    intro t ht
    obtain ⟨hlx, hls⟩ := hlev t ht.le
    -- equal coordinates have equal rates
    have key : ∀ i j, (∀ s, 0 < s → Z s i = Z s j) → field W (fun _ => c0) (Z t) i =
        field W (fun _ => c0) (Z t) j := by
      intro i j hij
      have h1 := hZ t ht.le i
      have h2 := hZ t ht.le j
      have heq : (fun s => Z s i) =ᶠ[𝓝 t] (fun s => Z s j) := by
        filter_upwards [Ioi_mem_nhds ht] with s hs
        exact hij s hs
      exact h1.unique (h2.congr_of_eventuallyEq heq)
    set u := Z t (Sum.inl q0) with hu
    set σ := Z t (Sum.inr i0) with hσ
    have hsend : sendOf (Z t) = fun _ => u := funext fun x => hlx x q0
    have hstore : storeOf (Z t) = fun _ => σ := funext fun k => hls k i0
    have hu0 : 0 ≤ u := (hbox t ht.le).1 (Sum.inl q0)
    have hr0 : 0 ≤ clamp01 σ := le_max_left _ _
    have hr1 : clamp01 σ ≤ 1 := max_le zero_le_one (min_le_right _ _)
    -- the two corner places
    have hplace := key (Sum.inl q0) (Sum.inl q1) fun s hs => (hlev s hs.le).1 q0 q1
    rw [field_inl, field_inl, hsend, hstore] at hplace
    unfold System.placeRateW at hplace
    rw [retState_level hn0 hsc.ne', retState_level hn0 hsc.ne'] at hplace
    simp only [hW, coneSys, add_zero] at hplace
    have hc1 : q0.1.1 = i0 := rfl
    have hc2 : q0.1.2 = i0 := rfl
    have hc3 : q1.1.1 = i1 := rfl
    have hc4 : q1.1.2 = i1 := rfl
    rw [hc1, hc2, hc3, hc4] at hplace
    have hb0 : 0 ≤ (famPatch hκ hl).r σ * u * (p * D0 + (1 - p) * D0) := by
      have := hDpos i0
      have : 0 ≤ (famPatch hκ hl).r σ := hr0
      have : 0 < 1 - p := by linarith
      positivity
    have hb1 : 0 ≤ (famPatch hκ hl).r σ * u * (p * D1 + (1 - p) * D1) := by
      have := hDpos i1
      have : 0 ≤ (famPatch hκ hl).r σ := hr0
      have : 0 < 1 - p := by linarith
      positivity
    have hans : answer γ ((famPatch hκ hl).r σ * u * (p * D0 + (1 - p) * D0)) =
        answer γ ((famPatch hκ hl).r σ * u * (p * D1 + (1 - p) * D1)) := by
      have := mul_left_cancel₀ hc0.ne' hplace
      linarith
    have hret : (famPatch hκ hl).r σ * u * (p * D0 + (1 - p) * D0) =
        (famPatch hκ hl).r σ * u * (p * D1 + (1 - p) * D1) :=
      le_antisymm ((answer_le_answer_iff hγ hb0 hb1).1 hans.le)
        ((answer_le_answer_iff hγ hb1 hb0).1 hans.ge)
    have hA : clamp01 σ * u = 0 := by
      have e : (famPatch hκ hl).r σ * u * (p * D1 + (1 - p) * D1) -
          (famPatch hκ hl).r σ * u * (p * D0 + (1 - p) * D0) = clamp01 σ * u * (D1 - D0) := by
        show clamp01 σ * u * (p * D1 + (1 - p) * D1) - clamp01 σ * u * (p * D0 + (1 - p) * D0) = _
        ring
      have : clamp01 σ * u * (D1 - D0) = 0 := by rw [← e, hret]; ring
      exact (mul_eq_zero.1 this).resolve_right hdne
    -- the two stores
    have hst := key (Sum.inr i0) (Sum.inr i1) fun s hs => (hlev s hs.le).2 i0 i1
    rw [field_inr, field_inr, hsend, hstore] at hst
    unfold System.storeRateW at hst
    rw [arrivals_level hn0, arrivals_level hn0] at hst
    simp only [hW, coneSys] at hst
    have hB : (1 - clamp01 σ) * u = 0 := by
      have e : storeRate κ (sc * n * u * D1) lam clamp01 σ - storeRate κ (sc * n * u * D0) lam
          clamp01 σ = (κ * sc * n) * ((1 - clamp01 σ) * u) * (D1 - D0) := by
        unfold storeRate; ring
      have hst' : storeRate κ (sc * n * u * D0) lam clamp01 σ =
          storeRate κ (sc * n * u * D1) lam clamp01 σ := hst
      have : (κ * sc * n) * ((1 - clamp01 σ) * u) * (D1 - D0) = 0 := by rw [← e, hst']; ring
      have hk : κ * sc * n ≠ 0 := by positivity
      exact (mul_eq_zero.1 ((mul_eq_zero.1 this).resolve_right hdne)).resolve_left hk
    have hu00 : u = 0 := by linarith
    intro x
    rw [hlx x q0]; exact hu00
  intro t ht x
  rcases ht.lt_or_eq with ht' | ht'
  · exact hpos t ht' x
  · subst ht'
    have hcont : Tendsto (fun s => Z s (Sum.inl x)) (𝓝[>] 0) (𝓝 (Z 0 (Sum.inl x))) :=
      (hZ 0 le_rfl (Sum.inl x)).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    have hzero : Tendsto (fun s => Z s (Sum.inl x)) (𝓝[>] 0) (𝓝 0) :=
      tendsto_const_nhds.congr' (by
        filter_upwards [self_mem_nhdsWithin] with s hs
        exact (hpos s hs x).symm)
    exact tendsto_nhds_unique hcont hzero

end

end ObeliskV1.ConeFlow
