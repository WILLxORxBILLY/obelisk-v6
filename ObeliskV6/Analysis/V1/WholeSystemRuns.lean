import Mathlib
import ObeliskV6.Analysis.V1.WholeSystem
import ObeliskV6.Analysis.V1.RecordSharpenings

/-! **Carried into v6** from obelisk v1 (GitHub `obelisk-theory`), `theory/proofs/lean/Obelisk/WholeSystemRuns.lean` at main `3a067ad6` (contained in obelisk-theory main `6eb1683`); Lean 4.34. Namespace `Obelisk` is renamed `ObeliskV1`; imports point here. Proofs unchanged except local fixes for Lean 4.36 and the Physlib Mathlib. Quotations of the owner inside comments are replaced by a marker; the words stay in the source repository. v1 has its own geometry; nothing here is stated on the primitives of `Obelisk/Primitives.lean`. Record labels (W-, TC-, R-, S-) are v1's. -/


/-!
# Runs of the whole system in discrete time: many places, many patches, stores setting the shares
# (ADDED candidate encoding, adopts nothing)

Agent-written (Claude Code subagent alpha-trion for the session `e13cf057`, 2026-11-12),
**tracker #170**. Brief and results: `records/runs/20261112-whole-system-runs/brief.md`,
`records/runs/20261112-whole-system-runs/RESULTS.md`. In the build root since 2026-11-13 (imported by
`Obelisk.lean` as a module the trunk uses, tracker #211; outside it before): `lake build` builds it,
as does `lake build ObeliskV1.WholeSystemRuns`; axioms in
`check/WholeSystemRunsAxioms.lean`. It brings in `Obelisk.WholeSystem` (C-052) and
`Obelisk.RecordSharpenings` (for the fold of C-051 item 7, used in section 7) and changes neither.

## Standing of everything here

Every definition is an **ADDED candidate encoding and adopts nothing**. The discrete step is an
encoding choice, in the style of `DriftDiffusion.flowStep` (C-046): it is the forward-Euler step of
the joined rates of C-052 (`storeRateW`, `placeRateW`), which are themselves unapproved laws (the
store law C-045 and the places' relaxation law of C-049, the research session's addition). Nothing
here says the cone moves in steps; the step is a tool for proving things about runs. Every theorem
is a research consequence with proof status only. No definition is motivated by Canonicle or any
other application. Nothing here is read as, or measures, activation; no meaning is proposed for any
held item; no law is chosen.

## Before and after, in plain words

Before (C-052): the resting states of the whole are the fixed points of one order-preserving map,
with a least and a greatest; nothing was proved about runs. After: one step of size `h` moves each
place's sending toward its answer and each store by `h` times its rate. If the step is small enough
(`h c x ≤ 1` at every place and `h (λ + k L A) ≤ 1` at every patch, where `L` bounds how fast the
share can rise with the store and `A` is the most that can arrive), the step keeps order between
states and keeps the box of states. Then the run from no sending and empty stores climbs to the
least resting state, the run from the top falls to the greatest, and every run in the box is
squeezed between those two for ever. With one resting state every run goes to it. For C-049's
memory family with any constants above the fold, the middle resting state splits the box into four
quarters: a start above it in both coordinates goes to the upper state, a start below it in both
goes to silence, and the two mixed quarters are left undecided by this method.
-/

namespace ObeliskV1.WholeSystemRuns

open Finset Filter Topology Set
open ObeliskV1.InteriorStore ObeliskV1.WholeSystem

set_option linter.unusedSectionVars false

noncomputable section

/-! ## 0. Runs of an order-preserving map (mathematics only) -/

section Runs

variable {Y : Type*} [Fintype Y] {Φ : (Y → ℝ) → (Y → ℝ)}

theorem iterate_monotone_of_le_map (hΦ : Monotone Φ) {a : Y → ℝ} (ha : a ≤ Φ a) :
    Monotone (fun n => Φ^[n] a) := by
  refine monotone_nat_of_le_succ fun n => ?_
  show Φ^[n] a ≤ Φ^[n + 1] a
  rw [Function.iterate_succ_apply]
  exact hΦ.iterate n ha

theorem iterate_antitone_of_map_le (hΦ : Monotone Φ) {a : Y → ℝ} (ha : Φ a ≤ a) :
    Antitone (fun n => Φ^[n] a) := by
  refine antitone_nat_of_succ_le fun n => ?_
  show Φ^[n + 1] a ≤ Φ^[n] a
  rw [Function.iterate_succ_apply]
  exact hΦ.iterate n ha

theorem le_iterate_of_le_map (hΦ : Monotone Φ) {lo : Y → ℝ} (hlo : lo ≤ Φ lo) (n : ℕ) :
    lo ≤ Φ^[n] lo := by
  induction n with
  | zero => exact le_rfl
  | succ n ih => rw [Function.iterate_succ_apply']; exact hlo.trans (hΦ ih)

theorem iterate_le_of_map_le (hΦ : Monotone Φ) {hi : Y → ℝ} (hhi : Φ hi ≤ hi) (n : ℕ) :
    Φ^[n] hi ≤ hi := by
  induction n with
  | zero => exact le_rfl
  | succ n ih => rw [Function.iterate_succ_apply']; exact (hΦ ih).trans hhi

theorem iterate_le_fixed (hΦ : Monotone Φ) {a y : Y → ℝ} (hy : Φ y = y) (h : a ≤ y) (n : ℕ) :
    Φ^[n] a ≤ y := by
  have := hΦ.iterate n h
  rwa [Function.iterate_fixed hy] at this

theorem fixed_le_iterate (hΦ : Monotone Φ) {a y : Y → ℝ} (hy : Φ y = y) (h : y ≤ a) (n : ℕ) :
    y ≤ Φ^[n] a := by
  have := hΦ.iterate n h
  rwa [Function.iterate_fixed hy] at this

theorem fixed_of_tendsto (hc : Continuous Φ) {a L : Y → ℝ}
    (ht : Tendsto (fun n => Φ^[n] a) atTop (𝓝 L)) : Φ L = L := by
  have h1 : Tendsto (fun n => Φ (Φ^[n] a)) atTop (𝓝 (Φ L)) := (hc.tendsto L).comp ht
  have h2 : Tendsto (fun n => Φ (Φ^[n] a)) atTop (𝓝 L) := by
    have : (fun n => Φ (Φ^[n] a)) = fun n => Φ^[n + 1] a := by
      funext n; rw [Function.iterate_succ_apply']
    rw [this]; exact (tendsto_add_atTop_iff_nat 1).2 ht
  exact tendsto_nhds_unique h1 h2

/-- **A start the map moves down keeps moving down and converges to a fixed point**: the
greatest fixed point below the start. -/
theorem tendsto_of_map_le (hΦ : Monotone Φ) (hc : Continuous Φ) {lo a : Y → ℝ}
    (hlo : lo ≤ Φ lo) (hla : lo ≤ a) (ha : Φ a ≤ a) :
    ∃ L, Tendsto (fun n => Φ^[n] a) atTop (𝓝 L) ∧ Φ L = L ∧ lo ≤ L ∧ L ≤ a ∧
      ∀ y, Φ y = y → y ≤ a → y ≤ L := by
  set u : ℕ → Y → ℝ := fun n => Φ^[n] a
  have hanti : Antitone u := iterate_antitone_of_map_le hΦ ha
  have hlow : ∀ n, lo ≤ u n := fun n =>
    (le_iterate_of_le_map hΦ hlo n).trans (hΦ.iterate n hla)
  have hbdd : BddBelow (range u) := ⟨lo, by rintro _ ⟨n, rfl⟩; exact hlow n⟩
  have ht : Tendsto u atTop (𝓝 (⨅ n, u n)) := tendsto_atTop_ciInf hanti hbdd
  refine ⟨⨅ n, u n, ht, fixed_of_tendsto hc ht, le_ciInf hlow, ?_, ?_⟩
  · have := ciInf_le hbdd 0
    simpa [u] using this
  · intro y hy hya
    exact le_ciInf fun n => fixed_le_iterate hΦ hy hya n

/-- **A start the map moves up keeps moving up and converges to a fixed point**: the least fixed
point above the start. -/
theorem tendsto_of_le_map (hΦ : Monotone Φ) (hc : Continuous Φ) {hi a : Y → ℝ}
    (hhi : Φ hi ≤ hi) (hah : a ≤ hi) (ha : a ≤ Φ a) :
    ∃ L, Tendsto (fun n => Φ^[n] a) atTop (𝓝 L) ∧ Φ L = L ∧ a ≤ L ∧ L ≤ hi ∧
      ∀ y, Φ y = y → a ≤ y → L ≤ y := by
  set u : ℕ → Y → ℝ := fun n => Φ^[n] a
  have hmono : Monotone u := iterate_monotone_of_le_map hΦ ha
  have hup : ∀ n, u n ≤ hi := fun n =>
    (hΦ.iterate n hah).trans (iterate_le_of_map_le hΦ hhi n)
  have hbdd : BddAbove (range u) := ⟨hi, by rintro _ ⟨n, rfl⟩; exact hup n⟩
  have ht : Tendsto u atTop (𝓝 (⨆ n, u n)) := tendsto_atTop_ciSup hmono hbdd
  refine ⟨⨆ n, u n, ht, fixed_of_tendsto hc ht, ?_, ciSup_le hup, ?_⟩
  · have := le_ciSup hbdd 0
    simpa [u] using this
  · intro y hy hay
    exact ciSup_le fun n => iterate_le_fixed hΦ hy hay n

/-- Limit points of a sequence squeezed between two convergent sequences lie between the limits. -/
theorem limit_between {u lo hi : ℕ → Y → ℝ} {l g p : Y → ℝ}
    (hlo : Tendsto lo atTop (𝓝 l)) (hhi : Tendsto hi atTop (𝓝 g))
    (h1 : ∀ n, lo n ≤ u n) (h2 : ∀ n, u n ≤ hi n) {φ : ℕ → ℕ} (hφ : StrictMono φ)
    (hp : Tendsto (u ∘ φ) atTop (𝓝 p)) : l ≤ p ∧ p ≤ g :=
  ⟨le_of_tendsto_of_tendsto' (hlo.comp hφ.tendsto_atTop) hp fun n => h1 (φ n),
    le_of_tendsto_of_tendsto' hp (hhi.comp hφ.tendsto_atTop) fun n => h2 (φ n)⟩

end Runs

/-! ## 1. The step of the whole system -/

variable {X S : Type*} [Fintype X] [Fintype S]

/-- The sendings of a state of the whole (the places' coordinates). -/
def sendOf (z : X ⊕ S → ℝ) : X → ℝ := fun x => z (Sum.inl x)

/-- The stores of a state of the whole (the patches' coordinates). -/
def storeOf (z : X ⊕ S → ℝ) : S → ℝ := fun s => z (Sum.inr s)

/-- A state of the whole from its sendings and its stores. -/
def pack (e : X → ℝ) (σ : S → ℝ) : X ⊕ S → ℝ := Sum.elim e σ

theorem sendOf_pack (e : X → ℝ) (σ : S → ℝ) : sendOf (pack e σ) = e := rfl

theorem storeOf_pack (e : X → ℝ) (σ : S → ℝ) : storeOf (pack e σ) = σ := rfl

variable (W : System X S)

/-- ADDED candidate encoding, adopts nothing. **One step of size `h` of the whole**: each place's
sending moves by `h` times its rate (`placeRateW`, relaxation toward its answer at rate `c x`),
each store by `h` times its rate (`storeRateW`). An encoding choice (the forward-Euler step of
C-052's joined rates), in the style of `DriftDiffusion.flowStep`. -/
def step (h : ℝ) (c : X → ℝ) (z : X ⊕ S → ℝ) : X ⊕ S → ℝ :=
  Sum.elim (fun x => z (Sum.inl x) + h * W.placeRateW c (sendOf z) (storeOf z) x)
    (fun s => z (Sum.inr s) + h * W.storeRateW (sendOf z) (storeOf z) s)

/-- ADDED candidate encoding, adopts nothing. The run of steps from a start `z0`. -/
def run (h : ℝ) (c : X → ℝ) (z0 : X ⊕ S → ℝ) (n : ℕ) : X ⊕ S → ℝ := (step W h c)^[n] z0

theorem run_succ (h : ℝ) (c : X → ℝ) (z0 : X ⊕ S → ℝ) (n : ℕ) :
    run W h c z0 (n + 1) = step W h c (run W h c z0 n) := by
  unfold run; rw [Function.iterate_succ_apply']

/-- The top of the box: the bound `G` on sendings and the stores' top `k A / λ` (C-052). -/
def top (G : X → ℝ) : X ⊕ S → ℝ := pack G (W.topStore G)

/-- The state of the whole with sendings `e` and every store at its resting level for what
arrives at it. -/
def restState (e : X → ℝ) : X ⊕ S → ℝ :=
  pack e (fun s => (W.P s).restStore (W.arrivals e s))

/-- The box of states: sendings between `0` and `G`, stores between `0` and their top. -/
def InBox (G : X → ℝ) (z : X ⊕ S → ℝ) : Prop := 0 ≤ z ∧ z ≤ top W G

variable {W}

/-! ### Statement 1: the step's fixed points are the resting states -/

/-- **Statement 1.** For every non-zero step size, the fixed points of the step are exactly the
resting states of C-052 (`AtRest`), with any rates `c`. -/
theorem step_fixed_iff {h : ℝ} (hh : h ≠ 0) (c : X → ℝ) (z : X ⊕ S → ℝ) :
    step W h c z = z ↔ W.AtRest c (sendOf z) (storeOf z) := by
  constructor
  · intro hz
    refine ⟨fun s => ?_, fun x => ?_⟩
    · have := congrFun hz (Sum.inr s)
      simp only [step, Sum.elim_inr] at this
      have h2 : h * W.storeRateW (sendOf z) (storeOf z) s = 0 := by linarith
      exact (mul_eq_zero.1 h2).resolve_left hh
    · have := congrFun hz (Sum.inl x)
      simp only [step, Sum.elim_inl] at this
      have h2 : h * W.placeRateW c (sendOf z) (storeOf z) x = 0 := by linarith
      exact (mul_eq_zero.1 h2).resolve_left hh
  · rintro ⟨hs, hp⟩
    funext i
    cases i with
    | inl x => simp only [step, Sum.elim_inl, hp x, mul_zero, add_zero]
    | inr s => simp only [step, Sum.elim_inr, hs s, mul_zero, add_zero]

/-- **Statement 1 with C-052's `rest_iff`**: under the standing hypotheses and non-zero rates,
the step's fixed points are the states whose stores rest at what arrives and whose sendings are
fixed by C-052's map `sendMap`. -/
theorem step_fixed_iff_rest {G : X → ℝ} (H : W.Hyp G) {h : ℝ} (hh : h ≠ 0) {c : X → ℝ}
    (hc : ∀ x, c x ≠ 0) (z : X ⊕ S → ℝ) :
    step W h c z = z ↔
      (∀ s, storeOf z s = (W.P s).restStore (W.arrivals (sendOf z) s)) ∧
        W.sendMap (sendOf z) = sendOf z :=
  (step_fixed_iff hh c z).trans (System.rest_iff H.K_nonneg H.hardens H.g_nonneg hc _ _)

theorem restState_fixed {G : X → ℝ} (H : W.Hyp G) {h : ℝ} (hh : h ≠ 0) {c : X → ℝ}
    (hc : ∀ x, c x ≠ 0) {e : X → ℝ} (he : W.sendMap e = e) :
    step W h c (restState W e) = restState W e :=
  (step_fixed_iff_rest H hh hc _).2 ⟨fun _ => rfl, he⟩

theorem fixed_eq_restState {G : X → ℝ} (H : W.Hyp G) {h : ℝ} (hh : h ≠ 0) {c : X → ℝ}
    (hc : ∀ x, c x ≠ 0) {z : X ⊕ S → ℝ} (hz : step W h c z = z) :
    z = restState W (sendOf z) ∧ W.sendMap (sendOf z) = sendOf z := by
  obtain ⟨hσ, he⟩ := (step_fixed_iff_rest H hh hc z).1 hz
  refine ⟨funext fun i => ?_, he⟩
  cases i with
  | inl x => rfl
  | inr s => exact hσ s

/-! ### Statement 2: a small step keeps order -/

/-- ADDED candidate encoding, adopts nothing. **The step-size bound** (with every assumption it
needs). `L s` bounds how fast patch `s`'s share can rise with its store on the box
(`r b − r a ≤ L s (b − a)` for `0 ≤ a ≤ b ≤ topStore`); `arrivals G s` is the most that can arrive
at `s`. The step must satisfy `0 ≤ h`, `h c x ≤ 1` at every place and
`h (λ_s + k_s L_s A_s) ≤ 1` at every patch, with rates `c x ≥ 0`. -/
structure StepBound (W : System X S) (G : X → ℝ) (h : ℝ) (c : X → ℝ) (L : S → ℝ) : Prop where
  h_nonneg : 0 ≤ h
  c_nonneg : ∀ x, 0 ≤ c x
  L_nonneg : ∀ s, 0 ≤ L s
  place_small : ∀ x, h * c x ≤ 1
  store_small : ∀ s, h * ((W.P s).lam + (W.P s).k * L s * W.arrivals G s) ≤ 1
  lip : ∀ s a b, 0 ≤ a → a ≤ b → b ≤ W.topStore G s →
    (W.P s).r b - (W.P s).r a ≤ L s * (b - a)

theorem retState_mono (hK : ∀ x s, 0 ≤ W.K x s) (hR : ∀ s x, 0 ≤ W.R s x)
    (hr : ∀ s, Monotone (W.P s).r) {e e' : X → ℝ} {σ σ' : S → ℝ} (he0 : 0 ≤ e) (he : e ≤ e')
    (hσ : σ ≤ σ') (x : X) : W.retState e σ x ≤ W.retState e' σ' x := by
  refine Finset.sum_le_sum fun s _ => mul_le_mul_of_nonneg_left ?_ (hR s x)
  exact mul_le_mul (hr s (hσ s)) (System.arrivals_mono hK he s)
    (System.arrivals_nonneg hK he0 s) ((W.P s).h01 _).1

variable {G : X → ℝ} {h : ℝ} {c : X → ℝ} {L : S → ℝ}

/-- **Statement 2: below the bound, one step keeps order** between two states of the box. -/
theorem step_mono (H : W.Hyp G) (B : StepBound W G h c L) {z z' : X ⊕ S → ℝ} (hz0 : 0 ≤ z)
    (hzG : z ≤ top W G) (hz'G : z' ≤ top W G) (hzz : z ≤ z') :
    step W h c z ≤ step W h c z' := by
  intro i
  have he0 : 0 ≤ sendOf z := fun x => hz0 (Sum.inl x)
  have hee : sendOf z ≤ sendOf z' := fun x => hzz (Sum.inl x)
  have hσσ : storeOf z ≤ storeOf z' := fun s => hzz (Sum.inr s)
  cases i with
  | inl x =>
    simp only [step, Sum.elim_inl, System.placeRateW]
    have hret := retState_mono H.K_nonneg H.R_nonneg H.hardens he0 hee hσσ x
    have hg := H.g_mono x (add_le_add hret (le_refl (W.f x)))
    have hhc : 0 ≤ h * c x := mul_nonneg B.h_nonneg (B.c_nonneg x)
    have e1 := mul_le_mul_of_nonneg_left (hee x) (sub_nonneg.2 (B.place_small x))
    have e2 := mul_le_mul_of_nonneg_left hg hhc
    have q1 : z (Sum.inl x) = sendOf z x := rfl
    have q2 : z' (Sum.inl x) = sendOf z' x := rfl
    rw [q1, q2]
    linarith
  | inr s =>
    simp only [step, Sum.elim_inr, System.storeRateW, storeRate, storeOf]
    have hσ0 : 0 ≤ z (Sum.inr s) := hz0 (Sum.inr s)
    have hσσ' : z (Sum.inr s) ≤ z' (Sum.inr s) := hzz (Sum.inr s)
    have hσ'top : z' (Sum.inr s) ≤ W.topStore G s := hz'G (Sum.inr s)
    have hI0 : 0 ≤ W.arrivals (sendOf z) s := System.arrivals_nonneg H.K_nonneg he0 s
    have hII : W.arrivals (sendOf z) s ≤ W.arrivals (sendOf z') s :=
      System.arrivals_mono H.K_nonneg hee s
    have hIA : W.arrivals (sendOf z) s ≤ W.arrivals G s :=
      System.arrivals_mono H.K_nonneg (fun x => hzG (Sum.inl x)) s
    have hδL := B.lip s _ _ hσ0 hσσ' hσ'top
    have hr1 : 0 ≤ 1 - (W.P s).r (z' (Sum.inr s)) := by linarith [((W.P s).h01 (z' (Sum.inr s))).2]
    have hk := (W.P s).hk
    have hh0 := B.h_nonneg
    have hLd : 0 ≤ L s * (z' (Sum.inr s) - z (Sum.inr s)) :=
      mul_nonneg (B.L_nonneg s) (by linarith)
    have t1 : 0 ≤ h * (W.P s).k * ((1 - (W.P s).r (z' (Sum.inr s))) *
        (W.arrivals (sendOf z') s - W.arrivals (sendOf z) s)) :=
      mul_nonneg (mul_nonneg hh0 hk) (mul_nonneg hr1 (by linarith))
    have t2 := mul_le_mul hδL hIA hI0 hLd
    have t2' := mul_le_mul_of_nonneg_left t2 (mul_nonneg hh0 hk)
    have t3 := mul_le_mul_of_nonneg_right (B.store_small s) (by linarith :
      0 ≤ z' (Sum.inr s) - z (Sum.inr s))
    nlinarith

/-! ### Statement 3: the box is kept -/

theorem top_nonneg (H : W.Hyp G) : (0 : X ⊕ S → ℝ) ≤ top W G := by
  intro i
  cases i with
  | inl x => exact System.bot_le_top H x
  | inr s =>
    show 0 ≤ (W.P s).k * W.arrivals G s / (W.P s).lam
    exact div_nonneg (mul_nonneg (W.P s).hk
      (System.arrivals_nonneg H.K_nonneg (System.bot_le_top H) s)) (W.P s).hl.le

/-- The bottom of the box (no sending, empty stores) is moved up by a step. -/
theorem step_bot (H : W.Hyp G) (B : StepBound W G h c L) : (0 : X ⊕ S → ℝ) ≤ step W h c 0 := by
  obtain ⟨hs, hp⟩ := System.bottom_pushed_up H B.c_nonneg
  intro i
  cases i with
  | inl x =>
    show (0 : ℝ) ≤ 0 + h * W.placeRateW c 0 0 x
    exact by have := mul_nonneg B.h_nonneg (hp x); linarith
  | inr s =>
    show (0 : ℝ) ≤ 0 + h * W.storeRateW 0 0 s
    exact by have := mul_nonneg B.h_nonneg (hs s); linarith

/-- The top of the box is moved down by a step. -/
theorem step_top (H : W.Hyp G) (B : StepBound W G h c L) : step W h c (top W G) ≤ top W G := by
  obtain ⟨hs, hp⟩ := System.top_pushed_down H B.c_nonneg
  intro i
  cases i with
  | inl x =>
    show G x + h * W.placeRateW c G (W.topStore G) x ≤ G x
    have := mul_nonpos_of_nonneg_of_nonpos B.h_nonneg (hp x); linarith
  | inr s =>
    show W.topStore G s + h * W.storeRateW G (W.topStore G) s ≤ W.topStore G s
    have := mul_nonpos_of_nonneg_of_nonpos B.h_nonneg (hs s); linarith

/-- **Statement 3: below the bound, a step keeps the box.** -/
theorem step_inBox (H : W.Hyp G) (B : StepBound W G h c L) {z : X ⊕ S → ℝ} (hz : InBox W G z) :
    InBox W G (step W h c z) :=
  ⟨(step_bot H B).trans (step_mono H B le_rfl (top_nonneg H) hz.2 hz.1),
    (step_mono H B hz.1 hz.2 le_rfl hz.2).trans (step_top H B)⟩

/-- **Statement 3 for runs**: a run that starts in the box stays in it. -/
theorem run_inBox (H : W.Hyp G) (B : StepBound W G h c L) {z0 : X ⊕ S → ℝ} (hz : InBox W G z0)
    (n : ℕ) : InBox W G (run W h c z0 n) := by
  induction n with
  | zero => exact hz
  | succ n ih => rw [run_succ]; exact step_inBox H B ih

/-! ### The step clamped to the box: a tool, equal to the step on the box -/

/-- A tool only: the state moved into the box coordinate by coordinate. -/
def clampB (W : System X S) (G : X → ℝ) (z : X ⊕ S → ℝ) : X ⊕ S → ℝ :=
  fun i => max 0 (min (z i) (top W G i))

theorem clampB_inBox (H : W.Hyp G) (z : X ⊕ S → ℝ) : InBox W G (clampB W G z) :=
  ⟨fun _ => le_max_left _ _, fun i => max_le (top_nonneg H i) (min_le_right _ _)⟩

theorem clampB_of_inBox {z : X ⊕ S → ℝ} (hz : InBox W G z) : clampB W G z = z := by
  funext i
  unfold clampB
  rw [min_eq_left (hz.2 i)]
  exact max_eq_right (hz.1 i)

theorem clampB_mono : Monotone (clampB W G) :=
  fun _ _ hzz i => max_le_max le_rfl (min_le_min (hzz i) le_rfl)

theorem clampB_continuous : Continuous (clampB W G) :=
  continuous_pi fun i => continuous_const.max ((continuous_apply i).min continuous_const)

/-- A tool only: the step applied after clamping into the box. -/
def boxMap (W : System X S) (G : X → ℝ) (h : ℝ) (c : X → ℝ) : (X ⊕ S → ℝ) → X ⊕ S → ℝ :=
  step W h c ∘ clampB W G

theorem boxMap_eq {z : X ⊕ S → ℝ} (hz : InBox W G z) : boxMap W G h c z = step W h c z := by
  simp only [boxMap, Function.comp, clampB_of_inBox hz]

theorem boxMap_mono (H : W.Hyp G) (B : StepBound W G h c L) : Monotone (boxMap W G h c) :=
  fun z z' hzz => step_mono H B (clampB_inBox H z).1 (clampB_inBox H z).2 (clampB_inBox H z').2
    (clampB_mono hzz)

theorem step_continuous (hgc : ∀ x, Continuous (W.g x)) : Continuous (step W h c) := by
  refine continuous_pi fun i => ?_
  cases i with
  | inl x =>
    simp only [step, Sum.elim_inl, System.placeRateW, System.retState, System.arrivals, sendOf,
      storeOf]
    refine (continuous_apply _).add (continuous_const.mul (continuous_const.mul
      (((hgc x).comp ((continuous_finsetSum _ fun s _ => continuous_const.mul
        ((((W.P s).hc.comp (continuous_apply _)).mul (continuous_finsetSum _ fun y _ =>
          continuous_const.mul (continuous_apply _))))).add continuous_const)).sub
        (continuous_apply _))))
  | inr s =>
    simp only [step, Sum.elim_inr, System.storeRateW, storeRate, System.arrivals, sendOf, storeOf]
    refine (continuous_apply _).add (continuous_const.mul (((continuous_const.mul
      (continuous_const.sub ((W.P s).hc.comp (continuous_apply _)))).mul
      (continuous_finsetSum _ fun y _ => continuous_const.mul (continuous_apply _))).sub
      (continuous_const.mul (continuous_apply _))))

theorem boxMap_continuous (hgc : ∀ x, Continuous (W.g x)) : Continuous (boxMap W G h c) :=
  (step_continuous hgc).comp clampB_continuous

theorem iterate_boxMap (H : W.Hyp G) (B : StepBound W G h c L) {z0 : X ⊕ S → ℝ}
    (hz : InBox W G z0) (n : ℕ) : (boxMap W G h c)^[n] z0 = run W h c z0 n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, run_succ, boxMap_eq (run_inBox H B hz n)]

theorem boxMap_bot (H : W.Hyp G) (B : StepBound W G h c L) :
    (0 : X ⊕ S → ℝ) ≤ boxMap W G h c 0 := by
  rw [boxMap_eq ⟨le_rfl, top_nonneg H⟩]; exact step_bot H B

theorem boxMap_top (H : W.Hyp G) (B : StepBound W G h c L) :
    boxMap W G h c (top W G) ≤ top W G := by
  rw [boxMap_eq ⟨top_nonneg H, le_rfl⟩]; exact step_top H B

/-! ### Resting states in the box -/

theorem restState_inBox (H : W.Hyp G) {e : X → ℝ} (he0 : 0 ≤ e) (heG : e ≤ G) :
    InBox W G (restState W e) := by
  refine ⟨fun i => ?_, fun i => ?_⟩
  · cases i with
    | inl x => exact he0 x
    | inr s => exact ((W.P s).restStore_spec _).1
  · cases i with
    | inl x => exact heG x
    | inr s =>
      show (W.P s).restStore (W.arrivals e s) ≤ (W.P s).k * W.arrivals G s / (W.P s).lam
      have h1 := ((W.P s).restStore_spec (W.arrivals e s)).2.1
      rw [max_eq_left (System.arrivals_nonneg H.K_nonneg he0 s)] at h1
      refine h1.trans (div_le_div_of_nonneg_right ?_ (W.P s).hl.le)
      exact mul_le_mul_of_nonneg_left (System.arrivals_mono H.K_nonneg heG s) (W.P s).hk

/-- Every fixed point of the step (non-zero step and rates) lies in the box. -/
theorem fixed_inBox (H : W.Hyp G) (hh : h ≠ 0) (hc : ∀ x, c x ≠ 0) {z : X ⊕ S → ℝ}
    (hz : step W h c z = z) : InBox W G z := by
  obtain ⟨hzr, he⟩ := fixed_eq_restState H hh hc hz
  rw [hzr]
  exact restState_inBox H (System.fixed_in_box H he).1 (System.fixed_in_box H he).2

/-- The least fixed point of the clamped step in the box is the least resting state of C-052,
with its stores at rest. -/
theorem lfp_eq (H : W.Hyp G) (B : StepBound W G h c L) (hh : h ≠ 0) (hc : ∀ x, c x ≠ 0) :
    lfpBox (boxMap W G h c) 0 (top W G) = restState W (W.least G) := by
  obtain ⟨l1, l2, l3, l4⟩ :=
    lfpBox_spec (boxMap_mono H B) (boxMap_bot H B) (boxMap_top H B) (top_nonneg H)
  set ℓ := lfpBox (boxMap W G h c) 0 (top W G)
  have hfix : step W h c ℓ = ℓ := by rw [← boxMap_eq ⟨l1, l2⟩]; exact l3
  obtain ⟨hℓ, hse⟩ := fixed_eq_restState H hh hc hfix
  obtain ⟨hlf, -, hall⟩ := System.least_greatest H
  have hle1 : W.least G ≤ sendOf ℓ := (hall _ hse).1
  have hbox := restState_inBox H (System.fixed_in_box H hlf).1 (System.fixed_in_box H hlf).2
  have hstar : boxMap W G h c (restState W (W.least G)) = restState W (W.least G) := by
    rw [boxMap_eq hbox]; exact restState_fixed H hh hc hlf
  have hle2 := l4 _ hbox.1 hbox.2 hstar.le
  have heq : sendOf ℓ = W.least G := le_antisymm (fun x => hle2 (Sum.inl x)) hle1
  rw [hℓ, heq]

/-- The greatest fixed point of the clamped step in the box is the greatest resting state. -/
theorem gfp_eq (H : W.Hyp G) (B : StepBound W G h c L) (hh : h ≠ 0) (hc : ∀ x, c x ≠ 0) :
    gfpBox (boxMap W G h c) 0 (top W G) = restState W (W.greatest G) := by
  obtain ⟨g1, g2, g3, g4⟩ :=
    gfpBox_spec (boxMap_mono H B) (boxMap_bot H B) (boxMap_top H B) (top_nonneg H)
  set γ := gfpBox (boxMap W G h c) 0 (top W G)
  have hfix : step W h c γ = γ := by rw [← boxMap_eq ⟨g1, g2⟩]; exact g3
  obtain ⟨hγ, hse⟩ := fixed_eq_restState H hh hc hfix
  obtain ⟨-, hgf, hall⟩ := System.least_greatest H
  have hle1 : sendOf γ ≤ W.greatest G := (hall _ hse).2
  have hbox := restState_inBox H (System.fixed_in_box H hgf).1 (System.fixed_in_box H hgf).2
  have hstar : boxMap W G h c (restState W (W.greatest G)) = restState W (W.greatest G) := by
    rw [boxMap_eq hbox]; exact restState_fixed H hh hc hgf
  have hle2 := g4 _ hbox.1 hbox.2 hstar.ge
  have heq : sendOf γ = W.greatest G := le_antisymm hle1 (fun x => hle2 (Sum.inl x))
  rw [hγ, heq]

/-! ### Statement 4: from the bottom and from the top -/

/-- **Statement 4, from the bottom.** Below the bound, with non-zero step and rates and each
response continuous, the run from no sending and empty stores never decreases and converges to the
least resting state of C-052 (stores at rest). -/
theorem run_bottom (H : W.Hyp G) (B : StepBound W G h c L) (hh : h ≠ 0) (hc : ∀ x, c x ≠ 0)
    (hgc : ∀ x, Continuous (W.g x)) :
    Monotone (run W h c 0) ∧
      Tendsto (run W h c 0) atTop (𝓝 (restState W (W.least G))) := by
  have hb : InBox W G 0 := ⟨le_rfl, top_nonneg H⟩
  have he : (fun n => (boxMap W G h c)^[n] 0) = run W h c 0 := funext (iterate_boxMap H B hb)
  refine ⟨he ▸ iterate_monotone_of_le_map (boxMap_mono H B) (boxMap_bot H B), ?_⟩
  rw [← he, ← lfp_eq H B hh hc]
  exact iterate_bottom_tendsto (boxMap_mono H B) (boxMap_continuous hgc) (boxMap_bot H B)
    (boxMap_top H B) (top_nonneg H)

/-- **Statement 4, from the top.** The run from the top of the box never increases and converges
to the greatest resting state. -/
theorem run_top (H : W.Hyp G) (B : StepBound W G h c L) (hh : h ≠ 0) (hc : ∀ x, c x ≠ 0)
    (hgc : ∀ x, Continuous (W.g x)) :
    Antitone (run W h c (top W G)) ∧
      Tendsto (run W h c (top W G)) atTop (𝓝 (restState W (W.greatest G))) := by
  have hb : InBox W G (top W G) := ⟨top_nonneg H, le_rfl⟩
  have he : (fun n => (boxMap W G h c)^[n] (top W G)) = run W h c (top W G) :=
    funext (iterate_boxMap H B hb)
  refine ⟨he ▸ iterate_antitone_of_map_le (boxMap_mono H B) (boxMap_top H B), ?_⟩
  rw [← he, ← gfp_eq H B hh hc]
  exact iterate_top_tendsto (boxMap_mono H B) (boxMap_continuous hgc) (boxMap_bot H B)
    (boxMap_top H B) (top_nonneg H)

/-! ### Statement 5: every run is held between them -/

/-- **Statement 5.** Below the bound, every run that starts in the box stays, at every step,
between the run from the bottom and the run from the top. -/
theorem run_between (H : W.Hyp G) (B : StepBound W G h c L) {z0 : X ⊕ S → ℝ}
    (hz : InBox W G z0) (n : ℕ) :
    run W h c 0 n ≤ run W h c z0 n ∧ run W h c z0 n ≤ run W h c (top W G) n := by
  rw [← iterate_boxMap H B hz, ← iterate_boxMap H B ⟨le_rfl, top_nonneg H⟩,
    ← iterate_boxMap H B ⟨top_nonneg H, le_rfl⟩]
  exact ⟨(boxMap_mono H B).iterate n hz.1, (boxMap_mono H B).iterate n hz.2⟩

/-- **Statement 5, limit points.** Every limit point of a run in the box lies between the least
and the greatest resting state. -/
theorem run_limit_between (H : W.Hyp G) (B : StepBound W G h c L) (hh : h ≠ 0)
    (hc : ∀ x, c x ≠ 0) (hgc : ∀ x, Continuous (W.g x)) {z0 : X ⊕ S → ℝ} (hz : InBox W G z0)
    {φ : ℕ → ℕ} (hφ : StrictMono φ) {p : X ⊕ S → ℝ}
    (hp : Tendsto (run W h c z0 ∘ φ) atTop (𝓝 p)) :
    restState W (W.least G) ≤ p ∧ p ≤ restState W (W.greatest G) :=
  limit_between (run_bottom H B hh hc hgc).2 (run_top H B hh hc hgc).2
    (fun n => (run_between H B hz n).1) (fun n => (run_between H B hz n).2) hφ hp

/-- **Statement 5, one resting state.** If the least and the greatest resting state coincide
(by C-052's `memory_iff`, exactly when there is only one), every run in the box converges to it. -/
theorem run_tendsto_of_unique (H : W.Hyp G) (B : StepBound W G h c L) (hh : h ≠ 0)
    (hc : ∀ x, c x ≠ 0) (hgc : ∀ x, Continuous (W.g x)) (huniq : W.least G = W.greatest G)
    {z0 : X ⊕ S → ℝ} (hz : InBox W G z0) :
    Tendsto (run W h c z0) atTop (𝓝 (restState W (W.least G))) := by
  have ht := (run_top H B hh hc hgc).2
  have hb := (run_bottom H B hh hc hgc).2
  rw [← huniq] at ht
  rw [tendsto_pi_nhds] at ht hb ⊢
  intro i
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le (hb i) (ht i)
    (fun n => (run_between H B hz n).1 i) (fun n => (run_between H B hz n).2 i)

/-! ### Statement 6: starts below a resting state stay below; moved starts keep moving -/

/-- **Statement 6, below.** A run starting in the box at or below a resting state stays at or
below it for ever. -/
theorem run_le_rest (H : W.Hyp G) (B : StepBound W G h c L) (hh : h ≠ 0) (hc : ∀ x, c x ≠ 0)
    {z0 y : X ⊕ S → ℝ} (hz : InBox W G z0) (hy : step W h c y = y) (hzy : z0 ≤ y) (n : ℕ) :
    run W h c z0 n ≤ y := by
  have hyb := fixed_inBox H hh hc hy
  rw [← iterate_boxMap H B hz]
  exact iterate_le_fixed (boxMap_mono H B) (by rw [boxMap_eq hyb]; exact hy) hzy n

/-- **Statement 6, above.** A run starting in the box at or above a resting state stays at or
above it for ever. -/
theorem rest_le_run (H : W.Hyp G) (B : StepBound W G h c L) (hh : h ≠ 0) (hc : ∀ x, c x ≠ 0)
    {z0 y : X ⊕ S → ℝ} (hz : InBox W G z0) (hy : step W h c y = y) (hyz : y ≤ z0) (n : ℕ) :
    y ≤ run W h c z0 n := by
  have hyb := fixed_inBox H hh hc hy
  rw [← iterate_boxMap H B hz]
  exact fixed_le_iterate (boxMap_mono H B) (by rw [boxMap_eq hyb]; exact hy) hyz n

/-- **Statement 6, moved down.** A run starting in the box at a state the step moves down
(`step z0 ≤ z0`) never increases and converges to a resting state: the greatest resting state at
or below the start. -/
theorem run_down (H : W.Hyp G) (B : StepBound W G h c L) (hh : h ≠ 0) (hc : ∀ x, c x ≠ 0)
    (hgc : ∀ x, Continuous (W.g x)) {z0 : X ⊕ S → ℝ} (hz : InBox W G z0)
    (hdown : step W h c z0 ≤ z0) :
    Antitone (run W h c z0) ∧ ∃ Lim, Tendsto (run W h c z0) atTop (𝓝 Lim) ∧
      step W h c Lim = Lim ∧ Lim ≤ z0 ∧ ∀ y, step W h c y = y → y ≤ z0 → y ≤ Lim := by
  have he : (fun n => (boxMap W G h c)^[n] z0) = run W h c z0 := funext (iterate_boxMap H B hz)
  have hd : boxMap W G h c z0 ≤ z0 := by rw [boxMap_eq hz]; exact hdown
  obtain ⟨Lim, ht, hfix, h0, hle, hall⟩ :=
    tendsto_of_map_le (boxMap_mono H B) (boxMap_continuous hgc) (boxMap_bot H B) hz.1 hd
  have hLb : InBox W G Lim := ⟨h0, hle.trans hz.2⟩
  refine ⟨he ▸ iterate_antitone_of_map_le (boxMap_mono H B) hd, Lim, he ▸ ht,
    by rw [← boxMap_eq hLb]; exact hfix, hle, fun y hy hyz => hall y ?_ hyz⟩
  rw [boxMap_eq (fixed_inBox H hh hc hy)]; exact hy

/-- **Statement 6, moved up.** A run starting in the box at a state the step moves up
(`z0 ≤ step z0`) never decreases and converges to the least resting state at or above the start. -/
theorem run_up (H : W.Hyp G) (B : StepBound W G h c L) (hh : h ≠ 0) (hc : ∀ x, c x ≠ 0)
    (hgc : ∀ x, Continuous (W.g x)) {z0 : X ⊕ S → ℝ} (hz : InBox W G z0)
    (hup : z0 ≤ step W h c z0) :
    Monotone (run W h c z0) ∧ ∃ Lim, Tendsto (run W h c z0) atTop (𝓝 Lim) ∧
      step W h c Lim = Lim ∧ z0 ≤ Lim ∧ ∀ y, step W h c y = y → z0 ≤ y → Lim ≤ y := by
  have he : (fun n => (boxMap W G h c)^[n] z0) = run W h c z0 := funext (iterate_boxMap H B hz)
  have hu : z0 ≤ boxMap W G h c z0 := by rw [boxMap_eq hz]; exact hup
  obtain ⟨Lim, ht, hfix, hge, hle, hall⟩ :=
    tendsto_of_le_map (boxMap_mono H B) (boxMap_continuous hgc) (boxMap_top H B) hz.2 hu
  have hLb : InBox W G Lim := ⟨hz.1.trans hge, hle⟩
  refine ⟨he ▸ iterate_monotone_of_le_map (boxMap_mono H B) hu, Lim, he ▸ ht,
    by rw [← boxMap_eq hLb]; exact hfix, hge, fun y hy hzy => hall y ?_ hzy⟩
  rw [boxMap_eq (fixed_inBox H hh hc hy)]; exact hy

/-! ### Resting stores, and comparison of runs -/

/-- A place whose patches' stores are at rest is moved by `h c` times the gap between C-052's map
and its sending. -/
theorem step_restState_inl (H : W.Hyp G) {e : X → ℝ} (he0 : 0 ≤ e) (x : X) :
    step W h c (restState W e) (Sum.inl x) = e x + h * (c x * (W.sendMap e x - e x)) := by
  show e x + h * W.placeRateW c e (fun s => (W.P s).restStore (W.arrivals e s)) x = _
  unfold System.placeRateW
  rw [System.retState_rest (hK := H.K_nonneg) he0]
  rfl

/-- A store at rest is not moved by a step. -/
theorem step_restState_inr (H : W.Hyp G) {e : X → ℝ} (he0 : 0 ≤ e) (s : S) :
    step W h c (restState W e) (Sum.inr s) = restState W e (Sum.inr s) := by
  show restState W e (Sum.inr s) + h * W.storeRateW e (fun s => (W.P s).restStore
    (W.arrivals e s)) s = _
  have h1 := ((W.P s).restStore_spec (W.arrivals e s)).2.2
  rw [max_eq_left (System.arrivals_nonneg H.K_nonneg he0 s)] at h1
  unfold System.storeRateW
  rw [h1, mul_zero, add_zero]

/-- The state with sendings `e` and stores at rest is moved up by a step when C-052's map moves
`e` up. -/
theorem restState_le_step (H : W.Hyp G) (B : StepBound W G h c L) {e : X → ℝ} (he0 : 0 ≤ e)
    (hup : e ≤ W.sendMap e) : restState W e ≤ step W h c (restState W e) := by
  intro i
  cases i with
  | inl x =>
    rw [step_restState_inl H he0 x]
    have := mul_nonneg B.h_nonneg (mul_nonneg (B.c_nonneg x) (sub_nonneg.2 (hup x)))
    show e x ≤ _; linarith
  | inr s => rw [step_restState_inr H he0 s]

/-- ... and moved down when C-052's map moves `e` down. -/
theorem step_le_restState (H : W.Hyp G) (B : StepBound W G h c L) {e : X → ℝ} (he0 : 0 ≤ e)
    (hdown : W.sendMap e ≤ e) : step W h c (restState W e) ≤ restState W e := by
  intro i
  cases i with
  | inl x =>
    rw [step_restState_inl H he0 x]
    have := mul_nonneg B.h_nonneg (mul_nonneg (B.c_nonneg x) (sub_nonneg.2 (hdown x)))
    show _ ≤ e x; nlinarith [mul_nonneg B.h_nonneg (B.c_nonneg x)]
  | inr s => rw [step_restState_inr H he0 s]

/-- **Statement 3, the brief's smaller box**: states with sendings between `0` and `G` and
stores between `0` and their resting level under the most arrival (`restState W G`) are kept by a
step below the bound. -/
theorem step_inRestBox (H : W.Hyp G) (B : StepBound W G h c L) {z : X ⊕ S → ℝ} (h0 : 0 ≤ z)
    (hz : z ≤ restState W G) : 0 ≤ step W h c z ∧ step W h c z ≤ restState W G := by
  have hb := restState_inBox H (System.bot_le_top H) le_rfl
  exact ⟨(step_bot H B).trans (step_mono H B le_rfl (top_nonneg H) (hz.trans hb.2) h0),
    (step_mono H B h0 (hz.trans hb.2) hb.2 hz).trans
      (step_le_restState H B (System.bot_le_top H) (System.map_le_top H))⟩

/-- Runs from ordered starts in the box stay ordered. -/
theorem run_mono (H : W.Hyp G) (B : StepBound W G h c L) {z z' : X ⊕ S → ℝ} (hz : InBox W G z)
    (hz' : InBox W G z') (hle : z ≤ z') (n : ℕ) : run W h c z n ≤ run W h c z' n := by
  rw [← iterate_boxMap H B hz, ← iterate_boxMap H B hz']
  exact (boxMap_mono H B).iterate n hle

theorem restState_zero : restState W 0 = 0 := by
  funext i
  cases i with
  | inl x => rfl
  | inr s =>
    show (W.P s).restStore (W.arrivals 0 s) = 0
    have h0 : W.arrivals 0 s = 0 := by simp [System.arrivals]
    rw [h0]
    have h1 := ((W.P s).restStore_spec 0).1
    have h2 := ((W.P s).restStore_spec 0).2.1
    simp only [max_self, mul_zero, zero_div] at h2
    linarith

/-- Squeeze for states: a run between two runs with the same limit has that limit. -/
theorem tendsto_squeeze {u lo hi : ℕ → X ⊕ S → ℝ} {p : X ⊕ S → ℝ}
    (hlo : Tendsto lo atTop (𝓝 p)) (hhi : Tendsto hi atTop (𝓝 p)) (h1 : ∀ n, lo n ≤ u n)
    (h2 : ∀ n, u n ≤ hi n) : Tendsto u atTop (𝓝 p) := by
  rw [tendsto_pi_nhds] at hlo hhi ⊢
  intro i
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le (hlo i) (hhi i) (fun n => h1 n i)
    (fun n => h2 n i)

/-! ## 7. C-049's memory family: one place, one patch, any constants above the fold -/

section Family

open ObeliskV1.CoupledMemory

/-- ADDED candidate encoding, adopts nothing. C-049's family's patch: `InteriorStore.plainRate κ`
with loss `λ`, share equal to the store (clamped to `[0, 1]`: a tool, as in C-052's `memPatch`). -/
def famPatch {κ lam : ℝ} (hκ : 0 < κ) (hl : 0 < lam) : Patch where
  k := κ
  lam := lam
  r := clamp01
  hk := hκ.le
  hl := hl
  hc := continuous_const.max (continuous_id.min continuous_const)
  h01 _ := ⟨le_max_left _ _, max_le zero_le_one (min_le_right _ _)⟩

/-- ADDED candidate encoding, adopts nothing. C-049's family as a joined system (C-052 section 8
with general constants): one place, one patch, the place answering `γ b / (1 + b)`, no drive. -/
def famSystem {κ lam : ℝ} (hκ : 0 < κ) (hl : 0 < lam) (γ : ℝ) : System Unit Unit where
  K _ _ := 1
  R _ _ := 1
  P _ := famPatch hκ hl
  g _ := answer γ
  f _ := 0

variable {κ lam γ : ℝ}

theorem answer_mono (hγ : 0 ≤ γ) : Monotone (answer γ) :=
  fun _ _ h => mul_le_mul_of_nonneg_left (hypHard_monotone one_pos h) hγ

/-- The answer is strictly increasing on non-negative returns. -/
theorem answer_le_answer_iff (hγ : 0 < γ) {b₁ b₂ : ℝ} (h1 : 0 ≤ b₁) (h2 : 0 ≤ b₂) :
    answer γ b₁ ≤ answer γ b₂ ↔ b₁ ≤ b₂ := by
  rw [answer_of_pos h1, answer_of_pos h2, div_le_div_iff₀ (by linarith) (by linarith)]
  constructor <;> intro h <;> nlinarith

theorem le_iff2 {z z' : Unit ⊕ Unit → ℝ} :
    z ≤ z' ↔ z (Sum.inl ()) ≤ z' (Sum.inl ()) ∧ z (Sum.inr ()) ≤ z' (Sum.inr ()) :=
  ⟨fun h => ⟨h _, h _⟩, fun ⟨a, b⟩ i => by rcases i with ⟨⟨⟩⟩ | ⟨⟨⟩⟩; exacts [a, b]⟩

theorem eq_iff2 {z z' : Unit ⊕ Unit → ℝ} :
    z = z' ↔ z (Sum.inl ()) = z' (Sum.inl ()) ∧ z (Sum.inr ()) = z' (Sum.inr ()) :=
  ⟨fun h => ⟨by rw [h], by rw [h]⟩, fun ⟨a, b⟩ => funext fun i => by
    rcases i with ⟨⟨⟩⟩ | ⟨⟨⟩⟩; exacts [a, b]⟩

variable (hκ : 0 < κ) (hl : 0 < lam)
include hκ hl

theorem famHyp (hγ : 0 < γ) : (famSystem hκ hl γ).Hyp (fun _ => γ) where
  K_nonneg _ _ := zero_le_one
  R_nonneg _ _ := zero_le_one
  hardens _ := clamp01_monotone
  g_mono _ := answer_mono hγ.le
  g_nonneg _ y := answer_nonneg hγ.le y
  g_le _ y := (answer_lt hγ y).le

theorem fam_arrivals (e : Unit → ℝ) : (famSystem hκ hl γ).arrivals e () = e () := by
  simp [System.arrivals, famSystem]

theorem plainRest_lt_one {I : ℝ} (hI : 0 ≤ I) : plainRest κ I lam < 1 := by
  unfold plainRest
  rw [div_lt_one (by positivity)]
  linarith

theorem plainRest_mem' {I : ℝ} (hI : 0 ≤ I) : 0 ≤ plainRest κ I lam ∧ plainRest κ I lam ≤ 1 :=
  plainRest_mem (mul_nonneg hκ.le hI) hl.le (by positivity)

theorem famPatch_restStore {I : ℝ} (hI : 0 ≤ I) :
    (famPatch hκ hl).restStore I = plainRest κ I lam := by
  obtain ⟨h0, h1⟩ := plainRest_mem' hκ hl hI
  symm
  refine (famPatch hκ hl).restStore_unique clamp01_monotone hI ?_
  show storeRate κ I lam clamp01 (plainRest κ I lam) = 0
  have : storeRate κ I lam clamp01 (plainRest κ I lam) =
      plainRate κ I lam (plainRest κ I lam) := by
    unfold storeRate plainRate; rw [clamp01_of_mem h0 h1]
  rw [this, plain_rest_iff (by positivity)]

theorem fam_sendMap {e : Unit → ℝ} (he : 0 ≤ e ()) :
    (famSystem hκ hl γ).sendMap e () = answer γ (plainRest κ (e ()) lam * e ()) := by
  have hp := plainRest_mem' hκ hl he
  have harr : ∀ u, (famSystem hκ hl γ).arrivals e u = e () := fun u => by
    cases u; exact fam_arrivals hκ hl e
  simp only [System.sendMap, System.returnAt, harr]
  simp only [famSystem, Finset.univ_unique, Finset.sum_singleton, one_mul, add_zero]
  rw [(famPatch hκ hl).sentBack_of_nonneg he, famPatch_restStore hκ hl he]
  show answer γ (clamp01 (plainRest κ (e ()) lam) * e ()) = _
  rw [clamp01_of_mem hp.1 hp.2]

theorem fam_step_inl (h : ℝ) (c : Unit → ℝ) (z : Unit ⊕ Unit → ℝ) :
    step (famSystem hκ hl γ) h c z (Sum.inl ()) = z (Sum.inl ()) +
      h * (c () * (answer γ (clamp01 (z (Sum.inr ())) * z (Sum.inl ())) - z (Sum.inl ()))) := by
  simp [step, System.placeRateW, System.retState, System.arrivals, famSystem, famPatch, sendOf,
    storeOf]

theorem fam_step_inr (h : ℝ) (c : Unit → ℝ) (z : Unit ⊕ Unit → ℝ) :
    step (famSystem hκ hl γ) h c z (Sum.inr ()) = z (Sum.inr ()) +
      h * storeRate κ (z (Sum.inl ())) lam clamp01 (z (Sum.inr ())) := by
  simp [step, System.storeRateW, System.arrivals, famSystem, famPatch, sendOf, storeOf]

/-- The width `√((γ − 1)² − 4λ/κ)` between the two non-silent rests above the fold. -/
def foldQ (κ lam γ : ℝ) : ℝ := Real.sqrt ((γ - 1) ^ 2 - 4 * lam / κ)

/-- The middle resting sending above the fold. -/
def eMid (κ lam γ : ℝ) : ℝ := ((γ - 1) - foldQ κ lam γ) / 2

/-- The upper resting sending above the fold. -/
def eUp (κ lam γ : ℝ) : ℝ := ((γ - 1) + foldQ κ lam γ) / 2

/-- The quadratic of C-049 factors through the two rests. -/
theorem quad_factor (hD : 4 * lam / κ < (γ - 1) ^ 2) (e : ℝ) :
    κ * e ^ 2 - κ * (γ - 1) * e + lam = κ * (e - eMid κ lam γ) * (e - eUp κ lam γ) := by
  have hq2 : foldQ κ lam γ ^ 2 = (γ - 1) ^ 2 - 4 * lam / κ := Real.sq_sqrt (by linarith)
  have hk : κ * (4 * lam / κ) = 4 * lam := by field_simp
  unfold eMid eUp
  linear_combination (κ / 4) * hq2 - (1 / 4) * hk

/-- **The gap of the one-place map, exactly**: for `e > 0` with the store at rest,
`(answer − e) · (κ e + λ)(ρ e + 1) = − e · (κ e² − κ (γ − 1) e + λ)`. -/
theorem fam_gap {e : ℝ} (he : 0 < e) :
    (answer γ (plainRest κ e lam * e) - e) * ((κ * e + lam) * (plainRest κ e lam * e + 1)) =
      -e * (κ * e ^ 2 - κ * (γ - 1) * e + lam) := by
  have hpos : 0 < κ * e + lam := by positivity
  have hρ : plainRest κ e lam * (κ * e + lam) = κ * e := by
    unfold plainRest; field_simp
  have hb : 0 ≤ plainRest κ e lam * e := mul_nonneg (plainRest_mem' hκ hl he.le).1 he.le
  rw [answer_of_pos hb]
  have hd : plainRest κ e lam * e + 1 ≠ 0 := by linarith
  have h1 : (γ * (plainRest κ e lam * e) / (plainRest κ e lam * e + 1) - e) *
      ((κ * e + lam) * (plainRest κ e lam * e + 1)) =
      (γ * (plainRest κ e lam * e) - e * (plainRest κ e lam * e + 1)) * (κ * e + lam) := by
    field_simp
  rw [h1]
  linear_combination (γ * e - e * e) * hρ

theorem fam_gap_factor_pos {e : ℝ} (he : 0 < e) :
    0 < (κ * e + lam) * (plainRest κ e lam * e + 1) := by
  have hb : 0 ≤ plainRest κ e lam * e := mul_nonneg (plainRest_mem' hκ hl he.le).1 he.le
  have : 0 < κ * e + lam := by positivity
  positivity

variable (hγ : 1 ≤ γ) (hD : 4 * lam / κ < (γ - 1) ^ 2)

include hγ hD in
theorem fold_facts : 0 < eMid κ lam γ ∧ eMid κ lam γ < eUp κ lam γ := by
  obtain ⟨-, hm, hd, hq⟩ := ObeliskV1.RecordSharpenings.fold_above hκ hl hγ hD 0 0
  refine ⟨hm, ?_⟩
  unfold eMid eUp foldQ; linarith

include hγ hD in
theorem gamma_pos : 0 < γ := by
  have := (fold_facts hκ hl hγ hD).1
  unfold eMid at this
  have hq : 0 ≤ foldQ κ lam γ := Real.sqrt_nonneg _
  linarith

include hγ hD in
/-- **The resting sendings of the family above the fold are exactly `0`, the middle and the
upper** (C-051 item 7, read through C-052's map). -/
theorem fam_fixed_iff (e : Unit → ℝ) :
    (famSystem hκ hl γ).sendMap e = e ↔ e () = 0 ∨ e () = eMid κ lam γ ∨ e () = eUp κ lam γ := by
  have hγ0 := gamma_pos hκ hl hγ hD
  have hfu : (famSystem hκ hl γ).sendMap e = e ↔ (famSystem hκ hl γ).sendMap e () = e () :=
    ⟨fun h => congrFun h (), fun h => funext fun u => by cases u; exact h⟩
  rw [hfu]
  obtain ⟨hiff, -, -, -⟩ := ObeliskV1.RecordSharpenings.fold_above hκ hl hγ hD
    (plainRest κ (e ()) lam) (e ())
  constructor
  · intro h
    have he : 0 ≤ e () := by rw [← h]; exact answer_nonneg hγ0.le _
    rw [fam_sendMap hκ hl he] at h
    have h1 : plainRate κ (e ()) lam (plainRest κ (e ()) lam) = 0 :=
      (plain_rest_iff (by positivity)).2 rfl
    rcases hiff.1 ⟨h1, h⟩ with ⟨-, h0⟩ | ⟨hm | hu, -⟩
    · exact Or.inl h0
    · exact Or.inr (Or.inl hm)
    · exact Or.inr (Or.inr hu)
  · intro h
    have he : 0 ≤ e () := by
      rcases h with h | h | h
      · rw [h]
      · rw [h]; exact (fold_facts hκ hl hγ hD).1.le
      · rw [h]; exact (lt_trans (fold_facts hκ hl hγ hD).1 (fold_facts hκ hl hγ hD).2).le
    rw [fam_sendMap hκ hl he]
    have hρ : plainRest κ (e ()) lam * (κ * e () + lam) = κ * e () := by
      unfold plainRest; field_simp
    rcases h with h | h | h
    · rw [h]; simp [answer_of_nonpos]
    · exact (hiff.2 (Or.inr ⟨Or.inl h, hρ⟩)).2
    · exact (hiff.2 (Or.inr ⟨Or.inr h, hρ⟩)).2

/-- The middle resting state of the whole (sending and store). -/
def zMid (hκ : 0 < κ) (hl : 0 < lam) (γ : ℝ) : Unit ⊕ Unit → ℝ :=
  restState (famSystem hκ hl γ) (fun _ => eMid κ lam γ)

/-- The upper resting state of the whole (sending and store). -/
def zUp (hκ : 0 < κ) (hl : 0 < lam) (γ : ℝ) : Unit ⊕ Unit → ℝ :=
  restState (famSystem hκ hl γ) (fun _ => eUp κ lam γ)

theorem restState_inr_fam {v : ℝ} (hv : 0 ≤ v) :
    restState (famSystem hκ hl γ) (fun _ => v) (Sum.inr ()) = plainRest κ v lam := by
  show (famPatch hκ hl).restStore ((famSystem hκ hl γ).arrivals (fun _ => v) ()) = _
  rw [fam_arrivals]; exact famPatch_restStore hκ hl hv

include hγ hD in
theorem zMid_coords : zMid hκ hl γ (Sum.inl ()) = eMid κ lam γ ∧
    zMid hκ hl γ (Sum.inr ()) = plainRest κ (eMid κ lam γ) lam :=
  ⟨rfl, restState_inr_fam hκ hl (fold_facts hκ hl hγ hD).1.le⟩

include hγ hD in
theorem zUp_coords : zUp hκ hl γ (Sum.inl ()) = eUp κ lam γ ∧
    zUp hκ hl γ (Sum.inr ()) = plainRest κ (eUp κ lam γ) lam :=
  ⟨rfl, restState_inr_fam hκ hl
    (lt_trans (fold_facts hκ hl hγ hD).1 (fold_facts hκ hl hγ hD).2).le⟩

variable {h : ℝ} {c : Unit → ℝ} {Lf : Unit → ℝ}

include hγ hD in
/-- **The resting states of the step for the family above the fold**: silence, the middle and the
upper state, for every non-zero step and rate. -/
theorem fam_step_fixed (hh : h ≠ 0) (hc : ∀ x, c x ≠ 0) {z : Unit ⊕ Unit → ℝ}
    (hz : step (famSystem hκ hl γ) h c z = z) :
    z = 0 ∨ z = zMid hκ hl γ ∨ z = zUp hκ hl γ := by
  have H := famHyp hκ hl (gamma_pos hκ hl hγ hD)
  obtain ⟨hzr, he⟩ := fixed_eq_restState H hh hc hz
  have hfun : sendOf z = fun _ => sendOf z () := funext fun u => by cases u; rfl
  rw [hfun] at hzr
  rcases (fam_fixed_iff hκ hl hγ hD _).1 he with h0 | hm | hu
  · left; rw [hzr, h0]; exact restState_zero
  · right; left; rw [hzr, hm]; rfl
  · right; right; rw [hzr, hu]; rfl

include hγ hD in
theorem zMid_fixed (hh : h ≠ 0) (hc : ∀ x, c x ≠ 0) :
    step (famSystem hκ hl γ) h c (zMid hκ hl γ) = zMid hκ hl γ :=
  restState_fixed (famHyp hκ hl (gamma_pos hκ hl hγ hD)) hh hc
    ((fam_fixed_iff hκ hl hγ hD _).2 (Or.inr (Or.inl rfl)))

include hγ hD in
theorem zUp_fixed (hh : h ≠ 0) (hc : ∀ x, c x ≠ 0) :
    step (famSystem hκ hl γ) h c (zUp hκ hl γ) = zUp hκ hl γ :=
  restState_fixed (famHyp hκ hl (gamma_pos hκ hl hγ hD)) hh hc
    ((fam_fixed_iff hκ hl hγ hD _).2 (Or.inr (Or.inr rfl)))

include hγ hD in
theorem fam_least : (famSystem hκ hl γ).least (fun _ => γ) = 0 :=
  System.least_eq_zero (famHyp hκ hl (gamma_pos hκ hl hγ hD)) rfl
    fun _ => by simp [famSystem, answer_of_nonpos]

include hγ hD in
theorem fam_greatest : (famSystem hκ hl γ).greatest (fun _ => γ) = fun _ => eUp κ lam γ := by
  have H := famHyp hκ hl (gamma_pos hκ hl hγ hD)
  obtain ⟨-, hg, hall⟩ := System.least_greatest H
  have hu : (famSystem hκ hl γ).sendMap (fun _ => eUp κ lam γ) = fun _ => eUp κ lam γ :=
    (fam_fixed_iff hκ hl hγ hD _).2 (Or.inr (Or.inr rfl))
  have hge := (hall _ hu).2 ()
  obtain ⟨hm0, hmu⟩ := fold_facts hκ hl hγ hD
  funext u
  cases u
  rcases (fam_fixed_iff hκ hl hγ hD _).1 hg with h | h | h
  · exfalso; simp only at hge; linarith
  · exfalso; simp only at hge; linarith
  · exact h

include hγ hD in
theorem fam_run_top (B : StepBound (famSystem hκ hl γ) (fun _ => γ) h c Lf) (hh : h ≠ 0)
    (hc : ∀ x, c x ≠ 0) :
    Tendsto (run (famSystem hκ hl γ) h c (top (famSystem hκ hl γ) (fun _ => γ))) atTop
      (𝓝 (zUp hκ hl γ)) := by
  have := (run_top (famHyp hκ hl (gamma_pos hκ hl hγ hD)) B hh hc
    (fun _ => answer_continuous γ)).2
  rwa [fam_greatest hκ hl hγ hD] at this

include hγ hD in
theorem fam_run_bottom (B : StepBound (famSystem hκ hl γ) (fun _ => γ) h c Lf) (hh : h ≠ 0)
    (hc : ∀ x, c x ≠ 0) :
    Tendsto (run (famSystem hκ hl γ) h c 0) atTop (𝓝 0) := by
  have := (run_bottom (famHyp hκ hl (gamma_pos hκ hl hγ hD)) B hh hc
    (fun _ => answer_continuous γ)).2
  rwa [fam_least hκ hl hγ hD, restState_zero] at this

include hγ hD in
/-- **Statement 7(a): at or above the upper state, to the upper state.** -/
theorem fam_above_upper (B : StepBound (famSystem hκ hl γ) (fun _ => γ) h c Lf) (hh : h ≠ 0)
    (hc : ∀ x, c x ≠ 0) {z0 : Unit ⊕ Unit → ℝ} (hz : InBox (famSystem hκ hl γ) (fun _ => γ) z0)
    (hu : zUp hκ hl γ ≤ z0) :
    Tendsto (run (famSystem hκ hl γ) h c z0) atTop (𝓝 (zUp hκ hl γ)) := by
  have H := famHyp hκ hl (gamma_pos hκ hl hγ hD)
  exact tendsto_squeeze tendsto_const_nhds (fam_run_top hκ hl hγ hD B hh hc)
    (fun n => rest_le_run H B hh hc hz (zUp_fixed hκ hl hγ hD hh hc) hu n)
    (fun n => (run_between H B hz n).2)

include hγ hD in
/-- **Statement 7(b): above the middle state, moved up, to the upper state.** A run starting in
the box at or above the middle state, not at it, at a point the step moves up, converges to the
upper state. -/
theorem fam_up_above_mid (B : StepBound (famSystem hκ hl γ) (fun _ => γ) h c Lf) (hh : h ≠ 0)
    (hc : ∀ x, c x ≠ 0) {z0 : Unit ⊕ Unit → ℝ} (hz : InBox (famSystem hκ hl γ) (fun _ => γ) z0)
    (hm : zMid hκ hl γ ≤ z0) (hne : z0 ≠ zMid hκ hl γ)
    (hup : z0 ≤ step (famSystem hκ hl γ) h c z0) :
    Tendsto (run (famSystem hκ hl γ) h c z0) atTop (𝓝 (zUp hκ hl γ)) := by
  have H := famHyp hκ hl (gamma_pos hκ hl hγ hD)
  obtain ⟨-, Lim, ht, hfix, hle, -⟩ := run_up H B hh hc (fun _ => answer_continuous γ) hz hup
  obtain ⟨hm0, -⟩ := fold_facts hκ hl hγ hD
  rcases fam_step_fixed hκ hl hγ hD hh hc hfix with h0 | h1 | h2
  · exfalso
    have := (hm.trans hle) (Sum.inl ())
    rw [h0, (zMid_coords hκ hl hγ hD).1] at this
    exact absurd this (not_le.2 hm0)
  · exact absurd (le_antisymm (h1 ▸ hle) hm) hne
  · rwa [h2] at ht

include hγ hD in
/-- **Statement 7(c): below the middle state, moved down, to silence.** -/
theorem fam_down_below_mid (B : StepBound (famSystem hκ hl γ) (fun _ => γ) h c Lf) (hh : h ≠ 0)
    (hc : ∀ x, c x ≠ 0) {z0 : Unit ⊕ Unit → ℝ} (hz : InBox (famSystem hκ hl γ) (fun _ => γ) z0)
    (hm : z0 ≤ zMid hκ hl γ) (hne : z0 ≠ zMid hκ hl γ)
    (hdown : step (famSystem hκ hl γ) h c z0 ≤ z0) :
    Tendsto (run (famSystem hκ hl γ) h c z0) atTop (𝓝 0) := by
  have H := famHyp hκ hl (gamma_pos hκ hl hγ hD)
  obtain ⟨-, Lim, ht, hfix, hle, -⟩ := run_down H B hh hc (fun _ => answer_continuous γ) hz hdown
  obtain ⟨-, hmu⟩ := fold_facts hκ hl hγ hD
  rcases fam_step_fixed hκ hl hγ hD hh hc hfix with h0 | h1 | h2
  · rwa [h0] at ht
  · exact absurd (le_antisymm hm (h1 ▸ hle)) hne
  · exfalso
    have := (hle.trans hm) (Sum.inl ())
    rw [h2, (zUp_coords hκ hl hγ hD).1, (zMid_coords hκ hl hγ hD).1] at this
    linarith

include hγ hD in
/-- **Statement 7(d): the upper quarter.** A run starting in the box strictly above the middle
state in both coordinates (sending and store) converges to the upper state. -/
theorem fam_upper_quarter (B : StepBound (famSystem hκ hl γ) (fun _ => γ) h c Lf) (hh : h ≠ 0)
    (hc : ∀ x, c x ≠ 0) {z0 : Unit ⊕ Unit → ℝ} (hz : InBox (famSystem hκ hl γ) (fun _ => γ) z0)
    (h1 : eMid κ lam γ < z0 (Sum.inl ())) (h2 : plainRest κ (eMid κ lam γ) lam < z0 (Sum.inr ())) :
    Tendsto (run (famSystem hκ hl γ) h c z0) atTop (𝓝 (zUp hκ hl γ)) := by
  have H := famHyp hκ hl (gamma_pos hκ hl hγ hD)
  obtain ⟨hm0, hmu⟩ := fold_facts hκ hl hγ hD
  set em := eMid κ lam γ
  set eu := eUp κ lam γ
  set σm := plainRest κ em lam
  set δ := (z0 (Sum.inr ()) - σm) * lam / κ
  have hδ : 0 < δ := div_pos (mul_pos (by linarith) hl) hκ
  set e1 := min (min (z0 (Sum.inl ())) eu) (em + δ)
  have he1m : em < e1 := lt_min (lt_min h1 hmu) (by linarith)
  have he1z : e1 ≤ z0 (Sum.inl ()) := (min_le_left _ _).trans (min_le_left _ _)
  have he1u : e1 ≤ eu := (min_le_left _ _).trans (min_le_right _ _)
  have he1d : e1 ≤ em + δ := min_le_right _ _
  have he10 : 0 ≤ e1 := (hm0.trans he1m).le
  -- the start of comparison: sending `e1`, store at rest
  set w := restState (famSystem hκ hl γ) (fun _ => e1)
  have hwr : w (Sum.inr ()) = plainRest κ e1 lam := restState_inr_fam hκ hl he10
  have hlip := (famPatch hκ hl).restStore_lip clamp01_monotone e1 em
  rw [famPatch_restStore hκ hl he10, famPatch_restStore hκ hl hm0.le,
    abs_of_nonneg (by linarith : 0 ≤ e1 - em)] at hlip
  have hσ1 : plainRest κ e1 lam ≤ z0 (Sum.inr ()) := by
    have hk : (famPatch hκ hl).k / (famPatch hκ hl).lam * δ = z0 (Sum.inr ()) - σm := by
      show κ / lam * ((z0 (Sum.inr ()) - σm) * lam / κ) = _
      field_simp
    have := mul_le_mul_of_nonneg_left (by linarith : e1 - em ≤ δ)
      (div_nonneg (famPatch hκ hl).hk (famPatch hκ hl).hl.le)
    have := (le_abs_self _).trans hlip
    linarith
  have hwz : w ≤ z0 := le_iff2.2 ⟨he1z, hwr ▸ hσ1⟩
  have hfu : (famSystem hκ hl γ).sendMap (fun _ => eu) = fun _ => eu :=
    (fam_fixed_iff hκ hl hγ hD _).2 (Or.inr (Or.inr rfl))
  have heuG : eu ≤ γ := (System.fixed_in_box H hfu).2 ()
  have hwb : InBox (famSystem hκ hl γ) (fun _ => γ) w :=
    restState_inBox H (fun _ => he10) (fun _ => he1u.trans heuG)
  -- `w` is moved up: the one-place map moves `e1` up
  have hup : (fun _ => e1) ≤ (famSystem hκ hl γ).sendMap (fun _ => e1) := by
    intro u; cases u
    rw [fam_sendMap hκ hl he10]
    have hg := fam_gap hκ hl (γ := γ) (hm0.trans he1m)
    have hp := fam_gap_factor_pos hκ hl (hm0.trans he1m)
    rw [quad_factor hκ hl hD] at hg
    have hQ : 0 ≤ -e1 * (κ * (e1 - em) * (e1 - eu)) := by
      have : κ * (e1 - em) * (e1 - eu) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hκ.le (by linarith)) (by linarith)
      nlinarith
    by_contra hlt; push Not at hlt
    have : (answer γ (plainRest κ e1 lam * e1) - e1) *
        ((κ * e1 + lam) * (plainRest κ e1 lam * e1 + 1)) < 0 :=
      mul_neg_of_neg_of_pos (by linarith) hp
    linarith
  obtain ⟨-, Lim, ht, hfix, hle, -⟩ := run_up H B hh hc (fun _ => answer_continuous γ) hwb
    (restState_le_step H B (fun _ => he10) hup)
  have hLim : Lim = zUp hκ hl γ := by
    rcases fam_step_fixed hκ hl hγ hD hh hc hfix with h0 | h1' | h2'
    · exfalso; have := hle (Sum.inl ()); rw [h0] at this
      exact absurd this (not_le.2 (hm0.trans he1m))
    · exfalso; have := hle (Sum.inl ()); rw [h1', (zMid_coords hκ hl hγ hD).1] at this
      change e1 ≤ em at this
      linarith
    · exact h2'
  rw [hLim] at ht
  exact tendsto_squeeze ht (fam_run_top hκ hl hγ hD B hh hc) (fun n => run_mono H B hwb hz hwz n)
    (fun n => (run_between H B hz n).2)

include hγ hD in
/-- **Statement 7(e): the lower quarter.** A run starting in the box strictly below the middle
state in both coordinates converges to silence. -/
theorem fam_lower_quarter (B : StepBound (famSystem hκ hl γ) (fun _ => γ) h c Lf) (hh : h ≠ 0)
    (hc : ∀ x, c x ≠ 0) {z0 : Unit ⊕ Unit → ℝ} (hz : InBox (famSystem hκ hl γ) (fun _ => γ) z0)
    (h1 : z0 (Sum.inl ()) < eMid κ lam γ) (h2 : z0 (Sum.inr ()) < plainRest κ (eMid κ lam γ) lam) :
    Tendsto (run (famSystem hκ hl γ) h c z0) atTop (𝓝 0) := by
  have H := famHyp hκ hl (gamma_pos hκ hl hγ hD)
  obtain ⟨hm0, hmu⟩ := fold_facts hκ hl hγ hD
  set em := eMid κ lam γ
  set eu := eUp κ lam γ
  set σm := plainRest κ em lam
  set δ := (σm - z0 (Sum.inr ())) * lam / κ
  have hδ : 0 < δ := div_pos (mul_pos (by linarith) hl) hκ
  have hz0 : 0 ≤ z0 (Sum.inl ()) := hz.1 (Sum.inl ())
  set e1 := max (z0 (Sum.inl ())) (em - δ)
  have he1m : e1 < em := max_lt h1 (by linarith)
  have he1z : z0 (Sum.inl ()) ≤ e1 := le_max_left _ _
  have he1d : em - δ ≤ e1 := le_max_right _ _
  have he10 : 0 ≤ e1 := hz0.trans he1z
  set w := restState (famSystem hκ hl γ) (fun _ => e1)
  have hwr : w (Sum.inr ()) = plainRest κ e1 lam := restState_inr_fam hκ hl he10
  have hlip := (famPatch hκ hl).restStore_lip clamp01_monotone em e1
  rw [famPatch_restStore hκ hl he10, famPatch_restStore hκ hl hm0.le,
    abs_of_nonneg (by linarith : 0 ≤ em - e1)] at hlip
  have hσ1 : z0 (Sum.inr ()) ≤ plainRest κ e1 lam := by
    have hk : (famPatch hκ hl).k / (famPatch hκ hl).lam * δ = σm - z0 (Sum.inr ()) := by
      show κ / lam * ((σm - z0 (Sum.inr ())) * lam / κ) = _
      field_simp
    have := mul_le_mul_of_nonneg_left (by linarith : em - e1 ≤ δ)
      (div_nonneg (famPatch hκ hl).hk (famPatch hκ hl).hl.le)
    have := (le_abs_self _).trans hlip
    linarith
  have hzw : z0 ≤ w := le_iff2.2 ⟨he1z, hwr ▸ hσ1⟩
  have hfm : (famSystem hκ hl γ).sendMap (fun _ => em) = fun _ => em :=
    (fam_fixed_iff hκ hl hγ hD _).2 (Or.inr (Or.inl rfl))
  have hemG : em ≤ γ := (System.fixed_in_box H hfm).2 ()
  have hwb : InBox (famSystem hκ hl γ) (fun _ => γ) w :=
    restState_inBox H (fun _ => he10) (fun _ => (he1m.le).trans hemG)
  have hdown : (famSystem hκ hl γ).sendMap (fun _ => e1) ≤ (fun _ => e1) := by
    intro u; cases u
    rw [fam_sendMap hκ hl he10]
    rcases he10.lt_or_eq with hpos | h0
    · have hg := fam_gap hκ hl (γ := γ) hpos
      have hp := fam_gap_factor_pos hκ hl hpos
      rw [quad_factor hκ hl hD] at hg
      have hQ : -e1 * (κ * (e1 - em) * (e1 - eu)) ≤ 0 := by
        have : 0 ≤ κ * (e1 - em) * (e1 - eu) :=
          mul_nonneg_of_nonpos_of_nonpos (mul_nonpos_of_nonneg_of_nonpos hκ.le (by linarith))
            (by linarith)
        nlinarith
      by_contra hlt; push Not at hlt
      have : 0 < (answer γ (plainRest κ e1 lam * e1) - e1) *
          ((κ * e1 + lam) * (plainRest κ e1 lam * e1 + 1)) :=
        mul_pos (by linarith) hp
      linarith
    · rw [← h0]; simp [answer_of_nonpos]
  obtain ⟨-, Lim, ht, hfix, hle, -⟩ := run_down H B hh hc (fun _ => answer_continuous γ) hwb
    (step_le_restState H B (fun _ => he10) hdown)
  have hLim : Lim = 0 := by
    rcases fam_step_fixed hκ hl hγ hD hh hc hfix with h0 | h1' | h2'
    · exact h0
    · exfalso; have := hle (Sum.inl ()); rw [h1', (zMid_coords hκ hl hγ hD).1] at this
      change em ≤ e1 at this
      linarith
    · exfalso; have := hle (Sum.inl ()); rw [h2', (zUp_coords hκ hl hγ hD).1] at this
      change eu ≤ e1 at this
      linarith
  rw [hLim] at ht
  exact tendsto_squeeze (fam_run_bottom hκ hl hγ hD B hh hc) ht
    (fun n => (run_between H B hz n).1) (fun n => run_mono H B hz hwb hzw n)

theorem fam_storeRate_rest {e : ℝ} (he : 0 ≤ e) :
    storeRate κ e lam clamp01 (plainRest κ e lam) = 0 := by
  obtain ⟨h0, h1⟩ := plainRest_mem' hκ hl he
  have : storeRate κ e lam clamp01 (plainRest κ e lam) = plainRate κ e lam (plainRest κ e lam) := by
    unfold storeRate plainRate; rw [clamp01_of_mem h0 h1]
  rw [this, plain_rest_iff (by positivity)]

theorem plainRest_mono {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) : plainRest κ a lam ≤ plainRest κ b lam := by
  have := (famPatch hκ hl).restStore_mono clamp01_monotone hab
  rwa [famPatch_restStore hκ hl ha, famPatch_restStore hκ hl (ha.trans hab)] at this

theorem clamp01_eq_one {s : ℝ} (hs : 1 ≤ s) : clamp01 s = 1 := by
  unfold clamp01; rw [min_eq_right hs]; norm_num

include hγ hD in
/-- The one-place map fixes the middle sending (its gap vanishes there). -/
theorem answer_mid : answer γ (plainRest κ (eMid κ lam γ) lam * eMid κ lam γ) = eMid κ lam γ := by
  obtain ⟨hm0, -⟩ := fold_facts hκ hl hγ hD
  have hg := fam_gap hκ hl (γ := γ) hm0
  rw [quad_factor hκ hl hD, sub_self, mul_zero, zero_mul, mul_zero] at hg
  have hp := fam_gap_factor_pos hκ hl hm0
  have := (mul_eq_zero.1 hg).resolve_right hp.ne'
  linarith

include hγ hD in
/-- **The states above the middle that a step moves down** are the middle state itself and
states at or above the upper state (step and rate positive). No other start above the middle is
moved down. -/
theorem fam_down_set (hh : 0 < h) (hc : 0 < c ()) {z : Unit ⊕ Unit → ℝ}
    (hm : zMid hκ hl γ ≤ z)
    (hd : step (famSystem hκ hl γ) h c z ≤ z) : z = zMid hκ hl γ ∨ zUp hκ hl γ ≤ z := by
  have hγ0 := gamma_pos hκ hl hγ hD
  obtain ⟨hm0, hmu⟩ := fold_facts hκ hl hγ hD
  obtain ⟨zm1, zm2⟩ := zMid_coords hκ hl hγ hD
  obtain ⟨zu1, zu2⟩ := zUp_coords hκ hl hγ hD
  have hem : eMid κ lam γ ≤ z (Sum.inl ()) := by have := hm (Sum.inl ()); rwa [zm1] at this
  have hσm : plainRest κ (eMid κ lam γ) lam ≤ z (Sum.inr ()) := by
    have := hm (Sum.inr ()); rwa [zm2] at this
  set e := z (Sum.inl ())
  set σ := z (Sum.inr ())
  have he0 : 0 < e := lt_of_lt_of_le hm0 hem
  have hsr : storeRate κ e lam clamp01 σ ≤ 0 := by
    have hs := hd (Sum.inr ()); rw [fam_step_inr] at hs
    by_contra hpos; push Not at hpos; have := mul_pos hh hpos; linarith
  have hρσ : plainRest κ e lam ≤ σ := by
    by_contra hlt; push Not at hlt
    have := storeRate_strictAnti clamp01_monotone (mul_nonneg hκ.le he0.le) hl hlt
    rw [fam_storeRate_rest hκ hl he0.le] at this; linarith
  have hpl : answer γ (clamp01 σ * e) ≤ e := by
    have hp := hd (Sum.inl ()); rw [fam_step_inl] at hp
    by_contra hlt; push Not at hlt
    have := mul_pos hh (mul_pos hc (sub_pos.2 hlt)); linarith
  obtain ⟨hρ0, hρ1⟩ := plainRest_mem' hκ hl he0.le
  have hcl : plainRest κ e lam ≤ clamp01 σ := by
    have := clamp01_monotone hρσ; rwa [clamp01_of_mem hρ0 hρ1] at this
  have hF : answer γ (plainRest κ e lam * e) ≤ e :=
    (answer_mono hγ0.le (mul_le_mul_of_nonneg_right hcl he0.le)).trans hpl
  have hg := fam_gap hκ hl (γ := γ) he0
  have hp := fam_gap_factor_pos hκ hl he0
  rw [quad_factor hκ hl hD] at hg
  have hQ : 0 ≤ κ * (e - eMid κ lam γ) * (e - eUp κ lam γ) := by
    by_contra hneg; push Not at hneg
    have h1 : 0 < -e * (κ * (e - eMid κ lam γ) * (e - eUp κ lam γ)) := by nlinarith
    have h2 : (answer γ (plainRest κ e lam * e) - e) *
        ((κ * e + lam) * (plainRest κ e lam * e + 1)) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (by linarith) hp.le
    linarith
  rcases hem.lt_or_eq with hlt | heq
  · right
    have heu : eUp κ lam γ ≤ e := by
      by_contra hc'; push Not at hc'
      have : κ * (e - eMid κ lam γ) * (e - eUp κ lam γ) < 0 :=
        mul_neg_of_pos_of_neg (mul_pos hκ (by linarith)) (by linarith)
      linarith
    refine le_iff2.2 ⟨by rw [zu1]; exact heu, ?_⟩
    rw [zu2]
    exact (plainRest_mono hκ hl (hm0.trans hmu).le heu).trans hρσ
  · left
    have hmid := answer_mid hκ hl hγ hD
    rw [← heq] at hpl
    have hle : clamp01 σ * eMid κ lam γ ≤ plainRest κ (eMid κ lam γ) lam * eMid κ lam γ := by
      have := hpl.trans hmid.ge
      exact (answer_le_answer_iff hγ0 (mul_nonneg (le_max_left _ _) hm0.le)
        (mul_nonneg (plainRest_mem' hκ hl hm0.le).1 hm0.le)).1 this
    have hcm : clamp01 σ ≤ plainRest κ (eMid κ lam γ) lam := le_of_mul_le_mul_right hle hm0
    have hlt1 := plainRest_lt_one hκ hl (κ := κ) (lam := lam) hm0.le
    have hσ1 : σ < 1 := by
      by_contra h1; push Not at h1; rw [clamp01_eq_one hκ hl h1] at hcm; linarith
    have hσ0 : 0 ≤ σ := (plainRest_mem' hκ hl hm0.le).1.trans hσm
    rw [clamp01_of_mem hσ0 hσ1.le] at hcm
    refine eq_iff2.2 ⟨by rw [zm1]; exact heq.symm, by rw [zm2]; exact le_antisymm hcm hσm⟩

include hγ hD in
/-- **The states below the middle that a step moves up** are silence and the middle state: no
other start below the middle is moved up. -/
theorem fam_up_set (hh : 0 < h) (hc : 0 < c ()) {z : Unit ⊕ Unit → ℝ}
    (hz : InBox (famSystem hκ hl γ) (fun _ => γ) z) (hm : z ≤ zMid hκ hl γ)
    (hu : z ≤ step (famSystem hκ hl γ) h c z) : z = 0 ∨ z = zMid hκ hl γ := by
  have hγ0 := gamma_pos hκ hl hγ hD
  obtain ⟨hm0, hmu⟩ := fold_facts hκ hl hγ hD
  obtain ⟨zm1, zm2⟩ := zMid_coords hκ hl hγ hD
  have hem : z (Sum.inl ()) ≤ eMid κ lam γ := by have := hm (Sum.inl ()); rwa [zm1] at this
  have hσm : z (Sum.inr ()) ≤ plainRest κ (eMid κ lam γ) lam := by
    have := hm (Sum.inr ()); rwa [zm2] at this
  have he0 : 0 ≤ z (Sum.inl ()) := hz.1 (Sum.inl ())
  have hσ0 : 0 ≤ z (Sum.inr ()) := hz.1 (Sum.inr ())
  set e := z (Sum.inl ())
  set σ := z (Sum.inr ())
  have hsr : 0 ≤ storeRate κ e lam clamp01 σ := by
    have hs := hu (Sum.inr ()); rw [fam_step_inr] at hs
    by_contra hneg; push Not at hneg; have := mul_neg_of_pos_of_neg hh hneg; linarith
  have hσρ : σ ≤ plainRest κ e lam := by
    by_contra hlt; push Not at hlt
    have := storeRate_strictAnti clamp01_monotone (mul_nonneg hκ.le he0) hl hlt
    rw [fam_storeRate_rest hκ hl he0] at this; linarith
  have hpl : e ≤ answer γ (clamp01 σ * e) := by
    have hp := hu (Sum.inl ()); rw [fam_step_inl] at hp
    by_contra hlt; push Not at hlt
    have := mul_neg_of_pos_of_neg hh (mul_neg_of_pos_of_neg hc (sub_neg.2 hlt)); linarith
  have hlt1 := plainRest_lt_one hκ hl (κ := κ) (lam := lam) hm0.le
  have hσ1 : σ ≤ 1 := by linarith
  rcases he0.lt_or_eq with hpos | h0
  · right
    obtain ⟨hρ0, hρ1⟩ := plainRest_mem' hκ hl hpos.le
    have hcl : clamp01 σ ≤ plainRest κ e lam := by
      have := clamp01_monotone hσρ; rwa [clamp01_of_mem hρ0 hρ1] at this
    have hF : e ≤ answer γ (plainRest κ e lam * e) :=
      hpl.trans (answer_mono hγ0.le (mul_le_mul_of_nonneg_right hcl hpos.le))
    have hg := fam_gap hκ hl (γ := γ) hpos
    have hp := fam_gap_factor_pos hκ hl hpos
    rw [quad_factor hκ hl hD] at hg
    have hQ : κ * (e - eMid κ lam γ) * (e - eUp κ lam γ) ≤ 0 := by
      by_contra hneg; push Not at hneg
      have h1 : -e * (κ * (e - eMid κ lam γ) * (e - eUp κ lam γ)) < 0 := by nlinarith
      have h2 : 0 ≤ (answer γ (plainRest κ e lam * e) - e) *
          ((κ * e + lam) * (plainRest κ e lam * e + 1)) :=
        mul_nonneg (by linarith) hp.le
      linarith
    have heq : e = eMid κ lam γ := by
      by_contra hne
      have hlt : e < eMid κ lam γ := lt_of_le_of_ne hem hne
      have : 0 < κ * (e - eMid κ lam γ) * (e - eUp κ lam γ) :=
        mul_pos_of_neg_of_neg (mul_neg_of_pos_of_neg hκ (by linarith)) (by linarith)
      linarith
    have hmid := answer_mid hκ hl hγ hD
    rw [heq] at hpl
    have hle : plainRest κ (eMid κ lam γ) lam * eMid κ lam γ ≤ clamp01 σ * eMid κ lam γ := by
      have := hmid.le.trans hpl
      exact (answer_le_answer_iff hγ0 (mul_nonneg (plainRest_mem' hκ hl hm0.le).1 hm0.le)
        (mul_nonneg (le_max_left _ _) hm0.le)).1 this
    have hcm : plainRest κ (eMid κ lam γ) lam ≤ clamp01 σ := le_of_mul_le_mul_right hle hm0
    rw [clamp01_of_mem hσ0 hσ1] at hcm
    exact eq_iff2.2 ⟨by rw [zm1]; exact heq, by rw [zm2]; exact le_antisymm hσm hcm⟩
  · left
    have hρ : plainRest κ e lam = 0 := by rw [← h0]; simp [plainRest]
    have h3 : σ ≤ 0 := hρ ▸ hσρ
    exact eq_iff2.2 ⟨h0.symm, le_antisymm h3 hσ0⟩

include hγ hD in
/-- **Statement 7(f): no run reaches the middle state from a moved start other than the middle
state itself.** A run that starts in the box at a state the step moves down, or moves up, and
converges to the middle state started at the middle state (step and rate positive). -/
theorem fam_no_run_to_mid (B : StepBound (famSystem hκ hl γ) (fun _ => γ) h c Lf) (hh : 0 < h)
    (hc : 0 < c ()) {z0 : Unit ⊕ Unit → ℝ} (hz : InBox (famSystem hκ hl γ) (fun _ => γ) z0)
    (hmove : step (famSystem hκ hl γ) h c z0 ≤ z0 ∨ z0 ≤ step (famSystem hκ hl γ) h c z0)
    (ht : Tendsto (run (famSystem hκ hl γ) h c z0) atTop (𝓝 (zMid hκ hl γ))) :
    z0 = zMid hκ hl γ := by
  have H := famHyp hκ hl (gamma_pos hκ hl hγ hD)
  have hh' : h ≠ 0 := hh.ne'
  have hc' : ∀ x, c x ≠ 0 := fun x => by cases x; exact hc.ne'
  obtain ⟨hm0, hmu⟩ := fold_facts hκ hl hγ hD
  obtain ⟨zm1, -⟩ := zMid_coords hκ hl hγ hD
  obtain ⟨zu1, -⟩ := zUp_coords hκ hl hγ hD
  rcases hmove with hd | hu
  · obtain ⟨-, Lim, ht', -, hle, hall⟩ :=
      run_down H B hh' hc' (fun _ => answer_continuous γ) hz hd
    have hL := tendsto_nhds_unique ht' ht
    rw [hL] at hle hall
    rcases fam_down_set hκ hl hγ hD hh hc hle hd with h1 | h2
    · exact h1
    · exfalso
      have := (hall _ (zUp_fixed hκ hl hγ hD hh' hc') h2) (Sum.inl ())
      rw [zu1, zm1] at this; linarith
  · obtain ⟨-, Lim, ht', -, hge, hall⟩ :=
      run_up H B hh' hc' (fun _ => answer_continuous γ) hz hu
    have hL := tendsto_nhds_unique ht' ht
    rw [hL] at hge hall
    rcases fam_up_set hκ hl hγ hD hh hc hz hge hu with h1 | h2
    · exfalso
      have h0fix : step (famSystem hκ hl γ) h c 0 = 0 := by
        have := restState_fixed H hh' hc' (e := 0)
          (funext fun _ => by simp [System.sendMap, System.returnAt_zero, famSystem,
            answer_of_nonpos])
        rwa [restState_zero] at this
      have := (hall 0 h0fix (h1 ▸ le_rfl)) (Sum.inl ())
      rw [zm1] at this
      exact absurd this (not_le.2 hm0)
    · exact h2

theorem clamp01_lip {a b : ℝ} (hab : a ≤ b) : clamp01 b - clamp01 a ≤ 1 * (b - a) := by
  simp only [clamp01, max_def, min_def, one_mul]
  split_ifs <;> linarith

/-- **The bound for the family, explicitly**: with share = store (Lipschitz constant `1`), most
arrival `γ`, it is `h c ≤ 1` and `h (λ + κ γ) ≤ 1`. -/
theorem fam_stepBound (hh0 : 0 ≤ h) (hc0 : 0 ≤ c ()) (h1 : h * c () ≤ 1)
    (h2 : h * (lam + κ * γ) ≤ 1) :
    StepBound (famSystem hκ hl γ) (fun _ => γ) h c (fun _ => 1) where
  h_nonneg := hh0
  c_nonneg x := by cases x; exact hc0
  L_nonneg _ := zero_le_one
  place_small x := by cases x; exact h1
  store_small s := by
    cases s
    show h * (lam + κ * 1 * (famSystem hκ hl γ).arrivals (fun _ => γ) ()) ≤ 1
    rw [fam_arrivals, mul_one]; exact h2
  lip _ _ _ _ hab _ := clamp01_lip hκ hl hab

end Family

/-! ## Exact small case: C-049's constants (`κ = 1`, `λ = 3/4`, `γ = 3`) -/

section C049

open ObeliskV1.CoupledMemory

/-- C-049's example as `famSystem` (the same laws as C-052's `memSystem`). -/
def c049W : System Unit Unit := famSystem one_pos (by norm_num : (0 : ℝ) < 3 / 4) 3

/-- **Exact case: the middle and upper sendings are `1/2` and `3/2`** (C-049's divide and lit
state), and the box's store top is `4`. -/
theorem c049_values :
    eMid 1 (3 / 4) 3 = 1 / 2 ∧ eUp 1 (3 / 4) 3 = 3 / 2 ∧ c049W.topStore (fun _ => 3) () = 4 := by
  have hq : foldQ 1 (3 / 4) 3 = 1 := by
    unfold foldQ; norm_num
  refine ⟨by unfold eMid; rw [hq]; norm_num, by unfold eUp; rw [hq]; norm_num, ?_⟩
  show 1 * c049W.arrivals (fun _ => 3) () / (3 / 4) = 4
  rw [show c049W.arrivals (fun _ => 3) () = 3 from fam_arrivals _ _ _]; norm_num

/-- **Exact case: the bound holds for `h = 1/4`, `c = 1`**: `h (λ + κ γ) = 15/16 ≤ 1`. -/
theorem c049_bound : StepBound c049W (fun _ => 3) (1 / 4) (fun _ => 1) (fun _ => 1) :=
  fam_stepBound one_pos (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- **Exact case: one step from the top of the box**, `(e, σ) = (3, 4) ↦ (45/16, 13/4)`: both
coordinates fall, as `step_top` says. -/
theorem c049_step_top :
    step c049W (1 / 4) (fun _ => 1) (top c049W (fun _ => 3)) (Sum.inl ()) = 45 / 16 ∧
      step c049W (1 / 4) (fun _ => 1) (top c049W (fun _ => 3)) (Sum.inr ()) = 13 / 4 := by
  have ht2 : top c049W (fun _ => 3) (Sum.inr ()) = 4 := c049_values.2.2
  have ht1 : top c049W (fun _ => 3) (Sum.inl ()) = 3 := rfl
  constructor
  · rw [show c049W = famSystem one_pos (by norm_num : (0 : ℝ) < 3 / 4) 3 from rfl, fam_step_inl]
    rw [show famSystem one_pos (by norm_num : (0 : ℝ) < 3 / 4) 3 = c049W from rfl, ht1, ht2,
      clamp01_eq_one one_pos (by norm_num : (0 : ℝ) < 3 / 4) (by norm_num : (1 : ℝ) ≤ 4),
      answer_of_pos (by norm_num)]
    norm_num
  · rw [show c049W = famSystem one_pos (by norm_num : (0 : ℝ) < 3 / 4) 3 from rfl, fam_step_inr]
    rw [show famSystem one_pos (by norm_num : (0 : ℝ) < 3 / 4) 3 = c049W from rfl, ht1, ht2,
      storeRate, clamp01_eq_one one_pos (by norm_num : (0 : ℝ) < 3 / 4) (by norm_num : (1 : ℝ) ≤ 4)]
    norm_num

/-- **Statement 2, failure above the bound (store coordinate).** With `h = 1` and `c = 1` the
place condition `h c ≤ 1` and the loss condition `h λ = 3/4 ≤ 1` hold, but `h (λ + κ L A) = 15/4`
exceeds `1`; the states `(1, 0) ≤ (1, 1/2)` of the box are sent to `(·, 1)` and `(·, 5/8)`:
order is lost. So the term `κ L A` in the bound cannot be dropped. -/
theorem c049_order_fails_store :
    InBox c049W (fun _ => 3) (pack (fun _ => 1) (fun _ => 0)) ∧
      InBox c049W (fun _ => 3) (pack (fun _ => 1) (fun _ => 1 / 2)) ∧
      pack (fun _ : Unit => (1 : ℝ)) (fun _ : Unit => (0 : ℝ)) ≤
        pack (fun _ => 1) (fun _ => 1 / 2) ∧
      ¬ step c049W 1 (fun _ => 1) (pack (fun _ => 1) (fun _ => 0)) ≤
        step c049W 1 (fun _ => 1) (pack (fun _ => 1) (fun _ => 1 / 2)) := by
  have ht2 : top c049W (fun _ => 3) (Sum.inr ()) = 4 := c049_values.2.2
  have ht1 : top c049W (fun _ => 3) (Sum.inl ()) = 3 := rfl
  refine ⟨⟨le_iff2.2 ⟨by norm_num [pack], by norm_num [pack]⟩,
      le_iff2.2 ⟨by rw [ht1]; norm_num [pack], by rw [ht2]; norm_num [pack]⟩⟩,
    ⟨le_iff2.2 ⟨by norm_num [pack], by norm_num [pack]⟩,
      le_iff2.2 ⟨by rw [ht1]; norm_num [pack], by rw [ht2]; norm_num [pack]⟩⟩,
    le_iff2.2 ⟨by norm_num [pack], by norm_num [pack]⟩, ?_⟩
  intro hle
  have := hle (Sum.inr ())
  rw [show c049W = famSystem one_pos (by norm_num : (0 : ℝ) < 3 / 4) 3 from rfl, fam_step_inr,
    fam_step_inr] at this
  simp only [pack, Sum.elim_inl, Sum.elim_inr, storeRate] at this
  rw [clamp01_of_mem le_rfl zero_le_one, clamp01_of_mem (by norm_num) (by norm_num)] at this
  norm_num at this

/-- **Statement 2, failure above the bound (place coordinate).** With `h = 2`, `c = 1`
(`h c = 2 > 1`), the states `0 ≤ (1, 0)` are sent to sendings `0` and `-1`. -/
theorem c049_order_fails_place :
    ¬ step c049W 2 (fun _ => 1) 0 ≤ step c049W 2 (fun _ => 1) (pack (fun _ => 1) (fun _ => 0)) := by
  intro hle
  have := hle (Sum.inl ())
  rw [show c049W = famSystem one_pos (by norm_num : (0 : ℝ) < 3 / 4) 3 from rfl, fam_step_inl,
    fam_step_inl] at this
  simp only [pack, Sum.elim_inl, Sum.elim_inr, Pi.zero_apply, mul_zero] at this
  rw [clamp01_of_mem (le_refl (0 : ℝ)) zero_le_one] at this
  norm_num [answer_of_nonpos] at this

end C049

/-! ## 8. Directions: a run of the whole is, direction by direction, a run of each direction -/

section Directions

variable {D : Type*} [DecidableEq D] (dX : X → D) (dS : S → D)

/-- The part of a state of the whole that belongs to direction `δ`. -/
def restrictState (δ : D) (z : X ⊕ S → ℝ) : {x // dX x = δ} ⊕ {s // dS s = δ} → ℝ :=
  Sum.elim (fun x => z (Sum.inl x.1)) (fun s => z (Sum.inr s.1))

variable {dX dS}

theorem arrivals_sub (hdir : System.RespectsDirections dX dS W) {δ : D} (e : X → ℝ)
    (s : {s // dS s = δ}) :
    W.arrivals e s.1 = (System.sub dX dS W δ).arrivals (fun y => e y.1) s := by
  unfold System.arrivals
  rw [sum_eq_sum_subtype (fun y => dX y = δ)]
  · rfl
  · intro y hy
    rw [hdir.1 y s.1 (fun h' => hy (h'.trans s.2)), zero_mul]

theorem retState_sub (hdir : System.RespectsDirections dX dS W) {δ : D} (e : X → ℝ)
    (σ : S → ℝ) (x : {x // dX x = δ}) :
    W.retState e σ x.1 =
      (System.sub dX dS W δ).retState (fun y => e y.1) (fun s => σ s.1) x := by
  unfold System.retState
  rw [sum_eq_sum_subtype (fun s => dS s = δ)]
  · refine Finset.sum_congr rfl fun s _ => ?_
    rw [arrivals_sub hdir e s]
    rfl
  · intro s hs
    rw [hdir.2 s x.1 (fun h' => hs (h'.trans x.2)), zero_mul]

/-- **Statement 8, one step.** If the tables respect directions, the step of the whole, read in
direction `δ`, is the step of direction `δ`'s own system (C-052's `sub`) on the part of the state
in that direction. -/
theorem step_sub (hdir : System.RespectsDirections dX dS W) (δ : D) (h : ℝ) (c : X → ℝ)
    (z : X ⊕ S → ℝ) :
    restrictState dX dS δ (step W h c z) =
      step (System.sub dX dS W δ) h (fun x => c x.1) (restrictState dX dS δ z) := by
  funext i
  cases i with
  | inl x =>
    simp only [restrictState, step, Sum.elim_inl, System.placeRateW]
    rw [retState_sub hdir (sendOf z) (storeOf z) x]
    rfl
  | inr s =>
    simp only [restrictState, step, Sum.elim_inr, System.storeRateW]
    rw [arrivals_sub hdir (sendOf z) s]
    rfl

/-- **Statement 8, runs.** If the tables respect directions, a run of the whole is, direction by
direction, the run of each direction's own system from the part of the start in that direction. -/
theorem run_sub (hdir : System.RespectsDirections dX dS W) (δ : D) (h : ℝ) (c : X → ℝ)
    (z0 : X ⊕ S → ℝ) (n : ℕ) :
    restrictState dX dS δ (run W h c z0 n) =
      run (System.sub dX dS W δ) h (fun x => c x.1) (restrictState dX dS δ z0) n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [run_succ, run_succ, step_sub hdir, ih]

end Directions

end

end ObeliskV1.WholeSystemRuns
