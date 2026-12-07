import Mathlib
import ObeliskV6.Analysis.V1.WholeSystemRuns

/-! **Carried into v6** from obelisk v1 (GitHub `obelisk-theory`), `theory/proofs/lean/Obelisk/WholeSystemFlow.lean` at main `3a067ad6` (contained in obelisk-theory main `6eb1683`); Lean 4.34. Namespace `Obelisk` is renamed `ObeliskV1`; imports point here. Proofs unchanged except local fixes for Lean 4.36 and the Physlib Mathlib. Quotations of the owner inside comments are replaced by a marker; the words stay in the source repository. v1 has its own geometry; nothing here is stated on the primitives of `Obelisk/Primitives.lean`. Record labels (W-, TC-, R-, S-) are v1's. -/


/-!
# Runs of the whole system in continuous time (ADDED candidate encoding, adopts nothing)

Agent-written (Claude Code subagent alpha-trion for the session `e13cf057`, 2026-11-12),
**tracker #176**. Brief and results: `records/runs/20261112-continuous-time/brief.md`,
`records/runs/20261112-continuous-time/RESULTS.md`. In the build root since 2026-11-13 (imported by
`Obelisk.lean` as a module the trunk uses, tracker #211; outside it before): `lake build` builds it,
as does `lake build ObeliskV1.WholeSystemFlow`; axioms in
`check/WholeSystemFlowAxioms.lean`. It brings in `Obelisk.WholeSystemRuns` (C-056), and through it
`Obelisk.WholeSystem` (C-052) and `Obelisk.CoupledMemory` (C-049), and changes none of them.

## Standing of everything here

Every definition is an **ADDED candidate encoding and adopts nothing**. The rates are C-052's
joined rates (`storeRateW`, the store law of C-045, and `placeRateW`, the places' relaxation law
of C-049, the research session's addition); none is approved by Will, and the relaxation law is
an encoding choice, not a law of the theory. A solution ("flow") is a function of time with, at
every `t ≥ 0`, a derivative equal to those rates, in the form of `CoupledMemory.IsRun`. Existence
of solutions is **not** proved: every statement is about the solutions it is given, and the
statements that need a solution from some other start say so in a hypothesis. Every theorem is a
research consequence with proof status only. No definition is motivated by Canonicle or any other
application. Nothing here is read as, or measures, activation; no meaning is proposed for any held
item; no law is chosen.

## Before and after, in plain words

Before (C-056): in discrete steps, a small enough step keeps order between two states, and from
there the runs from silence and from the top go to the quietest and the loudest resting state.
After: the same holds for the relaxation law itself, in continuous time, with no step size. Two
copies of the cone started one at or below the other at every place and every store stay so for
ever, provided each place's answer and each patch's share cannot rise faster than a fixed slope
on the box (a Lipschitz bound). Without that bound the statement is false: a place whose answer
rises like a square root from zero can either stay silent or light up from the same start, and
then the lit copy overtakes the silent one (section 8). The box itself is kept with no bound at
all. A resting state is a floor and a ceiling; the copy started from silence only rises and
settles at the quietest resting state, the copy started from the top only falls and settles at
the loudest; every copy stays between them. For C-049's memory family, a start above the middle
state in both sending and store goes to the upper state, one below in both to silence.
-/

namespace ObeliskV1.WholeSystemFlow

open Finset Filter Topology Set Real
open ObeliskV1.InteriorStore ObeliskV1.WholeSystem ObeliskV1.WholeSystemRuns

set_option linter.unusedSectionVars false

noncomputable section

/-! ## 0. Tools (mathematics only) -/

/-- **A one-sided barrier**: a function with a derivative on `[0, ∞)` that never falls faster than
`a` times itself, and starts at or above `0`, stays at or above `0` (Grönwall). -/
theorem nonneg_of_deriv_ge {f f' : ℝ → ℝ} {a : ℝ}
    (hf : ∀ t, 0 ≤ t → HasDerivAt f (f' t) t) (hb : ∀ t, 0 ≤ t → -a * f t ≤ f' t)
    (h0 : 0 ≤ f 0) : ∀ t, 0 ≤ t → 0 ≤ f t := by
  intro T hT
  have := le_gronwallBound_of_liminf_deriv_right_le (f := fun t => -f t) (f' := fun t => -f' t)
    (δ := 0) (K := -a) (ε := 0) (a := 0) (b := T)
    (fun t ht => (hf t ht.1).continuousAt.continuousWithinAt.neg)
    (fun t ht r hr => ((hf t ht.1).neg.hasDerivWithinAt).liminf_right_slope_le hr)
    (by simpa using h0) (fun t ht => by
      have := hb t ht.1; have e : -a * -f t = a * f t := by ring
      linarith) T ⟨hT, le_rfl⟩
  rw [gronwallBound_ε0_δ0] at this
  linarith

/-- **The comparison theorem for cooperative fields** (Kamke–Müller, for one-sided solutions).
On a set `B` of states closed under taking the smaller value at every coordinate, let the field
`F` be cooperative (raising other coordinates never lowers a coordinate's rate: `hK`) and let its
rise from a lower to a higher state be bounded by a non-negative matrix `C` (`hL`, a one-sided
Lipschitz bound). If `u` rises at least as fast as `F` says (a super-solution) and `v` at most as
fast (a sub-solution), both stay in `B`, and `v` starts at or below `u` at every coordinate, then
`v` stays at or below `u` at every later time. -/
theorem compare_fields {ι : Type*} [Fintype ι] {F : (ι → ℝ) → ι → ℝ} {B : Set (ι → ℝ)}
    (hB : ∀ z ∈ B, ∀ z' ∈ B, z ⊓ z' ∈ B)
    (hK : ∀ z ∈ B, ∀ z' ∈ B, z ≤ z' → ∀ i, z i = z' i → F z i ≤ F z' i)
    (C : ι → ι → ℝ) (hC : ∀ i j, 0 ≤ C i j)
    (hL : ∀ z ∈ B, ∀ z' ∈ B, z ≤ z' → ∀ i, F z' i - F z i ≤ ∑ j, C i j * (z' j - z j))
    {u v u' v' : ℝ → ι → ℝ}
    (hu : ∀ t, 0 ≤ t → ∀ i, HasDerivAt (fun s => u s i) (u' t i) t)
    (hv : ∀ t, 0 ≤ t → ∀ i, HasDerivAt (fun s => v s i) (v' t i) t)
    (hsup : ∀ t, 0 ≤ t → ∀ i, F (u t) i ≤ u' t i)
    (hsub : ∀ t, 0 ≤ t → ∀ i, v' t i ≤ F (v t) i)
    (huB : ∀ t, 0 ≤ t → u t ∈ B) (hvB : ∀ t, 0 ≤ t → v t ∈ B)
    (h0 : v 0 ≤ u 0) : ∀ t, 0 ≤ t → v t ≤ u t := by
  intro T hT
  set n : ℝ → ι → ℝ := fun t i => min (u t i - v t i) 0 with hn
  set φ : ℝ → ℝ := fun t => ∑ i, n t i ^ 2 with hφ
  set K : ℝ := 2 * ∑ i, ∑ j, C i j with hK'
  have hφd : ∀ t, 0 ≤ t → HasDerivAt φ (∑ i, 2 * n t i * (u' t i - v' t i)) t := by
    intro t ht
    exact HasDerivAt.fun_sum (u := Finset.univ) (A := fun i s => min (u s i - v s i) 0 ^ 2)
      (A' := fun i => 2 * min (u t i - v t i) 0 * (u' t i - v' t i)) (x := t)
      (fun i _ => by
        have h1 := ObeliskV1.CoupledMemory.hasDerivAt_minSq (u t i - v t i)
        have h2 := (hu t ht i).fun_sub (hv t ht i)
        exact h1.comp t h2)
  have hpt : ∀ t, 0 ≤ t → ∀ i,
      2 * n t i * (u' t i - v' t i) ≤ ∑ j, C i j * (n t i ^ 2 + n t j ^ 2) := by
    intro t ht i
    have hni : n t i ≤ 0 := min_le_right _ _
    have hRHS : 0 ≤ ∑ j, C i j * (n t i ^ 2 + n t j ^ 2) :=
      sum_nonneg fun j _ => mul_nonneg (hC i j) (by positivity)
    have hd : F (u t) i - F (v t) i ≤ u' t i - v' t i := by
      linarith [hsup t ht i, hsub t ht i]
    rcases le_or_gt 0 (u t i - v t i) with hge | hlt
    · have : n t i = 0 := min_eq_right hge
      rw [this] at hRHS ⊢; simp only [mul_zero, zero_mul]; exact hRHS
    · set m := u t ⊓ v t with hm
      have hmB : m ∈ B := hB _ (huB t ht) _ (hvB t ht)
      have hmu : m ≤ u t := inf_le_left
      have hmv : m ≤ v t := inf_le_right
      have hmi : m i = u t i := by
        show min (u t i) (v t i) = u t i
        exact min_eq_left (by linarith)
      have k1 := hK m hmB (u t) (huB t ht) hmu i hmi
      have k2 := hL m hmB (v t) (hvB t ht) hmv i
      have hvm : ∀ j, v t j - m j = -n t j := fun j => by
        show v t j - min (u t j) (v t j) = -min (u t j - v t j) 0
        rcases le_total (u t j) (v t j) with h | h
        · rw [min_eq_left h, min_eq_left (by linarith)]; ring
        · rw [min_eq_right h, min_eq_right (by linarith)]; ring
      have k3 : ∑ j, C i j * n t j ≤ u' t i - v' t i := by
        have : ∑ j, C i j * (v t j - m j) = -∑ j, C i j * n t j := by
          simp only [hvm, mul_neg, sum_neg_distrib]
        linarith
      calc 2 * n t i * (u' t i - v' t i) ≤ 2 * n t i * ∑ j, C i j * n t j :=
            mul_le_mul_of_nonpos_left k3 (by linarith)
        _ = ∑ j, C i j * (2 * n t i * n t j) := by
            rw [mul_sum]; exact sum_congr rfl fun j _ => by ring
        _ ≤ _ := sum_le_sum fun j _ => mul_le_mul_of_nonneg_left
            (by nlinarith [sq_nonneg (n t i - n t j)]) (hC i j)
  have hbound : ∀ t, 0 ≤ t → ∑ i, 2 * n t i * (u' t i - v' t i) ≤ K * φ t + 0 := by
    intro t ht
    have hsq : ∀ i, n t i ^ 2 ≤ φ t := fun i =>
      single_le_sum (f := fun i => n t i ^ 2) (fun j _ => sq_nonneg _) (mem_univ i)
    calc _ ≤ ∑ i, ∑ j, C i j * (n t i ^ 2 + n t j ^ 2) := sum_le_sum fun i _ => hpt t ht i
      _ ≤ ∑ i, ∑ j, C i j * (2 * φ t) := sum_le_sum fun i _ => sum_le_sum fun j _ =>
          mul_le_mul_of_nonneg_left (by linarith [hsq i, hsq j]) (hC i j)
      _ = K * φ t + 0 := by
          simp only [hK', ← sum_mul]; ring
  have hφ0 : φ 0 = 0 := by
    simp only [hφ, hn]
    refine sum_eq_zero fun i _ => ?_
    rw [min_eq_right (by linarith [h0 i])]; ring
  have hg := le_gronwallBound_of_liminf_deriv_right_le (f := φ)
    (f' := fun t => ∑ i, 2 * n t i * (u' t i - v' t i)) (δ := 0) (K := K) (ε := 0) (a := 0)
    (b := T) (fun t ht => (hφd t ht.1).continuousAt.continuousWithinAt)
    (fun t ht r hr => (hφd t ht.1).hasDerivWithinAt.liminf_right_slope_le hr)
    hφ0.le (fun t ht => hbound t ht.1) T ⟨hT, le_rfl⟩
  rw [gronwallBound_ε0_δ0] at hg
  intro i
  have hsq : n T i ^ 2 ≤ φ T :=
    single_le_sum (f := fun i => n T i ^ 2) (fun j _ => sq_nonneg _) (mem_univ i)
  have hz : n T i = 0 := by
    have : n T i ^ 2 = 0 := le_antisymm (by linarith) (sq_nonneg _)
    exact pow_eq_zero_iff (n := 2) (by norm_num) |>.1 this
  have : min (u T i - v T i) 0 = 0 := hz
  have := min_eq_right_iff.1 this
  linarith

/-! ## 1. The field of the whole system and its solutions -/

variable {X S : Type*} [Fintype X] [Fintype S]

/-- ADDED candidate encoding, adopts nothing. **The rates of the whole** at a state `z`: each
place's sending relaxes toward its answer at rate `c x` (`placeRateW`, C-049's law), each store
fills and drains by its law (`storeRateW`, C-045's law). These are the same rates as C-056's
`step`, which moves `z` by `h` times them. -/
def field (W : System X S) (c : X → ℝ) (z : X ⊕ S → ℝ) : X ⊕ S → ℝ :=
  Sum.elim (fun x => W.placeRateW c (sendOf z) (storeOf z) x)
    (fun s => W.storeRateW (sendOf z) (storeOf z) s)

/-- ADDED candidate encoding, adopts nothing. **A solution of the whole in continuous time** (a
flow): at every time `t ≥ 0` every coordinate has a derivative equal to its rate, in the form of
`CoupledMemory.IsRun`. Existence is not proved. -/
def IsFlow (W : System X S) (c : X → ℝ) (z : ℝ → X ⊕ S → ℝ) : Prop :=
  ∀ t, 0 ≤ t → ∀ i, HasDerivAt (fun s => z s i) (field W c (z t) i) t

variable {W : System X S} {G : X → ℝ} {c : X → ℝ}

theorem field_inl (z : X ⊕ S → ℝ) (x : X) :
    field W c z (Sum.inl x) = W.placeRateW c (sendOf z) (storeOf z) x := rfl

theorem field_inr (z : X ⊕ S → ℝ) (s : S) :
    field W c z (Sum.inr s) = W.storeRateW (sendOf z) (storeOf z) s := rfl

/-- The step of C-056 is the state plus `h` times the field. -/
theorem step_eq_add_field (h : ℝ) (z : X ⊕ S → ℝ) (i : X ⊕ S) :
    step W h c z i = z i + h * field W c z i := by
  cases i <;> rfl

theorem field_continuous (hgc : ∀ x, Continuous (W.g x)) : Continuous (field W c) := by
  have : field W c = fun z i => step W 1 c z i - z i := by
    funext z i; rw [step_eq_add_field]; ring
  rw [this]
  exact continuous_pi fun i => ((continuous_apply i).comp (step_continuous (h := 1) hgc)).sub
    (continuous_apply i)

/-- **The field vanishes exactly at the resting states of C-052.** -/
theorem field_eq_zero_iff (z : X ⊕ S → ℝ) :
    field W c z = 0 ↔ W.AtRest c (sendOf z) (storeOf z) := by
  constructor
  · intro h
    exact ⟨fun s => congrFun h (Sum.inr s), fun x => congrFun h (Sum.inl x)⟩
  · rintro ⟨hs, hp⟩
    funext i
    cases i with
    | inl x => exact hp x
    | inr s => exact hs s

theorem atRest_iff_step_fixed (z : X ⊕ S → ℝ) :
    W.AtRest c (sendOf z) (storeOf z) ↔ step W 1 c z = z :=
  (step_fixed_iff one_ne_zero c z).symm

/-- A resting state (with non-zero rates) lies in the box. -/
theorem rest_inBox (H : W.Hyp G) (hc : ∀ x, c x ≠ 0) {y : X ⊕ S → ℝ}
    (hy : W.AtRest c (sendOf y) (storeOf y)) : InBox W G y :=
  fixed_inBox H one_ne_zero hc ((atRest_iff_step_fixed y).1 hy)

/-- A solution shifted in time by `s ≥ 0` is a solution. -/
theorem IsFlow.shift {z : ℝ → X ⊕ S → ℝ} (hz : IsFlow W c z) {s : ℝ} (hs : 0 ≤ s) :
    IsFlow W c (fun t => z (t + s)) :=
  fun t ht i => (hz (t + s) (by linarith) i).comp_add_const t s

/-! ## 2. Statement 1: the box is kept (no Lipschitz bound needed) -/

/-- **Statement 1.** Under the standing hypotheses of C-052 and rates `c ≥ 0`, a solution that
starts in the box (sendings between `0` and `G`, stores between `0` and `k A / λ`) stays in it at
every later time. Only the bounds `0 ≤ g ≤ G`, the share between `0` and `1` and non-negative
tables are used; no Lipschitz bound, no uniqueness. -/
theorem flow_inBox (H : W.Hyp G) (hc : ∀ x, 0 ≤ c x) {z : ℝ → X ⊕ S → ℝ} (hz : IsFlow W c z)
    (h0 : InBox W G (z 0)) : ∀ t, 0 ≤ t → InBox W G (z t) := by
  -- the sendings, one place at a time
  have hlow : ∀ x, ∀ t, 0 ≤ t → 0 ≤ z t (Sum.inl x) := fun x =>
    nonneg_of_deriv_ge (a := c x) (fun t ht => hz t ht (Sum.inl x)) (fun t ht => by
      rw [field_inl]; unfold System.placeRateW
      have := mul_nonneg (hc x) (H.g_nonneg x (W.retState (sendOf (z t)) (storeOf (z t)) x +
        W.f x))
      show -c x * z t (Sum.inl x) ≤ _
      have e : sendOf (z t) x = z t (Sum.inl x) := rfl
      rw [e]; nlinarith) (h0.1 (Sum.inl x))
  have hup : ∀ x, ∀ t, 0 ≤ t → z t (Sum.inl x) ≤ G x := fun x t ht => by
    have := nonneg_of_deriv_ge (f := fun t => G x - z t (Sum.inl x)) (a := c x)
      (fun t ht => (hz t ht (Sum.inl x)).const_sub (G x)) (fun t ht => by
        rw [field_inl]; unfold System.placeRateW
        have := mul_le_mul_of_nonneg_left
          (H.g_le x (W.retState (sendOf (z t)) (storeOf (z t)) x + W.f x)) (hc x)
        have e : sendOf (z t) x = z t (Sum.inl x) := rfl
        rw [e]; nlinarith) (by have := h0.2 (Sum.inl x); exact sub_nonneg.2 this) t ht
    linarith
  have he0 : ∀ t, 0 ≤ t → 0 ≤ sendOf (z t) := fun t ht x => hlow x t ht
  have heG : ∀ t, 0 ≤ t → sendOf (z t) ≤ G := fun t ht x => hup x t ht
  -- the stores, one patch at a time
  have slow : ∀ s, ∀ t, 0 ≤ t → 0 ≤ z t (Sum.inr s) := fun s =>
    nonneg_of_deriv_ge (a := (W.P s).lam) (fun t ht => hz t ht (Sum.inr s)) (fun t ht => by
      rw [field_inr]; unfold System.storeRateW storeRate
      have hI := System.arrivals_nonneg H.K_nonneg (he0 t ht) s
      have hr1 : 0 ≤ 1 - (W.P s).r (storeOf (z t) s) := by
        linarith [((W.P s).h01 (storeOf (z t) s)).2]
      have := mul_nonneg (mul_nonneg (W.P s).hk hr1) hI
      have e : storeOf (z t) s = z t (Sum.inr s) := rfl
      rw [e] at this ⊢; linarith) (h0.1 (Sum.inr s))
  have sup : ∀ s, ∀ t, 0 ≤ t → z t (Sum.inr s) ≤ W.topStore G s := fun s t ht => by
    have := nonneg_of_deriv_ge (f := fun t => W.topStore G s - z t (Sum.inr s))
      (a := (W.P s).lam)
      (fun t ht => (hz t ht (Sum.inr s)).const_sub (W.topStore G s)) (fun t ht => by
        rw [field_inr]; unfold System.storeRateW storeRate
        have hI := System.arrivals_nonneg H.K_nonneg (he0 t ht) s
        have hIA := System.arrivals_mono H.K_nonneg (heG t ht) s
        have hr0 := ((W.P s).h01 (storeOf (z t) s)).1
        have hk := (W.P s).hk
        have h1 : (W.P s).k * (1 - (W.P s).r (storeOf (z t) s)) * W.arrivals (sendOf (z t)) s ≤
            (W.P s).k * W.arrivals G s := by
          have := mul_nonneg (mul_nonneg hk hr0) hI
          nlinarith [mul_le_mul_of_nonneg_left hIA hk]
        have hT : (W.P s).lam * W.topStore G s = (W.P s).k * W.arrivals G s := by
          unfold System.topStore; field_simp [(W.P s).hl.ne']
        have e : storeOf (z t) s = z t (Sum.inr s) := rfl
        rw [e] at h1 ⊢; nlinarith)
      (by have := h0.2 (Sum.inr s); exact sub_nonneg.2 this) t ht
    linarith
  intro t ht
  refine ⟨fun i => ?_, fun i => ?_⟩
  · cases i with
    | inl x => exact hlow x t ht
    | inr s => exact slow s t ht
  · cases i with
    | inl x => exact hup x t ht
    | inr s => exact sup s t ht

/-! ## 3. Statement 2: order is kept -/

/-- ADDED candidate encoding, adopts nothing. **The assumptions of the comparison theorem** (none
is a claim): rates `c ≥ 0`; each place's answer `g x` rises by at most `Lg x` times the rise of
what returns, on the range that the box allows (from the drive `f x` up to the drive plus what
returns at the top of the box); each patch's share rises by at most `Lr s` times the rise of its
store, on the box's range of stores (the same bound as `StepBound.lip`). -/
structure FlowLip (W : System X S) (G : X → ℝ) (c Lg : X → ℝ) (Lr : S → ℝ) : Prop where
  c_nonneg : ∀ x, 0 ≤ c x
  Lg_nonneg : ∀ x, 0 ≤ Lg x
  Lr_nonneg : ∀ s, 0 ≤ Lr s
  g_lip : ∀ x a b, W.f x ≤ a → a ≤ b → b ≤ W.f x + W.retState G (W.topStore G) x →
    W.g x b - W.g x a ≤ Lg x * (b - a)
  r_lip : ∀ s a b, 0 ≤ a → a ≤ b → b ≤ W.topStore G s →
    (W.P s).r b - (W.P s).r a ≤ Lr s * (b - a)

/-- The matrix bounding how fast each rate can rise with each coordinate (a tool). -/
def lipM (W : System X S) (G : X → ℝ) (c Lg : X → ℝ) (Lr : S → ℝ) :
    X ⊕ S → X ⊕ S → ℝ
  | Sum.inl x, Sum.inl y => c x * Lg x * ∑ s, W.R s x * W.K y s
  | Sum.inl x, Sum.inr s => c x * Lg x * (W.R s x * Lr s * W.arrivals G s)
  | Sum.inr s, Sum.inl y => (W.P s).k * W.K y s
  | Sum.inr _, Sum.inr _ => 0

variable {Lg : X → ℝ} {Lr : S → ℝ}

theorem lipM_nonneg (H : W.Hyp G) (L : FlowLip W G c Lg Lr) (i j : X ⊕ S) :
    0 ≤ lipM W G c Lg Lr i j := by
  have hA : ∀ s, 0 ≤ W.arrivals G s := System.arrivals_nonneg H.K_nonneg (System.bot_le_top H)
  rcases i with x | s <;> rcases j with y | s'
  · exact mul_nonneg (mul_nonneg (L.c_nonneg x) (L.Lg_nonneg x))
      (sum_nonneg fun s _ => mul_nonneg (H.R_nonneg s x) (H.K_nonneg y s))
  · exact mul_nonneg (mul_nonneg (L.c_nonneg x) (L.Lg_nonneg x))
      (mul_nonneg (mul_nonneg (H.R_nonneg s' x) (L.Lr_nonneg s')) (hA s'))
  · exact mul_nonneg (W.P s).hk (H.K_nonneg y s)
  · exact le_rfl

theorem inBox_inf {z z' : X ⊕ S → ℝ} (hz : InBox W G z) (hz' : InBox W G z') :
    InBox W G (z ⊓ z') :=
  ⟨le_inf hz.1 hz'.1, inf_le_left.trans hz.2⟩

/-- **The joined rates are cooperative on the box** (C-052's Kamke conditions). -/
theorem field_kamke (H : W.Hyp G) (hc : ∀ x, 0 ≤ c x) {z z' : X ⊕ S → ℝ} (hz : InBox W G z)
    (hzz : z ≤ z') (i : X ⊕ S) (hi : z i = z' i) : field W c z i ≤ field W c z' i := by
  cases i with
  | inl x =>
    exact System.kamke_place H.K_nonneg H.R_nonneg H.hardens H.g_mono
      (fun y => hz.1 (Sum.inl y)) (fun y => hzz (Sum.inl y)) (fun s => hzz (Sum.inr s)) x (hc x) hi
  | inr s => exact System.kamke_store H.K_nonneg (fun y => hzz (Sum.inl y)) s hi

theorem retState_nonneg (H : W.Hyp G) {e : X → ℝ} {σ : S → ℝ} (he : 0 ≤ e) (x : X) :
    0 ≤ W.retState e σ x :=
  sum_nonneg fun s _ => mul_nonneg (H.R_nonneg s x)
    (mul_nonneg ((W.P s).h01 _).1 (System.arrivals_nonneg H.K_nonneg he s))

/-- **The joined rates rise at most linearly on the box**: between two ordered states of the
box, each rate rises by at most the matrix `lipM` applied to the rise of the state. -/
theorem field_lip (H : W.Hyp G) (L : FlowLip W G c Lg Lr) {z z' : X ⊕ S → ℝ}
    (hz : InBox W G z) (hz' : InBox W G z') (hzz : z ≤ z') (i : X ⊕ S) :
    field W c z' i - field W c z i ≤ ∑ j, lipM W G c Lg Lr i j * (z' j - z j) := by
  have he0 : 0 ≤ sendOf z := fun x => hz.1 (Sum.inl x)
  have hee : sendOf z ≤ sendOf z' := fun x => hzz (Sum.inl x)
  have hσσ : storeOf z ≤ storeOf z' := fun s => hzz (Sum.inr s)
  have heG : sendOf z ≤ G := fun y => hz.2 (Sum.inl y)
  have he'G : sendOf z' ≤ G := fun y => hz'.2 (Sum.inl y)
  have harr : ∀ s, ∑ y, W.K y s * (z' (Sum.inl y) - z (Sum.inl y)) =
      W.arrivals (sendOf z') s - W.arrivals (sendOf z) s := fun s => by
    unfold System.arrivals; rw [← sum_sub_distrib]
    exact sum_congr rfl fun y _ => by simp only [sendOf]; ring
  rw [Fintype.sum_sum_type]
  cases i with
  | inr s =>
    simp only [lipM, zero_mul, sum_const_zero, add_zero, field_inr]
    have h1 : ∑ y, (W.P s).k * W.K y s * (z' (Sum.inl y) - z (Sum.inl y)) =
        (W.P s).k * (W.arrivals (sendOf z') s - W.arrivals (sendOf z) s) := by
      rw [← harr, mul_sum]; exact sum_congr rfl fun y _ => by ring
    rw [h1]
    unfold System.storeRateW storeRate
    have hI0 := System.arrivals_nonneg H.K_nonneg he0 s
    have hII := System.arrivals_mono H.K_nonneg hee s
    have hr := H.hardens s (hσσ s)
    have hr0 := ((W.P s).h01 (storeOf z s)).1
    have hσ' : storeOf z s ≤ storeOf z' s := hσσ s
    have hk := (W.P s).hk
    have hl := (W.P s).hl
    have key : (W.P s).r (storeOf z s) * W.arrivals (sendOf z) s ≤
        (W.P s).r (storeOf z' s) * W.arrivals (sendOf z') s :=
      mul_le_mul hr hII hI0 (hr0.trans hr)
    nlinarith [mul_le_mul_of_nonneg_left key hk, mul_nonneg hl.le (sub_nonneg.2 hσ')]
  | inl x =>
    simp only [lipM, field_inl]
    have hR : ∑ y, c x * Lg x * (∑ s, W.R s x * W.K y s) * (z' (Sum.inl y) - z (Sum.inl y)) +
        ∑ s, c x * Lg x * (W.R s x * Lr s * W.arrivals G s) * (z' (Sum.inr s) - z (Sum.inr s)) =
        c x * Lg x * ∑ s, W.R s x * ((W.arrivals (sendOf z') s - W.arrivals (sendOf z) s) +
          Lr s * W.arrivals G s * (storeOf z' s - storeOf z s)) := by
      simp_rw [← harr]
      simp only [mul_add, sum_add_distrib, mul_sum, sum_mul]
      congr 1
      · rw [sum_comm]; exact sum_congr rfl fun s _ => sum_congr rfl fun y _ => by ring
      · exact sum_congr rfl fun s _ => by simp only [storeOf]; ring
    rw [hR]
    unfold System.placeRateW
    set b := W.retState (sendOf z) (storeOf z) x with hb
    set b' := W.retState (sendOf z') (storeOf z') x with hb'
    have hb0 : 0 ≤ b := retState_nonneg H he0 x
    have hbb : b ≤ b' := retState_mono H.K_nonneg H.R_nonneg H.hardens he0 hee hσσ x
    have hbt : b' ≤ W.retState G (W.topStore G) x :=
      retState_mono H.K_nonneg H.R_nonneg H.hardens (le_trans he0 hee) he'G
        (fun s => hz'.2 (Sum.inr s)) x
    have hg := L.g_lip x (b + W.f x) (b' + W.f x) (by linarith) (by linarith) (by linarith)
    have hdiff : b' - b ≤ ∑ s, W.R s x * ((W.arrivals (sendOf z') s - W.arrivals (sendOf z) s) +
        Lr s * W.arrivals G s * (storeOf z' s - storeOf z s)) := by
      simp only [hb, hb', System.retState]; rw [← sum_sub_distrib]
      refine sum_le_sum fun s _ => ?_
      rw [← mul_sub]; refine mul_le_mul_of_nonneg_left ?_ (H.R_nonneg s x)
      have hI0 := System.arrivals_nonneg H.K_nonneg he0 s
      have hII := System.arrivals_mono H.K_nonneg hee s
      have hIA := System.arrivals_mono H.K_nonneg heG s
      have hr1 := ((W.P s).h01 (storeOf z' s)).2
      have hrl : (W.P s).r (storeOf z' s) - (W.P s).r (storeOf z s) ≤
          Lr s * (storeOf z' s - storeOf z s) :=
        L.r_lip s _ _ (hz.1 (Sum.inr s)) (hσσ s) (hz'.2 (Sum.inr s))
      have hrr := H.hardens s (hσσ s)
      have hLd : 0 ≤ Lr s * (storeOf z' s - storeOf z s) :=
        mul_nonneg (L.Lr_nonneg s) (sub_nonneg.2 (hσσ s))
      have p1 := mul_le_mul_of_nonneg_right hr1 (sub_nonneg.2 hII)
      have p2 := mul_le_mul_of_nonneg_right hrl hI0
      have p3 := mul_le_mul_of_nonneg_left hIA hLd
      nlinarith
    have hc := L.c_nonneg x
    have hLg := L.Lg_nonneg x
    have hex : sendOf z x ≤ sendOf z' x := hee x
    have hg' : W.g x (b' + W.f x) - W.g x (b + W.f x) ≤ Lg x * (b' - b) :=
      hg.trans_eq (by ring)
    have q1 := mul_le_mul_of_nonneg_left hg' hc
    have q2 := mul_nonneg hc (sub_nonneg.2 hex)
    have q3 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hdiff hLg) hc
    nlinarith

/-- **Statement 2: order is kept, with no step size.** Under the standing hypotheses of C-052 and
`FlowLip` (rates `c ≥ 0`, answers and shares with bounded slopes on the box), two solutions that
start in the box, one at or below the other at every place and store, stay so at every later
time. -/
theorem flow_compare (H : W.Hyp G) (L : FlowLip W G c Lg Lr) {u v : ℝ → X ⊕ S → ℝ}
    (hu : IsFlow W c u) (hv : IsFlow W c v) (hu0 : InBox W G (u 0)) (hv0 : InBox W G (v 0))
    (h0 : v 0 ≤ u 0) : ∀ t, 0 ≤ t → v t ≤ u t :=
  compare_fields (F := field W c) (B := {z | InBox W G z})
    (fun _ hz _ hz' => inBox_inf hz hz')
    (fun _ hz _ _ hzz i hi => field_kamke H L.c_nonneg hz hzz i hi)
    (lipM W G c Lg Lr) (lipM_nonneg H L)
    (fun _ hz _ hz' hzz i => field_lip H L hz hz' hzz i)
    hu hv (fun _ _ _ => le_rfl) (fun _ _ _ => le_rfl)
    (flow_inBox H L.c_nonneg hu hu0) (flow_inBox H L.c_nonneg hv hv0) h0

/-- **A state the field pushes up is a floor**: if `w` is in the box, every rate at `w` is at least
`0`, and a solution starts at or above `w`, it stays at or above `w`. -/
theorem le_flow_of_up (H : W.Hyp G) (L : FlowLip W G c Lg Lr) {w : X ⊕ S → ℝ} (hw : InBox W G w)
    (hup : 0 ≤ field W c w) {u : ℝ → X ⊕ S → ℝ} (hu : IsFlow W c u) (hu0 : InBox W G (u 0))
    (h0 : w ≤ u 0) : ∀ t, 0 ≤ t → w ≤ u t :=
  compare_fields (F := field W c) (B := {z | InBox W G z}) (u := u) (v := fun _ => w)
    (u' := fun t => field W c (u t)) (v' := fun _ => 0)
    (fun _ hz _ hz' => inBox_inf hz hz')
    (fun _ hz _ _ hzz i hi => field_kamke H L.c_nonneg hz hzz i hi)
    (lipM W G c Lg Lr) (lipM_nonneg H L)
    (fun _ hz _ hz' hzz i => field_lip H L hz hz' hzz i)
    hu (fun t _ i => hasDerivAt_const t (w i)) (fun _ _ _ => le_rfl) (fun _ _ i => hup i)
    (flow_inBox H L.c_nonneg hu hu0) (fun _ _ => hw) h0

/-- **A state the field pushes down is a ceiling.** -/
theorem flow_le_of_down (H : W.Hyp G) (L : FlowLip W G c Lg Lr) {w : X ⊕ S → ℝ}
    (hw : InBox W G w) (hdown : field W c w ≤ 0) {u : ℝ → X ⊕ S → ℝ} (hu : IsFlow W c u)
    (hu0 : InBox W G (u 0)) (h0 : u 0 ≤ w) : ∀ t, 0 ≤ t → u t ≤ w :=
  compare_fields (F := field W c) (B := {z | InBox W G z}) (u := fun _ => w) (v := u)
    (u' := fun _ => 0) (v' := fun t => field W c (u t))
    (fun _ hz _ hz' => inBox_inf hz hz')
    (fun _ hz _ _ hzz i hi => field_kamke H L.c_nonneg hz hzz i hi)
    (lipM W G c Lg Lr) (lipM_nonneg H L)
    (fun _ hz _ hz' hzz i => field_lip H L hz hz' hzz i)
    (fun t _ i => hasDerivAt_const t (w i)) hu (fun _ _ i => hdown i) (fun _ _ _ => le_rfl)
    (fun _ _ => hw) (flow_inBox H L.c_nonneg hu hu0) h0

/-! ## 4. Statement 3: a resting state is a floor and a ceiling -/

/-- **Statement 3, floor.** A solution that starts in the box at or above a resting state stays at
or above it (rates non-zero, so that resting states lie in the box). -/
theorem rest_le_flow (H : W.Hyp G) (L : FlowLip W G c Lg Lr) (hc : ∀ x, c x ≠ 0)
    {y : X ⊕ S → ℝ} (hy : W.AtRest c (sendOf y) (storeOf y)) {u : ℝ → X ⊕ S → ℝ}
    (hu : IsFlow W c u) (hu0 : InBox W G (u 0)) (h0 : y ≤ u 0) : ∀ t, 0 ≤ t → y ≤ u t :=
  le_flow_of_up H L (rest_inBox H hc hy) ((field_eq_zero_iff y).2 hy).ge hu hu0 h0

/-- **Statement 3, ceiling.** A solution that starts in the box at or below a resting state stays
at or below it. -/
theorem flow_le_rest (H : W.Hyp G) (L : FlowLip W G c Lg Lr) (hc : ∀ x, c x ≠ 0)
    {y : X ⊕ S → ℝ} (hy : W.AtRest c (sendOf y) (storeOf y)) {u : ℝ → X ⊕ S → ℝ}
    (hu : IsFlow W c u) (hu0 : InBox W G (u 0)) (h0 : u 0 ≤ y) : ∀ t, 0 ≤ t → u t ≤ y :=
  flow_le_of_down H L (rest_inBox H hc hy) ((field_eq_zero_iff y).2 hy).le hu hu0 h0

/-! ## 5. Statement 4: from a start pushed up, up; from a start pushed down, down -/

/-- **A solution from a start the field pushes up never decreases in time** (compare the solution
with its own time-shift). -/
theorem flow_monotone_of_up (H : W.Hyp G) (L : FlowLip W G c Lg Lr) {z : ℝ → X ⊕ S → ℝ}
    (hz : IsFlow W c z) (h0 : InBox W G (z 0)) (hup : 0 ≤ field W c (z 0)) :
    MonotoneOn z (Ici 0) := by
  intro a ha b hb hab
  rw [Set.mem_Ici] at ha hb
  have hd : 0 ≤ b - a := by linarith
  have hb0 : InBox W G (z (0 + (b - a))) := by
    rw [zero_add]; exact flow_inBox H L.c_nonneg hz h0 _ hd
  have hle : z 0 ≤ z (0 + (b - a)) := by
    rw [zero_add]; exact le_flow_of_up H L h0 hup hz h0 le_rfl _ hd
  have := flow_compare H L (hz.shift hd) hz hb0 h0 hle a ha
  rwa [show a + (b - a) = b by ring] at this

/-- **A solution from a start the field pushes down never increases in time.** -/
theorem flow_antitone_of_down (H : W.Hyp G) (L : FlowLip W G c Lg Lr) {z : ℝ → X ⊕ S → ℝ}
    (hz : IsFlow W c z) (h0 : InBox W G (z 0)) (hdown : field W c (z 0) ≤ 0) :
    AntitoneOn z (Ici 0) := by
  intro a ha b hb hab
  rw [Set.mem_Ici] at ha hb
  have hd : 0 ≤ b - a := by linarith
  have hb0 : InBox W G (z (0 + (b - a))) := by
    rw [zero_add]; exact flow_inBox H L.c_nonneg hz h0 _ hd
  have hle : z (0 + (b - a)) ≤ z 0 := by
    rw [zero_add]; exact flow_le_of_down H L h0 hdown hz h0 le_rfl _ hd
  have := flow_compare H L hz (hz.shift hd) h0 hb0 hle a ha
  rwa [show a + (b - a) = b by ring] at this

/-- **A solution that converges has a resting limit** (each response continuous): the derivative
of each coordinate tends to the rate at the limit, which must then be `0`. -/
theorem flow_limit_field_zero (hgc : ∀ x, Continuous (W.g x)) {z : ℝ → X ⊕ S → ℝ}
    (hz : IsFlow W c z) {Lim : X ⊕ S → ℝ} (ht : Tendsto z atTop (𝓝 Lim)) :
    field W c Lim = 0 := by
  funext i
  have hv : Tendsto (fun t => field W c (z t) i) atTop (𝓝 (field W c Lim i)) :=
    (((continuous_apply i).comp (field_continuous (c := c) hgc)).tendsto Lim).comp ht
  exact ObeliskV1.CoupledMemory.deriv_limit_zero (x := fun t => z t i)
    (fun t ht => hz t ht i) (tendsto_pi_nhds.1 ht i) hv

/-- Every coordinate of a solution in the box that never decreases converges. -/
theorem flow_tendsto_of_monotoneOn (H : W.Hyp G) (hc : ∀ x, 0 ≤ c x) {z : ℝ → X ⊕ S → ℝ}
    (hz : IsFlow W c z) (h0 : InBox W G (z 0)) (hm : MonotoneOn z (Ici 0)) :
    ∃ Lim, Tendsto z atTop (𝓝 Lim) ∧ ∀ t, 0 ≤ t → z t ≤ Lim := by
  have hb := flow_inBox H hc hz h0
  have key : ∀ i, ∃ l, Tendsto (fun t => z t i) atTop (𝓝 l) ∧ ∀ t, 0 ≤ t → z t i ≤ l :=
    fun i => ObeliskV1.CoupledMemory.tendsto_of_monotoneOn_Ici (U := top W G i)
      (fun a ha b hb' hab => hm ha hb' hab i) (fun t ht => (hb t ht).2 i)
  choose l hl hle using key
  exact ⟨l, tendsto_pi_nhds.2 hl, fun t ht i => hle i t ht⟩

/-- Every coordinate of a solution in the box that never increases converges. -/
theorem flow_tendsto_of_antitoneOn (H : W.Hyp G) (hc : ∀ x, 0 ≤ c x) {z : ℝ → X ⊕ S → ℝ}
    (hz : IsFlow W c z) (h0 : InBox W G (z 0)) (hm : AntitoneOn z (Ici 0)) :
    ∃ Lim, Tendsto z atTop (𝓝 Lim) ∧ ∀ t, 0 ≤ t → Lim ≤ z t := by
  have hb := flow_inBox H hc hz h0
  have key : ∀ i, ∃ l, Tendsto (fun t => z t i) atTop (𝓝 l) ∧ ∀ t, 0 ≤ t → l ≤ z t i :=
    fun i => ObeliskV1.CoupledMemory.tendsto_of_antitoneOn_Ici (L := 0)
      (fun a ha b hb' hab => hm ha hb' hab i) (fun t ht => (hb t ht).1 i)
  choose l hl hle using key
  exact ⟨l, tendsto_pi_nhds.2 hl, fun t ht i => hle i t ht⟩

theorem le_of_tendsto_flow {z : ℝ → X ⊕ S → ℝ} {Lim y : X ⊕ S → ℝ}
    (ht : Tendsto z atTop (𝓝 Lim)) (h : ∀ t, 0 ≤ t → z t ≤ y) : Lim ≤ y :=
  le_of_tendsto ht (by filter_upwards [eventually_ge_atTop 0] with t ht0; exact h t ht0)

theorem ge_of_tendsto_flow {z : ℝ → X ⊕ S → ℝ} {Lim y : X ⊕ S → ℝ}
    (ht : Tendsto z atTop (𝓝 Lim)) (h : ∀ t, 0 ≤ t → y ≤ z t) : y ≤ Lim :=
  ge_of_tendsto ht (by filter_upwards [eventually_ge_atTop 0] with t ht0; exact h t ht0)

/-- **Statement 4, general form, up.** A solution from a start in the box that the field pushes
up never decreases, converges, and its limit is a resting state: the least resting state at or
above the start. Hypotheses: C-052's `Hyp`, `FlowLip`, rates `c > 0`, responses continuous. -/
theorem flow_up_limit (H : W.Hyp G) (L : FlowLip W G c Lg Lr) (hc : ∀ x, 0 < c x)
    (hgc : ∀ x, Continuous (W.g x)) {z : ℝ → X ⊕ S → ℝ} (hz : IsFlow W c z)
    (h0 : InBox W G (z 0)) (hup : 0 ≤ field W c (z 0)) :
    MonotoneOn z (Ici 0) ∧ ∃ Lim, Tendsto z atTop (𝓝 Lim) ∧
      W.AtRest c (sendOf Lim) (storeOf Lim) ∧ z 0 ≤ Lim ∧
      ∀ y, W.AtRest c (sendOf y) (storeOf y) → z 0 ≤ y → Lim ≤ y := by
  have hc' : ∀ x, c x ≠ 0 := fun x => (hc x).ne'
  have hm := flow_monotone_of_up H L hz h0 hup
  obtain ⟨Lim, ht, hle⟩ := flow_tendsto_of_monotoneOn H L.c_nonneg hz h0 hm
  refine ⟨hm, Lim, ht, (field_eq_zero_iff Lim).1 (flow_limit_field_zero hgc hz ht),
    hle 0 le_rfl, fun y hy hzy => le_of_tendsto_flow ht (flow_le_rest H L hc' hy hz h0 hzy)⟩

/-- **Statement 4, general form, down.** A solution from a start in the box that the field pushes
down never increases, converges, and its limit is the greatest resting state at or below the
start. -/
theorem flow_down_limit (H : W.Hyp G) (L : FlowLip W G c Lg Lr) (hc : ∀ x, 0 < c x)
    (hgc : ∀ x, Continuous (W.g x)) {z : ℝ → X ⊕ S → ℝ} (hz : IsFlow W c z)
    (h0 : InBox W G (z 0)) (hdown : field W c (z 0) ≤ 0) :
    AntitoneOn z (Ici 0) ∧ ∃ Lim, Tendsto z atTop (𝓝 Lim) ∧
      W.AtRest c (sendOf Lim) (storeOf Lim) ∧ Lim ≤ z 0 ∧
      ∀ y, W.AtRest c (sendOf y) (storeOf y) → y ≤ z 0 → y ≤ Lim := by
  have hc' : ∀ x, c x ≠ 0 := fun x => (hc x).ne'
  have hm := flow_antitone_of_down H L hz h0 hdown
  obtain ⟨Lim, ht, hle⟩ := flow_tendsto_of_antitoneOn H L.c_nonneg hz h0 hm
  refine ⟨hm, Lim, ht, (field_eq_zero_iff Lim).1 (flow_limit_field_zero hgc hz ht),
    hle 0 le_rfl, fun y hy hzy => ge_of_tendsto_flow ht (rest_le_flow H L hc' hy hz h0 hzy)⟩

theorem restState_atRest (H : W.Hyp G) (hc : ∀ x, c x ≠ 0) {e : X → ℝ} (he : W.sendMap e = e) :
    W.AtRest c (sendOf (restState W e)) (storeOf (restState W e)) :=
  (atRest_iff_step_fixed _).2 (restState_fixed H one_ne_zero hc he)

/-- **Statement 4, from silence.** The solution from no sending and empty stores never decreases
in time and converges to the quietest resting state of C-052 (`least`, stores at rest). -/
theorem flow_from_bottom (H : W.Hyp G) (L : FlowLip W G c Lg Lr) (hc : ∀ x, 0 < c x)
    (hgc : ∀ x, Continuous (W.g x)) {z : ℝ → X ⊕ S → ℝ} (hz : IsFlow W c z) (h0 : z 0 = 0) :
    MonotoneOn z (Ici 0) ∧ Tendsto z atTop (𝓝 (restState W (W.least G))) := by
  have hc' : ∀ x, c x ≠ 0 := fun x => (hc x).ne'
  have hb0 : InBox W G (z 0) := by rw [h0]; exact ⟨le_rfl, top_nonneg H⟩
  have hup : 0 ≤ field W c (z 0) := by
    rw [h0]
    obtain ⟨hs, hp⟩ := System.bottom_pushed_up H L.c_nonneg
    intro i
    cases i with
    | inl x => exact hp x
    | inr s => exact hs s
  obtain ⟨hm, Lim, ht, hrest, -, hmin⟩ := flow_up_limit H L hc hgc hz hb0 hup
  refine ⟨hm, ?_⟩
  obtain ⟨hlf, -, hall⟩ := System.least_greatest H
  have hLr := (atRest_iff_step_fixed Lim).1 hrest
  obtain ⟨hLeq, hfix⟩ := fixed_eq_restState H one_ne_zero hc' hLr
  have h1 : Lim ≤ restState W (W.least G) :=
    hmin _ (restState_atRest H hc' hlf) (by
      rw [h0]; exact (restState_inBox H (System.fixed_in_box H hlf).1
        (System.fixed_in_box H hlf).2).1)
  have h2 : W.least G ≤ sendOf Lim := (hall _ hfix).1
  have heq : sendOf Lim = W.least G := le_antisymm (fun x => h1 (Sum.inl x)) h2
  rw [hLeq, heq] at ht
  exact ht

/-- **Statement 4, from the top.** The solution from the top of the box never increases in time
and converges to the loudest resting state of C-052 (`greatest`, stores at rest). -/
theorem flow_from_top (H : W.Hyp G) (L : FlowLip W G c Lg Lr) (hc : ∀ x, 0 < c x)
    (hgc : ∀ x, Continuous (W.g x)) {z : ℝ → X ⊕ S → ℝ} (hz : IsFlow W c z)
    (h0 : z 0 = top W G) :
    AntitoneOn z (Ici 0) ∧ Tendsto z atTop (𝓝 (restState W (W.greatest G))) := by
  have hc' : ∀ x, c x ≠ 0 := fun x => (hc x).ne'
  have hb0 : InBox W G (z 0) := by rw [h0]; exact ⟨top_nonneg H, le_rfl⟩
  have hdown : field W c (z 0) ≤ 0 := by
    rw [h0]
    obtain ⟨hs, hp⟩ := System.top_pushed_down H L.c_nonneg
    intro i
    cases i with
    | inl x => exact hp x
    | inr s => exact hs s
  obtain ⟨hm, Lim, ht, hrest, -, hmax⟩ := flow_down_limit H L hc hgc hz hb0 hdown
  refine ⟨hm, ?_⟩
  obtain ⟨-, hgf, hall⟩ := System.least_greatest H
  have hLr := (atRest_iff_step_fixed Lim).1 hrest
  obtain ⟨hLeq, hfix⟩ := fixed_eq_restState H one_ne_zero hc' hLr
  have h1 : restState W (W.greatest G) ≤ Lim :=
    hmax _ (restState_atRest H hc' hgf) (by
      rw [h0]; exact (restState_inBox H (System.fixed_in_box H hgf).1
        (System.fixed_in_box H hgf).2).2)
  have h2 : sendOf Lim ≤ W.greatest G := (hall _ hfix).2
  have heq : sendOf Lim = W.greatest G := le_antisymm h2 (fun x => h1 (Sum.inl x))
  rw [hLeq, heq] at ht
  exact ht

/-! ## 6. Statement 5: every solution is held between those two -/

/-- **Statement 5.** Every solution that starts in the box stays, at every time, between the
solution from silence and the solution from the top. -/
theorem flow_between (H : W.Hyp G) (L : FlowLip W G c Lg Lr) {zb zt z : ℝ → X ⊕ S → ℝ}
    (hzb : IsFlow W c zb) (hzt : IsFlow W c zt) (hz : IsFlow W c z) (hb0 : zb 0 = 0)
    (ht0 : zt 0 = top W G) (h0 : InBox W G (z 0)) :
    ∀ t, 0 ≤ t → zb t ≤ z t ∧ z t ≤ zt t := by
  intro t ht
  refine ⟨flow_compare H L hz hzb h0 (by rw [hb0]; exact ⟨le_rfl, top_nonneg H⟩)
      (by rw [hb0]; exact h0.1) t ht,
    flow_compare H L hzt hz (by rw [ht0]; exact ⟨top_nonneg H, le_rfl⟩) h0
      (by rw [ht0]; exact h0.2) t ht⟩

/-- **Statement 5, limit points.** Along any sequence of times going to infinity along which a
solution in the box converges, the limit lies between the quietest and the loudest resting state
(given the solutions from silence and from the top). -/
theorem flow_limit_between (H : W.Hyp G) (L : FlowLip W G c Lg Lr) (hc : ∀ x, 0 < c x)
    (hgc : ∀ x, Continuous (W.g x)) {zb zt z : ℝ → X ⊕ S → ℝ} (hzb : IsFlow W c zb)
    (hzt : IsFlow W c zt) (hz : IsFlow W c z) (hb0 : zb 0 = 0) (ht0 : zt 0 = top W G)
    (h0 : InBox W G (z 0)) {φ : ℕ → ℝ} (hφ : Tendsto φ atTop atTop) {p : X ⊕ S → ℝ}
    (hp : Tendsto (z ∘ φ) atTop (𝓝 p)) :
    restState W (W.least G) ≤ p ∧ p ≤ restState W (W.greatest G) := by
  have hB := flow_between H L hzb hzt hz hb0 ht0 h0
  have hl := ((flow_from_bottom H L hc hgc hzb hb0).2).comp hφ
  have hu := ((flow_from_top H L hc hgc hzt ht0).2).comp hφ
  have hev : ∀ᶠ n in atTop, 0 ≤ φ n := hφ.eventually (eventually_ge_atTop 0)
  exact ⟨le_of_tendsto_of_tendsto hl hp (hev.mono fun n hn => (hB _ hn).1),
    le_of_tendsto_of_tendsto hp hu (hev.mono fun n hn => (hB _ hn).2)⟩

/-- **Statement 5, one resting state.** If the quietest and the loudest resting state coincide
(by C-052's `memory_iff`, exactly when there is only one), every solution in the box converges to
it (given the solutions from silence and from the top). -/
theorem flow_tendsto_of_unique (H : W.Hyp G) (L : FlowLip W G c Lg Lr) (hc : ∀ x, 0 < c x)
    (hgc : ∀ x, Continuous (W.g x)) (huniq : W.least G = W.greatest G)
    {zb zt z : ℝ → X ⊕ S → ℝ} (hzb : IsFlow W c zb) (hzt : IsFlow W c zt) (hz : IsFlow W c z)
    (hb0 : zb 0 = 0) (ht0 : zt 0 = top W G) (h0 : InBox W G (z 0)) :
    Tendsto z atTop (𝓝 (restState W (W.least G))) := by
  have hB := flow_between H L hzb hzt hz hb0 ht0 h0
  have hl := (flow_from_bottom H L hc hgc hzb hb0).2
  have hu := (flow_from_top H L hc hgc hzt ht0).2
  rw [← huniq] at hu
  rw [tendsto_pi_nhds] at hl hu ⊢
  intro i
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' (hl i) (hu i)
    (by filter_upwards [eventually_ge_atTop 0] with t ht; exact (hB t ht).1 i)
    (by filter_upwards [eventually_ge_atTop 0] with t ht; exact (hB t ht).2 i)

/-! ## 7. Statement 6: C-049's memory family in continuous time -/

/-- A place whose patches' stores are at rest moves at `c x` times the gap between C-052's map
and its sending. -/
theorem field_restState_inl (H : W.Hyp G) {e : X → ℝ} (he0 : 0 ≤ e) (x : X) :
    field W c (restState W e) (Sum.inl x) = c x * (W.sendMap e x - e x) := by
  have := step_restState_inl (h := 1) (c := c) H he0 x
  rw [step_eq_add_field] at this
  have e1 : restState W e (Sum.inl x) = e x := rfl
  rw [e1] at this; linarith

/-- A store at rest does not move. -/
theorem field_restState_inr (H : W.Hyp G) {e : X → ℝ} (he0 : 0 ≤ e) (s : S) :
    field W c (restState W e) (Sum.inr s) = 0 := by
  have := step_restState_inr (h := 1) (c := c) H he0 s
  rw [step_eq_add_field] at this; linarith

/-- The state with sendings `e` and stores at rest is pushed up when C-052's map moves `e` up. -/
theorem field_restState_up (H : W.Hyp G) (hc : ∀ x, 0 ≤ c x) {e : X → ℝ} (he0 : 0 ≤ e)
    (hup : e ≤ W.sendMap e) : 0 ≤ field W c (restState W e) := by
  intro i
  cases i with
  | inl x => rw [field_restState_inl H he0]; exact mul_nonneg (hc x) (sub_nonneg.2 (hup x))
  | inr s => rw [field_restState_inr H he0]; exact le_rfl

/-- ... and pushed down when C-052's map moves `e` down. -/
theorem field_restState_down (H : W.Hyp G) (hc : ∀ x, 0 ≤ c x) {e : X → ℝ} (he0 : 0 ≤ e)
    (hdown : W.sendMap e ≤ e) : field W c (restState W e) ≤ 0 := by
  intro i
  cases i with
  | inl x =>
    rw [field_restState_inl H he0]
    exact mul_nonpos_of_nonneg_of_nonpos (hc x) (sub_nonpos.2 (hdown x))
  | inr s => rw [field_restState_inr H he0]; exact le_rfl

/-- Squeeze for solutions: a solution between two that converge to the same state converges
to it. -/
theorem tendsto_squeeze_flow {u lo hi : ℝ → X ⊕ S → ℝ} {p : X ⊕ S → ℝ}
    (hlo : Tendsto lo atTop (𝓝 p)) (hhi : Tendsto hi atTop (𝓝 p))
    (h1 : ∀ t, 0 ≤ t → lo t ≤ u t) (h2 : ∀ t, 0 ≤ t → u t ≤ hi t) :
    Tendsto u atTop (𝓝 p) := by
  rw [tendsto_pi_nhds] at hlo hhi ⊢
  intro i
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' (hlo i) (hhi i)
    (by filter_upwards [eventually_ge_atTop 0] with t ht; exact h1 t ht i)
    (by filter_upwards [eventually_ge_atTop 0] with t ht; exact h2 t ht i)

/-- The answer `γ b / (1 + b)` rises by at most `γ` times the rise of what returns. -/
theorem answer_lip {γ a b : ℝ} (hγ : 0 ≤ γ) (hab : a ≤ b) :
    ObeliskV1.CoupledMemory.answer γ b - ObeliskV1.CoupledMemory.answer γ a ≤ γ * (b - a) := by
  unfold ObeliskV1.CoupledMemory.answer hypHard
  have hm := abs_max_sub_max_le_abs a b 0
  set p := max a 0 with hp'
  set q := max b 0 with hq'
  have hp : 0 ≤ p := le_max_right _ _
  have hpq : p ≤ q := max_le_max hab le_rfl
  have hq : 0 ≤ q := hp.trans hpq
  have hqp : q - p ≤ b - a := by
    rw [abs_sub_comm, abs_of_nonneg (by linarith : 0 ≤ q - p), abs_sub_comm,
      abs_of_nonneg (by linarith : 0 ≤ b - a)] at hm
    exact hm
  have key : q / (q + 1) - p / (p + 1) ≤ q - p := by
    rw [div_sub_div _ _ (by linarith) (by linarith), div_le_iff₀ (by positivity)]
    nlinarith [mul_nonneg (sub_nonneg.2 hpq) (by positivity : 0 ≤ q * p + q + p)]
  have h1 : 1 * q / (1 * q + 1) = q / (q + 1) := by ring
  nlinarith [mul_le_mul_of_nonneg_left (key.trans hqp) hγ]

section Family

open ObeliskV1.CoupledMemory

variable {κ lam γ : ℝ}

theorem clamp01_lip' {a b : ℝ} (hab : a ≤ b) : clamp01 b - clamp01 a ≤ 1 * (b - a) := by
  simp only [clamp01, max_def, min_def, one_mul]
  split_ifs <;> linarith

/-- **The comparison assumptions hold for the family**: answer slope `γ`, share slope `1`. -/
theorem fam_flowLip (hκ : 0 < κ) (hl : 0 < lam) (hγ : 0 < γ) {c : Unit → ℝ} (hc : 0 ≤ c ()) :
    FlowLip (famSystem hκ hl γ) (fun _ => γ) c (fun _ => γ) (fun _ => 1) where
  c_nonneg x := by cases x; exact hc
  Lg_nonneg _ := hγ.le
  Lr_nonneg _ := zero_le_one
  g_lip _ _ _ _ hab _ := answer_lip hγ.le hab
  r_lip _ _ _ _ hab _ := clamp01_lip' hab

variable (hκ : 0 < κ) (hl : 0 < lam) (hγ : 1 ≤ γ) (hD : 4 * lam / κ < (γ - 1) ^ 2)
variable {c : Unit → ℝ}

include hκ hl hγ hD in
/-- **The resting states of the family's flow above the fold**: silence, the middle state and the
upper state (rate non-zero). -/
theorem fam_flow_rest (hc : ∀ x, c x ≠ 0) {y : Unit ⊕ Unit → ℝ}
    (hy : (famSystem hκ hl γ).AtRest c (sendOf y) (storeOf y)) :
    y = 0 ∨ y = zMid hκ hl γ ∨ y = zUp hκ hl γ :=
  fam_step_fixed hκ hl hγ hD one_ne_zero hc ((atRest_iff_step_fixed y).1 hy)

include hκ hl hγ hD in
/-- **The solution from the top of the family's box goes to the upper state.** -/
theorem fam_flow_top (hc : 0 < c ()) {z : ℝ → Unit ⊕ Unit → ℝ}
    (hz : IsFlow (famSystem hκ hl γ) c z) (h0 : z 0 = top (famSystem hκ hl γ) (fun _ => γ)) :
    Tendsto z atTop (𝓝 (zUp hκ hl γ)) := by
  have hγ0 := gamma_pos hκ hl hγ hD
  have := (flow_from_top (famHyp hκ hl hγ0) (fam_flowLip hκ hl hγ0 hc.le)
    (fun x => by cases x; exact hc) (fun _ => answer_continuous γ) hz h0).2
  rwa [fam_greatest hκ hl hγ hD] at this

include hκ hl hγ hD in
/-- **The solution from silence stays silent.** -/
theorem fam_flow_bottom (hc : 0 < c ()) {z : ℝ → Unit ⊕ Unit → ℝ}
    (hz : IsFlow (famSystem hκ hl γ) c z) (h0 : z 0 = 0) : Tendsto z atTop (𝓝 0) := by
  have hγ0 := gamma_pos hκ hl hγ hD
  have := (flow_from_bottom (famHyp hκ hl hγ0) (fam_flowLip hκ hl hγ0 hc.le)
    (fun x => by cases x; exact hc) (fun _ => answer_continuous γ) hz h0).2
  rwa [fam_least hκ hl hγ hD, restState_zero] at this

include hκ hl hγ hD in
/-- **Statement 6, the upper quarter, in continuous time.** For the family above the fold, a
solution starting in the box strictly above the middle state in both sending and store converges
to the upper state. Hypotheses: rate `c > 0`; and solutions exist from every start in the box
(`hex`; used for two starts: the top of the box, and a state with the store at rest between the
middle state and the start). -/
theorem fam_flow_upper_quarter (hc : 0 < c ())
    (hex : ∀ z0, InBox (famSystem hκ hl γ) (fun _ => γ) z0 →
      ∃ z, IsFlow (famSystem hκ hl γ) c z ∧ z 0 = z0)
    {z : ℝ → Unit ⊕ Unit → ℝ} (hz : IsFlow (famSystem hκ hl γ) c z)
    (hzb : InBox (famSystem hκ hl γ) (fun _ => γ) (z 0))
    (h1 : eMid κ lam γ < z 0 (Sum.inl ())) (h2 : plainRest κ (eMid κ lam γ) lam < z 0 (Sum.inr ())) :
    Tendsto z atTop (𝓝 (zUp hκ hl γ)) := by
  have hγ0 := gamma_pos hκ hl hγ hD
  have H := famHyp hκ hl hγ0
  have L := fam_flowLip hκ hl hγ0 hc.le
  have hcp : ∀ x, 0 < c x := fun x => by cases x; exact hc
  have hc' : ∀ x, c x ≠ 0 := fun x => (hcp x).ne'
  obtain ⟨hm0, hmu⟩ := fold_facts hκ hl hγ hD
  set em := eMid κ lam γ
  set eu := eUp κ lam γ
  set σm := plainRest κ em lam
  set δ := (z 0 (Sum.inr ()) - σm) * lam / κ
  have hδ : 0 < δ := div_pos (mul_pos (by linarith) hl) hκ
  set e1 := min (min (z 0 (Sum.inl ())) eu) (em + δ)
  have he1m : em < e1 := lt_min (lt_min h1 hmu) (by linarith)
  have he1z : e1 ≤ z 0 (Sum.inl ()) := (min_le_left _ _).trans (min_le_left _ _)
  have he1u : e1 ≤ eu := (min_le_left _ _).trans (min_le_right _ _)
  have he10 : 0 ≤ e1 := (hm0.trans he1m).le
  set w := restState (famSystem hκ hl γ) (fun _ => e1)
  have hwr : w (Sum.inr ()) = plainRest κ e1 lam := restState_inr_fam hκ hl he10
  have hlip := (famPatch hκ hl).restStore_lip clamp01_monotone e1 em
  rw [famPatch_restStore hκ hl he10, famPatch_restStore hκ hl hm0.le,
    abs_of_nonneg (by linarith : 0 ≤ e1 - em)] at hlip
  have hσ1 : plainRest κ e1 lam ≤ z 0 (Sum.inr ()) := by
    have hk : (famPatch hκ hl).k / (famPatch hκ hl).lam * δ = z 0 (Sum.inr ()) - σm := by
      show κ / lam * ((z 0 (Sum.inr ()) - σm) * lam / κ) = _
      field_simp
    have he1d : e1 ≤ em + δ := min_le_right _ _
    have := mul_le_mul_of_nonneg_left (by linarith : e1 - em ≤ δ)
      (div_nonneg (famPatch hκ hl).hk (famPatch hκ hl).hl.le)
    have := (le_abs_self _).trans hlip
    linarith
  have hwz : w ≤ z 0 := le_iff2.2 ⟨he1z, hwr ▸ hσ1⟩
  have hfu : (famSystem hκ hl γ).sendMap (fun _ => eu) = fun _ => eu :=
    (fam_fixed_iff hκ hl hγ hD _).2 (Or.inr (Or.inr rfl))
  have heuG : eu ≤ γ := (System.fixed_in_box H hfu).2 ()
  have hwb : InBox (famSystem hκ hl γ) (fun _ => γ) w :=
    restState_inBox H (fun _ => he10) (fun _ => he1u.trans heuG)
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
  have hwup : 0 ≤ field (famSystem hκ hl γ) c w :=
    field_restState_up H L.c_nonneg (fun _ => he10) hup
  -- the solution from `w` climbs to a resting state above `w`: the upper state
  obtain ⟨zw, hzw, hzw0⟩ := hex w hwb
  obtain ⟨-, Lim, ht, hrest, hle, -⟩ :=
    flow_up_limit H L hcp (fun _ => answer_continuous γ) hzw (hzw0 ▸ hwb) (hzw0 ▸ hwup)
  rw [hzw0] at hle
  have hLim : Lim = zUp hκ hl γ := by
    rcases fam_flow_rest hκ hl hγ hD hc' hrest with h0 | h1' | h2'
    · exfalso; have := hle (Sum.inl ()); rw [h0] at this
      exact absurd this (not_le.2 (hm0.trans he1m))
    · exfalso; have := hle (Sum.inl ()); rw [h1', (zMid_coords hκ hl hγ hD).1] at this
      change e1 ≤ em at this
      linarith
    · exact h2'
  rw [hLim] at ht
  -- the solution from the top falls to the upper state
  obtain ⟨zt, hzt, hzt0⟩ := hex _ ⟨top_nonneg H, le_rfl⟩
  have htop := fam_flow_top hκ hl hγ hD hc hzt hzt0
  have hlo : ∀ t, 0 ≤ t → zw t ≤ z t :=
    flow_compare H L hz hzw hzb (hzw0 ▸ hwb) (hzw0 ▸ hwz)
  have hhi : ∀ t, 0 ≤ t → z t ≤ zt t :=
    flow_compare H L hzt hz (hzt0 ▸ ⟨top_nonneg H, le_rfl⟩) hzb (hzt0 ▸ hzb.2)
  exact tendsto_squeeze_flow ht htop hlo hhi

include hκ hl hγ hD in
/-- **Statement 6, the lower quarter, in continuous time.** A solution starting in the box
strictly below the middle state in both sending and store converges to silence (rate `c > 0`;
solutions exist from every start in the box, used for silence and for one state with the store
at rest between the start and the middle state). -/
theorem fam_flow_lower_quarter (hc : 0 < c ())
    (hex : ∀ z0, InBox (famSystem hκ hl γ) (fun _ => γ) z0 →
      ∃ z, IsFlow (famSystem hκ hl γ) c z ∧ z 0 = z0)
    {z : ℝ → Unit ⊕ Unit → ℝ} (hz : IsFlow (famSystem hκ hl γ) c z)
    (hzb : InBox (famSystem hκ hl γ) (fun _ => γ) (z 0))
    (h1 : z 0 (Sum.inl ()) < eMid κ lam γ) (h2 : z 0 (Sum.inr ()) < plainRest κ (eMid κ lam γ) lam) :
    Tendsto z atTop (𝓝 0) := by
  have hγ0 := gamma_pos hκ hl hγ hD
  have H := famHyp hκ hl hγ0
  have L := fam_flowLip hκ hl hγ0 hc.le
  have hcp : ∀ x, 0 < c x := fun x => by cases x; exact hc
  have hc' : ∀ x, c x ≠ 0 := fun x => (hcp x).ne'
  obtain ⟨hm0, hmu⟩ := fold_facts hκ hl hγ hD
  set em := eMid κ lam γ
  set eu := eUp κ lam γ
  set σm := plainRest κ em lam
  set δ := (σm - z 0 (Sum.inr ())) * lam / κ
  have hδ : 0 < δ := div_pos (mul_pos (by linarith) hl) hκ
  have hz0 : 0 ≤ z 0 (Sum.inl ()) := hzb.1 (Sum.inl ())
  set e1 := max (z 0 (Sum.inl ())) (em - δ)
  have he1m : e1 < em := max_lt h1 (by linarith)
  have he1z : z 0 (Sum.inl ()) ≤ e1 := le_max_left _ _
  have he1d : em - δ ≤ e1 := le_max_right _ _
  have he10 : 0 ≤ e1 := hz0.trans he1z
  set w := restState (famSystem hκ hl γ) (fun _ => e1)
  have hwr : w (Sum.inr ()) = plainRest κ e1 lam := restState_inr_fam hκ hl he10
  have hlip := (famPatch hκ hl).restStore_lip clamp01_monotone em e1
  rw [famPatch_restStore hκ hl he10, famPatch_restStore hκ hl hm0.le,
    abs_of_nonneg (by linarith : 0 ≤ em - e1)] at hlip
  have hσ1 : z 0 (Sum.inr ()) ≤ plainRest κ e1 lam := by
    have hk : (famPatch hκ hl).k / (famPatch hκ hl).lam * δ = σm - z 0 (Sum.inr ()) := by
      show κ / lam * ((σm - z 0 (Sum.inr ())) * lam / κ) = _
      field_simp
    have := mul_le_mul_of_nonneg_left (by linarith : em - e1 ≤ δ)
      (div_nonneg (famPatch hκ hl).hk (famPatch hκ hl).hl.le)
    have := (le_abs_self _).trans hlip
    linarith
  have hzw : z 0 ≤ w := le_iff2.2 ⟨he1z, hwr ▸ hσ1⟩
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
  have hwdown : field (famSystem hκ hl γ) c w ≤ 0 :=
    field_restState_down H L.c_nonneg (fun _ => he10) hdown
  obtain ⟨zw, hzw', hzw0⟩ := hex w hwb
  obtain ⟨-, Lim, ht, hrest, hle, -⟩ :=
    flow_down_limit H L hcp (fun _ => answer_continuous γ) hzw' (hzw0 ▸ hwb) (hzw0 ▸ hwdown)
  rw [hzw0] at hle
  have hLim : Lim = 0 := by
    rcases fam_flow_rest hκ hl hγ hD hc' hrest with h0 | h1' | h2'
    · exact h0
    · exfalso; have := hle (Sum.inl ()); rw [h1', (zMid_coords hκ hl hγ hD).1] at this
      change em ≤ e1 at this
      linarith
    · exfalso; have := hle (Sum.inl ()); rw [h2', (zUp_coords hκ hl hγ hD).1] at this
      change eu ≤ e1 at this
      linarith
  rw [hLim] at ht
  obtain ⟨zb, hzb', hzb0⟩ := hex 0 ⟨le_rfl, top_nonneg H⟩
  have hbot := fam_flow_bottom hκ hl hγ hD hc hzb' hzb0
  have hlo : ∀ t, 0 ≤ t → zb t ≤ z t :=
    flow_compare H L hz hzb' hzb (hzb0 ▸ ⟨le_rfl, top_nonneg H⟩) (hzb0 ▸ hzb.1)
  have hhi : ∀ t, 0 ≤ t → z t ≤ zw t :=
    flow_compare H L hzw' hz (hzw0 ▸ hwb) hzb (hzw0 ▸ hzw)
  exact tendsto_squeeze_flow hbot ht hlo hhi

end Family

/-! ## 8. Without the slope bound the comparison fails (a counterexample)

One place, one patch that sends back everything (`r = 1`), the place answering `min (√b) 1` to what
returns. Every standing hypothesis of C-052 holds (non-negative tables, a hardening patch, a
continuous non-decreasing answer between `0` and `1`); only the slope bound fails at `b = 0`. From
silence there are two solutions: the place stays silent, or it lights up along
`(1 - e^{-t/2})²`. The lit one starts at the silent one and overtakes it, so "order is kept" is
false without a bound of the kind `FlowLip` states. (It also shows that without the bound a
solution from silence need not go to the quietest resting state: the lit one goes to `1`.) -/

section Counterexample

/-- A patch that sends back everything it receives (a tool for the counterexample). -/
def sqPatch : Patch where
  k := 1
  lam := 1
  r := fun _ => 1
  hk := zero_le_one
  hl := one_pos
  hc := continuous_const
  h01 _ := ⟨zero_le_one, le_rfl⟩

/-- The counterexample's system: one place answering `min (√b) 1`, one patch sending back all. -/
def sqSystem : System Unit Unit where
  K _ _ := 1
  R _ _ := 1
  P _ := sqPatch
  g _ b := min (Real.sqrt b) 1
  f _ := 0

theorem sqHyp : sqSystem.Hyp (fun _ => 1) where
  K_nonneg _ _ := zero_le_one
  R_nonneg _ _ := zero_le_one
  hardens _ := fun _ _ _ => le_rfl
  g_mono _ := fun _ _ h => min_le_min (Real.sqrt_le_sqrt h) le_rfl
  g_nonneg _ y := le_min (Real.sqrt_nonneg y) zero_le_one
  g_le _ _ := min_le_right _ _

theorem sq_g_continuous (x : Unit) : Continuous (sqSystem.g x) :=
  Real.continuous_sqrt.min continuous_const

/-- The lit sending `(1 - e^{-t/2})²`. -/
def litW (t : ℝ) : ℝ := (1 - exp (-t / 2)) ^ 2

/-- The silent solution. -/
def silentFlow : ℝ → Unit ⊕ Unit → ℝ := fun _ => 0

/-- The lit solution: sending `litW`, store empty. -/
def litFlow : ℝ → Unit ⊕ Unit → ℝ := fun t => Sum.elim (fun _ => litW t) (fun _ => 0)

theorem sq_field_place (z : Unit ⊕ Unit → ℝ) :
    field sqSystem (fun _ => 1) z (Sum.inl ()) =
      min (Real.sqrt (z (Sum.inl ()))) 1 - z (Sum.inl ()) := by
  simp [field, System.placeRateW, System.retState, System.arrivals, sqSystem, sqPatch, sendOf,
    storeOf]

theorem sq_field_store (z : Unit ⊕ Unit → ℝ) :
    field sqSystem (fun _ => 1) z (Sum.inr ()) = -z (Sum.inr ()) := by
  simp [field, System.storeRateW, storeRate, System.arrivals, sqSystem, sqPatch, sendOf, storeOf]

theorem silentFlow_isFlow : IsFlow sqSystem (fun _ => 1) silentFlow := by
  intro t _ i
  have : field sqSystem (fun _ => 1) (silentFlow t) i = 0 := by
    rcases i with ⟨⟩ | ⟨⟩
    · rw [sq_field_place]; simp [silentFlow]
    · rw [sq_field_store]; simp [silentFlow]
  rw [this]; exact hasDerivAt_const t _

theorem litFlow_isFlow : IsFlow sqSystem (fun _ => 1) litFlow := by
  intro t ht i
  rcases i with ⟨⟩ | ⟨⟩
  · rw [sq_field_place]
    have hE1 : exp (-t / 2) ≤ 1 := exp_le_one_iff.2 (by linarith)
    have hE0 := exp_pos (-t / 2)
    have hs : Real.sqrt (litFlow t (Sum.inl ())) = 1 - exp (-t / 2) := by
      show Real.sqrt ((1 - exp (-t / 2)) ^ 2) = _
      exact Real.sqrt_sq (by linarith)
    rw [hs, min_eq_left (by linarith)]
    have hd : HasDerivAt (fun s => exp (-s / 2)) (exp (-t / 2) * (-1 / 2)) t := by
      have := ((hasDerivAt_id' t).neg.div_const 2).exp
      convert this using 1
    have h2 := ((hasDerivAt_const t (1 : ℝ)).fun_sub hd).fun_pow 2
    show HasDerivAt (fun s => (1 - exp (-s / 2)) ^ 2) _ t
    convert h2 using 1
    show 1 - exp (-t / 2) - (1 - exp (-t / 2)) ^ 2 = _
    push_cast
    ring
  · rw [sq_field_store]
    show HasDerivAt (fun _ => (0 : ℝ)) (-0) t
    rw [neg_zero]; exact hasDerivAt_const t _

/-- **Statement 9: order is not kept without a slope bound.** The counterexample's system meets
every standing hypothesis of C-052 with a continuous answer; it has two solutions from the same
start in the box (silence), and at time `1` the lit one is above the silent one. -/
theorem comparison_needs_slope_bound :
    sqSystem.Hyp (fun _ => 1) ∧ (∀ x, Continuous (sqSystem.g x)) ∧
      IsFlow sqSystem (fun _ => 1) silentFlow ∧ IsFlow sqSystem (fun _ => 1) litFlow ∧
      litFlow 0 = silentFlow 0 ∧ InBox sqSystem (fun _ => 1) (silentFlow 0) ∧
      ¬ litFlow 1 ≤ silentFlow 1 := by
  refine ⟨sqHyp, sq_g_continuous, silentFlow_isFlow, litFlow_isFlow, ?_,
    ⟨le_rfl, top_nonneg sqHyp⟩, ?_⟩
  · funext i
    rcases i with ⟨⟩ | ⟨⟩
    · show (1 - exp (-0 / 2)) ^ 2 = 0; simp
    · rfl
  · intro h
    have h1 := h (Sum.inl ())
    change (1 - exp (-1 / 2)) ^ 2 ≤ 0 at h1
    have : exp (-1 / 2) < 1 := exp_lt_one_iff.2 (by norm_num)
    nlinarith

end Counterexample

/-! ## 9. Statement 7: the join with C-049

C-049's example (`CoupledMemory`: `patchE`, `placeRate τ 3`, `IsRun`) is the family with `κ = 1`,
`λ = 3/4`, `γ = 3` (C-056's `c049W`), with the same law: the family's share is the store clamped to
`[0, 1]`, and C-049's share is the store itself, and the two agree while the store stays in
`[0, 1]`, which every C-049 run started there does. So a C-049 run started in the box is a flow
of `c049W` with rate `τ`, and the quarters of section 7 apply to it. -/

section C049

open ObeliskV1.CoupledMemory

theorem h34 : (0 : ℝ) < 3 / 4 := by norm_num

/-- The rates of `c049W` at a state whose store is in `[0, 1]` are C-049's. -/
theorem c049_field (τ : ℝ) (z : Unit ⊕ Unit → ℝ) (h0 : 0 ≤ z (Sum.inr ()))
    (h1 : z (Sum.inr ()) ≤ 1) :
    field c049W (fun _ => τ) z (Sum.inl ()) = placeRate τ 3 (z (Sum.inr ())) (z (Sum.inl ())) ∧
      field c049W (fun _ => τ) z (Sum.inr ()) = patchE (z (Sum.inr ())) (z (Sum.inl ())) := by
  have e1 := step_eq_add_field (W := c049W) (c := fun _ => τ) 1 z (Sum.inl ())
  have e2 := step_eq_add_field (W := c049W) (c := fun _ => τ) 1 z (Sum.inr ())
  rw [show c049W = famSystem one_pos h34 3 from rfl, fam_step_inl] at e1
  rw [show c049W = famSystem one_pos h34 3 from rfl, fam_step_inr] at e2
  rw [clamp01_of_mem h0 h1] at e1
  constructor
  · show field (famSystem one_pos h34 3) (fun _ => τ) z (Sum.inl ()) = _
    unfold placeRate; linarith
  · show field (famSystem one_pos h34 3) (fun _ => τ) z (Sum.inr ()) = _
    have : storeRate 1 (z (Sum.inl ())) (3 / 4) clamp01 (z (Sum.inr ())) =
        patchE (z (Sum.inr ())) (z (Sum.inl ())) := by
      unfold storeRate patchE plainRate; rw [clamp01_of_mem h0 h1]
    linarith

/-- A C-049 run as a state of the whole: sending `e`, store `ρ`. -/
def ofRun (ρ e : ℝ → ℝ) : ℝ → Unit ⊕ Unit → ℝ := fun t => Sum.elim (fun _ => e t) (fun _ => ρ t)

/-- **A C-049 run started with its share in `[0, 1]` and its sending at least `0` keeps them so**
(`τ ≥ 0`). -/
theorem run_mem (τ : ℝ) (hτ : 0 ≤ τ) {ρ e : ℝ → ℝ} (hrun : IsRun τ ρ e) (hρ0 : 0 ≤ ρ 0)
    (hρ1 : ρ 0 ≤ 1) (he0 : 0 ≤ e 0) :
    ∀ t, 0 ≤ t → 0 ≤ e t ∧ 0 ≤ ρ t ∧ ρ t ≤ 1 := by
  have he : ∀ t, 0 ≤ t → 0 ≤ e t :=
    nonneg_of_deriv_ge (a := τ) (fun t ht => (hrun t ht).2) (fun t _ => by
      unfold placeRate
      have := mul_nonneg hτ (answer_nonneg (γ := 3) (by norm_num) (ρ t * e t))
      nlinarith) he0
  have hle := run_ρ_le_one hrun hρ1
  have hρ : ∀ t, 0 ≤ t → 0 ≤ ρ t :=
    nonneg_of_deriv_ge (a := 3 / 4) (fun t ht => (hrun t ht).1) (fun t ht => by
      rw [patchE_eq]
      have := mul_nonneg (sub_nonneg.2 (hle t ht)) (he t ht)
      nlinarith) hρ0
  exact fun t ht => ⟨he t ht, hρ t ht, hle t ht⟩

/-- **A C-049 run started in `[0, 1]` (share) and at or above `0` (sending) is a flow of
`c049W`.** -/
theorem ofRun_isFlow {τ : ℝ} (hτ : 0 ≤ τ) {ρ e : ℝ → ℝ} (hrun : IsRun τ ρ e) (hρ0 : 0 ≤ ρ 0)
    (hρ1 : ρ 0 ≤ 1) (he0 : 0 ≤ e 0) : IsFlow c049W (fun _ => τ) (ofRun ρ e) := by
  intro t ht i
  obtain ⟨-, h0, h1⟩ := run_mem τ hτ hrun hρ0 hρ1 he0 t ht
  obtain ⟨c1, c2⟩ := c049_field τ (ofRun ρ e t) h0 h1
  rcases i with ⟨⟩ | ⟨⟩
  · rw [c1]; exact (hrun t ht).2
  · rw [c2]; exact (hrun t ht).1

theorem c049_fold : 1 ≤ (3 : ℝ) ∧ 4 * (3 / 4) / 1 < ((3 : ℝ) - 1) ^ 2 := by
  constructor <;> norm_num

theorem c049_mid_store : plainRest 1 (eMid 1 (3 / 4) 3) (3 / 4) = 2 / 5 := by
  rw [c049_values.1]; norm_num [plainRest]

theorem c049_zUp : zUp one_pos h34 3 (Sum.inl ()) = 3 / 2 ∧ zUp one_pos h34 3 (Sum.inr ()) = 2 / 3 := by
  obtain ⟨a, b⟩ := zUp_coords one_pos h34 c049_fold.1 c049_fold.2
  rw [a, b, c049_values.2.1]; norm_num [plainRest]

theorem ofRun_inBox {ρ e : ℝ → ℝ} (hρ0 : 0 ≤ ρ 0) (hρ1 : ρ 0 ≤ 1) (he0 : 0 ≤ e 0)
    (he3 : e 0 ≤ 3) : InBox c049W (fun _ => 3) (ofRun ρ e 0) := by
  have ht2 : top c049W (fun _ => 3) (Sum.inr ()) = 4 := c049_values.2.2
  refine ⟨le_iff2.2 ⟨he0, hρ0⟩, le_iff2.2 ⟨he3, ?_⟩⟩
  rw [ht2]; show ρ 0 ≤ 4; linarith

/-- **Statement 7, the combined statement above the divide.** For C-049's example with any rate
`τ > 0`: a run whose share starts in `(2/5, 1]` and whose sending starts in `(1/2, 3]` (strictly
above the divide in both) tends to the lit state `(2/3, 3/2)`. Hypothesis: solutions of the
whole exist from every start in the box (used for two starts). With `CoupledMemory.lit_attracting`
the approach is eventually exponential. -/
theorem c049_upper_quarter {τ : ℝ} (hτ : 0 < τ)
    (hex : ∀ z0, InBox c049W (fun _ => 3) z0 → ∃ z, IsFlow c049W (fun _ => τ) z ∧ z 0 = z0)
    {ρ e : ℝ → ℝ} (hrun : IsRun τ ρ e) (hρ0 : 2 / 5 < ρ 0) (hρ1 : ρ 0 ≤ 1) (he0 : 1 / 2 < e 0)
    (he3 : e 0 ≤ 3) :
    Tendsto ρ atTop (𝓝 (2 / 3)) ∧ Tendsto e atTop (𝓝 (3 / 2)) := by
  have hf := ofRun_isFlow hτ.le hrun (by linarith) hρ1 (by linarith)
  have ht := fam_flow_upper_quarter one_pos h34 c049_fold.1 c049_fold.2 (c := fun _ => τ) hτ hex
    hf (ofRun_inBox (by linarith) hρ1 (by linarith) he3)
    (by rw [c049_values.1]; exact he0) (by rw [c049_mid_store]; exact hρ0)
  have h1 := tendsto_pi_nhds.1 ht (Sum.inr ())
  have h2 := tendsto_pi_nhds.1 ht (Sum.inl ())
  rw [c049_zUp.2] at h1
  rw [c049_zUp.1] at h2
  exact ⟨h1, h2⟩

/-- **Statement 7, the combined statement below the divide.** A run whose share starts in
`[0, 2/5)` and whose sending starts in `[0, 1/2)` tends to silence (same hypotheses). With
`CoupledMemory.silent_attracting` the approach is eventually exponential. -/
theorem c049_lower_quarter {τ : ℝ} (hτ : 0 < τ)
    (hex : ∀ z0, InBox c049W (fun _ => 3) z0 → ∃ z, IsFlow c049W (fun _ => τ) z ∧ z 0 = z0)
    {ρ e : ℝ → ℝ} (hrun : IsRun τ ρ e) (hρ0 : 0 ≤ ρ 0) (hρ1 : ρ 0 < 2 / 5) (he0 : 0 ≤ e 0)
    (he1 : e 0 < 1 / 2) :
    Tendsto ρ atTop (𝓝 0) ∧ Tendsto e atTop (𝓝 0) := by
  have hf := ofRun_isFlow hτ.le hrun hρ0 (by linarith) he0
  have ht := fam_flow_lower_quarter one_pos h34 c049_fold.1 c049_fold.2 (c := fun _ => τ) hτ hex
    hf (ofRun_inBox hρ0 (by linarith) he0 (by linarith))
    (by rw [c049_values.1]; exact he1) (by rw [c049_mid_store]; exact hρ1)
  exact ⟨tendsto_pi_nhds.1 ht (Sum.inr ()), tendsto_pi_nhds.1 ht (Sum.inl ())⟩

end C049

end

end ObeliskV1.WholeSystemFlow
