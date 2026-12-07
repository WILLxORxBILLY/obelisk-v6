import Mathlib
import ObeliskV6.Analysis.V1.WholeSystemFlow

/-! **Carried into v6** from obelisk v1 (GitHub `obelisk-theory`), `theory/proofs/lean/Obelisk/WholeSystemExistence.lean` at main `3a067ad6` (contained in obelisk-theory main `6eb1683`); Lean 4.34. Namespace `Obelisk` is renamed `ObeliskV1`; imports point here. Proofs unchanged except local fixes for Lean 4.36 and the Physlib Mathlib. Quotations of the owner inside comments are replaced by a marker; the words stay in the source repository. v1 has its own geometry; nothing here is stated on the primitives of `Obelisk/Primitives.lean`. Record labels (W-, TC-, R-, S-) are v1's. -/


/-!
# Solutions of the whole system exist and are determined by their starts (ADDED candidate encoding, adopts nothing)

Agent-written (Claude Code subagent alpha-trion for the session `e13cf057`, 2026-11-12),
**tracker #178**. Brief and results: `records/runs/20261112-flow-existence/brief.md`,
`records/runs/20261112-flow-existence/RESULTS.md`. In the build root since 2026-11-13 (imported by
`Obelisk.lean` as a module the trunk uses, tracker #211; outside it before): `lake build` builds it,
as does `lake build ObeliskV1.WholeSystemExistence`; axioms in
`check/WholeSystemExistenceAxioms.lean`. It brings in `Obelisk.WholeSystemFlow` (C-060), and
through it `Obelisk.WholeSystemRuns` (C-056), `Obelisk.WholeSystem` (C-052) and
`Obelisk.CoupledMemory` (C-049), and changes none of them.

## Standing of everything here

Every definition is an **ADDED candidate encoding and adopts nothing**. The rates are C-052's
joined rates as C-060 states them (`WholeSystemFlow.field`); the places' relaxation law is an
encoding choice, not a law of the theory, and nothing here chooses one. The tamed field
(`tame`, the field read at the state moved into the box) and the constants `lipD`, `lipK`,
`tameBound` are proof tools only: they agree with the field on the box and say nothing outside
it. Every theorem is a research consequence with proof status only. No definition is motivated by
Canonicle or any other application. Nothing here is read as, or measures, activation; no meaning
is proposed for any held item.

## Before and after, in plain words

Before (C-060): order is kept, the copy from silence rises to the quietest resting state and the
copy from the top falls to the loudest, for solutions that are given; whether a solution exists
from a given start was not proved, and the memory family's quarters assumed it.
After: under the same slope bound, from every start in the box there is exactly one solution, it
lives for all time, and two solutions from nearby starts stay within a fixed exponential factor of
their starting distance. So C-060's statements hold without the existence assumption: the copies
from silence and from the top exist, every copy lies between them, and the memory family's two
quarters (and C-049's own runs there) need nothing assumed. The proof builds a version of the law
that is tamed outside the box and agrees with it inside, solves that one for all time with the
library's Picard–Lindelöf theorem, and shows the solution never leaves the box.
-/

namespace ObeliskV1.WholeSystemExistence

open Finset Filter Topology Set Real Metric
open scoped NNReal
open ObeliskV1.InteriorStore ObeliskV1.WholeSystem ObeliskV1.WholeSystemRuns ObeliskV1.WholeSystemFlow

set_option linter.unusedSectionVars false

noncomputable section

/-! ## 0. Tools (mathematics only) -/

/-- **A ceiling for a function on `[0, ∞)`**: if `f` starts at or below `b` and its derivative is
at most `0` whenever `f` is above `b`, then `f` stays at or below `b`. -/
theorem le_of_deriv_nonpos_above {f f' : ℝ → ℝ} {b : ℝ}
    (hf : ∀ t, 0 ≤ t → HasDerivAt f (f' t) t) (hb : ∀ t, 0 ≤ t → b < f t → f' t ≤ 0)
    (h0 : f 0 ≤ b) : ∀ t, 0 ≤ t → f t ≤ b := by
  have hφ : ∀ t, 0 ≤ t → HasDerivAt (fun s => -(min (b - f s) 0 ^ 2))
      (-(2 * min (b - f t) 0 * -f' t)) t := fun t ht => by
    have h1 := (ObeliskV1.CoupledMemory.hasDerivAt_minSq (b - f t)).comp t ((hf t ht).const_sub b)
    exact h1.neg
  have key := nonneg_of_deriv_ge (a := 0) hφ (fun t ht => by
      rcases le_or_gt 0 (b - f t) with h | h
      · rw [min_eq_right h]; simp
      · rw [min_eq_left h.le]
        have := hb t ht (by linarith)
        nlinarith)
    (by rw [min_eq_right (by linarith)]; simp)
  intro t ht
  have h1 := key t ht
  have h2 : min (b - f t) 0 ^ 2 = 0 := le_antisymm (by linarith) (sq_nonneg _)
  have h3 : min (b - f t) 0 = 0 := pow_eq_zero_iff (n := 2) (by norm_num) |>.1 h2
  have := min_eq_right_iff.1 h3
  linarith

/-- **A floor for a function on `[0, ∞)`**: if `f` starts at or above `b` and its derivative is
at least `0` whenever `f` is below `b`, then `f` stays at or above `b`. -/
theorem ge_of_deriv_nonneg_below {f f' : ℝ → ℝ} {b : ℝ}
    (hf : ∀ t, 0 ≤ t → HasDerivAt f (f' t) t) (hb : ∀ t, 0 ≤ t → f t < b → 0 ≤ f' t)
    (h0 : b ≤ f 0) : ∀ t, 0 ≤ t → b ≤ f t := by
  have := le_of_deriv_nonpos_above (f := fun t => -f t) (f' := fun t => -f' t) (b := -b)
    (fun t ht => (hf t ht).neg) (fun t ht h => by have := hb t ht (by linarith); linarith)
    (by linarith)
  intro t ht
  have := this t ht
  linarith

variable {X S : Type*} [Fintype X] [Fintype S]
variable {W : System X S} {G : X → ℝ} {c Lg : X → ℝ} {Lr : S → ℝ}

/-! ## 1. Statement 1: the field is Lipschitz on the box -/

/-- A tool: how fast each rate can **fall** with its own coordinate, between two ordered states of
the box (a place: its rate constant; a store: `k Lr A(G) + λ`). -/
def lipD (W : System X S) (G : X → ℝ) (c : X → ℝ) (Lr : S → ℝ) : X ⊕ S → ℝ :=
  Sum.elim c (fun s => (W.P s).k * Lr s * W.arrivals G s + (W.P s).lam)

theorem lipD_nonneg (H : W.Hyp G) (L : FlowLip W G c Lg Lr) (i : X ⊕ S) :
    0 ≤ lipD W G c Lr i := by
  cases i with
  | inl x => exact L.c_nonneg x
  | inr s =>
    have hA : 0 ≤ W.arrivals G s := System.arrivals_nonneg H.K_nonneg (System.bot_le_top H) s
    exact add_nonneg (mul_nonneg (mul_nonneg (W.P s).hk (L.Lr_nonneg s)) hA) (W.P s).hl.le

/-- **The rates fall at most linearly on the box**: between two ordered states of the box, each
rate falls by at most `lipD` times the rise of its own coordinate. (Together with
`WholeSystemFlow.field_lip`, a two-sided bound.) -/
theorem field_lip_low (H : W.Hyp G) (L : FlowLip W G c Lg Lr) {z z' : X ⊕ S → ℝ}
    (hz : InBox W G z) (hz' : InBox W G z') (hzz : z ≤ z') (i : X ⊕ S) :
    -(lipD W G c Lr i * (z' i - z i)) ≤ field W c z' i - field W c z i := by
  have he0 : 0 ≤ sendOf z := fun x => hz.1 (Sum.inl x)
  have hee : sendOf z ≤ sendOf z' := fun x => hzz (Sum.inl x)
  have hσσ : storeOf z ≤ storeOf z' := fun s => hzz (Sum.inr s)
  cases i with
  | inl x =>
    simp only [lipD, Sum.elim_inl, field_inl]
    unfold System.placeRateW
    have hbb := retState_mono H.K_nonneg H.R_nonneg H.hardens he0 hee hσσ x
    have hg := H.g_mono x (by linarith : W.retState (sendOf z) (storeOf z) x + W.f x ≤
      W.retState (sendOf z') (storeOf z') x + W.f x)
    have hc := L.c_nonneg x
    have e1 : sendOf z' x = z' (Sum.inl x) := rfl
    have e2 : sendOf z x = z (Sum.inl x) := rfl
    rw [e1, e2]
    nlinarith [mul_le_mul_of_nonneg_left hg hc]
  | inr s =>
    simp only [lipD, Sum.elim_inr, field_inr]
    unfold System.storeRateW storeRate
    have hI0 := System.arrivals_nonneg H.K_nonneg he0 s
    have hII := System.arrivals_mono H.K_nonneg hee s
    have hIA : W.arrivals (sendOf z) s ≤ W.arrivals G s :=
      System.arrivals_mono H.K_nonneg (fun y => hz.2 (Sum.inl y)) s
    have hr1 := ((W.P s).h01 (storeOf z' s)).2
    have hrl : (W.P s).r (storeOf z' s) - (W.P s).r (storeOf z s) ≤
        Lr s * (storeOf z' s - storeOf z s) :=
      L.r_lip s _ _ (hz.1 (Sum.inr s)) (hσσ s) (hz'.2 (Sum.inr s))
    have hd : 0 ≤ storeOf z' s - storeOf z s := sub_nonneg.2 (hσσ s)
    have hLd : 0 ≤ Lr s * (storeOf z' s - storeOf z s) := mul_nonneg (L.Lr_nonneg s) hd
    have hk := (W.P s).hk
    -- (1 - r σ') I' - (1 - r σ) I ≥ -(Lr (σ' - σ)) A(G)
    have p1 := mul_le_mul_of_nonneg_right hr1 (sub_nonneg.2 hII)
    have p2 := mul_le_mul_of_nonneg_right hrl hI0
    have p3 := mul_le_mul_of_nonneg_left hIA hLd
    have core : -(Lr s * (storeOf z' s - storeOf z s) * W.arrivals G s) ≤
        (1 - (W.P s).r (storeOf z' s)) * W.arrivals (sendOf z') s -
          (1 - (W.P s).r (storeOf z s)) * W.arrivals (sendOf z) s := by
      nlinarith
    have e1 : storeOf z' s = z' (Sum.inr s) := rfl
    have e2 : storeOf z s = z (Sum.inr s) := rfl
    have := mul_le_mul_of_nonneg_left core hk
    rw [e1, e2] at this ⊢
    nlinarith

/-- **A two-sided bound for any two states of the box** (not necessarily ordered): each rate
changes by at most `lipM` applied to the size of the change of the state, plus `lipD` times the
change of its own coordinate. -/
theorem field_abs_le (H : W.Hyp G) (L : FlowLip W G c Lg Lr) {z z' : X ⊕ S → ℝ}
    (hz : InBox W G z) (hz' : InBox W G z') (i : X ⊕ S) :
    |field W c z' i - field W c z i| ≤
      ∑ j, lipM W G c Lg Lr i j * |z' j - z j| + lipD W G c Lr i * |z' i - z i| := by
  set m := z ⊓ z' with hm
  have hmB : InBox W G m := inBox_inf hz hz'
  have hmz : m ≤ z := inf_le_left
  have hmz' : m ≤ z' := inf_le_right
  have k1 : ∀ j, z' j - m j ≤ |z' j - z j| := fun j => by
    show z' j - min (z j) (z' j) ≤ _
    rcases le_total (z j) (z' j) with h | h
    · rw [min_eq_left h, abs_of_nonneg (by linarith)]
    · rw [min_eq_right h]; simp
  have k2 : ∀ j, z j - m j ≤ |z' j - z j| := fun j => by
    show z j - min (z j) (z' j) ≤ _
    rcases le_total (z j) (z' j) with h | h
    · rw [min_eq_left h]; simp
    · rw [min_eq_right h, abs_of_nonpos (by linarith)]; linarith
  have up1 := field_lip H L hmB hz' hmz' i
  have up2 := field_lip H L hmB hz hmz i
  have lo1 := field_lip_low H L hmB hz' hmz' i
  have lo2 := field_lip_low H L hmB hz hmz i
  have hd := lipD_nonneg H L i
  have s1 : ∑ j, lipM W G c Lg Lr i j * (z' j - m j) ≤ ∑ j, lipM W G c Lg Lr i j * |z' j - z j| :=
    sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (k1 j) (lipM_nonneg H L i j)
  have s2 : ∑ j, lipM W G c Lg Lr i j * (z j - m j) ≤ ∑ j, lipM W G c Lg Lr i j * |z' j - z j| :=
    sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (k2 j) (lipM_nonneg H L i j)
  have d1 := mul_le_mul_of_nonneg_left (k1 i) hd
  have d2 := mul_le_mul_of_nonneg_left (k2 i) hd
  rw [abs_sub_le_iff]
  constructor <;> linarith

/-- ADDED candidate encoding, adopts nothing (a tool). **The Lipschitz constant of the field on
the box**: the sum over all coordinates of the row sums of `lipM` plus `lipD`. -/
def lipK (W : System X S) (G : X → ℝ) (c Lg : X → ℝ) (Lr : S → ℝ) : ℝ :=
  ∑ i, (∑ j, lipM W G c Lg Lr i j + lipD W G c Lr i)

theorem row_nonneg (H : W.Hyp G) (L : FlowLip W G c Lg Lr) (i : X ⊕ S) :
    0 ≤ ∑ j, lipM W G c Lg Lr i j + lipD W G c Lr i :=
  add_nonneg (sum_nonneg fun j _ => lipM_nonneg H L i j) (lipD_nonneg H L i)

theorem lipK_nonneg (H : W.Hyp G) (L : FlowLip W G c Lg Lr) : 0 ≤ lipK W G c Lg Lr :=
  sum_nonneg fun i _ => row_nonneg H L i

/-- **Statement 1 (distance form).** For two states of the box, the rates differ by at most
`lipK` times the distance of the states (the largest change of any coordinate). -/
theorem field_dist_le (H : W.Hyp G) (L : FlowLip W G c Lg Lr) {z z' : X ⊕ S → ℝ}
    (hz : InBox W G z) (hz' : InBox W G z') :
    dist (field W c z') (field W c z) ≤ lipK W G c Lg Lr * dist z' z := by
  refine (dist_pi_le_iff (mul_nonneg (lipK_nonneg H L) dist_nonneg)).2 fun i => ?_
  rw [Real.dist_eq]
  have hc : ∀ j, |z' j - z j| ≤ dist z' z := fun j => by
    rw [← Real.dist_eq]; exact dist_le_pi_dist z' z j
  calc |field W c z' i - field W c z i|
      ≤ ∑ j, lipM W G c Lg Lr i j * |z' j - z j| + lipD W G c Lr i * |z' i - z i| :=
        field_abs_le H L hz hz' i
    _ ≤ ∑ j, lipM W G c Lg Lr i j * dist z' z + lipD W G c Lr i * dist z' z := by
        gcongr with j
        · exact lipM_nonneg H L i j
        · exact hc j
        · exact lipD_nonneg H L i
        · exact hc i
    _ = (∑ j, lipM W G c Lg Lr i j + lipD W G c Lr i) * dist z' z := by
        rw [add_mul, sum_mul]
    _ ≤ lipK W G c Lg Lr * dist z' z := by
        gcongr
        exact single_le_sum (f := fun i => ∑ j, lipM W G c Lg Lr i j + lipD W G c Lr i)
          (fun i _ => row_nonneg H L i) (mem_univ i)

/-- **Statement 1.** Under C-052's `Hyp` and C-060's `FlowLip`, the field of the whole is
Lipschitz on the box, with constant `lipK` (for the largest-coordinate distance). -/
theorem field_lipschitzOnWith (H : W.Hyp G) (L : FlowLip W G c Lg Lr) :
    LipschitzOnWith (Real.toNNReal (lipK W G c Lg Lr)) (field W c) {z | InBox W G z} :=
  LipschitzOnWith.of_dist_le_mul fun z hz z' hz' => by
    rw [Real.coe_toNNReal _ (lipK_nonneg H L)]
    exact field_dist_le H L hz' hz

/-! ## 2. The tamed field: the field read at the state moved into the box -/

/-- ADDED candidate encoding, adopts nothing (a proof tool). **The tamed field**: the field of
the whole read at the state moved into the box coordinate by coordinate (`clampB`). It agrees with
the field on the box (`tame_eq`) and is Lipschitz and bounded on the whole space. -/
def tame (W : System X S) (c : X → ℝ) (G : X → ℝ) (z : X ⊕ S → ℝ) : X ⊕ S → ℝ :=
  field W c (clampB W G z)

theorem tame_eq {z : X ⊕ S → ℝ} (hz : InBox W G z) : tame W c G z = field W c z := by
  rw [tame, clampB_of_inBox hz]

/-- Moving into the box never increases distances. -/
theorem clampB_dist_le (z z' : X ⊕ S → ℝ) : dist (clampB W G z) (clampB W G z') ≤ dist z z' := by
  refine (dist_pi_le_iff dist_nonneg).2 fun i => ?_
  rw [Real.dist_eq]
  unfold clampB
  rw [max_comm 0, max_comm 0]
  calc |max (min (z i) (top W G i)) 0 - max (min (z' i) (top W G i)) 0|
      ≤ |min (z i) (top W G i) - min (z' i) (top W G i)| := abs_max_sub_max_le_abs _ _ _
    _ ≤ max |z i - z' i| |top W G i - top W G i| := abs_min_sub_min_le_max _ _ _ _
    _ = |z i - z' i| := by simp
    _ ≤ dist z z' := by rw [← Real.dist_eq]; exact dist_le_pi_dist z z' i

/-- **The tamed field is Lipschitz on the whole space**, with the constant `lipK`. -/
theorem tame_lipschitz (H : W.Hyp G) (L : FlowLip W G c Lg Lr) :
    LipschitzWith (Real.toNNReal (lipK W G c Lg Lr)) (tame W c G) :=
  LipschitzWith.of_dist_le_mul fun z z' => by
    rw [Real.coe_toNNReal _ (lipK_nonneg H L)]
    calc dist (tame W c G z) (tame W c G z')
        ≤ lipK W G c Lg Lr * dist (clampB W G z) (clampB W G z') :=
          field_dist_le H L (clampB_inBox H z') (clampB_inBox H z)
      _ ≤ lipK W G c Lg Lr * dist z z' :=
          mul_le_mul_of_nonneg_left (clampB_dist_le z z') (lipK_nonneg H L)

/-- ADDED candidate encoding, adopts nothing (a tool). A bound on the size of the tamed field. -/
def tameBound (W : System X S) (G : X → ℝ) (c Lg : X → ℝ) (Lr : S → ℝ) : ℝ :=
  ‖field W c 0‖ + lipK W G c Lg Lr * ‖top W G‖

theorem norm_le_top_of_inBox (H : W.Hyp G) {z : X ⊕ S → ℝ} (hz : InBox W G z) :
    ‖z‖ ≤ ‖top W G‖ :=
  (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun i => by
    rw [Real.norm_of_nonneg (hz.1 i)]
    refine (hz.2 i).trans ?_
    have := norm_le_pi_norm (top W G) i
    rwa [Real.norm_of_nonneg (top_nonneg H i)] at this

/-- **The tamed field is bounded on the whole space.** -/
theorem norm_tame_le (H : W.Hyp G) (L : FlowLip W G c Lg Lr) (z : X ⊕ S → ℝ) :
    ‖tame W c G z‖ ≤ tameBound W G c Lg Lr := by
  have h0 : InBox W G (0 : X ⊕ S → ℝ) := ⟨le_rfl, top_nonneg H⟩
  have hb := clampB_inBox H (G := G) z
  have h1 := field_dist_le H L (c := c) h0 hb
  rw [dist_eq_norm, dist_zero_right] at h1
  have h2 := norm_sub_norm_le (field W c (clampB W G z)) (field W c 0)
  have h3 := mul_le_mul_of_nonneg_left (norm_le_top_of_inBox H hb) (lipK_nonneg H L)
  unfold tame tameBound
  linarith

/-! ## 3. The tamed field has a solution for all time, from every start -/

/-- **Global existence for the tamed field** (Picard–Lindelöf on `[-(n+1), n+1]` for every `n`,
the pieces glued by uniqueness): from every state there is a solution of the tamed field defined
and differentiable at every real time. -/
theorem tame_global (H : W.Hyp G) (L : FlowLip W G c Lg Lr) (x0 : X ⊕ S → ℝ) :
    ∃ z : ℝ → X ⊕ S → ℝ, z 0 = x0 ∧ ∀ t, HasDerivAt z (tame W c G (z t)) t := by
  set K : ℝ≥0 := Real.toNNReal (lipK W G c Lg Lr) with hK
  set M : ℝ≥0 := Real.toNNReal (tameBound W G c Lg Lr) with hM
  have hbd : ∀ x, ‖tame W c G x‖ ≤ M := fun x =>
    (norm_tame_le H L x).trans (Real.le_coe_toNNReal _)
  have hlip := tame_lipschitz H L (c := c)
  have hloc : ∀ n : ℕ, ∃ α : ℝ → X ⊕ S → ℝ, α 0 = x0 ∧
      ∀ t ∈ Icc (-((n : ℝ) + 1)) ((n : ℝ) + 1),
        HasDerivWithinAt α (tame W c G (α t)) (Icc (-((n : ℝ) + 1)) ((n : ℝ) + 1)) t := by
    intro n
    have hn : (0 : ℝ) ≤ n := n.cast_nonneg
    have ht0 : (0 : ℝ) ∈ Icc (-((n : ℝ) + 1)) ((n : ℝ) + 1) := ⟨by linarith, by linarith⟩
    have hPL : IsPicardLindelof (fun _ => tame W c G) (tmin := -((n : ℝ) + 1))
        (tmax := (n : ℝ) + 1) ⟨0, ht0⟩ x0 (M * ((n : ℝ≥0) + 1)) 0 M K :=
      IsPicardLindelof.of_time_independent (fun x _ => hbd x) hlip.lipschitzOnWith (by
        simp only [NNReal.coe_mul, NNReal.coe_add, NNReal.coe_natCast, NNReal.coe_one,
          NNReal.coe_zero, sub_zero, zero_sub, neg_neg, max_self]
        exact le_rfl)
    obtain ⟨α, hα0, hα⟩ := hPL.exists_eq_forall_mem_Icc_hasDerivWithinAt₀
    exact ⟨α, hα0, hα⟩
  choose α hα0 hα using hloc
  have hderiv : ∀ (n : ℕ) (t : ℝ), t ∈ Ioo (-((n : ℝ) + 1)) ((n : ℝ) + 1) →
      HasDerivAt (α n) (tame W c G (α n t)) t := fun n t ht =>
    (hα n t (Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2)
  have hagree : ∀ m n : ℕ, m ≤ n →
      EqOn (α m) (α n) (Ioo (-((m : ℝ) + 1)) ((m : ℝ) + 1)) := by
    intro m n hmn
    have hmn' : (m : ℝ) ≤ n := Nat.cast_le.2 hmn
    have hm0 : (0 : ℝ) ≤ m := m.cast_nonneg
    exact ODE_solution_unique_of_mem_Ioo (v := fun _ => tame W c G) (s := fun _ => univ) (K := K)
      (t₀ := 0) (fun _ _ => hlip.lipschitzOnWith) ⟨by linarith, by linarith⟩
      (fun t ht => ⟨hderiv m t ht, trivial⟩)
      (fun t ht => ⟨hderiv n t ⟨by linarith [ht.1], by linarith [ht.2]⟩, trivial⟩)
      (by rw [hα0, hα0])
  have hmem : ∀ t : ℝ, t ∈ Ioo (-((⌈|t|⌉₊ : ℝ) + 1)) ((⌈|t|⌉₊ : ℝ) + 1) := fun t => by
    have h := Nat.le_ceil |t|
    have h' := abs_le.1 h
    exact ⟨by linarith [h'.1], by linarith [h'.2]⟩
  set z : ℝ → X ⊕ S → ℝ := fun t => α ⌈|t|⌉₊ t with hz
  have hzeq : ∀ (N : ℕ) (t : ℝ), t ∈ Ioo (-((N : ℝ) + 1)) ((N : ℝ) + 1) → z t = α N t := by
    intro N t ht
    show α ⌈|t|⌉₊ t = α N t
    rcases le_total ⌈|t|⌉₊ N with h | h
    · exact hagree _ N h (hmem t)
    · exact (hagree N _ h ht).symm
  refine ⟨z, by simp only [hz]; exact hα0 _, fun t => ?_⟩
  have htN := hmem t
  have hev : z =ᶠ[𝓝 t] α ⌈|t|⌉₊ :=
    Filter.eventually_of_mem (Ioo_mem_nhds htN.1 htN.2) fun t' ht' => hzeq _ t' ht'
  have hd := hderiv ⌈|t|⌉₊ t htN
  rw [← hzeq _ t htN] at hd
  exact hd.congr_of_eventuallyEq hev

/-! ## 4. Statement 2: existence for all time, from every start in the box -/

/-- At a state of the box with a coordinate at `0`, that coordinate's rate is at least `0`. -/
theorem field_nonneg_of_eq_zero (H : W.Hyp G) (hc : ∀ x, 0 ≤ c x) {w : X ⊕ S → ℝ}
    (hw : InBox W G w) (i : X ⊕ S) (hi : w i = 0) : 0 ≤ field W c w i := by
  cases i with
  | inl x =>
    rw [field_inl]; unfold System.placeRateW
    have e : sendOf w x = w (Sum.inl x) := rfl
    rw [e, hi, sub_zero]
    exact mul_nonneg (hc x) (H.g_nonneg x _)
  | inr s =>
    rw [field_inr]; unfold System.storeRateW storeRate
    have e : storeOf w s = w (Sum.inr s) := rfl
    rw [e, hi, mul_zero, sub_zero]
    have hI := System.arrivals_nonneg H.K_nonneg (fun y => hw.1 (Sum.inl y)) s
    have hr1 : 0 ≤ 1 - (W.P s).r 0 := by linarith [((W.P s).h01 0).2]
    exact mul_nonneg (mul_nonneg (W.P s).hk hr1) hI

/-- At a state of the box with a coordinate at the top, that coordinate's rate is at most `0`. -/
theorem field_nonpos_of_eq_top (H : W.Hyp G) (hc : ∀ x, 0 ≤ c x) {w : X ⊕ S → ℝ}
    (hw : InBox W G w) (i : X ⊕ S) (hi : w i = top W G i) : field W c w i ≤ 0 := by
  cases i with
  | inl x =>
    rw [field_inl]; unfold System.placeRateW
    have e : sendOf w x = w (Sum.inl x) := rfl
    have et : top W G (Sum.inl x) = G x := rfl
    rw [e, hi, et]
    exact mul_nonpos_of_nonneg_of_nonpos (hc x) (sub_nonpos.2 (H.g_le x _))
  | inr s =>
    rw [field_inr]; unfold System.storeRateW storeRate
    have e : storeOf w s = w (Sum.inr s) := rfl
    have et : top W G (Sum.inr s) = W.topStore G s := rfl
    rw [e, hi, et]
    have hI : 0 ≤ W.arrivals (sendOf w) s :=
      System.arrivals_nonneg H.K_nonneg (fun y => hw.1 (Sum.inl y)) s
    have hIA : W.arrivals (sendOf w) s ≤ W.arrivals G s :=
      System.arrivals_mono H.K_nonneg (fun y => hw.2 (Sum.inl y)) s
    have hr0 := ((W.P s).h01 (W.topStore G s)).1
    have hk := (W.P s).hk
    have hT : (W.P s).lam * W.topStore G s = (W.P s).k * W.arrivals G s := by
      unfold System.topStore; field_simp [(W.P s).hl.ne']
    have h1 : (W.P s).k * (1 - (W.P s).r (W.topStore G s)) * W.arrivals (sendOf w) s ≤
        (W.P s).k * W.arrivals G s := by
      have := mul_nonneg (mul_nonneg hk hr0) hI
      nlinarith [mul_le_mul_of_nonneg_left hIA hk]
    linarith

/-- **A solution of the tamed field that starts in the box stays in it** (rates `c ≥ 0`). -/
theorem tame_sol_inBox (H : W.Hyp G) (hc : ∀ x, 0 ≤ c x) {z : ℝ → X ⊕ S → ℝ}
    (hz : ∀ t, 0 ≤ t → HasDerivAt z (tame W c G (z t)) t) (h0 : InBox W G (z 0)) :
    ∀ t, 0 ≤ t → InBox W G (z t) := by
  have hzi : ∀ i, ∀ t, 0 ≤ t → HasDerivAt (fun s => z s i) (tame W c G (z t) i) t :=
    fun i t ht => hasDerivAt_pi.1 (hz t ht) i
  have hlo : ∀ i, ∀ t, 0 ≤ t → 0 ≤ z t i := fun i =>
    ge_of_deriv_nonneg_below (hzi i) (fun t _ hlt => by
      have ht0 : (0 : ℝ) ≤ top W G i := top_nonneg H i
      apply field_nonneg_of_eq_zero H hc (clampB_inBox H _) i
      show max 0 (min (z t i) (top W G i)) = 0
      rw [min_eq_left (by linarith), max_eq_left hlt.le]) (h0.1 i)
  have hhi : ∀ i, ∀ t, 0 ≤ t → z t i ≤ top W G i := fun i =>
    le_of_deriv_nonpos_above (hzi i) (fun t _ hlt => by
      have ht0 : (0 : ℝ) ≤ top W G i := top_nonneg H i
      apply field_nonpos_of_eq_top H hc (clampB_inBox H _) i
      show max 0 (min (z t i) (top W G i)) = top W G i
      rw [min_eq_right hlt.le, max_eq_right ht0]) (h0.2 i)
  exact fun t ht => ⟨fun i => hlo i t ht, fun i => hhi i t ht⟩

/-- **Statement 2: existence for all time.** Under C-052's `Hyp` and C-060's `FlowLip` (rates
`c ≥ 0`, answers and shares with bounded slopes on the box), from every start in the box there is
a solution of the whole in the sense of `IsFlow` (a two-sided rate at every `t ≥ 0`, time zero
included). No continuity of the answers outside the box's range is needed. -/
theorem flow_exists (H : W.Hyp G) (L : FlowLip W G c Lg Lr) {z0 : X ⊕ S → ℝ}
    (h0 : InBox W G z0) : ∃ z, IsFlow W c z ∧ z 0 = z0 := by
  obtain ⟨z, hz0, hz⟩ := tame_global H L z0
  have hb := tame_sol_inBox H L.c_nonneg (fun t _ => hz t) (hz0 ▸ h0)
  refine ⟨z, fun t ht i => ?_, hz0⟩
  have := hasDerivAt_pi.1 (hz t) i
  rwa [tame_eq (hb t ht)] at this

/-! ## 5. Statement 3: uniqueness -/

/-- **Statement 3: uniqueness.** Two solutions from the same start in the box agree at every
`t ≥ 0` (C-060's comparison applied both ways). -/
theorem flow_unique (H : W.Hyp G) (L : FlowLip W G c Lg Lr) {u v : ℝ → X ⊕ S → ℝ}
    (hu : IsFlow W c u) (hv : IsFlow W c v) (hu0 : InBox W G (u 0)) (h : u 0 = v 0) :
    ∀ t, 0 ≤ t → u t = v t := by
  have hv0 : InBox W G (v 0) := h ▸ hu0
  intro t ht
  exact le_antisymm (flow_compare H L hv hu hv0 hu0 h.le t ht)
    (flow_compare H L hu hv hu0 hv0 h.ge t ht)

/-- **Existence and uniqueness together.** -/
theorem flow_existsUnique (H : W.Hyp G) (L : FlowLip W G c Lg Lr) {z0 : X ⊕ S → ℝ}
    (h0 : InBox W G z0) :
    ∃ z, IsFlow W c z ∧ z 0 = z0 ∧
      ∀ w, IsFlow W c w → w 0 = z0 → ∀ t, 0 ≤ t → w t = z t := by
  obtain ⟨z, hz, hz0⟩ := flow_exists H L h0
  exact ⟨z, hz, hz0, fun w hw hw0 t ht =>
    flow_unique H L hw hz (hw0 ▸ h0) (hw0.trans hz0.symm) t ht⟩

/-! ## 6. Statement 5: the semigroup property and continuity in the start -/

/-- **The semigroup property.** The solution from the state a solution reaches at time `s ≥ 0`,
after time `t`, is where the first solution is at time `t + s`. -/
theorem flow_semigroup (H : W.Hyp G) (L : FlowLip W G c Lg Lr) {z w : ℝ → X ⊕ S → ℝ}
    (hz : IsFlow W c z) (hw : IsFlow W c w) (h0 : InBox W G (z 0)) {s : ℝ} (hs : 0 ≤ s)
    (hws : w 0 = z s) : ∀ t, 0 ≤ t → w t = z (t + s) := by
  have hzs : InBox W G (z (0 + s)) := by
    rw [zero_add]; exact flow_inBox H L.c_nonneg hz h0 s hs
  intro t ht
  exact (flow_unique H L (hz.shift hs) hw hzs (by show z (0 + s) = w 0; rw [zero_add, hws])
    t ht).symm

/-- A solution has, as a state of the whole, the field as its derivative at every `t ≥ 0`. -/
theorem isFlow_hasDerivAt {z : ℝ → X ⊕ S → ℝ} (hz : IsFlow W c z) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivAt z (field W c (z t)) t :=
  hasDerivAt_pi.2 fun i => hz t ht i

/-- **Continuity in the start.** Two solutions that start in the box stay within `e^{lipK t}`
times their starting distance at every time `t ≥ 0` (distance: the largest coordinate gap). -/
theorem flow_dist_le (H : W.Hyp G) (L : FlowLip W G c Lg Lr) {u v : ℝ → X ⊕ S → ℝ}
    (hu : IsFlow W c u) (hv : IsFlow W c v) (hu0 : InBox W G (u 0)) (hv0 : InBox W G (v 0)) :
    ∀ t, 0 ≤ t → dist (u t) (v t) ≤ dist (u 0) (v 0) * exp (lipK W G c Lg Lr * t) := by
  intro T hT
  have hub := flow_inBox H L.c_nonneg hu hu0
  have hvb := flow_inBox H L.c_nonneg hv hv0
  have key := dist_le_of_trajectories_ODE (v := fun _ => tame W c G)
    (K := Real.toNNReal (lipK W G c Lg Lr)) (a := 0) (b := T) (δ := dist (u 0) (v 0))
    (fun _ => tame_lipschitz H L)
    (fun t ht => (isFlow_hasDerivAt hu ht.1).continuousAt.continuousWithinAt)
    (fun t ht => by
      rw [tame_eq (hub t ht.1)]; exact (isFlow_hasDerivAt hu ht.1).hasDerivWithinAt)
    (fun t ht => (isFlow_hasDerivAt hv ht.1).continuousAt.continuousWithinAt)
    (fun t ht => by
      rw [tame_eq (hvb t ht.1)]; exact (isFlow_hasDerivAt hv ht.1).hasDerivWithinAt)
    le_rfl T ⟨hT, le_rfl⟩
  rwa [Real.coe_toNNReal _ (lipK_nonneg H L), sub_zero] at key

/-! ## 7. Statement 4: C-060's items without the existence assumption -/

/-- **C-060 item 5, from silence, unconditional.** The solution from no sending and empty stores
exists, never decreases, and converges to the quietest resting state. Hypotheses: `Hyp`,
`FlowLip`, rates `c > 0`, answers continuous. -/
theorem exists_flow_from_bottom (H : W.Hyp G) (L : FlowLip W G c Lg Lr) (hc : ∀ x, 0 < c x)
    (hgc : ∀ x, Continuous (W.g x)) :
    ∃ z, IsFlow W c z ∧ z 0 = 0 ∧ MonotoneOn z (Ici 0) ∧
      Tendsto z atTop (𝓝 (restState W (W.least G))) := by
  obtain ⟨z, hz, hz0⟩ := flow_exists H L (z0 := 0) ⟨le_rfl, top_nonneg H⟩
  exact ⟨z, hz, hz0, flow_from_bottom H L hc hgc hz hz0⟩

/-- **C-060 item 5, from the top, unconditional.** The solution from the top of the box exists,
never increases, and converges to the loudest resting state. -/
theorem exists_flow_from_top (H : W.Hyp G) (L : FlowLip W G c Lg Lr) (hc : ∀ x, 0 < c x)
    (hgc : ∀ x, Continuous (W.g x)) :
    ∃ z, IsFlow W c z ∧ z 0 = top W G ∧ AntitoneOn z (Ici 0) ∧
      Tendsto z atTop (𝓝 (restState W (W.greatest G))) := by
  obtain ⟨z, hz, hz0⟩ := flow_exists H L (z0 := top W G) ⟨top_nonneg H, le_rfl⟩
  exact ⟨z, hz, hz0, flow_from_top H L hc hgc hz hz0⟩

/-- **C-060 item 6, unconditional.** Every solution that starts in the box lies, at every time,
between the solution from silence and the solution from the top, and both exist. -/
theorem flow_between_exists (H : W.Hyp G) (L : FlowLip W G c Lg Lr) {z : ℝ → X ⊕ S → ℝ}
    (hz : IsFlow W c z) (h0 : InBox W G (z 0)) :
    ∃ zb zt, IsFlow W c zb ∧ IsFlow W c zt ∧ zb 0 = 0 ∧ zt 0 = top W G ∧
      ∀ t, 0 ≤ t → zb t ≤ z t ∧ z t ≤ zt t := by
  obtain ⟨zb, hzb, hzb0⟩ := flow_exists H L (z0 := 0) ⟨le_rfl, top_nonneg H⟩
  obtain ⟨zt, hzt, hzt0⟩ := flow_exists H L (z0 := top W G) ⟨top_nonneg H, le_rfl⟩
  exact ⟨zb, zt, hzb, hzt, hzb0, hzt0, flow_between H L hzb hzt hz hzb0 hzt0 h0⟩

/-- **C-060 item 6, limit points, unconditional.** Any state a solution in the box keeps
returning near lies between the quietest and the loudest resting state (rates `c > 0`, answers
continuous). -/
theorem flow_limit_between' (H : W.Hyp G) (L : FlowLip W G c Lg Lr) (hc : ∀ x, 0 < c x)
    (hgc : ∀ x, Continuous (W.g x)) {z : ℝ → X ⊕ S → ℝ} (hz : IsFlow W c z)
    (h0 : InBox W G (z 0)) {φ : ℕ → ℝ} (hφ : Tendsto φ atTop atTop) {p : X ⊕ S → ℝ}
    (hp : Tendsto (z ∘ φ) atTop (𝓝 p)) :
    restState W (W.least G) ≤ p ∧ p ≤ restState W (W.greatest G) := by
  obtain ⟨zb, hzb, hzb0⟩ := flow_exists H L (z0 := 0) ⟨le_rfl, top_nonneg H⟩
  obtain ⟨zt, hzt, hzt0⟩ := flow_exists H L (z0 := top W G) ⟨top_nonneg H, le_rfl⟩
  exact flow_limit_between H L hc hgc hzb hzt hz hzb0 hzt0 h0 hφ hp

/-- **C-060 item 6, one resting state, unconditional.** If the quietest and the loudest resting
state coincide, every solution in the box converges to it. -/
theorem flow_tendsto_of_unique' (H : W.Hyp G) (L : FlowLip W G c Lg Lr) (hc : ∀ x, 0 < c x)
    (hgc : ∀ x, Continuous (W.g x)) (huniq : W.least G = W.greatest G) {z : ℝ → X ⊕ S → ℝ}
    (hz : IsFlow W c z) (h0 : InBox W G (z 0)) :
    Tendsto z atTop (𝓝 (restState W (W.least G))) := by
  obtain ⟨zb, hzb, hzb0⟩ := flow_exists H L (z0 := 0) ⟨le_rfl, top_nonneg H⟩
  obtain ⟨zt, hzt, hzt0⟩ := flow_exists H L (z0 := top W G) ⟨top_nonneg H, le_rfl⟩
  exact flow_tendsto_of_unique H L hc hgc huniq hzb hzt hz hzb0 hzt0 h0

section Family

open ObeliskV1.CoupledMemory

variable {κ lam γ : ℝ}

/-- For the memory family with `γ > 0`, a solution exists from every start in the box. -/
theorem fam_hex (hκ : 0 < κ) (hl : 0 < lam) (hγ0 : 0 < γ) {c : Unit → ℝ} (hc : 0 ≤ c ()) :
    ∀ z0, InBox (famSystem hκ hl γ) (fun _ => γ) z0 →
      ∃ z, IsFlow (famSystem hκ hl γ) c z ∧ z 0 = z0 :=
  fun _ h => flow_exists (famHyp hκ hl hγ0) (fam_flowLip hκ hl hγ0 hc) h

/-- **C-060 item 7, the upper quarter, unconditional.** For the family with gain at least one and
above the fold and rate `c > 0`: a solution starting in the box strictly above the middle state in
both sending and store converges to the upper state. No existence assumption. -/
theorem fam_flow_upper_quarter' (hκ : 0 < κ) (hl : 0 < lam) (hγ : 1 ≤ γ)
    (hD : 4 * lam / κ < (γ - 1) ^ 2) {c : Unit → ℝ} (hc : 0 < c ())
    {z : ℝ → Unit ⊕ Unit → ℝ} (hz : IsFlow (famSystem hκ hl γ) c z)
    (hzb : InBox (famSystem hκ hl γ) (fun _ => γ) (z 0))
    (h1 : eMid κ lam γ < z 0 (Sum.inl ())) (h2 : plainRest κ (eMid κ lam γ) lam < z 0 (Sum.inr ())) :
    Tendsto z atTop (𝓝 (zUp hκ hl γ)) :=
  fam_flow_upper_quarter hκ hl hγ hD hc (fam_hex hκ hl (gamma_pos hκ hl hγ hD) hc.le) hz hzb h1 h2

/-- **C-060 item 7, the lower quarter, unconditional.** A solution starting in the box strictly
below the middle state in both sending and store converges to silence. -/
theorem fam_flow_lower_quarter' (hκ : 0 < κ) (hl : 0 < lam) (hγ : 1 ≤ γ)
    (hD : 4 * lam / κ < (γ - 1) ^ 2) {c : Unit → ℝ} (hc : 0 < c ())
    {z : ℝ → Unit ⊕ Unit → ℝ} (hz : IsFlow (famSystem hκ hl γ) c z)
    (hzb : InBox (famSystem hκ hl γ) (fun _ => γ) (z 0))
    (h1 : z 0 (Sum.inl ()) < eMid κ lam γ) (h2 : z 0 (Sum.inr ()) < plainRest κ (eMid κ lam γ) lam) :
    Tendsto z atTop (𝓝 0) :=
  fam_flow_lower_quarter hκ hl hγ hD hc (fam_hex hκ hl (gamma_pos hκ hl hγ hD) hc.le) hz hzb h1 h2

end Family

/-! ## 8. Statements 4 and 6: C-049's runs -/

section C049

open ObeliskV1.CoupledMemory

/-- For C-049's example (`c049W`) with any rate `τ ≥ 0`, a solution exists from every start in
the box. -/
theorem c049_hex {τ : ℝ} (hτ : 0 ≤ τ) :
    ∀ z0, InBox c049W (fun _ => 3) z0 → ∃ z, IsFlow c049W (fun _ => τ) z ∧ z 0 = z0 :=
  fam_hex one_pos h34 (by norm_num) (c := fun _ => τ) hτ

/-- **C-060 item 8, above the divide, unconditional.** For C-049's example with rate `τ > 0`, a
run whose share starts in `(2/5, 1]` and whose sending starts in `(1/2, 3]` tends to the lit state
`(2/3, 3/2)`. No existence assumption. -/
theorem c049_upper_quarter' {τ : ℝ} (hτ : 0 < τ) {ρ e : ℝ → ℝ} (hrun : IsRun τ ρ e)
    (hρ0 : 2 / 5 < ρ 0) (hρ1 : ρ 0 ≤ 1) (he0 : 1 / 2 < e 0) (he3 : e 0 ≤ 3) :
    Tendsto ρ atTop (𝓝 (2 / 3)) ∧ Tendsto e atTop (𝓝 (3 / 2)) :=
  c049_upper_quarter hτ (c049_hex hτ.le) hrun hρ0 hρ1 he0 he3

/-- **C-060 item 8, below the divide, unconditional.** A run whose share starts in `[0, 2/5)` and
whose sending starts in `[0, 1/2)` tends to silence. -/
theorem c049_lower_quarter' {τ : ℝ} (hτ : 0 < τ) {ρ e : ℝ → ℝ} (hrun : IsRun τ ρ e)
    (hρ0 : 0 ≤ ρ 0) (hρ1 : ρ 0 < 2 / 5) (he0 : 0 ≤ e 0) (he1 : e 0 < 1 / 2) :
    Tendsto ρ atTop (𝓝 0) ∧ Tendsto e atTop (𝓝 0) :=
  c049_lower_quarter hτ (c049_hex hτ.le) hrun hρ0 hρ1 he0 he1

/-- **The converse of `ofRun_isFlow`.** A solution of `c049W` with rate `τ` whose store stays in
`[0, 1]` (where the clamped share and C-049's share agree) is a run of C-049: share the store,
sending the place. -/
theorem isRun_of_flow {τ : ℝ} {z : ℝ → Unit ⊕ Unit → ℝ} (hz : IsFlow c049W (fun _ => τ) z)
    (hmem : ∀ t, 0 ≤ t → 0 ≤ z t (Sum.inr ()) ∧ z t (Sum.inr ()) ≤ 1) :
    IsRun τ (fun t => z t (Sum.inr ())) (fun t => z t (Sum.inl ())) := by
  intro t ht
  obtain ⟨c1, c2⟩ := c049_field τ (z t) (hmem t ht).1 (hmem t ht).2
  refine ⟨?_, ?_⟩
  · rw [← c2]; exact hz t ht (Sum.inr ())
  · rw [← c1]; exact hz t ht (Sum.inl ())

/-- A solution of `c049W` (rate `τ ≥ 0`) that starts in the box with its store at most `1` keeps
its store in `[0, 1]`: above `1` the clamped share is `1` and the store only drains. -/
theorem c049_store_mem {τ : ℝ} (hτ : 0 ≤ τ) {z : ℝ → Unit ⊕ Unit → ℝ}
    (hz : IsFlow c049W (fun _ => τ) z) (h0 : InBox c049W (fun _ => 3) (z 0))
    (h1 : z 0 (Sum.inr ()) ≤ 1) :
    ∀ t, 0 ≤ t → 0 ≤ z t (Sum.inr ()) ∧ z t (Sum.inr ()) ≤ 1 := by
  have H := famHyp one_pos h34 (by norm_num : (0 : ℝ) < 3)
  have hb := flow_inBox (W := c049W) H (fun _ => hτ) hz h0
  have hle := le_of_deriv_nonpos_above (b := 1) (fun t ht => hz t ht (Sum.inr ())) (fun t ht hlt => by
      rw [field_inr]; unfold System.storeRateW storeRate
      have hr : (c049W.P ()).r (storeOf (z t) ()) = 1 := by
        show clamp01 (z t (Sum.inr ())) = 1
        unfold clamp01; rw [min_eq_right hlt.le]; norm_num
      rw [hr, sub_self, mul_zero, zero_mul, zero_sub, neg_nonpos]
      exact mul_nonneg (c049W.P ()).hl.le ((hb t ht).1 (Sum.inr ()))) h1
  exact fun t ht => ⟨(hb t ht).1 (Sum.inr ()), hle t ht⟩

/-- **Statement 6: C-049's runs exist and are unique.** For every rate `τ ≥ 0` and every start
with share in `[0, 1]` and sending in `[0, 3]`, there is a run of C-049 (`IsRun`) from that start;
it keeps its share in `[0, 1]` and its sending in `[0, 3]`; and every run from the same start
equals it at every `t ≥ 0`. -/
theorem c049_run_existsUnique {τ : ℝ} (hτ : 0 ≤ τ) {ρ0 e0 : ℝ} (hρ0 : 0 ≤ ρ0) (hρ1 : ρ0 ≤ 1)
    (he0 : 0 ≤ e0) (he3 : e0 ≤ 3) :
    ∃ ρ e, IsRun τ ρ e ∧ ρ 0 = ρ0 ∧ e 0 = e0 ∧
      (∀ t, 0 ≤ t → 0 ≤ ρ t ∧ ρ t ≤ 1 ∧ 0 ≤ e t ∧ e t ≤ 3) ∧
      ∀ ρ' e', IsRun τ ρ' e' → ρ' 0 = ρ0 → e' 0 = e0 → ∀ t, 0 ≤ t → ρ' t = ρ t ∧ e' t = e t := by
  have H := famHyp one_pos h34 (by norm_num : (0 : ℝ) < 3)
  have L := fam_flowLip one_pos h34 (by norm_num : (0 : ℝ) < 3) (c := fun _ => τ) hτ
  set z0 : Unit ⊕ Unit → ℝ := ofRun (fun _ => ρ0) (fun _ => e0) 0 with hz0def
  have hb0 : InBox c049W (fun _ => 3) z0 := ofRun_inBox hρ0 hρ1 he0 he3
  obtain ⟨z, hz, hz0⟩ := flow_exists (W := c049W) H L hb0
  have hzb : InBox c049W (fun _ => 3) (z 0) := hz0 ▸ hb0
  have hzr : z 0 (Sum.inr ()) = ρ0 := by rw [hz0]; rfl
  have hzl : z 0 (Sum.inl ()) = e0 := by rw [hz0]; rfl
  have hmem := c049_store_mem hτ hz hzb (by rw [hzr]; exact hρ1)
  have hbox := flow_inBox (W := c049W) H (fun _ => hτ) hz hzb
  refine ⟨fun t => z t (Sum.inr ()), fun t => z t (Sum.inl ()), isRun_of_flow hz hmem, hzr, hzl,
    fun t ht => ⟨(hmem t ht).1, (hmem t ht).2, (hbox t ht).1 (Sum.inl ()),
      (hbox t ht).2 (Sum.inl ())⟩, ?_⟩
  intro ρ' e' hrun hρ' he' t ht
  have hf := ofRun_isFlow hτ hrun (hρ' ▸ hρ0) (hρ' ▸ hρ1) (he' ▸ he0)
  have heq : ofRun ρ' e' 0 = z 0 := by
    rw [hz0]; funext i; rcases i with ⟨⟩ | ⟨⟩
    · show e' 0 = e0; exact he'
    · show ρ' 0 = ρ0; exact hρ'
  have := flow_unique (W := c049W) H L hf hz (heq ▸ hzb) heq t ht
  exact ⟨congrFun this (Sum.inr ()), congrFun this (Sum.inl ())⟩

end C049

end

end ObeliskV1.WholeSystemExistence
