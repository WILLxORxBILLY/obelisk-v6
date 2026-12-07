import Mathlib
import ObeliskV6.Analysis.V1.SurfaceBook
import ObeliskV6.Analysis.V1.SurfaceLoop
import ObeliskV6.Analysis.V1.InteriorStore
import ObeliskV6.Analysis.V1.CoupledMemory

/-! **Carried into v6** from obelisk v1 (GitHub `obelisk-theory`), `theory/proofs/lean/Obelisk/WholeSystem.lean` at main `3a067ad6` (contained in obelisk-theory main `6eb1683`); Lean 4.34. Namespace `Obelisk` is renamed `ObeliskV1`; imports point here. Proofs unchanged except local fixes for Lean 4.36 and the Physlib Mathlib. Quotations of the owner inside comments are replaced by a marker; the words stay in the source repository. v1 has its own geometry; nothing here is stated on the primitives of `Obelisk/Primitives.lean`. Record labels (W-, TC-, R-, S-) are v1's. -/


/-!
# The whole system at rest: many places, many patches, each patch's share set by its own store
# (ADDED candidate encoding, adopts nothing)

Agent-written (Claude Code subagent alpha-trion for the session `e13cf057`, 2026-11-12),
**tracker #166**. Brief and results: `records/runs/20261112-whole-system/brief.md`,
`records/runs/20261112-whole-system/RESULTS.md`. In the build root since 2026-11-13 (imported by
`Obelisk.lean` as a module the trunk uses, tracker #211; outside it before): `lake build` builds it,
as does `lake build ObeliskV1.WholeSystem`; axioms in
`check/WholeSystemAxioms.lean`. It imports `SurfaceBook`, `SurfaceLoop`, `InteriorStore` and
`CoupledMemory` and changes none of them.

## Standing of everything here

Every definition is an **ADDED candidate encoding and adopts nothing**. None of the laws is
approved by Will. The tables `K` (how much of a place's sending reaches a patch) and `R` (how much
of what a patch sends back reaches a place), the store law of each patch (`InteriorStore.storeRate`,
C-045, itself unapproved), the places' response `g`, the drive `f`, and the places' relaxation law
(C-049's, the research session's addition) are assumptions of the encoding, stated as hypotheses
where they are used. The only words of Will's this touches are his surface sentence (W-095) that
what the cone does not send back it takes in and that what is taken in changes the interior; the
split of arrivals into a share sent back and the rest taken in is other agents' form. Every theorem
is a research consequence with proof status only. No definition is motivated by Canonicle or any
other application. Nothing here is read as, or measures, activation; no meaning is proposed for any
held item; no law is chosen.

## Before and after, in plain words

Before (C-049): one place and one patch; three resting states (silent, a divide, lit). After: many
places and many patches, each patch's store setting its own share sent back. Whatever the tables,
as long as every patch only hardens and every place answers more when more comes back, the resting
states of the whole are the fixed points of one order-preserving map on the places' sendings; they
always include a least and a greatest, reached by repeating the map from no sending and from the
most sending; memory of the whole (two lasting outcomes under one supply) is exactly the least and
the greatest being different. When the tables do not mix directions, the resting states of the
whole are exactly the free combinations of each direction's: the surface can hold a different
history in each direction.

Encoding tools that are not claims: arrivals below zero are treated as zero inside the map (only
non-negative sendings ever occur at rest, because the response is assumed non-negative); a patch's
resting store under arrivals `I` is chosen by `Classical.choose` from C-045's existence theorem and
is shown to be the only one under hardening.
-/

namespace ObeliskV1.WholeSystem

open Finset Filter Topology Set
open ObeliskV1.InteriorStore

set_option linter.unusedSectionVars false

noncomputable section

/-! ## 0. Order tools (mathematics only)

A monotone map on a box of a conditionally complete lattice that pushes the bottom up and the top
down has a least and a greatest fixed point in the box (Knaster–Tarski, by hand); on finitely many
real coordinates, a continuous such map reaches them by repetition from the bottom and the top
(Kleene). -/

section Lattice

variable {α : Type*} [ConditionallyCompleteLattice α]

/-- The points of the box that the map pushes up. -/
def upSet (Φ : α → α) (lo hi : α) : Set α := {x | lo ≤ x ∧ x ≤ hi ∧ x ≤ Φ x}

/-- The points of the box that the map pushes down. -/
def downSet (Φ : α → α) (lo hi : α) : Set α := {x | lo ≤ x ∧ x ≤ hi ∧ Φ x ≤ x}

/-- The greatest fixed point in the box (shown below). -/
def gfpBox (Φ : α → α) (lo hi : α) : α := sSup (upSet Φ lo hi)

/-- The least fixed point in the box (shown below). -/
def lfpBox (Φ : α → α) (lo hi : α) : α := sInf (downSet Φ lo hi)

variable {Φ : α → α} {lo hi : α}

theorem gfpBox_spec (hΦ : Monotone Φ) (hlo : lo ≤ Φ lo) (hhi : Φ hi ≤ hi) (hle : lo ≤ hi) :
    lo ≤ gfpBox Φ lo hi ∧ gfpBox Φ lo hi ≤ hi ∧ Φ (gfpBox Φ lo hi) = gfpBox Φ lo hi ∧
      ∀ x, lo ≤ x → x ≤ hi → x ≤ Φ x → x ≤ gfpBox Φ lo hi := by
  set P := upSet Φ lo hi
  have hne : P.Nonempty := ⟨lo, le_rfl, hle, hlo⟩
  have hbdd : BddAbove P := ⟨hi, fun x hx => hx.2.1⟩
  have hle_e : ∀ x ∈ P, x ≤ sSup P := fun x hx => le_csSup hbdd hx
  have he_hi : sSup P ≤ hi := csSup_le hne fun x hx => hx.2.1
  have hlo_e : lo ≤ sSup P := hle_e lo ⟨le_rfl, hle, hlo⟩
  have h1 : sSup P ≤ Φ (sSup P) := csSup_le hne fun x hx => hx.2.2.trans (hΦ (hle_e x hx))
  have hΦe : Φ (sSup P) ∈ P := ⟨hlo_e.trans h1, (hΦ he_hi).trans hhi, hΦ h1⟩
  exact ⟨hlo_e, he_hi, le_antisymm (hle_e _ hΦe) h1, fun x h1 h2 h3 => hle_e x ⟨h1, h2, h3⟩⟩

theorem lfpBox_spec (hΦ : Monotone Φ) (hlo : lo ≤ Φ lo) (hhi : Φ hi ≤ hi) (hle : lo ≤ hi) :
    lo ≤ lfpBox Φ lo hi ∧ lfpBox Φ lo hi ≤ hi ∧ Φ (lfpBox Φ lo hi) = lfpBox Φ lo hi ∧
      ∀ x, lo ≤ x → x ≤ hi → Φ x ≤ x → lfpBox Φ lo hi ≤ x := by
  set Q := downSet Φ lo hi
  have hne : Q.Nonempty := ⟨hi, hle, le_rfl, hhi⟩
  have hbdd : BddBelow Q := ⟨lo, fun x hx => hx.1⟩
  have he_le : ∀ x ∈ Q, sInf Q ≤ x := fun x hx => csInf_le hbdd hx
  have hlo_e : lo ≤ sInf Q := le_csInf hne fun x hx => hx.1
  have he_hi : sInf Q ≤ hi := he_le hi ⟨hle, le_rfl, hhi⟩
  have h1 : Φ (sInf Q) ≤ sInf Q := le_csInf hne fun x hx => (hΦ (he_le x hx)).trans hx.2.2
  have hΦe : Φ (sInf Q) ∈ Q := ⟨hlo.trans (hΦ hlo_e), h1.trans he_hi, hΦ h1⟩
  exact ⟨hlo_e, he_hi, le_antisymm h1 (he_le _ hΦe), fun x h1 h2 h3 => he_le x ⟨h1, h2, h3⟩⟩

/-- Every fixed point in the box lies between the least and the greatest. -/
theorem fixed_between (hΦ : Monotone Φ) (hlo : lo ≤ Φ lo) (hhi : Φ hi ≤ hi) (hle : lo ≤ hi)
    {x : α} (h1 : lo ≤ x) (h2 : x ≤ hi) (hx : Φ x = x) :
    lfpBox Φ lo hi ≤ x ∧ x ≤ gfpBox Φ lo hi :=
  ⟨(lfpBox_spec hΦ hlo hhi hle).2.2.2 x h1 h2 hx.le,
    (gfpBox_spec hΦ hlo hhi hle).2.2.2 x h1 h2 hx.ge⟩

/-- **Two fixed points in the box exactly when the least and the greatest differ.** -/
theorem two_fixed_iff (hΦ : Monotone Φ) (hlo : lo ≤ Φ lo) (hhi : Φ hi ≤ hi) (hle : lo ≤ hi) :
    (∃ x y, lo ≤ x ∧ x ≤ hi ∧ lo ≤ y ∧ y ≤ hi ∧ Φ x = x ∧ Φ y = y ∧ x ≠ y) ↔
      lfpBox Φ lo hi ≠ gfpBox Φ lo hi := by
  obtain ⟨l1, l2, l3, -⟩ := lfpBox_spec hΦ hlo hhi hle
  obtain ⟨g1, g2, g3, -⟩ := gfpBox_spec hΦ hlo hhi hle
  constructor
  · rintro ⟨x, y, hx1, hx2, hy1, hy2, hx, hy, hxy⟩ heq
    have a := fixed_between hΦ hlo hhi hle hx1 hx2 hx
    have b := fixed_between hΦ hlo hhi hle hy1 hy2 hy
    rw [heq] at a b
    exact hxy ((le_antisymm a.2 a.1).trans (le_antisymm b.2 b.1).symm)
  · intro h
    exact ⟨_, _, l1, l2, g1, g2, l3, g3, h⟩

end Lattice

section Kleene

variable {X : Type*} [Fintype X] {Φ : (X → ℝ) → (X → ℝ)} {lo hi : X → ℝ}

/-- **Repetition from the bottom reaches the least fixed point** (Kleene), for a continuous
monotone map on finitely many real coordinates that pushes the bottom up and the top down. -/
theorem iterate_bottom_tendsto (hΦ : Monotone Φ) (hc : Continuous Φ) (hlo : lo ≤ Φ lo)
    (hhi : Φ hi ≤ hi) (hle : lo ≤ hi) :
    Tendsto (fun n => Φ^[n] lo) atTop (𝓝 (lfpBox Φ lo hi)) := by
  obtain ⟨l1, l2, l3, l4⟩ := lfpBox_spec hΦ hlo hhi hle
  set u : ℕ → X → ℝ := fun n => Φ^[n] lo
  have hmono : Monotone u := by
    refine monotone_nat_of_le_succ fun n => ?_
    induction n with
    | zero => simpa [u] using hlo
    | succ n ih =>
      show Φ^[n + 1] lo ≤ Φ^[n + 1 + 1] lo
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply' _ (n + 1)]
      exact hΦ ih
  have hbound : ∀ n, u n ≤ lfpBox Φ lo hi := by
    intro n
    induction n with
    | zero => simpa [u] using l1
    | succ n ih =>
      show Φ^[n + 1] lo ≤ _
      rw [Function.iterate_succ_apply', ← l3]
      exact hΦ ih
  have hbdd : BddAbove (range u) := ⟨lfpBox Φ lo hi, by rintro _ ⟨n, rfl⟩; exact hbound n⟩
  have ht : Tendsto u atTop (𝓝 (⨆ n, u n)) := tendsto_atTop_ciSup hmono hbdd
  set L := ⨆ n, u n
  have hL1 : L ≤ lfpBox Φ lo hi := ciSup_le hbound
  have hL0 : lo ≤ L := by
    have := le_ciSup hbdd 0
    simpa [u] using this
  have hfix : Φ L = L := by
    have h1 : Tendsto (fun n => Φ (u n)) atTop (𝓝 (Φ L)) := (hc.tendsto L).comp ht
    have h2 : Tendsto (fun n => Φ (u n)) atTop (𝓝 L) := by
      have : (fun n => Φ (u n)) = fun n => u (n + 1) := by
        funext n; simp only [u]; rw [Function.iterate_succ_apply']
      rw [this]; exact (tendsto_add_atTop_iff_nat 1).2 ht
    exact tendsto_nhds_unique h1 h2
  have hL2 : lfpBox Φ lo hi ≤ L := l4 L hL0 (hL1.trans l2) hfix.le
  rw [le_antisymm hL1 hL2] at ht
  exact ht

/-- **Repetition from the top reaches the greatest fixed point.** -/
theorem iterate_top_tendsto (hΦ : Monotone Φ) (hc : Continuous Φ) (hlo : lo ≤ Φ lo)
    (hhi : Φ hi ≤ hi) (hle : lo ≤ hi) :
    Tendsto (fun n => Φ^[n] hi) atTop (𝓝 (gfpBox Φ lo hi)) := by
  obtain ⟨g1, g2, g3, g4⟩ := gfpBox_spec hΦ hlo hhi hle
  set u : ℕ → X → ℝ := fun n => Φ^[n] hi
  have hanti : Antitone u := by
    refine antitone_nat_of_succ_le fun n => ?_
    induction n with
    | zero => simpa [u] using hhi
    | succ n ih =>
      have := hΦ ih
      simpa only [u, ← Function.iterate_succ_apply'] using this
  have hbound : ∀ n, gfpBox Φ lo hi ≤ u n := by
    intro n
    induction n with
    | zero => simpa [u] using g2
    | succ n ih =>
      show _ ≤ Φ^[n + 1] hi
      rw [Function.iterate_succ_apply', ← g3]
      exact hΦ ih
  have hbdd : BddBelow (range u) := ⟨gfpBox Φ lo hi, by rintro _ ⟨n, rfl⟩; exact hbound n⟩
  have ht : Tendsto u atTop (𝓝 (⨅ n, u n)) := tendsto_atTop_ciInf hanti hbdd
  set L := ⨅ n, u n
  have hL1 : gfpBox Φ lo hi ≤ L := le_ciInf hbound
  have hL0 : L ≤ hi := by
    have := ciInf_le hbdd 0
    simpa [u] using this
  have hfix : Φ L = L := by
    have h1 : Tendsto (fun n => Φ (u n)) atTop (𝓝 (Φ L)) := (hc.tendsto L).comp ht
    have h2 : Tendsto (fun n => Φ (u n)) atTop (𝓝 L) := by
      have : (fun n => Φ (u n)) = fun n => u (n + 1) := by
        funext n; simp only [u]; rw [Function.iterate_succ_apply']
      rw [this]; exact (tendsto_add_atTop_iff_nat 1).2 ht
    exact tendsto_nhds_unique h1 h2
  have hL2 : L ≤ gfpBox Φ lo hi := g4 L (g1.trans hL1) hL0 hfix.ge
  rw [le_antisymm hL2 hL1] at ht
  exact ht

end Kleene

/-- A sum over a finite type equals the sum over a subtype when the terms vanish off it. -/
theorem sum_eq_sum_subtype {β : Type*} [Fintype β] (p : β → Prop) [DecidablePred p] (F : β → ℝ)
    (h : ∀ a, ¬ p a → F a = 0) : ∑ a, F a = ∑ a : Subtype p, F a := by
  rw [← Fintype.sum_subtype_add_sum_subtype p F]
  have : ∑ a : {a // ¬ p a}, F a = 0 := Finset.sum_eq_zero fun a _ => h a a.2
  rw [this, add_zero]

/-! ## 1. One patch of C-045's family, and its resting share as a function of arrivals -/

/-- ADDED candidate encoding, adopts nothing. **A patch of C-045's family with loss**: its store
`σ` follows `InteriorStore.storeRate k I λ r σ = k (1 - r σ) I - λ σ` under arrivals `I`, where
`r σ ∈ [0, 1]` is the share sent back, continuous in the store. Hypothesis: as for
`InteriorStore.storeRate`. Test: under steady arrivals the store relaxes to one value
(`InteriorStore.store_globally_attracting`, under hardening). -/
structure Patch where
  /-- The rate at which what is taken in builds the store. -/
  k : ℝ
  /-- The loss rate of the store. -/
  lam : ℝ
  /-- The share sent back, as a function of the store. -/
  r : ℝ → ℝ
  hk : 0 ≤ k
  hl : 0 < lam
  hc : Continuous r
  h01 : ∀ s, 0 ≤ r s ∧ r s ≤ 1

namespace Patch

variable (P : Patch)

theorem kI_nonneg (I : ℝ) : 0 ≤ P.k * max I 0 := mul_nonneg P.hk (le_max_right _ _)

/-- A resting store under arrivals `I` (treated as `0` when negative: a tool only), chosen from
C-045's existence theorem `InteriorStore.storeRest_exists`. -/
def restStore (I : ℝ) : ℝ :=
  Classical.choose (storeRest_exists P.hc P.h01 (P.kI_nonneg I) P.hl)

theorem restStore_spec (I : ℝ) :
    0 ≤ P.restStore I ∧ P.restStore I ≤ P.k * max I 0 / P.lam ∧
      storeRate P.k (max I 0) P.lam P.r (P.restStore I) = 0 :=
  Classical.choose_spec (storeRest_exists P.hc P.h01 (P.kI_nonneg I) P.hl)

/-- The resting share sent back under arrivals `I`. -/
def restShare (I : ℝ) : ℝ := P.r (P.restStore I)

/-- What the patch sends back at rest under arrivals `I` (`0` for negative arrivals: a tool). -/
def sentBack (I : ℝ) : ℝ := P.restShare I * max I 0

/-- Under hardening the resting store is the only store at rest, for non-negative arrivals. -/
theorem restStore_unique (hr : Monotone P.r) {I σ : ℝ} (hI : 0 ≤ I)
    (hσ : storeRate P.k I P.lam P.r σ = 0) : σ = P.restStore I := by
  have h := (P.restStore_spec I).2.2
  rw [max_eq_left hI] at h
  exact (storeRate_strictAnti hr (mul_nonneg P.hk hI) P.hl).injective (hσ.trans h.symm)

/-- **C-045 item 2 for the resting store: more arrivals, at least as large a resting store**
(from `InteriorStore.storeRest_mono_light`), under hardening. -/
theorem restStore_mono (hr : Monotone P.r) : Monotone P.restStore := by
  intro I I' h
  exact storeRest_mono_light hr P.h01 P.hk (le_max_right I 0) (max_le_max h le_rfl) P.hl
    (P.restStore_spec I).2.2 (P.restStore_spec I').2.2

/-- **The resting share never falls as arrivals rise**, under hardening. -/
theorem restShare_mono (hr : Monotone P.r) : Monotone P.restShare :=
  hr.comp (P.restStore_mono hr)

/-- **What is sent back at rest never falls as arrivals rise**, under hardening. -/
theorem sentBack_mono (hr : Monotone P.r) : Monotone P.sentBack := by
  intro I I' h
  unfold sentBack
  exact mul_le_mul (P.restShare_mono hr h) (max_le_max h le_rfl) (le_max_right _ _)
    (P.h01 _).1

theorem sentBack_nonneg (I : ℝ) : 0 ≤ P.sentBack I :=
  mul_nonneg (P.h01 _).1 (le_max_right _ _)

theorem sentBack_zero : P.sentBack 0 = 0 := by simp [sentBack]

theorem sentBack_of_nonneg {I : ℝ} (hI : 0 ≤ I) : P.sentBack I = P.r (P.restStore I) * I := by
  simp [sentBack, restShare, max_eq_left hI]

/-- The resting store moves by at most `k/λ` times the change in arrivals (under hardening):
`0 ≤ σ' - σ` and `λ (σ' - σ) ≤ k (b - a)` for arrivals `0 ≤ a ≤ b`. -/
theorem rest_gap {hr : Monotone P.r} {a b σ σ' : ℝ} (ha : 0 ≤ a) (hab : a ≤ b)
    (hσ : storeRate P.k a P.lam P.r σ = 0) (hσ' : storeRate P.k b P.lam P.r σ' = 0) :
    σ ≤ σ' ∧ P.lam * (σ' - σ) ≤ P.k * (b - a) := by
  have hle := storeRest_mono_light hr P.h01 P.hk ha hab P.hl hσ hσ'
  refine ⟨hle, ?_⟩
  unfold storeRate at hσ hσ'
  have h1 : P.r σ ≤ P.r σ' := hr hle
  have h2 : 0 ≤ P.r σ := (P.h01 σ).1
  have h3 : P.r σ * a ≤ P.r σ' * b := mul_le_mul h1 hab ha (h2.trans h1)
  nlinarith [mul_le_mul_of_nonneg_left h3 P.hk]

theorem restStore_lip (hr : Monotone P.r) (I I' : ℝ) :
    |P.restStore I - P.restStore I'| ≤ P.k / P.lam * |I - I'| := by
  have hm : |max I 0 - max I' 0| ≤ |I - I'| := abs_max_sub_max_le_abs I I' 0
  have hkl : 0 ≤ P.k / P.lam := div_nonneg P.hk P.hl.le
  have key : ∀ {J J' : ℝ}, max J 0 ≤ max J' 0 →
      |P.restStore J - P.restStore J'| ≤ P.k / P.lam * |max J 0 - max J' 0| := by
    intro J J' hJ
    obtain ⟨h1, h2⟩ := P.rest_gap (hr := hr) (le_max_right J 0) hJ (P.restStore_spec J).2.2
      (P.restStore_spec J').2.2
    rw [abs_sub_comm, abs_of_nonneg (by linarith), abs_sub_comm, abs_of_nonneg (by linarith),
      div_mul_eq_mul_div, le_div_iff₀ P.hl]
    linarith
  rcases le_total (max I 0) (max I' 0) with h | h
  · exact (key h).trans (mul_le_mul_of_nonneg_left hm hkl)
  · rw [abs_sub_comm]
    refine (key h).trans (mul_le_mul_of_nonneg_left ?_ hkl)
    rw [abs_sub_comm]; exact hm

theorem restStore_continuous (hr : Monotone P.r) : Continuous P.restStore := by
  have hkl : 0 ≤ P.k / P.lam := div_nonneg P.hk P.hl.le
  refine (LipschitzWith.of_dist_le_mul (K := Real.toNNReal (P.k / P.lam)) fun I I' => ?_).continuous
  rw [Real.dist_eq, Real.dist_eq, Real.coe_toNNReal _ hkl]
  exact P.restStore_lip hr I I'

theorem sentBack_continuous (hr : Monotone P.r) : Continuous P.sentBack := by
  unfold sentBack restShare
  exact (P.hc.comp (P.restStore_continuous hr)).mul (continuous_id.max continuous_const)

end Patch

/-! ## 2. The joined system -/

/-- ADDED candidate encoding, adopts nothing. **The joined system**: finitely many places `X`
and patches `S`; `K x s`, how much of place `x`'s sending reaches patch `s`; `R s x`, how much of
what patch `s` sends back reaches place `x`; a patch of C-045's family under each patch; a response
`g x` for each place; a drive `f x`. Hypotheses (where used): the tables are non-negative, the
responses non-decreasing (C-044's falling ratio is not assumed). Test: the resting states of the
whole are the fixed points of `sendMap` (`rest_iff`). -/
structure System (X S : Type*) where
  K : X → S → ℝ
  R : S → X → ℝ
  P : S → Patch
  g : X → ℝ → ℝ
  f : X → ℝ

namespace System

variable {X S : Type*} [Fintype X] [Fintype S] (W : System X S)

/-- What arrives at patch `s` from the sendings `e`. -/
def arrivals (e : X → ℝ) (s : S) : ℝ := ∑ x, W.K x s * e x

/-- What returns to place `x` when every patch is at its resting share for what it receives. -/
def returnAt (e : X → ℝ) (x : X) : ℝ := ∑ s, W.R s x * (W.P s).sentBack (W.arrivals e s)

/-- **The one map on sendings**: each place answers what returns to it plus its drive. -/
def sendMap (e : X → ℝ) : X → ℝ := fun x => W.g x (W.returnAt e x + W.f x)

/-- The store law of patch `s` in the joined system: its light is what arrives at it. -/
def storeRateW (e : X → ℝ) (σ : S → ℝ) (s : S) : ℝ :=
  storeRate (W.P s).k (W.arrivals e s) (W.P s).lam (W.P s).r (σ s)

/-- What returns to place `x` at the stores `σ` (not necessarily at rest). -/
def retState (e : X → ℝ) (σ : S → ℝ) (x : X) : ℝ :=
  ∑ s, W.R s x * ((W.P s).r (σ s) * W.arrivals e s)

/-- ADDED candidate encoding, adopts nothing. **How a place moves** (C-049's law, the research
session's addition): it relaxes toward its answer at rate `τ x`. -/
def placeRateW (τ : X → ℝ) (e : X → ℝ) (σ : S → ℝ) (x : X) : ℝ :=
  τ x * (W.g x (W.retState e σ x + W.f x) - e x)

/-- A state of the whole (sendings and stores) **at rest**: every store and every place still. -/
def AtRest (τ : X → ℝ) (e : X → ℝ) (σ : S → ℝ) : Prop :=
  (∀ s, W.storeRateW e σ s = 0) ∧ (∀ x, W.placeRateW τ e σ x = 0)

/-- The standing hypotheses of the encoding (none is a claim): non-negative tables, hardening
patches, non-decreasing responses bounded between `0` and `G`. -/
structure Hyp (G : X → ℝ) : Prop where
  K_nonneg : ∀ x s, 0 ≤ W.K x s
  R_nonneg : ∀ s x, 0 ≤ W.R s x
  hardens : ∀ s, Monotone (W.P s).r
  g_mono : ∀ x, Monotone (W.g x)
  g_nonneg : ∀ x y, 0 ≤ W.g x y
  g_le : ∀ x y, W.g x y ≤ G x

variable {W}

theorem arrivals_nonneg (hK : ∀ x s, 0 ≤ W.K x s) {e : X → ℝ} (he : 0 ≤ e) (s : S) :
    0 ≤ W.arrivals e s :=
  Finset.sum_nonneg fun x _ => mul_nonneg (hK x s) (he x)

theorem arrivals_mono (hK : ∀ x s, 0 ≤ W.K x s) {e e' : X → ℝ} (h : e ≤ e') (s : S) :
    W.arrivals e s ≤ W.arrivals e' s :=
  Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (h x) (hK x s)

theorem retState_rest {hK : ∀ x s, 0 ≤ W.K x s} {e : X → ℝ} (he : 0 ≤ e) (x : X) :
    W.retState e (fun s => (W.P s).restStore (W.arrivals e s)) x = W.returnAt e x := by
  unfold retState returnAt
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [(W.P s).sentBack_of_nonneg (arrivals_nonneg hK he s)]

/-- **Statement 1: the rests of the whole are exactly the fixed points of one map on sendings.**
Hypotheses: `K ≥ 0`, every patch hardens (so each store has one resting level per arrival),
every response is non-negative, every place's rate `τ x` is non-zero. A state `(e, σ)` is at rest
exactly when every store is at its resting level for what arrives at it and `e = sendMap e`. -/
theorem rest_iff (hK : ∀ x s, 0 ≤ W.K x s) (hr : ∀ s, Monotone (W.P s).r)
    (hg0 : ∀ x y, 0 ≤ W.g x y) {τ : X → ℝ} (hτ : ∀ x, τ x ≠ 0) (e : X → ℝ) (σ : S → ℝ) :
    W.AtRest τ e σ ↔
      (∀ s, σ s = (W.P s).restStore (W.arrivals e s)) ∧ W.sendMap e = e := by
  constructor
  · rintro ⟨hs, hp⟩
    have hge : ∀ x, W.g x (W.retState e σ x + W.f x) = e x := fun x => by
      have := (mul_eq_zero.1 (hp x)).resolve_left (hτ x); linarith
    have he : 0 ≤ e := fun x => (hge x) ▸ hg0 x _
    have hσ : ∀ s, σ s = (W.P s).restStore (W.arrivals e s) := fun s =>
      (W.P s).restStore_unique (hr s) (arrivals_nonneg hK he s) (hs s)
    refine ⟨hσ, funext fun x => ?_⟩
    have : σ = fun s => (W.P s).restStore (W.arrivals e s) := funext hσ
    rw [← hge x, this, retState_rest (hK := hK) he]
    rfl
  · rintro ⟨hσ, hfix⟩
    have he : 0 ≤ e := fun x => by rw [← hfix]; exact hg0 x _
    have hσ' : σ = fun s => (W.P s).restStore (W.arrivals e s) := funext hσ
    refine ⟨fun s => ?_, fun x => ?_⟩
    · have h := ((W.P s).restStore_spec (W.arrivals e s)).2.2
      rw [max_eq_left (arrivals_nonneg hK he s)] at h
      unfold storeRateW; rw [hσ s]; exact h
    · unfold placeRateW
      rw [hσ', retState_rest (hK := hK) he]
      have : W.g x (W.returnAt e x + W.f x) = e x := congrFun hfix x
      rw [this, sub_self, mul_zero]

/-- **Statement 2: for patches that harden, more sending gives more return at every place.** -/
theorem returnAt_mono (hK : ∀ x s, 0 ≤ W.K x s) (hR : ∀ s x, 0 ≤ W.R s x)
    (hr : ∀ s, Monotone (W.P s).r) {e e' : X → ℝ} (h : e ≤ e') (x : X) :
    W.returnAt e x ≤ W.returnAt e' x :=
  Finset.sum_le_sum fun s _ => mul_le_mul_of_nonneg_left
    ((W.P s).sentBack_mono (hr s) (arrivals_mono hK h s)) (hR s x)

/-- **Statement 2: the map on sendings is order-preserving** (responses non-decreasing). -/
theorem sendMap_mono (hK : ∀ x s, 0 ≤ W.K x s) (hR : ∀ s x, 0 ≤ W.R s x)
    (hr : ∀ s, Monotone (W.P s).r) (hg : ∀ x, Monotone (W.g x)) : Monotone W.sendMap :=
  fun _ _ h x => hg x (by linarith [returnAt_mono hK hR hr h x])

theorem sendMap_continuous (hr : ∀ s, Monotone (W.P s).r) (hgc : ∀ x, Continuous (W.g x)) :
    Continuous W.sendMap := by
  refine continuous_pi fun x => (hgc x).comp ?_
  refine Continuous.add ?_ continuous_const
  refine continuous_finsetSum _ fun s _ => continuous_const.mul ?_
  refine ((W.P s).sentBack_continuous (hr s)).comp ?_
  exact continuous_finsetSum _ fun y _ => continuous_const.mul (continuous_apply y)

/-! ## 3. Least and greatest resting states on the box `0 ≤ e ≤ G` -/

variable {G : X → ℝ}

theorem bot_le_map (H : W.Hyp G) : (0 : X → ℝ) ≤ W.sendMap 0 := fun x => H.g_nonneg x _

theorem map_le_top (H : W.Hyp G) : W.sendMap G ≤ G := fun x => H.g_le x _

theorem bot_le_top (H : W.Hyp G) : (0 : X → ℝ) ≤ G := fun x => (H.g_nonneg x 0).trans (H.g_le x 0)

theorem Hyp.mono (H : W.Hyp G) : Monotone W.sendMap :=
  sendMap_mono H.K_nonneg H.R_nonneg H.hardens H.g_mono

/-- The least resting sending pattern. -/
def least (W : System X S) (G : X → ℝ) : X → ℝ := lfpBox W.sendMap 0 G

/-- The greatest resting sending pattern. -/
def greatest (W : System X S) (G : X → ℝ) : X → ℝ := gfpBox W.sendMap 0 G

/-- Every fixed point of the map lies in the box. -/
theorem fixed_in_box (H : W.Hyp G) {e : X → ℝ} (he : W.sendMap e = e) : 0 ≤ e ∧ e ≤ G :=
  ⟨fun x => by rw [← he]; exact H.g_nonneg x _, fun x => by rw [← he]; exact H.g_le x _⟩

/-- **Statement 3: the resting states have a least and a greatest member.** Both are fixed
points, and every fixed point lies between them. -/
theorem least_greatest (H : W.Hyp G) :
    W.sendMap (W.least G) = W.least G ∧ W.sendMap (W.greatest G) = W.greatest G ∧
      ∀ e, W.sendMap e = e → W.least G ≤ e ∧ e ≤ W.greatest G := by
  refine ⟨(lfpBox_spec H.mono (bot_le_map H) (map_le_top H) (bot_le_top H)).2.2.1,
    (gfpBox_spec H.mono (bot_le_map H) (map_le_top H) (bot_le_top H)).2.2.1, fun e he => ?_⟩
  obtain ⟨h1, h2⟩ := fixed_in_box H he
  exact fixed_between H.mono (bot_le_map H) (map_le_top H) (bot_le_top H) h1 h2 he

/-- **Statement 3, reached by iteration from the bottom** (needs each response continuous). -/
theorem iterate_to_least (H : W.Hyp G) (hgc : ∀ x, Continuous (W.g x)) :
    Tendsto (fun n => W.sendMap^[n] 0) atTop (𝓝 (W.least G)) :=
  iterate_bottom_tendsto H.mono (sendMap_continuous H.hardens hgc) (bot_le_map H) (map_le_top H)
    (bot_le_top H)

/-- **Statement 3, reached by iteration from the top** (needs each response continuous). -/
theorem iterate_to_greatest (H : W.Hyp G) (hgc : ∀ x, Continuous (W.g x)) :
    Tendsto (fun n => W.sendMap^[n] G) atTop (𝓝 (W.greatest G)) :=
  iterate_top_tendsto H.mono (sendMap_continuous H.hardens hgc) (bot_le_map H) (map_le_top H)
    (bot_le_top H)

theorem returnAt_zero (x : X) : W.returnAt 0 x = 0 := by
  unfold returnAt arrivals
  simp [Patch.sentBack_zero]

/-- **Statement 3: with no drive and responses that are silent at zero, the least is silence.** -/
theorem least_eq_zero (H : W.Hyp G) (hf : W.f = 0) (hg00 : ∀ x, W.g x 0 = 0) :
    W.least G = 0 := by
  have hfix : W.sendMap 0 = 0 := funext fun x => by
    simp [sendMap, returnAt_zero, hf, hg00]
  exact le_antisymm ((least_greatest H).2.2 0 hfix).1 (lfpBox_spec H.mono (bot_le_map H)
    (map_le_top H) (bot_le_top H)).1

/-! ## 4. Memory of the whole -/

/-- **Statement 4: two different resting sending patterns for the same supply exist exactly when
the least and the greatest differ.** -/
theorem memory_iff (H : W.Hyp G) :
    (∃ e e', W.sendMap e = e ∧ W.sendMap e' = e' ∧ e ≠ e') ↔ W.least G ≠ W.greatest G := by
  show _ ↔ lfpBox W.sendMap 0 G ≠ gfpBox W.sendMap 0 G
  rw [← two_fixed_iff H.mono (bot_le_map H) (map_le_top H) (bot_le_top H)]
  constructor
  · rintro ⟨e, e', he, he', hne⟩
    exact ⟨e, e', (fixed_in_box H he).1, (fixed_in_box H he).2, (fixed_in_box H he').1,
      (fixed_in_box H he').2, he, he', hne⟩
  · rintro ⟨e, e', -, -, -, -, he, he', hne⟩
    exact ⟨e, e', he, he', hne⟩

/-- **Statement 4 in terms of the whole state**: two different resting states of the whole
(sendings and stores) exist exactly when the least and the greatest differ. -/
theorem memory_iff_rests (H : W.Hyp G) {τ : X → ℝ} (hτ : ∀ x, τ x ≠ 0) :
    (∃ e σ e' σ', W.AtRest τ e σ ∧ W.AtRest τ e' σ' ∧ (e, σ) ≠ (e', σ')) ↔
      W.least G ≠ W.greatest G := by
  rw [← memory_iff H]
  have R := rest_iff H.K_nonneg H.hardens H.g_nonneg hτ
  constructor
  · rintro ⟨e, σ, e', σ', h, h', hne⟩
    obtain ⟨hσ, he⟩ := (R e σ).1 h
    obtain ⟨hσ', he'⟩ := (R e' σ').1 h'
    refine ⟨e, e', he, he', fun heq => hne ?_⟩
    subst heq
    rw [Prod.mk.injEq]
    exact ⟨rfl, funext fun s => (hσ s).trans (hσ' s).symm⟩
  · rintro ⟨e, e', he, he', hne⟩
    refine ⟨e, _, e', _, (R e _).2 ⟨fun s => rfl, he⟩, (R e' _).2 ⟨fun s => rfl, he'⟩, ?_⟩
    intro h; exact hne (Prod.mk.inj h).1

/-- **Statement 4, usable form: the greatest is not silence exactly when some non-negative,
non-zero sending pattern is returned at least as large as itself by the map.** -/
theorem greatest_ne_zero_iff (H : W.Hyp G) :
    W.greatest G ≠ 0 ↔ ∃ v : X → ℝ, v ≠ 0 ∧ 0 ≤ v ∧ v ≤ W.sendMap v := by
  obtain ⟨g1, g2, g3, g4⟩ := gfpBox_spec H.mono (bot_le_map H) (map_le_top H) (bot_le_top H)
  constructor
  · intro h; exact ⟨_, h, g1, g3.ge⟩
  · rintro ⟨v, hv, hv0, hvΦ⟩ hz
    have hvG : v ≤ G := hvΦ.trans fun x => H.g_le x _
    have := g4 v hv0 hvG hvΦ
    exact hv (le_antisymm (hz ▸ this) hv0)

/-- **Statement 4 without drive: memory exactly when some non-zero non-negative pattern is
returned at least as large as itself** (with responses silent at zero, the least is silence). -/
theorem memory_iff_undriven (H : W.Hyp G) (hf : W.f = 0) (hg00 : ∀ x, W.g x 0 = 0) :
    (∃ e e', W.sendMap e = e ∧ W.sendMap e' = e' ∧ e ≠ e') ↔
      ∃ v : X → ℝ, v ≠ 0 ∧ 0 ≤ v ∧ v ≤ W.sendMap v := by
  rw [memory_iff H, least_eq_zero H hf hg00, ← greatest_ne_zero_iff H, ne_comm]

/-! ## 5. Runs keep order: the joined rates are cooperative

The joined rates (stores by `storeRateW`, places by `placeRateW`) satisfy the Kamke condition on
non-negative sendings: raising any coordinate other than `i` never lowers the rate of `i`. The
bottom of the box is pushed up and the top pushed down. The comparison theorem for cooperative
systems (Kamke–Müller) that turns this into "runs keep order" is **not** proved here. -/

/-- Kamke condition, store coordinates: with the store at `s` equal, more sending never lowers
its rate (`K ≥ 0`; no sign of sendings needed). -/
theorem kamke_store (hK : ∀ x s, 0 ≤ W.K x s) {e e' : X → ℝ} {σ σ' : S → ℝ} (he : e ≤ e')
    (s : S) (hs : σ s = σ' s) : W.storeRateW e σ s ≤ W.storeRateW e' σ' s := by
  unfold storeRateW storeRate
  rw [hs]
  have h1 : 0 ≤ (W.P s).k * (1 - (W.P s).r (σ' s)) :=
    mul_nonneg (W.P s).hk (by linarith [((W.P s).h01 (σ' s)).2])
  nlinarith [mul_le_mul_of_nonneg_left (arrivals_mono hK he s) h1]

/-- Kamke condition, place coordinates: with the sending at `x` equal, more sending elsewhere
and larger stores never lower its rate (`K, R ≥ 0`, hardening, responses non-decreasing,
non-negative sendings, `τ x ≥ 0`). -/
theorem kamke_place (hK : ∀ x s, 0 ≤ W.K x s) (hR : ∀ s x, 0 ≤ W.R s x)
    (hr : ∀ s, Monotone (W.P s).r) (hg : ∀ x, Monotone (W.g x)) {τ : X → ℝ}
    {e e' : X → ℝ} {σ σ' : S → ℝ} (he0 : 0 ≤ e) (he : e ≤ e') (hσ : σ ≤ σ') (x : X)
    (hτ : 0 ≤ τ x) (hx : e x = e' x) : W.placeRateW τ e σ x ≤ W.placeRateW τ e' σ' x := by
  unfold placeRateW
  rw [hx]
  have hret : W.retState e σ x ≤ W.retState e' σ' x := by
    refine Finset.sum_le_sum fun s _ => mul_le_mul_of_nonneg_left ?_ (hR s x)
    exact mul_le_mul (hr s (hσ s)) (arrivals_mono hK he s) (arrivals_nonneg hK he0 s)
      ((W.P s).h01 _).1
  have := hg x (by linarith : W.retState e σ x + W.f x ≤ W.retState e' σ' x + W.f x)
  exact mul_le_mul_of_nonneg_left (by linarith) hτ

/-- The bottom of the box (no sending, empty stores) is pushed up (`τ ≥ 0`, responses ≥ 0). -/
theorem bottom_pushed_up (H : W.Hyp G) {τ : X → ℝ} (hτ : ∀ x, 0 ≤ τ x) :
    (∀ s, 0 ≤ W.storeRateW 0 0 s) ∧ (∀ x, 0 ≤ W.placeRateW τ 0 0 x) := by
  refine ⟨fun s => ?_, fun x => ?_⟩
  · simp [storeRateW, storeRate, arrivals]
  · unfold placeRateW
    exact mul_nonneg (hτ x) (by simpa using H.g_nonneg x _)

/-- The stores' top: `k I / λ` under the top sending. -/
def topStore (W : System X S) (G : X → ℝ) (s : S) : ℝ :=
  (W.P s).k * W.arrivals G s / (W.P s).lam

/-- The top of the box (the bound `G` on sendings and the stores `k I(G)/λ`) is pushed down. -/
theorem top_pushed_down (H : W.Hyp G) {τ : X → ℝ} (hτ : ∀ x, 0 ≤ τ x) :
    (∀ s, W.storeRateW G (W.topStore G) s ≤ 0) ∧ (∀ x, W.placeRateW τ G (W.topStore G) x ≤ 0) := by
  refine ⟨fun s => ?_, fun x => ?_⟩
  · unfold storeRateW storeRate topStore
    have hI := arrivals_nonneg H.K_nonneg (bot_le_top H) s
    have hl := (W.P s).hl
    have e1 : (W.P s).lam * ((W.P s).k * W.arrivals G s / (W.P s).lam) =
        (W.P s).k * W.arrivals G s := by field_simp
    rw [e1]
    have := mul_nonneg (mul_nonneg (W.P s).hk ((W.P s).h01
      ((W.P s).k * W.arrivals G s / (W.P s).lam)).1) hI
    nlinarith
  · unfold placeRateW
    exact mul_nonpos_of_nonneg_of_nonpos (hτ x) (by linarith [H.g_le x (W.retState G
      (W.topStore G) x + W.f x)])

/-! ## 6. Directions decouple -/

section Directions

variable {D : Type*} [DecidableEq D] (dX : X → D) (dS : S → D)

/-- The tables respect directions: a place's sending reaches only patches of its own direction,
and a patch returns only to places of its own direction (C-041 item 5 says this of the cast for
places below the height of A; the apex is excluded there). -/
def RespectsDirections (W : System X S) : Prop :=
  (∀ x s, dX x ≠ dS s → W.K x s = 0) ∧ (∀ s x, dS s ≠ dX x → W.R s x = 0)

/-- The subsystem of one direction: its places, its patches, the restricted tables. -/
def sub (W : System X S) (δ : D) : System {x // dX x = δ} {s // dS s = δ} where
  K x s := W.K x.1 s.1
  R s x := W.R s.1 x.1
  P s := W.P s.1
  g x := W.g x.1
  f x := W.f x.1

theorem sendMap_sub (h : RespectsDirections dX dS W) (e : X → ℝ) {δ : D} (x : X)
    (hx : dX x = δ) :
    W.sendMap e x = (sub dX dS W δ).sendMap (fun y => e y.1) ⟨x, hx⟩ := by
  subst hx
  unfold sendMap returnAt
  simp only [sub]
  congr 2
  rw [sum_eq_sum_subtype (fun s => dS s = dX x)]
  · refine Finset.sum_congr rfl fun s _ => ?_
    congr 2
    unfold arrivals
    rw [sum_eq_sum_subtype (fun y => dX y = dX x)]
    intro y hy
    rw [h.1 y s.1 (fun h' => hy (h'.trans s.2)), zero_mul]
  · intro s hs
    rw [h.2 s x hs, zero_mul]

/-- **Statement 6: the map is a product over directions.** A sending pattern is a rest of the
whole exactly when its restriction to each direction is a rest of that direction. -/
theorem fixed_iff_sub (h : RespectsDirections dX dS W) (e : X → ℝ) :
    W.sendMap e = e ↔ ∀ δ, (sub dX dS W δ).sendMap (fun y => e y.1) = fun y => e y.1 := by
  constructor
  · intro hfix δ
    funext ⟨y, hy⟩
    rw [← sendMap_sub dX dS h e y hy]
    exact congrFun hfix y
  · intro H
    funext x
    rw [sendMap_sub dX dS h e x rfl]
    exact congrFun (H (dX x)) ⟨x, rfl⟩

/-- **Statement 6: the rests of the whole are exactly the combinations of each direction's.** -/
def restsEquiv (h : RespectsDirections dX dS W) :
    {e : X → ℝ // W.sendMap e = e} ≃
      ((δ : D) → {u : {x // dX x = δ} → ℝ // (sub dX dS W δ).sendMap u = u}) where
  toFun e δ := ⟨fun y => e.1 y.1, (fixed_iff_sub dX dS h e.1).1 e.2 δ⟩
  invFun u := ⟨fun x => (u (dX x)).1 ⟨x, rfl⟩, by
    refine (fixed_iff_sub dX dS h _).2 fun δ => ?_
    have : (fun y : {x // dX x = δ} => (u (dX y.1)).1 ⟨y.1, rfl⟩) = (u δ).1 := by
      funext ⟨y, hy⟩; subst hy; rfl
    rw [this]; exact (u δ).2⟩
  left_inv e := rfl
  right_inv u := by
    funext δ
    apply Subtype.ext
    funext ⟨y, hy⟩
    subst hy
    rfl

/-- **Statement 6, counting**: the number of rests of the whole is the product of the numbers of
each direction's (as cardinals; `0` if any is infinite). -/
theorem card_rests [Fintype D] (h : RespectsDirections dX dS W) :
    Nat.card {e : X → ℝ // W.sendMap e = e} =
      ∏ δ, Nat.card {u : {x // dX x = δ} → ℝ // (sub dX dS W δ).sendMap u = u} := by
  rw [Nat.card_congr (restsEquiv dX dS h), Nat.card_pi]

/-- With `m` directions each having exactly `n` rests, the whole has `n ^ m`. -/
theorem card_rests_pow [Fintype D] (h : RespectsDirections dX dS W) (n : ℕ)
    (hn : ∀ δ, Nat.card {u : {x // dX x = δ} → ℝ // (sub dX dS W δ).sendMap u = u} = n) :
    Nat.card {e : X → ℝ // W.sendMap e = e} = n ^ Fintype.card D := by
  rw [card_rests dX dS h, Finset.prod_congr rfl (fun δ _ => hn δ), Finset.prod_const,
    Finset.card_univ]

end Directions

/-! ## 7. The ledger for the joined system

`SurfaceBook.Book` fits the surface and the stores without change, with the store booked in the
units `σ / k` (for `k > 0`) and its loss `λ σ / k`. It does not fit the places without an
addition: the book's place holds an amount and is debited its cast, while the places of C-049 are
described by a sending that relaxes toward an answer. What has to be added is a law for what each
place holds (its supply and its dissipation); here they are left as free inputs of the book. -/

/-- ADDED candidate encoding, adopts nothing. The book of the joined system at sendings `e` and
stores `σ`, with the places' supply and dissipation left as inputs. -/
def book (W : System X S) (e : X → ℝ) (σ : S → ℝ) (supply lossPlace : X → ℝ) :
    SurfaceBook.Book X S where
  inShare := W.K
  outShare := W.R
  cast := e
  back s := (W.P s).r (σ s) * W.arrivals e s
  taken s := (1 - (W.P s).r (σ s)) * W.arrivals e s
  own _ := 0
  supply := supply
  lossPlace := lossPlace
  lossStore s := (W.P s).lam * σ s / (W.P s).k

variable (e : X → ℝ) (σ : S → ℝ) (supply lossPlace : X → ℝ)

theorem book_arriving (s : S) : (W.book e σ supply lossPlace).arriving s = W.arrivals e s := rfl

/-- **Statement 7: the surface line holds** in the book of the joined system. -/
theorem book_surfaceLine : (W.book e σ supply lossPlace).SurfaceLine := fun s => by
  show _ * _ + _ * _ = W.arrivals e s
  ring

/-- What returns to each place in the book is what returns in the joined system. -/
theorem book_returned (x : X) : (W.book e σ supply lossPlace).returned x = W.retState e σ x := by
  simp [SurfaceBook.Book.returned, book, retState]

/-- The store's rate in the book is the joined store law divided by `k` (for `k > 0`). -/
theorem book_storeRate (s : S) (hk : 0 < (W.P s).k) :
    (W.book e σ supply lossPlace).storeRate s = W.storeRateW e σ s / (W.P s).k := by
  simp only [SurfaceBook.Book.storeRate, book, storeRateW, storeRate]
  field_simp
  ring

/-- **Statement 7: the ledger balances** for the joined system (`SurfaceBook.book_balance`). -/
theorem book_balances :
    (W.book e σ supply lossPlace).totalRate =
      (W.book e σ supply lossPlace).totalSupply - (W.book e σ supply lossPlace).losses :=
  SurfaceBook.Book.book_balance _ (book_surfaceLine e σ supply lossPlace)

/-- **At a rest of the whole, the stores are still in the book**, and if the places' holdings are
still too (the added assumption the encoding does not supply), supply equals losses. -/
theorem rest_supply_eq_losses {τ : X → ℝ} (hrest : W.AtRest τ e σ)
    (hk : ∀ s, 0 < (W.P s).k)
    (hplace : ∀ x, (W.book e σ supply lossPlace).placeRate x = 0) :
    (∀ s, (W.book e σ supply lossPlace).storeRate s = 0) ∧
      (W.book e σ supply lossPlace).totalSupply = (W.book e σ supply lossPlace).losses := by
  have hs : ∀ s, (W.book e σ supply lossPlace).storeRate s = 0 := fun s => by
    rw [book_storeRate e σ supply lossPlace s (hk s), hrest.1 s, zero_div]
  refine ⟨hs, ?_⟩
  have h := book_balances (W := W) e σ supply lossPlace
  have h0 : (W.book e σ supply lossPlace).totalRate = 0 := by
    simp only [SurfaceBook.Book.totalRate, hs, hplace, Finset.sum_const_zero, add_zero]
  linarith

end System

/-! ## 8. C-049's example is the one-place, one-patch case -/

section Example

open ObeliskV1.CoupledMemory

/-- The share clamped to `[0, 1]`: C-049's patch has the store equal to its share; clamping is a
tool so that `r` has values in `[0, 1]` everywhere, and changes nothing on `[0, 1]`. -/
def clamp01 (s : ℝ) : ℝ := max 0 (min s 1)

theorem clamp01_of_mem {s : ℝ} (h0 : 0 ≤ s) (h1 : s ≤ 1) : clamp01 s = s := by
  unfold clamp01; rw [min_eq_left h1, max_eq_right h0]

theorem clamp01_monotone : Monotone clamp01 :=
  fun _ _ h => max_le_max le_rfl (min_le_min h le_rfl)

/-- C-049's patch: `InteriorStore.plainRate` with `κ = 1`, `λ = 3/4`, share = store. -/
def memPatch : Patch where
  k := 1
  lam := 3 / 4
  r := clamp01
  hk := zero_le_one
  hl := by norm_num
  hc := continuous_const.max (continuous_id.min continuous_const)
  h01 _ := ⟨le_max_left _ _, max_le zero_le_one (min_le_right _ _)⟩

/-- C-049's example as a joined system: one place, one patch, everything sent reaches the patch,
everything sent back returns, the place answers `answer 3`, no drive. -/
def memSystem : System Unit Unit where
  K _ _ := 1
  R _ _ := 1
  P _ := memPatch
  g _ := answer 3
  f _ := 0

theorem answer_monotone : Monotone (answer 3) :=
  fun _ _ h => mul_le_mul_of_nonneg_left (hypHard_monotone one_pos h) (by norm_num)

theorem memHyp : memSystem.Hyp (fun _ => 3) where
  K_nonneg _ _ := zero_le_one
  R_nonneg _ _ := zero_le_one
  hardens _ := clamp01_monotone
  g_mono _ := answer_monotone
  g_nonneg _ y := answer_nonneg (by norm_num) y
  g_le _ y := (answer_lt (by norm_num) y).le

theorem memPatch_restStore {I : ℝ} (hI : 0 ≤ I) : memPatch.restStore I = plainRest 1 I (3 / 4) := by
  have hpos : 0 < 1 * I + 3 / 4 := by linarith
  obtain ⟨h0, h1⟩ := plainRest_mem (by linarith : (0 : ℝ) ≤ 1 * I) (by norm_num) hpos
  symm
  refine memPatch.restStore_unique clamp01_monotone hI ?_
  show storeRate 1 I (3 / 4) clamp01 (plainRest 1 I (3 / 4)) = 0
  have : storeRate 1 I (3 / 4) clamp01 (plainRest 1 I (3 / 4)) =
      plainRate 1 I (3 / 4) (plainRest 1 I (3 / 4)) := by
    unfold storeRate plainRate; rw [clamp01_of_mem h0 h1]
  rw [this, plain_rest_iff hpos]

theorem mem_sendMap {e : Unit → ℝ} (he : 0 ≤ e ()) :
    memSystem.sendMap e () = answer 3 (plainRest 1 (e ()) (3 / 4) * e ()) := by
  have harr : memSystem.arrivals e () = e () := by
    simp [System.arrivals, memSystem]
  have hp := plainRest_mem (by linarith : (0 : ℝ) ≤ 1 * e ()) (by norm_num : (0 : ℝ) ≤ 3 / 4)
    (by linarith)
  simp only [System.sendMap, System.returnAt, harr]
  simp only [memSystem, Finset.univ_unique, Finset.sum_singleton, one_mul, add_zero]
  rw [memPatch.sentBack_of_nonneg he, memPatch_restStore he]
  show answer 3 (clamp01 (plainRest 1 (e ()) (3 / 4)) * e ()) = _
  rw [clamp01_of_mem hp.1 hp.2]

theorem fixed_unit {e : Unit → ℝ} : memSystem.sendMap e = e ↔ memSystem.sendMap e () = e () :=
  ⟨fun h => congrFun h (), fun h => funext fun u => by cases u; exact h⟩

/-- **Statement 8: the joined map of C-049's example has exactly the three rests 0, 1/2, 3/2.** -/
theorem mem_fixed_iff (e : Unit → ℝ) :
    memSystem.sendMap e = e ↔ e () = 0 ∨ e () = 1 / 2 ∨ e () = 3 / 2 := by
  rw [fixed_unit]
  constructor
  · intro h
    have he : 0 ≤ e () := by rw [← h]; exact answer_nonneg (by norm_num) _
    rw [mem_sendMap he] at h
    set ρ := plainRest 1 (e ()) (3 / 4)
    have h1 : patchE ρ (e ()) = 0 := by
      unfold patchE; exact (plain_rest_iff (by linarith)).2 rfl
    have h2 : placeE ρ (e ()) = 0 := by unfold placeE; linarith
    rcases (example_rest_iff ρ (e ())).1 ⟨h1, h2⟩ with ⟨-, h⟩ | ⟨-, h⟩ | ⟨-, h⟩
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)
  · intro h
    have key : ∀ c : ℝ, e () = c → 0 ≤ c → placeE (plainRest 1 c (3 / 4)) c = 0 →
        memSystem.sendMap e () = e () := by
      intro c hc hc0 hp
      rw [mem_sendMap (hc ▸ hc0), hc]; unfold placeE at hp; linarith
    rcases h with h | h | h
    · refine key 0 h le_rfl ?_
      have := (example_rest_iff 0 0).2 (Or.inl ⟨rfl, rfl⟩)
      simpa [plainRest] using this.2
    · refine key (1 / 2) h (by norm_num) ?_
      have e1 : plainRest 1 (1 / 2) (3 / 4) = 2 / 5 := by norm_num [plainRest]
      rw [e1]
      exact ((example_rest_iff (2 / 5) (1 / 2)).2 (Or.inr (Or.inl ⟨rfl, rfl⟩))).2
    · refine key (3 / 2) h (by norm_num) ?_
      have e1 : plainRest 1 (3 / 2) (3 / 4) = 2 / 3 := by norm_num [plainRest]
      rw [e1]
      exact ((example_rest_iff (2 / 3) (3 / 2)).2 (Or.inr (Or.inr ⟨rfl, rfl⟩))).2

/-- **Statement 8: the least rest is silent.** -/
theorem mem_least : memSystem.least (fun _ => 3) = 0 :=
  System.least_eq_zero memHyp rfl fun _ => by simp [memSystem, answer_of_nonpos]

/-- **Statement 8: the greatest rest is lit** (`e = 3/2`). -/
theorem mem_greatest : memSystem.greatest (fun _ => 3) = fun _ => 3 / 2 := by
  obtain ⟨-, hg, hall⟩ := System.least_greatest memHyp
  have hlit : memSystem.sendMap (fun _ => (3 / 2 : ℝ)) = fun _ => 3 / 2 :=
    (mem_fixed_iff _).2 (Or.inr (Or.inr rfl))
  have hge : (3 / 2 : ℝ) ≤ memSystem.greatest (fun _ => 3) () := (hall _ hlit).2 ()
  funext u
  cases u
  rcases (mem_fixed_iff _).1 hg with h | h | h <;> [linarith; linarith; exact h]

/-- **Statement 8: C-049's example has memory as a whole system.** -/
theorem mem_memory : memSystem.least (fun _ => 3) ≠ memSystem.greatest (fun _ => 3) := by
  rw [mem_least, mem_greatest]
  intro h
  have := congrFun h ()
  norm_num at this

/-- **Statement 8: the joined laws are C-049's laws** (for a share in `[0, 1]`): the store law is
`CoupledMemory.patchE` and the place law is `CoupledMemory.placeRate`. -/
theorem mem_laws (τ : ℝ) (e : Unit → ℝ) (σ : Unit → ℝ) (h0 : 0 ≤ σ ()) (h1 : σ () ≤ 1) :
    memSystem.storeRateW e σ () = patchE (σ ()) (e ()) ∧
      memSystem.placeRateW (fun _ => τ) e σ () = CoupledMemory.placeRate τ 3 (σ ()) (e ()) := by
  have harr : memSystem.arrivals e () = e () := by
    simp [System.arrivals, memSystem]
  constructor
  · simp only [System.storeRateW, harr]
    show storeRate 1 (e ()) (3 / 4) clamp01 (σ ()) = _
    unfold storeRate patchE plainRate; rw [clamp01_of_mem h0 h1]
  · simp only [System.placeRateW, System.retState, harr]
    simp only [memSystem, Finset.univ_unique, Finset.sum_singleton, one_mul, add_zero]
    show τ * (answer 3 (clamp01 (σ ()) * e ()) - e ()) = _
    rw [clamp01_of_mem h0 h1]; rfl

/-- **Statement 8: the rests of the joined example are exactly C-049's three**, for any `τ ≠ 0`. -/
theorem mem_rest_iff {τ : ℝ} (hτ : τ ≠ 0) (e σ : Unit → ℝ) :
    memSystem.AtRest (fun _ => τ) e σ ↔
      (σ () = 0 ∧ e () = 0) ∨ (σ () = 2 / 5 ∧ e () = 1 / 2) ∨ (σ () = 2 / 3 ∧ e () = 3 / 2) := by
  rw [System.rest_iff memHyp.K_nonneg memHyp.hardens memHyp.g_nonneg (fun _ => hτ)]
  have harr : memSystem.arrivals e () = e () := by
    simp [System.arrivals, memSystem]
  have hσ : (∀ s, σ s = (memSystem.P s).restStore (memSystem.arrivals e s)) ↔
      σ () = memPatch.restStore (e ()) :=
    ⟨fun h => by rw [h (), harr]; rfl, fun h s => by cases s; rw [harr]; exact h⟩
  rw [hσ, mem_fixed_iff]
  constructor
  · rintro ⟨hs, h | h | h⟩
    · left; refine ⟨?_, h⟩; rw [hs, h, memPatch_restStore le_rfl]; norm_num [plainRest]
    · right; left; refine ⟨?_, h⟩; rw [hs, h, memPatch_restStore (by norm_num)]
      norm_num [plainRest]
    · right; right; refine ⟨?_, h⟩; rw [hs, h, memPatch_restStore (by norm_num)]
      norm_num [plainRest]
  · rintro (⟨hs, h⟩ | ⟨hs, h⟩ | ⟨hs, h⟩)
    · refine ⟨?_, Or.inl h⟩; rw [hs, h, memPatch_restStore le_rfl]; norm_num [plainRest]
    · refine ⟨?_, Or.inr (Or.inl h)⟩; rw [hs, h, memPatch_restStore (by norm_num)]
      norm_num [plainRest]
    · refine ⟨?_, Or.inr (Or.inr h)⟩; rw [hs, h, memPatch_restStore (by norm_num)]
      norm_num [plainRest]

end Example

end

end ObeliskV1.WholeSystem
