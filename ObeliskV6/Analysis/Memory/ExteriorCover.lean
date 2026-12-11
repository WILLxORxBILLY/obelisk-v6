import Mathlib
import ObeliskV6.Analysis.Memory.DesignGap

/-!
# The exterior bank reduces to finitely many corner checks

Mathlib, over `ℝ`. Continues `ObeliskV6.Analysis.Memory.DesignGap`, whose `ExteriorBank` is a named
certificate: on the product boundary `b = c/a` away from the optimum, `dist ≤ Bext`. BM-006 certifies
it by a finite bank of exact rational models, each with a rectangle of designs it serves. This
module proves the reduction that makes such a bank a finite check.

**Proved.**
* `err_rect`: **three corners suffice.** Each target probability is affine in `a` or in `b`
  (or constant), and the prediction of a fixed model does not move, so a model whose error is at most
  `B` at the corners `(a_L, b_L)`, `(a_U, b_L)`, `(a_L, b_U)` of a rectangle has error at most `B` at
  every design in it.
* `dist_on_boundary`: such a model bounds `dist(a, c/a, 1/2)` for every `a` with
  `max(a_L, c/b_U) ≤ a ≤ min(a_U, c/b_L)` (then `c/a ∈ [b_L, b_U]`).
* `exteriorBank_of_bank`: `ExteriorBank` holds as soon as finitely many admissible models with
  corner-checked rectangles have boundary intervals covering `[1/√3, 0.754] ∪ [0.766, 1]`.

What stays computer-assisted: the bank itself (BM-006's 576 exact rational models and their
rectangles, of which a chain of 2774 interval steps covers both ranges). The BM-010 package records
only their indices; the models are in the BM-006 package, which is not in this repository.
-/

namespace ObeliskV6.Analysis.Memory.ExteriorCover

open Finset ObeliskV6.Analysis.Memory.BoundaryMemory ObeliskV6.Analysis.Memory.DesignGap

noncomputable section

/-- A quantity affine in a parameter is bounded on an interval by its values at the endpoints:
`|p − (α + β t)| ≤ B` at `t = t_L` and `t = t_U` gives it for every `t` between them. -/
theorem affine_abs (p α β tL tU t B : ℝ) (hL : tL ≤ t) (hU : t ≤ tU)
    (h1 : |p - (α + β * tL)| ≤ B) (h2 : |p - (α + β * tU)| ≤ B) : |p - (α + β * t)| ≤ B := by
  rcases eq_or_lt_of_le (hL.trans hU) with he | hlt
  · have : t = tL := by linarith
    rw [this]; exact h1
  · -- `t` is a convex combination of the endpoints
    set μ := (t - tL) / (tU - tL)
    have hμ0 : 0 ≤ μ := div_nonneg (by linarith) (by linarith)
    have hμ1 : μ ≤ 1 := (div_le_one (by linarith)).2 (by linarith)
    have ht : t = (1 - μ) * tL + μ * tU := by
      simp only [μ]; field_simp; ring
    have e : p - (α + β * t) = (1 - μ) * (p - (α + β * tL)) + μ * (p - (α + β * tU)) := by
      rw [ht]; ring
    rw [e]
    calc |(1 - μ) * (p - (α + β * tL)) + μ * (p - (α + β * tU))|
        ≤ (1 - μ) * |p - (α + β * tL)| + μ * |p - (α + β * tU)| := by
          refine (abs_add_le _ _).trans ?_
          rw [abs_mul, abs_mul, abs_of_nonneg (by linarith), abs_of_nonneg hμ0]
      _ ≤ (1 - μ) * B + μ * B := by gcongr
      _ = B := by ring

/-- The target of gate word `I`, `A` or `B`, as `α + β a` or `α + β b`. -/
theorem target_I (a b a' b' l : ℝ) (i : Fin 4) (c : Fin 2) :
    target a b l i 0 c = target a' b' l i 0 c := by
  simp [target, Ltarget]

theorem target_A (a b b' l : ℝ) (i : Fin 4) (c : Fin 2) :
    target a b l i 1 c = target 0 b' l i 1 c + (target 1 b' l i 1 c - target 0 b' l i 1 c) * a := by
  fin_cases i <;> fin_cases c <;> simp [target, Ltarget, u, Fin.sum_univ_two] <;> ring

theorem target_B (a a' b l : ℝ) (i : Fin 4) (c : Fin 2) :
    target a b l i 2 c = target a' 0 l i 2 c + (target a' 1 l i 2 c - target a' 0 l i 2 c) * b := by
  fin_cases i <;> fin_cases c <;> simp [target, Ltarget, u, Fin.sum_univ_two] <;> ring

/-- **Three corners suffice.** -/
theorem err_rect (M : Model) (l aL aU bL bU B : ℝ)
    (c1 : err aL bL l M ≤ B) (c2 : err aU bL l M ≤ B) (c3 : err aL bU l M ≤ B) (a b : ℝ) (ha : aL ≤ a ∧ a ≤ aU) (hb : bL ≤ b ∧ b ≤ bU) :
    err a b l M ≤ B := by
  rw [err_le_iff]
  intro i g c
  have e1 := (err_le_iff _ _ _ _ _).1 c1 i g c
  have e2 := (err_le_iff _ _ _ _ _).1 c2 i g c
  have e3 := (err_le_iff _ _ _ _ _).1 c3 i g c
  fin_cases g
  · simp only [Fin.zero_eta] at e1 ⊢
    rw [target_I a b aL bL l i c]; exact e1
  · simp only [Fin.mk_one] at e1 e2 ⊢
    rw [target_A a b bL l i c]
    rw [target_A aL bL bL l i c] at e1
    rw [target_A aU bL bL l i c] at e2
    exact affine_abs _ _ _ aL aU a B ha.1 ha.2 e1 e2
  · simp only [Fin.reduceFinMk] at e1 e3 ⊢
    rw [target_B a aL b l i c]
    rw [target_B aL aL bL l i c] at e1
    rw [target_B aL aL bU l i c] at e3
    exact affine_abs _ _ _ bL bU b B hb.1 hb.2 e1 e3

/-- A corner-checked admissible model bounds the distance along the product boundary. -/
theorem dist_on_boundary (M : Model) (hM : Admissible M) (aL aU bL bU B : ℝ) (hbL : 0 < bL)
    (hbU : 0 < bU)
    (c1 : err aL bL (1 / 2) M ≤ B) (c2 : err aU bL (1 / 2) M ≤ B) (c3 : err aL bU (1 / 2) M ≤ B)
    (a : ℝ) (h1 : aL ≤ a) (h2 : a ≤ aU)
    (h3 : 1 / Real.sqrt 3 / bU ≤ a) (h4 : a ≤ 1 / Real.sqrt 3 / bL) :
    dist a (1 / Real.sqrt 3 / a) (1 / 2) ≤ B := by
  have ha : 0 < a := lt_of_lt_of_le (by positivity) h3
  have k3 := (div_le_iff₀ hbU).1 h3
  have k4 := (le_div_iff₀ hbL).1 h4
  refine (dist_le _ _ _ M hM).trans (err_rect M _ aL aU bL bU B c1 c2 c3 a _ ⟨h1, h2⟩ ⟨?_, ?_⟩)
  · rw [le_div_iff₀ ha]; nlinarith
  · rw [div_le_iff₀ ha]; nlinarith

/-- One entry of a bank: an admissible model and its rectangle, corner-checked at `λ = 1/2`. -/
structure Entry where
  M : Model
  aL : ℝ
  aU : ℝ
  bL : ℝ
  bU : ℝ

def Entry.Valid (e : Entry) (B : ℝ) : Prop :=
  Admissible e.M ∧ 0 < e.bL ∧ 0 < e.bU ∧ err e.aL e.bL (1 / 2) e.M ≤ B ∧ err e.aU e.bL (1 / 2) e.M ≤ B ∧
    err e.aL e.bU (1 / 2) e.M ≤ B

/-- The boundary interval an entry serves. -/
def Entry.Serves (e : Entry) (a : ℝ) : Prop :=
  e.aL ≤ a ∧ a ≤ e.aU ∧ 1 / Real.sqrt 3 / e.bU ≤ a ∧ a ≤ 1 / Real.sqrt 3 / e.bL

/-- **The exterior bank from a finite bank of corner-checked models** whose served intervals cover
the exterior of the product boundary. -/
theorem exteriorBank_of_bank (bank : List Entry) (hv : ∀ e ∈ bank, e.Valid Bext)
    (hcover : ∀ a : ℝ, 1 / Real.sqrt 3 ≤ a → a ≤ 1 → (a ≤ 0.754 ∨ 0.766 ≤ a) →
      ∃ e ∈ bank, e.Serves a) : ExteriorBank := by
  intro a h1 h2 h3
  obtain ⟨e, he, s1, s2, s3, s4⟩ := hcover a h1 h2 h3
  obtain ⟨hM, hb, hb', c1, c2, c3⟩ := hv e he
  exact dist_on_boundary e.M hM e.aL e.aU e.bL e.bU Bext hb hb' c1 c2 c3 a s1 s2 s3 s4

end

end ObeliskV6.Analysis.Memory.ExteriorCover
