import Mathlib

/-! **Carried into v6** from obelisk v1 (GitHub `obelisk-theory`), `theory/proofs/lean/Obelisk/ShadowKernel.lean` at main `3a067ad6` (contained in obelisk-theory main `6eb1683`); Lean 4.34. Namespace `Obelisk` is renamed `ObeliskV1`; imports point here. Proofs unchanged except local fixes for Lean 4.36 and the Physlib Mathlib. Quotations of the owner inside comments are replaced by a marker; the words stay in the source repository. v1 has its own geometry; nothing here is stated on the primitives of `Obelisk/Primitives.lean`. Record labels (W-, TC-, R-, S-) are v1's. -/


/-!
ADDED candidate encoding, adopts nothing.

# What the flat landing cannot see: arrival is the running total of the divergence

Agent-written. The two theorems and their proofs are the scratch file `ShadowKernel.lean` of the
Claude Code session `22fdf85b` (2026-11-14, piece T1 of its foundations run), filed under tracker
#217 at `records/runs/20261114-foundations-onslaught/ShadowKernel.lean`. Moved into the tree on
2026-11-14 by alpha-trion for the head session `b7231f99`, **tracker #221**: only the namespace
(`T1Scratch` there, `Obelisk.ShadowKernel` here) and this docstring are new; no statement, hypothesis
or proof line is changed. Outside the build root (not imported by `Obelisk.lean`); it imports only
Mathlib. Candidate record: `theory/conjectures/C-086`.

**The model it holds for.** One flat slice through the centre line, the records' place lattice
(C-057: places `(i, j)` with `j ≤ i < n`, `i` the band the arm down reaches, `j` the band the arm
across reaches). Cut points `0, 1, …, N - 1` lie between and at the ends of the bands; band `k` lies
between cut points `k` and `k + 1`. A place `(i, j)` is the arrow `j → i + 1`, so the places are
exactly the arrows `a → b` with `a < b`, and a pattern on the places is a function `e a b` that is
zero unless `a < b`. Under the **flat** landing (an agents' reading of Will's what-if of 2026-11-10
about each place casting a shadow, not a ruling, and departing from W-100's two points and W-098's
even split) every band of a place's stretch receives the place's whole sending, so band `k`
receives every arrow with `a ≤ k < b`.

**What is proved, and only this.**

* `shadow_running`: for every integer-valued pattern that is zero unless `a < b`, and every band
  `k < N`, the flat arrival at band `k` equals the running total, over cut points `0 … k`, of what
  leaves each cut point minus what arrives at it.
* `div_total`: that out-flow minus in-flow, summed over all cut points, is zero.

From these two, by hand (C-086; checked in exact arithmetic by the run's `track1_verify.py`, checks
S1-a and S1-b): the flat landing is blind exactly to the circulations. Lean proves neither that
consequence nor the kernel's dimension, the triangle relations, anything about the Two-points
landing or any other landing, or anything round the axis. The patterns here are whole numbers; the
real-valued statement follows by the same argument and is not in Lean.

**Adopts nothing.** Nothing here chooses a landing, a law, a medium or a measure for the theory, and
nothing gives a meaning to any item Will holds. No definition is motivated by Canonicle or any other
application.
-/

open Finset

namespace ObeliskV1.ShadowKernel

theorem shadow_running (N : ℕ) (e : ℕ → ℕ → ℤ) (he : ∀ a b, b ≤ a → e a b = 0) (k : ℕ)
    (hk : k < N) :
    (∑ a ∈ range N, ∑ b ∈ range N, if a ≤ k ∧ k < b then e a b else 0) =
      ∑ c ∈ range (k + 1), ((∑ b ∈ range N, e c b) - (∑ a ∈ range N, e a c)) := by
  have h1 : ∀ f : ℕ → ℤ, ∑ c ∈ range (k + 1), f c = ∑ c ∈ range N, if c ≤ k then f c else 0 := by
    intro f
    rw [← Finset.sum_filter]
    congr 1
    ext c
    simp only [Finset.mem_filter, Finset.mem_range]
    omega
  rw [h1]
  have h2 : ∀ c, (if c ≤ k then (∑ b ∈ range N, e c b) - (∑ a ∈ range N, e a c) else 0)
      = (∑ b ∈ range N, if c ≤ k then e c b else 0) - ∑ a ∈ range N, if c ≤ k then e a c else 0 := by
    intro c
    split_ifs <;> simp
  simp_rw [h2, Finset.sum_sub_distrib]
  rw [Finset.sum_comm (f := fun c a => if c ≤ k then e a c else 0)]
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun b _ => ?_
  by_cases hab : b ≤ a
  · rw [he a b hab]; simp
  · split_ifs <;> (try (exfalso; omega)) <;> simp

/-- The divergence over all cut points sums to zero (every arrow leaves one cut point and enters
another), so the running total at the last cut point is zero. -/
theorem div_total (N : ℕ) (e : ℕ → ℕ → ℤ) :
    ∑ c ∈ range N, ((∑ b ∈ range N, e c b) - (∑ a ∈ range N, e a c)) = 0 := by
  rw [Finset.sum_sub_distrib, Finset.sum_comm (f := fun c a => e a c), sub_self]

end ObeliskV1.ShadowKernel

#print axioms ObeliskV1.ShadowKernel.shadow_running
#print axioms ObeliskV1.ShadowKernel.div_total
