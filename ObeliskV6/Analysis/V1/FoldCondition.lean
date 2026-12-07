import Mathlib
import ObeliskV6.Analysis.V1.TheWall

/-! **Carried into v6** from obelisk v1 (GitHub `obelisk-theory`), `theory/proofs/lean/Obelisk/FoldCondition.lean` at main `3a067ad6` (contained in obelisk-theory main `6eb1683`); Lean 4.34. Namespace `Obelisk` is renamed `ObeliskV1`; imports point here. Proofs unchanged except local fixes for Lean 4.36 and the Physlib Mathlib. Quotations of the owner inside comments are replaced by a marker; the words stay in the source repository. v1 has its own geometry; nothing here is stated on the primitives of `Obelisk/Primitives.lean`. Record labels (W-, TC-, R-, S-) are v1's. -/


/-!
ADDED candidate encoding, adopts nothing.

# The four 45° conditions in one metric, and the fold condition exactly

Agent-written (Claude Code subagent alpha-trion, for the worker session on branch
`claude/cone-state-space-af3d66`), 2026-11-13, **tracker #203** (Gate 1, part B). Brief:
`records/runs/20261113-cone-state-space/brief.md`; notes:
`records/runs/20261113-cone-state-space/GATE1-B-NOTES.md`. Outside the build root (not imported
by `Obelisk.lean`); compiled standalone against the main checkout's existing build. No existing
module is changed. It imports only Mathlib and `Obelisk.TheWall` (with what that imports); the
worktree's other new modules (`ConeStateSpace`, `HiddenInformation`) have no build and are not
imported, so the few things needed from them are restated here and said so where they are.

**ADDED candidate encoding, adopts nothing.** Every definition below is an agent's encoding.
Nothing here chooses a law of motion, a metric, a medium or a measure for the theory. Nothing here
gives a meaning to the 45° angle as a ruling, to A, or to any held item (the third reading, its
product with activation, the residual space, the density line, the approached-never-reached
hypothesis). Nothing here chooses whether arrivals add: the [the owner's words; kept in the source repository] below is one of two
measures in the record (RESULTS finding 1), used here only as a number computed from a pattern.
No definition is motivated by Canonicle or any other application.

*Note 2026-11-13 (agent-written; head session `b7231f99`, tracker #211; docstring only, no statement
or proof changed):* Will has since answered that the surface adds up what arrives by the two arms
(W-097, TC-040). The module still chooses nothing.

## Part (a): T4 in a general metric, one vertical slice

Coordinates in one vertical slice through the axis: `r` is signed distance from the axis (both
sides), `D` is depth below the apex. The cone of slope `k` is `{|r| ≤ k·D}`. The metric weights
depth by `c > 0`: the quadratic form `r² + c·D²`, the pairing `r·r′ + c·D·D′`. Four conditions,
**all measured in this one metric**, each hold exactly when `k² = c`:

1. the cone is its own dual under the pairing (`selfDual_iff`, from `dualSlice_K`);
2. the two cast arms from an outside point are equal in the metric (`arms_equal_iff`);
3. the arm-swapping map `[[0, k], [1/k, 0]]` preserves the quadratic form (`mirror_iff`);
4. the across/down rate ratio of a medium whose rate on a link depends only on the link's metric
   length (one-over-length-squared) is one (`rateRatio_eq_one_iff`).

`four_conditions` says they are equivalent to each other and to `k² = c`. **Read this plainly.**
With one free slope, conditions that each hold at a single value of `k` are [the owner's words; kept in the source repository]
trivially (review finding 5). The content is that all four are measured in **one** metric: weight
depth by `c` and every one of them moves to `k = √c` together. At `c = 1` (height and horizontal
distance measured in one unit) that is the 45° cone. This is per vertical slice only (see the
notes).

## Part (b): the fold condition, exactly

The law of `TheWall` (C-072 items 1 to 6): places `(d, a)` with `a ≤ d < n`, surface places as
half cells, forward and back rates `(pD, qD)` along down links and `(pA, qA)` along across links
(`TheWall.halfRate4`; `falsifier/cone_lib.py`'s `halfRate4` mirrors it). At the folded product of a
profile `u` (the pattern whose unfolding is `u ⊗ u`, `foldedProd`), the unfolded rate of change is
`vel`.

* `vel_one_profile`, `tangent_one_profile`: with one profile, `vel = (L u) ⊗ u + u ⊗ (L u)`, `L`
  the one-line law; this is derived from `TheWall.fold_netFlow` (C-072 item 5: the fold of the
  one-profile law is the square's law, two independent walkers).
* `tangent_iff_flux` (exact, any `n`, any real rates, any positive `u`): `vel` is tangent to products
  at `u` (equal to `w ⊗ u + u ⊗ w` for some `w`) exactly when the *difference law*
  `(pD − pA, qD − qA)` carries zero net flow across every link at `u`.
* `tangent_all_iff`: tangent at every positive `u` exactly when the two profiles agree on every link.
  The witness for [the owner's words; kept in the source repository] is explicit: `u ≡ 1`, and `u` equal to two at one cell and one elsewhere.
* `isotropic_tangent_iff`, `kappa_isotropic_zero_iff`: T4's isotropic case (across rates `s` times
  the down rates, one profile scaled). For `s ≠ 1` tangency, and `κ = 0`, hold exactly at the folded
  product of the resting profile, and nowhere else.
* The adding measure's second-order coefficient `kappa` (the brief's
  `κ = ½ Σ (U̇ − ṁ ⊗ m − m ⊗ ṁ)² / (m ⊗ m)`, normalised; the same formula as the falsifier's
  `kappa_H`): `kappa_nonneg`; `kappa_eq_zero_iff_tangent`; `kappa_vel_eq_zero_iff_flux`;
  `kappa_all_zero_iff` (`κ = 0` at every folded product exactly when the profiles agree).
* The first derivative: `hasDerivAt_sharedInfo_step` — along the records' step from a folded product
  (as a function of the step size, at size zero) the adding measure has derivative zero, for any
  rates. That `kappa` is the second-order coefficient of the measure along the law is **not**
  proved here (see the notes).
-/

namespace ObeliskV1.FoldCondition

open Finset

noncomputable section

/-! ## (a) The four conditions in one metric -/

section Slice

/-- ADDED candidate encoding, adopts nothing. In one vertical slice through the axis, with signed
distance from the axis `p.1` (both signs) and depth below the apex `p.2`, the cone of slope `k`. -/
def Kslice (k : ℝ) : Set (ℝ × ℝ) := {p | 0 ≤ p.2 ∧ |p.1| ≤ k * p.2}

/-- ADDED candidate encoding, adopts nothing. The dual of a set in the slice under the pairing that
weights depth by `c`: `r·r′ + c·D·D′`. (The slice form of `ConeStateSpace.dualW`, restated here
because that module has no build.) -/
def dualSlice (c : ℝ) (S : Set (ℝ × ℝ)) : Set (ℝ × ℝ) :=
  {q | ∀ p ∈ S, 0 ≤ p.1 * q.1 + c * p.2 * q.2}

/-- **(a), self-duality.** For `k > 0` and `c > 0`, the dual of the slope-`k` cone under the pairing
that weights depth by `c` is the slope-`c/k` cone (the slice form of `ConeStateSpace.dualW_K`,
proved here directly). -/
theorem dualSlice_K {k c : ℝ} (hk : 0 < k) (hc : 0 < c) :
    dualSlice c (Kslice k) = Kslice (c / k) := by
  ext q
  constructor
  · intro hq
    have h0 := hq (0, 1) ⟨zero_le_one, by simpa using hk.le⟩
    have h1 := hq (k, 1) ⟨zero_le_one, by simp [abs_of_pos hk]⟩
    have h2 := hq (-k, 1) ⟨zero_le_one, by simp [abs_of_pos hk]⟩
    simp only [zero_mul, mul_one, zero_add] at h0 h1 h2
    have hq2 : 0 ≤ q.2 := (mul_nonneg_iff_of_pos_left hc).1 h0
    refine ⟨hq2, ?_⟩
    have e : c / k * q.2 = (c * q.2) / k := by ring
    rw [e, abs_le]
    constructor
    · have e2 : -(c * q.2 / k) = (-(c * q.2)) / k := by ring
      rw [e2, div_le_iff₀ hk]
      nlinarith
    · rw [le_div_iff₀ hk]
      nlinarith
  · rintro ⟨hq2, hq1⟩ p ⟨hp2, hp1⟩
    have hm : |p.1| * |q.1| ≤ (k * p.2) * (c / k * q.2) :=
      mul_le_mul hp1 hq1 (abs_nonneg _) (mul_nonneg hk.le hp2)
    have e : (k * p.2) * (c / k * q.2) = c * p.2 * q.2 := by field_simp
    have hab : |p.1 * q.1| = |p.1| * |q.1| := abs_mul _ _
    have hneg := neg_abs_le (p.1 * q.1)
    linarith

/-- Cones of different positive slopes are different sets. -/
theorem Kslice_inj {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (h : Kslice a = Kslice b) : a = b := by
  have h1 : ((a, 1) : ℝ × ℝ) ∈ Kslice a := ⟨zero_le_one, by simp [abs_of_pos ha]⟩
  have h2 : ((b, 1) : ℝ × ℝ) ∈ Kslice b := ⟨zero_le_one, by simp [abs_of_pos hb]⟩
  rw [h] at h1
  rw [← h] at h2
  have e1 := h1.2
  have e2 := h2.2
  simp only [abs_of_pos ha, abs_of_pos hb, mul_one] at e1 e2
  exact le_antisymm e1 e2

/-- A tool only. For `k > 0`, `c ≥ 0`: `k² = c` exactly when `k = √c`. -/
theorem sq_eq_iff_eq_sqrt {k c : ℝ} (hk : 0 < k) (hc : 0 ≤ c) : k ^ 2 = c ↔ k = √c := by
  constructor
  · intro h; rw [← h, Real.sqrt_sq hk.le]
  · intro h; rw [h, Real.sq_sqrt hc]

/-- **(a), condition 1.** The slope-`k` cone is its own dual under the pairing that weights depth
by `c` exactly when `k² = c`. -/
theorem selfDual_iff {k c : ℝ} (hk : 0 < k) (hc : 0 < c) :
    dualSlice c (Kslice k) = Kslice k ↔ k ^ 2 = c := by
  rw [dualSlice_K hk hc]
  constructor
  · intro h
    have h' := Kslice_inj (div_pos hc hk) hk h
    field_simp at h'
    nlinarith
  · intro h
    rw [← h, sq, mul_div_assoc, div_self hk.ne', mul_one]

/-- **(a), condition 2, at one point.** From an outside point (`r > k·D`), the down arm (straight
down to the surface at the same distance from the axis, length `√c·(r/k − D)` in the metric) equals
the across arm (straight across at the same depth, length `r − k·D`) exactly when `k = √c`. -/
theorem arms_equal_iff {k c r D : ℝ} (hk : 0 < k) (hout : k * D < r) :
    √c * (r / k - D) = r - k * D ↔ k = √c := by
  have e : √c * (r / k - D) = (√c / k) * (r - k * D) := by field_simp
  have hs : 0 < r - k * D := by linarith
  rw [e]
  constructor
  · intro h
    have h1 : √c / k = 1 := by
      have := mul_right_cancel₀ hs.ne' (h.trans (one_mul _).symm)
      exact this
    field_simp at h1
    exact h1.symm
  · intro h
    rw [← h, div_self hk.ne', one_mul]

/-- **(a), condition 2.** The two cast arms are equal in the metric from every outside point (depth
`D ≥ 0`, `r > k·D`) exactly when `k = √c`. -/
theorem arms_all_iff {k c : ℝ} (hk : 0 < k) :
    (∀ r D : ℝ, 0 ≤ D → k * D < r → √c * (r / k - D) = r - k * D) ↔ k = √c := by
  constructor
  · intro h
    exact (arms_equal_iff hk (by norm_num : k * 0 < 1)).1 (h 1 0 le_rfl (by norm_num))
  · intro h r D _ hout
    exact (arms_equal_iff hk hout).2 h

/-- ADDED candidate encoding, adopts nothing. The arm-swapping map with matrix `[[0, k], [1/k, 0]]`
on (distance from the axis, depth). -/
def mirror (k : ℝ) (p : ℝ × ℝ) : ℝ × ℝ := (k * p.2, p.1 / k)

/-- ADDED candidate encoding, adopts nothing. The quadratic form of the metric that weights depth
by `c`. -/
def Q (c : ℝ) (p : ℝ × ℝ) : ℝ := p.1 ^ 2 + c * p.2 ^ 2

/-- The map fixes the surface direction `(k, 1)`. -/
theorem mirror_surface {k : ℝ} (hk : k ≠ 0) : mirror k (k, 1) = (k, 1) := by
  simp [mirror, div_self hk]

/-- The map is its own inverse. -/
theorem mirror_mirror {k : ℝ} (hk : k ≠ 0) (p : ℝ × ℝ) : mirror k (mirror k p) = p := by
  simp only [mirror]
  ext <;> field_simp

/-- The map carries the outside of the cone (in the quadrant `r, D ≥ 0`) into the cone. -/
theorem mirror_outside {k : ℝ} (hk : 0 < k) {r D : ℝ} (hD : 0 ≤ D) (hout : k * D ≤ r) :
    mirror k (r, D) ∈ Kslice k := by
  refine ⟨div_nonneg (le_trans (mul_nonneg hk.le hD) hout) hk.le, ?_⟩
  simp only [mirror]
  rw [abs_of_nonneg (mul_nonneg hk.le hD), mul_div_cancel₀ _ hk.ne']
  exact hout

/-- **(a), condition 3.** The arm-swapping map preserves the quadratic form `r² + c·D²` exactly when
`k = √c`. -/
theorem mirror_iff {k c : ℝ} (hk : 0 < k) (hc : 0 < c) :
    (∀ p : ℝ × ℝ, Q c (mirror k p) = Q c p) ↔ k = √c := by
  rw [← sq_eq_iff_eq_sqrt hk hc.le]
  constructor
  · intro h
    have := h (0, 1)
    simp only [Q, mirror] at this
    norm_num at this
    linarith
  · intro h p
    simp only [Q, mirror]
    rw [← h]
    field_simp
    ring

/-- ADDED candidate encoding, adopts nothing. The metric length of a down link, in cells: a radius
step of one cell. -/
def downLen : ℝ := 1

/-- ADDED candidate encoding, adopts nothing. The metric length of an across link, in cells: a depth
step of one cell divided by `k`, weighted by `√c`. -/
def acrossLen (k c : ℝ) : ℝ := √c / k

/-- ADDED candidate encoding, adopts nothing. The across/down rate ratio of a medium whose rate on
a link is one over its metric length squared. -/
def rateRatio (k c : ℝ) : ℝ := (downLen / acrossLen k c) ^ 2

theorem rateRatio_eq {k c : ℝ} (hc : 0 < c) : rateRatio k c = k ^ 2 / c := by
  have hs : 0 < √c := Real.sqrt_pos.2 hc
  simp only [rateRatio, downLen, acrossLen]
  rw [one_div_div, div_pow, Real.sq_sqrt hc.le]

/-- **(a), condition 4.** The across/down rate ratio `k²/c` is one exactly when `k = √c`. -/
theorem rateRatio_eq_one_iff {k c : ℝ} (hk : 0 < k) (hc : 0 < c) :
    rateRatio k c = 1 ↔ k = √c := by
  rw [rateRatio_eq hc, div_eq_one_iff_eq hc.ne', sq_eq_iff_eq_sqrt hk hc.le]

/-- **(a), the combined statement.** For slope `k > 0` and depth weight `c > 0`, measured in one
metric: self-duality, equal cast arms from every outside point, the arm-swapping map preserving the
quadratic form, and a length-only medium carrying equal rates on the two kinds of link are
equivalent to each other and to `k² = c`. With one free slope this kind of equivalence is otherwise
trivial; the content is that all four are measured in the one metric and move together to
`k = √c`. -/
theorem four_conditions {k c : ℝ} (hk : 0 < k) (hc : 0 < c) :
    List.TFAE [dualSlice c (Kslice k) = Kslice k,
      ∀ r D : ℝ, 0 ≤ D → k * D < r → √c * (r / k - D) = r - k * D,
      ∀ p : ℝ × ℝ, Q c (mirror k p) = Q c p,
      rateRatio k c = 1,
      k ^ 2 = c] := by
  tfae_have 1 ↔ 5 := selfDual_iff hk hc
  tfae_have 2 ↔ 5 := (arms_all_iff hk).trans (sq_eq_iff_eq_sqrt hk hc.le).symm
  tfae_have 3 ↔ 5 := (mirror_iff hk hc).trans (sq_eq_iff_eq_sqrt hk hc.le).symm
  tfae_have 4 ↔ 5 := (rateRatio_eq_one_iff hk hc).trans (sq_eq_iff_eq_sqrt hk hc.le).symm
  tfae_finish

/-- **(a) at `c = 1`.** In the metric in which depth and distance from the axis share a unit, the
four conditions hold exactly at slope one (45°). -/
theorem four_conditions_one {k : ℝ} (hk : 0 < k) :
    (dualSlice 1 (Kslice k) = Kslice k ↔ k = 1)
      ∧ ((∀ r D : ℝ, 0 ≤ D → k * D < r → √1 * (r / k - D) = r - k * D) ↔ k = 1)
      ∧ ((∀ p : ℝ × ℝ, Q 1 (mirror k p) = Q 1 p) ↔ k = 1)
      ∧ (rateRatio k 1 = 1 ↔ k = 1) := by
  have e : k = √1 ↔ k = 1 := by rw [Real.sqrt_one]
  refine ⟨?_, (arms_all_iff hk).trans e, (mirror_iff hk one_pos).trans e,
    (rateRatio_eq_one_iff hk one_pos).trans e⟩
  rw [selfDual_iff hk one_pos]
  constructor
  · intro h; nlinarith
  · intro h; rw [h]; norm_num

end Slice

/-! ## (b) The fold condition -/

section FoldLaw

open ObeliskV1.ConeSwitch ObeliskV1.DriftDiffusion ObeliskV1.RectangleSplit ObeliskV1.TheWall
  ObeliskV1.ConeFolds ObeliskV1.LandingKernel

variable {n : ℕ} (pD qD pA qA : ℕ → ℝ)

/-- ADDED candidate encoding, adopts nothing. **The folded product of a profile `u`**: the pattern
on the cone's places whose unfolding is `u ⊗ u` (`fold_foldedProd`): `u(k)²` on a surface place and
`2·u(d)·u(a)` below it. -/
def foldedProd (u : ℕ → ℝ) : ConeSwitch.Place n → ℝ :=
  fun z => if z.1.1 = z.1.2 then u z.1.1 * u z.1.2 else 2 * (u z.1.1 * u z.1.2)

theorem fold_foldedProd (u : ℕ → ℝ) (i j : Fin n) : fold (foldedProd u) (i, j) = u i * u j := by
  rcases lt_trichotomy i j with h | rfl | h
  · have h1 : (pl i j).1.1 = j := max_eq_right h.le
    have h2 : (pl i j).1.2 = i := min_eq_left h.le
    simp only [TheWall.fold, foldedProd, h1, h2, h.ne, h.ne', ite_false]
    ring
  · have h1 : (pl i i).1.1 = i := max_self i
    have h2 : (pl i i).1.2 = i := min_self i
    simp only [TheWall.fold, foldedProd, h1, h2, ite_true]
  · have h1 : (pl i j).1.1 = i := max_eq_left h.le
    have h2 : (pl i j).1.2 = j := min_eq_right h.le
    simp only [TheWall.fold, foldedProd, h1, h2, h.ne', ite_false]
    ring

/-- The folded product read in whole-cell terms: divided by the area weight it is the product
`2·u(d)·u(a)` on every place. -/
theorem foldedProd_div (u : ℕ → ℝ) :
    (fun x : ConeSwitch.Place n => foldedProd u x / coneA x) = prodP (fun d => 2 * u d) u := by
  funext x
  rcases x.2.lt_or_eq with h | h
  · have e1 : foldedProd u x = 2 * (u x.1.1 * u x.1.2) := by
      simp only [foldedProd]; rw [ite_eq_right (ne_of_gt h)]
    have e2 : coneA x = 1 := by simp only [coneA, tri]; rw [ite_eq_left h]
    rw [e1, e2]
    simp only [prodP]
    ring
  · have e1 : foldedProd u x = u x.1.1 * u x.1.2 := by
      simp only [foldedProd]; rw [ite_eq_left h.symm]
    have e2 : coneA x = 1 / 2 := by
      simp only [coneA, tri]
      rw [ite_eq_right (by rw [h]; exact lt_irrefl _), ite_eq_left h]
    rw [e1, e2]
    simp only [prodP]
    ring

/-- ADDED candidate encoding, adopts nothing. **The unfolded rate of change at the folded product
of `u`** under the half-cell law with two profiles (`TheWall.halfRate4`). -/
def vel (u : ℕ → ℝ) : Fin n × Fin n → ℝ :=
  fold (netFlow (halfRate4 pD qD pA qA) (foldedProd u))

theorem vel_eq (u : ℕ → ℝ) :
    vel (n := n) pD qD pA qA u
      = fold (netFlow (wallRate pD qD pA qA) (prodP (fun d => 2 * u d) u)) := by
  unfold vel
  rw [netFlow_half4, foldedProd_div]

/-- A tool only. The one-line law's rate of change of `u` at cell `k`, with forward rate `p` and back
rate `q` (`lineRate_eq_netFlow`). -/
def lineRate (p q : ℕ → ℝ) (n : ℕ) (u : ℕ → ℝ) (k : ℕ) : ℝ :=
  gd (0 < k) (p (k - 1) * u (k - 1) - q (k - 1) * u k)
    + gd (k + 1 < n) (q k * u (k + 1) - p k * u k)

/-- A tool only. The mixed rate at a surface place: the across profile on the link to the left, the
down profile on the link to the right. -/
def mixRate (n : ℕ) (u : ℕ → ℝ) (k : ℕ) : ℝ :=
  gd (0 < k) (pA (k - 1) * u (k - 1) - qA (k - 1) * u k)
    + gd (k + 1 < n) (qD k * u (k + 1) - pD k * u k)

/-- ADDED candidate encoding, adopts nothing. **The difference law's net flow** across the link
from cell `i` to `i + 1` at `u`: forward rate `pD i − pA i`, back rate `qD i − qA i`. -/
def flux (u : ℕ → ℝ) (i : ℕ) : ℝ := (pD i - pA i) * u i - (qD i - qA i) * u (i + 1)

theorem lineRate_eq_netFlow (p q : ℕ → ℝ) (u : ℕ → ℝ) (k : Fin n) :
    lineRate p q n u k = netFlow (nbRate p q) (fun i : Fin n => u i) k := by
  rw [netFlow_nb, ext1_one, ext1_one]
  have hk := k.isLt
  simp only [lineRate, ext1, gd, ind]
  split_ifs <;> first | ring1 | (exfalso; omega)

/-- The one-line law moves nothing in total. -/
theorem sum_lineRate (p q : ℕ → ℝ) (u : ℕ → ℝ) :
    ∑ k : Fin n, lineRate p q n u k = 0 := by
  simp_rw [lineRate_eq_netFlow]
  exact sum_netFlow _ _

/-- **At a surface place.** The unfolded rate of change on the diagonal cell `(k, k)` is
`2·u(k)·mixRate(k)`. -/
theorem vel_diag (u : ℕ → ℝ) (k : Fin n) :
    vel pD qD pA qA u (k, k) = 2 * u k * mixRate pD qD pA qA n u k := by
  rw [vel_eq]
  have h1 : ((pl k k).1.1 : ℕ) = k := by rw [show (pl k k).1.1 = k from max_self k]
  have hx : ((pl k k).1.2 : ℕ) = (pl k k).1.1 := by
    rw [show (pl k k).1.2 = k from min_self k, show (pl k k).1.1 = k from max_self k]
  simp only [TheWall.fold, ite_true]
  rw [netFlow_prod_surf pD qD pA qA (fun d => 2 * u d) u (pl k k) hx, h1]
  simp only [Frect, Qw, mixRate, gd]
  split_ifs <;> ring

/-- **Below the surface row.** For `j < i` the unfolded rate of change on the cell `(i, j)` is
`u(j)·(down profile's line rate at i) + u(i)·(across profile's line rate at j)`. -/
theorem vel_off (u : ℕ → ℝ) (i j : Fin n) (h : j < i) :
    vel pD qD pA qA u (i, j) = u j * lineRate pD qD n u i + u i * lineRate pA qA n u j := by
  rw [vel_eq]
  have h1 : ((pl i j).1.1 : ℕ) = i := by rw [show (pl i j).1.1 = i from max_eq_left h.le]
  have h2 : ((pl i j).1.2 : ℕ) = j := by rw [show (pl i j).1.2 = j from min_eq_right h.le]
  have hx : ((pl i j).1.2 : ℕ) < (pl i j).1.1 := by rw [h1, h2]; exact h
  simp only [TheWall.fold, h.ne', ite_false]
  rw [netFlow_prod_off pD qD pA qA (fun d => 2 * u d) u (pl i j) hx, h1, h2]
  simp only [Frect, lineRate, gd]
  split_ifs <;> ring

/-- The unfolding equals its mirror image (restated from `HiddenInformation.fold_symm`, which has
no build). -/
theorem fold_symm' (v : ConeSwitch.Place n → ℝ) (i j : Fin n) :
    fold v (i, j) = fold v (j, i) := by
  simp only [TheWall.fold]
  rw [pl_comm i j]
  by_cases h : i = j
  · subst h; rfl
  · simp only [h, Ne.symm h, ite_false]

theorem vel_symm (u : ℕ → ℝ) (i j : Fin n) :
    vel pD qD pA qA u (i, j) = vel pD qD pA qA u (j, i) := fold_symm' _ i j

theorem lineRate_D (u : ℕ → ℝ) (d : ℕ) :
    lineRate pD qD n u d = mixRate pD qD pA qA n u d + gd (0 < d) (flux pD qD pA qA u (d - 1)) := by
  by_cases h0 : 0 < d
  · have e : d - 1 + 1 = d := Nat.sub_add_cancel h0
    simp only [lineRate, mixRate, flux, gd, h0, ite_true, e]
    split_ifs <;> ring
  · simp only [lineRate, mixRate, flux, gd, h0, ite_false]
    split_ifs <;> ring

theorem lineRate_A (u : ℕ → ℝ) (a : ℕ) :
    lineRate pA qA n u a = mixRate pD qD pA qA n u a + gd (a + 1 < n) (flux pD qD pA qA u a) := by
  simp only [lineRate, mixRate, flux, gd]
  split_ifs <;> ring

/-- **The "if" direction, from C-072 item 5.** With one profile on both kinds of link, the unfolded
rate of change at the folded product of `u` is `(L u) ⊗ u + u ⊗ (L u)` with `L u` the one-line
law's rate of change (`lineRate_eq_netFlow`): it is tangent to products. Derived from
`TheWall.fold_netFlow` (the fold of the one-profile law is the square's law) and
`TheWall.netFlow_rect_prod`. Any real rates, any `u`. -/
theorem vel_one_profile (p q : ℕ → ℝ) (u : ℕ → ℝ) (i j : Fin n) :
    vel p q p q u (i, j) = lineRate p q n u i * u j + u i * lineRate p q n u j := by
  unfold vel
  have hR : halfRate4 (n := n) p q p q = halfRate p q := rfl
  have hF : fold (foldedProd (n := n) u)
      = RectangleSplit.prod (fun i : Fin n => u i) (fun j : Fin n => u j) := by
    funext z
    obtain ⟨a, b⟩ := z
    rw [fold_foldedProd]
    rfl
  rw [hR, ← fold_netFlow p q (foldedProd u), hF]
  show netFlow (rectRate (nbRate p q) (nbRate p q))
    (RectangleSplit.prod (fun i : Fin n => u i) (fun j : Fin n => u j)) (i, j) = _
  rw [netFlow_rect_prod p q p q u u i j]
  simp only [Frect, lineRate, gd]
  split_ifs <;> ring

/-- ADDED candidate encoding, adopts nothing. A pattern `U` on the square is **tangent to products
at `u ⊗ u`** when it is `w ⊗ u + u ⊗ w` for some `w`: the rate of change of `u ⊗ u` along some
curve of products `u(t) ⊗ u(t)`. -/
def TangentAt (U : Fin n × Fin n → ℝ) (u : ℕ → ℝ) : Prop :=
  ∃ w : Fin n → ℝ, ∀ i j : Fin n, U (i, j) = w i * u j + u i * w j

/-- **The "if" direction, as tangency.** With one profile on both kinds of link the unfolded rate of
change at any folded product is tangent to products, with `w = L u` (from `vel_one_profile`, hence
from C-072 item 5, `TheWall.fold_netFlow`). -/
theorem tangent_one_profile (p q : ℕ → ℝ) (u : ℕ → ℝ) :
    TangentAt (vel (n := n) p q p q u) u :=
  ⟨fun k => lineRate p q n u k, fun i j => vel_one_profile p q u i j⟩

/-- **(b), exactly, at one profile.** For a positive profile `u`, any `n` and any real rates, the
unfolded rate of change at the folded product of `u` is tangent to products exactly when the
difference law `(pD − pA, qD − qA)` carries zero net flow across every link at `u`. -/
theorem tangent_iff_flux (u : ℕ → ℝ) (hu : ∀ i, 0 < u i) :
    TangentAt (vel (n := n) pD qD pA qA u) u ↔ ∀ i, i + 1 < n → flux pD qD pA qA u i = 0 := by
  constructor
  · rintro ⟨w, hw⟩ i hi
    have hin : i < n := by omega
    have e1 := hw ⟨i, hin⟩ ⟨i, hin⟩
    have e2 := hw ⟨i + 1, hi⟩ ⟨i + 1, hi⟩
    have e3 := hw ⟨i + 1, hi⟩ ⟨i, hin⟩
    rw [vel_diag] at e1 e2
    rw [vel_off pD qD pA qA u ⟨i + 1, hi⟩ ⟨i, hin⟩ (by simp [Fin.lt_def])] at e3
    simp only at e1 e2 e3
    have wa : w ⟨i, hin⟩ = mixRate pD qD pA qA n u i :=
      mul_left_cancel₀ (hu i).ne' (by linear_combination (-1 / 2 : ℝ) * e1)
    have wb : w ⟨i + 1, hi⟩ = mixRate pD qD pA qA n u (i + 1) :=
      mul_left_cancel₀ (hu (i + 1)).ne' (by linear_combination (-1 / 2 : ℝ) * e2)
    rw [lineRate_D pD qD pA qA, lineRate_A pD qD pA qA] at e3
    have g1 : gd (0 < i + 1) (flux pD qD pA qA u (i + 1 - 1)) = flux pD qD pA qA u i := by
      simp [gd]
    have g2 : gd (i + 1 < n) (flux pD qD pA qA u i) = flux pD qD pA qA u i := by
      simp [gd, hi]
    rw [g1, g2, wa, wb] at e3
    have hm : (u i + u (i + 1)) * flux pD qD pA qA u i = 0 := by linear_combination e3
    rcases mul_eq_zero.1 hm with h | h
    · exfalso; have := hu i; have := hu (i + 1); linarith
    · exact h
  · intro hf
    refine ⟨fun k => mixRate pD qD pA qA n u k, fun i j => ?_⟩
    have hz1 : ∀ d : ℕ, d < n → gd (0 < d) (flux pD qD pA qA u (d - 1)) = 0 := by
      intro d hd
      unfold gd
      split_ifs with h
      · exact hf (d - 1) (by omega)
      · rfl
    have hz2 : ∀ a : ℕ, gd (a + 1 < n) (flux pD qD pA qA u a) = 0 := by
      intro a
      unfold gd
      split_ifs with h
      · exact hf a h
      · rfl
    rcases lt_trichotomy i j with h | rfl | h
    · rw [vel_symm, vel_off pD qD pA qA u j i h, lineRate_D pD qD pA qA, lineRate_A pD qD pA qA,
        hz1 j j.isLt, hz2 i]
      ring
    · rw [vel_diag]; ring
    · rw [vel_off pD qD pA qA u i j h, lineRate_D pD qD pA qA, lineRate_A pD qD pA qA,
        hz1 i i.isLt, hz2 j]
      ring

/-- **(b), exactly.** The unfolded rate of change is tangent to products at the folded product of
every positive profile exactly when the two profiles agree on every link (`pA i = pD i` and
`qA i = qD i` for each link `i → i + 1`, `i + 1 < n`). Any `n`, any real rates. The "only if"
witness is explicit: `u ≡ 1`, and `u` equal to two at cell `i + 1` and one elsewhere. -/
theorem tangent_all_iff :
    (∀ u : ℕ → ℝ, (∀ i, 0 < u i) → TangentAt (vel (n := n) pD qD pA qA u) u)
      ↔ ∀ i, i + 1 < n → pA i = pD i ∧ qA i = qD i := by
  constructor
  · intro h i hi
    have f1 := (tangent_iff_flux pD qD pA qA (fun _ => 1) (fun _ => one_pos)).1
      (h _ (fun _ => one_pos)) i hi
    have hu2 : ∀ j, 0 < (fun j : ℕ => if j = i + 1 then (2 : ℝ) else 1) j := by
      intro j; simp only; split_ifs <;> norm_num
    have f2 := (tangent_iff_flux pD qD pA qA _ hu2).1 (h _ hu2) i hi
    have hne : ¬ (i = i + 1) := by omega
    simp only [flux] at f1 f2
    simp only [hne, ite_false, ite_true] at f2
    constructor <;> linarith
  · intro h u hu
    rw [tangent_iff_flux pD qD pA qA u hu]
    intro i hi
    obtain ⟨h1, h2⟩ := h i hi
    simp only [flux, h1, h2, sub_self, zero_mul]

/-- **T4's isotropic case, exactly.** Across rates `s` times the down rates, one profile `(p, q)`
scaled (`falsifier/t4_isotropic.py` with its `c` = `s`; in part (a)'s terms `s = rateRatio k c`).
For `s ≠ 1` and a positive profile `u`, the unfolded rate of change at the folded product of `u` is
tangent to products exactly when `u` is at rest for the one-line law `(p, q)` across every link
(`p i · u i = q i · u (i + 1)`). So away from `s = 1` tangency fails at every folded product except
the resting one. -/
theorem isotropic_tangent_iff (p q : ℕ → ℝ) {s : ℝ} (hs : s ≠ 1) (u : ℕ → ℝ)
    (hu : ∀ i, 0 < u i) :
    TangentAt (vel (n := n) p q (fun i => s * p i) (fun i => s * q i) u) u
      ↔ ∀ i, i + 1 < n → p i * u i = q i * u (i + 1) := by
  rw [tangent_iff_flux p q _ _ u hu]
  have h1 : (1 - s) ≠ 0 := sub_ne_zero.2 (Ne.symm hs)
  constructor
  · intro h i hi
    have h2 := h i hi
    simp only [flux] at h2
    have h3 : (1 - s) * (p i * u i - q i * u (i + 1)) = 0 := by linear_combination h2
    rcases mul_eq_zero.1 h3 with h' | h'
    · exact absurd h' h1
    · linarith
  · intro h i hi
    simp only [flux]
    linear_combination (1 - s) * h i hi

/-! ### The second-order coefficient of the adding measure -/

/-- A tool only. The total of a profile over the `n` cells. -/
def totU (n : ℕ) (u : ℕ → ℝ) : ℝ := ∑ i : Fin n, u i

/-- ADDED candidate encoding, adopts nothing. **The second-order coefficient** `κ` of the adding
measure at the folded product of `u` in the direction `V`, normalised (total one):
`κ = ½ Σ (U̇ − ṁ ⊗ m − m ⊗ ṁ)² / (m ⊗ m)` with `m = u / T`, `U̇ = V / T²`, `ṁ` the row totals of
`U̇`, `T = Σ u`. This is the falsifier's `kappa_H` (`falsifier/t4_isotropic.py`) term for term. -/
def kappa (u : ℕ → ℝ) (V : Fin n × Fin n → ℝ) : ℝ :=
  (1 / 2) * ∑ z : Fin n × Fin n,
    (V z / totU n u ^ 2 - rowTot V z.1 / totU n u ^ 2 * (u z.2 / totU n u)
        - u z.1 / totU n u * (rowTot V z.2 / totU n u ^ 2)) ^ 2
      / (u z.1 / totU n u * (u z.2 / totU n u))

/-- The row totals of the normalised `U̇` are the row totals of `V` over `T²`, as used in `kappa`. -/
theorem rowTot_normalised (V : Fin n × Fin n → ℝ) (T : ℝ) (i : Fin n) :
    rowTot (fun z => V z / T ^ 2) i = rowTot V i / T ^ 2 := by
  simp only [rowTot, Finset.sum_div]

theorem totU_pos {u : ℕ → ℝ} (hu : ∀ i, 0 < u i) (hn : 0 < n) : 0 < totU n u :=
  Finset.sum_pos (fun i _ => hu i) ⟨⟨0, hn⟩, Finset.mem_univ _⟩

theorem totU_nonneg {u : ℕ → ℝ} (hu : ∀ i, 0 < u i) : 0 ≤ totU n u :=
  Finset.sum_nonneg (fun i _ => (hu i).le)

/-- `κ ≥ 0` for a positive profile. -/
theorem kappa_nonneg {u : ℕ → ℝ} (hu : ∀ i, 0 < u i) (V : Fin n × Fin n → ℝ) :
    0 ≤ kappa u V := by
  unfold kappa
  refine mul_nonneg (by norm_num) (Finset.sum_nonneg fun z _ => div_nonneg (sq_nonneg _) ?_)
  exact mul_nonneg (div_nonneg (hu _).le (totU_nonneg hu)) (div_nonneg (hu _).le (totU_nonneg hu))

/-- **`κ = 0` exactly on tangent directions.** For a positive profile `u` and a direction `V` of
total zero (as every rate of change of a law that conserves the total is), `κ = 0` exactly when `V`
is tangent to products at `u ⊗ u`. -/
theorem kappa_eq_zero_iff_tangent {u : ℕ → ℝ} (hu : ∀ i, 0 < u i) {V : Fin n × Fin n → ℝ}
    (hV : ∑ z, V z = 0) : kappa u V = 0 ↔ TangentAt V u := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · constructor
    · intro _; exact ⟨fun _ => 0, fun i => i.elim0⟩
    · intro _; simp [kappa]
  have hT := totU_pos hu hn
  set T := totU n u with hTdef
  have hden : ∀ z : Fin n × Fin n, 0 < u z.1 / T * (u z.2 / T) := fun z =>
    mul_pos (div_pos (hu _) hT) (div_pos (hu _) hT)
  constructor
  · intro hk
    have hsum : ∑ z : Fin n × Fin n,
        (V z / T ^ 2 - rowTot V z.1 / T ^ 2 * (u z.2 / T) - u z.1 / T * (rowTot V z.2 / T ^ 2)) ^ 2
          / (u z.1 / T * (u z.2 / T)) = 0 := by
      unfold kappa at hk
      linarith
    have hterm := (Finset.sum_eq_zero_iff_of_nonneg
      (fun z _ => div_nonneg (sq_nonneg _) (hden z).le)).1 hsum
    refine ⟨fun i => rowTot V i / T, fun i j => ?_⟩
    have h0 := hterm (i, j) (Finset.mem_univ _)
    rw [div_eq_zero_iff] at h0
    rcases h0 with h0 | h0
    · have hx := pow_eq_zero_iff (n := 2) (by norm_num) |>.1 h0
      simp only at hx
      have hx' : V (i, j) * T = rowTot V i * u j + u i * rowTot V j := by
        field_simp at hx
        linarith
      show V (i, j) = rowTot V i / T * u j + u i * (rowTot V j / T)
      field_simp
      linarith
    · exact absurd h0 (hden (i, j)).ne'
  · rintro ⟨w, hw⟩
    have hr : ∀ i, rowTot V i = w i * T + u i * ∑ j : Fin n, w j := by
      intro i
      simp only [rowTot, hw, Finset.sum_add_distrib, ← Finset.mul_sum, hTdef, totU]
    have hS : ∑ j : Fin n, w j = 0 := by
      have h1 : ∑ z, V z = ∑ i, rowTot V i := (sum_rowTot V).symm
      rw [h1] at hV
      simp only [hr, Finset.sum_add_distrib, ← Finset.sum_mul] at hV
      have h2 : (∑ i : Fin n, u i) = T := rfl
      rw [h2] at hV
      have : 2 * T * ∑ j : Fin n, w j = 0 := by linear_combination hV
      rcases mul_eq_zero.1 this with h | h
      · exfalso; linarith
      · exact h
    unfold kappa
    rw [← hTdef]
    refine (mul_eq_zero_of_right _ (Finset.sum_eq_zero fun z _ => ?_))
    obtain ⟨i, j⟩ := z
    have hnum : V (i, j) / T ^ 2 - rowTot V i / T ^ 2 * (u j / T)
        - u i / T * (rowTot V j / T ^ 2) = 0 := by
      rw [hw, hr, hr, hS]
      field_simp
      ring
    simp only at hnum ⊢
    rw [hnum]
    simp

/-- The unfolding keeps the total (each place below the surface row is split in two halves). -/
theorem grand_fold (N : ConeSwitch.Place n → ℝ) : ∑ z : Fin n × Fin n, fold N z = ∑ x, N x := by
  have h1 : ∑ z : Fin n × Fin n, fold N z = ∑ k, rowTot (fold N) k := (sum_rowTot (fold N)).symm
  have hD : ∑ k, dnL k N = ∑ x, N x := by
    have := sum_weight_dn (fun _ => (1 : ℝ)) N
    simp only [one_mul] at this
    exact this.symm
  have hA : ∑ k, acL k N = ∑ x, N x := by
    have := sum_weight_ac (fun _ => (1 : ℝ)) N
    simp only [one_mul] at this
    exact this.symm
  rw [h1]
  simp_rw [← addArr_fold]
  simp only [addArr, Finset.sum_add_distrib, ← Finset.mul_sum, hD, hA]
  ring

/-- The unfolded rate of change moves nothing in total. -/
theorem grand_vel (u : ℕ → ℝ) : ∑ z, vel (n := n) pD qD pA qA u z = 0 := by
  unfold vel
  rw [grand_fold]
  exact sum_netFlow _ _

/-- **κ at one profile.** For a positive profile, `κ = 0` at the folded product of `u` exactly when
the difference law carries zero net flow across every link at `u`. -/
theorem kappa_vel_eq_zero_iff_flux (u : ℕ → ℝ) (hu : ∀ i, 0 < u i) :
    kappa u (vel (n := n) pD qD pA qA u) = 0 ↔ ∀ i, i + 1 < n → flux pD qD pA qA u i = 0 :=
  (kappa_eq_zero_iff_tangent hu (grand_vel pD qD pA qA u)).trans (tangent_iff_flux pD qD pA qA u hu)

/-- **T4's isotropic case, the coefficient.** For `s ≠ 1`, `κ = 0` at the folded product of a
positive profile exactly when that profile is at rest for the one-line law across every link. -/
theorem kappa_isotropic_zero_iff (p q : ℕ → ℝ) {s : ℝ} (hs : s ≠ 1) (u : ℕ → ℝ)
    (hu : ∀ i, 0 < u i) :
    kappa u (vel (n := n) p q (fun i => s * p i) (fun i => s * q i) u) = 0
      ↔ ∀ i, i + 1 < n → p i * u i = q i * u (i + 1) :=
  (kappa_eq_zero_iff_tangent hu (grand_vel p q _ _ u)).trans (isotropic_tangent_iff p q hs u hu)

/-- **(b), the coefficient.** `κ ≥ 0` at every folded product (`kappa_nonneg`), and `κ = 0` at
every folded product of a positive profile exactly when the two profiles agree on every link. -/
theorem kappa_all_zero_iff :
    (∀ u : ℕ → ℝ, (∀ i, 0 < u i) → kappa u (vel (n := n) pD qD pA qA u) = 0)
      ↔ ∀ i, i + 1 < n → pA i = pD i ∧ qA i = qD i := by
  rw [← tangent_all_iff]
  constructor
  · intro h u hu
    exact (kappa_eq_zero_iff_tangent hu (grand_vel pD qD pA qA u)).1 (h u hu)
  · intro h u hu
    exact (kappa_eq_zero_iff_tangent hu (grand_vel pD qD pA qA u)).2 (h u hu)

/-! ### The first derivative of the adding measure at a product -/

/-- ADDED candidate encoding, adopts nothing. Relative entropy on a finite set (restated from
`HiddenInformation.relEnt`, which has no build). -/
def relEnt {ι : Type*} [Fintype ι] (p q : ι → ℝ) : ℝ := ∑ i, p i * Real.log (p i / q i)

/-- ADDED candidate encoding, adopts nothing. **The adding measure** of a pattern on a square: its
shared information `relEnt P (productPart P)` (restated from `HiddenInformation.sharedInfo`, which
has no build). Applied to an unfolding, it is what a surface that adds the two arms' arrivals at an
even split cannot see (RESULTS finding 1); nothing here chooses that surface. -/
def sharedInfo {I J : Type*} [Fintype I] [Fintype J] (P : I × J → ℝ) : ℝ :=
  relEnt P (productPart P)

/-- A tool only. One term of the measure along a straight path `a + τ·v`, with the readings and the
total moving along their own straight paths: at `τ = 0`, where the term's value equals its product
part (`a = r·c/g`), its derivative is `v − (r′c + rc′)/g + rc·g′/g²`. -/
theorem hasDerivAt_term {a v r r' c c' g g' : ℝ} (hr : 0 < r) (hc : 0 < c) (hg : 0 < g)
    (heq : a = r * c / g) :
    HasDerivAt (fun τ : ℝ => (a + τ * v) *
        Real.log ((a + τ * v) / ((r + τ * r') * (c + τ * c') / (g + τ * g'))))
      (v - (r' * c + r * c') / g + r * c * g' / g ^ 2) 0 := by
  have lin : ∀ x y : ℝ, HasDerivAt (fun τ : ℝ => x + τ * y) y 0 := by
    intro x y
    have := ((hasDerivAt_id (0 : ℝ)).mul_const y).const_add x
    simpa using this
  have hQn := (lin r r').mul (lin c c')
  have hQ := hQn.div (lin g g') (by simp [hg.ne'])
  have hPQ := (lin a v).div hQ (by
    simp only [Pi.div_apply, Pi.mul_apply, zero_mul, add_zero]; positivity)
  have hL := hPQ.log (by
    simp only [Pi.div_apply, Pi.mul_apply, zero_mul, add_zero]; rw [heq]; positivity)
  have hF : HasDerivAt (fun τ : ℝ => (a + τ * v) *
      Real.log ((a + τ * v) / ((r + τ * r') * (c + τ * c') / (g + τ * g')))) _ 0 :=
    (lin a v).mul hL
  refine hF.congr_deriv ?_
  simp only [Pi.div_apply, Pi.mul_apply, zero_mul, add_zero]
  subst heq
  have h1 : r * c / g / (r * c / g) = 1 := div_self (by positivity)
  rw [h1, Real.log_one]
  field_simp
  ring

theorem rowTot_affine {I J : Type*} [Fintype I] [Fintype J] (A V : I × J → ℝ) (τ : ℝ) (i : I) :
    rowTot (fun z => A z + τ * V z) i = rowTot A i + τ * rowTot V i := by
  simp only [rowTot, Finset.sum_add_distrib, Finset.mul_sum]

theorem colTot_affine {I J : Type*} [Fintype I] [Fintype J] (A V : I × J → ℝ) (τ : ℝ) (j : J) :
    colTot (fun z => A z + τ * V z) j = colTot A j + τ * colTot V j := by
  simp only [colTot, Finset.sum_add_distrib, Finset.mul_sum]

theorem grand_affine {I J : Type*} [Fintype I] [Fintype J] (A V : I × J → ℝ) (τ : ℝ) :
    grand (fun z => A z + τ * V z) = grand A + τ * grand V := by
  simp only [grand, Finset.sum_add_distrib, Finset.mul_sum]

theorem sum_prod_mul {I J : Type*} [Fintype I] [Fintype J] (f : I → ℝ) (g : J → ℝ) :
    ∑ z : I × J, f z.1 * g z.2 = (∑ i, f i) * ∑ j, g j := by
  rw [Fintype.sum_prod_type, Finset.sum_mul_sum]

/-- **The first derivative at a product.** For a positive product `a ⊗ b` and any direction `V`,
the adding measure along the straight path `a ⊗ b + τ·V` has derivative zero at `τ = 0`: products
are critical points of the measure, in every direction. -/
theorem hasDerivAt_sharedInfo_prod {I J : Type*} [Fintype I] [Fintype J] [Nonempty I]
    [Nonempty J] {a : I → ℝ} {b : J → ℝ} (ha : ∀ i, 0 < a i) (hb : ∀ j, 0 < b j)
    (V : I × J → ℝ) :
    HasDerivAt (fun τ => sharedInfo (fun z => RectangleSplit.prod a b z + τ * V z)) 0 0 := by
  set A := RectangleSplit.prod a b with hA
  have hSa : 0 < ∑ i, a i := Finset.sum_pos (fun i _ => ha i) Finset.univ_nonempty
  have hSb : 0 < ∑ j, b j := Finset.sum_pos (fun j _ => hb j) Finset.univ_nonempty
  have hr : ∀ i, rowTot A i = a i * ∑ j, b j := rowTot_prod a b
  have hc : ∀ j, colTot A j = (∑ i, a i) * b j := colTot_prod a b
  have hg : grand A = (∑ i, a i) * ∑ j, b j := grand_prod a b
  have hfun : (fun τ => sharedInfo (fun z => A z + τ * V z)) = fun τ => ∑ z : I × J,
      (A z + τ * V z) * Real.log ((A z + τ * V z) /
        ((rowTot A z.1 + τ * rowTot V z.1) * (colTot A z.2 + τ * colTot V z.2)
          / (grand A + τ * grand V))) := by
    funext τ
    simp only [sharedInfo, relEnt, productPart_apply, rowTot_affine, colTot_affine, grand_affine]
  rw [hfun]
  have hterm : ∀ z ∈ (Finset.univ : Finset (I × J)), HasDerivAt (fun τ : ℝ => (A z + τ * V z) *
      Real.log ((A z + τ * V z) / ((rowTot A z.1 + τ * rowTot V z.1)
        * (colTot A z.2 + τ * colTot V z.2) / (grand A + τ * grand V))))
      (V z - (rowTot V z.1 * colTot A z.2 + rowTot A z.1 * colTot V z.2) / grand A
        + rowTot A z.1 * colTot A z.2 * grand V / grand A ^ 2) 0 := by
    intro z _
    refine hasDerivAt_term (by rw [hr]; exact mul_pos (ha _) hSb)
      (by rw [hc]; exact mul_pos hSa (hb _)) (by rw [hg]; exact mul_pos hSa hSb) ?_
    rw [hr, hc, hg]
    simp only [hA, RectangleSplit.prod]
    field_simp
  have hs := HasDerivAt.fun_sum hterm
  refine hs.congr_deriv ?_
  have hG : grand A ≠ 0 := by rw [hg]; positivity
  have e1 : ∑ z : I × J, V z = grand V := rfl
  have e2 : ∑ z : I × J, rowTot V z.1 * colTot A z.2 = grand V * grand A := by
    rw [sum_prod_mul, sum_rowTot, sum_colTot]
  have e3 : ∑ z : I × J, rowTot A z.1 * colTot V z.2 = grand A * grand V := by
    rw [sum_prod_mul, sum_rowTot, sum_colTot]
  have e4 : ∑ z : I × J, rowTot A z.1 * colTot A z.2 = grand A * grand A := by
    rw [sum_prod_mul, sum_rowTot, sum_colTot]
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_div, Finset.sum_add_distrib,
    e1, e2, e3]
  have e5 : ∑ z : I × J, rowTot A z.1 * colTot A z.2 * grand V / grand A ^ 2
      = (∑ z : I × J, rowTot A z.1 * colTot A z.2) * grand V / grand A ^ 2 := by
    rw [Finset.sum_mul, Finset.sum_div]
  rw [e5, e4]
  field_simp
  ring

/-- **Along the records' step from a folded product.** For a positive profile `u` and any rates (one
profile or two), the adding measure of the unfolding after one records' step of size `τ` from the
folded product of `u` has derivative zero at `τ = 0`. The unfolding of the step is the straight path
`u ⊗ u + τ·vel` (`TheWall.fold_add_smul`). The continuous-time law is not defined in the records;
for it the same statement would follow by the chain rule (not formalised). -/
theorem hasDerivAt_sharedInfo_step (u : ℕ → ℝ) (hu : ∀ i, 0 < u i) (hn : 0 < n) :
    HasDerivAt (fun τ => sharedInfo
      (TheWall.fold (flowStep τ (halfRate4 pD qD pA qA) (foldedProd (n := n) u)))) 0 0 := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hpath : (fun τ => sharedInfo
      (TheWall.fold (flowStep τ (halfRate4 pD qD pA qA) (foldedProd (n := n) u))))
      = fun τ => sharedInfo (fun z => RectangleSplit.prod (fun i : Fin n => u i)
          (fun j : Fin n => u j) z + τ * vel pD qD pA qA u z) := by
    funext τ
    have hs : flowStep τ (halfRate4 pD qD pA qA) (foldedProd (n := n) u)
        = fun x => foldedProd u x + τ * netFlow (halfRate4 pD qD pA qA) (foldedProd u) x := rfl
    rw [hs, fold_add_smul]
    congr 1
    funext z
    obtain ⟨i, j⟩ := z
    rw [fold_foldedProd]
    rfl
  rw [hpath]
  exact hasDerivAt_sharedInfo_prod (a := fun i : Fin n => u i) (b := fun j : Fin n => u j)
    (fun i => hu i) (fun j => hu j) _

end FoldLaw

end

end ObeliskV1.FoldCondition

#print axioms ObeliskV1.FoldCondition.dualSlice_K
#print axioms ObeliskV1.FoldCondition.selfDual_iff
#print axioms ObeliskV1.FoldCondition.arms_equal_iff
#print axioms ObeliskV1.FoldCondition.arms_all_iff
#print axioms ObeliskV1.FoldCondition.mirror_surface
#print axioms ObeliskV1.FoldCondition.mirror_mirror
#print axioms ObeliskV1.FoldCondition.mirror_outside
#print axioms ObeliskV1.FoldCondition.mirror_iff
#print axioms ObeliskV1.FoldCondition.rateRatio_eq
#print axioms ObeliskV1.FoldCondition.rateRatio_eq_one_iff
#print axioms ObeliskV1.FoldCondition.four_conditions
#print axioms ObeliskV1.FoldCondition.four_conditions_one
#print axioms ObeliskV1.FoldCondition.fold_foldedProd
#print axioms ObeliskV1.FoldCondition.vel_diag
#print axioms ObeliskV1.FoldCondition.vel_off
#print axioms ObeliskV1.FoldCondition.vel_one_profile
#print axioms ObeliskV1.FoldCondition.tangent_one_profile
#print axioms ObeliskV1.FoldCondition.lineRate_eq_netFlow
#print axioms ObeliskV1.FoldCondition.tangent_iff_flux
#print axioms ObeliskV1.FoldCondition.tangent_all_iff
#print axioms ObeliskV1.FoldCondition.isotropic_tangent_iff
#print axioms ObeliskV1.FoldCondition.kappa_nonneg
#print axioms ObeliskV1.FoldCondition.kappa_eq_zero_iff_tangent
#print axioms ObeliskV1.FoldCondition.grand_fold
#print axioms ObeliskV1.FoldCondition.grand_vel
#print axioms ObeliskV1.FoldCondition.kappa_vel_eq_zero_iff_flux
#print axioms ObeliskV1.FoldCondition.kappa_all_zero_iff
#print axioms ObeliskV1.FoldCondition.kappa_isotropic_zero_iff
#print axioms ObeliskV1.FoldCondition.hasDerivAt_term
#print axioms ObeliskV1.FoldCondition.hasDerivAt_sharedInfo_prod
#print axioms ObeliskV1.FoldCondition.hasDerivAt_sharedInfo_step
