import Mathlib
import ObeliskV6.Analysis.V1.AnyMedium
import ObeliskV6.Analysis.V1.ConeWithStores

/-! **Carried into v6** from obelisk v1 (GitHub `obelisk-theory`), `theory/proofs/lean/Obelisk/ReplyCount.lean` at main `3a067ad6` (contained in obelisk-theory main `6eb1683`); Lean 4.34. Namespace `Obelisk` is renamed `ObeliskV1`; imports point here. Proofs unchanged except local fixes for Lean 4.36 and the Physlib Mathlib. Quotations of the owner inside comments are replaced by a marker; the words stay in the source repository. v1 has its own geometry; nothing here is stated on the primitives of `Obelisk/Primitives.lean`. Record labels (W-, TC-, R-, S-) are v1's. -/


/-!
# The reply's count: heard in full, per unit of surface, or shared out
# (ADDED candidate encoding, adopts nothing)

Agent-written (Claude Code subagent alpha-trion for the session e13cf057, 2026-11-12),
**tracker #185**. Brief and results: `records/runs/20261112-reply-count/brief.md`,
`records/runs/20261112-reply-count/RESULTS.md`. In the build root since 2026-11-13 (brought in by
`Obelisk.lean` as a module the trunk uses, tracker #211; outside it before): `lake build` builds it,
as does `lake build ObeliskV1.ReplyCount`; axioms in
`check/ReplyCountAxioms.lean`. It uses `Obelisk.AnyMedium` (C-067: `form`, `reach`, `Lossless`,
`top_nonneg`, `bound_of_rows`, `lower_of_bound`, `switch_any`, `IsTop`, `coneK_lossless`,
`coneK_nonneg`, `volP_nonneg`), and through it `Obelisk.SurfaceLoop` (C-044: `loopM`, `loopMap`,
`Response`, `switch_on`, `switch_on_iff`, `no_switch`, `HasEigen`, `IsRayleighBound`),
`Obelisk.ConeSwitch` (C-057: `Place`, `tri`, `castK`, `coneK`, `coneA`, `latA`, `placeT`,
`cone_switch_half`), `Obelisk.RoundTheAxis` (C-059: `volP`, `area`, `axisT`,
`axis_switch_eventually`); and `Obelisk.ConeWithStores` (C-058: `shareP`, `place_nonempty`) with,
through it, `Obelisk.WholeSystem` (C-052: `System`, `Patch`) and `Obelisk.WholeSystemRuns`
(C-056: `famPatch`, `famSystem`, `fam_sendMap`, `fam_fixed_iff`). It changes none of them.

**ADDED candidate encoding, adopts nothing.** Every definition below is an agent's encoding, and
every theorem is a research consequence with proof status only. Three ways a patch's reply can
reach the places that fed it are encoded side by side, and none is chosen for the theory:

* **per unit of surface** (C-057, C-059, C-067): the patch's reply read per unit of the cell's
  measure (`placeT … (1/n)`, `axisT`, `switch_any`'s patch weight `1/s`);
* **heard in full, each place one unit** (`fullT`): every place that fed the patch hears the
  whole reply, with every place and every patch counted as one unit;
* **shared out** (`sharedT`): the reply is divided among the places that fed the patch in
  proportion to what each sent in (patch weight one over the cell's feed `reach K a k`).

For the stores (`sharedSys`), what a store counts as arriving is the arrival divided by the cell's
feed: an encoding choice taken from the brief, not a proposal. No reply and no way of counting is
proposed for the theory. Nothing here is read as, or measures, activation. No meaning is proposed
for any held item, for the 45° angle or for A. No definition is motivated by Canonicle or any
other application.

## What is proved (plain words)

* **Shared out, any lossless medium** (`sharedT_left`, `sharedT_right`, `sharedT_left_unif`,
  `sharedT_right_unif`, `sharedT_eig_abs_le`, `sharedT_eig_mem`, `sharedT_no_more`,
  `sharedT_isTop`). Read from the other side, the place weights are returned multiplied by the
  share; the level place pattern is returned multiplied by the share; every characteristic value
  is at most the share in size; no non-negative pattern is returned more than share-fold. For a
  share that varies with the cell, every characteristic value is at most the largest share in size,
  and a non-negative characteristic pattern's value lies between the smallest and largest share.
  A cell that receives nothing carries nothing, so "every cell fed" is not needed.
* **The surface side** (`shared_surface_top`): when every cell is fed, the surface form against
  the cells' feeds has largest value exactly one, with the level pattern; this is the value
  `switch_any` needs, and `shared_switch_surface` recovers the switch through it.
* **The switch, shared out** (`shared_switch`, `shared_no_switch_of`, `shared_switch_of`,
  `shared_flat_switch`, `shared_axis_switch`). With a response in C-044's class of slope `γ`: a
  non-zero non-negative state exists exactly when `γ·σ > 1`, for every lossless medium and every
  positive place weights; in particular in C-057's flat slice and in C-059's cone round the axis,
  at every split, on every lattice. With a share varying by cell: none when `γ·max ≤ 1`, one
  when `γ·min > 1`.
* **Heard in full, unit places** (`unitForm_eq`, `unitForm_half`, `unit_apply`, `unit_level`,
  `unit_zero_sum`, `unit_spectrum`, `unit_bound`, `card_place`, `unit_top_eq`, `full_switch`).
  The unit-weighted surface form is `n·latA + ½·I` at every split (C-057's form in other units,
  with the surface places counted whole); at an even split it is `¼` everywhere plus `(n+2)/4` on
  the diagonal, its characteristic values are exactly `(n+1)/2` (level pattern) and `(n+2)/4`
  (patterns of zero sum), `(n+1)/2` is places ÷ cells, and the switch is at
  `γ·σ·(n+1)/2 > 1`.
* **Any lossless medium, unit count** (`unit_lower`, `unit_level_iff`, `full_switch_any`,
  `full_switch_of`): the largest value is at least places ÷ cells, with equality exactly when
  every cell receives the same; the switch is `γσμ > 1`, so it is on whenever
  `γ·σ·places/cells > 1`.
* **Side by side** (`three_flat`, `axis_contrast`). Sharp casting at an even split in a flat
  slice: heard in full `γσ(n+1) > 2`; per unit of surface `γσ > 2`; shared out `γσ > 1`. Round the
  axis: per unit of surface a state exists at any positive `γσ` once the lattice is fine enough
  (C-059's `axis_switch_eventually`), while shared out none exists for `γσ ≤ 1`, on every lattice.
* **Shared out, with stores** (`sharedSys`, `sharedSys_uniform`, `sharedSys_level`,
  `shared_level_fixed_iff`, `fam_level_rest_iff`, `shared_fold_low`, `shared_fold_below`,
  `shared_fold_at`, `shared_fold_above`, `fold_gain_iff`, `shared_cone_level_fixed_iff`,
  `shared_axis_level_fixed_iff`). With the store counting arrival per unit of feed and the reply
  shared in proportion to each place's share of the feed, a uniform-share patch gives exactly the
  shared-out round trip; a level sending is returned level at every split and for any lossless
  medium; the level resting states are exactly the one-place, one-patch family's with the same
  constants and the full gain, so the fold is at gain `1 + 2√(λ/κ)` on every lattice.
-/

namespace ObeliskV1.ReplyCount

set_option linter.unusedSectionVars false

noncomputable section
open Finset ObeliskV1.SurfaceLoop ObeliskV1.ConeSwitch ObeliskV1.RoundTheAxis ObeliskV1.AnyMedium

/-! ## 1. Shared out: the round trip and its largest value -/

section general
variable {X S : Type*} [Fintype X] [Fintype S]

/-- ADDED candidate encoding, adopts nothing. **The shared-out round trip.** Patch `k` replies
with the share `ρ k` of what reaches it, and the reply is divided among the places that fed it in
proportion to what each sent in: patch weight `1 / reach K a k` (one over the cell's feed), place
weights `a`. -/
def sharedT (K : X → S → ℝ) (a : X → ℝ) (ρ : S → ℝ) (x y : X) : ℝ :=
  loopM K (fun k => 1 / reach K a k) ρ x y * a y

/-- A cell that receives nothing carries nothing: if the feed of `k` is zero then no place sends
to `k` (place weights positive). -/
theorem K_zero_of_feed {K : X → S → ℝ} (hK : ∀ x k, 0 ≤ K x k) {a : X → ℝ} (ha : ∀ x, 0 < a x)
    {k : S} (h : reach K a k = 0) (y : X) : K y k = 0 := by
  have h1 : a y * K y k ≤ reach K a k :=
    Finset.single_le_sum (f := fun x => a x * K x k) (fun x _ => mul_nonneg (ha x).le (hK x k))
      (Finset.mem_univ y)
  rw [h] at h1
  have h2 := mul_nonneg (ha y).le (hK y k)
  have h3 : a y * K y k = 0 := le_antisymm h1 h2
  rcases mul_eq_zero.mp h3 with h4 | h4
  · exact absurd h4 (ha y).ne'
  · exact h4

theorem feed_cancel {K : X → S → ℝ} (hK : ∀ x k, 0 ≤ K x k) {a : X → ℝ} (ha : ∀ x, 0 < a x)
    (k : S) (y : X) : reach K a k * (1 / reach K a k) * K y k = K y k := by
  by_cases h : reach K a k = 0
  · rw [K_zero_of_feed hK ha h y]; ring
  · field_simp

theorem reach_nonneg {K : X → S → ℝ} (hK : ∀ x k, 0 ≤ K x k) {a : X → ℝ} (ha : ∀ x, 0 < a x)
    (k : S) : 0 ≤ reach K a k :=
  Finset.sum_nonneg fun x _ => mul_nonneg (ha x).le (hK x k)

theorem sharedT_nonneg {K : X → S → ℝ} (hK : ∀ x k, 0 ≤ K x k) {a : X → ℝ} (ha : ∀ x, 0 < a x)
    {ρ : S → ℝ} (hρ : ∀ k, 0 ≤ ρ k) (x y : X) : 0 ≤ sharedT K a ρ x y :=
  mul_nonneg (loopM_nonneg K hK _ _ (fun k => one_div_nonneg.mpr (reach_nonneg hK ha k)) hρ x y)
    (ha y).le

/-- **Read from the other side, the place weights come back weighted by the shares**:
`Σ_x a x · T x y = a y · Σ_k ρ k · K y k`. -/
theorem sharedT_left {K : X → S → ℝ} (hK : ∀ x k, 0 ≤ K x k) {a : X → ℝ} (ha : ∀ x, 0 < a x)
    (ρ : S → ℝ) (y : X) : ∑ x, a x * sharedT K a ρ x y = a y * ∑ k, ρ k * K y k := by
  unfold sharedT loopM
  have e : ∀ x, a x * ((∑ k, K x k * (1 / reach K a k) * ρ k * K y k) * a y) =
      ∑ k, (a x * K x k) * ((1 / reach K a k) * ρ k * K y k * a y) := fun x => by
    rw [Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => by ring
  rw [Finset.sum_congr rfl fun x _ => e x, Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← Finset.sum_mul]
  have h := feed_cancel hK ha k y
  rw [show (∑ x, a x * K x k) * (1 / reach K a k * ρ k * K y k * a y) =
      reach K a k * (1 / reach K a k) * K y k * (ρ k * a y) by unfold reach; ring, h]
  ring

/-- **The level place pattern comes back weighted by the shares**: `Σ_y T x y = Σ_k K x k · ρ k`. -/
theorem sharedT_right {K : X → S → ℝ} (hK : ∀ x k, 0 ≤ K x k) {a : X → ℝ} (ha : ∀ x, 0 < a x)
    (ρ : S → ℝ) (x : X) : ∑ y, sharedT K a ρ x y = ∑ k, K x k * ρ k := by
  unfold sharedT loopM
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  have h := feed_cancel hK ha k x
  rw [show ∑ y, K x k * (1 / reach K a k) * ρ k * K y k * a y =
      reach K a k * (1 / reach K a k) * K x k * ρ k by
    unfold reach; rw [Finset.sum_mul, Finset.sum_mul, Finset.sum_mul]
    exact Finset.sum_congr rfl fun y _ => by ring, h]

theorem sum_K_mul_const {K : X → S → ℝ} (hL : Lossless K) (σ : ℝ) (x : X) :
    ∑ k, K x k * σ = σ := by
  rw [← Finset.sum_mul, hL x, one_mul]

/-- **Uniform share, from the other side**: `Σ_x a x · T x y = σ · a y`. -/
theorem sharedT_left_unif {K : X → S → ℝ} (hK : ∀ x k, 0 ≤ K x k) (hL : Lossless K) {a : X → ℝ}
    (ha : ∀ x, 0 < a x) (σ : ℝ) (y : X) :
    ∑ x, a x * sharedT K a (fun _ => σ) x y = σ * a y := by
  rw [sharedT_left hK ha, show ∑ k, (fun _ => σ) k * K y k = ∑ k, K y k * σ from
    Finset.sum_congr rfl fun k _ => by ring, sum_K_mul_const hL]
  ring

/-- **Uniform share, the level pattern**: `Σ_y T x y = σ`. -/
theorem sharedT_right_unif {K : X → S → ℝ} (hK : ∀ x k, 0 ≤ K x k) (hL : Lossless K) {a : X → ℝ}
    (ha : ∀ x, 0 < a x) (σ : ℝ) (x : X) : ∑ y, sharedT K a (fun _ => σ) x y = σ := by
  rw [sharedT_right hK ha]; exact sum_K_mul_const hL σ x

theorem sum_rho_le {K : X → S → ℝ} (hK : ∀ x k, 0 ≤ K x k) (hL : Lossless K) {ρ : S → ℝ} {B : ℝ}
    (hB : ∀ k, ρ k ≤ B) (y : X) : ∑ k, ρ k * K y k ≤ B := by
  calc ∑ k, ρ k * K y k ≤ ∑ k, B * K y k :=
        Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_right (hB k) (hK y k)
    _ = B := by rw [← Finset.mul_sum, hL y, mul_one]

theorem le_sum_rho {K : X → S → ℝ} (hK : ∀ x k, 0 ≤ K x k) (hL : Lossless K) {ρ : S → ℝ} {b : ℝ}
    (hb : ∀ k, b ≤ ρ k) (y : X) : b ≤ ∑ k, ρ k * K y k := by
  calc b = ∑ k, b * K y k := by rw [← Finset.mul_sum, hL y, mul_one]
    _ ≤ ∑ k, ρ k * K y k :=
        Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_right (hb k) (hK y k)

theorem wsum_pos {a : X → ℝ} (ha : ∀ x, 0 < a x) {u : X → ℝ} (hu : u ≠ 0) :
    0 < ∑ x, a x * |u x| := by
  obtain ⟨x0, hx0⟩ : ∃ x0, u x0 ≠ 0 := by
    by_contra h; push Not at h; exact hu (funext h)
  have h1 : a x0 * |u x0| ≤ ∑ x, a x * |u x| :=
    Finset.single_le_sum (f := fun x => a x * |u x|) (fun x _ => mul_nonneg (ha x).le
      (abs_nonneg _)) (Finset.mem_univ x0)
  have : 0 < a x0 * |u x0| := mul_pos (ha x0) (abs_pos.mpr hx0)
  linarith

/-- **Every characteristic value is at most the largest share in size** (shares `0 ≤ ρ ≤ B`, any
lossless medium, any positive place weights). -/
theorem sharedT_eig_abs_le {K : X → S → ℝ} (hK : ∀ x k, 0 ≤ K x k) (hL : Lossless K)
    {a : X → ℝ} (ha : ∀ x, 0 < a x) {ρ : S → ℝ} (hρ : ∀ k, 0 ≤ ρ k) {B : ℝ} (hB : ∀ k, ρ k ≤ B)
    {μ : ℝ} {u : X → ℝ} (h : HasEigen (sharedT K a ρ) μ u) : |μ| ≤ B := by
  have hT := sharedT_nonneg hK ha hρ
  have hA := wsum_pos ha h.1
  have h1 : |μ| * ∑ x, a x * |u x| ≤ B * ∑ x, a x * |u x| := by
    calc |μ| * ∑ x, a x * |u x| = ∑ x, a x * |∑ y, sharedT K a ρ x y * u y| := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun x _ => by rw [h.2 x, abs_mul]; ring
      _ ≤ ∑ x, a x * ∑ y, sharedT K a ρ x y * |u y| :=
          Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (by
            refine (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq ?_)
            exact Finset.sum_congr rfl fun y _ => by rw [abs_mul, abs_of_nonneg (hT x y)])
            (ha x).le
      _ = ∑ y, (∑ x, a x * sharedT K a ρ x y) * |u y| := by
          simp_rw [Finset.mul_sum, Finset.sum_mul]
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun x _ => by ring
      _ ≤ ∑ y, (B * a y) * |u y| := Finset.sum_le_sum fun y _ => by
          rw [sharedT_left hK ha]
          refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
          have := sum_rho_le hK hL hB y
          nlinarith [(ha y).le]
      _ = B * ∑ x, a x * |u x| := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun y _ => by ring
  exact le_of_mul_le_mul_right h1 hA

/-- **A non-negative characteristic pattern's value lies between the smallest and the largest
share.** -/
theorem sharedT_eig_mem {K : X → S → ℝ} (hK : ∀ x k, 0 ≤ K x k) (hL : Lossless K)
    {a : X → ℝ} (ha : ∀ x, 0 < a x) {ρ : S → ℝ} {b B : ℝ} (hb : ∀ k, b ≤ ρ k)
    (hB : ∀ k, ρ k ≤ B) {μ : ℝ} {u : X → ℝ} (hu : ∀ x, 0 ≤ u x) (h : HasEigen (sharedT K a ρ) μ u) :
    b ≤ μ ∧ μ ≤ B := by
  have hA := wsum_pos ha h.1
  have hA' : ∑ x, a x * |u x| = ∑ x, a x * u x :=
    Finset.sum_congr rfl fun x _ => by rw [abs_of_nonneg (hu x)]
  rw [hA'] at hA
  have key : μ * ∑ x, a x * u x = ∑ y, a y * (∑ k, ρ k * K y k) * u y := by
    calc μ * ∑ x, a x * u x = ∑ x, a x * ∑ y, sharedT K a ρ x y * u y := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun x _ => by rw [h.2 x]; ring
      _ = ∑ y, (∑ x, a x * sharedT K a ρ x y) * u y := by
          simp_rw [Finset.mul_sum, Finset.sum_mul]
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun x _ => by ring
      _ = ∑ y, a y * (∑ k, ρ k * K y k) * u y :=
          Finset.sum_congr rfl fun y _ => by rw [sharedT_left hK ha]
  constructor
  · have h1 : b * ∑ x, a x * u x ≤ μ * ∑ x, a x * u x := by
      rw [key, Finset.mul_sum]
      exact Finset.sum_le_sum fun y _ => by
        have := le_sum_rho hK hL hb y
        have := mul_nonneg (ha y).le (hu y)
        nlinarith
    exact le_of_mul_le_mul_right h1 hA
  · have h1 : μ * ∑ x, a x * u x ≤ B * ∑ x, a x * u x := by
      rw [key, Finset.mul_sum]
      exact Finset.sum_le_sum fun y _ => by
        have := sum_rho_le hK hL hB y
        have := mul_nonneg (ha y).le (hu y)
        nlinarith
    exact le_of_mul_le_mul_right h1 hA

/-- **No non-negative pattern is returned more than the largest share allows**: if
`c · e ≤ T e` at every place for a non-negative non-zero `e`, then `c ≤ B`. -/
theorem sharedT_no_more {K : X → S → ℝ} (hK : ∀ x k, 0 ≤ K x k) (hL : Lossless K)
    {a : X → ℝ} (ha : ∀ x, 0 < a x) {ρ : S → ℝ} {B : ℝ} (hB : ∀ k, ρ k ≤ B) {c : ℝ}
    {e : X → ℝ} (he : ∀ x, 0 ≤ e x) (hne : e ≠ 0) (hc : ∀ x, c * e x ≤ ∑ y, sharedT K a ρ x y * e y) :
    c ≤ B := by
  have hA := wsum_pos ha hne
  have hA' : ∑ x, a x * |e x| = ∑ x, a x * e x :=
    Finset.sum_congr rfl fun x _ => by rw [abs_of_nonneg (he x)]
  rw [hA'] at hA
  have h1 : c * ∑ x, a x * e x ≤ B * ∑ x, a x * e x := by
    calc c * ∑ x, a x * e x = ∑ x, a x * (c * e x) := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun x _ => by ring
      _ ≤ ∑ x, a x * ∑ y, sharedT K a ρ x y * e y :=
          Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (hc x) (ha x).le
      _ = ∑ y, (∑ x, a x * sharedT K a ρ x y) * e y := by
          simp_rw [Finset.mul_sum, Finset.sum_mul]
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun x _ => by ring
      _ ≤ ∑ y, (B * a y) * e y := Finset.sum_le_sum fun y _ => by
          rw [sharedT_left hK ha]
          refine mul_le_mul_of_nonneg_right ?_ (he y)
          have := sum_rho_le hK hL hB y
          nlinarith [(ha y).le]
      _ = B * ∑ x, a x * e x := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun y _ => by ring
  exact le_of_mul_le_mul_right h1 hA

/-- **Statement 1. Shared out, the largest value is the share.** For a uniform share `σ ≥ 0`, any
lossless medium and positive place weights: `σ` is a characteristic value with the level place
pattern, and every characteristic value is at most `σ` (indeed at most `σ` in size). -/
theorem sharedT_isTop [Nonempty X] {K : X → S → ℝ} (hK : ∀ x k, 0 ≤ K x k) (hL : Lossless K)
    {a : X → ℝ} (ha : ∀ x, 0 < a x) {σ : ℝ} (hσ : 0 ≤ σ) :
    IsTop (sharedT K a (fun _ => σ)) σ ∧
      ∀ μ u, HasEigen (sharedT K a (fun _ => σ)) μ u → |μ| ≤ σ := by
  have hab : ∀ μ u, HasEigen (sharedT K a (fun _ => σ)) μ u → |μ| ≤ σ := fun μ u h =>
    sharedT_eig_abs_le hK hL ha (fun _ => hσ) (fun _ => le_rfl) h
  refine ⟨⟨⟨fun _ => 1, ?_, fun x => ?_⟩, fun μ u h => (le_abs_self μ).trans (hab μ u h)⟩, hab⟩
  · intro h1
    obtain ⟨x⟩ := ‹Nonempty X›
    have := congrFun h1 x; simp at this
  · simp only [mul_one]; exact sharedT_right_unif hK hL ha σ x

/-! ## 2. The switch under a shared-out reply -/

variable {g : ℝ → ℝ} {γ : ℝ}

/-- **Statement 2. The switch, shared out, for any lossless medium.** A state that is not silence
and nowhere negative exists exactly when `γ·σ > 1`. -/
theorem shared_switch [Nonempty X] (hg : Response g γ) {K : X → S → ℝ} (hK : ∀ x k, 0 ≤ K x k)
    (hL : Lossless K) {a : X → ℝ} (ha : ∀ x, 0 < a x) {σ : ℝ} (hσ : 0 ≤ σ) :
    (∃ e : X → ℝ, (∀ x, 0 ≤ e x) ∧ e ≠ 0 ∧ loopMap (sharedT K a (fun _ => σ)) 0 g e = e) ↔
      1 < γ * σ := by
  refine switch_on_iff _ (sharedT_nonneg hK ha fun _ => hσ) hg a ha (fun _ => 1)
    (fun _ => zero_le_one) ?_ σ (fun y => (sharedT_left_unif hK hL ha σ y).le) (fun x => ?_)
  · intro h1
    obtain ⟨x⟩ := ‹Nonempty X›
    have := congrFun h1 x; simp at this
  · simp only [mul_one]; exact (sharedT_right_unif hK hL ha σ x).ge

/-- **A share varying by cell, no switch**: if `γ · B ≤ 1` with `ρ ≤ B`, silence is the only
non-negative state. -/
theorem shared_no_switch_of (hg : Response g γ) {K : X → S → ℝ} (hK : ∀ x k, 0 ≤ K x k)
    (hL : Lossless K) {a : X → ℝ} (ha : ∀ x, 0 < a x) {ρ : S → ℝ} (hρ : ∀ k, 0 ≤ ρ k) {B : ℝ}
    (hB : ∀ k, ρ k ≤ B) (hgl : γ * B ≤ 1) (e : X → ℝ) (he : ∀ x, 0 ≤ e x)
    (hfix : loopMap (sharedT K a ρ) 0 g e = e) : e = 0 :=
  no_switch _ (sharedT_nonneg hK ha hρ) hg a ha B (fun y => by
    rw [sharedT_left hK ha]
    have := sum_rho_le hK hL hB y
    nlinarith [(ha y).le]) hgl e he hfix

/-- **A share varying by cell, switch on**: if `γ · b > 1` with `b ≤ ρ`, a state that is not
silence and nowhere negative exists. -/
theorem shared_switch_of [Nonempty X] (hg : Response g γ) {K : X → S → ℝ} (hK : ∀ x k, 0 ≤ K x k)
    (hL : Lossless K) {a : X → ℝ} (ha : ∀ x, 0 < a x) {ρ : S → ℝ} (hρ : ∀ k, 0 ≤ ρ k) {b : ℝ}
    (hb : ∀ k, b ≤ ρ k) (hgl : 1 < γ * b) :
    ∃ e : X → ℝ, (∀ x, 0 ≤ e x) ∧ e ≠ 0 ∧ loopMap (sharedT K a ρ) 0 g e = e := by
  obtain ⟨e, hfix, s, hs, hse⟩ := switch_on _ (sharedT_nonneg hK ha hρ) 0 (fun _ => le_rfl) hg
    (fun _ => 1) (fun _ => zero_le_one) b (fun x => by
      simp only [mul_one]; rw [sharedT_right hK ha]
      have := le_sum_rho hK hL hb x
      calc b ≤ ∑ k, ρ k * K x k := this
        _ = ∑ k, K x k * ρ k := Finset.sum_congr rfl fun k _ => by ring) hgl
  refine ⟨e, fun x => le_trans (by simpa using hs.le) (hse x), fun he0 => ?_, hfix⟩
  obtain ⟨x⟩ := ‹Nonempty X›
  have h := hse x
  rw [he0] at h; simp at h; linarith

/-- **The surface side: the largest value `switch_any` needs is one.** When every cell is fed,
the surface form `Σ_x a x · K x k · K x l`, read against the cells' feeds, has the level pattern
with value one, and one bounds it. -/
theorem shared_surface_top {K : X → S → ℝ} (hK : ∀ x k, 0 ≤ K x k) (hL : Lossless K)
    {a : X → ℝ} (ha : ∀ x, 0 < a x) :
    (∀ k, ∑ l, form K a k l * 1 = 1 * reach K a k * 1) ∧ IsAreaBound (form K a) (reach K a) 1 := by
  have hrow : ∀ k, ∑ l, form K a k l = reach K a k := fun k => back_eq_reach hL a k
  refine ⟨fun k => by simp only [mul_one, one_mul]; exact hrow k, ?_⟩
  exact bound_of_rows (form_nonneg hK fun x => (ha x).le) (form_symm K a) fun k => by
    rw [hrow k, one_mul]

/-- The switch, shared out, obtained through `switch_any` with the cells' feeds as the surface
measure (every cell fed): the same threshold `γ·σ > 1`. -/
theorem shared_switch_surface [Nonempty X] [Nonempty S] (hg : Response g γ) {K : X → S → ℝ}
    (hK : ∀ x k, 0 ≤ K x k) (hL : Lossless K) {a : X → ℝ} (ha : ∀ x, 0 < a x)
    (hfed : ∀ k, 0 < reach K a k) {σ : ℝ} (hσ : 0 ≤ σ) :
    (∃ e : X → ℝ, (∀ x, 0 ≤ e x) ∧ e ≠ 0 ∧ loopMap (sharedT K a (fun _ => σ)) 0 g e = e) ↔
      1 < γ * (σ * 1) := by
  obtain ⟨heig, hB⟩ := shared_surface_top hK hL ha
  exact switch_any hg K hK a ha (reach K a) hfed hσ one_pos (fun _ => 1) (fun _ => zero_le_one)
    (fun h1 => by obtain ⟨k⟩ := ‹Nonempty S›; have := congrFun h1 k; simp at this) heig hB

end general

/-! ### The two lattices: C-057's flat slice and C-059's cone round the axis -/

section lattices
variable {n : ℕ} {g : ℝ → ℝ} {γ : ℝ}

/-- **Corollary: C-057's flat slice, sharp casting at any split, shared out.** Places weighted by
area: the switch is at `γ·σ = 1` on every lattice. -/
theorem shared_flat_switch (hn : 0 < n) {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) {σ : ℝ} (hσ : 0 ≤ σ)
    (hg : Response g γ) :
    (∃ e : ConeSwitch.Place n → ℝ, (∀ x, 0 ≤ e x) ∧ e ≠ 0 ∧
        loopMap (sharedT (coneK p) coneA (fun _ => σ)) 0 g e = e) ↔ 1 < γ * σ := by
  have := ObeliskV1.ConeWithStores.place_nonempty hn
  exact shared_switch hg (coneK_nonneg h0 h1) (coneK_lossless p) coneA_pos hσ

/-- **Corollary: C-059's cone round the axis, sharp casting at any split, shared out.** Places
weighted by volume: the switch is at `γ·σ = 1` on every lattice, as in the flat slice. -/
theorem shared_axis_switch (hn : 0 < n) {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) {σ : ℝ} (hσ : 0 ≤ σ)
    (hg : Response g γ) :
    (∃ e : ConeSwitch.Place n → ℝ, (∀ x, 0 ≤ e x) ∧ e ≠ 0 ∧
        loopMap (sharedT (coneK p) volP (fun _ => σ)) 0 g e = e) ↔ 1 < γ * σ := by
  have := ObeliskV1.ConeWithStores.place_nonempty hn
  exact shared_switch hg (coneK_nonneg h0 h1) (coneK_lossless p) volP_pos hσ

end lattices

/-! ## 3. Heard in full, each place one unit -/

section unit
variable {n : ℕ}

/-- ADDED candidate encoding, adopts nothing. **The heard-in-full round trip, unit count**: every
place that fed a patch hears the patch's whole reply (share `σ`), every place and every patch
counted as one unit. -/
def fullT {X S : Type*} [Fintype S] (K : X → S → ℝ) (σ : ℝ) (x y : X) : ℝ :=
  loopM K (fun _ => 1) (fun _ => σ) x y

/-- ADDED candidate encoding, adopts nothing. The surface form with every place counted as one
unit (whole cells, surface places included): `Σ_x coneK p x k · coneK p x l`. -/
def unitForm (n : ℕ) (p : ℝ) (k l : Fin n) : ℝ := form (coneK (n := n) p) (fun _ => 1) k l

/-- The indicator of the triangle of places, counted whole: `tri` plus a half on the diagonal. -/
theorem ind_eq (z : Fin n × Fin n) :
    (if z.2 ≤ z.1 then (1:ℝ) else 0) = tri z + (if z.1 = z.2 then 1 / 2 else 0) := by
  unfold tri
  rcases lt_trichotomy z.2 z.1 with h | h | h
  · simp [h, h.le, h.ne']
  · simp [h]; norm_num
  · simp [not_le.mpr h, not_lt.mpr h.le, h.ne, h.ne']

theorem castK_diag (p : ℝ) (i k : Fin n) :
    castK p (i, i) k = if i = k then 1 else 0 := by
  unfold castK; split_ifs <;> ring

/-- **C-057's form in other units, at every split.** With every place counted as one unit the
surface form is `n · latA + ½ · I`: C-057's area-weighted form scaled by the number of cells, plus
the half that the surface places gain when counted whole. -/
theorem unitForm_eq (p : ℝ) (k l : Fin n) :
    unitForm n p k l = n * latA n p k l + (if k = l then 1 / 2 else 0) := by
  have hn : (n:ℝ) ≠ 0 := by have := k.pos; positivity
  unfold unitForm form latA
  simp only [one_mul]
  rw [show ∑ x : ConeSwitch.Place n, coneK p x k * coneK p x l =
      ∑ z : Fin n × Fin n, (if z.2 ≤ z.1 then (1:ℝ) else 0) * castK p z k * castK p z l from
    (Finset.sum_congr rfl fun x _ => by unfold coneK; simp [x.2]).trans
      (sum_place (fun z => (if z.2 ≤ z.1 then (1:ℝ) else 0) * castK p z k * castK p z l)
        fun z h => by simp [h])]
  simp_rw [ind_eq, add_mul, Finset.sum_add_distrib]
  congr 1
  · field_simp
  · rw [Fintype.sum_prod_type]
    simp only [ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    simp_rw [castK_diag]
    rw [Finset.sum_eq_single k]
    · by_cases hkl : k = l <;> simp [hkl]
    · intro b _ hb; simp [hb]
    · intro h; exact absurd (Finset.mem_univ k) h

/-- **At an even split, heard in full with unit places**: `¼` everywhere plus `(n + 2)/4` on the
diagonal. -/
theorem unitForm_half (hn : 0 < n) (k l : Fin n) :
    unitForm n (1 / 2) k l = 1 / 4 + (if k = l then ((n:ℝ) + 2) / 4 else 0) := by
  have hn' : (n:ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  rw [unitForm_eq, latA_eq hn, mLine_half]
  split_ifs <;> field_simp <;> ring

theorem unit_apply (hn : 0 < n) (φ : Fin n → ℝ) (k : Fin n) :
    ∑ l, unitForm n (1 / 2) k l * φ l = ((n:ℝ) + 2) / 4 * φ k + 1 / 4 * ∑ l, φ l := by
  simp_rw [unitForm_half hn, add_mul, Finset.sum_add_distrib, ite_mul, zero_mul,
    Finset.sum_ite_eq, Finset.mem_univ, ite_true, ← Finset.mul_sum]
  ring

/-- The level pattern is returned `(n + 1)/2`-fold. -/
theorem unit_level (hn : 0 < n) : HasEigen (unitForm n (1 / 2)) (((n:ℝ) + 1) / 2) (fun _ => 1) := by
  refine ⟨fun h => by have := congrFun h ⟨0, hn⟩; simp at this, fun k => ?_⟩
  rw [unit_apply hn]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  ring

/-- Every pattern of zero sum is returned `(n + 2)/4`-fold. -/
theorem unit_zero_sum (hn : 0 < n) (φ : Fin n → ℝ) (hφ : ∑ l, φ l = 0) (k : Fin n) :
    ∑ l, unitForm n (1 / 2) k l * φ l = ((n:ℝ) + 2) / 4 * φ k := by
  rw [unit_apply hn, hφ]; ring

/-- **The characteristic values are exactly `(n + 1)/2` and `(n + 2)/4`.** -/
theorem unit_spectrum (hn : 0 < n) {μ : ℝ} {u : Fin n → ℝ} (h : HasEigen (unitForm n (1 / 2)) μ u) :
    μ = ((n:ℝ) + 1) / 2 ∨ μ = ((n:ℝ) + 2) / 4 := by
  have he : ∀ k, ((n:ℝ) + 2) / 4 * u k + 1 / 4 * ∑ l, u l = μ * u k := fun k => by
    rw [← unit_apply hn]; exact h.2 k
  by_cases hs : ∑ l, u l = 0
  · right
    obtain ⟨k, hk⟩ : ∃ k, u k ≠ 0 := by
      by_contra hc; push Not at hc; exact h.1 (funext hc)
    have := he k; rw [hs] at this
    have : (μ - ((n:ℝ) + 2) / 4) * u k = 0 := by linarith
    rcases mul_eq_zero.mp this with h1 | h1
    · linarith
    · exact absurd h1 hk
  · left
    have hsum : ∑ k, (((n:ℝ) + 2) / 4 * u k + 1 / 4 * ∑ l, u l) = ∑ k, μ * u k :=
      Finset.sum_congr rfl fun k _ => he k
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
    rw [← Finset.mul_sum] at hsum
    have : (μ - ((n:ℝ) + 1) / 2) * ∑ l, u l = 0 := by linear_combination -hsum
    rcases mul_eq_zero.mp this with h1 | h1
    · linarith
    · exact absurd h1 hs

theorem unitForm_nonneg (k l : Fin n) : 0 ≤ unitForm n (1 / 2) k l :=
  form_nonneg (coneK_nonneg (by norm_num) (by norm_num)) (fun _ => zero_le_one) k l

/-- `(n + 1)/2` bounds the quadratic form: it is the largest value. -/
theorem unit_bound (hn : 0 < n) : IsRayleighBound (unitForm n (1 / 2)) (((n:ℝ) + 1) / 2) := by
  have hB : IsAreaBound (unitForm n (1 / 2)) (fun _ => 1) (((n:ℝ) + 1) / 2) :=
    bound_of_rows unitForm_nonneg (fun k l => form_symm _ _ k l) fun k => by
      have := (unit_level hn).2 k
      simp only [mul_one] at this; rw [this, mul_one]
  intro u
  have := hB u
  simpa [normSq] using this

/-- The number of places is `n (n + 1)/2`. -/
theorem card_place : (Fintype.card (ConeSwitch.Place n) : ℝ) = (n:ℝ) * ((n:ℝ) + 1) / 2 := by
  have e1 : (Fintype.card (ConeSwitch.Place n) : ℝ) = ∑ _x : ConeSwitch.Place n, (1:ℝ) := by simp
  have e2 : ∑ _x : ConeSwitch.Place n, (1:ℝ) =
      ∑ z : Fin n × Fin n, (if z.2 ≤ z.1 then (1:ℝ) else 0) :=
    (Finset.sum_congr rfl fun x _ => by simp [x.2]).trans
      (sum_place (fun z => if z.2 ≤ z.1 then (1:ℝ) else 0) fun z h => by simp [h])
  rw [e1, e2]
  simp_rw [ind_eq]
  rw [Finset.sum_add_distrib, Fintype.sum_prod_type, Fintype.sum_prod_type]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true, row_sum, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hs := ObeliskV1.AnyMedium.sum_half n
  rw [← Fin.sum_univ_eq_sum_range (fun i => (i:ℝ) + 1 / 2) n, Finset.sum_add_distrib] at hs
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul] at hs ⊢
  linear_combination hs

/-- **The largest value is places ÷ cells.** -/
theorem unit_top_eq (hn : 0 < n) :
    ((n:ℝ) + 1) / 2 = (Fintype.card (ConeSwitch.Place n) : ℝ) / n := by
  have hn' : (n:ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  rw [card_place]; field_simp

theorem fullT_eq {X S : Type*} [Fintype S] (K : X → S → ℝ) (σ : ℝ) :
    (fun x y => loopM K (fun k => 1 / (fun _ => (1:ℝ)) k) (fun _ => σ) x y * (fun _ => (1:ℝ)) y) =
      fullT K σ := by
  funext x y; simp [fullT]

/-- **The switch, heard in full with unit places, sharp casting at an even split**: a state that
is not silence exists exactly when `γ·σ·(n + 1)/2 > 1`, i.e. `γ·σ > 2/(n + 1)`. -/
theorem full_switch (hn : 0 < n) {σ : ℝ} (hσ : 0 ≤ σ) {g : ℝ → ℝ} {γ : ℝ} (hg : Response g γ) :
    (∃ e : ConeSwitch.Place n → ℝ, (∀ x, 0 ≤ e x) ∧ e ≠ 0 ∧
        loopMap (fullT (coneK (1 / 2)) σ) 0 g e = e) ↔ 1 < γ * (σ * (((n:ℝ) + 1) / 2)) := by
  have := ObeliskV1.ConeWithStores.place_nonempty hn
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hB : IsAreaBound (form (coneK (n := n) (1 / 2)) (fun _ => 1)) (fun _ => 1)
      (((n:ℝ) + 1) / 2) :=
    bound_of_rows unitForm_nonneg (fun k l => form_symm _ _ k l) fun k => by
      have := (unit_level hn).2 k
      simp only [mul_one] at this; rw [mul_one]; exact this.le
  rw [← fullT_eq]
  exact switch_any hg (coneK (1 / 2)) (coneK_nonneg (by norm_num) (by norm_num)) (fun _ => 1)
    (fun _ => one_pos) (fun _ => 1) (fun _ => one_pos) hσ (by positivity) (fun _ => 1)
    (fun _ => zero_le_one) (fun h => by have := congrFun h ⟨0, hn⟩; simp at this)
    (fun k => by have := (unit_level hn).2 k; simp only [mul_one] at this ⊢; exact this) hB

end unit

/-! ## 4. Any lossless medium, unit count -/

section unitAny
variable {X S : Type*} [Fintype X] [Fintype S] {g : ℝ → ℝ} {γ : ℝ}

/-- **Heard in full with unit places, the largest value is at least places ÷ cells**, for every
lossless medium: any bound `μ` of the unit-weighted surface form satisfies
`#places ≤ μ · #cells`. -/
theorem unit_lower {K : X → S → ℝ} (hL : Lossless K) {μ : ℝ}
    (hB : IsAreaBound (form K (fun _ => 1)) (fun _ => 1) μ) :
    (Fintype.card X : ℝ) ≤ μ * Fintype.card S := by
  have h1 := lower_of_bound hB
  rw [show ∑ k, ∑ l, form K (fun _ => 1) k l = ∑ k, back K (fun _ => 1) k from rfl] at h1
  simp_rw [back_eq_reach hL] at h1
  rw [sum_reach hL] at h1
  simpa using h1

/-- Equality exactly when every cell receives the same. -/
theorem unit_level_iff {K : X → S → ℝ} (hL : Lossless K) {μ : ℝ}
    (hB : IsAreaBound (form K (fun _ => 1)) (fun _ => 1) μ) :
    (Fintype.card X : ℝ) = μ * Fintype.card S ↔ ∀ k, reach K (fun _ => 1) k = μ := by
  have hl := level_iff (form_symm K (fun _ => 1)) hB
  rw [show ∑ k, ∑ l, form K (fun _ => 1) k l = ∑ k, back K (fun _ => 1) k from rfl] at hl
  simp_rw [back_eq_reach hL] at hl
  rw [show (∀ k, ∑ l, form K (fun _ => 1) k l = μ * 1) ↔ ∀ k, reach K (fun _ => 1) k = μ from
    forall_congr' fun k => by rw [← back_eq_reach hL, mul_one]; rfl] at hl
  rw [sum_reach hL] at hl
  rw [← hl]; simp

/-- **The switch, heard in full with unit places, for any medium** (C-044 through `switch_any`):
with `μ > 0` the largest value of the unit-weighted surface form (a non-negative pattern with value
`μ`, and `μ` a bound), a state that is not silence exists exactly when `γ·σ·μ > 1`. -/
theorem full_switch_any [Nonempty X] (hg : Response g γ) {K : X → S → ℝ} (hK : ∀ x k, 0 ≤ K x k)
    {σ : ℝ} (hσ : 0 ≤ σ) {μ : ℝ} (hμ : 0 < μ) (ψ : S → ℝ) (hψ0 : ∀ k, 0 ≤ ψ k) (hψ : ψ ≠ 0)
    (heig : ∀ k, ∑ l, form K (fun _ => 1) k l * ψ l = μ * 1 * ψ k)
    (hB : IsAreaBound (form K (fun _ => 1)) (fun _ => 1) μ) :
    (∃ e : X → ℝ, (∀ x, 0 ≤ e x) ∧ e ≠ 0 ∧ loopMap (fullT K σ) 0 g e = e) ↔ 1 < γ * (σ * μ) := by
  rw [← fullT_eq]
  exact switch_any hg K hK (fun _ => 1) (fun _ => one_pos) (fun _ => 1) (fun _ => one_pos) hσ hμ
    ψ hψ0 hψ heig hB

/-- **Heard in full with unit places, the switch is on whenever `γ·σ·#places/#cells > 1`**, for
every lossless medium. -/
theorem full_switch_of [Nonempty X] [Nonempty S] (hg : Response g γ) {K : X → S → ℝ}
    (hK : ∀ x k, 0 ≤ K x k) (hL : Lossless K) {σ : ℝ} (hσ : 0 ≤ σ)
    (h : 1 < γ * (σ * ((Fintype.card X : ℝ) / Fintype.card S))) :
    ∃ e : X → ℝ, (∀ x, 0 ≤ e x) ∧ e ≠ 0 ∧ loopMap (fullT K σ) 0 g e = e := by
  obtain ⟨μ, ψ, hψ0, hψ, heig, hB⟩ := top_nonneg (form_nonneg hK fun _ => zero_le_one)
    (form_symm K (fun _ => 1)) (s := fun _ => (1:ℝ)) (fun _ => one_pos)
  have hS : (0:ℝ) < Fintype.card S := by exact_mod_cast Fintype.card_pos
  have hX : (0:ℝ) < Fintype.card X := by exact_mod_cast Fintype.card_pos
  have hlow := unit_lower hL hB
  have hle : (Fintype.card X : ℝ) / Fintype.card S ≤ μ := by rw [div_le_iff₀ hS]; exact hlow
  have hμ : 0 < μ := lt_of_lt_of_le (by positivity) hle
  refine (full_switch_any hg hK hσ hμ ψ hψ0 hψ heig hB).mpr ?_
  have hγσ : 0 ≤ γ * σ := mul_nonneg hg.slope_nonneg hσ
  nlinarith [mul_le_mul_of_nonneg_left hle hγσ]

end unitAny

/-! ## 5. The three side by side -/

section sideBySide
variable {n : ℕ} {g : ℝ → ℝ} {γ : ℝ}

/-- **Statement 5, flat slice.** Sharp casting at an even split: heard in full with unit places the
switch is at `γ·σ·(n + 1) = 2`; per unit of surface (C-057) at `γ·σ = 2`; shared out at `γ·σ = 1`. -/
theorem three_flat (hn : 0 < n) {σ : ℝ} (hσ : 0 ≤ σ) (hg : Response g γ) :
    ((∃ e : ConeSwitch.Place n → ℝ, (∀ x, 0 ≤ e x) ∧ e ≠ 0 ∧
        loopMap (fullT (coneK (1 / 2)) σ) 0 g e = e) ↔ 2 < γ * σ * ((n:ℝ) + 1)) ∧
    ((∃ e : ConeSwitch.Place n → ℝ, (∀ x, 0 ≤ e x) ∧ e ≠ 0 ∧
        loopMap (placeT (coneK (1 / 2)) coneA (1 / n) σ) 0 g e = e) ↔ 2 < γ * σ) ∧
    ((∃ e : ConeSwitch.Place n → ℝ, (∀ x, 0 ≤ e x) ∧ e ≠ 0 ∧
        loopMap (sharedT (coneK (1 / 2)) coneA (fun _ => σ)) 0 g e = e) ↔ 1 < γ * σ) := by
  refine ⟨?_, cone_switch_half hn hσ hg, shared_flat_switch hn (by norm_num) (by norm_num) hσ hg⟩
  rw [full_switch hn hσ hg]
  constructor <;> intro h <;> nlinarith

/-- **Statement 5, round the axis.** For `0 ≤ p < 1` and any positive gain and share with
`γ·σ ≤ 1`: on every lattice fine enough (`n > 2/(γσ(1 − p)²)`) the reply per unit of surface
(C-059's `axisT`) has a state that is not silence, while the shared-out reply has none, on every
lattice. -/
theorem axis_contrast {p : ℝ} (h0 : 0 ≤ p) (h1 : p < 1) {σ : ℝ} (hσ : 0 < σ) (hg : Response g γ)
    (hγ : 0 < γ) (hle : γ * σ ≤ 1) (hn : 0 < n) (hN : 2 / (γ * σ * (1 - p) ^ 2) < n) :
    (∃ e : ConeSwitch.Place n → ℝ, (∀ x, 0 ≤ e x) ∧ e ≠ 0 ∧ loopMap (axisT n p σ) 0 g e = e) ∧
    ¬ (∃ e : ConeSwitch.Place n → ℝ, (∀ x, 0 ≤ e x) ∧ e ≠ 0 ∧
        loopMap (sharedT (coneK p) volP (fun _ => σ)) 0 g e = e) := by
  refine ⟨axis_switch_eventually h0 h1 hσ hg hγ n hN, fun h => ?_⟩
  have := (shared_axis_switch hn h0 h1.le hσ.le hg).mp h
  linarith

end sideBySide

/-! ## 6. Shared out, with stores -/

section stores
open ObeliskV1.WholeSystem ObeliskV1.WholeSystemRuns ObeliskV1.InteriorStore ObeliskV1.CoupledMemory
variable {X S : Type*} [Fintype X] [Fintype S]

/-- ADDED candidate encoding, adopts nothing. **The cone with stores, reply shared out** (C-052's
`System`). Place `x`'s sending reaches the store of cell `k` with weight
`a x · M x k / reach M a k`: what a store counts as arriving is the arrival divided by the cell's
feed. The patch's reply reaches place `x` with weight `M x k`: in proportion to the place's share
`a x · M x k / reach M a k` of the feed, per unit of the place's weight. Every patch is `P`, every
place answers `g`, no drive. -/
def sharedSys (M : X → S → ℝ) (a : X → ℝ) (P : Patch) (g : ℝ → ℝ) : System X S where
  K x k := a x * M x k / reach M a k
  R k x := M x k
  P _ := P
  g _ := g
  f _ := 0

/-- A level sending `u` arrives, per unit of feed, as `u` at every fed cell. -/
theorem sharedSys_arrivals_level (M : X → S → ℝ) (a : X → ℝ) (P : Patch) (g : ℝ → ℝ) (u : ℝ)
    {k : S} (hk : reach M a k ≠ 0) : (sharedSys M a P g).arrivals (fun _ => u) k = u := by
  unfold System.arrivals
  simp only [sharedSys]
  rw [show ∑ x, a x * M x k / reach M a k * u = reach M a k / reach M a k * u by
    unfold reach; rw [Finset.sum_div, Finset.sum_mul]]
  rw [div_self hk, one_mul]

/-- **A level sending is returned level, at every split and for every lossless medium**: the
return to every place is the patch's resting reply `P.sentBack u` to the arrival `u`. -/
theorem sharedSys_level {M : X → S → ℝ} (hM : ∀ x k, 0 ≤ M x k) (hL : Lossless M) {a : X → ℝ}
    (ha : ∀ x, 0 < a x) (P : Patch) (g : ℝ → ℝ) (u : ℝ) :
    (sharedSys M a P g).sendMap (fun _ => u) = fun _ => g (P.sentBack u) := by
  funext x
  have hk : ∀ k, M x k * P.sentBack ((sharedSys M a P g).arrivals (fun _ => u) k) =
      M x k * P.sentBack u := by
    intro k
    by_cases h : reach M a k = 0
    · rw [K_zero_of_feed hM ha h x]; ring
    · rw [sharedSys_arrivals_level M a P g u h]
  show g (∑ k, M x k * P.sentBack ((sharedSys M a P g).arrivals (fun _ => u) k) + 0) = _
  rw [Finset.sum_congr rfl fun k _ => hk k, ← Finset.sum_mul, hL x, one_mul, add_zero]

/-- **With a uniform share the whole system's return is the shared-out round trip**: for a patch
that always sends back the share `σ` (C-058's `shareP`) and a non-negative sending, the whole
system's map is C-044's loop on `sharedT`. -/
theorem sharedSys_uniform {M : X → S → ℝ} (hM : ∀ x k, 0 ≤ M x k) {a : X → ℝ}
    (ha : ∀ x, 0 < a x) {σ : ℝ} (h0 : 0 ≤ σ) (h1 : σ ≤ 1) (g : ℝ → ℝ) {e : X → ℝ}
    (he : ∀ x, 0 ≤ e x) :
    (sharedSys M a (ObeliskV1.ConeWithStores.shareP σ h0 h1) g).sendMap e =
      loopMap (sharedT M a (fun _ => σ)) 0 g e := by
  funext x
  have harr : ∀ k, 0 ≤ (sharedSys M a (ObeliskV1.ConeWithStores.shareP σ h0 h1) g).arrivals e k :=
    fun k => Finset.sum_nonneg fun y _ =>
      mul_nonneg (div_nonneg (mul_nonneg (ha y).le (hM y k)) (reach_nonneg hM ha k)) (he y)
  have hsb : ∀ I, (ObeliskV1.ConeWithStores.shareP σ h0 h1).sentBack I = σ * max I 0 := fun _ => rfl
  show g (∑ k, M x k * (ObeliskV1.ConeWithStores.shareP σ h0 h1).sentBack
      ((sharedSys M a (ObeliskV1.ConeWithStores.shareP σ h0 h1) g).arrivals e k) + 0) =
    g (∑ y, sharedT M a (fun _ => σ) x y * e y + 0)
  congr 2
  simp_rw [hsb]
  simp_rw [max_eq_left (harr _)]
  unfold System.arrivals sharedT loopM
  simp only [sharedSys]
  simp_rw [Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun k _ => by ring

variable {κ lam γ : ℝ}

/-- **The level resting states, shared out, are the one-place, one-patch family's with the same
constants and the full gain**, for every lossless medium and every positive place weights. -/
theorem shared_level_fixed_iff [Nonempty X] {M : X → S → ℝ} (hM : ∀ x k, 0 ≤ M x k)
    (hL : Lossless M) {a : X → ℝ} (ha : ∀ x, 0 < a x) (hκ : 0 < κ) (hl : 0 < lam) (u : ℝ) :
    (sharedSys M a (famPatch hκ hl) (answer γ)).sendMap (fun _ => u) = (fun _ => u) ↔
      (famSystem hκ hl γ).sendMap (fun _ => u) = fun _ => u := by
  rw [sharedSys_level hM hL ha]
  have hf : (famSystem hκ hl γ).sendMap (fun _ => u) =
      fun _ => answer γ ((famPatch hκ hl).sentBack u) := by
    funext v
    simp [System.sendMap, System.returnAt, System.arrivals, famSystem]
  rw [hf]
  obtain ⟨x0⟩ := ‹Nonempty X›
  constructor
  · intro h; funext v; exact congrFun h x0
  · intro h; funext x; exact congrFun h ()

/-- The family's level rest in C-049's form: a store `ρ` with `(ρ, u)` a rest. -/
theorem fam_level_rest_iff (hκ : 0 < κ) (hl : 0 < lam) (hγ : 0 ≤ γ) (u : ℝ) :
    (famSystem hκ hl γ).sendMap (fun _ => u) = (fun _ => u) ↔
      ∃ ρ, plainRate κ u lam ρ = 0 ∧ answer γ (ρ * u) = u := by
  constructor
  · intro h
    have hval := congrFun h ()
    have hu : 0 ≤ u := by rw [← hval]; exact answer_nonneg hγ _
    rw [fam_sendMap hκ hl (e := fun _ => u) hu] at hval
    exact ⟨_, (plain_rest_iff (by positivity)).2 rfl, hval⟩
  · rintro ⟨ρ, h1, h2⟩
    have hu : 0 ≤ u := by rw [← h2]; exact answer_nonneg hγ _
    have hρ := (plain_rest_iff (by positivity)).1 h1
    funext v
    cases v
    rw [fam_sendMap hκ hl (e := fun _ => u) hu]
    show answer γ (plainRest κ u lam * u) = u
    rw [← hρ]; exact h2

/-- **The fold, low gain, shared out**: for `0 ≤ γ ≤ 1` only silence is a level resting state. -/
theorem shared_fold_low [Nonempty X] {M : X → S → ℝ} (hM : ∀ x k, 0 ≤ M x k) (hL : Lossless M)
    {a : X → ℝ} (ha : ∀ x, 0 < a x) (hκ : 0 < κ) (hl : 0 < lam) (hγ0 : 0 ≤ γ) (hγ : γ ≤ 1)
    (u : ℝ) :
    (sharedSys M a (famPatch hκ hl) (answer γ)).sendMap (fun _ => u) = (fun _ => u) ↔ u = 0 := by
  rw [shared_level_fixed_iff hM hL ha hκ hl, fam_level_rest_iff hκ hl hγ0]
  constructor
  · rintro ⟨ρ, h1, h2⟩
    exact (ObeliskV1.RecordSharpenings.rest_low_gain hκ hl hγ0 hγ h1 h2).2
  · rintro rfl
    exact ⟨0, by simp [plainRate], by simp [answer_of_nonpos]⟩

/-- **The fold, below the threshold, shared out**: for `γ ≥ 1` with `(γ − 1)² < 4λ/κ`, only
silence is a level resting state. -/
theorem shared_fold_below [Nonempty X] {M : X → S → ℝ} (hM : ∀ x k, 0 ≤ M x k) (hL : Lossless M)
    {a : X → ℝ} (ha : ∀ x, 0 < a x) (hκ : 0 < κ) (hl : 0 < lam) (hγ : 1 ≤ γ)
    (hD : (γ - 1) ^ 2 < 4 * lam / κ) (u : ℝ) :
    (sharedSys M a (famPatch hκ hl) (answer γ)).sendMap (fun _ => u) = (fun _ => u) ↔ u = 0 := by
  rw [shared_level_fixed_iff hM hL ha hκ hl, fam_level_rest_iff hκ hl (by linarith)]
  constructor
  · rintro ⟨ρ, h1, h2⟩
    exact ((ObeliskV1.RecordSharpenings.fold_below hκ hl hγ hD ρ u).1 ⟨h1, h2⟩).2
  · rintro rfl
    exact ⟨0, by simp [plainRate], by simp [answer_of_nonpos]⟩

/-- **The fold, at the threshold, shared out**: one further level resting state, `u = (γ − 1)/2`. -/
theorem shared_fold_at [Nonempty X] {M : X → S → ℝ} (hM : ∀ x k, 0 ≤ M x k) (hL : Lossless M)
    {a : X → ℝ} (ha : ∀ x, 0 < a x) (hκ : 0 < κ) (hl : 0 < lam) (hγ : 1 ≤ γ)
    (hD : (γ - 1) ^ 2 = 4 * lam / κ) (u : ℝ) :
    (sharedSys M a (famPatch hκ hl) (answer γ)).sendMap (fun _ => u) = (fun _ => u) ↔
      u = 0 ∨ u = (γ - 1) / 2 := by
  rw [shared_level_fixed_iff hM hL ha hκ hl, fam_level_rest_iff hκ hl (by linarith)]
  constructor
  · rintro ⟨ρ, h1, h2⟩
    rcases (ObeliskV1.RecordSharpenings.fold_at hκ hl hγ hD ρ u).1 ⟨h1, h2⟩ with ⟨-, h⟩ | ⟨h, -⟩
    · left; exact h
    · right; exact h
  · rintro (rfl | rfl)
    · exact ⟨0, by simp [plainRate], by simp [answer_of_nonpos]⟩
    · have hv : 0 ≤ (γ - 1) / 2 := by linarith
      refine ⟨plainRest κ ((γ - 1) / 2) lam, ?_⟩
      have hρ : plainRest κ ((γ - 1) / 2) lam * (κ * ((γ - 1) / 2) + lam) =
          κ * ((γ - 1) / 2) := by
        have hA : κ * ((γ - 1) / 2) + lam ≠ 0 :=
          ne_of_gt (by have := mul_nonneg hκ.le hv; linarith)
        unfold plainRest; rw [div_mul_cancel₀ _ hA]
      exact (ObeliskV1.RecordSharpenings.fold_at hκ hl hγ hD _ _).2 (Or.inr ⟨rfl, hρ⟩)

/-- **The fold, above the threshold, shared out**: exactly silence, the family's middle and upper
states, with the same constants and the full gain. -/
theorem shared_fold_above [Nonempty X] {M : X → S → ℝ} (hM : ∀ x k, 0 ≤ M x k) (hL : Lossless M)
    {a : X → ℝ} (ha : ∀ x, 0 < a x) (hκ : 0 < κ) (hl : 0 < lam) (hγ : 1 ≤ γ)
    (hD : 4 * lam / κ < (γ - 1) ^ 2) (u : ℝ) :
    (sharedSys M a (famPatch hκ hl) (answer γ)).sendMap (fun _ => u) = (fun _ => u) ↔
      u = 0 ∨ u = eMid κ lam γ ∨ u = eUp κ lam γ := by
  rw [shared_level_fixed_iff hM hL ha hκ hl, fam_fixed_iff hκ hl hγ hD]

/-- **Where the fold is**: for `γ ≥ 1`, `(γ − 1)² = 4λ/κ` exactly when `γ = 1 + 2√(λ/κ)`. -/
theorem fold_gain_iff (hκ : 0 < κ) (hl : 0 < lam) (hγ : 1 ≤ γ) :
    (γ - 1) ^ 2 = 4 * lam / κ ↔ γ = 1 + 2 * Real.sqrt (lam / κ) := by
  have hq : 0 ≤ lam / κ := div_nonneg hl.le hκ.le
  have hsq : (2 * Real.sqrt (lam / κ)) ^ 2 = 4 * lam / κ := by
    rw [mul_pow, Real.sq_sqrt hq]; ring
  have ht : 0 ≤ 2 * Real.sqrt (lam / κ) := by positivity
  constructor
  · intro h
    have h2 : (γ - 1) ^ 2 = (2 * Real.sqrt (lam / κ)) ^ 2 := by rw [h, hsq]
    have := (pow_left_inj₀ (by linarith : (0:ℝ) ≤ γ - 1) ht two_ne_zero).mp h2
    linarith
  · intro h
    rw [show γ - 1 = 2 * Real.sqrt (lam / κ) by linarith, hsq]

/-- **Corollary, flat slice**: C-057's lattice with sharp casting at any split and places weighted
by area, stores shared out: the level resting states are the family's with the full gain. -/
theorem shared_cone_level_fixed_iff {n : ℕ} (hn : 0 < n) {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1)
    (hκ : 0 < κ) (hl : 0 < lam) (u : ℝ) :
    (sharedSys (coneK (n := n) p) coneA (famPatch hκ hl) (answer γ)).sendMap (fun _ => u) =
        (fun _ => u) ↔ (famSystem hκ hl γ).sendMap (fun _ => u) = fun _ => u := by
  have := ObeliskV1.ConeWithStores.place_nonempty hn
  exact shared_level_fixed_iff (coneK_nonneg h0 h1) (coneK_lossless p) coneA_pos hκ hl u

/-- **Corollary, round the axis**: C-059's lattice with sharp casting at any split and places
weighted by volume, stores shared out: the same level resting states, the same fold. -/
theorem shared_axis_level_fixed_iff {n : ℕ} (hn : 0 < n) {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1)
    (hκ : 0 < κ) (hl : 0 < lam) (u : ℝ) :
    (sharedSys (coneK (n := n) p) volP (famPatch hκ hl) (answer γ)).sendMap (fun _ => u) =
        (fun _ => u) ↔ (famSystem hκ hl γ).sendMap (fun _ => u) = fun _ => u := by
  have := ObeliskV1.ConeWithStores.place_nonempty hn
  exact shared_level_fixed_iff (coneK_nonneg h0 h1) (coneK_lossless p) volP_pos hκ hl u

end stores

end

end ObeliskV1.ReplyCount
