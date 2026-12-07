import Mathlib
import ObeliskV6.Analysis.V1.SurfaceLoop
import ObeliskV6.Analysis.V1.ArrivalProfile
import ObeliskV6.Analysis.V1.ConeSwitch
import ObeliskV6.Analysis.V1.RoundTheAxis
import ObeliskV6.Analysis.V1.ConeLitState

/-! **Carried into v6** from obelisk v1 (GitHub `obelisk-theory`), `theory/proofs/lean/Obelisk/AnyMedium.lean` at main `3a067ad6` (contained in obelisk-theory main `6eb1683`); Lean 4.34. Namespace `Obelisk` is renamed `ObeliskV1`; imports point here. Proofs unchanged except local fixes for Lean 4.36 and the Physlib Mathlib. Quotations of the owner inside comments are replaced by a marker; the words stay in the source repository. v1 has its own geometry; nothing here is stated on the primitives of `Obelisk/Primitives.lean`. Record labels (W-, TC-, R-, S-) are v1's. -/


/-!
# The switch for any medium (ADDED candidate encoding, adopts nothing)

Agent-written (Claude Code subagent alpha-trion for the session e13cf057, 2026-11-12),
**tracker #181**. Brief and results: `records/runs/20261112-any-medium/brief.md`,
`records/runs/20261112-any-medium/RESULTS.md`. In the build root since 2026-11-13 (imported by
`Obelisk.lean` as a module the trunk uses, tracker #211; outside it before): `lake build` builds it,
as does `lake build ObeliskV1.AnyMedium`; axioms in `check/AnyMediumAxioms.lean`.
No existing module is changed. It uses `Obelisk.SurfaceLoop` (C-044: `loopM`, `loopMap`,
`Response`, `switch_on`, `Irreducible`, `HasEigen`, `IsRayleighBound`, `quad`, `normSq`),
`Obelisk.ConeSwitch` (C-057: `Place`, `tri`, `castK`, `coneK`, `coneA`, `latA`, `placeT`, `mid`),
`Obelisk.RoundTheAxis` (C-059: `vol`, `area`, `volP`, `wA`, `IsAreaBound`, `exists_top`,
`no_switch_of_surface`), `Obelisk.ConeLitState` (C-062: `loopM_pos`, `irreducible_of_links`,
`lit_unique_of`, `place_eig`) and `Obelisk.ArrivalProfile` (C-054: `sharpDensity`).

**ADDED candidate encoding, adopts nothing.** Every definition below is an agent's encoding. A
*medium* is any table `K x k ≥ 0`: the share of what place `x` sends that reaches surface cell
`k`. It is *lossless* when every place's shares add up to one. No medium is chosen for the theory:
every result is stated for all media (or all lossless media), and two examples (sharp casting,
C-057; even smearing over the strip, C-054 item 2) are worked as instances, not as proposals.
The standing assumptions of `ConeSwitch` (flat slice, lattice of `n` cells, places weighted by
area) and of `RoundTheAxis` (places weighted by volume, cells by ring area) are kept, each an
example chosen to isolate the geometry. Nothing here is read as, or measures, activation. No
meaning is proposed for any held item, for the 45° angle or for A. No way of counting is proposed
for the theory. No law is chosen. No definition is motivated by Canonicle or any other application.

## What is proved (plain words)

* **General form** (`form`, `back`, `reach`). For places weighted by `a > 0` and cells by `s > 0`,
  the round trip seen from the surface is the symmetric non-negative form
  `G k l = Σ_x a x · K x k · K x l`, read against `Σ s_k u_k²`. Its largest value `μ` exists with a
  non-negative pattern (`top_nonneg`); `Σ_k back_k ≤ μ · Σ_k s_k` (`lower_of_bound`), where `back_k`
  is what a level surface pattern brings back to cell `k`; `μ ≤ B` whenever `back_k ≤ B · s_k` at
  every cell (`top_le_of_back`); `μ · Σ s = Σ back` exactly when `back_k / s_k` is the same at every
  cell (`level_iff`); and `Σ_k m_k² / s_k ≤ μ · Σ_x a x · p x²` for every place pattern `p`, `m` what
  it sends (`cs_lower`). For a lossless medium `back` is the arrival under level sending.
* **The switch for any medium** (`switch_any`). With the share `σ ≥ 0` sent back and a response in
  C-044's class with slope `γ`, a non-zero self-sustained state exists exactly when `γ·σ·μ > 1`.
  No positivity of the pattern beyond non-negativity is needed.
* **Flat slice, every lossless medium** (`mean_arrival`, `flat_half_le`, `flat_le_arrival`,
  `flat_half_iff`, `flat_level_eigen`, `flat_cs`, `flat_switch`, `flat_switch_of_two`,
  `flat_no_switch_of`). The mean arrival is exactly `1/2`; `1/2 ≤ μ ≤` every bound on the
  arrivals; `μ = 1/2` exactly when the arrival is `1/2` at every cell (then the level pattern is a
  leading pattern); `μ ≥ (2/n)·Σ_k arrival_k²`; the switch is `γσμ > 1`, so it is on whenever
  `γσ > 2` and off whenever `γσ·B ≤ 1` for a bound `B` on the arrivals.
* **One lit state** (`flat_irreducible_of_cast`, `irreducible_of_hub`, `flat_lit_unique`). If every
  place sends a positive share to both of its own cast cells (or some cell receives from every
  place) and `σ > 0`, the round trip is connected and above the switch there is exactly one lit
  state, positive at every place.
* **Sharp casting recovered** (`coneK_lossless`, `surf_coneK`, `arrival_coneK`,
  `sharp_arrival_le`, `sharp_arrival_attained`, `sharp_level_iff`). The arrival is C-054's line; the
  greatest arrival on the lattice is exactly `1/2 + |2p − 1|·(n − 1)/(2n)`; it is level exactly
  when `p = 1/2` or `n = 1`.
* **Media with loss** (`back_le_reach`, `flat_lossy`, `loss_counterexample`). The bounds hold with
  what comes back (`ret`, `back`) in place of the arrival, and what comes back is at most the
  arrival; the brief's "the mean arrival in place of 1/2" is false: a uniform loss `1 − t` on sharp
  casting at an even split has mean arrival `t/2` but largest value `t²/2`.
* **Even smearing** (`smearK`, `smearK_lossless`, `smear_irreducible`, `smear_arrival_zero`,
  `smear_arrival_zero_lt`, `smear_half_lt`, `smear_small`, `smear_arrival_le`, `smear_top`).
  Lossless and connected; `n·arrival` at the cell nearest A is `H_n − 1/2`; on three or more cells
  the arrivals are not level, so `μ > 1/2`; on one or two cells they are level and `μ = 1/2`; at
  every cell `arrival ≤ log 2 + (1/2 + log n)/n`, so `1/2 < μ ≤ log 2 + (1/2 + log n)/n` for
  `n ≥ 3`.
* **Round the axis** (`sum_volP`, `sum_area`, `axisLoop`, `IsAxisTop`, `axis_top`, `axis_mean_le`,
  `axis_le`, `axis_level_iff`, `axis_switch`, `areaK_top`). With places weighted by volume and cells
  by ring area, the mean arrival per unit area is `2/3 − 1/(6 n²)`; every lossless medium's largest
  value is at least that and at most any bound on the arrival per unit area, with equality at the
  lower end exactly when the arrival per unit area is level; the switch is `γσμ > 1`; spreading
  over the whole surface in proportion to ring area is a lossless medium that attains the lower end.
-/

namespace ObeliskV1.AnyMedium
noncomputable section
open Finset ObeliskV1.SurfaceLoop ObeliskV1.ConeSwitch ObeliskV1.RoundTheAxis

/-! ## 1. Any medium, any weights -/

section general
variable {X S : Type*} [Fintype X] [Fintype S]

/-- ADDED candidate encoding, adopts nothing. The round trip seen from the surface for a medium
`K` and place weights `a` (unit share sent back): `G k l = Σ_x a x · K x k · K x l`. -/
def form (K : X → S → ℝ) (a : X → ℝ) (k l : S) : ℝ := ∑ x, a x * K x k * K x l

/-- ADDED candidate encoding, adopts nothing. What reaches cell `k` when every place sends one
unit: `Σ_x a x · K x k`. -/
def reach (K : X → S → ℝ) (a : X → ℝ) (k : S) : ℝ := ∑ x, a x * K x k

/-- ADDED candidate encoding, adopts nothing. What a level surface pattern brings back to cell `k`
through the round trip: the row sum `Σ_l G k l`. -/
def back (K : X → S → ℝ) (a : X → ℝ) (k : S) : ℝ := ∑ l, form K a k l

/-- ADDED candidate encoding, adopts nothing. A medium loses nothing on the way: every place's
shares add up to one. -/
def Lossless (K : X → S → ℝ) : Prop := ∀ x, ∑ k, K x k = 1

omit [Fintype S] in
theorem form_symm (K : X → S → ℝ) (a : X → ℝ) (k l : S) : form K a k l = form K a l k := by
  unfold form; exact Finset.sum_congr rfl fun x _ => by ring

omit [Fintype S] in
theorem form_nonneg {K : X → S → ℝ} (hK : ∀ x k, 0 ≤ K x k) {a : X → ℝ} (ha : ∀ x, 0 ≤ a x)
    (k l : S) : 0 ≤ form K a k l :=
  Finset.sum_nonneg fun x _ => mul_nonneg (mul_nonneg (ha x) (hK x k)) (hK x l)

theorem back_eq (K : X → S → ℝ) (a : X → ℝ) (k : S) :
    back K a k = ∑ x, a x * K x k * ∑ l, K x l := by
  unfold back form; rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun x _ => by rw [Finset.mul_sum]

theorem back_eq_reach {K : X → S → ℝ} (hL : Lossless K) (a : X → ℝ) (k : S) :
    back K a k = reach K a k := by
  rw [back_eq]; unfold reach
  exact Finset.sum_congr rfl fun x _ => by rw [hL x, mul_one]

theorem back_le_reach {K : X → S → ℝ} (hK : ∀ x k, 0 ≤ K x k) {a : X → ℝ} (ha : ∀ x, 0 ≤ a x)
    (hsub : ∀ x, ∑ k, K x k ≤ 1) (k : S) : back K a k ≤ reach K a k := by
  rw [back_eq]; unfold reach
  exact Finset.sum_le_sum fun x _ => by
    have := mul_nonneg (ha x) (hK x k)
    have := mul_le_mul_of_nonneg_left (hsub x) this
    linarith

theorem sum_reach {K : X → S → ℝ} (hL : Lossless K) (a : X → ℝ) :
    ∑ k, reach K a k = ∑ x, a x := by
  unfold reach; rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun x _ => by rw [← Finset.mul_sum, hL x, mul_one]

/-- The quadratic form of the surface round trip is the place-weighted square of what returns. -/
theorem quad_form (K : X → S → ℝ) (a : X → ℝ) (w : S → ℝ) :
    quad (form K a) w = ∑ x, a x * (∑ k, K x k * w k) ^ 2 := by
  unfold quad form
  have e : ∀ x, a x * (∑ k, K x k * w k) ^ 2 = ∑ k, ∑ l, w k * (a x * K x k * K x l) * w l := by
    intro x
    rw [sq, Finset.sum_mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun l _ => by ring
  rw [Finset.sum_congr rfl fun x _ => e x]
  simp_rw [Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_congr rfl fun k _ => Finset.sum_comm]
  exact Finset.sum_comm

/-- A form whose row sums are at most `B · s` is bounded by `B` against `Σ s u²` (Schur). -/
theorem bound_of_rows {G : S → S → ℝ} (hG : ∀ k l, 0 ≤ G k l) (hsym : ∀ k l, G k l = G l k)
    {s : S → ℝ} {B : ℝ} (hB : ∀ k, ∑ l, G k l ≤ B * s k) : IsAreaBound G s B := by
  intro u
  have h1 : ∀ k l, 2 * (u k * G k l * u l) ≤ G k l * u k ^ 2 + G k l * u l ^ 2 := by
    intro k l
    have := mul_nonneg (hG k l) (sq_nonneg (u k - u l))
    nlinarith
  have h2 : ∑ k, ∑ l, G k l * u l ^ 2 = ∑ k, (∑ l, G k l) * u k ^ 2 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun k _ => by rw [hsym]
  have h3 : ∑ k, ∑ l, G k l * u k ^ 2 = ∑ k, (∑ l, G k l) * u k ^ 2 :=
    Finset.sum_congr rfl fun k _ => by rw [Finset.sum_mul]
  have h4 : 2 * quad G u ≤ 2 * ∑ k, (∑ l, G k l) * u k ^ 2 := by
    unfold quad
    rw [Finset.mul_sum]
    calc ∑ k, 2 * ∑ l, u k * G k l * u l
        ≤ ∑ k, ∑ l, (G k l * u k ^ 2 + G k l * u l ^ 2) :=
          Finset.sum_le_sum fun k _ => by
            rw [Finset.mul_sum]; exact Finset.sum_le_sum fun l _ => h1 k l
      _ = 2 * ∑ k, (∑ l, G k l) * u k ^ 2 := by
          simp_rw [Finset.sum_add_distrib]; rw [h2, h3]; ring
  have h5 : ∑ k, (∑ l, G k l) * u k ^ 2 ≤ B * ∑ k, s k * u k ^ 2 := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun k _ => by
      have := mul_nonneg (sub_nonneg.mpr (hB k)) (sq_nonneg (u k))
      nlinarith
  linarith

theorem quad_of_weig {G : S → S → ℝ} {s ψ : S → ℝ} {μ : ℝ}
    (heig : ∀ k, ∑ l, G k l * ψ l = μ * s k * ψ k) : quad G ψ = μ * ∑ k, s k * ψ k ^ 2 := by
  unfold quad; rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  have : ∑ l, ψ k * G k l * ψ l = ψ k * ∑ l, G k l * ψ l := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun l _ => by ring
  rw [this, heig k]; ring

/-- A pattern at which a symmetric form attains its bound is a characteristic pattern for it. -/
theorem eig_of_attain {G : S → S → ℝ} (hsym : ∀ k l, G k l = G l k) {s : S → ℝ} {μ : ℝ}
    (hB : IsAreaBound G s μ) {u : S → ℝ} (hu : quad G u = μ * ∑ k, s k * u k ^ 2) :
    ∀ k, ∑ l, G k l * u l = μ * s k * u k := by
  set r : S → ℝ := fun k => ∑ l, G k l * u l - μ * s k * u k with hr
  have hzero : ∀ k, r k = 0 := by
    set A := ∑ k, r k ^ 2 with hA
    set C := quad G r - μ * ∑ k, s k * r k ^ 2 with hC
    have hlin : ∀ t, 2 * t * A + t ^ 2 * C ≤ 0 := by
      intro t
      have h1 := hB (fun k => u k + t * r k)
      rw [quad_add_smul hsym, wnorm_add_smul] at h1
      have hA' : ∑ k, r k * ∑ l, G k l * u l - μ * ∑ k, r k * (s k * u k) = A := by
        rw [hA, Finset.mul_sum, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun k _ => by rw [hr]; ring
      have : 2 * t * A + t ^ 2 * C = (quad G u + 2 * t * ∑ k, r k * ∑ l, G k l * u l +
          t ^ 2 * quad G r) - μ * (∑ k, s k * u k ^ 2 + 2 * t * ∑ k, r k * (s k * u k) +
          t ^ 2 * ∑ k, s k * r k ^ 2) := by
        rw [← hA', hC, hu]; ring
      linarith
    have hA0 : 0 ≤ A := Finset.sum_nonneg fun k _ => sq_nonneg _
    have hAz : A = 0 := by
      by_contra hne
      have hpos : 0 < A := lt_of_le_of_ne hA0 (Ne.symm hne)
      set t := A / (|C| + 1)
      have ht : 0 < t := by positivity
      have h := hlin t
      have hCabs : -|C| ≤ C := neg_abs_le C
      have : t * |C| < A := by
        rw [show t * |C| = A * (|C| / (|C| + 1)) by ring]
        have : |C| / (|C| + 1) < 1 := by rw [div_lt_one (by positivity)]; linarith
        nlinarith
      nlinarith [mul_le_mul_of_nonneg_left hCabs (sq_nonneg t)]
    intro k
    have := (Finset.sum_eq_zero_iff_of_nonneg (fun k _ => sq_nonneg (r k))).mp hAz k
      (Finset.mem_univ _)
    exact pow_eq_zero_iff (n := 2) (by norm_num) |>.mp this
  intro k
  have := hzero k
  simp only [hr] at this
  linarith

/-- **The largest value exists with a non-negative pattern** (a symmetric form with non-negative
entries, positive cell weights): a value `μ`, a non-zero pattern `ψ ≥ 0` with `G ψ = μ s ψ`, and
`μ` bounds the form against `Σ s u²`. -/
theorem top_nonneg [Nonempty S] {G : S → S → ℝ} (hG : ∀ k l, 0 ≤ G k l)
    (hsym : ∀ k l, G k l = G l k) {s : S → ℝ} (hs : ∀ k, 0 < s k) :
    ∃ μ, ∃ ψ : S → ℝ, (∀ k, 0 ≤ ψ k) ∧ ψ ≠ 0 ∧ (∀ k, ∑ l, G k l * ψ l = μ * s k * ψ k) ∧
      IsAreaBound G s μ := by
  obtain ⟨μ, ψ, hψ, heig, hB⟩ := exists_top hsym hs
  refine ⟨μ, fun k => |ψ k|, fun k => abs_nonneg _, ?_, ?_, hB⟩
  · intro h; apply hψ; funext k
    have := congrFun h k; simpa using this
  · apply eig_of_attain hsym hB
    apply le_antisymm (hB _)
    have h1 : quad G ψ ≤ quad G (fun k => |ψ k|) := by
      unfold quad
      exact Finset.sum_le_sum fun k _ => Finset.sum_le_sum fun l _ => by
        calc ψ k * G k l * ψ l = G k l * (ψ k * ψ l) := by ring
          _ ≤ G k l * (|ψ k| * |ψ l|) :=
              mul_le_mul_of_nonneg_left (by rw [← abs_mul]; exact le_abs_self _) (hG k l)
          _ = |ψ k| * G k l * |ψ l| := by ring
    have h2 := quad_of_weig heig
    have h3 : ∑ k, s k * |ψ k| ^ 2 = ∑ k, s k * ψ k ^ 2 := by simp [sq_abs]
    rw [h3]; linarith

/-- The level pattern's quotient: what comes back in all is at most `μ` times the total weight. -/
theorem lower_of_bound {G : S → S → ℝ} {s : S → ℝ} {μ : ℝ} (hB : IsAreaBound G s μ) :
    ∑ k, ∑ l, G k l ≤ μ * ∑ k, s k := by
  have h := hB (fun _ => 1)
  unfold quad at h; simpa using h

/-- Every characteristic value lies at or below every row bound. -/
theorem top_le_of_back [Nonempty S] {G : S → S → ℝ} (hG : ∀ k l, 0 ≤ G k l)
    (hsym : ∀ k l, G k l = G l k) {s : S → ℝ} (hs : ∀ k, 0 < s k) {μ : ℝ} {ψ : S → ℝ}
    (hψ : ψ ≠ 0) (heig : ∀ k, ∑ l, G k l * ψ l = μ * s k * ψ k) {B : ℝ}
    (hB : ∀ k, ∑ l, G k l ≤ B * s k) : μ ≤ B :=
  eigen_le_bound (bound_of_rows hG hsym hB) hs hψ heig

/-- **Equality exactly when level.** For a bound `μ` of a symmetric form: what comes back in all
equals `μ` times the total weight exactly when every cell gets back `μ` times its weight. -/
theorem level_iff {G : S → S → ℝ} (hsym : ∀ k l, G k l = G l k) {s : S → ℝ} {μ : ℝ}
    (hB : IsAreaBound G s μ) :
    (∑ k, ∑ l, G k l = μ * ∑ k, s k) ↔ ∀ k, ∑ l, G k l = μ * s k := by
  constructor
  · intro h k
    have hq : quad G (fun _ => 1) = μ * ∑ k, s k * (fun _ => (1:ℝ)) k ^ 2 := by
      unfold quad; simpa using h
    have := eig_of_attain hsym hB hq k
    simpa using this
  · intro h
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ => h k

/-- A value that is a bound and a characteristic value is the same for every such pair: the
largest value is unique. -/
theorem top_unique {G : S → S → ℝ} {s : S → ℝ} (hs : ∀ k, 0 < s k) {μ μ' : ℝ} {ψ ψ' : S → ℝ}
    (hψ : ψ ≠ 0) (heig : ∀ k, ∑ l, G k l * ψ l = μ * s k * ψ k) (hB : IsAreaBound G s μ)
    (hψ' : ψ' ≠ 0) (heig' : ∀ k, ∑ l, G k l * ψ' l = μ' * s k * ψ' k) (hB' : IsAreaBound G s μ') :
    μ = μ' :=
  le_antisymm (eigen_le_bound hB' hs hψ heig) (eigen_le_bound hB hs hψ' heig')

/-- **A sharper lower bound from the arrivals themselves (Cauchy–Schwarz).** For any place pattern
`p`, with `m k = Σ_x a x · K x k · p x` what it sends to cell `k`:
`Σ_k m_k² / s_k ≤ μ · Σ_x a x · p x²`. -/
theorem cs_lower {K : X → S → ℝ} {a : X → ℝ} (ha : ∀ x, 0 ≤ a x) {s : S → ℝ}
    (hs : ∀ k, 0 < s k) {μ : ℝ} (hμ : 0 ≤ μ) (hB : IsAreaBound (form K a) s μ) (p : X → ℝ) :
    ∑ k, (∑ x, a x * K x k * p x) ^ 2 / s k ≤ μ * ∑ x, a x * p x ^ 2 := by
  set m : S → ℝ := fun k => ∑ x, a x * K x k * p x with hm
  set w : S → ℝ := fun k => m k / s k with hw
  set V := ∑ k, m k ^ 2 / s k with hV
  set Y := ∑ x, a x * p x ^ 2 with hY
  have hV0 : 0 ≤ V := Finset.sum_nonneg fun k _ => div_nonneg (sq_nonneg _) (hs k).le
  have hY0 : 0 ≤ Y := Finset.sum_nonneg fun x _ => mul_nonneg (ha x) (sq_nonneg _)
  have hVw : V = ∑ x, a x * p x * ∑ k, K x k * w k := by
    have e1 : V = ∑ k, w k * m k := Finset.sum_congr rfl fun k _ => by
      simp only [hw]; field_simp [(hs k).ne']
    rw [e1]
    simp only [hm, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun k _ => by ring
  have hcs : V ^ 2 ≤ Y * ∑ x, a x * (∑ k, K x k * w k) ^ 2 := by
    rw [hVw]
    refine Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul _ (fun x _ => mul_nonneg (ha x) (sq_nonneg _))
      (fun x _ => mul_nonneg (ha x) (sq_nonneg _)) fun x _ => le_of_eq ?_
    ring
  have hq : ∑ x, a x * (∑ k, K x k * w k) ^ 2 ≤ μ * V := by
    rw [← quad_form]
    refine (hB w).trans (le_of_eq ?_)
    congr 1
    exact Finset.sum_congr rfl fun k _ => by simp only [hw]; field_simp [(hs k).ne']
  have : V ^ 2 ≤ Y * (μ * V) := hcs.trans (mul_le_mul_of_nonneg_left hq hY0)
  nlinarith [mul_nonneg hμ hY0]

/-- **The switch for any medium (through C-044).** Places weighted by `a > 0`, cells by `s > 0`
(returns read per unit of `s`, patch weight `1/s`), every patch sending back the share `σ ≥ 0`,
a response in C-044's class with slope `γ` at zero, and `μ > 0` the largest value of the surface
form with a non-negative pattern: a non-zero self-sustained state exists exactly when
`γ·σ·μ > 1`. -/
theorem switch_any [Nonempty X] {g : ℝ → ℝ} {γ : ℝ} (hg : Response g γ) (K : X → S → ℝ)
    (hK : ∀ x k, 0 ≤ K x k) (a : X → ℝ) (ha : ∀ x, 0 < a x) (s : S → ℝ) (hs : ∀ k, 0 < s k)
    {σ : ℝ} (hσ : 0 ≤ σ) {μ : ℝ} (hμ : 0 < μ) (ψ : S → ℝ) (hψ0 : ∀ k, 0 ≤ ψ k) (hψ : ψ ≠ 0)
    (heig : ∀ k, ∑ l, form K a k l * ψ l = μ * s k * ψ k) (hB : IsAreaBound (form K a) s μ) :
    (∃ e : X → ℝ, (∀ x, 0 ≤ e x) ∧ e ≠ 0 ∧
        loopMap (fun x y => loopM K (fun k => 1 / s k) (fun _ => σ) x y * a y) 0 g e = e) ↔
      1 < γ * (σ * μ) := by
  have hw : ∀ k, 0 ≤ 1 / s k := fun k => (one_div_pos.mpr (hs k)).le
  constructor
  · rintro ⟨e, he, hne, hfix⟩
    by_contra hc; push Not at hc
    refine hne (no_switch_of_surface hg K hK a ha (fun k => 1 / s k) hw hσ (lam := μ) ?_ hc e he
      hfix)
    intro F
    refine (hB (fun k => 1 / s k * F k)).trans (le_of_eq ?_)
    congr 1
    exact Finset.sum_congr rfl fun k _ => by field_simp [(hs k).ne']
  · intro hgl
    set T : X → X → ℝ := fun x y => loopM K (fun k => 1 / s k) (fun _ => σ) x y * a y with hT
    have hT0 : ∀ x y, 0 ≤ T x y := fun x y =>
      mul_nonneg (loopM_nonneg K hK _ _ hw (fun _ => hσ) x y) (ha y).le
    set v : X → ℝ := fun x => ∑ k, K x k * ψ k with hv
    have hv0 : ∀ x, 0 ≤ v x := fun x => Finset.sum_nonneg fun k _ => mul_nonneg (hK x k) (hψ0 k)
    have heig' : ∀ k, (fun k => 1 / s k) k * ∑ l, (∑ x, a x * K x k * K x l) * ψ l = μ * ψ k := by
      intro k
      have := heig k
      unfold form at this
      simp only; rw [this]; field_simp [(hs k).ne']
    have hsub : ∀ x, σ * μ * v x ≤ ∑ y, T x y * v y := fun x =>
      (ObeliskV1.ConeLitState.place_eig K a (fun k => 1 / s k) σ μ ψ heig' x).ge
    obtain ⟨e, hfix, s0, hs0, hse⟩ := switch_on T hT0 0 (fun _ => le_rfl) hg v hv0 (σ * μ) hsub hgl
    have hvne : ∃ x0, 0 < v x0 := by
      by_contra hc; push Not at hc
      have hvz : ∀ x, v x = 0 := fun x => le_antisymm (hc x) (hv0 x)
      apply hψ; funext k
      have h1 := heig k
      have h2 : ∑ l, form K a k l * ψ l = ∑ x, a x * K x k * v x := by
        unfold form; simp only [hv, Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun l _ => by ring
      rw [h2] at h1; simp only [hvz, mul_zero, Finset.sum_const_zero] at h1
      have := mul_pos hμ (hs k)
      simp only [Pi.zero_apply]
      rcases mul_eq_zero.mp h1.symm with h | h
      · exact absurd h this.ne'
      · exact h
    obtain ⟨x0, hx0⟩ := hvne
    refine ⟨e, fun x => le_trans (mul_nonneg hs0.le (hv0 x)) (hse x), fun he0 => ?_, hfix⟩
    have h := hse x0
    rw [he0] at h; simp only [Pi.zero_apply] at h
    linarith [mul_pos hs0 hx0]

end general

/-- A largest value: a characteristic value at or above every other one. -/
def IsTop {T : Type*} [Fintype T] (M : T → T → ℝ) (μ : ℝ) : Prop :=
  (∃ ψ, HasEigen M μ ψ) ∧ ∀ μ' u, HasEigen M μ' u → μ' ≤ μ

/-! ## 2. The flat slice, every medium -/

section flat
variable {n : ℕ}

theorem tri_out (z : Fin n × Fin n) (h : ¬ z.2 ≤ z.1) : tri z = 0 := by
  unfold tri
  simp [show ¬ z.2 < z.1 from fun h' => h h'.le, show ¬ z.2 = z.1 from fun h' => h h'.le]

theorem sum_tri : ∑ z : Fin n × Fin n, tri z = (n:ℝ) ^ 2 / 2 := by
  have h2 : ∑ z : Fin n × Fin n, (tri z + tri z.swap) = (n:ℝ) ^ 2 := by
    rw [Fintype.sum_prod_type]
    simp only [Prod.swap_prod_mk, tri_swap, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one]
    ring
  have h3 : ∑ z : Fin n × Fin n, tri z.swap = ∑ z, tri z :=
    Fintype.sum_equiv (Equiv.prodComm _ _) _ _ fun z => rfl
  rw [Finset.sum_add_distrib, h3] at h2; linarith

/-- The places of the lattice weigh `n²/2` in all (in units of `1/n²`: the triangle's area `1/2`). -/
theorem sum_coneA : ∑ x : ConeSwitch.Place n, coneA x = (n:ℝ) ^ 2 / 2 := by
  have := sum_place (n := n) tri fun z h => tri_out z h
  unfold coneA; rw [this, sum_tri]

/-- ADDED candidate encoding, adopts nothing. What reaches surface cell `k` per unit length when
every place sends one unit through the medium `K`: `(1/n)·Σ_x a(x)·K(x, k)`. -/
def arrival (K : ConeSwitch.Place n → Fin n → ℝ) (k : Fin n) : ℝ := (1 / n) * ∑ x, coneA x * K x k

/-- ADDED candidate encoding, adopts nothing. The lattice round trip seen from the surface for the
medium `K`, unit share sent back (the analogue of `ConeSwitch.latA`). -/
def surf (K : ConeSwitch.Place n → Fin n → ℝ) (k l : Fin n) : ℝ := (1 / n) * ∑ x, coneA x * K x k * K x l

/-- ADDED candidate encoding, adopts nothing. What a level surface pattern brings back to cell `k`
through the round trip (the row sum of `surf`). -/
def ret (K : ConeSwitch.Place n → Fin n → ℝ) (k : Fin n) : ℝ := ∑ l, surf K k l

theorem surf_eq (K : ConeSwitch.Place n → Fin n → ℝ) (k l : Fin n) : surf K k l = form K coneA k l / n := by
  unfold surf form; ring

theorem ret_eq (K : ConeSwitch.Place n → Fin n → ℝ) (k : Fin n) : ret K k = back K coneA k / n := by
  unfold ret back; simp_rw [surf_eq]; rw [Finset.sum_div]

theorem arrival_eq (K : ConeSwitch.Place n → Fin n → ℝ) (k : Fin n) : arrival K k = reach K coneA k / n := by
  unfold arrival reach; ring

theorem ret_eq_arrival {K : ConeSwitch.Place n → Fin n → ℝ} (hL : Lossless K) (k : Fin n) :
    ret K k = arrival K k := by
  rw [ret_eq, arrival_eq, back_eq_reach hL]

theorem coneA_nonneg (x : ConeSwitch.Place n) : 0 ≤ coneA x := (coneA_pos x).le

theorem surf_eig_iff (hn : 0 < n) (K : ConeSwitch.Place n → Fin n → ℝ) (μ : ℝ) (ψ : Fin n → ℝ) :
    HasEigen (surf K) μ ψ ↔ ψ ≠ 0 ∧ ∀ k, ∑ l, form K coneA k l * ψ l = μ * (n:ℝ) * ψ k := by
  have hn' : (n:ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  unfold HasEigen
  refine and_congr Iff.rfl (forall_congr' fun k => ?_)
  simp_rw [surf_eq]
  rw [show ∑ l, form K coneA k l / n * ψ l = (∑ l, form K coneA k l * ψ l) / n by
    rw [Finset.sum_div]; exact Finset.sum_congr rfl fun l _ => by ring]
  constructor
  · intro h; field_simp at h; linarith
  · intro h; rw [h]; field_simp

theorem quad_surf (K : ConeSwitch.Place n → Fin n → ℝ) (u : Fin n → ℝ) :
    quad (surf K) u = quad (form K coneA) u / n := by
  unfold quad; simp_rw [surf_eq]; rw [Finset.sum_div]
  exact Finset.sum_congr rfl fun k _ => by
    rw [Finset.sum_div]; exact Finset.sum_congr rfl fun l _ => by ring

theorem surf_bound_iff (hn : 0 < n) (K : ConeSwitch.Place n → Fin n → ℝ) (μ : ℝ) :
    IsRayleighBound (surf K) μ ↔ IsAreaBound (form K coneA) (fun _ => (n:ℝ)) μ := by
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  unfold IsRayleighBound IsAreaBound
  refine forall_congr' fun u => ?_
  rw [quad_surf]
  have e : μ * ∑ k, (n:ℝ) * u k ^ 2 = n * (μ * normSq u) := by
    unfold normSq; rw [← Finset.mul_sum]; ring
  rw [e, div_le_iff₀ hn', mul_comm _ (n:ℝ)]

/-- **The largest value exists** for every medium (non-negative shares), with a non-negative
pattern; it bounds the quadratic form, and every value lies at or below it. -/
theorem flat_top (hn : 0 < n) {K : ConeSwitch.Place n → Fin n → ℝ} (hK : ∀ x k, 0 ≤ K x k) :
    ∃ μ, ∃ ψ : Fin n → ℝ, IsTop (surf K) μ ∧ IsRayleighBound (surf K) μ ∧ (∀ k, 0 ≤ ψ k) ∧
      HasEigen (surf K) μ ψ := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  obtain ⟨μ, ψ, hψ0, hψ, heig, hB⟩ := top_nonneg (form_nonneg hK coneA_nonneg) (form_symm K coneA)
    (s := fun _ => (n:ℝ)) (fun _ => hn')
  have hE : HasEigen (surf K) μ ψ := (surf_eig_iff hn K μ ψ).mpr ⟨hψ, heig⟩
  have hR : IsRayleighBound (surf K) μ := (surf_bound_iff hn K μ).mpr hB
  exact ⟨μ, ψ, ⟨⟨ψ, hE⟩, fun μ' u h => eigenvalue_le_of_bound h hR⟩, hR, hψ0, hE⟩

/-- Every largest value is the one `flat_top` gives: it bounds the form and has a non-negative
pattern. -/
theorem flat_top_spec (hn : 0 < n) {K : ConeSwitch.Place n → Fin n → ℝ} (hK : ∀ x k, 0 ≤ K x k) {μ : ℝ}
    (h : IsTop (surf K) μ) :
    IsRayleighBound (surf K) μ ∧ IsAreaBound (form K coneA) (fun _ => (n:ℝ)) μ ∧
      ∃ ψ : Fin n → ℝ, (∀ k, 0 ≤ ψ k) ∧ ψ ≠ 0 ∧
        ∀ k, ∑ l, form K coneA k l * ψ l = μ * (n:ℝ) * ψ k := by
  obtain ⟨μ0, ψ0, h0, hR0, hψ0, hE0⟩ := flat_top hn hK
  obtain ⟨⟨ψ, hE⟩, htop⟩ := h
  have he : μ = μ0 := le_antisymm (eigenvalue_le_of_bound hE hR0) (htop μ0 ψ0 hE0)
  subst he
  exact ⟨hR0, (surf_bound_iff hn K μ).mp hR0, ψ0, hψ0, ((surf_eig_iff hn K μ ψ0).mp hE0)⟩

/-- **Statement 1. The mean arrival is one half, for every lossless medium, on every lattice.** -/
theorem mean_arrival (hn : 0 < n) {K : ConeSwitch.Place n → Fin n → ℝ} (hL : Lossless K) :
    (∑ k, arrival K k) / n = 1 / 2 := by
  have hn' : (n:ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  simp_rw [arrival_eq]; rw [← Finset.sum_div, sum_reach hL, sum_coneA]
  field_simp

theorem sum_arrival (hn : 0 < n) {K : ConeSwitch.Place n → Fin n → ℝ} (hL : Lossless K) :
    ∑ k, arrival K k = n / 2 := by
  have hn' : (n:ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have := mean_arrival hn hL
  field_simp at this; linarith

/-- **Statement 2, lower end.** Every lossless medium's largest value is at least one half. -/
theorem flat_half_le (hn : 0 < n) {K : ConeSwitch.Place n → Fin n → ℝ} (hK : ∀ x k, 0 ≤ K x k)
    (hL : Lossless K) {μ : ℝ} (h : IsTop (surf K) μ) : 1 / 2 ≤ μ := by
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  obtain ⟨-, hB, -⟩ := flat_top_spec hn hK h
  have h1 := lower_of_bound hB
  have e1 : ∑ k, ∑ l, form K coneA k l = (n:ℝ) ^ 2 / 2 := by
    rw [show ∑ k, ∑ l, form K coneA k l = ∑ k, back K coneA k from rfl]
    simp_rw [back_eq_reach hL]; rw [sum_reach hL, sum_coneA]
  rw [e1] at h1
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h1
  have h2 : 1 / 2 * ((n:ℝ) * n) ≤ μ * ((n:ℝ) * n) := by nlinarith
  exact le_of_mul_le_mul_right h2 (by positivity)

/-- **Statement 2, upper end.** The largest value is at most any bound on the arrivals. -/
theorem flat_le_arrival (hn : 0 < n) {K : ConeSwitch.Place n → Fin n → ℝ} (hK : ∀ x k, 0 ≤ K x k)
    (hL : Lossless K) {μ : ℝ} (h : IsTop (surf K) μ) {B : ℝ} (hB : ∀ k, arrival K k ≤ B) :
    μ ≤ B := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  obtain ⟨-, -, ψ, -, hψ, heig⟩ := flat_top_spec hn hK h
  refine top_le_of_back (form_nonneg hK coneA_nonneg) (form_symm K coneA) (s := fun _ => (n:ℝ))
    (fun _ => hn') hψ heig fun k => ?_
  have := hB k
  rw [arrival_eq, ← back_eq_reach hL, div_le_iff₀ hn'] at this
  exact this

/-- The largest value lies between the mean arrival and the greatest arrival (statement 2). -/
theorem flat_between (hn : 0 < n) {K : ConeSwitch.Place n → Fin n → ℝ} (hK : ∀ x k, 0 ≤ K x k)
    (hL : Lossless K) {μ : ℝ} (h : IsTop (surf K) μ) :
    (∑ k, arrival K k) / n ≤ μ ∧ ∃ k, μ ≤ arrival K k := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  refine ⟨by rw [mean_arrival hn hL]; exact flat_half_le hn hK hL h, ?_⟩
  obtain ⟨k0, -, hk0⟩ := Finset.exists_max_image Finset.univ (arrival K) Finset.univ_nonempty
  exact ⟨k0, flat_le_arrival hn hK hL h fun k => hk0 k (Finset.mem_univ k)⟩

/-- **Statement 3. Two exactly when arrivals are level.** For every lossless medium the largest
value is one half exactly when the arrival is one half at every cell. -/
theorem flat_half_iff (hn : 0 < n) {K : ConeSwitch.Place n → Fin n → ℝ} (hK : ∀ x k, 0 ≤ K x k)
    (hL : Lossless K) {μ : ℝ} (h : IsTop (surf K) μ) : μ = 1 / 2 ↔ ∀ k, arrival K k = 1 / 2 := by
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  constructor
  · intro hμ k
    obtain ⟨-, hB, -⟩ := flat_top_spec hn hK h
    have hlev := (level_iff (form_symm K coneA) hB).mp (by
      rw [show ∑ k, ∑ l, form K coneA k l = ∑ k, back K coneA k from rfl]
      simp_rw [back_eq_reach hL]; rw [sum_reach hL, sum_coneA, hμ]
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring) k
    rw [arrival_eq, ← back_eq_reach hL, show back K coneA k = ∑ l, form K coneA k l from rfl, hlev,
      hμ]
    field_simp
  · intro ha
    exact le_antisymm (flat_le_arrival hn hK hL h fun k => (ha k).le) (flat_half_le hn hK hL h)

/-- Level arrivals are one half at every cell. -/
theorem flat_level_iff (hn : 0 < n) {K : ConeSwitch.Place n → Fin n → ℝ} (hL : Lossless K) :
    (∀ k, arrival K k = 1 / 2) ↔ ∀ k l, arrival K k = arrival K l := by
  have hn' : (n:ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  constructor
  · intro h k l; rw [h k, h l]
  · intro h k
    have hs := sum_arrival hn hL
    rw [Finset.sum_congr rfl fun l _ => h l k, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul] at hs
    field_simp at hs; linarith

/-- With level arrivals the level pattern is a leading pattern, with value one half. -/
theorem flat_level_eigen (hn : 0 < n) {K : ConeSwitch.Place n → Fin n → ℝ} (hL : Lossless K)
    (h : ∀ k, arrival K k = 1 / 2) : HasEigen (surf K) (1 / 2) (fun _ => 1) := by
  refine ⟨fun hc => by have := congrFun hc ⟨0, hn⟩; simp at this, fun k => ?_⟩
  have := ret_eq_arrival hL k
  unfold ret at this
  simp only [mul_one]; rw [this, h k]

/-- **A sharper lower bound.** `μ ≥ (2/n)·Σ_k arrival_k²` (the arrivals' mean square over their
mean); it exceeds one half exactly by twice the arrivals' variance. -/
theorem flat_cs (hn : 0 < n) {K : ConeSwitch.Place n → Fin n → ℝ} (hK : ∀ x k, 0 ≤ K x k)
    (hL : Lossless K) {μ : ℝ} (h : IsTop (surf K) μ) : 2 / n * ∑ k, arrival K k ^ 2 ≤ μ := by
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  obtain ⟨-, hB, -⟩ := flat_top_spec hn hK h
  have hμ : 0 ≤ μ := by linarith [flat_half_le hn hK hL h]
  have hc := cs_lower coneA_nonneg (s := fun _ => (n:ℝ)) (fun _ => hn') hμ hB (fun _ => 1)
  simp only [mul_one, one_pow, sum_coneA] at hc
  have e : ∀ k, (∑ x, coneA x * K x k) ^ 2 / (n:ℝ) = n * arrival K k ^ 2 := fun k => by
    unfold arrival; field_simp
  rw [Finset.sum_congr rfl fun k _ => e k, ← Finset.mul_sum] at hc
  rw [div_mul_eq_mul_div, div_le_iff₀ hn']
  nlinarith

theorem placeT_nonneg {K : ConeSwitch.Place n → Fin n → ℝ} (hK : ∀ x k, 0 ≤ K x k) {σ : ℝ} (hσ : 0 ≤ σ)
    (x y : ConeSwitch.Place n) : 0 ≤ placeT K coneA (1 / n) σ x y :=
  mul_nonneg (loopM_nonneg K hK _ _ (fun _ => by positivity) (fun _ => hσ) x y) (coneA_pos y).le

/-- **Statement 4. The switch for any lossless medium.** Places weighted by area, every patch
sending back the share `σ ≥ 0`, a response in C-044's class with slope `γ` at zero, `μ` the largest
value: a non-zero self-sustained state exists exactly when `γ·σ·μ > 1`. -/
theorem flat_switch (hn : 0 < n) {K : ConeSwitch.Place n → Fin n → ℝ} (hK : ∀ x k, 0 ≤ K x k)
    (hL : Lossless K) {μ : ℝ} (h : IsTop (surf K) μ) {σ : ℝ} (hσ : 0 ≤ σ) {g : ℝ → ℝ} {γ : ℝ}
    (hg : Response g γ) :
    (∃ e : ConeSwitch.Place n → ℝ, (∀ x, 0 ≤ e x) ∧ e ≠ 0 ∧
        loopMap (placeT K coneA (1 / n) σ) 0 g e = e) ↔ 1 < γ * (σ * μ) := by
  have : Nonempty (ConeSwitch.Place n) := ⟨⟨(⟨0, hn⟩, ⟨0, hn⟩), le_rfl⟩⟩
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  obtain ⟨-, hB, ψ, hψ0, hψ, heig⟩ := flat_top_spec hn hK h
  have hμ : 0 < μ := by linarith [flat_half_le hn hK hL h]
  exact switch_any hg K hK coneA coneA_pos (fun _ => (n:ℝ)) (fun _ => hn') hσ hμ ψ hψ0 hψ heig hB

/-- The switch is on whenever gain times share passes two, for every lossless medium. -/
theorem flat_switch_of_two (hn : 0 < n) {K : ConeSwitch.Place n → Fin n → ℝ} (hK : ∀ x k, 0 ≤ K x k)
    (hL : Lossless K) {σ : ℝ} (hσ : 0 ≤ σ) {g : ℝ → ℝ} {γ : ℝ} (hg : Response g γ)
    (h2 : 2 < γ * σ) :
    ∃ e : ConeSwitch.Place n → ℝ, (∀ x, 0 ≤ e x) ∧ e ≠ 0 ∧ loopMap (placeT K coneA (1 / n) σ) 0 g e = e := by
  obtain ⟨μ, -, htop, -⟩ := flat_top hn hK
  refine (flat_switch hn hK hL htop hσ hg).mpr ?_
  have := flat_half_le hn hK hL htop
  have hγσ : 0 ≤ γ * σ := by linarith
  nlinarith

/-- The switch is off whenever gain times share times a bound on the arrivals is at most one. -/
theorem flat_no_switch_of (hn : 0 < n) {K : ConeSwitch.Place n → Fin n → ℝ} (hK : ∀ x k, 0 ≤ K x k)
    (hL : Lossless K) {σ : ℝ} (hσ : 0 ≤ σ) {g : ℝ → ℝ} {γ : ℝ} (hg : Response g γ) {B : ℝ}
    (hB : ∀ k, arrival K k ≤ B) (hle : γ * σ * B ≤ 1) (e : ConeSwitch.Place n → ℝ) (he : ∀ x, 0 ≤ e x)
    (hfix : loopMap (placeT K coneA (1 / n) σ) 0 g e = e) : e = 0 := by
  obtain ⟨μ, -, htop, -⟩ := flat_top hn hK
  by_contra hne
  have h1 := (flat_switch hn hK hL htop hσ hg).mp ⟨e, he, hne, hfix⟩
  have h2 := flat_le_arrival hn hK hL htop hB
  have hγσ : 0 ≤ γ * σ := mul_nonneg hg.slope_nonneg hσ
  nlinarith [mul_le_mul_of_nonneg_left h2 hγσ]

/-! ### Statement 5: one lit state where the round trip is connected -/

theorem exists_pos_of_lossless {X S : Type*} [Fintype S] {K : X → S → ℝ} (hL : Lossless K)
    (x : X) : ∃ k, 0 < K x k := by
  by_contra h; push Not at h
  have : ∑ k, K x k ≤ 0 := Finset.sum_nonpos fun k _ => h k
  rw [hL x] at this; linarith

/-- A checkable condition: if every place sends a positive share to both of its own cast cells, the
place round trip is connected (every place reaches every other through at most four shared
cells). -/
theorem flat_irreducible_of_cast (hn : 0 < n) {K : ConeSwitch.Place n → Fin n → ℝ} (hK : ∀ x k, 0 ≤ K x k)
    (hc : ∀ x : ConeSwitch.Place n, 0 < K x x.1.1 ∧ 0 < K x x.1.2) {σ : ℝ} (hσ : 0 < σ) :
    SurfaceLoop.Irreducible (placeT K coneA (1 / n) σ) := by
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  refine ObeliskV1.ConeLitState.irreducible_of_links hn _ fun x y hxy => ?_
  refine mul_pos ?_ (coneA_pos y)
  rcases hxy with h | h
  · exact ObeliskV1.ConeLitState.loopM_pos K hK (fun _ => 1 / n) (fun _ => by positivity) hσ
      (s := x.1.1) (hc x).1 (by rw [h]; exact (hc y).1)
  · exact ObeliskV1.ConeLitState.loopM_pos K hK (fun _ => 1 / n) (fun _ => by positivity) hσ
      (s := x.1.2) (hc x).2 (by rw [h]; exact (hc y).2)

/-- A second checkable condition: some cell receives from every place. -/
theorem irreducible_of_hub (hn : 0 < n) {K : ConeSwitch.Place n → Fin n → ℝ} (hK : ∀ x k, 0 ≤ K x k)
    {k0 : Fin n} (hk0 : ∀ x, 0 < K x k0) {σ : ℝ} (hσ : 0 < σ) :
    SurfaceLoop.Irreducible (placeT K coneA (1 / n) σ) := by
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  classical
  intro S hS hSu
  obtain ⟨y, hy⟩ := hS
  obtain ⟨x, hx⟩ : ∃ x, x ∉ S := by
    by_contra h; push Not at h
    exact hSu (Finset.eq_univ_iff_forall.mpr h)
  exact ⟨x, hx, y, hy, mul_pos (ObeliskV1.ConeLitState.loopM_pos K hK (fun _ => 1 / n)
    (fun _ => by positivity) hσ (s := k0) (hk0 x) (hk0 y)) (coneA_pos y)⟩

/-- **Statement 5.** For a lossless medium whose place round trip is connected and `σ > 0`: above
the switch exactly one non-zero non-negative state, at or below it none; every such state is
positive at every place. -/
theorem flat_lit_unique (hn : 0 < n) {K : ConeSwitch.Place n → Fin n → ℝ} (hK : ∀ x k, 0 ≤ K x k)
    (hL : Lossless K) {μ : ℝ} (h : IsTop (surf K) μ) {σ : ℝ} (hσ : 0 < σ)
    (hirr : SurfaceLoop.Irreducible (placeT K coneA (1 / n) σ)) {g : ℝ → ℝ} {γ : ℝ}
    (hg : Response g γ) :
    ((∃! e : ConeSwitch.Place n → ℝ, (∀ x, 0 ≤ e x) ∧ e ≠ 0 ∧
        loopMap (placeT K coneA (1 / n) σ) 0 g e = e) ↔ 1 < γ * (σ * μ)) ∧
      ∀ e : ConeSwitch.Place n → ℝ, (∀ x, 0 ≤ e x) → e ≠ 0 →
        loopMap (placeT K coneA (1 / n) σ) 0 g e = e → ∀ x, 0 < e x := by
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  refine ObeliskV1.ConeLitState.lit_unique_of _ (placeT_nonneg hK hσ.le) hg hirr (fun x => ?_) _
    (flat_switch hn hK hL h hσ.le hg)
  obtain ⟨k, hk⟩ := exists_pos_of_lossless hL x
  exact ⟨x, mul_pos (ObeliskV1.ConeLitState.loopM_pos K hK (fun _ => 1 / n) (fun _ => by positivity)
    hσ (s := k) hk hk) (coneA_pos x)⟩

/-! ### Media with loss (statement 8) -/

/-- With loss, the bounds hold with what comes back in place of the arrival: the mean of what
comes back is at most `μ`, `μ` is at most every bound on what comes back, and what comes back is at
most the arrival when no place sends more than one unit. -/
theorem flat_lossy (hn : 0 < n) {K : ConeSwitch.Place n → Fin n → ℝ} (hK : ∀ x k, 0 ≤ K x k) {μ : ℝ}
    (h : IsTop (surf K) μ) :
    (∑ k, ret K k) / n ≤ μ ∧ (∀ B, (∀ k, ret K k ≤ B) → μ ≤ B) ∧
      ((∀ x, ∑ k, K x k ≤ 1) → ∀ k, ret K k ≤ arrival K k) ∧
      (μ = (∑ k, ret K k) / n ↔ ∀ k, ret K k = μ) := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  obtain ⟨-, hB, ψ, -, hψ, heig⟩ := flat_top_spec hn hK h
  have hsum : ∑ k, ret K k = (∑ k, ∑ l, form K coneA k l) / n := by
    simp_rw [ret_eq]; rw [Finset.sum_div]; rfl
  have hcard : ∑ _k : Fin n, (n:ℝ) = n * n := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  refine ⟨?_, fun B hBk => ?_, fun hsub k => ?_, ?_⟩
  · have h1 := lower_of_bound hB
    rw [hcard] at h1
    rw [hsum, div_div, div_le_iff₀ (by positivity)]; linarith
  · refine top_le_of_back (form_nonneg hK coneA_nonneg) (form_symm K coneA)
      (s := fun _ => (n:ℝ)) (fun _ => hn') hψ heig fun k => ?_
    have := hBk k
    rw [ret_eq, div_le_iff₀ hn'] at this
    exact this
  · rw [ret_eq, arrival_eq]
    exact div_le_div_of_nonneg_right (back_le_reach hK coneA_nonneg hsub k) hn'.le
  · have hl := level_iff (form_symm K coneA) hB
    rw [hcard] at hl
    constructor
    · intro hμ k
      have := (hl.mp (by rw [hsum] at hμ; field_simp at hμ; linarith)) k
      rw [ret_eq, show back K coneA k = ∑ l, form K coneA k l from rfl, this]; field_simp
    · intro hk
      rw [Finset.sum_congr rfl fun k _ => hk k, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul]; field_simp

end flat

/-! ## 3. Sharp casting recovered (statement 6) -/

section sharp
variable {n : ℕ}
open ObeliskV1.ArrivalProfile

theorem coneK_lossless (p : ℝ) : Lossless (coneK (n := n) p) := fun x => by
  have := ObeliskV1.ConeLitState.coneK_sum p x; simpa using this

theorem coneK_nonneg {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) (x : ConeSwitch.Place n) (k : Fin n) :
    0 ≤ coneK p x k := castK_nonneg h0 h1 x.1 k

/-- The round trip of the general encoding at sharp casting is C-057's `latA`. -/
theorem surf_coneK (p : ℝ) : surf (coneK (n := n) p) = latA n p := by
  funext k l; unfold surf latA; rw [cone_gram]

/-- The arrival at sharp casting is C-054's line `sharpDensity`. -/
theorem arrival_coneK (hn : 0 < n) (p : ℝ) (k : Fin n) :
    arrival (coneK (n := n) p) k = sharpDensity p (mid n k) := by
  rw [← lattice_arrival hn p k]; unfold arrival; congr 1
  exact sum_place (fun z => tri z * castK p z k) fun z h => by rw [tri_out z h]; ring

theorem mid_dev (hn : 0 < n) (k : Fin n) : |mid n k - 1 / 2| ≤ ((n:ℝ) - 1) / (2 * n) := by
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hk : (k:ℝ) + 1 ≤ n := by exact_mod_cast k.isLt
  have hk0 : (0:ℝ) ≤ k := by positivity
  rw [show mid n k - 1 / 2 = (2 * (k:ℝ) + 1 - n) / (2 * n) by unfold mid; field_simp,
    abs_div, abs_of_pos (by positivity : (0:ℝ) < 2 * n)]
  apply div_le_div_of_nonneg_right _ (by positivity)
  rw [abs_le]; constructor <;> linarith

/-- **The greatest arrival at sharp casting, upper bound.** At every cell the arrival is at most
`1/2 + |2p − 1|·(n − 1)/(2n)`. -/
theorem sharp_arrival_le (hn : 0 < n) (p : ℝ) (k : Fin n) :
    sharpDensity p (mid n k) ≤ 1 / 2 + |2 * p - 1| * (((n:ℝ) - 1) / (2 * n)) := by
  have e : sharpDensity p (mid n k) = 1 / 2 + (2 * p - 1) * (mid n k - 1 / 2) := by
    rw [sharpDensity_affine]; ring
  rw [e]
  have h1 : (2 * p - 1) * (mid n k - 1 / 2) ≤ |2 * p - 1| * |mid n k - 1 / 2| := by
    rw [← abs_mul]; exact le_abs_self _
  have h2 := mul_le_mul_of_nonneg_left (mid_dev hn k) (abs_nonneg (2 * p - 1))
  linarith

/-- **The greatest arrival at sharp casting is attained** (at the rim cell when `p ≥ 1/2`, at the
cell nearest A otherwise). -/
theorem sharp_arrival_attained (hn : 0 < n) (p : ℝ) :
    ∃ k : Fin n, sharpDensity p (mid n k) = 1 / 2 + |2 * p - 1| * (((n:ℝ) - 1) / (2 * n)) := by
  have hn' : (n:ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  rcases le_total (1 / 2) p with hp | hp
  · refine ⟨lastCell hn, ?_⟩
    rw [abs_of_nonneg (by linarith), sharpDensity_affine, mid_last hn]
    field_simp; ring
  · refine ⟨⟨0, hn⟩, ?_⟩
    rw [abs_of_nonpos (by linarith), sharpDensity_affine]
    unfold mid; simp only [Nat.cast_zero, zero_add]
    field_simp; ring

/-- **At sharp casting the arrivals are level exactly when the split is even or there is one
cell.** -/
theorem sharp_level_iff (hn : 0 < n) (p : ℝ) :
    (∀ k, arrival (coneK (n := n) p) k = 1 / 2) ↔ p = 1 / 2 ∨ n = 1 := by
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  simp_rw [arrival_coneK hn]
  constructor
  · intro h
    have h0 := h ⟨0, hn⟩
    rw [sharpDensity_affine] at h0
    unfold mid at h0; simp only [Nat.cast_zero, zero_add] at h0
    by_cases hp : p = 1 / 2
    · exact Or.inl hp
    · right
      have h2 : (2 * p - 1) * (1 - n) = 0 := by field_simp at h0; linarith
      rcases mul_eq_zero.mp h2 with h3 | h3
      · exact absurd (by linarith : p = 1 / 2) hp
      · have : (n:ℝ) = 1 := by linarith
        exact_mod_cast this
  · rintro (hp | hn1) k
    · rw [hp]; exact sharpDensity_even _
    · subst hn1
      have hk : (k:ℕ) = 0 := by omega
      unfold mid sharpDensity; rw [hk]; norm_num; ring

/-- **Sharp casting, the largest value between its two ends.** For `0 ≤ p ≤ 1`, C-057's largest
value `μ` of `latA` satisfies `1/2 ≤ μ ≤ 1/2 + |2p − 1|·(n − 1)/(2n)`, with `μ = 1/2` exactly when
`p = 1/2` or `n = 1`; and `μ ≥ (2/n)·Σ_k sharpDensity²`. -/
theorem sharp_top (hn : 0 < n) {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) {μ : ℝ}
    (h : IsTop (latA n p) μ) :
    1 / 2 ≤ μ ∧ μ ≤ 1 / 2 + |2 * p - 1| * (((n:ℝ) - 1) / (2 * n)) ∧
      (μ = 1 / 2 ↔ p = 1 / 2 ∨ n = 1) ∧
      2 / n * ∑ k : Fin n, sharpDensity p (mid n k) ^ 2 ≤ μ := by
  rw [← surf_coneK] at h
  have hK := coneK_nonneg (n := n) h0 h1
  have hL := coneK_lossless (n := n) p
  refine ⟨flat_half_le hn hK hL h, flat_le_arrival hn hK hL h fun k => ?_, ?_, ?_⟩
  · rw [arrival_coneK hn]; exact sharp_arrival_le hn p k
  · rw [flat_half_iff hn hK hL h, sharp_level_iff hn]
  · have := flat_cs hn hK hL h
    simp_rw [arrival_coneK hn] at this; exact this

end sharp

/-! ## 4. A medium with loss: the brief's statement 8 corrected -/

section loss
variable {n : ℕ}

/-- ADDED candidate encoding, adopts nothing. Sharp casting at an even split with a uniform loss:
only the share `t` of what each place sends reaches the surface. An example, not a proposal. -/
def lossK (t : ℝ) (x : ConeSwitch.Place n) (k : Fin n) : ℝ := t * coneK (1/2) x k

theorem lossK_sum (t : ℝ) (x : ConeSwitch.Place n) : ∑ k, lossK t x k = t := by
  unfold lossK; rw [← Finset.mul_sum, coneK_lossless (1/2) x, mul_one]

/-- **Counterexample to "the mean arrival in place of 1/2".** Sharp casting at an even split with
a uniform loss: every place's sending reaches the surface only in the share `t` (`0 < t < 1`). The
mean arrival is `t/2` at every cell, but the largest value is `t²/2`, below it. -/
theorem loss_counterexample (hn : 0 < n) {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    (∀ k, arrival (lossK (n := n) t) k = t / 2) ∧
      IsTop (surf (lossK (n := n) t)) (t ^ 2 / 2) ∧ t ^ 2 / 2 < t / 2 := by
  have hs : surf (lossK (n := n) t) = fun k l => t ^ 2 * latA n (1/2) k l := by
    funext k l
    rw [← surf_coneK]; unfold surf lossK
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun x _ => by ring
  refine ⟨fun k => ?_, ⟨⟨fun _ => 1, ?_⟩, fun μ' u hu => ?_⟩, by nlinarith⟩
  · have e : arrival (lossK (n := n) t) k = t * arrival (coneK (1/2)) k := by
      unfold arrival lossK
      rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun x _ => by ring
    rw [e, arrival_coneK hn, ObeliskV1.ArrivalProfile.sharpDensity_even]; ring
  · rw [hs]
    refine ⟨(half_const hn).1, fun k => ?_⟩
    have := (half_const hn).2 k
    simp only [mul_one] at this ⊢
    rw [← Finset.mul_sum, this]; ring
  · rw [hs] at hu
    refine eigenvalue_le_of_bound hu fun v => ?_
    have hq : quad (fun k l => t ^ 2 * latA n (1/2) k l) v = t ^ 2 * quad (latA n (1/2)) v := by
      unfold quad; rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ => by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun l _ => by ring
    rw [hq]
    have := mul_le_mul_of_nonneg_left (half_bound hn v) (sq_nonneg t)
    linarith

end loss

/-! ## 5. Even smearing over the strip (statement 7) -/

section smear
variable {n : ℕ}

/-- ADDED candidate encoding, adopts nothing. Even smearing on the lattice: the place cell
`(i, j)` (down cell `i`, across cell `j`, `j ≤ i`) spreads its sending evenly over the cells from
`j` to `i`, its strip of surface. An example medium, not a proposal. -/
def smearF (z : Fin n × Fin n) (k : Fin n) : ℝ :=
  if z.2 ≤ k ∧ k ≤ z.1 then 1 / ((z.1 : ℝ) - z.2 + 1) else 0

/-- ADDED candidate encoding, adopts nothing. Even smearing from a lattice place. -/
def smearK (x : ConeSwitch.Place n) (k : Fin n) : ℝ := smearF x.1 k

theorem strip_pos (x : ConeSwitch.Place n) : 0 < (x.1.1 : ℝ) - x.1.2 + 1 := by
  have : (x.1.2 : ℝ) ≤ x.1.1 := by exact_mod_cast x.2
  linarith

theorem smearK_nonneg (x : ConeSwitch.Place n) (k : Fin n) : 0 ≤ smearK x k := by
  unfold smearK smearF; split_ifs
  · exact (one_div_pos.mpr (strip_pos x)).le
  · exact le_rfl

theorem smearK_cast_pos (x : ConeSwitch.Place n) : 0 < smearK x x.1.1 ∧ 0 < smearK x x.1.2 := by
  unfold smearK smearF
  have h := x.2
  constructor
  · rw [ite_eq_left ⟨h, le_rfl⟩]; exact one_div_pos.mpr (strip_pos x)
  · rw [ite_eq_left ⟨le_rfl, h⟩]; exact one_div_pos.mpr (strip_pos x)

theorem smearK_lossless : Lossless (smearK (n := n)) := by
  intro x
  unfold smearK smearF
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
  have hf : (Finset.univ.filter fun k : Fin n => x.1.2 ≤ k ∧ k ≤ x.1.1) = Finset.Icc x.1.2 x.1.1 := by
    ext k; simp [Finset.mem_Icc]
  rw [hf, Fin.card_Icc]
  have h := x.2
  have hle : (x.1.2 : ℕ) ≤ x.1.1 := h
  rw [Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_one]
  have := strip_pos x
  field_simp; ring

/-- What even smearing sends to the cell nearest A: `n·arrival = H_n − 1/2`, with
`H_n = Σ_{i<n} 1/(i + 1)`. -/
theorem smear_arrival_zero (hn : 0 < n) :
    (n:ℝ) * arrival (smearK (n := n)) ⟨0, hn⟩ = ∑ i : Fin n, 1 / ((i:ℝ) + 1) - 1 / 2 := by
  have hn' : (n:ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have e1 : ∑ x : ConeSwitch.Place n, coneA x * smearK x ⟨0, hn⟩ =
      ∑ z : Fin n × Fin n, tri z * smearF z ⟨0, hn⟩ :=
    sum_place (fun z => tri z * smearF z ⟨0, hn⟩) fun z h => by rw [tri_out z h]; ring
  unfold arrival; rw [e1]; field_simp
  rw [Fintype.sum_prod_type]
  have e2 : ∀ i : Fin n, ∑ j : Fin n, tri (i, j) * smearF (i, j) ⟨0, hn⟩ =
      1 / ((i:ℝ) + 1) - (if i = ⟨0, hn⟩ then 1 / 2 else 0) := by
    intro i
    have e3 : ∀ j : Fin n, tri (i, j) * smearF (i, j) ⟨0, hn⟩ =
        if j = ⟨0, hn⟩ then tri (i, ⟨0, hn⟩) / ((i:ℝ) + 1) else 0 := by
      intro j
      unfold smearF; dsimp only
      by_cases hj : j = ⟨0, hn⟩
      · subst hj
        rw [ite_eq_left ⟨le_rfl, by rw [Fin.le_def]; exact Nat.zero_le _⟩, ite_eq_left rfl]
        simp only [Nat.cast_zero, sub_zero]; ring
      · have : ¬ (j ≤ ⟨0, hn⟩ ∧ (⟨0, hn⟩ : Fin n) ≤ i) := by
          rintro ⟨h1, -⟩; apply hj
          have h2 : (j:ℕ) ≤ 0 := Fin.le_def.mp h1
          exact Fin.ext (show (j:ℕ) = 0 by omega)
        rw [ite_eq_right this, ite_eq_right hj, mul_zero]
    rw [Finset.sum_congr rfl fun j _ => e3 j, Finset.sum_ite_eq', ite_eq_left (Finset.mem_univ _)]
    unfold tri; dsimp only
    by_cases hi : i = ⟨0, hn⟩
    · subst hi; simp; norm_num
    · have hpos : (⟨0, hn⟩ : Fin n) < i := by
        rcases Fin.lt_or_le ⟨0, hn⟩ i with h | h
        · exact h
        · exfalso; apply hi; ext; simp only; have := Fin.le_def.mp h; simp at this; omega
      simp [hpos, hi]
  rw [Finset.sum_congr rfl fun i _ => e2 i, Finset.sum_sub_distrib, Finset.sum_ite_eq',
    ite_eq_left (Finset.mem_univ _)]
  ring

theorem harmonic_lt (m : ℕ) (hm : 3 ≤ m) :
    ∑ i ∈ Finset.range m, 1 / ((i:ℝ) + 1) < ((m:ℝ) + 1) / 2 := by
  induction m, hm using Nat.le_induction with
  | base => norm_num [Finset.sum_range_succ]
  | succ m hm ih =>
    rw [Finset.sum_range_succ]
    have : 1 / ((m:ℝ) + 1) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      have : (3:ℝ) ≤ m := by exact_mod_cast hm
      linarith
    push_cast; linarith

/-- On three or more cells even smearing's arrival at the cell nearest A is below one half: the
arrivals are not level. -/
theorem smear_arrival_zero_lt (hn : 3 ≤ n) :
    arrival (smearK (n := n)) ⟨0, by omega⟩ < 1 / 2 := by
  have hn0 : 0 < n := by omega
  have hn' : (0:ℝ) < n := by exact_mod_cast hn0
  have h := smear_arrival_zero hn0
  rw [Fin.sum_univ_eq_sum_range (fun i => 1 / ((i:ℝ) + 1)) n] at h
  have := harmonic_lt n hn
  have h2 : (n:ℝ) * arrival (smearK (n := n)) ⟨0, by omega⟩ < n * (1 / 2) := by linarith
  exact lt_of_mul_lt_mul_left h2 hn'.le

/-- **Even smearing's largest value lies strictly above one half on three or more cells**, so its
threshold in gain times share lies strictly below two. -/
theorem smear_half_lt (hn : 3 ≤ n) {μ : ℝ} (h : IsTop (surf (smearK (n := n))) μ) : 1 / 2 < μ := by
  have hn0 : 0 < n := by omega
  have hK : ∀ x k, 0 ≤ smearK (n := n) x k := smearK_nonneg
  have hle := flat_half_le hn0 hK smearK_lossless h
  rcases hle.lt_or_eq with hlt | heq
  · exact hlt
  · exfalso
    have := ((flat_half_iff hn0 hK smearK_lossless h).mp heq.symm) ⟨0, by omega⟩
    linarith [smear_arrival_zero_lt hn]

/-- **Correction to the brief: on one or two cells even smearing's arrivals are level** (the strip
has at most two cells, and smearing is then sharp casting at an even split), so there its largest
value is exactly one half and its threshold exactly two. -/
theorem smear_small (hn : 0 < n) (h2 : n ≤ 2) {μ : ℝ} (h : IsTop (surf (smearK (n := n))) μ) :
    (∀ k, arrival (smearK (n := n)) k = 1 / 2) ∧ μ = 1 / 2 := by
  have hlev : ∀ k, arrival (smearK (n := n)) k = 1 / 2 := by
    have hs := sum_arrival hn (smearK_lossless (n := n))
    interval_cases n
    · intro k
      rw [Fin.sum_univ_one] at hs
      have hk : k = 0 := Subsingleton.elim _ _
      rw [hk]; norm_num at hs ⊢; linarith
    · have h0 := smear_arrival_zero (n := 2) (by norm_num)
      rw [Fin.sum_univ_two] at h0
      rw [Fin.sum_univ_two] at hs
      have ha0 : arrival (smearK (n := 2)) 0 = 1 / 2 := by
        have : (⟨0, by norm_num⟩ : Fin 2) = 0 := rfl
        rw [this] at h0; norm_num at h0; linarith
      intro k
      fin_cases k
      · exact ha0
      · simp only [Fin.mk_one]; norm_num at hs; linarith
  exact ⟨hlev, (flat_half_iff hn smearK_nonneg smearK_lossless h).mpr hlev⟩

/-- Even smearing's round trip is connected (every place reaches both of its cast cells), so above
its switch there is exactly one lit state, positive everywhere. -/
theorem smear_irreducible (hn : 0 < n) {σ : ℝ} (hσ : 0 < σ) :
    SurfaceLoop.Irreducible (placeT (smearK (n := n)) coneA (1 / n) σ) :=
  flat_irreducible_of_cast hn smearK_nonneg smearK_cast_pos hσ

/-! ### An upper bound on even smearing's greatest arrival -/

theorem harm_log {c : ℝ} (hc : 0 < c) (m : ℕ) :
    ∑ t ∈ Finset.range m, 1 / ((t:ℝ) + c + 1) ≤ Real.log (m + c) - Real.log c := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ]
    have h1 : 0 < (m:ℝ) + c := by positivity
    have h2 : 1 / ((m:ℝ) + c + 1) ≤ Real.log ((m:ℝ) + c + 1) - Real.log ((m:ℝ) + c) := by
      rw [← Real.log_div (by positivity) h1.ne']
      have := Real.one_sub_inv_le_log_of_pos (x := ((m:ℝ) + c + 1) / ((m:ℝ) + c)) (by positivity)
      have e : 1 - (((m:ℝ) + c + 1) / ((m:ℝ) + c))⁻¹ = 1 / ((m:ℝ) + c + 1) := by
        field_simp; ring
      linarith
    have e2 : ((m + 1 : ℕ) : ℝ) + c = (m:ℝ) + c + 1 := by push_cast; ring
    rw [e2]
    linarith

theorem harm_one (m : ℕ) (hm : 1 ≤ m) :
    ∑ t ∈ Finset.range m, 1 / ((t:ℝ) + 1) ≤ 1 + Real.log m := by
  obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
  rw [Finset.sum_range_succ']
  have h := harm_log (c := 1) one_pos m'
  simp only [Real.log_one, sub_zero] at h
  have e : ∑ t ∈ Finset.range m', 1 / (((t + 1 : ℕ) : ℝ) + 1) =
      ∑ t ∈ Finset.range m', 1 / ((t:ℝ) + 1 + 1) :=
    Finset.sum_congr rfl fun t _ => by push_cast; ring
  rw [e]
  have e3 : (1:ℝ) / (((0:ℕ):ℝ) + 1) = 1 := by norm_num
  have e4 : Real.log (((m' + 1 : ℕ) : ℝ)) = Real.log ((m':ℝ) + 1) := by push_cast; rfl
  rw [e3, e4]
  linarith

theorem sum_ge_fin (k : Fin n) (f : ℕ → ℝ) :
    ∑ i : Fin n, (if k ≤ i then f i else 0) = ∑ t ∈ Finset.range (n - k), f (k + t) := by
  have e : ∀ i : Fin n, (if k ≤ i then f i else 0) =
      (fun m : ℕ => if (k:ℕ) ≤ m then f m else 0) i := by
    intro i
    by_cases h : k ≤ i
    · rw [ite_eq_left h]; exact (ite_eq_left (Fin.le_def.mp h)).symm
    · rw [ite_eq_right h]; exact (ite_eq_right fun h' => h (Fin.le_def.mpr h')).symm
  rw [Finset.sum_congr rfl fun i _ => e i,
    Fin.sum_univ_eq_sum_range (fun m => if (k:ℕ) ≤ m then f m else 0) n, ← Finset.sum_filter]
  have hf : (Finset.range n).filter (fun m => (k:ℕ) ≤ m) = Finset.Ico (k:ℕ) n := by
    ext m; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]; tauto
  rw [hf, Finset.sum_Ico_eq_sum_range]

theorem sum_le_fin (k : Fin n) (F : ℕ → ℝ) :
    ∑ j : Fin n, (if j ≤ k then F j else 0) = ∑ j ∈ Finset.range ((k:ℕ) + 1), F j := by
  have e : ∀ j : Fin n, (if j ≤ k then F j else 0) =
      (fun m : ℕ => if m ≤ (k:ℕ) then F m else 0) j := by
    intro j
    by_cases h : j ≤ k
    · rw [ite_eq_left h]; exact (ite_eq_left (Fin.le_def.mp h)).symm
    · rw [ite_eq_right h]; exact (ite_eq_right fun h' => h (Fin.le_def.mpr h')).symm
  rw [Finset.sum_congr rfl fun j _ => e j,
    Fin.sum_univ_eq_sum_range (fun m => if m ≤ (k:ℕ) then F m else 0) n, ← Finset.sum_filter]
  have hk := k.isLt
  have hf : (Finset.range n).filter (fun m => m ≤ (k:ℕ)) = Finset.range ((k:ℕ) + 1) := by
    ext m; simp only [Finset.mem_filter, Finset.mem_range]; omega
  rw [hf]

theorem smearF_nonneg (z : Fin n × Fin n) (k : Fin n) : 0 ≤ smearF z k := by
  unfold smearF; split_ifs with h
  · have : (z.2:ℝ) ≤ z.1 := by exact_mod_cast h.1.trans h.2
    exact (one_div_pos.mpr (by linarith)).le
  · exact le_rfl

theorem tri_le_one (z : Fin n × Fin n) : tri z ≤ 1 := by unfold tri; split_ifs <;> norm_num

theorem smear_step_a (k : Fin n) :
    ∑ z : Fin n × Fin n, tri z * smearF z k ≤ ∑ z : Fin n × Fin n, smearF z k - 1 / 2 := by
  have h : ∀ z : Fin n × Fin n,
      tri z * smearF z k ≤ smearF z k - (if z = (k, k) then 1 / 2 else 0) := by
    intro z
    by_cases hz : z = (k, k)
    · subst hz
      have h1 : tri (k, k) = 1 / 2 := by unfold tri; simp
      have h2 : smearF (k, k) k = 1 := by unfold smearF; simp
      rw [h1, h2, ite_eq_left rfl]; norm_num
    · rw [ite_eq_right hz, sub_zero]
      have := smearF_nonneg z k
      nlinarith [tri_le_one z, tri_nonneg z]
  calc _ ≤ ∑ z, (smearF z k - (if z = (k, k) then 1 / 2 else 0)) :=
        Finset.sum_le_sum fun z _ => h z
    _ = _ := by rw [Finset.sum_sub_distrib, Finset.sum_ite_eq', ite_eq_left (Finset.mem_univ _)]

theorem smear_inner (j k : Fin n) (hjk : j ≤ k) :
    ∑ i : Fin n, smearF (i, j) k =
      ∑ t ∈ Finset.range (n - k), 1 / ((t:ℝ) + ((k:ℝ) - j) + 1) := by
  have e : ∀ i : Fin n, smearF (i, j) k =
      if k ≤ i then (fun m : ℕ => 1 / ((m:ℝ) - j + 1)) i else 0 := by
    intro i; unfold smearF; dsimp only
    by_cases h : k ≤ i
    · rw [ite_eq_left ⟨hjk, h⟩, ite_eq_left h]
    · rw [ite_eq_right (fun h' => h h'.2), ite_eq_right h]
  rw [Finset.sum_congr rfl fun i _ => e i]
  refine (sum_ge_fin k (fun m : ℕ => 1 / ((m:ℝ) - j + 1))).trans ?_
  exact Finset.sum_congr rfl fun t _ => by push_cast; ring_nf

theorem prod_desc (n : ℕ) : ∀ k, k ≤ n → ∏ j ∈ Finset.range k, ((n:ℝ) - j) = (n.descFactorial k : ℝ)
  | 0, _ => by simp
  | k + 1, h => by
    rw [Finset.prod_range_succ, prod_desc n k (by omega), Nat.descFactorial_succ]
    push_cast [Nat.cast_sub (show k ≤ n by omega)]; ring

/-- `Σ_{j<k} (log(n − j) − log(k − j)) = log C(n, k) ≤ n·log 2`. -/
theorem log_choose_sum (k n : ℕ) (hk : k ≤ n) :
    ∑ j ∈ Finset.range k, (Real.log ((n:ℝ) - j) - Real.log ((k:ℝ) - j)) ≤ n * Real.log 2 := by
  have hpos : ∀ m, k ≤ m → ∀ j ∈ Finset.range k, ((m:ℝ) - j) ≠ 0 := by
    intro m hm j hj
    have h1 := Finset.mem_range.mp hj
    have : (j:ℝ) < m := by exact_mod_cast (by omega : j < m)
    linarith
  rw [Finset.sum_sub_distrib, ← Real.log_prod (hpos n hk), ← Real.log_prod (hpos k le_rfl),
    prod_desc n k hk, prod_desc k k le_rfl, Nat.descFactorial_self,
    Nat.descFactorial_eq_factorial_mul_choose]
  have hf : (0:ℝ) < (k.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos k
  have hc : (0:ℝ) < (n.choose k : ℝ) := by exact_mod_cast Nat.choose_pos hk
  push_cast
  rw [Real.log_mul hf.ne' hc.ne', add_sub_cancel_left, ← Real.log_pow]
  apply Real.log_le_log hc
  exact_mod_cast Nat.choose_le_two_pow n k

/-- **An upper bound on even smearing's greatest arrival.** At every cell,
`arrival ≤ log 2 + (1/2 + log n)/n` (C-054's continuum value at mid-height is `log 2`). -/
theorem smear_arrival_le (hn : 0 < n) (k : Fin n) :
    arrival (smearK (n := n)) k ≤ Real.log 2 + (1 / 2 + Real.log n) / n := by
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hkn : (k:ℕ) < n := k.isLt
  have e1 : (n:ℝ) * arrival (smearK (n := n)) k = ∑ z : Fin n × Fin n, tri z * smearF z k := by
    unfold arrival; rw [← mul_assoc, mul_one_div_cancel hn'.ne', one_mul]
    exact sum_place (fun z => tri z * smearF z k) fun z h => by rw [tri_out z h]; ring
  have e2 : ∑ z : Fin n × Fin n, smearF z k = ∑ j ∈ Finset.range ((k:ℕ) + 1),
      ∑ t ∈ Finset.range (n - k), 1 / ((t:ℝ) + ((k:ℝ) - j) + 1) := by
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    have : ∀ j : Fin n, ∑ i : Fin n, smearF (i, j) k = if j ≤ k then (fun m : ℕ =>
        ∑ t ∈ Finset.range (n - k), 1 / ((t:ℝ) + ((k:ℝ) - m) + 1)) j else 0 := by
      intro j
      by_cases h : j ≤ k
      · rw [ite_eq_left h, smear_inner j k h]
      · rw [ite_eq_right h]
        apply Finset.sum_eq_zero; intro i _
        unfold smearF; dsimp only; rw [ite_eq_right (fun h' => h h'.1)]
    exact (Finset.sum_congr rfl fun j _ => this j).trans (sum_le_fin k (fun m : ℕ =>
      ∑ t ∈ Finset.range (n - k), 1 / ((t:ℝ) + ((k:ℝ) - m) + 1)))
  have hb : ∑ j ∈ Finset.range ((k:ℕ) + 1), ∑ t ∈ Finset.range (n - k),
      1 / ((t:ℝ) + ((k:ℝ) - j) + 1) ≤ (n:ℝ) * Real.log 2 + (1 + Real.log n) := by
    rw [Finset.sum_range_succ]
    have hlast : ∑ t ∈ Finset.range (n - k), 1 / ((t:ℝ) + ((k:ℝ) - ((k:ℕ):ℝ)) + 1) ≤
        1 + Real.log n := by
      simp only [sub_self, add_zero]
      refine (harm_one (n - k) (by omega)).trans ?_
      have h0 : (0:ℝ) < ((n - k : ℕ) : ℝ) := by
        have : 0 < n - (k:ℕ) := by omega
        exact_mod_cast this
      have : Real.log ((n - k : ℕ) : ℝ) ≤ Real.log n :=
        Real.log_le_log h0 (by exact_mod_cast Nat.sub_le n k)
      linarith
    have hrest : ∑ j ∈ Finset.range k, ∑ t ∈ Finset.range (n - k),
        1 / ((t:ℝ) + ((k:ℝ) - j) + 1) ≤
        ∑ j ∈ Finset.range k, (Real.log ((n:ℝ) - j) - Real.log ((k:ℝ) - j)) := by
      refine Finset.sum_le_sum fun j hj => ?_
      have hj' : j < (k:ℕ) := Finset.mem_range.mp hj
      have hc : (0:ℝ) < (k:ℝ) - j := by
        have : (j:ℝ) < k := by exact_mod_cast hj'
        linarith
      have := harm_log hc (n - k)
      have e : (((n - k : ℕ) : ℝ) + ((k:ℝ) - j)) = (n:ℝ) - j := by
        rw [Nat.cast_sub hkn.le]; ring
      rw [e] at this; exact this
    have hD := log_choose_sum (k:ℕ) n hkn.le
    linarith
  have ha := smear_step_a k
  rw [e2] at ha
  have h3 : (n:ℝ) * arrival (smearK (n := n)) k ≤ n * (Real.log 2 + (1 / 2 + Real.log n) / n) := by
    rw [e1, mul_add, mul_div_cancel₀ _ hn'.ne']; linarith
  exact le_of_mul_le_mul_left h3 hn'

/-- **Even smearing's switch, bracketed.** For three or more cells the largest value lies strictly
above one half and at most `log 2 + (1/2 + log n)/n`. -/
theorem smear_top (hn : 3 ≤ n) {μ : ℝ} (h : IsTop (surf (smearK (n := n))) μ) :
    1 / 2 < μ ∧ μ ≤ Real.log 2 + (1 / 2 + Real.log n) / n := by
  have hn0 : 0 < n := by omega
  exact ⟨smear_half_lt hn h,
    flat_le_arrival hn0 smearK_nonneg smearK_lossless h fun k => smear_arrival_le hn0 k⟩

end smear

/-! ## 6. Round the axis (statement 9) -/

section axis
variable {n : ℕ}

theorem sum_half (m : ℕ) : ∑ i ∈ Finset.range m, ((i:ℝ) + 1 / 2) = (m:ℝ) ^ 2 / 2 := by
  induction m with
  | zero => simp
  | succ m ih => rw [Finset.sum_range_succ, ih]; push_cast; ring

theorem sum_half_sq (m : ℕ) :
    ∑ i ∈ Finset.range m, ((i:ℝ) + 1 / 2) ^ 2 = (m:ℝ) * (4 * (m:ℝ) ^ 2 - 1) / 12 := by
  induction m with
  | zero => simp
  | succ m ih => rw [Finset.sum_range_succ, ih]; push_cast; ring

/-- The ring areas of the cells add up to one half (constants `√2`, `2π` dropped, as in C-059). -/
theorem sum_area (hn : 0 < n) : ∑ k : Fin n, area n k = 1 / 2 := by
  have hn' : (n:ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  unfold area mid
  rw [Fin.sum_univ_eq_sum_range (fun i => ((i:ℝ) + 1 / 2) / n / n) n, ← Finset.sum_div,
    ← Finset.sum_div, sum_half]
  field_simp

/-- The places' volumes add up to `1/3 − 1/(12 n²)` (constant `2π` dropped, as in C-059). -/
theorem sum_volP (hn : 0 < n) :
    ∑ x : ConeSwitch.Place n, volP x = 1 / 3 - 1 / (12 * (n:ℝ) ^ 2) := by
  have hn' : (n:ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have e1 : ∑ x : ConeSwitch.Place n, volP x = ∑ z : Fin n × Fin n, vol n z :=
    sum_place (vol n) fun z h => vol_out z h
  rw [e1, Fintype.sum_prod_type]
  have e2 : ∀ i : Fin n, ∑ j : Fin n, vol n (i, j) = ((i:ℝ) + 1 / 2) ^ 2 / (n:ℝ) ^ 3 := by
    intro i
    unfold vol
    rw [← Finset.sum_div]
    dsimp only
    rw [← Finset.sum_mul, row_sum]
    unfold mid; field_simp
  rw [Finset.sum_congr rfl fun i _ => e2 i,
    Fin.sum_univ_eq_sum_range (fun i => ((i:ℝ) + 1 / 2) ^ 2 / (n:ℝ) ^ 3) n, ← Finset.sum_div,
    sum_half_sq]
  field_simp; ring

/-- ADDED candidate encoding, adopts nothing. The place round trip round the axis for any medium
`K`: C-044's `loopM` with patch weight `1/area` and share `σ`, weighted by the sending place's
volume (C-059's `axisT` is the case `K = coneK p`). -/
def axisLoop (K : ConeSwitch.Place n → Fin n → ℝ) (σ : ℝ) (x y : ConeSwitch.Place n) : ℝ :=
  loopM K (wA n) (fun _ => σ) x y * volP y

/-- ADDED candidate encoding, adopts nothing. `μ` is the largest value of the round trip round the
axis for the medium `K`: a characteristic value of the volume-weighted surface form against the
ring areas, which bounds that form. -/
def IsAxisTop (K : ConeSwitch.Place n → Fin n → ℝ) (μ : ℝ) : Prop :=
  (∃ ψ : Fin n → ℝ, ψ ≠ 0 ∧ ∀ k, ∑ l, form K volP k l * ψ l = μ * area n k * ψ k) ∧
    IsAreaBound (form K volP) (area n) μ

theorem volP_nonneg (x : ConeSwitch.Place n) : 0 ≤ volP x := (volP_pos x).le

theorem axis_top (hn : 0 < n) {K : ConeSwitch.Place n → Fin n → ℝ} (hK : ∀ x k, 0 ≤ K x k) :
    ∃ μ, IsAxisTop K μ ∧ ∃ ψ : Fin n → ℝ, (∀ k, 0 ≤ ψ k) ∧ ψ ≠ 0 ∧
      ∀ k, ∑ l, form K volP k l * ψ l = μ * area n k * ψ k := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  obtain ⟨μ, ψ, hψ0, hψ, heig, hB⟩ :=
    top_nonneg (form_nonneg hK volP_nonneg) (form_symm K volP) (s := area n) area_pos
  exact ⟨μ, ⟨⟨ψ, hψ, heig⟩, hB⟩, ψ, hψ0, hψ, heig⟩

theorem axis_top_spec (hn : 0 < n) {K : ConeSwitch.Place n → Fin n → ℝ} (hK : ∀ x k, 0 ≤ K x k)
    {μ : ℝ} (h : IsAxisTop K μ) : ∃ ψ : Fin n → ℝ, (∀ k, 0 ≤ ψ k) ∧ ψ ≠ 0 ∧
      ∀ k, ∑ l, form K volP k l * ψ l = μ * area n k * ψ k := by
  obtain ⟨μ0, ⟨⟨ψ1, hψ1, he1⟩, hB0⟩, ψ, hψ0, hψ, heig⟩ := axis_top hn hK
  obtain ⟨⟨ψ', hψ', heig'⟩, hB⟩ := h
  have he : μ0 = μ := top_unique area_pos hψ heig hB0 hψ' heig' hB
  subst he
  exact ⟨ψ, hψ0, hψ, heig⟩

/-- **Round the axis, lower end.** For every lossless medium the largest value is at least the
mean arrival per unit area, `(total volume)/(total area) = 2/3 − 1/(6 n²)`. -/
theorem axis_mean_le (hn : 0 < n) {K : ConeSwitch.Place n → Fin n → ℝ} (hL : Lossless K) {μ : ℝ}
    (h : IsAxisTop K μ) : 2 / 3 - 1 / (6 * (n:ℝ) ^ 2) ≤ μ := by
  have h1 := lower_of_bound h.2
  rw [show ∑ k, ∑ l, form K volP k l = ∑ k, back K volP k from rfl] at h1
  simp_rw [back_eq_reach hL] at h1
  rw [sum_reach hL, sum_volP hn, sum_area hn] at h1
  have e : 2 / 3 - 1 / (6 * (n:ℝ) ^ 2) = 2 * (1 / 3 - 1 / (12 * (n:ℝ) ^ 2)) := by ring
  rw [e]; linarith

/-- **Round the axis, upper end.** The largest value is at most any bound on the arrival per unit
area. -/
theorem axis_le (hn : 0 < n) {K : ConeSwitch.Place n → Fin n → ℝ} (hK : ∀ x k, 0 ≤ K x k)
    (hL : Lossless K) {μ : ℝ} (h : IsAxisTop K μ) {B : ℝ}
    (hB : ∀ k, reach K volP k / area n k ≤ B) : μ ≤ B := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  obtain ⟨ψ, -, hψ, heig⟩ := axis_top_spec hn hK h
  refine top_le_of_back (form_nonneg hK volP_nonneg) (form_symm K volP) area_pos hψ heig
    fun k => ?_
  have := hB k
  rw [div_le_iff₀ (area_pos k), ← back_eq_reach hL] at this
  exact this

/-- **Round the axis, equality exactly when level per unit area.** -/
theorem axis_level_iff (hn : 0 < n) {K : ConeSwitch.Place n → Fin n → ℝ} (hL : Lossless K)
    {μ : ℝ} (h : IsAxisTop K μ) :
    μ = 2 / 3 - 1 / (6 * (n:ℝ) ^ 2) ↔ ∀ k, reach K volP k = μ * area n k := by
  have hl := level_iff (form_symm K volP) h.2
  rw [show ∑ k, ∑ l, form K volP k l = ∑ k, back K volP k from rfl] at hl
  rw [show (∀ k, ∑ l, form K volP k l = μ * area n k) ↔ ∀ k, reach K volP k = μ * area n k from
    forall_congr' fun k => by rw [← back_eq_reach hL]; rfl] at hl
  simp_rw [back_eq_reach hL] at hl
  rw [sum_reach hL, sum_volP hn, sum_area hn] at hl
  rw [← hl]
  have hn' : (n:ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have e : 1 / (6 * (n:ℝ) ^ 2) = 2 * (1 / (12 * (n:ℝ) ^ 2)) := by field_simp; ring
  constructor <;> intro h' <;> linarith

/-- **The switch round the axis, for every lossless medium.** -/
theorem axis_switch (hn : 0 < n) {K : ConeSwitch.Place n → Fin n → ℝ} (hK : ∀ x k, 0 ≤ K x k)
    (hL : Lossless K) {μ : ℝ} (h : IsAxisTop K μ) {σ : ℝ} (hσ : 0 ≤ σ) {g : ℝ → ℝ} {γ : ℝ}
    (hg : Response g γ) :
    (∃ e : ConeSwitch.Place n → ℝ, (∀ x, 0 ≤ e x) ∧ e ≠ 0 ∧
        loopMap (axisLoop K σ) 0 g e = e) ↔ 1 < γ * (σ * μ) := by
  have : Nonempty (ConeSwitch.Place n) := ⟨⟨(⟨0, hn⟩, ⟨0, hn⟩), le_rfl⟩⟩
  have hn2 : (0:ℝ) < 1 / (6 * (n:ℝ) ^ 2) := by
    have : (0:ℝ) < n := by exact_mod_cast hn
    positivity
  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hμ : 0 < μ := by
    have := axis_mean_le hn hL h
    have : 1 / (6 * (n:ℝ) ^ 2) ≤ 1 / 6 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
    linarith
  obtain ⟨ψ, hψ0, hψ, heig⟩ := axis_top_spec hn hK h
  exact switch_any hg K hK volP volP_pos (area n) area_pos hσ hμ ψ hψ0 hψ heig h.2

/-- ADDED candidate encoding, adopts nothing. A medium that spreads every place's sending over the
whole surface in proportion to ring area (not confined to the place's strip). An example only. -/
def areaK (_x : ConeSwitch.Place n) (k : Fin n) : ℝ := 2 * area n k

/-- **Level per unit area is achieved by a lossless medium**: spreading in proportion to ring area
is lossless, its arrival per unit area is the same at every cell, and its largest value is exactly
the mean `2/3 − 1/(6 n²)`, the least any lossless medium can have round the axis. -/
theorem areaK_top (hn : 0 < n) :
    Lossless (areaK (n := n)) ∧ (∀ k, reach (areaK (n := n)) volP k / area n k =
      2 / 3 - 1 / (6 * (n:ℝ) ^ 2)) ∧ IsAxisTop (areaK (n := n)) (2 / 3 - 1 / (6 * (n:ℝ) ^ 2)) := by
  have hL : Lossless (areaK (n := n)) := fun x => by
    unfold areaK; rw [← Finset.mul_sum, sum_area hn]; norm_num
  have hr : ∀ k, reach (areaK (n := n)) volP k = (2 / 3 - 1 / (6 * (n:ℝ) ^ 2)) * area n k := by
    intro k; unfold reach areaK
    rw [show ∑ x : ConeSwitch.Place n, volP x * (2 * area n k) = (∑ x, volP x) * (2 * area n k) by
      rw [Finset.sum_mul], sum_volP hn]
    ring
  have hK : ∀ x k, 0 ≤ areaK (n := n) x k := fun x k => by
    unfold areaK; exact mul_nonneg (by norm_num) (area_pos k).le
  refine ⟨hL, fun k => by rw [hr k, mul_div_cancel_right₀ _ (area_pos k).ne'], ⟨⟨fun _ => 1,
    fun h1 => by have := congrFun h1 ⟨0, hn⟩; simp at this, fun k => ?_⟩, ?_⟩⟩
  · simp only [mul_one]
    rw [show ∑ l, form (areaK (n := n)) volP k l = back areaK volP k from rfl, back_eq_reach hL, hr k]
  · refine bound_of_rows (form_nonneg hK volP_nonneg) (form_symm _ volP) fun k => ?_
    rw [show ∑ l, form (areaK (n := n)) volP k l = back areaK volP k from rfl, back_eq_reach hL, hr k]

end axis

end

end ObeliskV1.AnyMedium
