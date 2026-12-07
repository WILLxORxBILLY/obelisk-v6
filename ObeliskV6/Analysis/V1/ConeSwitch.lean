import Mathlib
import ObeliskV6.Analysis.V1.SurfaceLoop
import ObeliskV6.Analysis.V1.ArrivalProfile

/-! **Carried into v6** from obelisk v1 (GitHub `obelisk-theory`), `theory/proofs/lean/Obelisk/ConeSwitch.lean` at main `3a067ad6` (contained in obelisk-theory main `6eb1683`); Lean 4.34. Namespace `Obelisk` is renamed `ObeliskV1`; imports point here. Proofs unchanged except local fixes for Lean 4.36 and the Physlib Mathlib. Quotations of the owner inside comments are replaced by a marker; the words stay in the source repository. v1 has its own geometry; nothing here is stated on the primitives of `Obelisk/Primitives.lean`. Record labels (W-, TC-, R-, S-) are v1's. -/


/-!
# The cone's own switch: the largest value of the loop's round trip for the cone itself
# (ADDED candidate encoding, adopts nothing)

Agent-written (Claude Code subagent alpha-trion for the session e13cf057, 2026-11-12),
**tracker #169**. Brief and results: `records/runs/20261112-cone-switch/brief.md`,
`records/runs/20261112-cone-switch/RESULTS.md`. In the build root since 2026-11-13 (imported by
`Obelisk.lean` as a module the trunk uses, tracker #211; outside it before): `lake build` builds it,
as does `lake build ObeliskV1.ConeSwitch`; axioms in
`check/ConeSwitchAxioms.lean`. No existing module is changed. It uses `Obelisk.SurfaceLoop`
(C-044's loop, `loopM`, `switch_on_iff`, `rayleighBound_of_pos_eigen`) and
`Obelisk.ArrivalProfile` (C-054's `sharpDensity`, `ringArea`, `across_perArea_unbounded`).

**ADDED candidate encoding, adopts nothing.** Every definition below is an agent's encoding.
Standing assumptions, each an example chosen to isolate the geometry and not a claim of the theory:

* one half-plane of one direction round the axis; a surface point is named by its radius
  `ρ ∈ [0, 1]` (`ρ = 0` at A, `ρ = 1` at the rim); the places are those whose two arms both land
  (C-054's triangle), uniform in area, except in the section "round the axis";
* sharp casting: a place at `(r, h)` sends a share `p` to its down point (radius `r`) and `1 − p`
  to its across point (radius `1 − h`);
* the round trip is the overlap round trip of C-044 item 7 (`SurfaceLoop.loopM`): what a place
  sends lands on the surface, every patch sends back the same share `σ`, and what comes back to a
  place is read at its two cast points with the same two shares. "Seen from the surface" means the
  same round trip started and ended on the surface;
* on the lattice the surface is cut into `n` equal cells, and a place cell `(i, j)` (down point in
  cell `i`, across point in cell `j`) is weighted by the exact share of that square lying in the
  triangle: `1` below the diagonal, `1/2` on it, `0` above (`tri`).

Nothing here is read as, or measures, activation. No meaning is proposed for any held item or for
the 45° angle. No law is chosen. No definition is motivated by Canonicle or any other application.

## What is proved (plain words)

* **The form** (`gram`, `latA_eq`, `latA_apply`; continuum `contM_form`). On the lattice the round
  trip seen from the surface is exactly `m(ρ_k)·φ_k + (c/n)·Σφ`, with `ρ_k` the cell midpoint,
  `m(ρ) = p²ρ + (1 − p)²(1 − ρ)` and `c = p(1 − p)`; in the continuum it is
  `m(ρ)·φ(ρ) + c·∫₀¹φ`.
* **Even split** (`half_const`, `half_zero_sum`, `half_spectrum`, `half_bound`,
  `half_bound_eq_iff`; continuum `contM_half_const`, `contM_half_zero`, `contM_half_rayleigh`).
  The level pattern comes back half-fold, every pattern of zero total a quarter-fold, nothing else
  is a value, and the quadratic form is at most `1/2` of the squared length, with equality exactly
  for level patterns (the equality case on the lattice only).
* **Uneven split** (`lattice_top`, `rk1_top`; continuum `muC_gt`, `muC_ratio`, `muC_secular`,
  `contM_eigen`, `contM_rayleigh`, `muC_tendsto`). The largest value is the root `μ` of
  `c·Σ 1/(μ − m) = 1` (lattice) or `c·∫ 1/(μ − m) = 1` (continuum), with the positive pattern
  `1/(μ − m(ρ))`; in the continuum `μ = (bE − a)/(E − 1)`, `E = exp((b − a)/c)`,
  `a = (1 − p)²`, `b = p²`, above both `a` and `b`, and `μ → 1/2` as `p → 1/2`. The lattice value
  never exceeds the continuum one (`lattice_le_cont`).
* **Through C-044** (`weighted_switch_iff`, `cone_switch_iff`, `cone_switch_half`). On the lattice,
  with places weighted by area, every patch sending back the share `σ`, and a response in C-044's
  class with slope `γ` at zero, a non-zero self-sustained state exists exactly when `γ·σ·μ > 1`; at
  an even split exactly when `γ·σ > 2`.
* **The first pattern to light** (`pattern_lt`, `pattern_gt`, `pattern_half`, `pattern_ratio`,
  `lattice_pattern_strictMono`, `lattice_pattern_strictAnti`). Level at an even split; rising
  toward the rim when more goes down; toward A when more goes across; rim to A in the ratio
  `(μ − a)/(μ − b)`.
* **With C-054** (`sharpDensity_eq`, `contM_one`, `lattice_arrival`, `lattice_ones`). The round
  trip applied to the level pattern is C-054's arrival line, and that line is `m(ρ) + p(1 − p)`.
* **Round the axis** (`contM3_form`, `contM3_one`, `contM3_diag_unbounded`). With places uniform in
  volume and returns read per unit area, the part of the round trip that returns a pattern to the
  patch it left grows without bound toward A whenever `p < 1`.
-/

namespace ObeliskV1.ConeSwitch

noncomputable section

section Lattice
open Finset ObeliskV1.SurfaceLoop
variable {n : ℕ}
/-- ADDED candidate encoding, adopts nothing. The weight of the place cell `(i, j)` (down point in
surface cell `i`, across point in cell `j`): the share of that square lying in the triangle of
places whose two arms both land, `across ≤ down`. -/
def tri (z : Fin n × Fin n) : ℝ := if z.2 < z.1 then 1 else if z.2 = z.1 then 1/2 else 0
/-- ADDED candidate encoding, adopts nothing. Sharp casting on the lattice: the share of what place
cell `z` sends that lands on surface cell `k` (`p` down, `1 − p` across). -/
def castK (p : ℝ) (z : Fin n × Fin n) (k : Fin n) : ℝ :=
  (if z.1 = k then p else 0) + (if z.2 = k then 1 - p else 0)
theorem sum_lt (k : Fin n) : ∑ j : Fin n, (if j < k then (1:ℝ) else 0) = k := by
  rw [Finset.sum_boole]
  have : (univ.filter (fun j : Fin n => j < k)) = Iio k := by ext j; simp
  rw [this, Fin.card_Iio]

theorem sum_gt (k : Fin n) : ∑ j : Fin n, (if k < j then (1:ℝ) else 0) = (n:ℝ) - 1 - k := by
  rw [Finset.sum_boole]
  have : (univ.filter (fun j : Fin n => k < j)) = Ioi k := by ext j; simp
  rw [this, Fin.card_Ioi]
  have h := k.isLt
  rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; simp

theorem row_sum (k : Fin n) : ∑ j : Fin n, tri (k, j) = k + 1/2 := by
  have : ∀ j : Fin n, tri (k, j) = (if j < k then 1 else 0) + (if j = k then 1/2 else 0) := by
    intro j; unfold tri; dsimp only
    rcases lt_trichotomy j k with h | h | h
    · simp [h, ne_of_lt h]
    · subst h; simp
    · simp [not_lt_of_gt h, ne_of_gt h]
  simp_rw [this, Finset.sum_add_distrib, sum_lt, Finset.sum_ite_eq']; simp

theorem col_sum (k : Fin n) : ∑ i : Fin n, tri (i, k) = (n:ℝ) - k - 1/2 := by
  have : ∀ i : Fin n, tri (i, k) = (if k < i then 1 else 0) + (if i = k then 1/2 else 0) := by
    intro i; unfold tri; dsimp only
    rcases lt_trichotomy k i with h | h | h
    · simp [h, ne_of_gt h]
    · subst h; simp
    · simp [not_lt_of_gt h, ne_of_lt h, (ne_of_lt h).symm]
  simp_rw [this, Finset.sum_add_distrib, sum_gt, Finset.sum_ite_eq']; simp; ring

theorem tri_swap (k l : Fin n) : tri (k, l) + tri (l, k) = 1 := by
  unfold tri; dsimp only
  rcases lt_trichotomy k l with h | h | h
  · simp [h, not_lt_of_gt h, ne_of_gt h]
  · subst h; norm_num
  · simp [h, not_lt_of_gt h, ne_of_gt h]

theorem gram (p : ℝ) (k l : Fin n) :
    ∑ z, tri z * castK p z k * castK p z l =
      (if k = l then p ^ 2 * ((k:ℝ) + 1/2) + (1 - p) ^ 2 * ((n:ℝ) - k - 1/2) else 0) + p * (1 - p) := by
  rw [Fintype.sum_prod_type]
  simp only [castK, mul_add, add_mul, Finset.sum_add_distrib, ite_mul, mul_ite, mul_zero, zero_mul,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.sum_ite_irrel, Finset.sum_const_zero]
  have hs := tri_swap k l
  by_cases hkl : k = l
  · subst hkl
    simp only [↓reduceIte]
    rw [← Finset.sum_mul, ← Finset.sum_mul, ← Finset.sum_mul, ← Finset.sum_mul, row_sum, col_sum]
    have : tri (k, k) = 1/2 := by unfold tri; simp
    rw [this]; ring
  · simp only [show ¬ l = k from Ne.symm hkl, hkl, ↓reduceIte]
    linear_combination (p * (1 - p)) * hs

/-- The midpoint radius of surface cell `k`. -/
def mid (n : ℕ) (k : Fin n) : ℝ := ((k : ℝ) + 1/2) / n
/-- The returned-in-place line `m(ρ) = p²ρ + (1 − p)²(1 − ρ)`. -/
def mLine (p ρ : ℝ) : ℝ := p ^ 2 * ρ + (1 - p) ^ 2 * (1 - ρ)
/-- ADDED candidate encoding, adopts nothing. The lattice round trip seen from the surface, with
unit share sent back: `(1/n) Σ_z tri z · castK z k · castK z l` (each place weighted by its area,
in units of `1/n²`, read per unit length of surface, `1/n`). -/
def latA (n : ℕ) (p : ℝ) (k l : Fin n) : ℝ := (1 / n) * ∑ z, tri z * castK p z k * castK p z l

theorem latA_eq (hn : 0 < n) (p : ℝ) (k l : Fin n) :
    latA n p k l = (if k = l then mLine p (mid n k) else 0) + p * (1 - p) / n := by
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  unfold latA; rw [gram]
  split_ifs
  · unfold mLine mid; field_simp; ring
  · simp; ring

theorem latA_apply (hn : 0 < n) (p : ℝ) (φ : Fin n → ℝ) (k : Fin n) :
    ∑ l, latA n p k l * φ l = mLine p (mid n k) * φ k + p * (1 - p) / n * ∑ l, φ l := by
  simp only [latA_eq hn, add_mul, Finset.sum_add_distrib, ite_mul, zero_mul, Finset.sum_ite_eq,
    Finset.mem_univ, ↓reduceIte, Finset.mul_sum]

theorem tri_nonneg (z : Fin n × Fin n) : 0 ≤ tri z := by unfold tri; split_ifs <;> norm_num

theorem castK_nonneg {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) (z : Fin n × Fin n) (k : Fin n) :
    0 ≤ castK p z k := by unfold castK; split_ifs <;> linarith

theorem latA_nonneg {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) (k l : Fin n) : 0 ≤ latA n p k l := by
  unfold latA
  exact mul_nonneg (by positivity) (Finset.sum_nonneg fun z _ =>
    mul_nonneg (mul_nonneg (tri_nonneg z) (castK_nonneg h0 h1 z k)) (castK_nonneg h0 h1 z l))

theorem latA_symm (p : ℝ) (k l : Fin n) : latA n p k l = latA n p l k := by
  unfold latA; congr 1; exact Finset.sum_congr rfl fun z _ => by ring

theorem mLine_half (ρ : ℝ) : mLine (1/2) ρ = 1/4 := by unfold mLine; ring

theorem half_apply (hn : 0 < n) (φ : Fin n → ℝ) (k : Fin n) :
    ∑ l, latA n (1/2) k l * φ l = 1/4 * φ k + 1 / (4 * n) * ∑ l, φ l := by
  rw [latA_apply hn, mLine_half]; congr 1; ring

theorem half_const (hn : 0 < n) : HasEigen (latA n (1/2)) (1/2) (fun _ => 1) := by
  refine ⟨fun h => by
    have := congrFun h ⟨0, hn⟩; simp at this, fun k => ?_⟩
  rw [half_apply hn]
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  simp; field_simp; ring

theorem half_zero_sum (hn : 0 < n) (φ : Fin n → ℝ) (hφ : ∑ l, φ l = 0) (k : Fin n) :
    ∑ l, latA n (1/2) k l * φ l = 1/4 * φ k := by
  rw [half_apply hn, hφ]; ring

theorem half_spectrum (hn : 0 < n) {μ : ℝ} {u : Fin n → ℝ} (h : HasEigen (latA n (1/2)) μ u) :
    μ = 1/2 ∨ μ = 1/4 := by
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have he : ∀ k, 1/4 * u k + 1 / (4 * n) * ∑ l, u l = μ * u k := fun k => by
    rw [← half_apply hn]; exact h.2 k
  by_cases hs : ∑ l, u l = 0
  · right
    obtain ⟨k, hk⟩ : ∃ k, u k ≠ 0 := by
      by_contra hc; push Not at hc; exact h.1 (funext hc)
    have := he k; rw [hs] at this
    have : (μ - 1/4) * u k = 0 := by linarith
    rcases mul_eq_zero.mp this with h1 | h1
    · linarith
    · exact absurd h1 hk
  · left
    have hsum : ∑ k, (1/4 * u k + 1 / (4 * n) * ∑ l, u l) = ∑ k, μ * u k :=
      Finset.sum_congr rfl fun k _ => he k
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
    rw [← Finset.mul_sum] at hsum
    have hn4 : (n:ℝ) * (1 / (4 * n)) = 1/4 := by field_simp
    have : (μ - 1/2) * ∑ l, u l = 0 := by
      linear_combination -hsum + (∑ l, u l) * hn4
    rcases mul_eq_zero.mp this with h1 | h1
    · linarith
    · exact absurd h1 hs

theorem lagrange (φ : Fin n → ℝ) :
    ∑ k, ∑ l, (φ k - φ l) ^ 2 = 2 * (n * normSq φ - (∑ l, φ l) ^ 2) := by
  unfold normSq
  have e : ∀ k, ∑ l, (φ k - φ l) ^ 2 = n * φ k ^ 2 + ∑ l, φ l ^ 2 - 2 * φ k * ∑ l, φ l := by
    intro k
    rw [Finset.sum_congr rfl fun l _ => (show (φ k - φ l) ^ 2 = φ k ^ 2 + φ l ^ 2 - 2 * φ k * φ l by
      ring), Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum]
  rw [Finset.sum_congr rfl fun k _ => e k, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum,
    ← Finset.sum_mul, ← Finset.mul_sum]
  ring

theorem half_quad (hn : 0 < n) (φ : Fin n → ℝ) :
    quad (latA n (1/2)) φ = 1/4 * normSq φ + 1 / (4 * n) * (∑ l, φ l) ^ 2 := by
  unfold quad normSq
  have : ∀ k, ∑ l, φ k * latA n (1/2) k l * φ l = φ k * (1/4 * φ k + 1 / (4 * n) * ∑ l, φ l) := by
    intro k; rw [← half_apply hn, Finset.mul_sum]; exact Finset.sum_congr rfl fun l _ => by ring
  rw [Finset.sum_congr rfl fun k _ => this k]
  rw [Finset.sum_congr rfl fun k _ => (show φ k * (1/4 * φ k + 1 / (4 * n) * ∑ l, φ l) =
      1/4 * φ k ^ 2 + (1 / (4 * n) * ∑ l, φ l) * φ k by ring), Finset.sum_add_distrib,
    ← Finset.mul_sum, ← Finset.mul_sum]
  ring

theorem half_bound (hn : 0 < n) : IsRayleighBound (latA n (1/2)) (1/2) :=
  rayleighBound_of_pos_eigen _ (fun k l => latA_nonneg (by norm_num) (by norm_num) k l)
    (latA_symm _) (fun _ => 1) (fun _ => one_pos) (1/2) (half_const hn).2

theorem half_bound_eq_iff (hn : 0 < n) (φ : Fin n → ℝ) :
    quad (latA n (1/2)) φ = 1/2 * normSq φ ↔ ∀ k l, φ k = φ l := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  rw [half_quad hn]
  have hL := lagrange φ
  constructor
  · intro h k l
    have h0 : n * normSq φ - (∑ l, φ l) ^ 2 = 0 := by
      field_simp at h; linarith
    rw [h0, mul_zero] at hL
    have hall := (Finset.sum_eq_zero_iff_of_nonneg (fun k _ => Finset.sum_nonneg
      fun l _ => sq_nonneg (φ k - φ l))).mp hL k (Finset.mem_univ _)
    have := (Finset.sum_eq_zero_iff_of_nonneg (fun l _ => sq_nonneg (φ k - φ l))).mp hall l
      (Finset.mem_univ _)
    nlinarith [sq_nonneg (φ k - φ l)]
  · intro h
    have : ∑ k, ∑ l, (φ k - φ l) ^ 2 = 0 :=
      Finset.sum_eq_zero fun k _ => Finset.sum_eq_zero fun l _ => by rw [h k l]; ring
    rw [this] at hL
    field_simp; nlinarith

/-! ## Uneven split on the lattice: diagonal plus rank one -/
/-- A diagonal plus a constant: `diag(d) + c·J`. -/
def rk1 {S : Type*} [DecidableEq S] (d : S → ℝ) (c : ℝ) (k l : S) : ℝ := (if k = l then d k else 0) + c

theorem latA_rk1 (hn : 0 < n) (p : ℝ) :
    latA n p = rk1 (fun k => mLine p (mid n k)) (p * (1 - p) / n) := by
  funext k l; rw [latA_eq hn]; rfl

section secular
variable {S : Type*} [Fintype S] [DecidableEq S]

theorem rk1_apply (d : S → ℝ) (c : ℝ) (ψ : S → ℝ) (k : S) :
    ∑ l, rk1 d c k l * ψ l = d k * ψ k + c * ∑ l, ψ l := by
  simp only [rk1, add_mul, Finset.sum_add_distrib, ite_mul, zero_mul, Finset.sum_ite_eq,
    Finset.mem_univ, ↓reduceIte, Finset.mul_sum]

theorem secular_eigen (d : S → ℝ) (c μ : ℝ) (hμ : ∀ k, d k < μ)
    (hsec : c * ∑ l, 1 / (μ - d l) = 1) (k : S) :
    ∑ l, rk1 d c k l * (1 / (μ - d l)) = μ * (1 / (μ - d k)) := by
  rw [rk1_apply, hsec]
  have := (sub_pos.mpr (hμ k)).ne'
  field_simp; ring

omit [DecidableEq S] in
theorem secular_exists [Nonempty S] (d : S → ℝ) {c : ℝ} (hc : 0 < c) :
    ∃ μ, (∀ k, d k + c ≤ μ) ∧ (∃ k, μ ≤ d k + c * Fintype.card S) ∧
      c * ∑ l, 1 / (μ - d l) = 1 := by
  set D := Finset.univ.sup' Finset.univ_nonempty d with hD
  obtain ⟨k0, -, hk0⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty d
  have hk0' : D = d k0 := hk0
  have hdD : ∀ k, d k ≤ D := fun k => Finset.le_sup' d (Finset.mem_univ k)
  set N : ℝ := (Fintype.card S : ℝ) with hN
  have hN1 : (1 : ℝ) ≤ N := by
    rw [hN]; exact_mod_cast Fintype.card_pos
  set f : ℝ → ℝ := fun μ => c * ∑ l, 1 / (μ - d l) with hf
  have hab : D + c ≤ D + c * N := by nlinarith
  have hpos : ∀ μ ∈ Set.Icc (D + c) (D + c * N), ∀ l, c ≤ μ - d l := fun μ hμ l => by
    have := hdD l; linarith [hμ.1]
  have hcont : ContinuousOn f (Set.Icc (D + c) (D + c * N)) := by
    refine continuousOn_const.mul (continuousOn_finsetSum _ fun l _ => ?_)
    refine continuousOn_const.div (continuousOn_id.sub continuousOn_const) fun μ hμ => ?_
    have := hpos μ hμ l; show μ - d l ≠ 0; linarith
  have hfa : 1 ≤ f (D + c) := by
    have h1 : 1 / (D + c - d k0) ≤ ∑ l, 1 / (D + c - d l) :=
      Finset.single_le_sum (f := fun l => 1 / (D + c - d l))
        (fun l _ => by have := hdD l; exact div_nonneg zero_le_one (by linarith)) (Finset.mem_univ k0)
    have h2 : 1 / (D + c - d k0) = 1 / c := by rw [← hk0']; ring_nf
    rw [h2] at h1
    simp only [hf]
    have := mul_le_mul_of_nonneg_left h1 hc.le
    rwa [mul_one_div_cancel hc.ne'] at this
  have hfb : f (D + c * N) ≤ 1 := by
    have h1 : ∀ l, 1 / (D + c * N - d l) ≤ 1 / (c * N) := fun l => by
      have := hdD l
      exact one_div_le_one_div_of_le (by positivity) (by linarith)
    have h2 : ∑ l, 1 / (D + c * N - d l) ≤ N * (1 / (c * N)) := by
      calc ∑ l, 1 / (D + c * N - d l) ≤ ∑ _l : S, 1 / (c * N) := Finset.sum_le_sum fun l _ => h1 l
        _ = N * (1 / (c * N)) := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    simp only [hf]
    have h3 := mul_le_mul_of_nonneg_left h2 hc.le
    have hN0 : (0:ℝ) < N := by linarith
    have : c * (N * (1 / (c * N))) = 1 := by field_simp
    linarith
  obtain ⟨μ, hμI, hμ⟩ := intermediate_value_Icc' hab hcont ⟨hfb, hfa⟩
  refine ⟨μ, fun k => by have := hdD k; linarith [hμI.1], ⟨k0, by rw [← hk0']; exact hμI.2⟩, hμ⟩

end secular

theorem rk1_nonneg {S : Type*} [DecidableEq S] {d : S → ℝ} (hd : ∀ k, 0 ≤ d k) {c : ℝ} (hc : 0 ≤ c)
    (k l : S) : 0 ≤ rk1 d c k l := by
  unfold rk1; split_ifs <;> linarith [hd k]

theorem rk1_symm {S : Type*} [DecidableEq S] (d : S → ℝ) (c : ℝ) (k l : S) :
    rk1 d c k l = rk1 d c l k := by
  unfold rk1; split_ifs with h1 h2 h2 <;> first | (subst h1; rfl) | simp_all

/-- The diagonal-plus-rank-one round trip (`c > 0`, `d ≥ 0`): the secular root is its largest
value, with a positive pattern. -/
theorem rk1_top {S : Type*} [Fintype S] [DecidableEq S] [Nonempty S] {d : S → ℝ}
    (hd : ∀ k, 0 ≤ d k) {c : ℝ} (hc : 0 < c) :
    ∃ μ, (∀ k, d k + c ≤ μ) ∧ (∃ k, μ ≤ d k + c * Fintype.card S) ∧
      c * ∑ l, 1 / (μ - d l) = 1 ∧
      HasEigen (rk1 d c) μ (fun k => 1 / (μ - d k)) ∧ (∀ k, 0 < 1 / (μ - d k)) ∧
      IsRayleighBound (rk1 d c) μ ∧ (∀ μ' u, HasEigen (rk1 d c) μ' u → μ' ≤ μ) := by
  obtain ⟨μ, hlo, hhi, hsec⟩ := secular_exists d hc
  have hlt : ∀ k, d k < μ := fun k => by linarith [hlo k]
  have hψ : ∀ k, 0 < 1 / (μ - d k) := fun k => one_div_pos.mpr (sub_pos.mpr (hlt k))
  have heig := secular_eigen d c μ hlt hsec
  have hR : IsRayleighBound (rk1 d c) μ :=
    rayleighBound_of_pos_eigen _ (rk1_nonneg hd hc.le) (rk1_symm d c) _ hψ μ heig
  refine ⟨μ, hlo, hhi, hsec, ⟨fun h => ?_, heig⟩, hψ, hR, fun μ' u h => eigenvalue_le_of_bound h hR⟩
  obtain ⟨k⟩ := ‹Nonempty S›
  have := hψ k; rw [congrFun h k] at this; simp at this

theorem mLine_nonneg {p ρ : ℝ} (h0 : 0 ≤ ρ) (h1 : ρ ≤ 1) : 0 ≤ mLine p ρ := by
  unfold mLine; have := sq_nonneg p; have := sq_nonneg (1 - p); nlinarith

theorem mid_mem (hn : 0 < n) (k : Fin n) : 0 < mid n k ∧ mid n k < 1 := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hk : (k : ℝ) + 1 ≤ n := by exact_mod_cast k.isLt
  unfold mid
  constructor
  · positivity
  · rw [div_lt_one hn']; linarith

/-- **The lattice switch for an uneven or even split.** For `0 < p < 1` the lattice round trip has
a largest value `μ`, the root of the secular equation, with the positive pattern `1/(μ − m(ρ_k))`. -/
theorem lattice_top (hn : 0 < n) {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    ∃ μ, (∀ k, mLine p (mid n k) + p * (1 - p) / n ≤ μ) ∧
      (∃ k, μ ≤ mLine p (mid n k) + p * (1 - p)) ∧
      p * (1 - p) / n * ∑ l, 1 / (μ - mLine p (mid n l)) = 1 ∧
      HasEigen (latA n p) μ (fun k => 1 / (μ - mLine p (mid n k))) ∧
      (∀ k, 0 < 1 / (μ - mLine p (mid n k))) ∧
      IsRayleighBound (latA n p) μ ∧ (∀ μ' u, HasEigen (latA n p) μ' u → μ' ≤ μ) := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hc : 0 < p * (1 - p) / n := by have : 0 < 1 - p := by linarith
                                      positivity
  have hd : ∀ k : Fin n, 0 ≤ mLine p (mid n k) := fun k =>
    mLine_nonneg (mid_mem hn k).1.le (mid_mem hn k).2.le
  obtain ⟨μ, h1, ⟨k, h2⟩, h3, h4, h5, h6, h7⟩ := rk1_top hd hc
  rw [latA_rk1 hn]
  refine ⟨μ, h1, ⟨k, ?_⟩, h3, h4, h5, h6, h7⟩
  rw [Fintype.card_fin] at h2
  have : p * (1 - p) / n * n = p * (1 - p) := by field_simp
  linarith

/-! ## The first pattern to light -/
theorem mLine_sub (p ρ ρ' : ℝ) : mLine p ρ' - mLine p ρ = (2 * p - 1) * (ρ' - ρ) := by
  unfold mLine; ring

theorem pattern_lt {p μ ρ ρ' : ℝ} (hp : 1/2 < p) (hρ : ρ < ρ') (hμ : mLine p ρ' < μ) :
    1 / (μ - mLine p ρ) < 1 / (μ - mLine p ρ') := by
  have h := mLine_sub p ρ ρ'
  have : 0 < (2 * p - 1) * (ρ' - ρ) := mul_pos (by linarith) (by linarith)
  exact one_div_lt_one_div_of_lt (by linarith) (by linarith)

theorem pattern_gt {p μ ρ ρ' : ℝ} (hp : p < 1/2) (hρ : ρ < ρ') (hμ : mLine p ρ < μ) :
    1 / (μ - mLine p ρ') < 1 / (μ - mLine p ρ) := by
  have h := mLine_sub p ρ ρ'
  have : (2 * p - 1) * (ρ' - ρ) < 0 := mul_neg_of_neg_of_pos (by linarith) (by linarith)
  exact one_div_lt_one_div_of_lt (by linarith) (by linarith)

theorem pattern_half (μ ρ ρ' : ℝ) : 1 / (μ - mLine (1/2) ρ) = 1 / (μ - mLine (1/2) ρ') := by
  rw [mLine_half, mLine_half]

theorem mLine_zero (p : ℝ) : mLine p 0 = (1 - p) ^ 2 := by unfold mLine; ring
theorem mLine_one (p : ℝ) : mLine p 1 = p ^ 2 := by unfold mLine; ring

theorem pattern_ratio {p μ : ℝ} (h0 : (1 - p) ^ 2 < μ) (h1 : p ^ 2 < μ) :
    (1 / (μ - mLine p 1)) / (1 / (μ - mLine p 0)) = (μ - (1 - p) ^ 2) / (μ - p ^ 2) := by
  rw [mLine_zero, mLine_one]
  have := (sub_pos.mpr h0).ne'; have := (sub_pos.mpr h1).ne'
  field_simp

theorem mid_strictMono (hn : 0 < n) : StrictMono (mid n) := by
  intro k l hkl
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  unfold mid
  have : (k : ℝ) < l := by exact_mod_cast hkl
  exact div_lt_div_of_pos_right (by linarith) hn'

theorem lattice_arrival (hn : 0 < n) (p : ℝ) (k : Fin n) :
    (1 / n) * ∑ z, tri z * castK p z k = ObeliskV1.ArrivalProfile.sharpDensity p (mid n k) := by
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  rw [Fintype.sum_prod_type]
  simp only [castK, mul_add, Finset.sum_add_distrib, mul_ite, mul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, ↓reduceIte, Finset.sum_ite_irrel, Finset.sum_const_zero]
  rw [← Finset.sum_mul, ← Finset.sum_mul, row_sum, col_sum]
  unfold ObeliskV1.ArrivalProfile.sharpDensity mid
  field_simp; ring

theorem lattice_ones (hn : 0 < n) (p : ℝ) (k : Fin n) :
    ∑ l, latA n p k l = ObeliskV1.ArrivalProfile.sharpDensity p (mid n k) := by
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have h := latA_apply hn p (fun _ => 1) k
  simp only [mul_one, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h
  rw [h]; unfold ObeliskV1.ArrivalProfile.sharpDensity mLine; field_simp; ring

theorem lattice_pattern_strictMono (hn : 0 < n) {p μ : ℝ} (hp : 1/2 < p)
    (hμ : ∀ k, mLine p (mid n k) < μ) :
    StrictMono (fun k : Fin n => 1 / (μ - mLine p (mid n k))) :=
  fun _ l h => pattern_lt hp (mid_strictMono hn h) (hμ l)

theorem lattice_pattern_strictAnti (hn : 0 < n) {p μ : ℝ} (hp : p < 1/2)
    (hμ : ∀ k, mLine p (mid n k) < μ) :
    StrictAnti (fun k : Fin n => 1 / (μ - mLine p (mid n k))) :=
  fun k _ h => pattern_gt hp (mid_strictMono hn h) (hμ k)

/-- A quadratic-form bound for the diagonal-plus-rank-one round trip at any `μ` above the diagonal
whose secular sum is at most one. -/
theorem rk1_bound_of_secular_le {S : Type*} [Fintype S] [DecidableEq S] {d : S → ℝ} {c μ : ℝ}
    (hc : 0 ≤ c) (hμ : ∀ k, d k < μ) (hsec : c * ∑ l, 1 / (μ - d l) ≤ 1) :
    IsRayleighBound (rk1 d c) μ := by
  intro φ
  set T := ∑ l, φ l with hT
  set t := c * T with ht
  have hq : quad (rk1 d c) φ = ∑ k, d k * φ k ^ 2 + c * T ^ 2 := by
    unfold quad
    have : ∀ k, ∑ l, φ k * rk1 d c k l * φ l = φ k * (d k * φ k + c * T) := by
      intro k; rw [← rk1_apply, Finset.mul_sum]; exact Finset.sum_congr rfl fun l _ => by ring
    rw [Finset.sum_congr rfl fun k _ => this k]
    rw [Finset.sum_congr rfl fun k _ => (show φ k * (d k * φ k + c * T) =
      d k * φ k ^ 2 + (c * T) * φ k by ring), Finset.sum_add_distrib, ← Finset.mul_sum]
    ring
  have hpt : ∀ k, 2 * t * φ k ≤ (μ - d k) * φ k ^ 2 + t ^ 2 * (1 / (μ - d k)) := by
    intro k
    have hu := sub_pos.mpr (hμ k)
    have key : (μ - d k) * φ k ^ 2 + t ^ 2 * (1 / (μ - d k)) - 2 * t * φ k =
        ((μ - d k) * φ k - t) ^ 2 / (μ - d k) := by field_simp; ring
    have : 0 ≤ ((μ - d k) * φ k - t) ^ 2 / (μ - d k) := div_nonneg (sq_nonneg _) hu.le
    linarith
  have hsum := Finset.sum_le_sum fun k (_ : k ∈ Finset.univ) => hpt k
  rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum] at hsum
  have hJ : t ^ 2 * ∑ l, 1 / (μ - d l) ≤ c * T ^ 2 := by
    have : t ^ 2 * ∑ l, 1 / (μ - d l) = c * T ^ 2 * (c * ∑ l, 1 / (μ - d l)) := by rw [ht]; ring
    rw [this]
    exact mul_le_of_le_one_right (mul_nonneg hc (sq_nonneg _)) hsec
  have hU : ∑ k, (μ - d k) * φ k ^ 2 = μ * normSq φ - ∑ k, d k * φ k ^ 2 := by
    unfold normSq; rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun k _ => by ring
  rw [hq]
  have : 2 * t * T = 2 * (c * T ^ 2) := by rw [ht]; ring
  linarith

/-! ## Through C-044: the lattice loop -/
section loop
variable {X S : Type*} [Fintype X] [Fintype S]

/-- ADDED candidate encoding, adopts nothing. The round trip between places when places carry
area weights `a`: C-044's overlap round trip `loopM K w σ` with a constant patch weight `w0` and
share `σ`, then weighted by the sending place's area. -/
def placeT (K : X → S → ℝ) (a : X → ℝ) (w0 σ : ℝ) (x y : X) : ℝ :=
  loopM K (fun _ => w0) (fun _ => σ) x y * a y

theorem push_eig (K : X → S → ℝ) (a : X → ℝ) (w0 μ : ℝ) (ψ : S → ℝ)
    (heig : ∀ k, ∑ l, (w0 * ∑ x, a x * K x k * K x l) * ψ l = μ * ψ k) (s : S) :
    w0 * ∑ x, a x * K x s * (∑ l, K x l * ψ l) = μ * ψ s := by
  rw [← heig s]
  simp only [Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun l _ => by ring

theorem weighted_switch_iff [Nonempty X] {g : ℝ → ℝ} {γ : ℝ} (hg : Response g γ)
    (K : X → S → ℝ) (hK : ∀ x s, 0 ≤ K x s) (a : X → ℝ) (ha : ∀ x, 0 < a x)
    {w0 σ : ℝ} (hw0 : 0 ≤ w0) (hσ : 0 ≤ σ) (ψ : S → ℝ) (hKψ : ∀ x, 0 < ∑ s, K x s * ψ s) (μ : ℝ)
    (heig : ∀ k, ∑ l, (w0 * ∑ x, a x * K x k * K x l) * ψ l = μ * ψ k) :
    (∃ e : X → ℝ, (∀ x, 0 ≤ e x) ∧ e ≠ 0 ∧ loopMap (placeT K a w0 σ) 0 g e = e) ↔
      1 < γ * (σ * μ) := by
  set v : X → ℝ := fun x => ∑ s, K x s * ψ s with hv
  have hp := push_eig K a w0 μ ψ heig
  have hT : ∀ x y, 0 ≤ placeT K a w0 σ x y := fun x y =>
    mul_nonneg (loopM_nonneg K hK _ _ (fun _ => hw0) (fun _ => hσ) x y) (ha y).le
  have hright : ∀ x, σ * μ * v x ≤ ∑ y, placeT K a w0 σ x y * v y := by
    intro x
    apply le_of_eq
    have : ∑ y, placeT K a w0 σ x y * v y = ∑ s, K x s * σ * (w0 * ∑ y, a y * K y s * v y) := by
      simp only [placeT, loopM, Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun y _ => by ring
    rw [this]
    simp only [hv] at hp ⊢
    simp_rw [hp, Finset.mul_sum]
    exact Finset.sum_congr rfl fun s _ => by ring
  have hleft : ∀ y, ∑ x, a x * v x * placeT K a w0 σ x y ≤ σ * μ * (a y * v y) := by
    intro y
    apply le_of_eq
    have : ∑ x, a x * v x * placeT K a w0 σ x y =
        a y * ∑ s, K y s * σ * (w0 * ∑ x, a x * K x s * v x) := by
      simp only [placeT, loopM, Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun x _ => by ring
    rw [this]
    simp only [hv] at hp ⊢
    simp_rw [hp, Finset.mul_sum]
    exact Finset.sum_congr rfl fun s _ => by ring
  have hv0 : v ≠ 0 := by
    intro h; obtain ⟨x⟩ := ‹Nonempty X›
    have := hKψ x; rw [show (∑ s, K x s * ψ s) = v x from rfl, h] at this; simp at this
  exact switch_on_iff _ hT hg (fun x => a x * v x) (fun x => mul_pos (ha x) (hKψ x)) v
    (fun x => (hKψ x).le) hv0 (σ * μ) hleft hright

end loop

/-- The places of the lattice that lie in the triangle (across cell at or below down cell). -/
abbrev Place (n : ℕ) := {z : Fin n × Fin n // z.2 ≤ z.1}

/-- ADDED candidate encoding, adopts nothing. Sharp casting from a lattice place. -/
def coneK (p : ℝ) (z : Place n) (k : Fin n) : ℝ := castK p z.1 k
/-- ADDED candidate encoding, adopts nothing. The area weight of a lattice place. -/
def coneA (z : Place n) : ℝ := tri z.1

theorem coneA_pos (z : Place n) : 0 < coneA z := by
  unfold coneA tri
  rcases z.2.lt_or_eq with h | h
  · simp [h]
  · simp [h]

theorem sum_place (F : Fin n × Fin n → ℝ) (hF : ∀ z, ¬ z.2 ≤ z.1 → F z = 0) :
    ∑ z : Place n, F z.1 = ∑ z, F z := by
  rw [← Finset.sum_subtype (Finset.univ.filter (fun z : Fin n × Fin n => z.2 ≤ z.1))
    (by intro z; simp) F, Finset.sum_filter]
  exact Finset.sum_congr rfl fun z _ => by split_ifs with h; rfl; exact (hF z h).symm

theorem cone_gram (p : ℝ) (k l : Fin n) :
    ∑ z : Place n, coneA z * coneK p z k * coneK p z l = ∑ z, tri z * castK p z k * castK p z l :=
  sum_place (fun z => tri z * castK p z k * castK p z l) fun z h => by
    unfold tri
    simp [show ¬ z.2 < z.1 from fun h' => h h'.le, show ¬ z.2 = z.1 from fun h' => h h'.le]

theorem castK_apply (p : ℝ) (z : Fin n × Fin n) (ψ : Fin n → ℝ) :
    ∑ k, castK p z k * ψ k = p * ψ z.1 + (1 - p) * ψ z.2 := by
  simp only [castK, add_mul, Finset.sum_add_distrib, ite_mul, zero_mul, Finset.sum_ite_eq,
    Finset.mem_univ, ↓reduceIte]

/-- **The cone's switch on the lattice (C-044 instance).** -/
theorem cone_switch_iff (hn : 0 < n) {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) {σ : ℝ} (hσ : 0 ≤ σ)
    {g : ℝ → ℝ} {γ : ℝ} (hg : Response g γ) :
    ∃ μ, (∀ μ' u, HasEigen (latA n p) μ' u → μ' ≤ μ) ∧ IsRayleighBound (latA n p) μ ∧
      HasEigen (latA n p) μ (fun k => 1 / (μ - mLine p (mid n k))) ∧
      ((∃ e : Place n → ℝ, (∀ x, 0 ≤ e x) ∧ e ≠ 0 ∧
        loopMap (placeT (coneK p) coneA (1 / n) σ) 0 g e = e) ↔ 1 < γ * (σ * μ)) := by
  obtain ⟨μ, -, -, -, heig, hψ, hR, htop⟩ := lattice_top hn hp0 hp1
  refine ⟨μ, htop, hR, heig, ?_⟩
  have : Nonempty (Place n) := ⟨⟨(⟨0, hn⟩, ⟨0, hn⟩), le_rfl⟩⟩
  refine weighted_switch_iff hg (coneK p) (fun z k => by unfold coneK; exact castK_nonneg hp0.le hp1.le z.1 k) coneA
    coneA_pos (by positivity) hσ (fun k => 1 / (μ - mLine p (mid n k))) (fun z => ?_) μ (fun k => ?_)
  · unfold coneK; rw [castK_apply]
    have := hψ z.1.1; have := hψ z.1.2
    nlinarith
  · rw [← heig.2 k]
    exact Finset.sum_congr rfl fun l _ => by rw [cone_gram]; rfl

/-- **At an even split the cone switches on exactly when gain times share passes 2.** -/
theorem cone_switch_half (hn : 0 < n) {σ : ℝ} (hσ : 0 ≤ σ) {g : ℝ → ℝ} {γ : ℝ}
    (hg : Response g γ) :
    (∃ e : Place n → ℝ, (∀ x, 0 ≤ e x) ∧ e ≠ 0 ∧
        loopMap (placeT (coneK (1/2)) coneA (1 / n) σ) 0 g e = e) ↔ 2 < γ * σ := by
  have : Nonempty (Place n) := ⟨⟨(⟨0, hn⟩, ⟨0, hn⟩), le_rfl⟩⟩
  rw [weighted_switch_iff hg (coneK (1/2)) (fun z k => castK_nonneg (by norm_num) (by norm_num) z.1 k)
    coneA coneA_pos (by positivity) hσ (fun _ => 1) (fun z => ?_) (1/2) (fun k => ?_)]
  · constructor <;> intro h <;> linarith
  · unfold coneK; rw [castK_apply]; norm_num
  · rw [← (half_const hn).2 k]
    exact Finset.sum_congr rfl fun l _ => by rw [cone_gram]; rfl

end Lattice

section Continuum
open Set MeasureTheory intervalIntegral Filter Topology Real


/-- ADDED candidate encoding, adopts nothing. What a place at `(r, h)` receives back from a
surface pattern `φ` under sharp casting: `p·φ(r) + (1 − p)·φ(1 − h)`. -/
def backK (p : ℝ) (φ : ℝ → ℝ) (q : ℝ × ℝ) : ℝ := p * φ q.1 + (1 - p) * φ (1 - q.2)

/-- ADDED candidate encoding, adopts nothing. The continuum round trip seen from the surface, unit
share sent back, places uniform in area: at `ρ`, the down share of what returns to the places whose
down point is `ρ` (radius `ρ`, heights `1 − ρ` to `1`; `ArrivalProfile.down_section`) plus the
across share of what returns to the places whose across point is `ρ` (height `1 − ρ`, radii `ρ`
to `1`; `ArrivalProfile.across_section`). -/
def contM (p : ℝ) (φ : ℝ → ℝ) (ρ : ℝ) : ℝ :=
  p * (∫ h in (1 - ρ)..1, backK p φ (ρ, h)) + (1 - p) * ∫ r in ρ..1, backK p φ (r, 1 - ρ)

theorem ii_of {φ : ℝ → ℝ} (hφ : ContinuousOn φ (Icc 0 1)) {a b : ℝ} (ha : a ∈ Icc (0:ℝ) 1)
    (hb : b ∈ Icc (0:ℝ) 1) : IntervalIntegrable φ volume a b :=
  (hφ.mono (uIcc_subset_Icc ha hb)).intervalIntegrable

theorem contM_form (p : ℝ) {φ : ℝ → ℝ} (hφ : ContinuousOn φ (Icc 0 1)) {ρ : ℝ}
    (hρ : ρ ∈ Icc (0:ℝ) 1) :
    contM p φ ρ = mLine p ρ * φ ρ + p * (1 - p) * ∫ x in (0:ℝ)..1, φ x := by
  have h0 : (0:ℝ) ∈ Icc (0:ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h1 : (1:ℝ) ∈ Icc (0:ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have e1 : ∫ h in (1 - ρ)..1, backK p φ (ρ, h) = p * φ ρ * ρ + (1 - p) * ∫ x in (0:ℝ)..ρ, φ x := by
    simp only [backK]
    rw [intervalIntegral.integral_add intervalIntegrable_const, intervalIntegral.integral_const,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_comp_sub_left
        (fun x => φ x) 1]
    · simp; ring
    · refine ContinuousOn.intervalIntegrable (continuousOn_const.mul (hφ.comp
        (continuousOn_const.sub continuousOn_id) fun h hh => ?_))
      rw [uIcc_of_le (by linarith [hρ.1])] at hh
      exact ⟨by simp; linarith [hh.2], by simp; linarith [hh.1, hρ.2]⟩
  have e2 : ∫ r in ρ..1, backK p φ (r, 1 - ρ) = p * (∫ x in ρ..1, φ x) + (1 - p) * φ ρ * (1 - ρ) := by
    simp only [backK, sub_sub_cancel]
    rw [intervalIntegral.integral_add ((ii_of hφ hρ h1).const_mul p) intervalIntegrable_const,
      intervalIntegral.integral_const, intervalIntegral.integral_const_mul]
    simp; ring
  unfold contM
  rw [e1, e2, ← intervalIntegral.integral_add_adjacent_intervals (ii_of hφ h0 hρ) (ii_of hφ hρ h1)]
  unfold mLine; ring

theorem sharpDensity_eq (p ρ : ℝ) :
    ObeliskV1.ArrivalProfile.sharpDensity p ρ = mLine p ρ + p * (1 - p) := by
  unfold ObeliskV1.ArrivalProfile.sharpDensity mLine; ring

theorem contM_one (p : ℝ) {ρ : ℝ} (hρ : ρ ∈ Icc (0:ℝ) 1) :
    contM p (fun _ => 1) ρ = ObeliskV1.ArrivalProfile.sharpDensity p ρ := by
  rw [contM_form p continuousOn_const hρ, sharpDensity_eq]; simp

theorem mLine_lt {p μ ρ : ℝ} (hρ : ρ ∈ Icc (0:ℝ) 1) (ha : (1 - p) ^ 2 < μ) (hb : p ^ 2 < μ) :
    mLine p ρ < μ := by
  have h1 : 0 < (μ - p ^ 2) * ρ + (μ - (1 - p) ^ 2) * (1 - ρ) := by
    rcases le_total (μ - p ^ 2) (μ - (1 - p) ^ 2) with h | h
    · nlinarith [mul_le_mul_of_nonneg_right h (sub_nonneg.mpr hρ.2)]
    · nlinarith [mul_le_mul_of_nonneg_right h hρ.1]
  unfold mLine; linarith

theorem contM_eigen {p μ : ℝ} (ha : (1 - p) ^ 2 < μ) (hb : p ^ 2 < μ)
    (hsec : p * (1 - p) * ∫ x in (0:ℝ)..1, 1 / (μ - mLine p x) = 1) {ρ : ℝ}
    (hρ : ρ ∈ Icc (0:ℝ) 1) :
    contM p (fun x => 1 / (μ - mLine p x)) ρ = μ * (1 / (μ - mLine p ρ)) := by
  have hc : ContinuousOn (fun x => 1 / (μ - mLine p x)) (Icc 0 1) := by
    refine continuousOn_const.div (continuousOn_const.sub
      (show ContinuousOn (fun x => mLine p x) (Icc 0 1) by unfold mLine; fun_prop)) fun x hx => ?_
    exact (sub_pos.mpr (mLine_lt hx ha hb)).ne'
  rw [contM_form p hc hρ, hsec]
  have := (sub_pos.mpr (mLine_lt hρ ha hb)).ne'
  field_simp; ring

theorem contM_half_zero {φ : ℝ → ℝ} (hφ : ContinuousOn φ (Icc 0 1)) (h0 : ∫ x in (0:ℝ)..1, φ x = 0)
    {ρ : ℝ} (hρ : ρ ∈ Icc (0:ℝ) 1) : contM (1/2) φ ρ = 1/4 * φ ρ := by
  rw [contM_form _ hφ hρ, h0]; unfold mLine; ring

theorem contM_half_const {ρ : ℝ} (hρ : ρ ∈ Icc (0:ℝ) 1) : contM (1/2) (fun _ => 1) ρ = 1/2 := by
  rw [contM_form _ continuousOn_const hρ]; unfold mLine; simp; ring

/-- Continuum quadratic-form bound. -/
theorem contM_rayleigh {p μ : ℝ} (ha : (1 - p) ^ 2 < μ) (hb : p ^ 2 < μ)
    (hsec : p * (1 - p) * ∫ x in (0:ℝ)..1, 1 / (μ - mLine p x) = 1) {φ : ℝ → ℝ}
    (hφ : ContinuousOn φ (Icc 0 1)) :
    ∫ x in (0:ℝ)..1, φ x * contM p φ x ≤ μ * ∫ x in (0:ℝ)..1, φ x ^ 2 := by
  set c := p * (1 - p) with hcdef
  set I1 := ∫ x in (0:ℝ)..1, φ x with hI1
  set t := c * I1 with ht
  have hu : ∀ x ∈ Icc (0:ℝ) 1, 0 < μ - mLine p x := fun x hx => sub_pos.mpr (mLine_lt hx ha hb)
  have hmc : Continuous (mLine p) := by unfold mLine; fun_prop
  have hic : ContinuousOn (fun x => 1 / (μ - mLine p x)) (Icc 0 1) :=
    continuousOn_const.div (continuousOn_const.sub hmc.continuousOn) fun x hx => (hu x hx).ne'
  have hii : ∀ {f : ℝ → ℝ}, ContinuousOn f (Icc 0 1) → IntervalIntegrable f volume 0 1 := by
    intro f hf; exact hf.intervalIntegrable_of_Icc zero_le_one
  have h01 : uIcc (0:ℝ) 1 = Icc 0 1 := uIcc_of_le zero_le_one
  -- the left side
  have hL : ∫ x in (0:ℝ)..1, φ x * contM p φ x =
      ∫ x in (0:ℝ)..1, (mLine p x * φ x ^ 2 + t * φ x) := by
    refine intervalIntegral.integral_congr fun x hx => ?_
    rw [h01] at hx
    rw [contM_form p hφ hx]; ring
  -- pointwise: 2 t φ ≤ u φ² + t²/u
  have hpt : ∀ x ∈ Icc (0:ℝ) 1, 2 * t * φ x ≤
      (μ - mLine p x) * φ x ^ 2 + t ^ 2 * (1 / (μ - mLine p x)) := by
    intro x hx
    have hux := hu x hx
    have key : (μ - mLine p x) * φ x ^ 2 + t ^ 2 * (1 / (μ - mLine p x)) - 2 * t * φ x =
        ((μ - mLine p x) * φ x - t) ^ 2 / (μ - mLine p x) := by field_simp; ring
    have : 0 ≤ ((μ - mLine p x) * φ x - t) ^ 2 / (μ - mLine p x) := div_nonneg (sq_nonneg _) hux.le
    linarith
  have hφ2 : ContinuousOn (fun x => φ x ^ 2) (Icc 0 1) := hφ.pow 2
  have hM : ContinuousOn (fun x => mLine p x * φ x ^ 2) (Icc 0 1) := hmc.continuousOn.mul hφ2
  have hA : ContinuousOn (fun x => (μ - mLine p x) * φ x ^ 2) (Icc 0 1) :=
    (continuousOn_const.sub hmc.continuousOn).mul hφ2
  have hB : ContinuousOn (fun x => t ^ 2 * (1 / (μ - mLine p x))) (Icc 0 1) :=
    continuousOn_const.mul hic
  have hmono := intervalIntegral.integral_mono_on zero_le_one
    ((hii hφ).const_mul (2 * t)) ((hii hA).add (hii hB)) hpt
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add (hii hA) (hii hB),
    intervalIntegral.integral_const_mul] at hmono
  -- hmono : 2 t I1 ≤ ∫ u φ² + t² J, and c J = 1
  have hJ : t ^ 2 * ∫ x in (0:ℝ)..1, 1 / (μ - mLine p x) = c * I1 ^ 2 := by
    have : t ^ 2 * ∫ x in (0:ℝ)..1, 1 / (μ - mLine p x) =
        c * I1 ^ 2 * (c * ∫ x in (0:ℝ)..1, 1 / (μ - mLine p x)) := by rw [ht]; ring
    rw [this, hsec, mul_one]
  rw [hJ] at hmono
  have hU : ∫ x in (0:ℝ)..1, (μ - mLine p x) * φ x ^ 2 =
      μ * (∫ x in (0:ℝ)..1, φ x ^ 2) - ∫ x in (0:ℝ)..1, mLine p x * φ x ^ 2 := by
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_sub
      ((hii hφ2).const_mul μ) (hii hM)]
    exact intervalIntegral.integral_congr fun x _ => by ring
  rw [hL, intervalIntegral.integral_add (hii hM) ((hii hφ).const_mul t),
    intervalIntegral.integral_const_mul]
  rw [hU] at hmono
  have : t * I1 = c * I1 ^ 2 := by rw [ht]; ring
  nlinarith

/-! ## The continuum largest value for an uneven split -/
/-- The exponent `(b − a)/c` of the continuum secular equation. -/
def tExp (p : ℝ) : ℝ := (p ^ 2 - (1 - p) ^ 2) / (p * (1 - p))
/-- The continuum largest value for an uneven split, `μ = (bE − a)/(E − 1)`. -/
def muC (p : ℝ) : ℝ := (p ^ 2 * exp (tExp p) - (1 - p) ^ 2) / (exp (tExp p) - 1)

theorem tExp_ne {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (hp : p ≠ 1/2) : tExp p ≠ 0 := by
  unfold tExp
  have : 0 < 1 - p := by linarith
  refine div_ne_zero (fun h => hp ?_) (by positivity)
  nlinarith

theorem exp_tExp_ne {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (hp : p ≠ 1/2) : exp (tExp p) - 1 ≠ 0 := by
  intro h
  have : exp (tExp p) = 1 := by linarith
  exact tExp_ne hp0 hp1 hp (Real.exp_eq_one_iff _ |>.mp this)

theorem muC_sub_b {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (hp : p ≠ 1/2) :
    muC p - p ^ 2 = (p ^ 2 - (1 - p) ^ 2) / (exp (tExp p) - 1) := by
  have := exp_tExp_ne hp0 hp1 hp
  unfold muC; field_simp; ring

theorem muC_sub_a {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (hp : p ≠ 1/2) :
    muC p - (1 - p) ^ 2 = exp (tExp p) * (p ^ 2 - (1 - p) ^ 2) / (exp (tExp p) - 1) := by
  have := exp_tExp_ne hp0 hp1 hp
  unfold muC; field_simp; ring

/-- The sign of `p² − (1 − p)²` is the sign of `exp(t) − 1`. -/
theorem sign_match {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (hp : p ≠ 1/2) :
    0 < (p ^ 2 - (1 - p) ^ 2) / (exp (tExp p) - 1) := by
  have hc : 0 < p * (1 - p) := by have : 0 < 1 - p := by linarith
                                  positivity
  rcases lt_or_gt_of_ne hp with h | h
  · have hn : p ^ 2 - (1 - p) ^ 2 < 0 := by nlinarith
    have ht : tExp p < 0 := div_neg_of_neg_of_pos hn hc
    have : exp (tExp p) < 1 := Real.exp_lt_one_iff.mpr ht
    exact div_pos_of_neg_of_neg hn (by linarith)
  · have hn : 0 < p ^ 2 - (1 - p) ^ 2 := by nlinarith
    have ht : 0 < tExp p := div_pos hn hc
    have : 1 < exp (tExp p) := Real.one_lt_exp_iff.mpr ht
    exact div_pos hn (by linarith)

theorem muC_gt {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (hp : p ≠ 1/2) :
    (1 - p) ^ 2 < muC p ∧ p ^ 2 < muC p := by
  have hs := sign_match hp0 hp1 hp
  constructor
  · have h := muC_sub_a hp0 hp1 hp
    rw [mul_div_assoc] at h
    have := mul_pos (exp_pos (tExp p)) hs
    linarith
  · have := muC_sub_b hp0 hp1 hp; linarith

theorem muC_ratio {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (hp : p ≠ 1/2) :
    (muC p - (1 - p) ^ 2) / (muC p - p ^ 2) = exp (tExp p) := by
  rw [muC_sub_a hp0 hp1 hp, muC_sub_b hp0 hp1 hp, mul_div_assoc]
  exact mul_div_cancel_right₀ _ (sign_match hp0 hp1 hp).ne'

/-- **The secular equation of the continuum round trip.** -/
theorem muC_secular {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (hp : p ≠ 1/2) :
    p * (1 - p) * ∫ x in (0:ℝ)..1, 1 / (muC p - mLine p x) = 1 := by
  obtain ⟨ha, hb⟩ := muC_gt hp0 hp1 hp
  set μ := muC p
  set a := (1 - p) ^ 2
  set b := p ^ 2
  have hab : a - b ≠ 0 := by
    intro h; apply tExp_ne hp0 hp1 hp; unfold tExp
    rw [show p ^ 2 - (1 - p) ^ 2 = 0 by linarith]; simp
  have e : ∀ x, 1 / (μ - mLine p x) = (fun y => 1 / y) ((a - b) * x + (μ - a)) := by
    intro x; unfold mLine; simp only [a, b]; ring_nf
  simp_rw [e]
  rw [intervalIntegral.integral_comp_mul_add (fun y => 1 / y) hab, mul_zero, zero_add, mul_one,
    show a - b + (μ - a) = μ - b by ring,
    integral_one_div_of_pos (sub_pos.mpr ha) (sub_pos.mpr hb)]
  have hr := muC_ratio hp0 hp1 hp
  have hlog : Real.log ((μ - b) / (μ - a)) = - tExp p := by
    rw [show (μ - b) / (μ - a) = ((μ - a) / (μ - b))⁻¹ by
      rw [inv_div], Real.log_inv, hr, Real.log_exp]
  rw [smul_eq_mul, hlog]
  have hc : p * (1 - p) ≠ 0 := by have : 0 < 1 - p := by linarith
                                  positivity
  have : -tExp p = (a - b) / (p * (1 - p)) := by unfold tExp; ring
  rw [this, mul_div_assoc', inv_mul_cancel₀ hab, mul_one_div_cancel hc]

/-- The largest value tends to `1/2` as the split becomes even. -/
theorem muC_tendsto : Tendsto muC (𝓝[≠] (1/2)) (𝓝 (1/2)) := by
  -- G t = t / (exp t - 1) → 1
  have hG : Tendsto (fun t : ℝ => (t⁻¹ * (exp t - 1))⁻¹) (𝓝[≠] 0) (𝓝 1) := by
    have h := (Real.hasDerivAt_exp 0).tendsto_slope_zero
    simp only [zero_add, Real.exp_zero, smul_eq_mul] at h
    simpa using h.inv₀ one_ne_zero
  have hcont : ContinuousAt tExp (1/2) := by
    unfold tExp
    fun_prop (disch := norm_num)
  have h0 : tExp (1/2) = 0 := by unfold tExp; norm_num
  have hT : Tendsto tExp (𝓝[≠] (1/2)) (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · rw [← h0]; exact hcont.tendsto.mono_left nhdsWithin_le_nhds
    · have hI : Ioo (0:ℝ) 1 ∈ 𝓝 (1/2 : ℝ) := Ioo_mem_nhds (by norm_num) (by norm_num)
      filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds hI] with p hp hI'
      exact tExp_ne hI'.1 hI'.2 hp
  have hform : ∀ᶠ p in 𝓝[≠] (1/2 : ℝ),
      muC p = p ^ 2 + p * (1 - p) * ((tExp p)⁻¹ * (exp (tExp p) - 1))⁻¹ := by
    have hI : Ioo (0:ℝ) 1 ∈ 𝓝 (1/2 : ℝ) := Ioo_mem_nhds (by norm_num) (by norm_num)
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds hI] with p hp hI'
    have h1 := muC_sub_b hI'.1 hI'.2 hp
    have hc : p * (1 - p) ≠ 0 := by have := hI'.1; have : 0 < 1 - p := by linarith [hI'.2]
                                    positivity
    have ht := tExp_ne hI'.1 hI'.2 hp
    have he := exp_tExp_ne hI'.1 hI'.2 hp
    rw [mul_inv, inv_inv]
    have : p ^ 2 - (1 - p) ^ 2 = p * (1 - p) * tExp p := by
      unfold tExp; rw [mul_div_assoc', mul_div_cancel_left₀ _ hc]
    rw [this] at h1
    rw [show muC p = p ^ 2 + p * (1 - p) * tExp p / (exp (tExp p) - 1) by linarith]
    field_simp
  have hlim : Tendsto (fun p : ℝ => p ^ 2 + p * (1 - p) * ((tExp p)⁻¹ * (exp (tExp p) - 1))⁻¹)
      (𝓝[≠] (1/2)) (𝓝 ((1/2) ^ 2 + 1/2 * (1 - 1/2) * 1)) := by
    have hp : Tendsto (fun p : ℝ => p) (𝓝[≠] (1/2)) (𝓝 (1/2)) := tendsto_nhdsWithin_of_tendsto_nhds
      tendsto_id
    exact (hp.pow 2).add ((hp.mul (tendsto_const_nhds.sub hp)).mul (hG.comp hT))
  rw [show ((1:ℝ)/2) ^ 2 + 1/2 * (1 - 1/2) * 1 = 1/2 by norm_num] at hlim
  exact hlim.congr' (hform.mono fun p hp => hp.symm)

theorem contM_half_rayleigh {φ : ℝ → ℝ} (hφ : ContinuousOn φ (Icc 0 1)) :
    ∫ x in (0:ℝ)..1, φ x * contM (1/2) φ x ≤ 1/2 * ∫ x in (0:ℝ)..1, φ x ^ 2 := by
  refine contM_rayleigh (by norm_num) (by norm_num) ?_ hφ
  simp only [mLine_half]; norm_num

/-! ## Round the axis -/

/-- ADDED candidate encoding, adopts nothing. The round trip round the axis, per unit angle: places
uniform in volume (a place at radius `r` weighs `r`), what returns read per unit area of surface
(`ArrivalProfile.ringArea`). -/
def contM3 (p : ℝ) (φ : ℝ → ℝ) (ρ : ℝ) : ℝ :=
  (p * (∫ h in (1 - ρ)..1, ρ * backK p φ (ρ, h)) + (1 - p) * ∫ r in ρ..1, r * backK p φ (r, 1 - ρ)) /
    ObeliskV1.ArrivalProfile.ringArea ρ

theorem contM3_form (p : ℝ) {φ : ℝ → ℝ} (hφ : ContinuousOn φ (Icc 0 1)) {ρ : ℝ}
    (hρ : ρ ∈ Icc (0:ℝ) 1) :
    contM3 p φ ρ = ((p ^ 2 * ρ ^ 2 + (1 - p) ^ 2 * ((1 - ρ ^ 2) / 2)) * φ ρ +
      p * (1 - p) * (ρ * (∫ x in (0:ℝ)..ρ, φ x) + ∫ x in ρ..1, x * φ x)) /
        ObeliskV1.ArrivalProfile.ringArea ρ := by
  have h0 : (0:ℝ) ∈ Icc (0:ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h1 : (1:ℝ) ∈ Icc (0:ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have e1 : ∫ h in (1 - ρ)..1, ρ * backK p φ (ρ, h) =
      ρ * (p * φ ρ * ρ + (1 - p) * ∫ x in (0:ℝ)..ρ, φ x) := by
    rw [intervalIntegral.integral_const_mul]
    congr 1
    simp only [backK]
    rw [intervalIntegral.integral_add intervalIntegrable_const, intervalIntegral.integral_const,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_comp_sub_left
        (fun x => φ x) 1]
    · simp; ring
    · refine ContinuousOn.intervalIntegrable (continuousOn_const.mul (hφ.comp
        (continuousOn_const.sub continuousOn_id) fun h hh => ?_))
      rw [uIcc_of_le (by linarith [hρ.1])] at hh
      exact ⟨by simp; linarith [hh.2], by simp; linarith [hh.1, hρ.2]⟩
  have hxφ : IntervalIntegrable (fun x => x * φ x) volume ρ 1 :=
    ((continuousOn_id.mul hφ).mono (uIcc_subset_Icc hρ h1)).intervalIntegrable
  have e2 : ∫ r in ρ..1, r * backK p φ (r, 1 - ρ) =
      p * (∫ x in ρ..1, x * φ x) + (1 - p) * φ ρ * ((1 - ρ ^ 2) / 2) := by
    simp only [backK, sub_sub_cancel]
    rw [show (fun r => r * (p * φ r + (1 - p) * φ ρ)) =
        (fun r => p * (r * φ r) + (1 - p) * φ ρ * r) by funext r; ring]
    rw [intervalIntegral.integral_add (hxφ.const_mul p) (intervalIntegrable_id.const_mul _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, integral_id]
    ring
  unfold contM3
  rw [e1, e2]
  congr 1; ring

theorem contM3_one (p : ℝ) {ρ : ℝ} (hρ : ρ ∈ Icc (0:ℝ) 1) :
    contM3 p (fun _ => 1) ρ =
      (p * (ρ * ρ) + (1 - p) * ((1 - ρ ^ 2) / 2)) / ObeliskV1.ArrivalProfile.ringArea ρ := by
  rw [contM3_form p continuousOn_const hρ]
  congr 1
  simp only [mul_one, intervalIntegral.integral_const, smul_eq_mul, integral_id]
  ring

/-- **Round the axis the returned share at a place near A is unbounded.** The part of the round
trip that returns a pattern to the patch it left, `(p²ρ² + (1 − p)²(1 − ρ²)/2)/ringArea ρ`, grows
without bound toward A whenever `p < 1`. -/
theorem contM3_diag_unbounded {p : ℝ} (hp : p < 1) :
    Filter.Tendsto (fun ρ => (p ^ 2 * ρ ^ 2 + (1 - p) ^ 2 * ((1 - ρ ^ 2) / 2)) /
      ObeliskV1.ArrivalProfile.ringArea ρ) (𝓝[>] 0) Filter.atTop := by
  have hq : 1 - (1 - p) ^ 2 < 1 := by have : 0 < 1 - p := by linarith
                                      nlinarith
  have h := ObeliskV1.ArrivalProfile.across_perArea_unbounded hq
  simp only [sub_sub_cancel] at h
  refine Filter.tendsto_atTop_mono' _ ?_ h
  filter_upwards [self_mem_nhdsWithin] with ρ hρ
  have hρ' : 0 < ρ := hρ
  unfold ObeliskV1.ArrivalProfile.ringArea
  have : 0 < √2 * ρ := by positivity
  rw [div_le_div_iff_of_pos_right this]
  nlinarith [sq_nonneg (p * ρ)]

end Continuum

section Link
open Set MeasureTheory intervalIntegral ObeliskV1.SurfaceLoop

/-- One cell: the midpoint value times the cell length is at most the integral (the integrand is
convex, being one over a positive affine function). -/
theorem cell_midpoint {p μ α β : ℝ} (hαβ : α ≤ β) (hpos : ∀ x ∈ Icc α β, mLine p x < μ) :
    (β - α) * (1 / (μ - mLine p ((α + β) / 2))) ≤ ∫ x in α..β, 1 / (μ - mLine p x) := by
  have hmc : Continuous (mLine p) := by unfold mLine; fun_prop
  set u0 := μ - mLine p ((α + β) / 2) with hu0
  have hu0p : 0 < u0 := sub_pos.mpr (hpos _ ⟨by linarith, by linarith⟩)
  have hlow : ∀ x ∈ Icc α β, 2 / u0 - (μ - mLine p x) / u0 ^ 2 ≤ 1 / (μ - mLine p x) := by
    intro x hx
    have hu := sub_pos.mpr (hpos x hx)
    have key : 1 / (μ - mLine p x) - (2 / u0 - (μ - mLine p x) / u0 ^ 2) =
        (μ - mLine p x - u0) ^ 2 / ((μ - mLine p x) * u0 ^ 2) := by field_simp; ring
    have : 0 ≤ (μ - mLine p x - u0) ^ 2 / ((μ - mLine p x) * u0 ^ 2) := by positivity
    linarith
  have hic : ContinuousOn (fun x => 1 / (μ - mLine p x)) (uIcc α β) := by
    rw [uIcc_of_le hαβ]
    exact continuousOn_const.div (continuousOn_const.sub hmc.continuousOn) fun x hx =>
      (sub_pos.mpr (hpos x hx)).ne'
  have hL : ContinuousOn (fun x => 2 / u0 - (μ - mLine p x) / u0 ^ 2) (uIcc α β) := by fun_prop
  have hmono := intervalIntegral.integral_mono_on (μ := MeasureTheory.volume) hαβ
    (hL.intervalIntegrable (μ := MeasureTheory.volume)) (hic.intervalIntegrable (μ := MeasureTheory.volume)) hlow
  have hval : ∫ x in α..β, (2 / u0 - (μ - mLine p x) / u0 ^ 2) = (β - α) * (1 / u0) := by
    have e : ∀ x, 2 / u0 - (μ - mLine p x) / u0 ^ 2 =
        (2 / u0 - (μ - (1 - p) ^ 2) / u0 ^ 2) + ((p ^ 2 - (1 - p) ^ 2) / u0 ^ 2) * x := by
      intro x; unfold mLine; ring
    simp_rw [e]
    rw [intervalIntegral.integral_add intervalIntegrable_const (intervalIntegrable_id.const_mul _),
      intervalIntegral.integral_const, intervalIntegral.integral_const_mul, integral_id, smul_eq_mul]
    have hK : μ - (1 - p) ^ 2 - (p ^ 2 - (1 - p) ^ 2) * ((α + β) / 2) = u0 := by
      rw [hu0]; unfold mLine; ring
    have key : (β - α) * (2 / u0 - (μ - (1 - p) ^ 2) / u0 ^ 2) +
        (p ^ 2 - (1 - p) ^ 2) / u0 ^ 2 * ((β ^ 2 - α ^ 2) / 2) - (β - α) * (1 / u0) =
        (β - α) * (u0 - (μ - (1 - p) ^ 2 - (p ^ 2 - (1 - p) ^ 2) * ((α + β) / 2))) / u0 ^ 2 := by
      field_simp; ring
    rw [hK, sub_self, mul_zero, zero_div] at key
    linarith
  rw [← hval]; exact hmono

/-- The midpoint sum of the lattice lies below the continuum integral. -/
theorem midpoint_sum {n : ℕ} (hn : 0 < n) {p μ : ℝ} (ha : (1 - p) ^ 2 < μ) (hb : p ^ 2 < μ) :
    (1 / n) * ∑ k : Fin n, 1 / (μ - mLine p (mid n k)) ≤ ∫ x in (0:ℝ)..1, 1 / (μ - mLine p x) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hmc : Continuous (mLine p) := by unfold mLine; fun_prop
  set f : ℝ → ℝ := fun x => 1 / (μ - mLine p x) with hf
  set g : ℕ → ℝ := fun j => (1 / n) * f (((j : ℝ) + 1/2) / n) with hg
  have hlhs : (1 / n) * ∑ k : Fin n, 1 / (μ - mLine p (mid n k)) = ∑ j ∈ Finset.range n, g j := by
    rw [Finset.mul_sum, ← Fin.sum_univ_eq_sum_range g n]; rfl
  set a : ℕ → ℝ := fun j => (j : ℝ) / n with ha'
  have hint : ∀ j < n, IntervalIntegrable f MeasureTheory.volume (a j) (a (j + 1)) := by
    intro j hj
    refine ContinuousOn.intervalIntegrable (continuousOn_const.div
      (continuousOn_const.sub hmc.continuousOn) fun x hx => (sub_pos.mpr ?_).ne')
    rw [uIcc_of_le (by simp only [ha']; push_cast; gcongr; linarith)] at hx
    refine mLine_lt ⟨le_trans (by positivity) hx.1, le_trans hx.2 ?_⟩ ha hb
    simp only [ha']; push_cast; rw [div_le_one hn']; exact_mod_cast hj
  have hsum := intervalIntegral.sum_integral_adjacent_intervals hint
  have h0 : a 0 = 0 := by simp [ha']
  have hN : a n = 1 := by simp only [ha']; field_simp
  rw [h0, hN] at hsum
  rw [hlhs, ← hsum]
  refine Finset.sum_le_sum fun j hj => ?_
  have hj' : j < n := Finset.mem_range.mp hj
  have hcell := cell_midpoint (p := p) (μ := μ) (α := a j) (β := a (j + 1))
    (by simp only [ha']; push_cast; gcongr; linarith) (fun x hx => by
      refine mLine_lt ⟨le_trans (by positivity) hx.1, le_trans hx.2 ?_⟩ ha hb
      simp only [ha']; push_cast; rw [div_le_one hn']; exact_mod_cast hj')
  have e1 : a (j + 1) - a j = 1 / n := by simp only [ha']; push_cast; field_simp; ring
  have e2 : (a j + a (j + 1)) / 2 = ((j : ℝ) + 1/2) / n := by
    simp only [ha']; push_cast; field_simp; ring
  rw [e1, e2] at hcell
  exact hcell

/-- **The lattice never needs less gain than the continuum.** For an uneven split the continuum
value `μ` bounds the lattice round trip's quadratic form, so every lattice value is at most `μ`. -/
theorem lattice_le_cont {n : ℕ} (hn : 0 < n) {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (hp : p ≠ 1/2) :
    IsRayleighBound (latA n p) (muC p) ∧ ∀ μ' u, HasEigen (latA n p) μ' u → μ' ≤ muC p := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  obtain ⟨ha, hb⟩ := muC_gt hp0 hp1 hp
  have hc : 0 ≤ p * (1 - p) / n := by have : 0 < 1 - p := by linarith
                                      positivity
  have hR : IsRayleighBound (latA n p) (muC p) := by
    rw [latA_rk1 hn]
    refine rk1_bound_of_secular_le hc (fun k => mLine_lt ⟨(mid_mem hn k).1.le, (mid_mem hn k).2.le⟩
      ha hb) ?_
    have hm := midpoint_sum hn ha hb
    have hsec := muC_secular hp0 hp1 hp
    have hc' : 0 ≤ p * (1 - p) := by have : 0 < 1 - p := by linarith
                                     positivity
    have := mul_le_mul_of_nonneg_left hm hc'
    rw [hsec] at this
    calc p * (1 - p) / n * ∑ l, 1 / (muC p - mLine p (mid n l))
        = p * (1 - p) * (1 / n * ∑ l, 1 / (muC p - mLine p (mid n l))) := by ring
      _ ≤ 1 := this
  exact ⟨hR, fun μ' u h => eigenvalue_le_of_bound h hR⟩

end Link

end

end ObeliskV1.ConeSwitch
