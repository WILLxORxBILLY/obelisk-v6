import Obelisk.Research

/-!
# Wave 3, finalist C14 (file F6): what circulation requires. PROPOSED research tests, NOT Obelisk theory.

Dossier: `~/exports/obelisk-research-20261011/deep-pass/W3/C14.md`.
Nothing here is part of the approved formal theory, and no approved file is modified. Every object
not supplied by a ruling is marked ADDED. Every condition is a hypothesis of the theorem that uses
it; no `axiom` is declared.

Coordinates. A direction around the central axis is read as a unit complex number on the ruled
placement (G29/S49): global = 1 (0°), output = I (90°), local = −1 (180°), input = −I (270°).
`dirVec_global` … `dirVec_input` check this against `Obelisk.globalDir` etc. The real inner
product of directions `a` and `z` is `(conj a * z).re`.

Moments are step-by-step (one admissible choice under S46). A loop of aggregate directions is
sampled at moments `0, 1, …, p` with the last equal to the first.

Contents:
1. Total turn of a sampled loop (ADDED, E6): it is a whole number of turns
   (`totalTurn_int`); turning the plane leaves it unchanged, a mirror reverses it
   (`totalTurn_mul_left`, `totalTurn_conj`, `totalTurn_reflect`, `totalTurn_linearIsometry`);
   re-starting the loop leaves it unchanged (`totalTurn_shift`).
2. Locked rays (A10, ruled): every aggregate direction of an agent is a non-negative mix of its
   expressed contents' ray directions (`aggregate_mem_conicHull`, using `Placement.on_ray`).
3. Spread: a loop that stays in a closed half-plane has total turn 0
   (`totalTurn_eq_zero_of_halfplane`). Hence any circulation, with or without turnover, needs the
   contents expressed over the cycle to positively span the plane (`circulation_needs_spread`,
   `placement_circulation_needs_spread`); that means at least three contents
   (`three_le_card_of_posSpans`) with content strictly on each side of both pole diameters
   (`four_sides`). A cycle winding `m` times needs more than `2|m|` records (`records_lower_bound`).
4. Symmetry (Curie type): a mirror symmetry of the law maps attracting cycles to attracting
   cycles with reversed turn (`symm_attracting`, `mirror_pair_reverses`), so a law with any mirror
   symmetry has no unique attracting circulating cycle (`curie_circulation`). A unique reference
   state of a law with a mirror symmetry has no lean across that mirror (`curie_reference_IO`,
   `curie_reference_GL`); with a non-trivial turn symmetry its aggregate direction is zero
   (`curie_reference_turn`).
5. Classification: a symmetry group containing every turn is either exactly the turns (handed) or
   everything (`turns_index_two`); a finite set of locked rays admits only finitely many turn
   symmetries (`finite_turn_symmetries`).
6. Models (non-vacuity): four contents at the four poles, re-weighted in turn, circulate once
   (`fourPole_*`); a handed law on ℤ with a unique attracting circulating cycle (`handed_*`); a
   mirror-symmetric law satisfying every hypothesis of `curie_reference_IO` (`constLaw_*`).
-/

namespace Obelisk.Deep.F6

open Complex Real Filter Topology Obelisk
open scoped ComplexConjugate

noncomputable section

/-! ## 0. Directions on the ruled placement -/

/-- A direction as a unit complex number (coordinates on the S49 placement). -/
def dirVec (θ : Real.Angle) : ℂ := (Real.Angle.cos θ : ℂ) + (Real.Angle.sin θ : ℂ) * I

theorem norm_dirVec (θ : Real.Angle) : ‖dirVec θ‖ = 1 := by
  unfold dirVec
  rw [Complex.norm_add_mul_I, Real.Angle.cos_sq_add_sin_sq, Real.sqrt_one]

theorem dirVec_global : dirVec globalDir = 1 := by
  simp [dirVec, globalDir]

theorem dirVec_output : dirVec outputDir = I := by
  simp [dirVec, outputDir, Real.Angle.cos_coe, Real.Angle.sin_coe]

theorem dirVec_local : dirVec localDir = -1 := by
  simp [dirVec, localDir, Real.Angle.cos_coe, Real.Angle.sin_coe]

theorem dirVec_input : dirVec inputDir = -I := by
  simp [dirVec, inputDir, Real.Angle.cos_coe, Real.Angle.sin_coe]

/-! ## 1. Total turn of a sampled loop (ADDED, E6 made exact for step-by-step moments) -/

/-- ADDED: the total turn of the aggregate direction over moments `0..p`: the sum of the step
angles, each taken in `(−π, π]`. Winding = total turn / 2π. -/
def totalTurn (p : ℕ) (v : ℕ → ℂ) : ℝ := ∑ k ∈ Finset.range p, arg (v (k + 1) / v k)

/-- ADDED (a sampling condition): no step between consecutive records is a half-turn. Discrete
winding is only defined under it. -/
def SmallSteps (p : ℕ) (v : ℕ → ℂ) : Prop := ∀ k < p, arg (v (k + 1) / v k) ≠ π

/-- A closed loop of non-zero aggregate directions. -/
def ClosedLoop (p : ℕ) (v : ℕ → ℂ) : Prop := v p = v 0 ∧ ∀ k ≤ p, v k ≠ 0

/-- ADDED: handedness χ, against the ruled order global → output → local → input. -/
def chi (p : ℕ) (v : ℕ → ℂ) : ℤ :=
  if 0 < totalTurn p v then 1 else if totalTurn p v < 0 then -1 else 0

theorem totalTurn_coe_angle (v : ℕ → ℂ) (n : ℕ) (hv : ∀ k ≤ n, v k ≠ 0) :
    (totalTurn n v : Real.Angle) = (arg (v n) : Real.Angle) - arg (v 0) := by
  induction n with
  | zero => simp [totalTurn]
  | succ n ih =>
    have ih' := ih (fun k hk => hv k (by omega))
    simp only [totalTurn] at ih' ⊢
    rw [Finset.sum_range_succ, Real.Angle.coe_add, ih',
      arg_div_coe_angle (hv (n + 1) le_rfl) (hv n (by omega))]
    abel

/-- **The total turn of a closed loop is a whole number of turns.** -/
theorem totalTurn_int (p : ℕ) (v : ℕ → ℂ) (hc : ClosedLoop p v) :
    ∃ m : ℤ, totalTurn p v = 2 * π * m := by
  have h := totalTurn_coe_angle v p hc.2
  rw [hc.1, sub_self] at h
  have h' : (totalTurn p v : Real.Angle) = ((0 : ℝ) : Real.Angle) := by rw [h]; simp
  obtain ⟨k, hk⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.mp h'
  exact ⟨k, by linarith⟩

/-- Turning the plane (relabelling 0°) leaves the total turn unchanged. -/
theorem totalTurn_mul_left (p : ℕ) (v : ℕ → ℂ) (c : ℂ) (hc : c ≠ 0) :
    totalTurn p (fun k => c * v k) = totalTurn p v := by
  unfold totalTurn
  refine Finset.sum_congr rfl (fun k _ => ?_)
  rw [mul_div_mul_left _ _ hc]

theorem smallSteps_mul_left (p : ℕ) (v : ℕ → ℂ) (c : ℂ) (hc : c ≠ 0) :
    SmallSteps p (fun k => c * v k) ↔ SmallSteps p v := by
  unfold SmallSteps
  simp only [mul_div_mul_left _ _ hc]

/-- **The input/output mirror (θ ↦ −θ) reverses the total turn.** -/
theorem totalTurn_conj (p : ℕ) (v : ℕ → ℂ) (hs : SmallSteps p v) :
    totalTurn p (fun k => conj (v k)) = - totalTurn p v := by
  unfold totalTurn
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl (fun k hk => ?_)
  rw [← map_div₀, arg_conj, if_neg (hs k (Finset.mem_range.mp hk))]

/-- **Every mirror `z ↦ c·conj z` (c ≠ 0) reverses the total turn.** `c = 1` is the input/output
mirror, `c = −1` the global/local mirror. -/
theorem totalTurn_reflect (p : ℕ) (v : ℕ → ℂ) (c : ℂ) (hc : c ≠ 0) (hs : SmallSteps p v) :
    totalTurn p (fun k => c * conj (v k)) = - totalTurn p v := by
  rw [totalTurn_mul_left p (fun k => conj (v k)) c hc, totalTurn_conj p v hs]

/-- **Winding is the determinant character of O(2)**: every linear isometry of the plane either
keeps the total turn (a turn) or reverses it (a mirror). -/
theorem totalTurn_linearIsometry (p : ℕ) (v : ℕ → ℂ) (hs : SmallSteps p v)
    (f : ℂ ≃ₗᵢ[ℝ] ℂ) :
    totalTurn p (fun k => f (v k)) = totalTurn p v ∨
      totalTurn p (fun k => f (v k)) = - totalTurn p v := by
  obtain ⟨a, ha | ha⟩ := linear_isometry_complex f
  · left
    have : (fun k => f (v k)) = fun k => (a : ℂ) * v k := by
      funext k; rw [ha, rotation_apply]
    rw [this, totalTurn_mul_left p v _ (Circle.coe_ne_zero a)]
  · right
    have : (fun k => f (v k)) = fun k => (a : ℂ) * conj (v k) := by
      funext k; rw [ha]; simp [rotation_apply]
    rw [this, totalTurn_reflect p v _ (Circle.coe_ne_zero a) hs]

theorem smallSteps_conj (p : ℕ) (v : ℕ → ℂ) (hs : SmallSteps p v) :
    SmallSteps p (fun k => conj (v k)) := by
  intro k hk
  simp only
  rw [← map_div₀, arg_conj, if_neg (hs k hk)]
  intro h
  have := neg_pi_lt_arg (v (k + 1) / v k)
  linarith

/-- Handedness flips under the input/output mirror. -/
theorem chi_conj (p : ℕ) (v : ℕ → ℂ) (hs : SmallSteps p v) :
    chi p (fun k => conj (v k)) = - chi p v := by
  unfold chi
  rw [totalTurn_conj p v hs]
  split_ifs <;> first | rfl | (exfalso; linarith)

lemma sum_shift_periodic (f : ℕ → ℝ) (p : ℕ) (hf : ∀ k, f (k + p) = f k) (j : ℕ) :
    ∑ k ∈ Finset.range p, f (k + j) = ∑ k ∈ Finset.range p, f k := by
  induction j with
  | zero => simp
  | succ j ih =>
    have h1 := Finset.sum_range_succ' (fun k => f (k + j)) p
    have h2 := Finset.sum_range_succ (fun k => f (k + j)) p
    have h3 : f (p + j) = f (0 + j) := by rw [show p + j = j + p by ring, hf, zero_add]
    have e : ∑ k ∈ Finset.range p, f (k + (j + 1)) = ∑ k ∈ Finset.range p, f (k + 1 + j) := by
      refine Finset.sum_congr rfl (fun k _ => ?_)
      rw [show k + (j + 1) = k + 1 + j by ring]
    rw [e, ← ih]
    linarith

/-- Re-starting a periodic loop at another moment leaves its total turn unchanged. -/
theorem totalTurn_shift (p : ℕ) (v : ℕ → ℂ) (hper : ∀ k, v (k + p) = v k) (j : ℕ) :
    totalTurn p (fun k => v (k + j)) = totalTurn p v := by
  unfold totalTurn
  have := sum_shift_periodic (fun k => arg (v (k + 1) / v k)) p
    (fun k => by rw [show k + p + 1 = (k + 1) + p by ring, hper, hper]) j
  rw [← this]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  show arg (v (k + 1 + j) / v (k + j)) = arg (v (k + j + 1) / v (k + j))
  rw [show k + 1 + j = k + j + 1 by ring]

/-! ## 2. Locked rays (A10): the aggregate direction is a non-negative mix of content directions -/

/-- ADDED: `z` is a non-negative mix of the directions `u i`, `i ∈ s`. -/
def InConicHull {ι : Type*} (s : Finset ι) (u : ι → ℂ) (z : ℂ) : Prop :=
  ∃ c : ι → ℝ, (∀ i ∈ s, 0 ≤ c i) ∧ z = ∑ i ∈ s, (c i : ℂ) * u i

/-- The directions `u i`, `i ∈ s`, positively span the plane: no closed half-plane bounded by a
line through the axis contains them all. -/
def PosSpans {ι : Type*} (s : Finset ι) (u : ι → ℂ) : Prop :=
  ∀ a : ℂ, a ≠ 0 → ∃ i ∈ s, (conj a * u i).re < 0

/-- ADDED: the aggregate direction of a finite set of expressions with non-negative weights. -/
def aggregate {Ct Ex : Type*} (P : Placement Ct Ex) (E : Finset Ex) (w : Ex → ℝ) : ℂ :=
  ∑ e ∈ E, (w e : ℂ) * dirVec (P.place e).direction

/-- **A10 at work.** Whatever the weights and departures, an aggregate direction is a non-negative
mix of the ray directions of the contents expressed. Departure never enters direction. -/
theorem aggregate_mem_conicHull {Ct Ex : Type*} [DecidableEq Ct] (P : Placement Ct Ex)
    (E : Finset Ex) (w : Ex → ℝ) (hw : ∀ e ∈ E, 0 ≤ w e) (s : Finset Ct)
    (hs : ∀ e ∈ E, P.expresses e ∈ s) :
    InConicHull s (fun c => dirVec (P.ray c).2) (aggregate P E w) := by
  refine ⟨fun c => ∑ e ∈ E with P.expresses e = c, w e, fun c _ =>
    Finset.sum_nonneg (fun e he => hw e (Finset.mem_filter.mp he).1), ?_⟩
  unfold aggregate
  have hray : ∀ e ∈ E, (w e : ℂ) * dirVec (P.place e).direction =
      (w e : ℂ) * dirVec (P.ray (P.expresses e)).2 := by
    intro e _; rw [(P.on_ray e).2]
  rw [Finset.sum_congr rfl hray]
  rw [← Finset.sum_fiberwise_of_maps_to hs]
  refine Finset.sum_congr rfl (fun c _ => ?_)
  rw [Complex.ofReal_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl (fun e he => ?_)
  rw [(Finset.mem_filter.mp he).2]

theorem re_conj_mul_nonneg_of_conicHull {ι : Type*} (s : Finset ι) (u : ι → ℂ) (a z : ℂ)
    (h : ∀ i ∈ s, 0 ≤ (conj a * u i).re) (hz : InConicHull s u z) : 0 ≤ (conj a * z).re := by
  obtain ⟨c, hc, rfl⟩ := hz
  rw [Finset.mul_sum, Complex.re_sum]
  refine Finset.sum_nonneg (fun i hi => ?_)
  rw [mul_left_comm, Complex.re_ofReal_mul]
  exact mul_nonneg (hc i hi) (h i hi)

/-! ## 3. Spread: circulation needs content directions that positively span the plane -/

/-- In the closed right half-plane, a step angle that is not a half-turn is the difference of the
two arguments. -/
theorem arg_div_eq_sub_of_re_nonneg {a b : ℂ} (ha : a ≠ 0) (hb : b ≠ 0) (ha' : 0 ≤ a.re)
    (hb' : 0 ≤ b.re) (hs : arg (b / a) ≠ π) : arg (b / a) = arg b - arg a := by
  have h1 := arg_div_coe_angle hb ha
  rw [← Real.Angle.coe_sub] at h1
  obtain ⟨k, hk⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.mp h1
  have hA := abs_le.mp ((abs_arg_le_pi_div_two_iff).mpr ha')
  have hB := abs_le.mp ((abs_arg_le_pi_div_two_iff).mpr hb')
  have hlt : arg (b / a) < π := lt_of_le_of_ne (arg_le_pi _) hs
  have hgt := neg_pi_lt_arg (b / a)
  have hpi := Real.pi_pos
  have hk1 : (k : ℝ) < 1 := by
    by_contra h
    push Not at h
    nlinarith
  have hk2 : (-1 : ℝ) < k := by
    by_contra h
    push Not at h
    nlinarith
  have hk0 : k = 0 := by
    have h1' : k < 1 := by exact_mod_cast hk1
    have h2' : -1 < k := by exact_mod_cast hk2
    omega
  subst hk0
  simp at hk
  linarith

/-- A loop in the closed right half-plane has total turn 0. -/
theorem totalTurn_eq_zero_of_re_nonneg (p : ℕ) (v : ℕ → ℂ) (hc : ClosedLoop p v)
    (hs : SmallSteps p v) (hre : ∀ k ≤ p, 0 ≤ (v k).re) : totalTurn p v = 0 := by
  have h : ∀ k ∈ Finset.range p, arg (v (k + 1) / v k) = arg (v (k + 1)) - arg (v k) := by
    intro k hk
    rw [Finset.mem_range] at hk
    exact arg_div_eq_sub_of_re_nonneg (hc.2 k hk.le) (hc.2 (k + 1) hk) (hre k hk.le)
      (hre (k + 1) hk) (hs k hk)
  unfold totalTurn
  rw [Finset.sum_congr rfl h, Finset.sum_range_sub (fun k => arg (v k)), hc.1, sub_self]

/-- **Half-plane lemma.** A loop of aggregate directions that stays in one closed half-plane
(normal `a`) never circulates. -/
theorem totalTurn_eq_zero_of_halfplane (p : ℕ) (v : ℕ → ℂ) (hc : ClosedLoop p v)
    (hs : SmallSteps p v) (a : ℂ) (ha : a ≠ 0) (hre : ∀ k ≤ p, 0 ≤ (conj a * v k).re) :
    totalTurn p v = 0 := by
  have hca : conj a ≠ 0 := (map_ne_zero (starRingEnd ℂ)).mpr ha
  rw [← totalTurn_mul_left p v (conj a) hca]
  apply totalTurn_eq_zero_of_re_nonneg
  · exact ⟨by simp only [hc.1], fun k hk => mul_ne_zero hca (hc.2 k hk)⟩
  · exact (smallSteps_mul_left p v _ hca).mpr hs
  · exact hre

/-- **Circulation needs spread (C14's target, now proved, and strengthened).** If every aggregate
direction of a closed loop is a non-negative mix of the directions of a set `s` of contents (the
contents expressed at some moment of the cycle; turnover allowed), and the loop turns, then those
directions positively span the plane. -/
theorem circulation_needs_spread {ι : Type*} (s : Finset ι) (u : ι → ℂ) (p : ℕ) (v : ℕ → ℂ)
    (hc : ClosedLoop p v) (hs : SmallSteps p v) (hmix : ∀ k ≤ p, InConicHull s u (v k))
    (hturn : totalTurn p v ≠ 0) : PosSpans s u := by
  intro a ha
  by_contra h
  push Not at h
  exact hturn (totalTurn_eq_zero_of_halfplane p v hc hs a ha
    (fun k hk => re_conj_mul_nonneg_of_conicHull s u a (v k) h (hmix k hk)))

/-- **The same, read directly on the theory's placement (A10 used as ruled).** An agent's
expressions at moment `k` are `E k`, all of contents in `s`; weights are non-negative (ADDED). If
the aggregate direction turns over the cycle, the ray directions of `s` positively span. -/
theorem placement_circulation_needs_spread {Ct Ex : Type*} [DecidableEq Ct]
    (P : Placement Ct Ex) (s : Finset Ct) (p : ℕ) (E : ℕ → Finset Ex) (w : ℕ → Ex → ℝ)
    (hw : ∀ k ≤ p, ∀ e ∈ E k, 0 ≤ w k e) (hE : ∀ k ≤ p, ∀ e ∈ E k, P.expresses e ∈ s)
    (hc : ClosedLoop p (fun k => aggregate P (E k) (w k)))
    (hs : SmallSteps p (fun k => aggregate P (E k) (w k)))
    (hturn : totalTurn p (fun k => aggregate P (E k) (w k)) ≠ 0) :
    PosSpans s (fun c => dirVec (P.ray c).2) :=
  circulation_needs_spread s _ p _ hc hs
    (fun k hk => aggregate_mem_conicHull P (E k) (w k) (hw k hk) s (hE k hk)) hturn

/-- **Every pole side is occupied.** Positively spanning directions include one strictly on the
global side, one strictly on the local side, one strictly on the output side and one strictly on
the input side. -/
theorem four_sides {ι : Type*} (s : Finset ι) (u : ι → ℂ) (h : PosSpans s u) :
    (∃ i ∈ s, 0 < (u i).re) ∧ (∃ i ∈ s, (u i).re < 0) ∧
      (∃ i ∈ s, 0 < (u i).im) ∧ (∃ i ∈ s, (u i).im < 0) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · obtain ⟨i, hi, h1⟩ := h (-1) (by norm_num)
    exact ⟨i, hi, by simpa using h1⟩
  · obtain ⟨i, hi, h1⟩ := h 1 one_ne_zero
    exact ⟨i, hi, by simpa using h1⟩
  · obtain ⟨i, hi, h1⟩ := h (-I) (by simp)
    exact ⟨i, hi, by simpa using h1⟩
  · obtain ⟨i, hi, h1⟩ := h I I_ne_zero
    exact ⟨i, hi, by simpa using h1⟩

lemma re_conj_mul_self {z : ℂ} (hz : ‖z‖ = 1) : (conj z * z).re = 1 := by
  rw [mul_comm, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq, hz]
  norm_num

lemma neg_one_le_re_conj_mul {z w : ℂ} (hz : ‖z‖ = 1) (hw : ‖w‖ = 1) :
    -1 ≤ (conj z * w).re := by
  have h1 := Complex.abs_re_le_norm (conj z * w)
  rw [norm_mul, Complex.norm_conj, hz, hw, one_mul] at h1
  linarith [neg_abs_le (conj z * w).re]

/-- **At least three contents.** Unit directions that positively span the plane number at least
three. -/
theorem three_le_card_of_posSpans {ι : Type*} [DecidableEq ι] (s : Finset ι) (u : ι → ℂ)
    (hu : ∀ i ∈ s, ‖u i‖ = 1) (h : PosSpans s u) : 3 ≤ s.card := by
  obtain ⟨i0, hi0, -⟩ := h 1 one_ne_zero
  have hu0 : u i0 ≠ 0 := by
    intro hz; have := hu i0 hi0; rw [hz, norm_zero] at this; norm_num at this
  obtain ⟨i1, hi1, h1⟩ := h (u i0) hu0
  have h10 : i0 ≠ i1 := by
    intro e; rw [← e, re_conj_mul_self (hu i0 hi0)] at h1; norm_num at h1
  have key : ∃ i2 ∈ s, i0 ≠ i2 ∧ i1 ≠ i2 := by
    by_cases hsum : u i0 + u i1 = 0
    · have hIu : I * u i0 ≠ 0 := mul_ne_zero I_ne_zero hu0
      obtain ⟨i2, hi2, h2⟩ := h (I * u i0) hIu
      have hu1 : u i1 = - u i0 := by linear_combination hsum
      refine ⟨i2, hi2, ?_, ?_⟩
      · intro e; rw [← e] at h2
        have : (conj (I * u i0) * u i0).re = 0 := by
          simp [Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im]; ring
        linarith
      · intro e; rw [← e, hu1] at h2
        have : (conj (I * u i0) * -u i0).re = 0 := by
          simp [Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im]; ring
        linarith
    · obtain ⟨i2, hi2, h2⟩ := h (u i0 + u i1) hsum
      refine ⟨i2, hi2, ?_, ?_⟩
      · intro e; rw [← e] at h2
        rw [map_add, add_mul, Complex.add_re, re_conj_mul_self (hu i0 hi0)] at h2
        linarith [neg_one_le_re_conj_mul (hu i1 hi1) (hu i0 hi0)]
      · intro e; rw [← e] at h2
        rw [map_add, add_mul, Complex.add_re, re_conj_mul_self (hu i1 hi1)] at h2
        linarith [neg_one_le_re_conj_mul (hu i0 hi0) (hu i1 hi1)]
  obtain ⟨i2, hi2, h20, h21⟩ := key
  exact Finset.two_lt_card_iff.mpr ⟨i0, i1, i2, hi0, hi1, hi2, h10, h20, h21⟩

/-- **Records per cycle.** With half-turn-bounded steps, a cycle that winds `m` times needs more
than `2|m|` steps between records: at least 3 for one turn. -/
theorem records_lower_bound (p : ℕ) (v : ℕ → ℂ) (hs : SmallSteps p v) (m : ℤ)
    (hm : totalTurn p v = 2 * π * m) (hp : 0 < p) : 2 * |m| < (p : ℤ) := by
  have hpi := Real.pi_pos
  have hb : |totalTurn p v| < p * π := by
    unfold totalTurn
    calc |∑ k ∈ Finset.range p, arg (v (k + 1) / v k)|
        ≤ ∑ k ∈ Finset.range p, |arg (v (k + 1) / v k)| := Finset.abs_sum_le_sum_abs _ _
      _ < ∑ k ∈ Finset.range p, π := by
          apply Finset.sum_lt_sum_of_nonempty
          · exact ⟨0, Finset.mem_range.mpr hp⟩
          · intro k hk
            exact abs_lt.mpr ⟨neg_pi_lt_arg _,
              lt_of_le_of_ne (arg_le_pi _) (hs k (Finset.mem_range.mp hk))⟩
      _ = p * π := by simp
  rw [hm, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * π)] at hb
  have h2 : (2 * |(m : ℝ)|) < p := by nlinarith
  have h3 : ((2 * |m| : ℤ) : ℝ) < ((p : ℤ) : ℝ) := by push_cast; exact h2
  exact_mod_cast h3

/-! ## 4. Symmetry: a Curie-type theorem for step-by-step laws -/

section Dynamics

variable {X : Type*} [MetricSpace X]

/-- ADDED: `x` is an attracting periodic configuration of period `p` of the step map `F`
(the governing dynamics, unselected, S27; any map). -/
def AttractingPeriodic (F : X → X) (x : X) (p : ℕ) : Prop :=
  0 < p ∧ F^[p] x = x ∧
    ∃ ε > 0, ∀ y, dist y x < ε → Tendsto (fun n => F^[n * p] y) atTop (𝓝 x)

/-- The aggregate directions along the orbit of `x`. -/
def orbitLoop (F : X → X) (v : X → ℂ) (x : X) : ℕ → ℂ := fun k => v (F^[k] x)

/-- A symmetry of the law (a surjective isometry of configurations commuting with `F`) maps
attracting cycles to attracting cycles. -/
theorem symm_attracting (F R : X → X) (hcomm : Function.Commute F R)
    (hsurj : Function.Surjective R) (hiso : Isometry R) (x : X) (p : ℕ)
    (hx : AttractingPeriodic F x p) : AttractingPeriodic F (R x) p := by
  obtain ⟨hp, hper, ε, hε, hatt⟩ := hx
  refine ⟨hp, ?_, ε, hε, fun y hy => ?_⟩
  · rw [(hcomm.iterate_left p) x, hper]
  · obtain ⟨y', rfl⟩ := hsurj y
    have hy' : dist y' x < ε := by rwa [hiso.dist_eq] at hy
    have := (hiso.continuous.tendsto x).comp (hatt y' hy')
    refine this.congr (fun n => ?_)
    simp only [Function.comp]
    rw [(hcomm.iterate_left (n * p)) y']

theorem orbitLoop_periodic (F : X → X) (v : X → ℂ) (x : X) (p : ℕ) (hper : F^[p] x = x) :
    ∀ k, orbitLoop F v x (k + p) = orbitLoop F v x k := by
  intro k; simp only [orbitLoop]; rw [Function.iterate_add_apply, hper]

/-- **Mirror pairs.** Under a law with a mirror symmetry `R` (acting on aggregate directions as
`z ↦ c·conj z`), the mirrored cycle turns the other way. -/
theorem mirror_pair_reverses (F R : X → X) (c : ℂ) (hc0 : c ≠ 0)
    (hcomm : Function.Commute F R) (v : X → ℂ) (hvR : ∀ x, v (R x) = c * conj (v x))
    (x : X) (p : ℕ) (hs : SmallSteps p (orbitLoop F v x)) :
    totalTurn p (orbitLoop F v (R x)) = - totalTurn p (orbitLoop F v x) := by
  have e1 : orbitLoop F v (R x) = fun k => c * conj (orbitLoop F v x k) := by
    funext k; simp only [orbitLoop]; rw [(hcomm.iterate_left k) x, hvR]
  rw [e1, totalTurn_reflect _ _ _ hc0 hs]

/-- **Curie-type theorem.** If the law has a mirror symmetry and `x` lies on the unique attracting
cycle, the aggregate direction does not circulate along it. Contrapositive: a unique attracting
circulating cycle needs a law with no mirror symmetry (a handed law). -/
theorem curie_circulation (F R : X → X) (c : ℂ) (hc0 : c ≠ 0)
    (hcomm : Function.Commute F R) (hsurj : Function.Surjective R) (hiso : Isometry R)
    (v : X → ℂ) (hvR : ∀ x, v (R x) = c * conj (v x)) (x : X) (p : ℕ)
    (hx : AttractingPeriodic F x p)
    (huniq : ∀ y q, AttractingPeriodic F y q → ∃ j, y = F^[j] x)
    (hs : SmallSteps p (orbitLoop F v x)) :
    totalTurn p (orbitLoop F v x) = 0 := by
  obtain ⟨j, hj⟩ := huniq (R x) p (symm_attracting F R hcomm hsurj hiso x p hx)
  have t1 := mirror_pair_reverses F R c hc0 hcomm v hvR x p hs
  have e2 : orbitLoop F v (R x) = fun k => orbitLoop F v x (k + j) := by
    funext k; simp only [orbitLoop]; rw [hj, ← Function.iterate_add_apply]
  have t2 : totalTurn p (orbitLoop F v (R x)) = totalTurn p (orbitLoop F v x) := by
    rw [e2, totalTurn_shift _ _ (orbitLoop_periodic F v x p hx.2.1)]
  linarith

/-- A unique attracting reference state of a law with a symmetry `R` is fixed by `R`. -/
theorem unique_ref_fixed (F R : X → X) (hcomm : Function.Commute F R)
    (hsurj : Function.Surjective R) (hiso : Isometry R) (x : X)
    (hx : AttractingPeriodic F x 1)
    (huniq : ∀ y q, AttractingPeriodic F y q → ∃ j, y = F^[j] x) : R x = x := by
  obtain ⟨j, hj⟩ := huniq (R x) 1 (symm_attracting F R hcomm hsurj hiso x 1 hx)
  have hfix : F x = x := by simpa using hx.2.1
  rw [hj, Function.iterate_fixed hfix]

/-- **No output−input lean at a unique reference state of an input/output-mirror-blind law.** -/
theorem curie_reference_IO (F R : X → X) (hcomm : Function.Commute F R)
    (hsurj : Function.Surjective R) (hiso : Isometry R) (v : X → ℂ)
    (hvR : ∀ x, v (R x) = conj (v x)) (x : X) (hx : AttractingPeriodic F x 1)
    (huniq : ∀ y q, AttractingPeriodic F y q → ∃ j, y = F^[j] x) : (v x).im = 0 := by
  have h := hvR x
  rw [unique_ref_fixed F R hcomm hsurj hiso x hx huniq] at h
  exact Complex.conj_eq_iff_im.mp h.symm

/-- **No global−local lean at a unique reference state of a global/local-mirror-blind law.** -/
theorem curie_reference_GL (F R : X → X) (hcomm : Function.Commute F R)
    (hsurj : Function.Surjective R) (hiso : Isometry R) (v : X → ℂ)
    (hvR : ∀ x, v (R x) = - conj (v x)) (x : X) (hx : AttractingPeriodic F x 1)
    (huniq : ∀ y q, AttractingPeriodic F y q → ∃ j, y = F^[j] x) : (v x).re = 0 := by
  have h := hvR x
  rw [unique_ref_fixed F R hcomm hsurj hiso x hx huniq] at h
  have := congrArg Complex.re h
  simp at this
  linarith

/-- **No lean at all under a non-trivial turn symmetry.** -/
theorem curie_reference_turn (F R : X → X) (hcomm : Function.Commute F R)
    (hsurj : Function.Surjective R) (hiso : Isometry R) (v : X → ℂ) (c : ℂ) (hc1 : c ≠ 1)
    (hvR : ∀ x, v (R x) = c * v x) (x : X) (hx : AttractingPeriodic F x 1)
    (huniq : ∀ y q, AttractingPeriodic F y q → ∃ j, y = F^[j] x) : v x = 0 := by
  have h := hvR x
  rw [unique_ref_fixed F R hcomm hsurj hiso x hx huniq] at h
  have h2 : (1 - c) * v x = 0 := by linear_combination h
  rcases mul_eq_zero.mp h2 with h3 | h3
  · exact absurd (by linear_combination -h3) hc1
  · exact h3

end Dynamics

/-! ## 5. Classification of symmetry types -/

/-- **A symmetry group that contains every turn is either exactly the turns or all of O(2).**
A law that treats every direction alike is either handed or mirror-blind for every mirror. -/
theorem turns_index_two (G : Subgroup (ℂ ≃ₗᵢ[ℝ] ℂ)) (hG : ∀ a : Circle, rotation a ∈ G) :
    (∀ f ∈ G, ∃ a : Circle, f = rotation a) ∨ G = ⊤ := by
  by_cases h : ∀ f ∈ G, ∃ a : Circle, f = rotation a
  · exact Or.inl h
  · right
    push Not at h
    obtain ⟨f, hf, hnot⟩ := h
    obtain ⟨a, ha | ha⟩ := linear_isometry_complex f
    · exact absurd ha (hnot a)
    · have hf' : f = rotation a * conjLIE := by rw [ha, LinearIsometryEquiv.mul_def]
      have hconj : conjLIE ∈ G := by
        have e : (conjLIE : ℂ ≃ₗᵢ[ℝ] ℂ) = (rotation a)⁻¹ * f := by
          rw [hf', inv_mul_cancel_left]
        rw [e]; exact G.mul_mem (G.inv_mem (hG a)) hf
      rw [eq_top_iff]
      intro g _
      obtain ⟨b, hb | hb⟩ := linear_isometry_complex g
      · rw [hb]; exact hG b
      · have : g = rotation b * conjLIE := by rw [hb, LinearIsometryEquiv.mul_def]
        rw [this]; exact G.mul_mem (hG b) hconj

/-- **Locked rays admit finitely many turn symmetries.** For a finite set `U` of content
directions with a non-zero member, only finitely many turns `z ↦ c·z` map `U` into itself. So a
law acting on finitely many locked rays can never commute with every turn: its symmetry group is
finite (cyclic or dihedral), and "handed" means "contains no mirror". -/
theorem finite_turn_symmetries (U : Finset ℂ) (u0 : ℂ) (hu0 : u0 ∈ U) (hne : u0 ≠ 0) :
    {c : ℂ | ∀ u ∈ U, c * u ∈ U}.Finite := by
  apply ((U.image (fun w => w / u0)).finite_toSet).subset
  intro c hc
  simp only [Set.mem_setOf_eq] at hc
  simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe]
  exact ⟨c * u0, hc u0 hu0, by field_simp⟩

/-! ## 6. Models: the definitions are satisfiable -/

/-- The four poles as content directions. -/
def pole : Fin 4 → ℂ := ![1, I, -1, -I]

theorem pole_dirs : pole 0 = dirVec globalDir ∧ pole 1 = dirVec outputDir ∧
    pole 2 = dirVec localDir ∧ pole 3 = dirVec inputDir := by
  simp [pole, dirVec_global, dirVec_output, dirVec_local, dirVec_input]

/-- The four poles positively span the plane. -/
theorem pole_posSpans : PosSpans Finset.univ pole := by
  intro a ha
  by_contra h
  push Not at h
  have h0 := h 0 (Finset.mem_univ _)
  have h1 := h 1 (Finset.mem_univ _)
  have h2 := h 2 (Finset.mem_univ _)
  have h3 := h 3 (Finset.mem_univ _)
  simp [pole, Complex.mul_re] at h0 h1 h2 h3
  apply ha
  apply Complex.ext <;> simp <;> linarith

/-- Aggregate direction of the four-pole agent at moment `k`: the pole `k mod 4` is weighted 2,
the others 1. It equals `I ^ k`. -/
def fourPoleLoop : ℕ → ℂ := fun k => I ^ k

lemma I_div_steps (k : ℕ) : I ^ (k + 1) / I ^ k = I := by
  rw [pow_succ, mul_div_cancel_left₀ _ (pow_ne_zero _ I_ne_zero)]

theorem fourPole_weights (k : ℕ) (hk : k ≤ 4) :
    InConicHull Finset.univ pole (fourPoleLoop k) := by
  refine ⟨fun i => if (i : ℕ) = k % 4 then 2 else 1, fun i _ => by dsimp only; split_ifs <;> norm_num, ?_⟩
  simp only [fourPoleLoop, Fin.sum_univ_four, pole]
  interval_cases k <;> simp [pow_succ, Complex.ext_iff] <;> norm_num

theorem fourPole_closed : ClosedLoop 4 fourPoleLoop := by
  refine ⟨?_, fun k _ => pow_ne_zero _ I_ne_zero⟩
  simp [fourPoleLoop, pow_succ, Complex.I_mul_I]

theorem fourPole_smallSteps : SmallSteps 4 fourPoleLoop := by
  intro k _
  simp only [fourPoleLoop]
  rw [I_div_steps, arg_I]
  have := Real.pi_pos
  intro h; linarith

/-- **The four-pole agent circulates once, in the order global → output → local → input.** -/
theorem fourPole_totalTurn : totalTurn 4 fourPoleLoop = 2 * π := by
  simp only [totalTurn, fourPoleLoop, I_div_steps, arg_I, Finset.sum_const, Finset.card_range]
  norm_num
  ring

theorem fourPole_chi : chi 4 fourPoleLoop = 1 := by
  simp [chi, fourPole_totalTurn, Real.pi_pos]

/-- The general theorem applies to the model: its hypotheses hold and its conclusion is met. -/
example : PosSpans Finset.univ pole :=
  circulation_needs_spread Finset.univ pole 4 fourPoleLoop fourPole_closed fourPole_smallSteps
    fourPole_weights (by rw [fourPole_totalTurn]; positivity)

/-- A handed law on ℤ (the configurations), step-by-step: `n ↦ (n + 1) mod 4`. -/
def handedLaw (n : ℤ) : ℤ := (n + 1) % 4

/-- Aggregate direction of configuration `n`: `I ^ (n mod 4)`. -/
def handedDir (n : ℤ) : ℂ := I ^ (n % 4).toNat

lemma handedLaw_iter (j : ℕ) : handedLaw^[j] 0 = (j : ℤ) % 4 := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Function.iterate_succ_apply', ih, handedLaw]
    push_cast
    omega

lemma handedLaw_range (n : ℤ) : 0 ≤ handedLaw n ∧ handedLaw n < 4 := by
  unfold handedLaw; omega

theorem handed_attracting : AttractingPeriodic handedLaw 0 4 := by
  refine ⟨by norm_num, by rw [handedLaw_iter]; norm_num, 1 / 2, by norm_num, fun y hy => ?_⟩
  have hy0 : y = 0 := by
    rw [Int.dist_eq] at hy
    have : |(y : ℝ) - 0| < 1 := by push_cast at hy ⊢; linarith
    have h' : |y - 0| < 1 := by exact_mod_cast this
    rw [abs_lt] at h'
    omega
  subst hy0
  refine tendsto_const_nhds.congr (fun n => ?_)
  rw [handedLaw_iter]; push_cast; omega

/-- The cycle is the only attracting periodic configuration (indeed the only periodic one). -/
theorem handed_unique (y : ℤ) (q : ℕ) (hy : AttractingPeriodic handedLaw y q) :
    ∃ j, y = handedLaw^[j] 0 := by
  obtain ⟨hq, hper, -⟩ := hy
  have hy' : y = handedLaw (handedLaw^[q - 1] y) := by
    conv_lhs => rw [← hper]
    rw [← Function.iterate_succ_apply' handedLaw (q - 1) y]
    congr 1; omega
  have hr := handedLaw_range (handedLaw^[q - 1] y)
  rw [← hy'] at hr
  refine ⟨y.toNat, ?_⟩
  rw [handedLaw_iter]
  omega

lemma fourPoleLoop_mod (k : ℕ) : fourPoleLoop (k % 4) = fourPoleLoop k := by
  simp only [fourPoleLoop]
  conv_rhs => rw [← Nat.div_add_mod k 4]
  rw [pow_add, pow_mul, Complex.I_pow_four, one_pow, one_mul]

theorem handed_loop_eq (k : ℕ) : orbitLoop handedLaw handedDir 0 k = fourPoleLoop k := by
  simp only [orbitLoop, handedLaw_iter, handedDir]
  have h : ((k : ℤ) % 4 % 4).toNat = k % 4 := by omega
  rw [h, ← fourPoleLoop_mod k]
  rfl

/-- **The handed law has a unique attracting cycle that circulates once.** -/
theorem handed_totalTurn : totalTurn 4 (orbitLoop handedLaw handedDir 0) = 2 * π := by
  have e : orbitLoop handedLaw handedDir 0 = fourPoleLoop := funext handed_loop_eq
  rw [e, fourPole_totalTurn]

theorem handed_chi : chi 4 (orbitLoop handedLaw handedDir 0) = 1 := by
  simp [chi, handed_totalTurn, Real.pi_pos]

/-- A mirror candidate does not commute with the handed law, as `curie_circulation` requires. -/
example : handedLaw ((-1) % 4) ≠ (-(handedLaw 1)) % 4 := by decide

/-- A mirror-symmetric law satisfying every hypothesis of `curie_reference_IO`: every
configuration goes to the global pole in one step. -/
def constLaw : ℂ → ℂ := fun _ => 1

theorem constLaw_attracting : AttractingPeriodic constLaw 1 1 := by
  refine ⟨one_pos, rfl, 1, one_pos, fun y _ => ?_⟩
  refine tendsto_atTop_of_eventually_const (i₀ := 1) (fun n hn => ?_)
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  simp [constLaw, Function.iterate_succ_apply']

theorem constLaw_unique (y : ℂ) (q : ℕ) (hy : AttractingPeriodic constLaw y q) :
    ∃ j, y = constLaw^[j] 1 := by
  obtain ⟨hq, hper, -⟩ := hy
  refine ⟨0, ?_⟩
  obtain ⟨m, rfl⟩ : ∃ m, q = m + 1 := ⟨q - 1, by omega⟩
  rw [Function.iterate_succ_apply'] at hper
  simp only [constLaw] at hper
  simp [← hper]

theorem constLaw_mirror : Function.Commute constLaw (starRingEnd ℂ) := by
  intro x; simp [constLaw]

example : (id (1 : ℂ)).im = 0 :=
  curie_reference_IO constLaw (starRingEnd ℂ) constLaw_mirror
    (fun z => ⟨conj z, by simp⟩) Complex.isometry_conj
    id (fun x => rfl) 1 constLaw_attracting constLaw_unique

end

end Obelisk.Deep.F6

#print axioms Obelisk.Deep.F6.totalTurn_int
#print axioms Obelisk.Deep.F6.totalTurn_conj
#print axioms Obelisk.Deep.F6.totalTurn_linearIsometry
#print axioms Obelisk.Deep.F6.totalTurn_shift
#print axioms Obelisk.Deep.F6.aggregate_mem_conicHull
#print axioms Obelisk.Deep.F6.totalTurn_eq_zero_of_halfplane
#print axioms Obelisk.Deep.F6.circulation_needs_spread
#print axioms Obelisk.Deep.F6.placement_circulation_needs_spread
#print axioms Obelisk.Deep.F6.four_sides
#print axioms Obelisk.Deep.F6.three_le_card_of_posSpans
#print axioms Obelisk.Deep.F6.records_lower_bound
#print axioms Obelisk.Deep.F6.symm_attracting
#print axioms Obelisk.Deep.F6.mirror_pair_reverses
#print axioms Obelisk.Deep.F6.curie_circulation
#print axioms Obelisk.Deep.F6.curie_reference_IO
#print axioms Obelisk.Deep.F6.curie_reference_GL
#print axioms Obelisk.Deep.F6.curie_reference_turn
#print axioms Obelisk.Deep.F6.turns_index_two
#print axioms Obelisk.Deep.F6.finite_turn_symmetries
#print axioms Obelisk.Deep.F6.fourPole_totalTurn
#print axioms Obelisk.Deep.F6.handed_totalTurn
#print axioms Obelisk.Deep.F6.handed_unique
#print axioms Obelisk.Deep.F6.chi_conj
#print axioms Obelisk.Deep.F6.handed_chi
#print axioms Obelisk.Deep.F6.pole_posSpans
#print axioms Obelisk.Deep.F6.fourPole_weights
#print axioms Obelisk.Deep.F6.handed_attracting
