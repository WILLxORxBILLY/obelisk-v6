import ObeliskV6.Analysis.Information.MemoryBisectorCone

/-!
# The one-edge sign step for `a ≤ cos(π/m)`

`MemoryBisectorCone` reduces bisector symmetry to `EdgeCone a η`, a statement about one edge of the
polygon and its partner. This file proves it for `0 < a ≤ Re η`.

* `coreNeg`, `corePos`, `core`: the real statement. In a frame where the edge line is `Re = 1`, the
  edge `[x, x']` reads `x ↦ 1 + i·g1`, `x' ↦ 1 + i·g2`, its two contact points `K ↦ 1 + i·gK`,
  `M ↦ 1 + i·gM`, and the partner edge is carried onto a line `p·X + q·Y = κ`. With
  `J = q0·cos ψ − p0·sin ψ`: for `J ≤ 0` the closed-cone hypotheses force the mirror (`coreNeg`), for
  `J > 0` they force the open cone at the next pair (`corePos`). Both are polynomial: the case
  `J > 0` uses `E < 0`, a sum-of-squares identity that needs `a ≤ cos ψ`.
* `frame`: the same statement from the contact relations of the real frame.
* `edgeCone_pos`, `edgeCone_neg`, `edgeCone_of_le`: the complex statement `EdgeCone a η` for
  `0 < a ≤ Re η`; the negative cone is the positive one after the swap `x ↦ η·ȳ`, `y ↦ η·x̄`.
* `bisector_regular_of_le`: with `MemoryBisectorCone`, bisector contact with the contact points on
  the edges and every edge counter-clockwise gives the regular polygon, for `0 < a ≤ cos ψ`.
-/

namespace ObeliskV6.Analysis.Information.MemoryBisectorEdge

set_option hygiene false in
/-- Substitutes the frame, clears denominators and checks a rational identity. -/
macro "idt" : tactic => `(tactic| (
  try subst eTx
  try subst eTy
  subst egK eg1 egM eg2
  try field_simp
  subst hp1 hq1 ecu esu
  try field_simp
  ring))

set_option maxHeartbeats 4000000 in
/-- The case `J ≤ 0`: the closed cone forces the mirror. -/
theorem coreNeg {c s a p0 q0 κ gK g1 gM g2 p1 q1 : ℝ}
    (hcs : c ^ 2 + s ^ 2 = 1) (hc : 0 < c) (hs : 0 < s) (ha : 0 < a) (hac : a ≤ c)
    (hp1 : p1 = p0 * (c ^ 2 - s ^ 2) + 2 * c * s * q0)
    (hq1 : q1 = q0 * (c ^ 2 - s ^ 2) - 2 * c * s * p0)
    (hq0 : 0 < q0) (hq1n : q1 < 0) (hκ : 0 < κ)
    (L1 : q0 * gK = κ - p0) (L2 : a ^ 2 * q0 * g2 = κ - a ^ 2 * p0)
    (L3 : q1 * gM = κ - p1) (L4 : a ^ 2 * q1 * g1 = κ - a ^ 2 * p1)
    (seg3 : p0 * gK - q0 ≤ a ^ 2 * (p1 * g1 - q1)) (hgK : g1 ≤ gK)
    (h1 : 0 ≤ c * (gK - g1) - s * (1 + gK * g1)) (h2 : 0 ≤ 1 + gK ^ 2 - a ^ 2 * (1 + g1 ^ 2))
    (hJ : q0 * c - p0 * s ≤ 0) :
    1 = a * (c - s * g1) ∧ gK = a * (s + c * g1) := by
  have hc1 : c < 1 := by nlinarith
  have ha1 : a < 1 := lt_of_le_of_lt hac hc1
  have hN : 0 < p0 ^ 2 + q0 ^ 2 := by positivity
  have ha0 : a ≠ 0 := ha.ne'
  have hq0' : q0 ≠ 0 := hq0.ne'
  have hq1' : q1 ≠ 0 := hq1n.ne
  have hκ' : κ ≠ 0 := hκ.ne'
  -- rational parametrization of the angle
  obtain ⟨u, hu, ecu, esu⟩ : ∃ u : ℝ, 0 < u ∧ c = (1 - u ^ 2) / (1 + u ^ 2) ∧
      s = 2 * u / (1 + u ^ 2) := by
    refine ⟨s / (1 + c), by positivity, ?_, ?_⟩
    · field_simp; nlinarith
    · field_simp; nlinarith
  have egK : gK = (κ - p0) / q0 := by rw [eq_div_iff hq0']; linarith
  have eg2 : g2 = (κ - a ^ 2 * p0) / (a ^ 2 * q0) := by
    rw [eq_div_iff (by positivity)]; linarith
  have egM : gM = (κ - p1) / q1 := by rw [eq_div_iff hq1']; linarith
  have eg1 : g1 = (κ - a ^ 2 * p1) / (a ^ 2 * q1) := by
    rw [eq_div_iff (mul_ne_zero (pow_ne_zero 2 ha0) hq1')]; linarith
  clear L1 L2 L3 L4
  -- the rotated frame
  have eq0 : q0 = (p0 * c + q0 * s) * s + (q0 * c - p0 * s) * c := by
    linear_combination (-q0) * hcs
  have eq1 : q1 = (q0 * c - p0 * s) * c - (p0 * c + q0 * s) * s := by
    rw [hq1]; ring
  have hP : 0 < p0 * c + q0 * s := by nlinarith
  have hNPJ : p0 ^ 2 + q0 ^ 2 = (p0 * c + q0 * s) ^ 2 + (q0 * c - p0 * s) ^ 2 := by
    linear_combination (-(p0 ^ 2 + q0 ^ 2)) * hcs
  obtain ⟨Tx, eTx⟩ : ∃ Tx, Tx = (q0 - p0 * gK) / κ := ⟨_, rfl⟩
  obtain ⟨Ty, eTy⟩ : ∃ Ty, Ty = a ^ 2 * (p1 * g1 - q1) / κ := ⟨_, rfl⟩
  have eA : κ * (p0 + q0 * Tx) = p0 ^ 2 + q0 ^ 2 := by idt
  have eB : κ * (p1 - q1 * Ty) = a ^ 2 * (p0 ^ 2 + q0 ^ 2) := by idt
  have F1 : κ ^ 2 * (a ^ 2 * (1 + Tx ^ 2) - (1 + Ty ^ 2)) =
      a ^ 2 * (p0 ^ 2 + q0 ^ 2) * (1 + gK ^ 2 - a ^ 2 * (1 + g1 ^ 2)) := by idt
  have F2 : κ ^ 2 * (s * (1 - Tx * Ty) - c * (Tx + Ty)) =
      a ^ 2 * (p0 ^ 2 + q0 ^ 2) * (c * (gK - g1) - s * (1 + gK * g1)) := by idt
  have F3 : κ * ((p1 - q1 * Ty) * (1 + Tx ^ 2) - (p0 + q0 * Tx) * (1 + Ty ^ 2)) =
      (p0 ^ 2 + q0 ^ 2) * (a ^ 2 * (1 + Tx ^ 2) - (1 + Ty ^ 2)) := by idt
  have F4 : (p1 - q1 * Ty) * (1 + Tx ^ 2) - (p0 + q0 * Tx) * (1 + Ty ^ 2) =
      s * (q0 * c - p0 * s) * (1 + Tx ^ 2) * (1 + Ty ^ 2) -
        (s * (1 - Tx * Ty) - c * (Tx + Ty)) *
          (-(q0 * c - p0 * s) * (1 + Tx * Ty) + (p0 * c + q0 * s) * (Tx - Ty)) := by
    rw [hp1, hq1]; linear_combination (Ty ^ 2 + 1) * (Tx * q0 + p0) * hcs
  have F5 : c * (-(q0 * c - p0 * s) * (1 + Tx * Ty) + (p0 * c + q0 * s) * (Tx - Ty)) =
      (p1 - q1 * Ty) * Tx + (p0 + q0 * Tx) * (-Ty) + (-(q0 * c - p0 * s)) * c * (1 - Tx * Ty)
        + (-(q0 * c - p0 * s)) * s * (Tx + Ty) := by
    rw [hp1, hq1]; linear_combination (-Ty) * (Tx * q0 + p0) * hcs
  have F6 : κ * (Tx + Ty) = a ^ 2 * (p1 * g1 - q1) - (p0 * gK - q0) := by idt
  have hA : 0 < p0 + q0 * Tx := by
    by_contra hh; push Not at hh; nlinarith
  have hB : 0 < p1 - q1 * Ty := by
    by_contra hh; push Not at hh; nlinarith [mul_pos (pow_pos ha 2) hN]
  have hGh : 0 ≤ a ^ 2 * (1 + Tx ^ 2) - (1 + Ty ^ 2) := by
    have h3 : 0 ≤ κ ^ 2 * (a ^ 2 * (1 + Tx ^ 2) - (1 + Ty ^ 2)) := by rw [F1]; positivity
    exact (mul_nonneg_iff_of_pos_left (pow_pos hκ 2)).mp h3
  have hsum : 0 ≤ Tx + Ty := by
    have : 0 ≤ κ * (Tx + Ty) := by rw [F6]; linarith
    exact (mul_nonneg_iff_of_pos_left hκ).mp this
  have ha2 : a ^ 2 < 1 := by nlinarith
  have hsq : Ty ^ 2 < Tx ^ 2 := by
    have : a ^ 2 * Tx ^ 2 ≤ Tx ^ 2 :=
      mul_le_of_le_one_left (sq_nonneg Tx) ha2.le
    linarith
  have hdiff : 0 < Tx - Ty := by
    by_contra hh; push Not at hh
    have : (Tx - Ty) * (Tx + Ty) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hh hsum
    nlinarith
  have hTx0 : 0 < Tx := by linarith
  have hU : 0 ≤ s * (1 - Tx * Ty) - c * (Tx + Ty) := by
    have h3 : 0 ≤ κ ^ 2 * (s * (1 - Tx * Ty) - c * (Tx + Ty)) := by rw [F2]; positivity
    exact (mul_nonneg_iff_of_pos_left (pow_pos hκ 2)).mp h3
  have hV : 0 < -(q0 * c - p0 * s) * (1 + Tx * Ty) + (p0 * c + q0 * s) * (Tx - Ty) := by
    rcases le_or_gt Ty 0 with hTy | hTy
    · have : 0 < c * (-(q0 * c - p0 * s) * (1 + Tx * Ty) + (p0 * c + q0 * s) * (Tx - Ty)) := by
        rw [F5]
        have e1 : 0 < (p1 - q1 * Ty) * Tx := mul_pos hB hTx0
        have e2 : 0 ≤ (p0 + q0 * Tx) * (-Ty) := mul_nonneg hA.le (by linarith)
        have e3 : 0 ≤ (-(q0 * c - p0 * s)) * c * (1 - Tx * Ty) :=
          mul_nonneg (mul_nonneg (by linarith) hc.le) (by nlinarith)
        have e4 : 0 ≤ (-(q0 * c - p0 * s)) * s * (Tx + Ty) :=
          mul_nonneg (mul_nonneg (by linarith) hs.le) hsum
        linarith
      exact (mul_pos_iff_of_pos_left hc).mp this
    · have e1 : 0 ≤ -(q0 * c - p0 * s) * (1 + Tx * Ty) :=
        mul_nonneg (by linarith) (by nlinarith)
      have e2 : 0 < (p0 * c + q0 * s) * (Tx - Ty) := mul_pos hP hdiff
      linarith
  have hGt : 0 ≤ (p1 - q1 * Ty) * (1 + Tx ^ 2) - (p0 + q0 * Tx) * (1 + Ty ^ 2) := by
    have h3 : 0 ≤ κ * ((p1 - q1 * Ty) * (1 + Tx ^ 2) - (p0 + q0 * Tx) * (1 + Ty ^ 2)) := by
      rw [F3]; positivity
    exact (mul_nonneg_iff_of_pos_left hκ).mp h3
  have hpos : 0 < (1 + Tx ^ 2) * (1 + Ty ^ 2) := by positivity
  have hJ0 : q0 * c - p0 * s = 0 := by
    by_contra hne
    have hJn : q0 * c - p0 * s < 0 := lt_of_le_of_ne hJ hne
    have : s * (q0 * c - p0 * s) * (1 + Tx ^ 2) * (1 + Ty ^ 2) < 0 :=
      mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hs hJn)
        (by positivity)) (by positivity)
    have := mul_nonneg hU hV.le
    linarith
  have hU0 : s * (1 - Tx * Ty) - c * (Tx + Ty) = 0 := by
    have hUV : (s * (1 - Tx * Ty) - c * (Tx + Ty)) *
        (-(q0 * c - p0 * s) * (1 + Tx * Ty) + (p0 * c + q0 * s) * (Tx - Ty)) ≤ 0 := by
      have e0 : s * (q0 * c - p0 * s) * (1 + Tx ^ 2) * (1 + Ty ^ 2) = 0 := by rw [hJ0]; ring
      linarith
    by_contra hne
    have := mul_pos (lt_of_le_of_ne hU (Ne.symm hne)) hV
    linarith
  have hGt0 : (p1 - q1 * Ty) * (1 + Tx ^ 2) - (p0 + q0 * Tx) * (1 + Ty ^ 2) = 0 := by
    rw [F4, hJ0, hU0]; ring
  have hh1 : c * (gK - g1) - s * (1 + gK * g1) = 0 := by
    rw [hU0, mul_zero] at F2
    rcases mul_eq_zero.mp F2.symm with h | h
    · exact absurd h (by positivity)
    · exact h
  have hh2 : 1 + gK ^ 2 - a ^ 2 * (1 + g1 ^ 2) = 0 := by
    rw [hGt0, mul_zero] at F3
    have hG0 : a ^ 2 * (1 + Tx ^ 2) - (1 + Ty ^ 2) = 0 := by
      rcases mul_eq_zero.mp F3.symm with h | h
      · exact absurd h hN.ne'
      · exact h
    rw [hG0, mul_zero] at F1
    rcases mul_eq_zero.mp F1.symm with h | h
    · exact absurd h (by positivity)
    · exact h
  -- the mirror
  have hY : gK * (a * (c - s * g1)) = a * (s + c * g1) := by linear_combination a * hh1
  have hX2 : (a * (c - s * g1)) ^ 2 = 1 := by
    have h5 : (a * (c - s * g1)) ^ 2 * (1 + gK ^ 2) = 1 + gK ^ 2 := by
      linear_combination (a ^ 2 * (1 + g1 ^ 2)) * hcs + (a * (s + c * g1) + gK * (a * (c - s * g1))) * hY - hh2
    have : (0:ℝ) < 1 + gK ^ 2 := by positivity
    exact mul_right_cancel₀ this.ne' (h5.trans (one_mul _).symm)
  rcases sq_eq_one_iff.mp hX2 |>.symm with hX | hX
  · exfalso
    have h' : a * s * g1 = a * c + 1 := by linarith [hX]
    have hg1 : 0 < g1 := by
      by_contra h; push Not at h
      have := mul_nonpos_of_nonneg_of_nonpos (mul_pos ha hs).le h
      linarith [mul_pos ha hc]
    rw [hX] at hY
    have : 0 < a * (s + c * g1) := by positivity
    linarith
  · refine ⟨hX.symm, ?_⟩
    rw [hX] at hY; linarith

set_option maxHeartbeats 4000000 in
/-- The case `J > 0`: the closed cone gives the open cone at the next pair. -/
theorem corePos {c s a p0 q0 κ gK g1 gM g2 p1 q1 : ℝ}
    (hcs : c ^ 2 + s ^ 2 = 1) (hc : 0 < c) (hs : 0 < s) (ha : 0 < a) (hac : a ≤ c)
    (hp1 : p1 = p0 * (c ^ 2 - s ^ 2) + 2 * c * s * q0)
    (hq1 : q1 = q0 * (c ^ 2 - s ^ 2) - 2 * c * s * p0)
    (hq0 : 0 < q0) (hq1n : q1 < 0) (hκ : 0 < κ)
    (L1 : q0 * gK = κ - p0) (L2 : a ^ 2 * q0 * g2 = κ - a ^ 2 * p0)
    (L3 : q1 * gM = κ - p1) (L4 : a ^ 2 * q1 * g1 = κ - a ^ 2 * p1)
    (seg3 : p0 * gK - q0 ≤ a ^ 2 * (p1 * g1 - q1)) (hgK : g1 ≤ gK)
    (h1 : 0 ≤ c * (gK - g1) - s * (1 + gK * g1)) (h2 : 0 ≤ 1 + gK ^ 2 - a ^ 2 * (1 + g1 ^ 2))
    (hJ : 0 < q0 * c - p0 * s) :
    0 < s * (1 + gM * g2) + c * (gM - g2) ∧ 0 < 1 + gM ^ 2 - a ^ 2 * (1 + g2 ^ 2) := by
  have hc1 : c < 1 := by nlinarith
  have ha1 : a < 1 := lt_of_le_of_lt hac hc1
  have hN : 0 < p0 ^ 2 + q0 ^ 2 := by positivity
  have ha0 : a ≠ 0 := ha.ne'
  have hq0' : q0 ≠ 0 := hq0.ne'
  have hq1' : q1 ≠ 0 := hq1n.ne
  have hκ' : κ ≠ 0 := hκ.ne'
  -- rational parametrization of the angle
  obtain ⟨u, hu, ecu, esu⟩ : ∃ u : ℝ, 0 < u ∧ c = (1 - u ^ 2) / (1 + u ^ 2) ∧
      s = 2 * u / (1 + u ^ 2) := by
    refine ⟨s / (1 + c), by positivity, ?_, ?_⟩
    · field_simp; nlinarith
    · field_simp; nlinarith
  have egK : gK = (κ - p0) / q0 := by rw [eq_div_iff hq0']; linarith
  have eg2 : g2 = (κ - a ^ 2 * p0) / (a ^ 2 * q0) := by
    rw [eq_div_iff (by positivity)]; linarith
  have egM : gM = (κ - p1) / q1 := by rw [eq_div_iff hq1']; linarith
  have eg1 : g1 = (κ - a ^ 2 * p1) / (a ^ 2 * q1) := by
    rw [eq_div_iff (mul_ne_zero (pow_ne_zero 2 ha0) hq1')]; linarith
  clear L1 L2 L3 L4
  -- the rotated frame
  have eq0 : q0 = (p0 * c + q0 * s) * s + (q0 * c - p0 * s) * c := by
    linear_combination (-q0) * hcs
  have eq1 : q1 = (q0 * c - p0 * s) * c - (p0 * c + q0 * s) * s := by
    rw [hq1]; ring
  have hP : 0 < p0 * c + q0 * s := by nlinarith
  have hNPJ : p0 ^ 2 + q0 ^ 2 = (p0 * c + q0 * s) ^ 2 + (q0 * c - p0 * s) ^ 2 := by
    linear_combination (-(p0 ^ 2 + q0 ^ 2)) * hcs
  have K1 : a ^ 2 * q0 ^ 2 * q1 ^ 2 * ((1 + gK ^ 2 - a ^ 2 * (1 + g1 ^ 2)) +
      (1 + gM ^ 2 - a ^ 2 * (1 + g2 ^ 2))) =
      -((1 - a ^ 2) * (q0 ^ 2 + q1 ^ 2) * (κ ^ 2 - a ^ 2 * (p0 ^ 2 + q0 ^ 2))) := by idt
  have K2 : a ^ 2 * q0 ^ 2 * q1 ^ 2 * ((1 + gK ^ 2 - a ^ 2 * (1 + g1 ^ 2)) -
      (1 + gM ^ 2 - a ^ 2 * (1 + g2 ^ 2))) =
      4 * s * (q0 * c - p0 * s) * (2 * a ^ 2 * (c ^ 2 * (p0 ^ 2 + q0 ^ 2) + (p0 * c + q0 * s) ^ 2) * κ
        - c * (p0 * c + q0 * s) * (1 + a ^ 2) * (κ ^ 2 + a ^ 2 * (p0 ^ 2 + q0 ^ 2))) := by idt
  have K3 : a ^ 2 * q0 * (-q1) * (s * (1 + gM * g2) + c * (gM - g2)) =
      -s * (κ ^ 2 - a ^ 2 * (p0 ^ 2 + q0 ^ 2)) + (1 - a ^ 2) * κ * (q0 * c - p0 * s) := by idt
  clear egK eg1 egM eg2
  obtain ⟨N, eN⟩ : ∃ N, N = p0 ^ 2 + q0 ^ 2 := ⟨_, rfl⟩
  obtain ⟨P, eP⟩ : ∃ P, P = p0 * c + q0 * s := ⟨_, rfl⟩
  obtain ⟨J, eJ⟩ : ∃ J, J = q0 * c - p0 * s := ⟨_, rfl⟩
  obtain ⟨Qp, eQ⟩ : ∃ Qp, Qp = κ ^ 2 - a ^ 2 * N := ⟨_, rfl⟩
  obtain ⟨E, eE⟩ : ∃ E, E = 2 * a ^ 2 * (c ^ 2 * N + P ^ 2) * κ
      - c * P * (1 + a ^ 2) * (κ ^ 2 + a ^ 2 * N) := ⟨_, rfl⟩
  have D : 4 * (c * P * (1 + a ^ 2)) * (-E) = (2 * (c * P * (1 + a ^ 2)) * κ
      - 2 * a ^ 2 * (c ^ 2 * N + P ^ 2)) ^ 2
      + 4 * a ^ 2 * (P ^ 2 - a ^ 2 * c ^ 2 * N) * (c ^ 2 * N - a ^ 2 * P ^ 2) := by
    rw [eE]; ring
  have PN : P ^ 2 - c ^ 2 * N = q0 * (-q1) := by rw [eP, eN, hq1]; ring
  rw [← eN, ← eP, ← eJ] at hNPJ
  rw [← eP] at hP
  rw [← eN] at hN
  rw [← eJ] at hJ
  rw [← eN, ← eQ] at K1
  rw [← eN, ← eQ, ← eJ] at K3
  rw [← eN, ← eP, ← eJ, ← eE] at K2
  have hac2 : a ^ 2 ≤ c ^ 2 := pow_le_pow_left₀ ha.le hac 2
  have hPN : 0 < P ^ 2 - c ^ 2 * N := by rw [PN]; nlinarith
  have hcN : 0 ≤ c ^ 2 * N := by positivity
  have hm1 : 0 < P ^ 2 - a ^ 2 * c ^ 2 * N := by
    have : a ^ 2 * (c ^ 2 * N) ≤ 1 * (c ^ 2 * N) :=
      mul_le_mul_of_nonneg_right (by nlinarith) hcN
    nlinarith
  have hm2 : 0 < c ^ 2 * N - a ^ 2 * P ^ 2 := by
    have h1' : a ^ 2 * P ^ 2 ≤ c ^ 2 * P ^ 2 := mul_le_mul_of_nonneg_right hac2 (sq_nonneg P)
    have h2' : 0 < c ^ 2 * J ^ 2 := by positivity
    rw [hNPJ]; nlinarith
  have hA : 0 < c * P * (1 + a ^ 2) := by positivity
  have hE : E < 0 := by
    have : 0 < 4 * (c * P * (1 + a ^ 2)) * (-E) := by
      rw [D]; have := mul_pos (mul_pos (by positivity : (0:ℝ) < 4 * a ^ 2) hm1) hm2
      positivity
    have h4 : 0 < 4 * (c * P * (1 + a ^ 2)) := by positivity
    have := (mul_pos_iff_of_pos_left h4).mp this
    linarith
  have hsJE : 4 * s * J * E < 0 := mul_neg_of_pos_of_neg (by positivity) hE
  have hqq : 0 < q0 ^ 2 + q1 ^ 2 := by positivity
  have ha2 : 0 < 1 - a ^ 2 := by nlinarith
  have hpre : 0 < a ^ 2 * q0 ^ 2 * q1 ^ 2 := by positivity
  have hQ : Qp < 0 := by
    have e : 0 ≤ a ^ 2 * q0 ^ 2 * q1 ^ 2 * (1 + gK ^ 2 - a ^ 2 * (1 + g1 ^ 2)) :=
      mul_nonneg hpre.le h2
    by_contra hh; push Not at hh
    have : 0 ≤ (1 - a ^ 2) * (q0 ^ 2 + q1 ^ 2) * Qp := by positivity
    linarith
  have hQ' : 0 < (1 - a ^ 2) * (q0 ^ 2 + q1 ^ 2) * (-Qp) :=
    mul_pos (mul_pos ha2 hqq) (by linarith)
  refine ⟨?_, ?_⟩
  · have h4 : 0 < a ^ 2 * q0 * (-q1) := by
      have : 0 < -q1 := by linarith
      positivity
    have : 0 < a ^ 2 * q0 * (-q1) * (s * (1 + gM * g2) + c * (gM - g2)) := by
      rw [K3]; have := mul_pos (mul_pos ha2 hκ) hJ
      have := mul_pos hs (by linarith : 0 < -Qp)
      linarith
    exact (mul_pos_iff_of_pos_left h4).mp this
  · have : 0 < a ^ 2 * q0 ^ 2 * q1 ^ 2 * (1 + gM ^ 2 - a ^ 2 * (1 + g2 ^ 2)) := by
      linarith
    exact (mul_pos_iff_of_pos_left hpre).mp this


/-- The real one-edge statement: the closed cone at `(x, y)` gives the open cone at `(x', y')`,
or the mirror `K = a·η·x`. -/
theorem core {c s a p0 q0 κ gK g1 gM g2 p1 q1 : ℝ}
    (hcs : c ^ 2 + s ^ 2 = 1) (hc : 0 < c) (hs : 0 < s) (ha : 0 < a) (hac : a ≤ c)
    (hp1 : p1 = p0 * (c ^ 2 - s ^ 2) + 2 * c * s * q0)
    (hq1 : q1 = q0 * (c ^ 2 - s ^ 2) - 2 * c * s * p0)
    (hq0 : 0 < q0) (hq1n : q1 < 0) (hκ : 0 < κ)
    (L1 : q0 * gK = κ - p0) (L2 : a ^ 2 * q0 * g2 = κ - a ^ 2 * p0)
    (L3 : q1 * gM = κ - p1) (L4 : a ^ 2 * q1 * g1 = κ - a ^ 2 * p1)
    (seg3 : p0 * gK - q0 ≤ a ^ 2 * (p1 * g1 - q1)) (hgK : g1 ≤ gK)
    (h1 : 0 ≤ c * (gK - g1) - s * (1 + gK * g1)) (h2 : 0 ≤ 1 + gK ^ 2 - a ^ 2 * (1 + g1 ^ 2)) :
    (0 < s * (1 + gM * g2) + c * (gM - g2) ∧ 0 < 1 + gM ^ 2 - a ^ 2 * (1 + g2 ^ 2)) ∨
      (1 = a * (c - s * g1) ∧ gK = a * (s + c * g1)) := by
  rcases le_or_gt (q0 * c - p0 * s) 0 with hJ | hJ
  · exact Or.inr (coreNeg hcs hc hs ha hac hp1 hq1 hq0 hq1n hκ L1 L2 L3 L4 seg3 hgK h1 h2 hJ)
  · exact Or.inl (corePos hcs hc hs ha hac hp1 hq1 hq0 hq1n hκ L1 L2 L3 L4 seg3 hgK h1 h2 hJ)

/-- The real frame: the edge line is `Re = 1`, `x ↦ 1 + i g1`, `x' ↦ 1 + i g2`, the contact points
`K ↦ 1 + i gK`, `M ↦ 1 + i gM`, and the second edge is carried onto the segment from `ω·M` to `K`. -/
theorem frame {c s a g1 g2 gK gM t1 s1 s2 t2 : ℝ}
    (hcs : c ^ 2 + s ^ 2 = 1) (hc : 0 < c) (hs : 0 < s) (ha : 0 < a) (hac : a ≤ c)
    (hg : g1 < g2) (ht1 : 0 ≤ t1) (ht1' : t1 ≤ 1) (hs1 : 0 ≤ s1) (hs2 : s2 ≤ 1)
    (egK : gK = g1 + t1 * (g2 - g1)) (egM : gM = g1 + s1 * (g2 - g1))
    (hκ : 0 < (2 * c * s + (c ^ 2 - s ^ 2) * gM) - gK * ((c ^ 2 - s ^ 2) - 2 * c * s * gM))
    (E1 : a ^ 2 = ((c ^ 2 - s ^ 2) - 2 * c * s * gM) + t2 * (1 - ((c ^ 2 - s ^ 2) - 2 * c * s * gM)))
    (E2 : a ^ 2 * g2 = (2 * c * s + (c ^ 2 - s ^ 2) * gM) + t2 * (gK - (2 * c * s + (c ^ 2 - s ^ 2) * gM)))
    (E3 : a ^ 2 * ((c ^ 2 - s ^ 2) - 2 * c * s * g1) =
      ((c ^ 2 - s ^ 2) - 2 * c * s * gM) + s2 * (1 - ((c ^ 2 - s ^ 2) - 2 * c * s * gM)))
    (E4 : a ^ 2 * (2 * c * s + (c ^ 2 - s ^ 2) * g1) =
      (2 * c * s + (c ^ 2 - s ^ 2) * gM) + s2 * (gK - (2 * c * s + (c ^ 2 - s ^ 2) * gM)))
    (h1 : 0 ≤ c * (gK - g1) - s * (1 + gK * g1)) (h2 : 0 ≤ 1 + gK ^ 2 - a ^ 2 * (1 + g1 ^ 2)) :
    (0 < s * (1 + gM * g2) + c * (gM - g2) ∧ 0 < 1 + gM ^ 2 - a ^ 2 * (1 + g2 ^ 2)) ∨
      (1 = a * (c - s * g1) ∧ gK = a * (s + c * g1)) := by
  obtain ⟨mr, emr⟩ : ∃ mr, mr = (c ^ 2 - s ^ 2) - 2 * c * s * gM := ⟨_, rfl⟩
  obtain ⟨mi, emi⟩ : ∃ mi, mi = 2 * c * s + (c ^ 2 - s ^ 2) * gM := ⟨_, rfl⟩
  rw [← emr] at hκ E1 E3
  rw [← emi] at hκ E2 E4
  have hc1 : c < 1 := by nlinarith
  have ha1 : a < 1 := lt_of_le_of_lt hac hc1
  have ha2 : 0 < 1 - a ^ 2 := by nlinarith
  set p0 := mi - gK with ep0
  set q0 := 1 - mr with eq0
  set κ := mi - gK * mr with eκ
  set p1 := p0 * (c ^ 2 - s ^ 2) + 2 * c * s * q0 with ep1
  set q1 := q0 * (c ^ 2 - s ^ 2) - 2 * c * s * p0 with eq1
  have L1 : q0 * gK = κ - p0 := by ring
  have L2 : a ^ 2 * q0 * g2 = κ - a ^ 2 * p0 := by
    linear_combination p0 * E1 + q0 * E2
  have L3 : q1 * gM = κ - p1 := by
    simp only [ep1, eq1, eκ, ep0, eq0]; rw [emr, emi]; ring
  have L4 : a ^ 2 * q1 * g1 = κ - a ^ 2 * p1 := by
    linear_combination p0 * E3 + q0 * E4
  have seg3 : p0 * gK - q0 ≤ a ^ 2 * (p1 * g1 - q1) := by
    have e : a ^ 2 * (p1 * g1 - q1) - (p0 * gK - q0) =
        (1 - s2) * ((mr - 1) ^ 2 + (mi - gK) ^ 2) := by
      linear_combination p0 * E4 - q0 * E3
    have : 0 ≤ (1 - s2) * ((mr - 1) ^ 2 + (mi - gK) ^ 2) :=
      mul_nonneg (by linarith) (by positivity)
    linarith
  have hgK : g1 ≤ gK := by
    have : gK - g1 = t1 * (g2 - g1) := by rw [egK]; ring
    have := mul_nonneg ht1 (sub_nonneg.2 hg.le)
    linarith
  have hq0 : 0 < q0 := by
    have e : a ^ 2 * q0 * (g2 - gK) = κ * (1 - a ^ 2) := by linear_combination L2 - a ^ 2 * L1
    have hd : 0 ≤ g2 - gK := by
      have : g2 - gK = (1 - t1) * (g2 - g1) := by rw [egK]; ring
      rw [this]; exact mul_nonneg (by linarith) (by linarith)
    by_contra hh; push Not at hh
    have : a ^ 2 * q0 * (g2 - gK) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg a) hh) hd
    linarith [mul_pos hκ ha2]
  have hq1 : q1 < 0 := by
    have e : a ^ 2 * q1 * (gM - g1) = -(κ * (1 - a ^ 2)) := by
      linear_combination a ^ 2 * L3 - L4
    have hd : 0 ≤ gM - g1 := by
      have : gM - g1 = s1 * (g2 - g1) := by rw [egM]; ring
      rw [this]; exact mul_nonneg hs1 (by linarith)
    by_contra hh; push Not at hh
    have : 0 ≤ a ^ 2 * q1 * (gM - g1) := by positivity
    linarith [mul_pos hκ ha2]
  exact core hcs hc hs ha hac rfl rfl hq0 hq1 hκ L1 L2 L3 L4 seg3 hgK h1 h2

open Complex ComplexConjugate
open ObeliskV6.Analysis.Information.MemoryBisector
open ObeliskV6.Analysis.Information.MemoryBisectorCone

variable {k : ℕ}

/-- **The positive cone of `EdgeCone`** for `0 < a ≤ Re η`: in the frame `L = i·(x' − x)‾ / Im(x̄·x')`
the edge line is `Re = 1`, and `frame` applies. -/
theorem edgeCone_pos {a : ℝ} {η : ℂ} (ha : 0 < a) (hη1 : normSq η = 1) (hηs : 0 < η.im)
    (hac : a ≤ η.re) {x x' y y' : ℂ}
    (C1 : ∃ s : ℝ, 0 ≤ s ∧ s ≤ 1 ∧ (a : ℂ) * conj y' = x + s * (x' - x))
    (C2 : ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ (a : ℂ) * η ^ 2 * conj y = x + t * (x' - x))
    (C3 : ∃ s : ℝ, 0 ≤ s ∧ s ≤ 1 ∧ (a : ℂ) * conj x = y' + s * (y - y'))
    (C4 : ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ (a : ℂ) * η ^ 2 * conj x' = y' + t * (y - y'))
    (hx : 0 < (conj x * x').im) (hy : 0 < (conj y' * y).im) (hne : y ≠ η * conj x)
    (h2 : 0 ≤ normSq y - normSq x) (h1 : 0 ≤ (η * conj y * conj x).im) :
    0 < normSq y' - normSq x' ∧ 0 < (η * conj y' * conj x').im := by
  obtain ⟨s1, hs10, hs11, eC1⟩ := C1
  obtain ⟨t1, ht10, ht11, eC2⟩ := C2
  obtain ⟨s2, hs20, hs21, eC3⟩ := C3
  obtain ⟨t2, ht20, ht21, eC4⟩ := C4
  obtain ⟨c, s, hη, ec, es⟩ : ∃ c s : ℝ, η = c + s * I ∧ c = η.re ∧ s = η.im :=
    ⟨η.re, η.im, (re_add_im η).symm, rfl, rfl⟩
  rw [← ec] at hac
  rw [← es] at hηs
  have hcs : c ^ 2 + s ^ 2 = 1 := by
    rw [normSq_apply, ← ec, ← es] at hη1; linear_combination hη1
  have hηη : conj η * η = 1 := by
    rw [← normSq_eq_conj_mul_self, hη1]; simp
  have hc : 0 < c := lt_of_lt_of_le ha hac
  -- the frame
  set D := (conj x * x').im with eD
  have hD : D ≠ 0 := hx.ne'
  set L : ℂ := ((D⁻¹ : ℝ) : ℂ) * (I * conj (x' - x)) with eL
  have key : ∀ t : ℝ, (I * conj (x' - x) * (x + t * (x' - x))).re = D := by
    intro t
    simp only [eD, mul_re, mul_im, I_re, I_im, conj_re, conj_im, add_re, add_im, sub_re, sub_im,
      ofReal_re, ofReal_im]
    ring
  have hLre : ∀ t : ℝ, (L * (x + t * (x' - x))).re = 1 := by
    intro t
    rw [eL, mul_assoc, re_ofReal_mul, key, inv_mul_cancel₀ hD]
  set g1 := (L * x).im with eg1
  set g2 := (L * x').im with eg2
  have hLx : L * x = 1 + g1 * I := by
    apply Complex.ext
    · simpa using hLre 0
    · simp [eg1]
  have hLx' : L * x' = 1 + g2 * I := by
    apply Complex.ext
    · simpa using hLre 1
    · simp [eg2]
  have hxx : x' - x ≠ 0 := by
    intro h
    have : x' = x := sub_eq_zero.mp h
    rw [this, ← normSq_eq_conj_mul_self] at eD
    simp at eD
    exact hD eD
  have hg : g1 < g2 := by
    have e : g2 - g1 = D⁻¹ * normSq (x' - x) := by
      have : g2 - g1 = (L * (x' - x)).im := by rw [eg1, eg2, mul_sub, sub_im]
      rw [this, eL, mul_assoc, im_ofReal_mul]
      congr 1
      simp only [normSq_apply, mul_re, mul_im, I_re, I_im, conj_re, conj_im, sub_re, sub_im]
      ring
    have : 0 < D⁻¹ * normSq (x' - x) := mul_pos (inv_pos.mpr hx) (normSq_pos.mpr hxx)
    linarith
  have hLt : ∀ t : ℝ, L * (x + t * (x' - x)) = 1 + (g1 + t * (g2 - g1)) * I := by
    intro t
    have : L * (x + t * (x' - x)) = L * x + t * (L * x' - L * x) := by ring
    rw [this, hLx, hLx']; ring
  set gK := g1 + t1 * (g2 - g1) with egK
  set gM := g1 + s1 * (g2 - g1) with egM
  have hK : L * ((a : ℂ) * η ^ 2 * conj y) = 1 + gK * I := by rw [eC2, hLt, egK]; push_cast; ring
  have hM : L * ((a : ℂ) * conj y') = 1 + gM * I := by rw [eC1, hLt, egM]; push_cast; ring
  have e3c : (a : ℂ) * x = conj y' + s2 * (conj y - conj y') := by
    have := congrArg conj eC3
    simpa [map_add, map_mul, map_sub, conj_ofReal] using this
  have e4c : (a : ℂ) * conj η ^ 2 * x' = conj y' + t2 * (conj y - conj y') := by
    have := congrArg conj eC4
    simpa [map_add, map_mul, map_sub, conj_ofReal, map_pow] using this
  have P1 : (a : ℂ) ^ 2 * η ^ 2 * (1 + g1 * I) =
      η ^ 2 * (1 + gM * I) + s2 * ((1 + gK * I) - η ^ 2 * (1 + gM * I)) := by
    linear_combination (L * a * η ^ 2) * e3c - a ^ 2 * η ^ 2 * hLx + η ^ 2 * hM + s2 * hK
      - s2 * η ^ 2 * hM
  have P2 : (a : ℂ) ^ 2 * (1 + g2 * I) =
      η ^ 2 * (1 + gM * I) + t2 * ((1 + gK * I) - η ^ 2 * (1 + gM * I)) := by
    linear_combination (L * a * η ^ 2) * e4c - a ^ 2 * hLx' + η ^ 2 * hM + t2 * hK
      - t2 * η ^ 2 * hM - a ^ 2 * (L * x') * (conj η * η + 1) * hηη
  have hL0 : L ≠ 0 := by
    rw [eL]
    refine mul_ne_zero (by exact_mod_cast inv_ne_zero hD) (mul_ne_zero I_ne_zero ?_)
    rwa [map_ne_zero]
  have hLn : 0 < normSq L := normSq_pos.mpr hL0
  have hM' : L * ((a : ℂ) * η ^ 2 * conj y') = η ^ 2 * (1 + gM * I) := by
    rw [← hM]; ring
  -- the real contact relations
  rw [hη] at P1 P2
  have E1 : a ^ 2 = ((c ^ 2 - s ^ 2) - 2 * c * s * gM) +
      t2 * (1 - ((c ^ 2 - s ^ 2) - 2 * c * s * gM)) := by
    have := congrArg re P2
    simp [pow_two, mul_re, mul_im] at this
    linear_combination this
  have E2 : a ^ 2 * g2 = (2 * c * s + (c ^ 2 - s ^ 2) * gM) +
      t2 * (gK - (2 * c * s + (c ^ 2 - s ^ 2) * gM)) := by
    have := congrArg im P2
    simp [pow_two, mul_re, mul_im] at this
    linear_combination this
  have E3 : a ^ 2 * ((c ^ 2 - s ^ 2) - 2 * c * s * g1) =
      ((c ^ 2 - s ^ 2) - 2 * c * s * gM) + s2 * (1 - ((c ^ 2 - s ^ 2) - 2 * c * s * gM)) := by
    have := congrArg re P1
    simp [pow_two, mul_re, mul_im] at this
    linear_combination this
  have E4 : a ^ 2 * (2 * c * s + (c ^ 2 - s ^ 2) * g1) =
      (2 * c * s + (c ^ 2 - s ^ 2) * gM) + s2 * (gK - (2 * c * s + (c ^ 2 - s ^ 2) * gM)) := by
    have := congrArg im P1
    simp [pow_two, mul_re, mul_im] at this
    linear_combination this
  -- the line through the partner edge
  have hκ : 0 < (2 * c * s + (c ^ 2 - s ^ 2) * gM) - gK * ((c ^ 2 - s ^ 2) - 2 * c * s * gM) := by
    have Z0 : conj (L * ((a : ℂ) * η ^ 2 * conj y)) * (L * ((a : ℂ) * η ^ 2 * conj y')) =
        ((normSq L * a ^ 2 : ℝ) : ℂ) * (conj y' * y) := by
      push_cast
      rw [normSq_eq_conj_mul_self]
      simp only [map_mul, map_pow, conj_ofReal, Complex.conj_conj]
      linear_combination (a ^ 2 * conj L * L * y * conj y' * (conj η * η + 1)) * hηη
    have e : (conj (1 + gK * I) * (((c : ℂ) + s * I) ^ 2 * (1 + gM * I))).im =
        (2 * c * s + (c ^ 2 - s ^ 2) * gM) - gK * ((c ^ 2 - s ^ 2) - 2 * c * s * gM) := by
      simp [pow_two, mul_re, mul_im]; ring
    rw [← hη, ← hK, ← hM', Z0, im_ofReal_mul] at e
    rw [← e]; exact mul_pos (mul_pos hLn (by positivity)) hy
  -- the hypotheses
  have H1 : 0 ≤ c * (gK - g1) - s * (1 + gK * g1) := by
    have Z1 : conj η * conj (L * x) * (L * ((a : ℂ) * η ^ 2 * conj y)) =
        ((normSq L * a : ℝ) : ℂ) * (η * conj y * conj x) := by
      push_cast
      rw [normSq_eq_conj_mul_self]
      simp only [map_mul]
      linear_combination (a * conj L * L * η * conj x * conj y) * hηη
    have e : (conj ((c : ℂ) + s * I) * conj (1 + g1 * I) * (1 + gK * I)).im =
        c * (gK - g1) - s * (1 + gK * g1) := by
      simp [mul_re, mul_im]; ring
    rw [← hη, ← hLx, ← hK, Z1, im_ofReal_mul] at e
    rw [← e]; exact mul_nonneg (mul_nonneg hLn.le ha.le) h1
  have nrm : ∀ g : ℝ, normSq (1 + g * I) = 1 + g ^ 2 := by
    intro g; simp [normSq_apply]; ring
  have hηn : normSq (η ^ 2) = 1 := by rw [map_pow, hη1, one_pow]
  have H2 : 0 ≤ 1 + gK ^ 2 - a ^ 2 * (1 + g1 ^ 2) := by
    have e : 1 + gK ^ 2 - a ^ 2 * (1 + g1 ^ 2) = normSq L * a ^ 2 * (normSq y - normSq x) := by
      rw [← nrm, ← nrm, ← hK, ← hLx]
      simp only [normSq_mul, normSq_ofReal, hηn, normSq_conj]
      ring
    rw [e]; exact mul_nonneg (by positivity) h2
  rcases frame hcs hc hηs ha hac hg ht10 ht11 hs10 hs21 rfl rfl hκ E1 E2 E3 E4 H1 H2 with
    ⟨G1, G2⟩ | ⟨m1, m2⟩
  · constructor
    · have e : 1 + gM ^ 2 - a ^ 2 * (1 + g2 ^ 2) = normSq L * a ^ 2 * (normSq y' - normSq x') := by
        rw [← nrm, ← nrm, ← hM, ← hLx']
        simp only [normSq_mul, normSq_ofReal, normSq_conj]
        ring
      rw [e] at G2
      exact (mul_pos_iff_of_pos_left (by positivity)).mp G2
    · have Z2 : η * conj (L * x') * (L * ((a : ℂ) * conj y')) =
          ((normSq L * a : ℝ) : ℂ) * (η * conj y' * conj x') := by
        push_cast
        rw [normSq_eq_conj_mul_self]
        simp only [map_mul]
        ring
      have e : (((c : ℂ) + s * I) * conj (1 + g2 * I) * (1 + gM * I)).im =
          s * (1 + gM * g2) + c * (gM - g2) := by
        simp [mul_re, mul_im]; ring
      rw [← hη, ← hLx', ← hM, Z2, im_ofReal_mul] at e
      rw [← e] at G1
      exact (mul_pos_iff_of_pos_left (mul_pos hLn ha)).mp G1
  · exfalso
    have hmir : (1 : ℂ) + gK * I = a * η * (1 + g1 * I) := by
      rw [hη]; apply Complex.ext <;> simp <;> linarith
    have e : L * ((a : ℂ) * η * (η * conj y - x)) = 0 := by
      linear_combination hK - (a * η) * hLx + hmir
    have hη0 : η ≠ 0 := by
      intro h; rw [h, map_zero] at hη1; exact zero_ne_one hη1
    have ha0 : (a : ℂ) ≠ 0 := by exact_mod_cast ha.ne'
    have e2 : η * conj y = x := by
      have := (mul_eq_zero.mp e).resolve_left hL0
      have := (mul_eq_zero.mp this).resolve_left (mul_ne_zero ha0 hη0)
      exact sub_eq_zero.mp this
    have hc' : conj η * y = conj x := by
      have := congrArg conj e2
      simpa [map_mul] using this
    exact hne (by linear_combination η * hc' - y * hηη)

/-- **The negative cone of `EdgeCone`**, from the positive one by the swap `x ↦ η·ȳ`, `y ↦ η·x̄`. -/
theorem edgeCone_neg {a : ℝ} {η : ℂ} (ha : 0 < a) (hη1 : normSq η = 1) (hηs : 0 < η.im)
    (hac : a ≤ η.re) {x x' y y' : ℂ}
    (C1 : ∃ s : ℝ, 0 ≤ s ∧ s ≤ 1 ∧ (a : ℂ) * conj y' = x + s * (x' - x))
    (C2 : ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ (a : ℂ) * η ^ 2 * conj y = x + t * (x' - x))
    (C3 : ∃ s : ℝ, 0 ≤ s ∧ s ≤ 1 ∧ (a : ℂ) * conj x = y' + s * (y - y'))
    (C4 : ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ (a : ℂ) * η ^ 2 * conj x' = y' + t * (y - y'))
    (hx : 0 < (conj x * x').im) (hy : 0 < (conj y' * y).im) (hne : y ≠ η * conj x)
    (h2 : normSq y - normSq x ≤ 0) (h1 : (η * conj y * conj x).im ≤ 0) :
    normSq y' - normSq x' < 0 ∧ (η * conj y' * conj x').im < 0 := by
  obtain ⟨s1, hs10, hs11, eC1⟩ := C1
  obtain ⟨t1, ht10, ht11, eC2⟩ := C2
  obtain ⟨s2, hs20, hs21, eC3⟩ := C3
  obtain ⟨t2, ht20, ht21, eC4⟩ := C4
  have hηη : conj η * η = 1 := by
    rw [← normSq_eq_conj_mul_self, hη1]; simp
  have c1 := congrArg conj eC1
  have c2 := congrArg conj eC2
  have c3 := congrArg conj eC3
  have c4 := congrArg conj eC4
  simp only [map_add, map_mul, map_sub, map_pow, conj_ofReal, Complex.conj_conj] at c1 c2 c3 c4
  have hn : ∀ z : ℂ, normSq (η * z) = normSq z := by
    intro z; rw [normSq_mul, hη1, one_mul]
  obtain ⟨P, Q⟩ := edgeCone_pos (x := η * conj y) (x' := η * conj y') (y := η * conj x)
    (y' := η * conj x') ha hη1 hηs hac
    ⟨1 - t2, by linarith, by linarith, by
      simp only [map_mul, Complex.conj_conj]; push_cast
      linear_combination η * c4 - (a * conj η * x') * hηη⟩
    ⟨1 - s2, by linarith, by linarith, by
      simp only [map_mul, Complex.conj_conj]; push_cast
      linear_combination η * c3 + (a * η * x) * hηη⟩
    ⟨1 - t1, by linarith, by linarith, by
      simp only [map_mul, Complex.conj_conj]; push_cast
      linear_combination η * c2 - (a * conj η * y) * hηη⟩
    ⟨1 - s1, by linarith, by linarith, by
      simp only [map_mul, Complex.conj_conj]; push_cast
      linear_combination η * c1 + (a * η * y') * hηη⟩
    (by
      have : conj (η * conj y) * (η * conj y') = (conj η * η) * (conj y' * y) := by
        simp only [map_mul, Complex.conj_conj]; ring
      rw [this, hηη, one_mul]; exact hy)
    (by
      have : conj (η * conj x') * (η * conj x) = (conj η * η) * (conj x * x') := by
        simp only [map_mul, Complex.conj_conj]; ring
      rw [this, hηη, one_mul]; exact hx)
    (by
      intro h; apply hne
      simp only [map_mul, Complex.conj_conj] at h
      linear_combination -h - y * hηη)
    (by rw [hn, hn, normSq_conj, normSq_conj]; linarith)
    (by
      have : η * conj (η * conj x) * conj (η * conj y) = conj (η * conj y * conj x) +
          (conj η * η - 1) * (conj η * x * y) := by
        simp only [map_mul, Complex.conj_conj]; ring
      rw [this, hηη]; simp only [sub_self, zero_mul, add_zero, conj_im]; linarith)
  constructor
  · rw [hn, hn, normSq_conj, normSq_conj] at P; linarith
  · have : η * conj (η * conj x') * conj (η * conj y') = conj (η * conj y' * conj x') +
        (conj η * η - 1) * (conj η * x' * y') := by
      simp only [map_mul, Complex.conj_conj]; ring
    rw [this, hηη] at Q; simp only [sub_self, zero_mul, add_zero, conj_im] at Q; linarith

/-- **`EdgeCone a η` holds for `0 < a ≤ Re η`.** -/
theorem edgeCone_of_le {a : ℝ} {η : ℂ} (ha : 0 < a) (hη1 : normSq η = 1) (hηs : 0 < η.im)
    (hac : a ≤ η.re) : EdgeCone a η := by
  intro x x' y y' C1 C2 C3 C4 hx hy hne
  exact ⟨edgeCone_pos ha hη1 hηs hac C1 C2 C3 C4 hx hy hne,
    edgeCone_neg ha hη1 hηs hac C1 C2 C3 C4 hx hy hne⟩

/-- **Bisector symmetry for `0 < a ≤ cos ψ`**: bisector contact with the contact points on the edges
and every edge turning counter-clockwise gives the regular polygon, an orbit of one rotation `ρ`
with `ρ ^ k = 1`, `|ρ| = 1`, `a²(1 + Re(ρ·η̄²)) = 1 + Re ρ`. -/
theorem bisector_regular_of_le [NeZero k] {v p : ZMod k → ℂ} {c : ZMod k} {a : ℝ} {η : ℂ}
    (h : BisectorContact v p c a (η ^ 2)) (hon : OnEdges v c a (η ^ 2))
    (ha : 0 < a) (hη : normSq η = 1) (hηs : 0 < η.im) (hac : a ≤ η.re)
    (ccw : ∀ i, 0 < (conj (v i) * v (i + 1)).im) :
    ∃ ρ : ℂ, (∀ i, v (i + 1) = ρ * v i) ∧ ρ ^ k = 1 ∧ normSq ρ = 1 ∧
      a ^ 2 * (1 + (ρ * conj (η ^ 2)).re) = 1 + ρ.re :=
  bisector_regular_of_edgeCone h hon (edgeCone_of_le ha hη hηs hac) ha.ne' hη hηs.ne' ccw

end ObeliskV6.Analysis.Information.MemoryBisectorEdge
