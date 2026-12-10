import ObeliskV6.Bridges.FlowShadow
import ObeliskV6.Forms.PortCrossRatio

/-!
# Join: which readings see a flow as divisible, decided by the cross-ratio with the ports

Lean core only, rational arithmetic. Continues `Bridges.FlowShadow`. A *reading* is the basis in
which a flow's matrix is written; write `A = [[a, b], [c, −a]]` in it, so the reading's two
directions are `e₀ = (1, 0)` and `e₁ = (0, 1)`, and `F` is the fixed-direction quadratic of `A`
(`Traceless.fixPoly`), with `F(e₀) = c` and `F(e₁) = −b`.

**The one number.** For a flow point `M = p I + q A` on the conic `p² − s q² = 1`,

  `perm M = M₀₀ M₁₁ + M₀₁ M₁₀ = 1 − 2 q² F(e₀) F(e₁)`  (`perm_flow`).

The shadow of `M` (entries squared, columns normalised) has determinant
`det M · perm M / (n₀ n₁)` (`shadow_det`): it is singular exactly when `perm M = 0`
(`shadow_singular_of_perm`, `shadow_regular_of_perm`). A singular 2 × 2 stochastic table has two
equal columns, and no table joins it to one with distinct columns.

**Proved.**
* `never_singular`: if `F(e₀) F(e₁) ≤ 0` (the ports separate the two reading directions, or one of
  them is a port), `perm M ≥ 1` at every point of the flow: the shadow never collapses.
* `singular_exactly_at`: if `F(e₀) F(e₁) > 0` (both reading directions on one side of the ports),
  the shadow is singular exactly at `q² = 1/(2 F(e₀) F(e₁))`; and `fails_across`: from that point
  to any point where it is not singular, **no table at all** joins the shadows. So the shadow
  process is indivisible as soon as the flow passes that point.
* `sign_is_cross_ratio`: when `A` has rational ports `P`, `Q` (`A = portElt P Q`),
  `F(e₀) F(e₁) = χ · ([e₀, Q][e₁, P])²` with `χ = crossRatio e₀ e₁ P Q`, the cross-ratio of the four
  directions. So the reading sees the shadow collapse exactly when `χ > 0`, and never when `χ < 0`.
* The three parts: **exterior** collapses exactly for readings with `χ > 0`, at a point the flow
  reaches (`exterior_reached`); **boundary** (`F = λℓ²`) collapses for every reading off its port
  and never for a reading through it (`boundary_reading`); **interior** collapses in every reading
  (`interior_reached`: `F(e₀) F(e₁) = −bc > 0` always, and the point `q² = 1/(−2bc)`,
  `p² = (a² − bc)/(−2bc)` is on the flow before its half turn).
So a reading never sees the shadow collapse when the ports separate its two directions or one of
them is a port (`never_singular`); when both directions lie on one side, the shadow collapses at
exactly one value of `q²`, and from a collapsed point no table joins to any later uncollapsed point
(`fails_across`). Divisibility itself is `Bridges.ReadingDivides`: for `F(e₀) F(e₁) ≤ 0` the shadow
process along the flow is divisible (`separated_divisible`), and for `F(e₀) F(e₁) > 0` with a
rational collapse point the process through it is indivisible (`one_sided_indivisible`,
`one_sided_flow_indivisible`). The exact certificate `engine/dynamics/reading_shadow.py` checks the
same over rational readings of all three parts.

**Prior work.** That the squared-entry (unistochastic) shadow of a unitary or orthogonal evolution
is in general an indivisible stochastic process, with the rotation's shadow collapsing at the eighth
turn, is in Barandes, "The stochastic-quantum correspondence" (arXiv:2302.10778) and "The
stochastic-quantum theorem" (arXiv:2309.03085), and Pimenta, "Divisible and indivisible
stochastic-quantum dynamics" (arXiv:2505.08785); the 2 × 2 embedding question goes back to Kingman
(Z. Wahrscheinlichkeitstheorie 1, 1962). What this module adds is the permanent identity
`perm M = 1 − 2 q² F(e₀) F(e₁)` for every flow, not only orthogonal ones, and the decision of which
readings collapse, and when, by the sign of the cross-ratio of the reading directions against the
ports.
-/

namespace ObeliskV6.Bridges.ReadingShadow

open Obelisk Obelisk.Readings.CellPermanent Obelisk.Readings.ProductChannel Obelisk.Readings.Dynamics
open ObeliskV6.Forms.HarmonicQuadruple (M2 bracket)
open ObeliskV6.Forms.Traceless
open ObeliskV6.Bridges.FlowShadow

/-- The permanent of a 2 × 2 matrix. -/
def perm (M : M2 Rat) : Rat := M.a * M.d + M.b * M.c

theorem fix_e0 (A : Traceless) : A.fixPoly 1 0 = A.c := by
  simp only [Traceless.fixPoly]; grind

theorem fix_e1 (A : Traceless) : A.fixPoly 0 1 = -A.b := by
  simp only [Traceless.fixPoly]; grind

/-- **The one number**: `perm (p I + q A) = (p² − s q²) − 2 q² F(e₀) F(e₁)`. -/
theorem perm_flow (A : Traceless) (p q : Rat) :
    perm (flow A p q) = (p * p - A.sq * q * q) - 2 * (q * q) * (A.fixPoly 1 0 * A.fixPoly 0 1) := by
  rw [fix_e0, fix_e1]; simp only [perm, flow, Traceless.sq]; grind

theorem perm_flow_conic (A : Traceless) (p q : Rat) (h : p * p - A.sq * q * q = 1) :
    perm (flow A p q) = 1 - 2 * (q * q) * (A.fixPoly 1 0 * A.fixPoly 0 1) := by
  rw [perm_flow, h]

private theorem sq_nonneg' (u : Rat) : 0 ≤ u * u := by
  by_cases h : 0 ≤ u
  · exact Rat.mul_nonneg h h
  · have h' : 0 ≤ -u := by grind
    have := Rat.mul_nonneg h' h'
    grind

/-- **Separated readings never collapse**: `F(e₀) F(e₁) ≤ 0` gives `perm ≥ 1` along the flow. -/
theorem never_singular (A : Traceless) (hF : A.fixPoly 1 0 * A.fixPoly 0 1 ≤ 0) (p q : Rat)
    (h : p * p - A.sq * q * q = 1) : 1 ≤ perm (flow A p q) := by
  rw [perm_flow_conic A p q h]
  have := Rat.mul_nonneg (sq_nonneg' q) (show 0 ≤ -(A.fixPoly 1 0 * A.fixPoly 0 1) by grind)
  grind

/-- **One-sided readings collapse at exactly one value of `q²`.** -/
theorem singular_exactly_at (A : Traceless) (p q : Rat) (h : p * p - A.sq * q * q = 1) :
    perm (flow A p q) = 0 ↔ 2 * (q * q) * (A.fixPoly 1 0 * A.fixPoly 0 1) = 1 := by
  rw [perm_flow_conic A p q h]; constructor <;> intro h' <;> grind

/-! ## The shadow is singular exactly when the permanent vanishes -/

private theorem inv_cancel' {D : Rat} (h : D ≠ 0) : D * D⁻¹ = 1 := Rat.mul_inv_cancel D h

/-- Column norms of an invertible matrix are nonzero. -/
theorem colNorm_ne (M : M2 Rat) (hM : det M ≠ 0) (j : Nat) (hj : j < 2) : colNorm M j ≠ 0 := by
  have := (shadowM_stochastic M hM).2 j hj
  intro h0
  simp only [sumTo, shadowM, h0] at this
  have hz : (0 : Rat)⁻¹ = 0 := Rat.inv_zero
  rw [hz] at this
  grind

/-- **Equal columns when the permanent vanishes.** -/
theorem shadow_singular_of_perm (M : M2 Rat) (hM : det M ≠ 0) (hp : perm M = 0) :
    shadowM M 0 0 = shadowM M 0 1 ∧ shadowM M 1 0 = shadowM M 1 1 := by
  have n0 := colNorm_ne M hM 0 (by omega)
  have n1 := colNorm_ne M hM 1 (by omega)
  have i0 := inv_cancel' n0
  have i1 := inv_cancel' n1
  have d0 : colNorm M 0 = M.a * M.a + M.c * M.c := rfl
  have d1 : colNorm M 1 = M.b * M.b + M.d * M.d := rfl
  simp only [perm] at hp
  have key : M.a * M.a * (M.b * M.b + M.d * M.d) = M.b * M.b * (M.a * M.a + M.c * M.c) := by
    have e : M.a * M.d = -(M.b * M.c) := by grind
    have e2 : (M.a * M.d) * (M.a * M.d) = (M.b * M.c) * (M.b * M.c) := by rw [e]; grind
    grind
  have key' : M.c * M.c * (M.b * M.b + M.d * M.d) = M.d * M.d * (M.a * M.a + M.c * M.c) := by
    have e : M.a * M.d = -(M.b * M.c) := by grind
    have e2 : (M.a * M.d) * (M.a * M.d) = (M.b * M.c) * (M.b * M.c) := by rw [e]; grind
    grind
  have s00 : shadowM M 0 0 = M.a * M.a * (colNorm M 0)⁻¹ := rfl
  have s01 : shadowM M 0 1 = M.b * M.b * (colNorm M 1)⁻¹ := rfl
  have s10 : shadowM M 1 0 = M.c * M.c * (colNorm M 0)⁻¹ := rfl
  have s11 : shadowM M 1 1 = M.d * M.d * (colNorm M 1)⁻¹ := rfl
  rw [d0] at i0; rw [d1] at i1
  rw [s00, s01, s10, s11, d0, d1]
  constructor
  · calc M.a * M.a * (M.a * M.a + M.c * M.c)⁻¹
        = M.a * M.a * (M.b * M.b + M.d * M.d) * (M.b * M.b + M.d * M.d)⁻¹ *
            (M.a * M.a + M.c * M.c)⁻¹ := by
          have : (M.b * M.b + M.d * M.d) * (M.b * M.b + M.d * M.d)⁻¹ = 1 := i1
          calc M.a * M.a * (M.a * M.a + M.c * M.c)⁻¹
              = M.a * M.a * ((M.b * M.b + M.d * M.d) * (M.b * M.b + M.d * M.d)⁻¹) *
                  (M.a * M.a + M.c * M.c)⁻¹ := by rw [this]; grind
            _ = _ := by grind
      _ = M.b * M.b * (M.a * M.a + M.c * M.c) * (M.b * M.b + M.d * M.d)⁻¹ *
            (M.a * M.a + M.c * M.c)⁻¹ := by rw [key]
      _ = M.b * M.b * (M.b * M.b + M.d * M.d)⁻¹ *
            ((M.a * M.a + M.c * M.c) * (M.a * M.a + M.c * M.c)⁻¹) := by grind
      _ = M.b * M.b * (M.b * M.b + M.d * M.d)⁻¹ := by rw [i0]; grind
  · calc M.c * M.c * (M.a * M.a + M.c * M.c)⁻¹
        = M.c * M.c * ((M.b * M.b + M.d * M.d) * (M.b * M.b + M.d * M.d)⁻¹) *
            (M.a * M.a + M.c * M.c)⁻¹ := by rw [i1]; grind
      _ = M.c * M.c * (M.b * M.b + M.d * M.d) * (M.b * M.b + M.d * M.d)⁻¹ *
            (M.a * M.a + M.c * M.c)⁻¹ := by grind
      _ = M.d * M.d * (M.a * M.a + M.c * M.c) * (M.b * M.b + M.d * M.d)⁻¹ *
            (M.a * M.a + M.c * M.c)⁻¹ := by rw [key']
      _ = M.d * M.d * (M.b * M.b + M.d * M.d)⁻¹ *
            ((M.a * M.a + M.c * M.c) * (M.a * M.a + M.c * M.c)⁻¹) := by grind
      _ = M.d * M.d * (M.b * M.b + M.d * M.d)⁻¹ := by rw [i0]; grind

private theorem eq_zero_of_mul_left {a b : Rat} (ha : a ≠ 0) (h : a * b = 0) : b = 0 := by
  have hinv : a⁻¹ * a = 1 := by rw [Rat.mul_comm]; exact Rat.mul_inv_cancel a ha
  calc b = (a⁻¹ * a) * b := by rw [hinv]; grind
    _ = a⁻¹ * (a * b) := by grind
    _ = 0 := by rw [h]; grind

/-- **Distinct columns when the permanent does not vanish.** -/
theorem shadow_regular_of_perm (M : M2 Rat) (hM : det M ≠ 0) (hp : perm M ≠ 0) :
    shadowM M 0 0 ≠ shadowM M 0 1 := by
  intro heq
  have n0 := colNorm_ne M hM 0 (by omega)
  have n1 := colNorm_ne M hM 1 (by omega)
  have i0 := inv_cancel' n0
  have i1 := inv_cancel' n1
  have d0 : colNorm M 0 = M.a * M.a + M.c * M.c := rfl
  have d1 : colNorm M 1 = M.b * M.b + M.d * M.d := rfl
  have s00 : shadowM M 0 0 = M.a * M.a * (colNorm M 0)⁻¹ := rfl
  have s01 : shadowM M 0 1 = M.b * M.b * (colNorm M 1)⁻¹ := rfl
  rw [s00, s01] at heq
  -- clear the two inverses: `a² n₁ = b² n₀`
  have cross : M.a * M.a * colNorm M 1 = M.b * M.b * colNorm M 0 := by
    calc M.a * M.a * colNorm M 1
        = (M.a * M.a * (colNorm M 0)⁻¹) * colNorm M 1 * colNorm M 0 := by
          calc M.a * M.a * colNorm M 1
              = M.a * M.a * (colNorm M 0 * (colNorm M 0)⁻¹) * colNorm M 1 := by rw [i0]; grind
            _ = _ := by grind
      _ = (M.b * M.b * (colNorm M 1)⁻¹) * colNorm M 1 * colNorm M 0 := by rw [heq]
      _ = M.b * M.b * (colNorm M 1 * (colNorm M 1)⁻¹) * colNorm M 0 := by grind
      _ = M.b * M.b * colNorm M 0 := by rw [i1]; grind
  rw [d0, d1] at cross
  -- so `(ad)² = (bc)²`, i.e. `det · perm = 0`
  have hdp : det M * perm M = 0 := by simp only [det, perm]; grind
  have hd : det M ≠ 0 := hM
  exact hp (eq_zero_of_mul_left hd hdp)

/-- **Across the collapse no table joins.** From a flow point where the shadow is singular to one
where it is not, no table at all, stochastic or not, carries one shadow to the other. -/
theorem fails_across (M₁ M₂ : M2 Rat) (h₁ : det M₁ ≠ 0) (h₂ : det M₂ ≠ 0)
    (hp₁ : perm M₁ = 0) (hp₂ : perm M₂ ≠ 0) :
    ¬ ∃ K, Joins 2 K (shadowM M₁) (shadowM M₂) := by
  obtain ⟨c0, c1⟩ := shadow_singular_of_perm M₁ h₁ hp₁
  exact no_join_of_columns 2 _ _ 0 1 0 (by omega) (by omega) (by omega)
    (fun j hj => by
      rcases (show j = 0 ∨ j = 1 by omega) with rfl | rfl
      · exact c0
      · exact c1)
    (shadow_regular_of_perm M₂ h₂ hp₂)

/-- On the conic the flow has determinant one. -/
theorem det_flow_conic (A : Traceless) (p q : Rat) (h : p * p - A.sq * q * q = 1) :
    det (flow A p q) ≠ 0 := by rw [det_flow, h]; decide

/-! ## The sign is the cross-ratio of the reading with the ports -/

/-- **`F(e₀) F(e₁)` is the cross-ratio times a square.** For `A = portElt P Q`, with neither
reading direction a port, `F(e₀) F(e₁) = χ(e₀, e₁; P, Q) · ([e₀, Q][e₁, P])²`. -/
theorem sign_is_cross_ratio (P Q : Rat × Rat)
    (hD : bracket (1, 0) Q * bracket (0, 1) P ≠ 0) :
    (Forms.PortCrossRatio.portElt P Q).fixPoly 1 0 * (Forms.PortCrossRatio.portElt P Q).fixPoly 0 1 =
      Forms.PortCrossRatio.crossRatio (1, 0) (0, 1) P Q *
        ((bracket (1, 0) Q * bracket (0, 1) P) * (bracket (1, 0) Q * bracket (0, 1) P)) := by
  rw [Forms.PortCrossRatio.fixPoly_portElt, Forms.PortCrossRatio.fixPoly_portElt]
  unfold Forms.PortCrossRatio.crossRatio
  have hi := inv_cancel' hD
  rw [Rat.div_def]
  have : bracket (1, 0) P * bracket (0, 1) Q * (bracket (1, 0) Q * bracket (0, 1) P)⁻¹ *
      ((bracket (1, 0) Q * bracket (0, 1) P) * (bracket (1, 0) Q * bracket (0, 1) P)) =
      bracket (1, 0) P * bracket (0, 1) Q * (bracket (1, 0) Q * bracket (0, 1) P) *
        ((bracket (1, 0) Q * bracket (0, 1) P) * (bracket (1, 0) Q * bracket (0, 1) P)⁻¹) := by grind
  rw [this, hi]
  simp only [bracket]
  grind

/-! ## The three parts -/

/-- **Interior: every reading collapses, before the half turn.** -/
theorem interior_reached (A : Traceless) (hA : A.sq < 0) :
    0 < A.fixPoly 1 0 * A.fixPoly 0 1 ∧
    ∃ P2 Q2 : Rat, 0 ≤ P2 ∧ 0 < Q2 ∧ P2 - A.sq * Q2 = 1 ∧
      2 * Q2 * (A.fixPoly 1 0 * A.fixPoly 0 1) = 1 := by
  rw [fix_e0, fix_e1]
  simp only [Traceless.sq] at hA ⊢
  have ha := sq_nonneg' A.a
  have hbc : 0 < -(A.b * A.c) := by grind
  have hpos : 0 < A.c * -A.b := by grind
  have hne : 2 * (A.c * -A.b) ≠ 0 := by grind
  have hi := inv_cancel' hne
  have hinvpos : 0 ≤ (2 * (A.c * -A.b))⁻¹ := by
    have h2 : 0 ≤ (2 * (A.c * -A.b)) * ((2 * (A.c * -A.b))⁻¹ * (2 * (A.c * -A.b))⁻¹) :=
      Rat.mul_nonneg (by grind) (sq_nonneg' _)
    have : (2 * (A.c * -A.b)) * ((2 * (A.c * -A.b))⁻¹ * (2 * (A.c * -A.b))⁻¹) =
        (2 * (A.c * -A.b))⁻¹ := by
      calc (2 * (A.c * -A.b)) * ((2 * (A.c * -A.b))⁻¹ * (2 * (A.c * -A.b))⁻¹)
          = ((2 * (A.c * -A.b)) * (2 * (A.c * -A.b))⁻¹) * (2 * (A.c * -A.b))⁻¹ := by grind
        _ = _ := by rw [hi]; grind
    rw [this] at h2; exact h2
  refine ⟨hpos, 1 + (A.a * A.a + A.b * A.c) * (2 * (A.c * -A.b))⁻¹, (2 * (A.c * -A.b))⁻¹,
    ?_, ?_, by grind, by grind⟩
  · -- `p² = (a² − bc)/(−2bc) ≥ 0`
    have : 1 + (A.a * A.a + A.b * A.c) * (2 * (A.c * -A.b))⁻¹ =
        (A.a * A.a + (A.c * -A.b)) * (2 * (A.c * -A.b))⁻¹ := by grind
    rw [this]; exact Rat.mul_nonneg (by grind) hinvpos
  · apply Classical.byContradiction; intro hn
    have : (2 * (A.c * -A.b))⁻¹ = 0 := by grind
    rw [this] at hi; grind

/-- **Exterior: a one-sided reading collapses at a point the flow reaches.** -/
theorem exterior_reached (A : Traceless) (hA : 0 < A.sq) (hF : 0 < A.fixPoly 1 0 * A.fixPoly 0 1) :
    ∃ P2 Q2 : Rat, 1 ≤ P2 ∧ 0 < Q2 ∧ P2 - A.sq * Q2 = 1 ∧
      2 * Q2 * (A.fixPoly 1 0 * A.fixPoly 0 1) = 1 := by
  have hne : 2 * (A.fixPoly 1 0 * A.fixPoly 0 1) ≠ 0 := by grind
  have hi := inv_cancel' hne
  have hq : 0 < (2 * (A.fixPoly 1 0 * A.fixPoly 0 1))⁻¹ := by
    have h2 : 0 ≤ (2 * (A.fixPoly 1 0 * A.fixPoly 0 1)) *
        ((2 * (A.fixPoly 1 0 * A.fixPoly 0 1))⁻¹ * (2 * (A.fixPoly 1 0 * A.fixPoly 0 1))⁻¹) :=
      Rat.mul_nonneg (by grind) (sq_nonneg' _)
    have e : (2 * (A.fixPoly 1 0 * A.fixPoly 0 1)) *
        ((2 * (A.fixPoly 1 0 * A.fixPoly 0 1))⁻¹ * (2 * (A.fixPoly 1 0 * A.fixPoly 0 1))⁻¹) =
        (2 * (A.fixPoly 1 0 * A.fixPoly 0 1))⁻¹ := by
      calc _ = ((2 * (A.fixPoly 1 0 * A.fixPoly 0 1)) * (2 * (A.fixPoly 1 0 * A.fixPoly 0 1))⁻¹) *
              (2 * (A.fixPoly 1 0 * A.fixPoly 0 1))⁻¹ := by grind
        _ = _ := by rw [hi]; grind
    rw [e] at h2
    apply Classical.byContradiction; intro hn
    have : (2 * (A.fixPoly 1 0 * A.fixPoly 0 1))⁻¹ = 0 := by grind
    rw [this] at hi; grind
  refine ⟨1 + A.sq * (2 * (A.fixPoly 1 0 * A.fixPoly 0 1))⁻¹,
    (2 * (A.fixPoly 1 0 * A.fixPoly 0 1))⁻¹, ?_, hq, by grind, by grind⟩
  have := Rat.mul_nonneg (Rat.le_of_lt hA) (Rat.le_of_lt hq)
  grind

/-- **Boundary: a reading through the port never collapses; a reading off it does.** For
`A² = 0`, `F(e₀) F(e₁) = a² ≥ 0`, zero exactly when a reading direction is the port. -/
theorem boundary_reading (A : Traceless) (h : A.sq = 0) :
    A.fixPoly 1 0 * A.fixPoly 0 1 = A.a * A.a ∧
    (A.a = 0 → ∀ p q, p * p - A.sq * q * q = 1 → 1 ≤ perm (flow A p q)) ∧
    (A.a ≠ 0 → ∀ q, perm (flow A 1 q) = 0 ↔ 2 * (q * q) * (A.a * A.a) = 1) := by
  have hF : A.fixPoly 1 0 * A.fixPoly 0 1 = A.a * A.a := by
    rw [fix_e0, fix_e1]; simp only [Traceless.sq] at h; grind
  refine ⟨hF, fun ha p q hc => never_singular A (by rw [hF, ha]; grind) p q hc, fun _ q => ?_⟩
  rw [singular_exactly_at A 1 q (by rw [h]; grind), hF]

end ObeliskV6.Bridges.ReadingShadow
