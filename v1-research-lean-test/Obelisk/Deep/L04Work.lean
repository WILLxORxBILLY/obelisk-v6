import Obelisk.Research

/-!
# Deep pass, wave 1, lens L04 (work, energy, information): NOT Obelisk theory

Every definition and hypothesis below is a PROPOSED candidate (deep-pass/W1/L04-work.md).
Nothing here is a selected law (S27, S30); every condition is a hypothesis of its theorem.

* L04-work-a: required work as a density-weighted volume ("work gap"); with uniform density the
  work gap is a fixed multiple of the gap, so the two always move in the same direction.
* L04-work-b: required work of removing residual cells one at a time; if the cost of each step
  is the drop of a set potential, total work depends only on the end configurations
  (path independence), whatever the order.
* L04-work-c: if the energy required per unit of residual grows like `c / gap` near zero gap,
  then a bounded amount of work keeps the gap above `g₀ · e^(−B/c)`: an energy route to H1.
-/

namespace Obelisk.Deep.L04

open Real Finset

noncomputable section

/-! ## L04-work-a. Uniform density: the work gap is a multiple of the gap -/

/-- ADDED: finitely many residual cells, each with a volume and a density (energy per unit
volume). The work gap of a configuration is the density-weighted volume of its cells. -/
def workGap {C : Type*} (v r : C → ℝ) (X : Finset C) : ℝ := ∑ c ∈ X, r c * v c

/-- The gap of a configuration of cells. -/
def cellGap {C : Type*} (v : C → ℝ) (X : Finset C) : ℝ := ∑ c ∈ X, v c

/-- With one density `k > 0` everywhere, the work gap is `k` times the gap, so in any window the
work gap falls exactly when the gap falls. -/
theorem uniform_density_same_sign {C : Type*} (v : C → ℝ) (k : ℝ) (hk : 0 < k)
    (X Y : Finset C) :
    workGap v (fun _ => k) Y < workGap v (fun _ => k) X ↔ cellGap v Y < cellGap v X := by
  unfold workGap cellGap
  rw [← Finset.mul_sum, ← Finset.mul_sum]
  exact mul_lt_mul_iff_of_pos_left hk

/-- With two cells of different density, one window can lower the work gap while raising the
gap: remove a small dense cell `a`, add a larger sparse cell `b`. -/
theorem nonuniform_opposite_signs {C : Type*} [DecidableEq C] (v r : C → ℝ) (a b : C)
    (_hab : a ≠ b) (_hva : 0 < v a) (hvb : v a < v b) (hwork : r b * v b < r a * v a) :
    workGap v r {b} < workGap v r {a} ∧ cellGap v {a} < cellGap v {b} := by
  unfold workGap cellGap
  simp only [Finset.sum_singleton]
  exact ⟨hwork, hvb⟩

/-! ## L04-work-b. Required work from a set potential is path independent -/

variable {C : Type*} [DecidableEq C]

/-- ADDED: total required work of removing the cells of `l`, in that order, from `X`; the cost of
removing cell `c` from configuration `Y` is `ρ Y c` (it may depend on the whole configuration). -/
def pathWork (ρ : Finset C → C → ℝ) : Finset C → List C → ℝ
  | _, [] => 0
  | X, c :: l => ρ X c + pathWork ρ (X.erase c) l

/-- The configuration left after the removals. -/
def after : Finset C → List C → Finset C
  | X, [] => X
  | X, c :: l => after (X.erase c) l

/-- **L04-work-b.** If each step's cost is the drop of a potential `Φ`, the total work of any
removal sequence is `Φ (start) − Φ (end)`: it does not depend on the order. -/
theorem pathWork_potential (Φ : Finset C → ℝ) (X : Finset C) (l : List C) :
    pathWork (fun Y c => Φ Y - Φ (Y.erase c)) X l = Φ X - Φ (after X l) := by
  induction l generalizing X with
  | nil => simp [pathWork, after]
  | cons c l ih => simp only [pathWork, after, ih]; ring

/-- Two orders reaching the same configuration need the same work under a potential. -/
theorem pathWork_order_free (Φ : Finset C → ℝ) (X : Finset C) (l₁ l₂ : List C)
    (h : after X l₁ = after X l₂) :
    pathWork (fun Y c => Φ Y - Φ (Y.erase c)) X l₁ =
      pathWork (fun Y c => Φ Y - Φ (Y.erase c)) X l₂ := by
  rw [pathWork_potential, pathWork_potential, h]

/-- A cost rule with no potential: the two-step "commuting square" fails, so two orders between
the same configurations need different work. Here removing `a` first is cheap and makes `b`
dear, while removing `b` first is cheap and leaves `a` cheap. -/
theorem square_failure_path_dependent (ρ : Finset C → C → ℝ) (X : Finset C) (a b : C)
    (h : ρ X a + ρ (X.erase a) b ≠ ρ X b + ρ (X.erase b) a) :
    pathWork ρ X [a, b] ≠ pathWork ρ X [b, a] := by
  simpa [pathWork] using h

/-! ## L04-work-c. Density growing like `c / gap`: bounded work keeps the gap positive -/

/-- The work to reduce the gap from `g₀` to `g₁` when the density at gap `g` is `c / g`. -/
theorem work_inverse_density (c g₀ g₁ : ℝ) (h₀ : 0 < g₀) (h₁ : 0 < g₁) :
    ∫ g in g₁..g₀, c / g = c * Real.log (g₀ / g₁) := by
  have e : (fun g : ℝ => c / g) = fun g => c * g⁻¹ := by funext g; rw [div_eq_mul_inv]
  rw [e, intervalIntegral.integral_const_mul, integral_inv_of_pos h₁ h₀]

/-- **L04-work-c.** Under density `c / gap`, any reduction needing at most `B` work leaves the gap
at least `g₀ · e^(−B/c)`: the gap can approach zero but a finite budget never closes it. -/
theorem gap_floor_of_budget (c g₀ g₁ B : ℝ) (hc : 0 < c) (h₀ : 0 < g₀) (h₁ : 0 < g₁)
    (hB : c * Real.log (g₀ / g₁) ≤ B) : g₀ * Real.exp (-(B / c)) ≤ g₁ := by
  have hlog : Real.log (g₀ / g₁) ≤ B / c := by
    rw [le_div_iff₀ hc]; linarith
  have hratio : g₀ / g₁ ≤ Real.exp (B / c) := by
    have := Real.exp_le_exp.mpr hlog
    rwa [Real.exp_log (div_pos h₀ h₁)] at this
  rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
  rw [div_le_iff₀ h₁] at hratio
  linarith [mul_comm g₁ (Real.exp (B / c))]

/-- **L04-work-c (general form).** If the work to reduce the gap from `g₀` to `ε` grows without
bound as `ε → 0⁺`, then for every budget `B` there is a floor `δ > 0` that every reduction within
that budget respects. -/
theorem gap_floor_of_divergent (W : ℝ → ℝ)
    (hdiv : Filter.Tendsto W (nhdsWithin 0 (Set.Ioi 0)) Filter.atTop) (B : ℝ) :
    ∃ δ > 0, ∀ g, 0 < g → g < δ → B < W g := by
  have hev := hdiv.eventually (Filter.eventually_gt_atTop B)
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
  obtain ⟨δ, hδ, hball⟩ := hev
  refine ⟨δ, hδ, fun g hg hgδ => hball ?_ hg⟩
  rw [Real.dist_eq, sub_zero, abs_of_pos hg]; exact hgδ

end

end Obelisk.Deep.L04

#print axioms Obelisk.Deep.L04.uniform_density_same_sign
#print axioms Obelisk.Deep.L04.pathWork_potential
#print axioms Obelisk.Deep.L04.square_failure_path_dependent
#print axioms Obelisk.Deep.L04.gap_floor_of_budget
#print axioms Obelisk.Deep.L04.gap_floor_of_divergent
