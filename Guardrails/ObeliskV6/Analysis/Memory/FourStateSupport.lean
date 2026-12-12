import ObeliskV6.Analysis.Memory.FourStateSupport

/-! # Guard entries for `ObeliskV6.Analysis.Memory.FourStateSupport`. See `Guardrails.lean` for the rules. -/

set_option pp.funBinderTypes true
set_option pp.coercions.types true

/-! ## ObeliskV6.Analysis.Memory.FourStateSupport — `ObeliskV6/Analysis/Memory/FourStateSupport.lean` -/

/--
info: 'ObeliskV6.Analysis.Memory.FourStateSupport.polar_data' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Memory.FourStateSupport.polar_data

/--
info: ObeliskV6.Analysis.Memory.FourStateSupport.polar_data (a : ℝ) (ha : 2 ≤ 3 * a ^ 2)
  (h :
    ObeliskV6.Analysis.Memory.FourStateOperationalBridge.BoundedRealizesN 4
      (ObeliskV6.Analysis.Memory.FourStateSquareSixty.gates a)
      (ObeliskV6.Analysis.Memory.FourStateOperationalBound.diamond (1 / 2))) :
  ∃ (r : Fin 4 → ℝ) (θ : Fin 4 → ℝ),
    (∀ (i : Fin 4), 0 ≤ r i) ∧
      (∀ (i : Fin 4), 0 ≤ θ i ∧ θ i < 2 * Real.pi) ∧
        (∀ (u : ℝ), ∃ (i : Fin 4), 0 < r i * Real.cos (u - θ i)) ∧
          (∀ (u : ℝ) (i j : Fin 4),
              (∀ (k : Fin 4), r k * Real.cos (u - θ k) ≤ r i * Real.cos (u - θ i)) →
                a * r j * Real.cos (u + θ j) ≤ r i * Real.cos (u - θ i) ∧
                  a * r j * Real.cos (u + θ j - Real.pi / 3) ≤ r i * Real.cos (u - θ i)) ∧
            ∀ (u : ℝ) (i : Fin 4),
              (∀ (k : Fin 4), r k * Real.cos (u - θ k) ≤ r i * Real.cos (u - θ i)) →
                ∃ (z : ℤ), |u - (θ i + (↑z : ℝ) * (2 * Real.pi))| ≤ 5 * Real.pi / 18
-/
#guard_msgs in
#check ObeliskV6.Analysis.Memory.FourStateSupport.polar_data
