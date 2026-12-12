import ObeliskV6.Analysis.Memory.FourStateAngles

/-! # Guard entries for `ObeliskV6.Analysis.Memory.FourStateAngles`. See `Guardrails.lean` for the rules. -/

set_option pp.funBinderTypes true
set_option pp.coercions.types true

/-! ## ObeliskV6.Analysis.Memory.FourStateAngles — `ObeliskV6/Analysis/Memory/FourStateAngles.lean` -/

/--
info: 'ObeliskV6.Analysis.Memory.FourStateAngles.of_polar_data' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Memory.FourStateAngles.of_polar_data

/--
info: ObeliskV6.Analysis.Memory.FourStateAngles.of_polar_data (a : ℝ) (ha : 0 ≤ a) (r θ : Fin 4 → ℝ)
  (hr : ∀ (i : Fin 4), 0 ≤ r i) (hθ : ∀ (i : Fin 4), 0 ≤ θ i ∧ θ i < 2 * Real.pi)
  (hpos : ∀ (u : ℝ), ∃ (i : Fin 4), 0 < r i * Real.cos (u - θ i))
  (ht :
    ∀ (u : ℝ) (i j : Fin 4),
      (∀ (k : Fin 4), r k * Real.cos (u - θ k) ≤ r i * Real.cos (u - θ i)) →
        a * r j * Real.cos (u + θ j) ≤ r i * Real.cos (u - θ i) ∧
          a * r j * Real.cos (u + θ j - Real.pi / 3) ≤ r i * Real.cos (u - θ i))
  (hn :
    ∀ (u : ℝ) (i : Fin 4),
      (∀ (k : Fin 4), r k * Real.cos (u - θ k) ≤ r i * Real.cos (u - θ i)) →
        ∃ (z : ℤ), |u - (θ i + (↑z : ℝ) * (2 * Real.pi))| ≤ 5 * Real.pi / 18) :
  3 * a ^ 2 ≤ 2
-/
#guard_msgs in
#check ObeliskV6.Analysis.Memory.FourStateAngles.of_polar_data
