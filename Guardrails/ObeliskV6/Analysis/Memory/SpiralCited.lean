import ObeliskV6.Analysis.Memory.SpiralCited

/-! # Guard entries for `ObeliskV6.Analysis.Memory.SpiralCited`. See `Guardrails.lean` for the rules. -/

set_option pp.funBinderTypes true
set_option pp.coercions.types true

/-! ## ObeliskV6.Analysis.Memory.SpiralCited — `ObeliskV6/Analysis/Memory/SpiralCited.lean` -/

/--
info: def ObeliskV6.Analysis.Memory.SpiralCited.GeneratorSector : ℕ → Prop :=
fun (k : ℕ) =>
  ∀ (Q : Fin k → Fin k → ℝ),
    (∀ (i j : Fin k), i ≠ j → 0 ≤ Q i j) →
      (∀ (i : Fin k), ∑ j : Fin k, Q i j = 0) →
        ∀ (a b : ℝ) (w : Fin k → ℂ),
          w ≠ 0 →
            (∀ (i : Fin k), ∑ j : Fin k, (↑(Q i j) : ℂ) * w j = (-(↑a : ℂ) + (↑b : ℂ) * Complex.I) * w i) →
              |b| * Real.sin (Real.pi / (↑k : ℝ)) ≤ a * Real.cos (Real.pi / (↑k : ℝ))
-/
#guard_msgs in
#print ObeliskV6.Analysis.Memory.SpiralCited.GeneratorSector
