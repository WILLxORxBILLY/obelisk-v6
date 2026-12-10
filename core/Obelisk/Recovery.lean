
/-! **Carried into v6** from obelisk-v5 `Obelisk/Recovery.lean` (main `cfbdb4f`). Proofs unchanged; only imports changed, and names that v6 had already defined are taken from v6. Metric-free and generic: a target is recovered from a reading exactly when it is constant on the reading's fibres; no point of the geometry is mentioned. -/
namespace Obelisk
variable {X Y Z : Type}

/-- A decoder is required only on readings that can occur. This includes empty state spaces. -/
theorem recovery_iff_constant_on_fibres (read : X → Y) (target : X → Z) :
    (∃ decode : {y // ∃ x, read x = y} → Z, ∀ x, decode ⟨read x, x, rfl⟩ = target x) ↔
    (∀ x x', read x = read x' → target x = target x') := by
  constructor
  · rintro ⟨decode, correct⟩ x x' same
    rw [← correct x, ← correct x']
    exact congrArg decode (Subtype.ext same)
  · intro constant
    refine ⟨fun y => target (Classical.choose y.property), ?_⟩
    intro x
    exact constant _ x (Classical.choose_spec (show ∃ x', read x' = read x from ⟨x, rfl⟩))

end Obelisk
