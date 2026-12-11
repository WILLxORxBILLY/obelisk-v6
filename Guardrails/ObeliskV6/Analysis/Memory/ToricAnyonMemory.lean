import ObeliskV6.Analysis.Memory.ToricAnyonMemory

/-! # Guard entries for `ObeliskV6.Analysis.Memory.ToricAnyonMemory`. See `Guardrails.lean` for the rules. -/

set_option pp.funBinderTypes true
set_option pp.coercions.types true

/-! ## ObeliskV6.Analysis.Memory.ToricAnyonMemory — `ObeliskV6/Analysis/Memory/ToricAnyonMemory.lean` -/

/--
info: def ObeliskV6.Analysis.Memory.ToricAnyonMemory.bosonDuality : Fin 2 → ObeliskV6.Forms.HarmonicQuadruple.M2 ℚ :=
fun (x : Fin 2) =>
  match x with
  | 0 => ObeliskV6.Bridges.SpinBoundary.tX.matrix
  | 1 => ObeliskV6.Bridges.SpinBoundary.tZ.matrix
-/
#guard_msgs in
#print ObeliskV6.Analysis.Memory.ToricAnyonMemory.bosonDuality

/--
info: 'ObeliskV6.Analysis.Memory.ToricAnyonMemory.em_braid_and_memory' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Memory.ToricAnyonMemory.em_braid_and_memory

/--
info: ObeliskV6.Analysis.Memory.ToricAnyonMemory.em_braid_and_memory :
  ObeliskV6.Analysis.Memory.HadamardToric.anyon (some 0) = (1, 0) ∧
    ObeliskV6.Analysis.Memory.HadamardToric.anyon (some 1) = (0, 1) ∧
      ObeliskV6.Analysis.Memory.HadamardToric.braid (ObeliskV6.Analysis.Memory.HadamardToric.anyon (some 0))
            (ObeliskV6.Analysis.Memory.HadamardToric.anyon (some 1)) =
          -1 ∧
        ObeliskV6.Bridges.Information.MemoryInvariant.inv (ObeliskV6.Analysis.Memory.ToricAnyonMemory.bosonDuality 0)
              (ObeliskV6.Analysis.Memory.ToricAnyonMemory.bosonDuality 1) =
            2 ∧
          (↑(ObeliskV6.Bridges.Information.MemoryInvariant.inv
                  (ObeliskV6.Analysis.Memory.ToricAnyonMemory.bosonDuality 0)
                  (ObeliskV6.Analysis.Memory.ToricAnyonMemory.bosonDuality 1)) :
              ℝ) =
            1 -
              ObeliskV6.Analysis.Memory.HadamardToric.braid (ObeliskV6.Analysis.Memory.HadamardToric.anyon (some 0))
                (ObeliskV6.Analysis.Memory.HadamardToric.anyon (some 1))
-/
#guard_msgs in
#check ObeliskV6.Analysis.Memory.ToricAnyonMemory.em_braid_and_memory

/--
info: 'ObeliskV6.Analysis.Memory.ToricAnyonMemory.braid_columns_orthogonal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Memory.ToricAnyonMemory.braid_columns_orthogonal

/--
info: ObeliskV6.Analysis.Memory.ToricAnyonMemory.braid_columns_orthogonal (a b : Fin 3) (hab : a ≠ b) :
  ∑ x : Option (Fin 3),
      ObeliskV6.Analysis.Memory.HadamardToric.braid (ObeliskV6.Analysis.Memory.HadamardToric.anyon x)
          (ObeliskV6.Analysis.Memory.HadamardToric.anyon (some a)) *
        ObeliskV6.Analysis.Memory.HadamardToric.braid (ObeliskV6.Analysis.Memory.HadamardToric.anyon x)
          (ObeliskV6.Analysis.Memory.HadamardToric.anyon (some b)) =
    0
-/
#guard_msgs in
#check ObeliskV6.Analysis.Memory.ToricAnyonMemory.braid_columns_orthogonal

/--
info: 'ObeliskV6.Analysis.Memory.ToricAnyonMemory.holds_columns_match_memory' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Memory.ToricAnyonMemory.holds_columns_match_memory

/--
info: ObeliskV6.Analysis.Memory.ToricAnyonMemory.holds_columns_match_memory {V : Fin 4 → Fin 3 → ℝ}
  (hV : ObeliskV6.Analysis.Memory.HadamardStates.HoldsFull V) {a b : Fin 3} (hab : a ≠ b) :
  ∑ j : Fin 4, V j a * V j b =
      (↑(ObeliskV6.Bridges.Information.MemoryInvariant.g (ObeliskV6.Analysis.Memory.ToricAnyonMemory.bosonDuality 0)
            (ObeliskV6.Analysis.Memory.ToricAnyonMemory.bosonDuality 1)) :
        ℝ) ∧
    2 * (1 + (∑ j : Fin 4, V j a * V j b) / 4) =
      (↑(ObeliskV6.Bridges.Information.MemoryInvariant.inv (ObeliskV6.Analysis.Memory.ToricAnyonMemory.bosonDuality 0)
            (ObeliskV6.Analysis.Memory.ToricAnyonMemory.bosonDuality 1)) :
        ℝ)
-/
#guard_msgs in
#check ObeliskV6.Analysis.Memory.ToricAnyonMemory.holds_columns_match_memory
