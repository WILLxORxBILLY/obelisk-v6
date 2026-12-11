import ObeliskV6.Analysis.Memory.BoundaryShadow

/-! # Guard entries for `ObeliskV6.Analysis.Memory.BoundaryShadow`. See `Guardrails.lean` for the rules. -/

set_option pp.funBinderTypes true
set_option pp.coercions.types true

/-! ## ObeliskV6.Analysis.Memory.BoundaryShadow — `ObeliskV6/Analysis/Memory/BoundaryShadow.lean` -/

/--
info: 'ObeliskV6.Analysis.Memory.BoundaryShadow.chi_eq_dot' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Memory.BoundaryShadow.chi_eq_dot

/--
info: ObeliskV6.Analysis.Memory.BoundaryShadow.chi_eq_dot (u x : Bool × Bool × Bool) :
  ObeliskV6.Analysis.Memory.HadamardSylvester.chi u x =
    if ObeliskV6.Bridges.BoundaryCharacters.dot3 u x = true then -1 else 1
-/
#guard_msgs in
#check ObeliskV6.Analysis.Memory.BoundaryShadow.chi_eq_dot

/--
info: 'ObeliskV6.Analysis.Memory.BoundaryShadow.minimal_model_is_boundary_shadow' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Memory.BoundaryShadow.minimal_model_is_boundary_shadow

/--
info: ObeliskV6.Analysis.Memory.BoundaryShadow.minimal_model_is_boundary_shadow {V : Fin 8 → Fin 7 → ℝ}
  (hV : ObeliskV6.Analysis.Memory.HadamardStates.HoldsFull V) :
  ∃ (e : Fin 8 ≃ Bool × Bool × Bool) (g : Fin 7 → ObeliskV6.Bridges.QuaternionFourClass.G),
    (Function.Injective fun (k : Fin 7) => ObeliskV6.Bridges.BoundaryCharacters.ab (g k)) ∧
      (∀ (k : Fin 7), ObeliskV6.Bridges.BoundaryCharacters.ab (g k) ≠ (false, false, false)) ∧
        (e : Fin 8 → Bool × Bool × Bool) 0 = (false, false, false) ∧
          (∀ (j : Fin 8) (k : Fin 7),
              V j k * V 0 k =
                if
                    ObeliskV6.Bridges.BoundaryCharacters.dot3 ((e : Fin 8 → Bool × Bool × Bool) j)
                        (ObeliskV6.Bridges.BoundaryCharacters.ab (g k)) =
                      true then
                  -1
                else 1) ∧
            (∀ (j : Fin 8),
                ObeliskV6.Bridges.BoundaryCharacters.IsChar fun (x : ObeliskV6.Bridges.QuaternionFourClass.G) =>
                  ObeliskV6.Bridges.BoundaryCharacters.dot3 ((e : Fin 8 → Bool × Bool × Bool) j)
                    (ObeliskV6.Bridges.BoundaryCharacters.ab x)) ∧
              ∀ (χ : ObeliskV6.Bridges.QuaternionFourClass.G → Bool),
                ObeliskV6.Bridges.BoundaryCharacters.IsChar χ →
                  ∃! j : Fin 8,
                    χ = fun (x : ObeliskV6.Bridges.QuaternionFourClass.G) =>
                      ObeliskV6.Bridges.BoundaryCharacters.dot3 ((e : Fin 8 → Bool × Bool × Bool) j)
                        (ObeliskV6.Bridges.BoundaryCharacters.ab x)
-/
#guard_msgs in
#check ObeliskV6.Analysis.Memory.BoundaryShadow.minimal_model_is_boundary_shadow
