import ObeliskV6.Forms.LagrangianPorts

/-! # Guard entries for `ObeliskV6.Forms.LagrangianPorts`. See `Guardrails.lean` for the rules. -/

set_option pp.funBinderTypes true
set_option pp.coercions.types true

/-! ## ObeliskV6.Forms.LagrangianPorts — `core/ObeliskV6/Forms/LagrangianPorts.lean` -/

/--
info: def ObeliskV6.Forms.LagrangianPorts.q : {F : Type} → [Lean.Grind.Field F] → F → F → F → F → F → F :=
fun {F : Type} [Lean.Grind.Field F] (A B C u v : F) => A * (u * u) + 2 * B * (u * v) + C * (v * v)
-/
#guard_msgs in
#print ObeliskV6.Forms.LagrangianPorts.q

/--
info: def ObeliskV6.Forms.LagrangianPorts.bil : {F : Type} → [Lean.Grind.Field F] → F → F → F → F → F → F → F → F :=
fun {F : Type} [Lean.Grind.Field F] (A B C u v u' v' : F) => A * (u * u') + B * (u * v' + v * u') + C * (v * v')
-/
#guard_msgs in
#print ObeliskV6.Forms.LagrangianPorts.bil

/--
info: def ObeliskV6.Forms.LagrangianPorts.Lagrangian : {F : Type} → [Lean.Grind.Field F] → F → F → F → F → F → Prop :=
fun {F : Type} [Lean.Grind.Field F] (A B C u v : F) =>
  ObeliskV6.Forms.LagrangianPorts.bil A B C u v u v = 0 ∧
    ∀ (u' v' : F), ObeliskV6.Forms.LagrangianPorts.bil A B C u v u' v' = 0 → u * v' - v * u' = 0
-/
#guard_msgs in
#print ObeliskV6.Forms.LagrangianPorts.Lagrangian

/--
info: 'ObeliskV6.Forms.LagrangianPorts.bil_self' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.LagrangianPorts.bil_self

/--
info: ObeliskV6.Forms.LagrangianPorts.bil_self {F : Type} [Lean.Grind.Field F] (A B C u v : F) (_h2 : 2 ≠ 0) :
  ObeliskV6.Forms.LagrangianPorts.bil A B C u v u v = 0 ↔ ObeliskV6.Forms.LagrangianPorts.q A B C u v = 0
-/
#guard_msgs in
#check ObeliskV6.Forms.LagrangianPorts.bil_self

/--
info: 'ObeliskV6.Forms.LagrangianPorts.lagrangian_iff_isotropic' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.LagrangianPorts.lagrangian_iff_isotropic

/--
info: ObeliskV6.Forms.LagrangianPorts.lagrangian_iff_isotropic {F : Type} [Lean.Grind.Field F] (A B C u v : F) (h2 : 2 ≠ 0)
  (hnd : A * C - B * B ≠ 0) (hp : u ≠ 0 ∨ v ≠ 0) :
  ObeliskV6.Forms.LagrangianPorts.Lagrangian A B C u v ↔ ObeliskV6.Forms.LagrangianPorts.q A B C u v = 0
-/
#guard_msgs in
#check ObeliskV6.Forms.LagrangianPorts.lagrangian_iff_isotropic

/--
info: 'ObeliskV6.Forms.LagrangianPorts.lagrangian_iff_square' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.LagrangianPorts.lagrangian_iff_square

/--
info: ObeliskV6.Forms.LagrangianPorts.lagrangian_iff_square {F : Type} [Lean.Grind.Field F] (A B C : F) (h2 : 2 ≠ 0)
  (hnd : A * C - B * B ≠ 0) :
  (∃ (u : F), ∃ (v : F), (u ≠ 0 ∨ v ≠ 0) ∧ ObeliskV6.Forms.LagrangianPorts.Lagrangian A B C u v) ↔
    ObeliskV6.Forms.SquareClass.IsSquare (B * B - A * C)
-/
#guard_msgs in
#check ObeliskV6.Forms.LagrangianPorts.lagrangian_iff_square

/--
info: def ObeliskV6.Forms.LagrangianPorts.isoCount : (p : Nat) → (Fin p → Fin p → Fin p) → Nat :=
fun (p : Nat) (qf : Fin p → Fin p → Fin p) =>
  List.countP
    (fun (uv : Fin p × Fin p) => ((↑uv.fst : Nat) != 0 || (↑uv.snd : Nat) != 0) && (↑(qf uv.fst uv.snd) : Nat) == 0)
    (List.flatMap (fun (u : Fin p) => List.map (fun (v : Fin p) => (u, v)) (List.finRange p)) (List.finRange p))
-/
#guard_msgs in
#print ObeliskV6.Forms.LagrangianPorts.isoCount

/--
info: 'ObeliskV6.Forms.LagrangianPorts.toric5' does not depend on any axioms
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.LagrangianPorts.toric5

/--
info: ObeliskV6.Forms.LagrangianPorts.toric5 : (ObeliskV6.Forms.LagrangianPorts.isoCount 5 fun (u v : Fin 5) => u * v) = 8
-/
#guard_msgs in
#check ObeliskV6.Forms.LagrangianPorts.toric5

/--
info: 'ObeliskV6.Forms.LagrangianPorts.aniso3' does not depend on any axioms
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.LagrangianPorts.aniso3

/--
info: ObeliskV6.Forms.LagrangianPorts.aniso3 :
  (ObeliskV6.Forms.LagrangianPorts.isoCount 3 fun (u v : Fin 3) => u * u + v * v) = 0
-/
#guard_msgs in
#check ObeliskV6.Forms.LagrangianPorts.aniso3

/--
info: 'ObeliskV6.Forms.LagrangianPorts.iso5' does not depend on any axioms
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.LagrangianPorts.iso5

/--
info: ObeliskV6.Forms.LagrangianPorts.iso5 :
  (ObeliskV6.Forms.LagrangianPorts.isoCount 5 fun (u v : Fin 5) => u * u + v * v) = 8
-/
#guard_msgs in
#check ObeliskV6.Forms.LagrangianPorts.iso5

/--
info: 'ObeliskV6.Forms.LagrangianPorts.aniso5' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.LagrangianPorts.aniso5

/--
info: ObeliskV6.Forms.LagrangianPorts.aniso5 :
  (ObeliskV6.Forms.LagrangianPorts.isoCount 5 fun (u v : Fin 5) => u * u + 3 * (v * v)) = 0
-/
#guard_msgs in
#check ObeliskV6.Forms.LagrangianPorts.aniso5
