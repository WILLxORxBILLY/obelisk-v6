import ObeliskV6.Analysis.Projective.SharedPort

/-! # Guard entries for `ObeliskV6.Analysis.Projective.SharedPort`. See `Guardrails.lean` for the rules. -/

set_option pp.funBinderTypes true
set_option pp.coercions.types true

/-! ## ObeliskV6.Analysis.Projective.SharedPort — `ObeliskV6/Analysis/Projective/SharedPort.lean` -/

/--
info: def Obelisk.Projective.Generator.e0 : Obelisk.Projective.Vec :=
(1, 0)
-/
#guard_msgs in
#print Obelisk.Projective.Generator.e0

/--
info: 'Obelisk.Projective.Generator.e0_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Projective.Generator.e0_ne_zero

/--
info: Obelisk.Projective.Generator.e0_ne_zero : Obelisk.Projective.Generator.e0 ≠ 0
-/
#guard_msgs in
#check Obelisk.Projective.Generator.e0_ne_zero

/--
info: 'Obelisk.Projective.Generator.preserves_e0_of_c_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Projective.Generator.preserves_e0_of_c_zero

/--
info: Obelisk.Projective.Generator.preserves_e0_of_c_zero (A : Obelisk.Projective.Generator) (h : A.c = 0) :
  A.act Obelisk.Projective.Generator.e0 = A.a • Obelisk.Projective.Generator.e0
-/
#guard_msgs in
#check Obelisk.Projective.Generator.preserves_e0_of_c_zero

/--
info: def Obelisk.Projective.Generator.commutator : Obelisk.Projective.Generator →
  Obelisk.Projective.Generator → Obelisk.Projective.Generator :=
fun (A B : Obelisk.Projective.Generator) =>
  { a := A.b * B.c - A.c * B.b, b := 2 * (A.a * B.b - A.b * B.a), c := 2 * (A.c * B.a - A.a * B.c) }
-/
#guard_msgs in
#print Obelisk.Projective.Generator.commutator

/--
info: 'Obelisk.Projective.Generator.commutator_nilpotent_of_preserves' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Projective.Generator.commutator_nilpotent_of_preserves

/--
info: Obelisk.Projective.Generator.commutator_nilpotent_of_preserves (A B : Obelisk.Projective.Generator) (hc : A.c = 0)
  (hf : B.c = 0) : (A.commutator B).discr = 0
-/
#guard_msgs in
#check Obelisk.Projective.Generator.commutator_nilpotent_of_preserves

/--
info: 'Obelisk.Projective.Generator.commutator_kernel_e0' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Projective.Generator.commutator_kernel_e0

/--
info: Obelisk.Projective.Generator.commutator_kernel_e0 (A B : Obelisk.Projective.Generator) (hc : A.c = 0) (hf : B.c = 0) :
  (A.commutator B).act Obelisk.Projective.Generator.e0 = 0
-/
#guard_msgs in
#check Obelisk.Projective.Generator.commutator_kernel_e0

/--
info: 'Obelisk.Projective.Generator.boundary_realized' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Projective.Generator.boundary_realized

/--
info: Obelisk.Projective.Generator.boundary_realized (n : ℝ) :
  { a := 1, b := 0, c := 0 }.commutator { a := 1, b := n / 2, c := 0 } = { a := 0, b := n, c := 0 }
-/
#guard_msgs in
#check Obelisk.Projective.Generator.boundary_realized

/--
info: 'Obelisk.Projective.Generator.realized_exterior' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Projective.Generator.realized_exterior

/--
info: Obelisk.Projective.Generator.realized_exterior (n : ℝ) :
  { a := 1, b := 0, c := 0 }.discr = 1 ∧ { a := 1, b := n / 2, c := 0 }.discr = 1
-/
#guard_msgs in
#check Obelisk.Projective.Generator.realized_exterior

/--
info: 'Obelisk.Projective.Generator.realized_boundary_nonzero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Projective.Generator.realized_boundary_nonzero

/--
info: Obelisk.Projective.Generator.realized_boundary_nonzero (n : ℝ) (hn : n ≠ 0) : { a := 0, b := n, c := 0 }.Boundary
-/
#guard_msgs in
#check Obelisk.Projective.Generator.realized_boundary_nonzero

/--
info: def Obelisk.Projective.Generator.ofTraceless : ObeliskV6.Forms.Traceless.Traceless → Obelisk.Projective.Generator :=
fun (T : ObeliskV6.Forms.Traceless.Traceless) => { a := (↑T.a : ℝ), b := (↑T.b : ℝ), c := (↑T.c : ℝ) }
-/
#guard_msgs in
#print Obelisk.Projective.Generator.ofTraceless

/--
info: 'Obelisk.Projective.Generator.ofTraceless_discr_and_comm' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Projective.Generator.ofTraceless_discr_and_comm

/--
info: Obelisk.Projective.Generator.ofTraceless_discr_and_comm (A B : ObeliskV6.Forms.Traceless.Traceless) :
  (Obelisk.Projective.Generator.ofTraceless A).discr = (↑A.sq : ℝ) ∧
    (Obelisk.Projective.Generator.ofTraceless A).commutator (Obelisk.Projective.Generator.ofTraceless B) =
      Obelisk.Projective.Generator.ofTraceless (A.comm B)
-/
#guard_msgs in
#check Obelisk.Projective.Generator.ofTraceless_discr_and_comm
