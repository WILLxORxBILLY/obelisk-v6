import ObeliskV6.Analysis.Projective.Incidence

/-! # Guard entries for `ObeliskV6.Analysis.Projective.Incidence`. See `Guardrails.lean` for the rules. -/

set_option pp.funBinderTypes true
set_option pp.coercions.types true

/-! ## ObeliskV6.Analysis.Projective.Incidence — `ObeliskV6/Analysis/Projective/Incidence.lean` -/

/--
info: @[reducible] def Obelisk.Projective.Vec : Type :=
ℝ × ℝ
-/
#guard_msgs in
#print Obelisk.Projective.Vec

/--
info: structure Obelisk.Projective.Generator : Type
number of parameters: 0
fields:
  Obelisk.Projective.Generator.a : ℝ
  Obelisk.Projective.Generator.b : ℝ
  Obelisk.Projective.Generator.c : ℝ
constructor:
  Obelisk.Projective.Generator.mk (a b c : ℝ) : Obelisk.Projective.Generator
-/
#guard_msgs in
#print Obelisk.Projective.Generator

/--
info: 'Obelisk.Projective.Generator.zero_a' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Projective.Generator.zero_a

/--
info: Obelisk.Projective.Generator.zero_a : Obelisk.Projective.Generator.a 0 = 0
-/
#guard_msgs in
#check Obelisk.Projective.Generator.zero_a

/--
info: 'Obelisk.Projective.Generator.zero_b' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Projective.Generator.zero_b

/--
info: Obelisk.Projective.Generator.zero_b : Obelisk.Projective.Generator.b 0 = 0
-/
#guard_msgs in
#check Obelisk.Projective.Generator.zero_b

/--
info: 'Obelisk.Projective.Generator.zero_c' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Projective.Generator.zero_c

/--
info: Obelisk.Projective.Generator.zero_c : Obelisk.Projective.Generator.c 0 = 0
-/
#guard_msgs in
#check Obelisk.Projective.Generator.zero_c

/--
info: def Obelisk.Projective.Generator.act : Obelisk.Projective.Generator → Obelisk.Projective.Vec → Obelisk.Projective.Vec :=
fun (A : Obelisk.Projective.Generator) (v : Obelisk.Projective.Vec) => (A.a * v.1 + A.b * v.2, A.c * v.1 - A.a * v.2)
-/
#guard_msgs in
#print Obelisk.Projective.Generator.act

/--
info: 'Obelisk.Projective.Generator.act_smul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Projective.Generator.act_smul

/--
info: Obelisk.Projective.Generator.act_smul (A : Obelisk.Projective.Generator) (r : ℝ) (v : Obelisk.Projective.Vec) :
  A.act (r • v) = r • A.act v
-/
#guard_msgs in
#check Obelisk.Projective.Generator.act_smul

/--
info: def Obelisk.Projective.Generator.discr : Obelisk.Projective.Generator → ℝ :=
fun (A : Obelisk.Projective.Generator) => A.a ^ 2 + A.b * A.c
-/
#guard_msgs in
#print Obelisk.Projective.Generator.discr

/--
info: def Obelisk.Projective.Generator.wedge : Obelisk.Projective.Vec → Obelisk.Projective.Vec → ℝ :=
fun (v w : Obelisk.Projective.Vec) => v.1 * w.2 - v.2 * w.1
-/
#guard_msgs in
#print Obelisk.Projective.Generator.wedge

/--
info: 'Obelisk.Projective.Generator.wedge_self' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Projective.Generator.wedge_self

/--
info: Obelisk.Projective.Generator.wedge_self (v : Obelisk.Projective.Vec) : Obelisk.Projective.Generator.wedge v v = 0
-/
#guard_msgs in
#check Obelisk.Projective.Generator.wedge_self

/--
info: 'Obelisk.Projective.Generator.wedge_smul_left' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Projective.Generator.wedge_smul_left

/--
info: Obelisk.Projective.Generator.wedge_smul_left (r : ℝ) (v w : Obelisk.Projective.Vec) :
  Obelisk.Projective.Generator.wedge (r • v) w = r * Obelisk.Projective.Generator.wedge v w
-/
#guard_msgs in
#check Obelisk.Projective.Generator.wedge_smul_left

/--
info: 'Obelisk.Projective.Generator.wedge_smul_right' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Projective.Generator.wedge_smul_right

/--
info: Obelisk.Projective.Generator.wedge_smul_right (r : ℝ) (v w : Obelisk.Projective.Vec) :
  Obelisk.Projective.Generator.wedge v (r • w) = r * Obelisk.Projective.Generator.wedge v w
-/
#guard_msgs in
#check Obelisk.Projective.Generator.wedge_smul_right

/--
info: def Obelisk.Projective.Generator.Incidence : Obelisk.Projective.Generator → Obelisk.Projective.Vec → Prop :=
fun (A : Obelisk.Projective.Generator) (v : Obelisk.Projective.Vec) =>
  Obelisk.Projective.Generator.wedge v (A.act v) = 0
-/
#guard_msgs in
#print Obelisk.Projective.Generator.Incidence

/--
info: 'Obelisk.Projective.Generator.incidence_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Projective.Generator.incidence_iff

/--
info: Obelisk.Projective.Generator.incidence_iff (A : Obelisk.Projective.Generator) (u w : ℝ) :
  A.Incidence (u, w) ↔ A.c * u ^ 2 - 2 * A.a * u * w - A.b * w ^ 2 = 0
-/
#guard_msgs in
#check Obelisk.Projective.Generator.incidence_iff

/--
info: 'Obelisk.Projective.Generator.incidence_smul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Projective.Generator.incidence_smul

/--
info: Obelisk.Projective.Generator.incidence_smul (A : Obelisk.Projective.Generator) (r : ℝ) (v : Obelisk.Projective.Vec) :
  A.Incidence (r • v) ↔ r ^ 2 = 0 ∨ A.Incidence v
-/
#guard_msgs in
#check Obelisk.Projective.Generator.incidence_smul

/--
info: 'Obelisk.Projective.Generator.discr_conical' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Projective.Generator.discr_conical

/--
info: Obelisk.Projective.Generator.discr_conical (x z t : ℝ) :
  { a := x, b := z - t, c := z + t }.discr = x ^ 2 + z ^ 2 - t ^ 2
-/
#guard_msgs in
#check Obelisk.Projective.Generator.discr_conical

/--
info: 'Obelisk.Projective.Generator.discr_eq_zero_iff_cone' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Projective.Generator.discr_eq_zero_iff_cone

/--
info: Obelisk.Projective.Generator.discr_eq_zero_iff_cone (x z t : ℝ) :
  { a := x, b := z - t, c := z + t }.discr = 0 ↔ x ^ 2 + z ^ 2 = t ^ 2
-/
#guard_msgs in
#check Obelisk.Projective.Generator.discr_eq_zero_iff_cone

/--
info: def Obelisk.Projective.Generator.killing : Obelisk.Projective.Generator → Obelisk.Projective.Generator → ℝ :=
fun (A B : Obelisk.Projective.Generator) => 8 * A.a * B.a + 4 * A.b * B.c + 4 * A.c * B.b
-/
#guard_msgs in
#print Obelisk.Projective.Generator.killing

/--
info: 'Obelisk.Projective.Generator.killing_self' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Projective.Generator.killing_self

/--
info: Obelisk.Projective.Generator.killing_self (A : Obelisk.Projective.Generator) : A.killing A = 8 * A.discr
-/
#guard_msgs in
#check Obelisk.Projective.Generator.killing_self

/--
info: 'Obelisk.Projective.Generator.killing_conical' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Projective.Generator.killing_conical

/--
info: Obelisk.Projective.Generator.killing_conical (x z t : ℝ) :
  { a := x, b := z - t, c := z + t }.killing { a := x, b := z - t, c := z + t } = 8 * (x ^ 2 + z ^ 2 - t ^ 2)
-/
#guard_msgs in
#check Obelisk.Projective.Generator.killing_conical

/--
info: def Obelisk.Projective.Generator.Exterior : Obelisk.Projective.Generator → Prop :=
fun (A : Obelisk.Projective.Generator) => 0 < A.discr
-/
#guard_msgs in
#print Obelisk.Projective.Generator.Exterior

/--
info: def Obelisk.Projective.Generator.Boundary : Obelisk.Projective.Generator → Prop :=
fun (A : Obelisk.Projective.Generator) => A.discr = 0 ∧ A ≠ 0
-/
#guard_msgs in
#print Obelisk.Projective.Generator.Boundary

/--
info: def Obelisk.Projective.Generator.Interior : Obelisk.Projective.Generator → Prop :=
fun (A : Obelisk.Projective.Generator) => A.discr < 0
-/
#guard_msgs in
#print Obelisk.Projective.Generator.Interior

/--
info: def Obelisk.Projective.Generator.Apex : Obelisk.Projective.Generator → Prop :=
fun (A : Obelisk.Projective.Generator) => A = 0
-/
#guard_msgs in
#print Obelisk.Projective.Generator.Apex

/--
info: 'Obelisk.Projective.Generator.boundary_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Projective.Generator.boundary_ne_zero

/--
info: Obelisk.Projective.Generator.boundary_ne_zero (A : Obelisk.Projective.Generator) : A.Boundary → A ≠ 0
-/
#guard_msgs in
#check Obelisk.Projective.Generator.boundary_ne_zero

/--
info: 'Obelisk.Projective.Generator.apex_fixes_all' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Projective.Generator.apex_fixes_all

/--
info: Obelisk.Projective.Generator.apex_fixes_all (A : Obelisk.Projective.Generator) (h : A.Apex)
  (v : Obelisk.Projective.Vec) : A.Incidence v
-/
#guard_msgs in
#check Obelisk.Projective.Generator.apex_fixes_all

/--
info: 'Obelisk.Projective.Generator.act_act_eq_discr_smul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Projective.Generator.act_act_eq_discr_smul

/--
info: Obelisk.Projective.Generator.act_act_eq_discr_smul (A : Obelisk.Projective.Generator) (v : Obelisk.Projective.Vec) :
  A.act (A.act v) = A.discr • v
-/
#guard_msgs in
#check Obelisk.Projective.Generator.act_act_eq_discr_smul

/--
info: 'Obelisk.Projective.Generator.nilpotent_of_discr_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Projective.Generator.nilpotent_of_discr_zero

/--
info: Obelisk.Projective.Generator.nilpotent_of_discr_zero (A : Obelisk.Projective.Generator) {v : Obelisk.Projective.Vec}
  (h : A.discr = 0) : A.act (A.act v) = 0
-/
#guard_msgs in
#check Obelisk.Projective.Generator.nilpotent_of_discr_zero
