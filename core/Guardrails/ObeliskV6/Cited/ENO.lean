import ObeliskV6.Cited.ENO

/-! # Guard entries for `ObeliskV6.Cited.ENO`. See `Guardrails.lean` for the rules. -/

set_option pp.funBinderTypes true
set_option pp.coercions.types true

/-! ## Cited: Etingof–Nikshych–Ostrik, arXiv:0909.3140v2 — `ObeliskV6/Cited/ENO.lean` -/

/--
info: def ObeliskV6.Cited.ENO.Prop_10_3_cyclic : Nat → Prop :=
fun (n : Nat) =>
  ((ObeliskV6.Forms.Hyperbolic.lagrangians n).all fun (L : List (Nat × Nat)) =>
      (ObeliskV6.Forms.Hyperbolic.divisors n).any fun (d : Nat) => ObeliskV6.Forms.Hyperbolic.Ldlist n d == L) =
    true
-/
#guard_msgs in
#print ObeliskV6.Cited.ENO.Prop_10_3_cyclic

/--
info: def ObeliskV6.Cited.ENO.GradeOneClass : (Nat × Nat) × Nat × Nat → Nat → Prop :=
fun (c1 : (Nat × Nat) × Nat × Nat) (k : Nat) =>
  c1 ∈ ObeliskV6.Forms.Orthogonal.symmetries ∧ ObeliskV6.Forms.Orthogonal.kerCount c1 = k
-/
#guard_msgs in
#print ObeliskV6.Cited.ENO.GradeOneClass

/--
info: 'ObeliskV6.Cited.ENO.Prop_10_3_cyclic_checked' does not depend on any axioms
-/
#guard_msgs in
#print axioms ObeliskV6.Cited.ENO.Prop_10_3_cyclic_checked

/--
info: ObeliskV6.Cited.ENO.Prop_10_3_cyclic_checked (n : Nat) :
  n ∈ [1, 2, 3, 4, 5, 6, 7] → ObeliskV6.Cited.ENO.Prop_10_3_cyclic n
-/
#guard_msgs in
#check ObeliskV6.Cited.ENO.Prop_10_3_cyclic_checked

/-! ## ObeliskV6.Cited.ENO — `ObeliskV6/Cited/ENO.lean` -/

/--
info: 'ObeliskV6.Cited.ENO.Prop_10_3_cyclic_all' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Cited.ENO.Prop_10_3_cyclic_all

/--
info: ObeliskV6.Cited.ENO.Prop_10_3_cyclic_all (n : Nat) : ObeliskV6.Cited.ENO.Prop_10_3_cyclic n
-/
#guard_msgs in
#check ObeliskV6.Cited.ENO.Prop_10_3_cyclic_all
