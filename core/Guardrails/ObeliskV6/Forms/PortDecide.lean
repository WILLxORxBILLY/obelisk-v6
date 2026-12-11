import ObeliskV6.Forms.PortDecide

/-! # Guard entries for `ObeliskV6.Forms.PortDecide`. See `Guardrails.lean` for the rules. -/

set_option pp.funBinderTypes true
set_option pp.coercions.types true

/-! ## ObeliskV6.Forms.PortDecide — `core/ObeliskV6/Forms/PortDecide.lean` -/

/--
info: def ObeliskV6.Forms.PortDecide.isSqNat : Nat → Bool :=
fun (n : Nat) => n.sqrt * n.sqrt == n
-/
#guard_msgs in
#print ObeliskV6.Forms.PortDecide.isSqNat

/--
info: 'ObeliskV6.Forms.PortDecide.sqrt_of_sq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.PortDecide.sqrt_of_sq

/--
info: ObeliskV6.Forms.PortDecide.sqrt_of_sq (m : Nat) : (m * m).sqrt = m
-/
#guard_msgs in
#check ObeliskV6.Forms.PortDecide.sqrt_of_sq

/--
info: 'ObeliskV6.Forms.PortDecide.isSqNat_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.PortDecide.isSqNat_iff

/--
info: ObeliskV6.Forms.PortDecide.isSqNat_iff (n : Nat) : ObeliskV6.Forms.PortDecide.isSqNat n = true ↔ ∃ (m : Nat), m * m = n
-/
#guard_msgs in
#check ObeliskV6.Forms.PortDecide.isSqNat_iff

/--
info: 'ObeliskV6.Forms.PortDecide.sq_num_den' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.PortDecide.sq_num_den

/--
info: ObeliskV6.Forms.PortDecide.sq_num_den (s : Rat) : (s * s).num = s.num * s.num ∧ (s * s).den = s.den * s.den
-/
#guard_msgs in
#check ObeliskV6.Forms.PortDecide.sq_num_den

/--
info: def ObeliskV6.Forms.PortDecide.isSqRat : Rat → Bool :=
fun (q : Rat) =>
  decide (0 ≤ q.num) && ObeliskV6.Forms.PortDecide.isSqNat q.num.natAbs && ObeliskV6.Forms.PortDecide.isSqNat q.den
-/
#guard_msgs in
#print ObeliskV6.Forms.PortDecide.isSqRat

/--
info: 'ObeliskV6.Forms.PortDecide.num_div_den' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.PortDecide.num_div_den

/--
info: ObeliskV6.Forms.PortDecide.num_div_den (q : Rat) : q = (↑q.num : Rat) / (↑q.den : Rat)
-/
#guard_msgs in
#check ObeliskV6.Forms.PortDecide.num_div_den

/--
info: 'ObeliskV6.Forms.PortDecide.isSqRat_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.PortDecide.isSqRat_iff

/--
info: ObeliskV6.Forms.PortDecide.isSqRat_iff (q : Rat) :
  ObeliskV6.Forms.PortDecide.isSqRat q = true ↔ ObeliskV6.Forms.SquareClass.IsSquare q
-/
#guard_msgs in
#check ObeliskV6.Forms.PortDecide.isSqRat_iff

/--
info: def ObeliskV6.Forms.PortDecide.hasPort : ObeliskV6.Forms.SquareClass.T Rat → Bool :=
fun (A : ObeliskV6.Forms.SquareClass.T Rat) => ObeliskV6.Forms.PortDecide.isSqRat A.sq
-/
#guard_msgs in
#print ObeliskV6.Forms.PortDecide.hasPort

/--
info: 'ObeliskV6.Forms.PortDecide.hasPort_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.PortDecide.hasPort_iff

/--
info: ObeliskV6.Forms.PortDecide.hasPort_iff (A : ObeliskV6.Forms.SquareClass.T Rat) :
  ObeliskV6.Forms.PortDecide.hasPort A = true ↔ ∃ (u : Rat), ∃ (w : Rat), ObeliskV6.Forms.SquareClass.IsPort A u w
-/
#guard_msgs in
#check ObeliskV6.Forms.PortDecide.hasPort_iff

/--
info: 'ObeliskV6.Forms.PortDecide.hasPort_J' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.PortDecide.hasPort_J

/--
info: ObeliskV6.Forms.PortDecide.hasPort_J : ObeliskV6.Forms.PortDecide.hasPort ObeliskV6.Forms.SquareClass.J = false
-/
#guard_msgs in
#check ObeliskV6.Forms.PortDecide.hasPort_J

/--
info: 'ObeliskV6.Forms.PortDecide.hasPort_Z' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.PortDecide.hasPort_Z

/--
info: ObeliskV6.Forms.PortDecide.hasPort_Z : ObeliskV6.Forms.PortDecide.hasPort { a := 1, b := 0, c := 0 } = true
-/
#guard_msgs in
#check ObeliskV6.Forms.PortDecide.hasPort_Z

/--
info: 'ObeliskV6.Forms.PortDecide.hasPort_three' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.PortDecide.hasPort_three

/--
info: ObeliskV6.Forms.PortDecide.hasPort_three : ObeliskV6.Forms.PortDecide.hasPort { a := 0, b := 3, c := 1 } = false
-/
#guard_msgs in
#check ObeliskV6.Forms.PortDecide.hasPort_three
