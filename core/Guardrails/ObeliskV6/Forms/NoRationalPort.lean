import ObeliskV6.Forms.NoRationalPort

/-! # Guard entries for `ObeliskV6.Forms.NoRationalPort`. See `Guardrails.lean` for the rules. -/

set_option pp.funBinderTypes true
set_option pp.coercions.types true

/-! ## ObeliskV6.Forms.NoRationalPort — `core/ObeliskV6/Forms/NoRationalPort.lean` -/

/--
info: 'ObeliskV6.Forms.NoRationalPort.three_dvd_sq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.NoRationalPort.three_dvd_sq

/--
info: ObeliskV6.Forms.NoRationalPort.three_dvd_sq (a : Int) (h : 3 ∣ a * a) : 3 ∣ a
-/
#guard_msgs in
#check ObeliskV6.Forms.NoRationalPort.three_dvd_sq

/--
info: 'ObeliskV6.Forms.NoRationalPort.no_sqrt3' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.NoRationalPort.no_sqrt3

/--
info: ObeliskV6.Forms.NoRationalPort.no_sqrt3 (a b : Int) (h : a * a = 3 * (b * b)) : b = 0
-/
#guard_msgs in
#check ObeliskV6.Forms.NoRationalPort.no_sqrt3

/--
info: 'ObeliskV6.Forms.NoRationalPort.no_rational_port' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.NoRationalPort.no_rational_port

/--
info: ObeliskV6.Forms.NoRationalPort.no_rational_port (u w : Rat)
  (h : (ObeliskV6.Forms.BinaryForm.remainder 1 0 (1 / 2)).val u w = 0) : u = 0 ∧ w = 0
-/
#guard_msgs in
#check ObeliskV6.Forms.NoRationalPort.no_rational_port

/--
info: 'ObeliskV6.Forms.NoRationalPort.remainder_exterior' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.NoRationalPort.remainder_exterior

/--
info: ObeliskV6.Forms.NoRationalPort.remainder_exterior : (ObeliskV6.Forms.BinaryForm.remainder 1 0 (1 / 2)).det = -3 / 16
-/
#guard_msgs in
#check ObeliskV6.Forms.NoRationalPort.remainder_exterior
