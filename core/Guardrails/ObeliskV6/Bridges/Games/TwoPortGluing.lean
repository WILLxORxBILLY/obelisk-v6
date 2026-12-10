import ObeliskV6.Bridges.Games.TwoPortGluing

/-! # Guard entries for `ObeliskV6.Bridges.Games.TwoPortGluing`. See `Guardrails.lean` for the rules. -/

set_option pp.funBinderTypes true
set_option pp.coercions.types true

/-! ## ObeliskV6.Bridges.Games.TwoPortGluing — `core/ObeliskV6/Bridges/Games/TwoPortGluing.lean` -/

/--
info: def ObeliskV6.Bridges.Games.TwoPortGluing.rank : Int → Int → Int :=
fun (E V : Int) => E - V + 1
-/
#guard_msgs in
#print ObeliskV6.Bridges.Games.TwoPortGluing.rank

/--
info: 'ObeliskV6.Bridges.Games.TwoPortGluing.glue_rank' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.Games.TwoPortGluing.glue_rank

/--
info: ObeliskV6.Bridges.Games.TwoPortGluing.glue_rank (E₁ V₁ E₂ V₂ m : Int) :
  ObeliskV6.Bridges.Games.TwoPortGluing.rank (E₁ + E₂) (V₁ + V₂ - m) =
    ObeliskV6.Bridges.Games.TwoPortGluing.rank E₁ V₁ + ObeliskV6.Bridges.Games.TwoPortGluing.rank E₂ V₂ + (m - 1)
-/
#guard_msgs in
#check ObeliskV6.Bridges.Games.TwoPortGluing.glue_rank

/--
info: def ObeliskV6.Bridges.Games.TwoPortGluing.sg : Bool → Rat :=
fun (b : Bool) => if b = true then -1 else 1
-/
#guard_msgs in
#print ObeliskV6.Bridges.Games.TwoPortGluing.sg

/--
info: def ObeliskV6.Bridges.Games.TwoPortGluing.law : Rat → Bool → Rat :=
fun (c : Rat) (s : Bool) => (1 + c * ObeliskV6.Bridges.Games.TwoPortGluing.sg s) / 2
-/
#guard_msgs in
#print ObeliskV6.Bridges.Games.TwoPortGluing.law

/--
info: 'ObeliskV6.Bridges.Games.TwoPortGluing.law_mean' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.Games.TwoPortGluing.law_mean

/--
info: ObeliskV6.Bridges.Games.TwoPortGluing.law_mean (c : Rat) :
  ObeliskV6.Bridges.Games.TwoPortGluing.law c false * 1 + ObeliskV6.Bridges.Games.TwoPortGluing.law c true * -1 = c
-/
#guard_msgs in
#check ObeliskV6.Bridges.Games.TwoPortGluing.law_mean

/--
info: 'ObeliskV6.Bridges.Games.TwoPortGluing.series' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.Games.TwoPortGluing.series

/--
info: ObeliskV6.Bridges.Games.TwoPortGluing.series (cx cy : Rat) :
  ObeliskV6.Bridges.Games.TwoPortGluing.law cx false * ObeliskV6.Bridges.Games.TwoPortGluing.law cy false +
        ObeliskV6.Bridges.Games.TwoPortGluing.law cx true * ObeliskV6.Bridges.Games.TwoPortGluing.law cy true -
      (ObeliskV6.Bridges.Games.TwoPortGluing.law cx false * ObeliskV6.Bridges.Games.TwoPortGluing.law cy true +
        ObeliskV6.Bridges.Games.TwoPortGluing.law cx true * ObeliskV6.Bridges.Games.TwoPortGluing.law cy false) =
    cx * cy
-/
#guard_msgs in
#check ObeliskV6.Bridges.Games.TwoPortGluing.series

/--
info: 'ObeliskV6.Bridges.Games.TwoPortGluing.agree_prob' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.Games.TwoPortGluing.agree_prob

/--
info: ObeliskV6.Bridges.Games.TwoPortGluing.agree_prob (cx cy : Rat) :
  ObeliskV6.Bridges.Games.TwoPortGluing.law cx false * ObeliskV6.Bridges.Games.TwoPortGluing.law cy false +
      ObeliskV6.Bridges.Games.TwoPortGluing.law cx true * ObeliskV6.Bridges.Games.TwoPortGluing.law cy true =
    (1 + cx * cy) / 2
-/
#guard_msgs in
#check ObeliskV6.Bridges.Games.TwoPortGluing.agree_prob

/--
info: def ObeliskV6.Bridges.Games.TwoPortGluing.oplus : Rat → Rat → Rat :=
fun (a b : Rat) => (a + b) / (1 + a * b)
-/
#guard_msgs in
#print ObeliskV6.Bridges.Games.TwoPortGluing.oplus

/--
info: 'ObeliskV6.Bridges.Games.TwoPortGluing.ne_of_pos' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.Games.TwoPortGluing.ne_of_pos

/--
info: ObeliskV6.Bridges.Games.TwoPortGluing.ne_of_pos {x : Rat} (h : 0 < x) : x ≠ 0
-/
#guard_msgs in
#check ObeliskV6.Bridges.Games.TwoPortGluing.ne_of_pos

/--
info: 'ObeliskV6.Bridges.Games.TwoPortGluing.parallel' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.Games.TwoPortGluing.parallel

/--
info: ObeliskV6.Bridges.Games.TwoPortGluing.parallel (cx cy : Rat) (h : 0 < 1 + cx * cy) :
  (ObeliskV6.Bridges.Games.TwoPortGluing.law cx false * ObeliskV6.Bridges.Games.TwoPortGluing.law cy false -
        ObeliskV6.Bridges.Games.TwoPortGluing.law cx true * ObeliskV6.Bridges.Games.TwoPortGluing.law cy true) /
      (ObeliskV6.Bridges.Games.TwoPortGluing.law cx false * ObeliskV6.Bridges.Games.TwoPortGluing.law cy false +
        ObeliskV6.Bridges.Games.TwoPortGluing.law cx true * ObeliskV6.Bridges.Games.TwoPortGluing.law cy true) =
    ObeliskV6.Bridges.Games.TwoPortGluing.oplus cx cy
-/
#guard_msgs in
#check ObeliskV6.Bridges.Games.TwoPortGluing.parallel

/--
info: 'ObeliskV6.Bridges.Games.TwoPortGluing.oplus_comm' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.Games.TwoPortGluing.oplus_comm

/--
info: ObeliskV6.Bridges.Games.TwoPortGluing.oplus_comm (a b : Rat) :
  ObeliskV6.Bridges.Games.TwoPortGluing.oplus a b = ObeliskV6.Bridges.Games.TwoPortGluing.oplus b a
-/
#guard_msgs in
#check ObeliskV6.Bridges.Games.TwoPortGluing.oplus_comm

/--
info: 'ObeliskV6.Bridges.Games.TwoPortGluing.oplus_assoc' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.Games.TwoPortGluing.oplus_assoc

/--
info: ObeliskV6.Bridges.Games.TwoPortGluing.oplus_assoc (a b c : Rat) (hab : 0 < 1 + a * b) (hbc : 0 < 1 + b * c)
  (h3 : 0 < 1 + a * b + b * c + c * a) :
  ObeliskV6.Bridges.Games.TwoPortGluing.oplus (ObeliskV6.Bridges.Games.TwoPortGluing.oplus a b) c =
    ObeliskV6.Bridges.Games.TwoPortGluing.oplus a (ObeliskV6.Bridges.Games.TwoPortGluing.oplus b c)
-/
#guard_msgs in
#check ObeliskV6.Bridges.Games.TwoPortGluing.oplus_assoc

/--
info: def ObeliskV6.Bridges.Games.TwoPortGluing.dual : Rat → Rat :=
fun (c : Rat) => (1 - c) / (1 + c)
-/
#guard_msgs in
#print ObeliskV6.Bridges.Games.TwoPortGluing.dual

/--
info: 'ObeliskV6.Bridges.Games.TwoPortGluing.dual_pos_den' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.Games.TwoPortGluing.dual_pos_den

/--
info: ObeliskV6.Bridges.Games.TwoPortGluing.dual_pos_den (c : Rat) (h : 0 < 1 + c) :
  0 < 1 + ObeliskV6.Bridges.Games.TwoPortGluing.dual c
-/
#guard_msgs in
#check ObeliskV6.Bridges.Games.TwoPortGluing.dual_pos_den

/--
info: 'ObeliskV6.Bridges.Games.TwoPortGluing.dual_dual' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.Games.TwoPortGluing.dual_dual

/--
info: ObeliskV6.Bridges.Games.TwoPortGluing.dual_dual (c : Rat) (h : 0 < 1 + c) :
  ObeliskV6.Bridges.Games.TwoPortGluing.dual (ObeliskV6.Bridges.Games.TwoPortGluing.dual c) = c
-/
#guard_msgs in
#check ObeliskV6.Bridges.Games.TwoPortGluing.dual_dual

/--
info: 'ObeliskV6.Bridges.Games.TwoPortGluing.dual_series' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.Games.TwoPortGluing.dual_series

/--
info: ObeliskV6.Bridges.Games.TwoPortGluing.dual_series (a b : Rat) (ha : 0 < 1 + a) (hb : 0 < 1 + b) (hab : 0 < 1 + a * b) :
  ObeliskV6.Bridges.Games.TwoPortGluing.dual (a * b) =
    ObeliskV6.Bridges.Games.TwoPortGluing.oplus (ObeliskV6.Bridges.Games.TwoPortGluing.dual a)
      (ObeliskV6.Bridges.Games.TwoPortGluing.dual b)
-/
#guard_msgs in
#check ObeliskV6.Bridges.Games.TwoPortGluing.dual_series

/--
info: 'ObeliskV6.Bridges.Games.TwoPortGluing.dual_parallel' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.Games.TwoPortGluing.dual_parallel

/--
info: ObeliskV6.Bridges.Games.TwoPortGluing.dual_parallel (a b : Rat) (ha : 0 < 1 + a) (hb : 0 < 1 + b)
  (hab : 0 < 1 + a * b) :
  ObeliskV6.Bridges.Games.TwoPortGluing.dual (ObeliskV6.Bridges.Games.TwoPortGluing.oplus a b) =
    ObeliskV6.Bridges.Games.TwoPortGluing.dual a * ObeliskV6.Bridges.Games.TwoPortGluing.dual b
-/
#guard_msgs in
#check ObeliskV6.Bridges.Games.TwoPortGluing.dual_parallel

/--
info: 'ObeliskV6.Bridges.Games.TwoPortGluing.dual_selfdual_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.Games.TwoPortGluing.dual_selfdual_iff

/--
info: ObeliskV6.Bridges.Games.TwoPortGluing.dual_selfdual_iff (c : Rat) (h : 0 < 1 + c) :
  ObeliskV6.Bridges.Games.TwoPortGluing.dual c = c ↔ c * c + 2 * c = 1
-/
#guard_msgs in
#check ObeliskV6.Bridges.Games.TwoPortGluing.dual_selfdual_iff

/--
info: def ObeliskV6.Bridges.Games.TwoPortGluing.opRatio : Rat → Rat :=
fun (c : Rat) => 2 / (1 + c)
-/
#guard_msgs in
#print ObeliskV6.Bridges.Games.TwoPortGluing.opRatio

/--
info: def ObeliskV6.Bridges.Games.TwoPortGluing.specRatio : Rat → Rat :=
fun (c : Rat) => 1 + c
-/
#guard_msgs in
#print ObeliskV6.Bridges.Games.TwoPortGluing.specRatio

/--
info: 'ObeliskV6.Bridges.Games.TwoPortGluing.spec_from_op' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.Games.TwoPortGluing.spec_from_op

/--
info: ObeliskV6.Bridges.Games.TwoPortGluing.spec_from_op (c : Rat) :
  1 / ObeliskV6.Bridges.Games.TwoPortGluing.specRatio c = ObeliskV6.Bridges.Games.TwoPortGluing.opRatio c / 2
-/
#guard_msgs in
#check ObeliskV6.Bridges.Games.TwoPortGluing.spec_from_op

/--
info: 'ObeliskV6.Bridges.Games.TwoPortGluing.split' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.Games.TwoPortGluing.split

/--
info: ObeliskV6.Bridges.Games.TwoPortGluing.split (c : Rat) (h : 0 < 1 + c) :
  ObeliskV6.Bridges.Games.TwoPortGluing.opRatio c * ObeliskV6.Bridges.Games.TwoPortGluing.specRatio c = 2
-/
#guard_msgs in
#check ObeliskV6.Bridges.Games.TwoPortGluing.split

/--
info: 'ObeliskV6.Bridges.Games.TwoPortGluing.balanced_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.Games.TwoPortGluing.balanced_iff

/--
info: ObeliskV6.Bridges.Games.TwoPortGluing.balanced_iff (c : Rat) (h : 0 < 1 + c) :
  ObeliskV6.Bridges.Games.TwoPortGluing.opRatio c = ObeliskV6.Bridges.Games.TwoPortGluing.specRatio c ↔
    (1 + c) * (1 + c) = 2
-/
#guard_msgs in
#check ObeliskV6.Bridges.Games.TwoPortGluing.balanced_iff
