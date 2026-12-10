import Obelisk.Readings.MeridianSymmetry

/-! # Guard entries for `Obelisk.Readings.MeridianSymmetry`. See `Guardrails.lean` for the rules. -/

set_option pp.funBinderTypes true
set_option pp.coercions.types true

/-! ## `Obelisk/Readings/MeridianSymmetry.lean` -/

/--
info: def Obelisk.MeridianSymmetry.Sign.mul : Obelisk.MeridianSymmetry.Sign →
  Obelisk.MeridianSymmetry.Sign → Obelisk.MeridianSymmetry.Sign :=
fun (x x_1 : Obelisk.MeridianSymmetry.Sign) =>
  match x, x_1 with
  | Obelisk.MeridianSymmetry.Sign.pos, s => s
  | Obelisk.MeridianSymmetry.Sign.neg, Obelisk.MeridianSymmetry.Sign.pos => Obelisk.MeridianSymmetry.Sign.neg
  | Obelisk.MeridianSymmetry.Sign.neg, Obelisk.MeridianSymmetry.Sign.neg => Obelisk.MeridianSymmetry.Sign.pos
-/
#guard_msgs in
#print Obelisk.MeridianSymmetry.Sign.mul

/--
info: 'Obelisk.MeridianSymmetry.Sign.mul_assoc' does not depend on any axioms
-/
#guard_msgs in
#print axioms Obelisk.MeridianSymmetry.Sign.mul_assoc

/--
info: Obelisk.MeridianSymmetry.Sign.mul_assoc (a b c : Obelisk.MeridianSymmetry.Sign) : (a.mul b).mul c = a.mul (b.mul c)
-/
#guard_msgs in
#check Obelisk.MeridianSymmetry.Sign.mul_assoc

/--
info: 'Obelisk.MeridianSymmetry.Sign.mul_comm' does not depend on any axioms
-/
#guard_msgs in
#print axioms Obelisk.MeridianSymmetry.Sign.mul_comm

/--
info: Obelisk.MeridianSymmetry.Sign.mul_comm (a b : Obelisk.MeridianSymmetry.Sign) : a.mul b = b.mul a
-/
#guard_msgs in
#check Obelisk.MeridianSymmetry.Sign.mul_comm

/--
info: 'Obelisk.MeridianSymmetry.Sign.mul_self' does not depend on any axioms
-/
#guard_msgs in
#print axioms Obelisk.MeridianSymmetry.Sign.mul_self

/--
info: Obelisk.MeridianSymmetry.Sign.mul_self (a : Obelisk.MeridianSymmetry.Sign) : a.mul a = Obelisk.MeridianSymmetry.Sign.pos
-/
#guard_msgs in
#check Obelisk.MeridianSymmetry.Sign.mul_self

/--
info: 'Obelisk.MeridianSymmetry.Sign.mul_pos' does not depend on any axioms
-/
#guard_msgs in
#print axioms Obelisk.MeridianSymmetry.Sign.mul_pos

/--
info: Obelisk.MeridianSymmetry.Sign.mul_pos (a : Obelisk.MeridianSymmetry.Sign) : a.mul Obelisk.MeridianSymmetry.Sign.pos = a
-/
#guard_msgs in
#check Obelisk.MeridianSymmetry.Sign.mul_pos

/--
info: 'Obelisk.MeridianSymmetry.Sign.pos_mul' does not depend on any axioms
-/
#guard_msgs in
#print axioms Obelisk.MeridianSymmetry.Sign.pos_mul

/--
info: Obelisk.MeridianSymmetry.Sign.pos_mul (a : Obelisk.MeridianSymmetry.Sign) : Obelisk.MeridianSymmetry.Sign.pos.mul a = a
-/
#guard_msgs in
#check Obelisk.MeridianSymmetry.Sign.pos_mul

/--
info: def Obelisk.MeridianSymmetry.smul : Obelisk.MeridianSymmetry.Sign → Int → Int :=
fun (x : Obelisk.MeridianSymmetry.Sign) (x_1 : Int) =>
  match x, x_1 with
  | Obelisk.MeridianSymmetry.Sign.pos, n => n
  | Obelisk.MeridianSymmetry.Sign.neg, n => -n
-/
#guard_msgs in
#print Obelisk.MeridianSymmetry.smul

/--
info: def Obelisk.MeridianSymmetry.e : Obelisk.MeridianSymmetry.Sym :=
{ swap := false, ex := Obelisk.MeridianSymmetry.Sign.pos, ey := Obelisk.MeridianSymmetry.Sign.pos }
-/
#guard_msgs in
#print Obelisk.MeridianSymmetry.e

/--
info: def Obelisk.MeridianSymmetry.sy : Obelisk.MeridianSymmetry.Sym :=
{ swap := false, ex := Obelisk.MeridianSymmetry.Sign.pos, ey := Obelisk.MeridianSymmetry.Sign.neg }
-/
#guard_msgs in
#print Obelisk.MeridianSymmetry.sy

/--
info: def Obelisk.MeridianSymmetry.sx : Obelisk.MeridianSymmetry.Sym :=
{ swap := false, ex := Obelisk.MeridianSymmetry.Sign.neg, ey := Obelisk.MeridianSymmetry.Sign.pos }
-/
#guard_msgs in
#print Obelisk.MeridianSymmetry.sx

/--
info: def Obelisk.MeridianSymmetry.c : Obelisk.MeridianSymmetry.Sym :=
{ swap := false, ex := Obelisk.MeridianSymmetry.Sign.neg, ey := Obelisk.MeridianSymmetry.Sign.neg }
-/
#guard_msgs in
#print Obelisk.MeridianSymmetry.c

/--
info: def Obelisk.MeridianSymmetry.s1 : Obelisk.MeridianSymmetry.Sym :=
{ swap := true, ex := Obelisk.MeridianSymmetry.Sign.pos, ey := Obelisk.MeridianSymmetry.Sign.pos }
-/
#guard_msgs in
#print Obelisk.MeridianSymmetry.s1

/--
info: def Obelisk.MeridianSymmetry.r : Obelisk.MeridianSymmetry.Sym :=
{ swap := true, ex := Obelisk.MeridianSymmetry.Sign.neg, ey := Obelisk.MeridianSymmetry.Sign.pos }
-/
#guard_msgs in
#print Obelisk.MeridianSymmetry.r

/--
info: def Obelisk.MeridianSymmetry.r3 : Obelisk.MeridianSymmetry.Sym :=
{ swap := true, ex := Obelisk.MeridianSymmetry.Sign.pos, ey := Obelisk.MeridianSymmetry.Sign.neg }
-/
#guard_msgs in
#print Obelisk.MeridianSymmetry.r3

/--
info: def Obelisk.MeridianSymmetry.s2 : Obelisk.MeridianSymmetry.Sym :=
{ swap := true, ex := Obelisk.MeridianSymmetry.Sign.neg, ey := Obelisk.MeridianSymmetry.Sign.neg }
-/
#guard_msgs in
#print Obelisk.MeridianSymmetry.s2

/--
info: def Obelisk.MeridianSymmetry.elts : List Obelisk.MeridianSymmetry.Sym :=
[Obelisk.MeridianSymmetry.e, Obelisk.MeridianSymmetry.sy, Obelisk.MeridianSymmetry.sx, Obelisk.MeridianSymmetry.c,
  Obelisk.MeridianSymmetry.s1, Obelisk.MeridianSymmetry.r, Obelisk.MeridianSymmetry.r3, Obelisk.MeridianSymmetry.s2]
-/
#guard_msgs in
#print Obelisk.MeridianSymmetry.elts

/--
info: def Obelisk.MeridianSymmetry.Sym.mul : Obelisk.MeridianSymmetry.Sym →
  Obelisk.MeridianSymmetry.Sym → Obelisk.MeridianSymmetry.Sym :=
fun (g h : Obelisk.MeridianSymmetry.Sym) =>
  { swap := g.swap != h.swap, ex := g.ex.mul (if g.swap = true then h.ey else h.ex),
    ey := g.ey.mul (if g.swap = true then h.ex else h.ey) }
-/
#guard_msgs in
#print Obelisk.MeridianSymmetry.Sym.mul

/--
info: def Obelisk.MeridianSymmetry.Sym.inv : Obelisk.MeridianSymmetry.Sym → Obelisk.MeridianSymmetry.Sym :=
fun (g : Obelisk.MeridianSymmetry.Sym) =>
  { swap := g.swap, ex := if g.swap = true then g.ey else g.ex, ey := if g.swap = true then g.ex else g.ey }
-/
#guard_msgs in
#print Obelisk.MeridianSymmetry.Sym.inv

/--
info: def Obelisk.MeridianSymmetry.act : Obelisk.MeridianSymmetry.Sym →
  Obelisk.MeridianSymmetry.Plane → Obelisk.MeridianSymmetry.Plane :=
fun (g : Obelisk.MeridianSymmetry.Sym) (p : Obelisk.MeridianSymmetry.Plane) =>
  have a := if g.swap = true then p.y else p.x;
  have b := if g.swap = true then p.x else p.y;
  { x := Obelisk.MeridianSymmetry.smul g.ex a, y := Obelisk.MeridianSymmetry.smul g.ey b }
-/
#guard_msgs in
#print Obelisk.MeridianSymmetry.act

/--
info: 'Obelisk.MeridianSymmetry.act_e' does not depend on any axioms
-/
#guard_msgs in
#print axioms Obelisk.MeridianSymmetry.act_e

/--
info: Obelisk.MeridianSymmetry.act_e (x y : Int) :
  Obelisk.MeridianSymmetry.act Obelisk.MeridianSymmetry.e { x := x, y := y } = { x := x, y := y }
-/
#guard_msgs in
#check Obelisk.MeridianSymmetry.act_e

/--
info: 'Obelisk.MeridianSymmetry.act_sy' does not depend on any axioms
-/
#guard_msgs in
#print axioms Obelisk.MeridianSymmetry.act_sy

/--
info: Obelisk.MeridianSymmetry.act_sy (x y : Int) :
  Obelisk.MeridianSymmetry.act Obelisk.MeridianSymmetry.sy { x := x, y := y } = { x := x, y := -y }
-/
#guard_msgs in
#check Obelisk.MeridianSymmetry.act_sy

/--
info: 'Obelisk.MeridianSymmetry.act_sx' does not depend on any axioms
-/
#guard_msgs in
#print axioms Obelisk.MeridianSymmetry.act_sx

/--
info: Obelisk.MeridianSymmetry.act_sx (x y : Int) :
  Obelisk.MeridianSymmetry.act Obelisk.MeridianSymmetry.sx { x := x, y := y } = { x := -x, y := y }
-/
#guard_msgs in
#check Obelisk.MeridianSymmetry.act_sx

/--
info: 'Obelisk.MeridianSymmetry.act_c' does not depend on any axioms
-/
#guard_msgs in
#print axioms Obelisk.MeridianSymmetry.act_c

/--
info: Obelisk.MeridianSymmetry.act_c (x y : Int) :
  Obelisk.MeridianSymmetry.act Obelisk.MeridianSymmetry.c { x := x, y := y } = { x := -x, y := -y }
-/
#guard_msgs in
#check Obelisk.MeridianSymmetry.act_c

/--
info: 'Obelisk.MeridianSymmetry.act_s1' does not depend on any axioms
-/
#guard_msgs in
#print axioms Obelisk.MeridianSymmetry.act_s1

/--
info: Obelisk.MeridianSymmetry.act_s1 (x y : Int) :
  Obelisk.MeridianSymmetry.act Obelisk.MeridianSymmetry.s1 { x := x, y := y } = { x := y, y := x }
-/
#guard_msgs in
#check Obelisk.MeridianSymmetry.act_s1

/--
info: 'Obelisk.MeridianSymmetry.act_r' does not depend on any axioms
-/
#guard_msgs in
#print axioms Obelisk.MeridianSymmetry.act_r

/--
info: Obelisk.MeridianSymmetry.act_r (x y : Int) :
  Obelisk.MeridianSymmetry.act Obelisk.MeridianSymmetry.r { x := x, y := y } = { x := -y, y := x }
-/
#guard_msgs in
#check Obelisk.MeridianSymmetry.act_r

/--
info: 'Obelisk.MeridianSymmetry.act_r3' does not depend on any axioms
-/
#guard_msgs in
#print axioms Obelisk.MeridianSymmetry.act_r3

/--
info: Obelisk.MeridianSymmetry.act_r3 (x y : Int) :
  Obelisk.MeridianSymmetry.act Obelisk.MeridianSymmetry.r3 { x := x, y := y } = { x := y, y := -x }
-/
#guard_msgs in
#check Obelisk.MeridianSymmetry.act_r3

/--
info: 'Obelisk.MeridianSymmetry.act_s2' does not depend on any axioms
-/
#guard_msgs in
#print axioms Obelisk.MeridianSymmetry.act_s2

/--
info: Obelisk.MeridianSymmetry.act_s2 (x y : Int) :
  Obelisk.MeridianSymmetry.act Obelisk.MeridianSymmetry.s2 { x := x, y := y } = { x := -y, y := -x }
-/
#guard_msgs in
#check Obelisk.MeridianSymmetry.act_s2

/--
info: 'Obelisk.MeridianSymmetry.smul_mul' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms Obelisk.MeridianSymmetry.smul_mul

/--
info: Obelisk.MeridianSymmetry.smul_mul (a b : Obelisk.MeridianSymmetry.Sign) (n : Int) :
  Obelisk.MeridianSymmetry.smul (a.mul b) n = Obelisk.MeridianSymmetry.smul a (Obelisk.MeridianSymmetry.smul b n)
-/
#guard_msgs in
#check Obelisk.MeridianSymmetry.smul_mul

/--
info: 'Obelisk.MeridianSymmetry.act_mul' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms Obelisk.MeridianSymmetry.act_mul

/--
info: Obelisk.MeridianSymmetry.act_mul (g h : Obelisk.MeridianSymmetry.Sym) (p : Obelisk.MeridianSymmetry.Plane) :
  Obelisk.MeridianSymmetry.act (g.mul h) p = Obelisk.MeridianSymmetry.act g (Obelisk.MeridianSymmetry.act h p)
-/
#guard_msgs in
#check Obelisk.MeridianSymmetry.act_mul

/--
info: 'Obelisk.MeridianSymmetry.mul_assoc' does not depend on any axioms
-/
#guard_msgs in
#print axioms Obelisk.MeridianSymmetry.mul_assoc

/--
info: Obelisk.MeridianSymmetry.mul_assoc (a b c : Obelisk.MeridianSymmetry.Sym) : (a.mul b).mul c = a.mul (b.mul c)
-/
#guard_msgs in
#check Obelisk.MeridianSymmetry.mul_assoc

/--
info: 'Obelisk.MeridianSymmetry.mul_one' does not depend on any axioms
-/
#guard_msgs in
#print axioms Obelisk.MeridianSymmetry.mul_one

/--
info: Obelisk.MeridianSymmetry.mul_one (g : Obelisk.MeridianSymmetry.Sym) : g.mul Obelisk.MeridianSymmetry.e = g
-/
#guard_msgs in
#check Obelisk.MeridianSymmetry.mul_one

/--
info: 'Obelisk.MeridianSymmetry.one_mul' does not depend on any axioms
-/
#guard_msgs in
#print axioms Obelisk.MeridianSymmetry.one_mul

/--
info: Obelisk.MeridianSymmetry.one_mul (g : Obelisk.MeridianSymmetry.Sym) : Obelisk.MeridianSymmetry.e.mul g = g
-/
#guard_msgs in
#check Obelisk.MeridianSymmetry.one_mul

/--
info: 'Obelisk.MeridianSymmetry.mul_inv' does not depend on any axioms
-/
#guard_msgs in
#print axioms Obelisk.MeridianSymmetry.mul_inv

/--
info: Obelisk.MeridianSymmetry.mul_inv (g : Obelisk.MeridianSymmetry.Sym) : g.mul g.inv = Obelisk.MeridianSymmetry.e
-/
#guard_msgs in
#check Obelisk.MeridianSymmetry.mul_inv

/--
info: 'Obelisk.MeridianSymmetry.inv_mul' does not depend on any axioms
-/
#guard_msgs in
#print axioms Obelisk.MeridianSymmetry.inv_mul

/--
info: Obelisk.MeridianSymmetry.inv_mul (g : Obelisk.MeridianSymmetry.Sym) : g.inv.mul g = Obelisk.MeridianSymmetry.e
-/
#guard_msgs in
#check Obelisk.MeridianSymmetry.inv_mul

/--
info: def Obelisk.MeridianSymmetry.probe : Obelisk.MeridianSymmetry.Plane :=
{ x := 1, y := 2 }
-/
#guard_msgs in
#print Obelisk.MeridianSymmetry.probe

/--
info: def Obelisk.MeridianSymmetry.decode : Obelisk.MeridianSymmetry.Plane → Obelisk.MeridianSymmetry.Sym :=
fun (p : Obelisk.MeridianSymmetry.Plane) =>
  { swap := p.x.natAbs == 2,
    ex := if p.x < 0 then Obelisk.MeridianSymmetry.Sign.neg else Obelisk.MeridianSymmetry.Sign.pos,
    ey := if p.y < 0 then Obelisk.MeridianSymmetry.Sign.neg else Obelisk.MeridianSymmetry.Sign.pos }
-/
#guard_msgs in
#print Obelisk.MeridianSymmetry.decode

/--
info: 'Obelisk.MeridianSymmetry.decode_probe' does not depend on any axioms
-/
#guard_msgs in
#print axioms Obelisk.MeridianSymmetry.decode_probe

/--
info: Obelisk.MeridianSymmetry.decode_probe (g : Obelisk.MeridianSymmetry.Sym) :
  Obelisk.MeridianSymmetry.decode (Obelisk.MeridianSymmetry.act g Obelisk.MeridianSymmetry.probe) = g
-/
#guard_msgs in
#check Obelisk.MeridianSymmetry.decode_probe

/--
info: 'Obelisk.MeridianSymmetry.faithful' does not depend on any axioms
-/
#guard_msgs in
#print axioms Obelisk.MeridianSymmetry.faithful

/--
info: Obelisk.MeridianSymmetry.faithful (g h : Obelisk.MeridianSymmetry.Sym)
  (hact :
    Obelisk.MeridianSymmetry.act g Obelisk.MeridianSymmetry.probe =
      Obelisk.MeridianSymmetry.act h Obelisk.MeridianSymmetry.probe) :
  g = h
-/
#guard_msgs in
#check Obelisk.MeridianSymmetry.faithful

/--
info: 'Obelisk.MeridianSymmetry.elts_complete' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms Obelisk.MeridianSymmetry.elts_complete

/--
info: Obelisk.MeridianSymmetry.elts_complete (g : Obelisk.MeridianSymmetry.Sym) : g ∈ Obelisk.MeridianSymmetry.elts
-/
#guard_msgs in
#check Obelisk.MeridianSymmetry.elts_complete

/--
info: 'Obelisk.MeridianSymmetry.elts_unique' does not depend on any axioms
-/
#guard_msgs in
#print axioms Obelisk.MeridianSymmetry.elts_unique

/--
info: Obelisk.MeridianSymmetry.elts_unique (g : Obelisk.MeridianSymmetry.Sym) :
  (List.filter (fun (x : Obelisk.MeridianSymmetry.Sym) => x == g) Obelisk.MeridianSymmetry.elts).length = 1
-/
#guard_msgs in
#check Obelisk.MeridianSymmetry.elts_unique

/--
info: def Obelisk.MeridianSymmetry.inH : Obelisk.MeridianSymmetry.Sym → Bool :=
fun (g : Obelisk.MeridianSymmetry.Sym) => !g.swap && g.ex == Obelisk.MeridianSymmetry.Sign.pos
-/
#guard_msgs in
#print Obelisk.MeridianSymmetry.inH

/--
info: 'Obelisk.MeridianSymmetry.inH_iff' does not depend on any axioms
-/
#guard_msgs in
#print axioms Obelisk.MeridianSymmetry.inH_iff

/--
info: Obelisk.MeridianSymmetry.inH_iff (g : Obelisk.MeridianSymmetry.Sym) :
  Obelisk.MeridianSymmetry.inH g = true ↔ g = Obelisk.MeridianSymmetry.e ∨ g = Obelisk.MeridianSymmetry.sy
-/
#guard_msgs in
#check Obelisk.MeridianSymmetry.inH_iff

/--
info: 'Obelisk.MeridianSymmetry.h_closed' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms Obelisk.MeridianSymmetry.h_closed

/--
info: Obelisk.MeridianSymmetry.h_closed (g h : Obelisk.MeridianSymmetry.Sym) (hg : Obelisk.MeridianSymmetry.inH g = true)
  (hh : Obelisk.MeridianSymmetry.inH h = true) : Obelisk.MeridianSymmetry.inH (g.mul h) = true
-/
#guard_msgs in
#check Obelisk.MeridianSymmetry.h_closed

/--
info: 'Obelisk.MeridianSymmetry.h_square' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms Obelisk.MeridianSymmetry.h_square

/--
info: Obelisk.MeridianSymmetry.h_square (g : Obelisk.MeridianSymmetry.Sym) (hg : Obelisk.MeridianSymmetry.inH g = true) :
  g.mul g = Obelisk.MeridianSymmetry.e
-/
#guard_msgs in
#check Obelisk.MeridianSymmetry.h_square

/--
info: 'Obelisk.MeridianSymmetry.axial_subgroup_not_normal' does not depend on any axioms
-/
#guard_msgs in
#print axioms Obelisk.MeridianSymmetry.axial_subgroup_not_normal

/--
info: Obelisk.MeridianSymmetry.axial_subgroup_not_normal :
  Obelisk.MeridianSymmetry.inH Obelisk.MeridianSymmetry.sy = true ∧
    Obelisk.MeridianSymmetry.sy.mul Obelisk.MeridianSymmetry.sy = Obelisk.MeridianSymmetry.e ∧
      Obelisk.MeridianSymmetry.s1.mul Obelisk.MeridianSymmetry.s1 = Obelisk.MeridianSymmetry.e ∧
        (Obelisk.MeridianSymmetry.s1.mul Obelisk.MeridianSymmetry.sy).mul Obelisk.MeridianSymmetry.s1 =
            Obelisk.MeridianSymmetry.sx ∧
          Obelisk.MeridianSymmetry.inH Obelisk.MeridianSymmetry.sx = false
-/
#guard_msgs in
#check Obelisk.MeridianSymmetry.axial_subgroup_not_normal

/--
info: 'Obelisk.MeridianSymmetry.sy_s1_fail_to_commute' does not depend on any axioms
-/
#guard_msgs in
#print axioms Obelisk.MeridianSymmetry.sy_s1_fail_to_commute

/--
info: Obelisk.MeridianSymmetry.sy_s1_fail_to_commute :
  Obelisk.MeridianSymmetry.sy.mul Obelisk.MeridianSymmetry.s1 ≠
    Obelisk.MeridianSymmetry.s1.mul Obelisk.MeridianSymmetry.sy
-/
#guard_msgs in
#check Obelisk.MeridianSymmetry.sy_s1_fail_to_commute

/--
info: 'Obelisk.MeridianSymmetry.center_iff' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms Obelisk.MeridianSymmetry.center_iff

/--
info: Obelisk.MeridianSymmetry.center_iff (g : Obelisk.MeridianSymmetry.Sym) :
  (∀ (h : Obelisk.MeridianSymmetry.Sym), g.mul h = h.mul g) ↔
    g = Obelisk.MeridianSymmetry.e ∨ g = Obelisk.MeridianSymmetry.c
-/
#guard_msgs in
#check Obelisk.MeridianSymmetry.center_iff

/--
info: def Obelisk.MeridianSymmetry.inKlein : Obelisk.MeridianSymmetry.Sym → Bool :=
fun (g : Obelisk.MeridianSymmetry.Sym) => !g.swap
-/
#guard_msgs in
#print Obelisk.MeridianSymmetry.inKlein

/--
info: 'Obelisk.MeridianSymmetry.klein_iff' does not depend on any axioms
-/
#guard_msgs in
#print axioms Obelisk.MeridianSymmetry.klein_iff

/--
info: Obelisk.MeridianSymmetry.klein_iff (g : Obelisk.MeridianSymmetry.Sym) :
  Obelisk.MeridianSymmetry.inKlein g = true ↔
    g = Obelisk.MeridianSymmetry.e ∨
      g = Obelisk.MeridianSymmetry.sx ∨ g = Obelisk.MeridianSymmetry.sy ∨ g = Obelisk.MeridianSymmetry.c
-/
#guard_msgs in
#check Obelisk.MeridianSymmetry.klein_iff

/--
info: 'Obelisk.MeridianSymmetry.normalizer_iff' does not depend on any axioms
-/
#guard_msgs in
#print axioms Obelisk.MeridianSymmetry.normalizer_iff

/--
info: Obelisk.MeridianSymmetry.normalizer_iff (g : Obelisk.MeridianSymmetry.Sym) :
  Obelisk.MeridianSymmetry.inH ((g.mul Obelisk.MeridianSymmetry.sy).mul g.inv) = true ↔
    Obelisk.MeridianSymmetry.inKlein g = true
-/
#guard_msgs in
#check Obelisk.MeridianSymmetry.normalizer_iff

/--
info: def Obelisk.MeridianSymmetry.coset : Obelisk.MeridianSymmetry.Sym → Obelisk.MeridianSymmetry.Coset :=
fun (g : Obelisk.MeridianSymmetry.Sym) =>
  if g.swap = true then Obelisk.MeridianSymmetry.Coset.wall
  else
    if (g.ex == Obelisk.MeridianSymmetry.Sign.pos) = true then Obelisk.MeridianSymmetry.Coset.axial
    else Obelisk.MeridianSymmetry.Coset.apex
-/
#guard_msgs in
#print Obelisk.MeridianSymmetry.coset

/--
info: 'Obelisk.MeridianSymmetry.coset_axial_iff' does not depend on any axioms
-/
#guard_msgs in
#print axioms Obelisk.MeridianSymmetry.coset_axial_iff

/--
info: Obelisk.MeridianSymmetry.coset_axial_iff (g : Obelisk.MeridianSymmetry.Sym) :
  Obelisk.MeridianSymmetry.coset g = Obelisk.MeridianSymmetry.Coset.axial ↔
    g = Obelisk.MeridianSymmetry.e ∨ g = Obelisk.MeridianSymmetry.sy
-/
#guard_msgs in
#check Obelisk.MeridianSymmetry.coset_axial_iff

/--
info: 'Obelisk.MeridianSymmetry.coset_apex_iff' does not depend on any axioms
-/
#guard_msgs in
#print axioms Obelisk.MeridianSymmetry.coset_apex_iff

/--
info: Obelisk.MeridianSymmetry.coset_apex_iff (g : Obelisk.MeridianSymmetry.Sym) :
  Obelisk.MeridianSymmetry.coset g = Obelisk.MeridianSymmetry.Coset.apex ↔
    g = Obelisk.MeridianSymmetry.sx ∨ g = Obelisk.MeridianSymmetry.c
-/
#guard_msgs in
#check Obelisk.MeridianSymmetry.coset_apex_iff

/--
info: 'Obelisk.MeridianSymmetry.coset_wall_iff' does not depend on any axioms
-/
#guard_msgs in
#print axioms Obelisk.MeridianSymmetry.coset_wall_iff

/--
info: Obelisk.MeridianSymmetry.coset_wall_iff (g : Obelisk.MeridianSymmetry.Sym) :
  Obelisk.MeridianSymmetry.coset g = Obelisk.MeridianSymmetry.Coset.wall ↔
    g = Obelisk.MeridianSymmetry.s1 ∨
      g = Obelisk.MeridianSymmetry.r ∨ g = Obelisk.MeridianSymmetry.r3 ∨ g = Obelisk.MeridianSymmetry.s2
-/
#guard_msgs in
#check Obelisk.MeridianSymmetry.coset_wall_iff

/--
info: 'Obelisk.MeridianSymmetry.axial_products' does not depend on any axioms
-/
#guard_msgs in
#print axioms Obelisk.MeridianSymmetry.axial_products

/--
info: Obelisk.MeridianSymmetry.axial_products :
  Obelisk.MeridianSymmetry.e.mul (Obelisk.MeridianSymmetry.e.mul Obelisk.MeridianSymmetry.e) =
      Obelisk.MeridianSymmetry.e ∧
    Obelisk.MeridianSymmetry.e.mul (Obelisk.MeridianSymmetry.e.mul Obelisk.MeridianSymmetry.sy) =
        Obelisk.MeridianSymmetry.sy ∧
      Obelisk.MeridianSymmetry.sy.mul (Obelisk.MeridianSymmetry.e.mul Obelisk.MeridianSymmetry.e) =
          Obelisk.MeridianSymmetry.sy ∧
        Obelisk.MeridianSymmetry.sy.mul (Obelisk.MeridianSymmetry.e.mul Obelisk.MeridianSymmetry.sy) =
          Obelisk.MeridianSymmetry.e
-/
#guard_msgs in
#check Obelisk.MeridianSymmetry.axial_products

/--
info: 'Obelisk.MeridianSymmetry.apex_products' does not depend on any axioms
-/
#guard_msgs in
#print axioms Obelisk.MeridianSymmetry.apex_products

/--
info: Obelisk.MeridianSymmetry.apex_products :
  Obelisk.MeridianSymmetry.e.mul (Obelisk.MeridianSymmetry.sx.mul Obelisk.MeridianSymmetry.e) =
      Obelisk.MeridianSymmetry.sx ∧
    Obelisk.MeridianSymmetry.e.mul (Obelisk.MeridianSymmetry.sx.mul Obelisk.MeridianSymmetry.sy) =
        Obelisk.MeridianSymmetry.c ∧
      Obelisk.MeridianSymmetry.sy.mul (Obelisk.MeridianSymmetry.sx.mul Obelisk.MeridianSymmetry.e) =
          Obelisk.MeridianSymmetry.c ∧
        Obelisk.MeridianSymmetry.sy.mul (Obelisk.MeridianSymmetry.sx.mul Obelisk.MeridianSymmetry.sy) =
          Obelisk.MeridianSymmetry.sx
-/
#guard_msgs in
#check Obelisk.MeridianSymmetry.apex_products

/--
info: 'Obelisk.MeridianSymmetry.wall_products' does not depend on any axioms
-/
#guard_msgs in
#print axioms Obelisk.MeridianSymmetry.wall_products

/--
info: Obelisk.MeridianSymmetry.wall_products :
  Obelisk.MeridianSymmetry.e.mul (Obelisk.MeridianSymmetry.s1.mul Obelisk.MeridianSymmetry.e) =
      Obelisk.MeridianSymmetry.s1 ∧
    Obelisk.MeridianSymmetry.e.mul (Obelisk.MeridianSymmetry.s1.mul Obelisk.MeridianSymmetry.sy) =
        Obelisk.MeridianSymmetry.r ∧
      Obelisk.MeridianSymmetry.sy.mul (Obelisk.MeridianSymmetry.s1.mul Obelisk.MeridianSymmetry.e) =
          Obelisk.MeridianSymmetry.r3 ∧
        Obelisk.MeridianSymmetry.sy.mul (Obelisk.MeridianSymmetry.s1.mul Obelisk.MeridianSymmetry.sy) =
          Obelisk.MeridianSymmetry.s2
-/
#guard_msgs in
#check Obelisk.MeridianSymmetry.wall_products

/--
info: 'Obelisk.MeridianSymmetry.axial_double_coset' does not depend on any axioms
-/
#guard_msgs in
#print axioms Obelisk.MeridianSymmetry.axial_double_coset

/--
info: Obelisk.MeridianSymmetry.axial_double_coset (g : Obelisk.MeridianSymmetry.Sym) :
  (∃ (h1 : Obelisk.MeridianSymmetry.Sym),
      ∃ (h2 : Obelisk.MeridianSymmetry.Sym),
        Obelisk.MeridianSymmetry.inH h1 = true ∧
          Obelisk.MeridianSymmetry.inH h2 = true ∧ h1.mul (Obelisk.MeridianSymmetry.e.mul h2) = g) ↔
    Obelisk.MeridianSymmetry.coset g = Obelisk.MeridianSymmetry.Coset.axial
-/
#guard_msgs in
#check Obelisk.MeridianSymmetry.axial_double_coset

/--
info: 'Obelisk.MeridianSymmetry.apex_double_coset' does not depend on any axioms
-/
#guard_msgs in
#print axioms Obelisk.MeridianSymmetry.apex_double_coset

/--
info: Obelisk.MeridianSymmetry.apex_double_coset (g : Obelisk.MeridianSymmetry.Sym) :
  (∃ (h1 : Obelisk.MeridianSymmetry.Sym),
      ∃ (h2 : Obelisk.MeridianSymmetry.Sym),
        Obelisk.MeridianSymmetry.inH h1 = true ∧
          Obelisk.MeridianSymmetry.inH h2 = true ∧ h1.mul (Obelisk.MeridianSymmetry.sx.mul h2) = g) ↔
    Obelisk.MeridianSymmetry.coset g = Obelisk.MeridianSymmetry.Coset.apex
-/
#guard_msgs in
#check Obelisk.MeridianSymmetry.apex_double_coset

/--
info: 'Obelisk.MeridianSymmetry.wall_double_coset' does not depend on any axioms
-/
#guard_msgs in
#print axioms Obelisk.MeridianSymmetry.wall_double_coset

/--
info: Obelisk.MeridianSymmetry.wall_double_coset (g : Obelisk.MeridianSymmetry.Sym) :
  (∃ (h1 : Obelisk.MeridianSymmetry.Sym),
      ∃ (h2 : Obelisk.MeridianSymmetry.Sym),
        Obelisk.MeridianSymmetry.inH h1 = true ∧
          Obelisk.MeridianSymmetry.inH h2 = true ∧ h1.mul (Obelisk.MeridianSymmetry.s1.mul h2) = g) ↔
    Obelisk.MeridianSymmetry.coset g = Obelisk.MeridianSymmetry.Coset.wall
-/
#guard_msgs in
#check Obelisk.MeridianSymmetry.wall_double_coset

/--
info: def Obelisk.MeridianSymmetry.card : (Obelisk.MeridianSymmetry.Sym → Bool) → Nat :=
fun (p : Obelisk.MeridianSymmetry.Sym → Bool) => (List.filter p Obelisk.MeridianSymmetry.elts).length
-/
#guard_msgs in
#print Obelisk.MeridianSymmetry.card

/--
info: 'Obelisk.MeridianSymmetry.card_axial' does not depend on any axioms
-/
#guard_msgs in
#print axioms Obelisk.MeridianSymmetry.card_axial

/--
info: Obelisk.MeridianSymmetry.card_axial :
  (Obelisk.MeridianSymmetry.card fun (g : Obelisk.MeridianSymmetry.Sym) =>
      Obelisk.MeridianSymmetry.coset g == Obelisk.MeridianSymmetry.Coset.axial) =
    2
-/
#guard_msgs in
#check Obelisk.MeridianSymmetry.card_axial

/--
info: 'Obelisk.MeridianSymmetry.card_apex' does not depend on any axioms
-/
#guard_msgs in
#print axioms Obelisk.MeridianSymmetry.card_apex

/--
info: Obelisk.MeridianSymmetry.card_apex :
  (Obelisk.MeridianSymmetry.card fun (g : Obelisk.MeridianSymmetry.Sym) =>
      Obelisk.MeridianSymmetry.coset g == Obelisk.MeridianSymmetry.Coset.apex) =
    2
-/
#guard_msgs in
#check Obelisk.MeridianSymmetry.card_apex

/--
info: 'Obelisk.MeridianSymmetry.card_wall' does not depend on any axioms
-/
#guard_msgs in
#print axioms Obelisk.MeridianSymmetry.card_wall

/--
info: Obelisk.MeridianSymmetry.card_wall :
  (Obelisk.MeridianSymmetry.card fun (g : Obelisk.MeridianSymmetry.Sym) =>
      Obelisk.MeridianSymmetry.coset g == Obelisk.MeridianSymmetry.Coset.wall) =
    4
-/
#guard_msgs in
#check Obelisk.MeridianSymmetry.card_wall

/--
info: 'Obelisk.MeridianSymmetry.card_H' does not depend on any axioms
-/
#guard_msgs in
#print axioms Obelisk.MeridianSymmetry.card_H

/--
info: Obelisk.MeridianSymmetry.card_H : Obelisk.MeridianSymmetry.card Obelisk.MeridianSymmetry.inH = 2
-/
#guard_msgs in
#check Obelisk.MeridianSymmetry.card_H

/--
info: def Obelisk.MeridianSymmetry.inConjugate : Obelisk.MeridianSymmetry.Sym → Bool :=
fun (g : Obelisk.MeridianSymmetry.Sym) => g == Obelisk.MeridianSymmetry.e || g == Obelisk.MeridianSymmetry.sx
-/
#guard_msgs in
#print Obelisk.MeridianSymmetry.inConjugate

/--
info: 'Obelisk.MeridianSymmetry.conjugate_iff' does not depend on any axioms
-/
#guard_msgs in
#print axioms Obelisk.MeridianSymmetry.conjugate_iff

/--
info: Obelisk.MeridianSymmetry.conjugate_iff (g : Obelisk.MeridianSymmetry.Sym) :
  g = (Obelisk.MeridianSymmetry.s1.mul Obelisk.MeridianSymmetry.e).mul Obelisk.MeridianSymmetry.s1 ∨
      g = (Obelisk.MeridianSymmetry.s1.mul Obelisk.MeridianSymmetry.sy).mul Obelisk.MeridianSymmetry.s1 ↔
    g = Obelisk.MeridianSymmetry.e ∨ g = Obelisk.MeridianSymmetry.sx
-/
#guard_msgs in
#check Obelisk.MeridianSymmetry.conjugate_iff

/--
info: 'Obelisk.MeridianSymmetry.card_intersection' does not depend on any axioms
-/
#guard_msgs in
#print axioms Obelisk.MeridianSymmetry.card_intersection

/--
info: Obelisk.MeridianSymmetry.card_intersection :
  (Obelisk.MeridianSymmetry.card fun (g : Obelisk.MeridianSymmetry.Sym) =>
      Obelisk.MeridianSymmetry.inH g && Obelisk.MeridianSymmetry.inConjugate g) =
    1
-/
#guard_msgs in
#check Obelisk.MeridianSymmetry.card_intersection

/--
info: 'Obelisk.MeridianSymmetry.mirror_line_index' does not depend on any axioms
-/
#guard_msgs in
#print axioms Obelisk.MeridianSymmetry.mirror_line_index

/--
info: Obelisk.MeridianSymmetry.mirror_line_index :
  (Obelisk.MeridianSymmetry.card fun (g : Obelisk.MeridianSymmetry.Sym) =>
          Obelisk.MeridianSymmetry.coset g == Obelisk.MeridianSymmetry.Coset.wall) /
        Obelisk.MeridianSymmetry.card Obelisk.MeridianSymmetry.inH =
      2 ∧
    (Obelisk.MeridianSymmetry.card Obelisk.MeridianSymmetry.inH /
        Obelisk.MeridianSymmetry.card fun (g : Obelisk.MeridianSymmetry.Sym) =>
          Obelisk.MeridianSymmetry.inH g && Obelisk.MeridianSymmetry.inConjugate g) =
      2
-/
#guard_msgs in
#check Obelisk.MeridianSymmetry.mirror_line_index

/--
info: def Obelisk.MeridianSymmetry.depthBelowA : {α : Type} → [Lean.Grind.CommRing α] → Obelisk.Cart α → α :=
fun {α : Type} [Lean.Grind.CommRing α] (p : Obelisk.Cart α) => 1 - p.h
-/
#guard_msgs in
#print Obelisk.MeridianSymmetry.depthBelowA

/--
info: def Obelisk.MeridianSymmetry.throughA : {α : Type} → [Lean.Grind.CommRing α] → Obelisk.Cart α → Obelisk.Cart α :=
fun {α : Type} [Lean.Grind.CommRing α] (p : Obelisk.Cart α) => { u := p.u, v := p.v, h := 2 - p.h }
-/
#guard_msgs in
#print Obelisk.MeridianSymmetry.throughA

/--
info: 'Obelisk.MeridianSymmetry.meridian_halfTurns' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.MeridianSymmetry.meridian_halfTurns

/--
info: Obelisk.MeridianSymmetry.meridian_halfTurns {α : Type} [Lean.Grind.CommRing α] (y h : α) :
  have p := { u := y, v := 0, h := h };
  Obelisk.MeridianSymmetry.depthBelowA (Obelisk.halfTurn p) = Obelisk.MeridianSymmetry.depthBelowA p ∧
    (Obelisk.halfTurn p).u = -y ∧
      (Obelisk.halfTurn p).v = 0 ∧
        Obelisk.MeridianSymmetry.depthBelowA (Obelisk.MeridianSymmetry.throughA p) =
            -Obelisk.MeridianSymmetry.depthBelowA p ∧
          (Obelisk.MeridianSymmetry.throughA p).u = y ∧
            (Obelisk.MeridianSymmetry.throughA p).v = 0 ∧
              Obelisk.MeridianSymmetry.depthBelowA (Obelisk.halfTurn (Obelisk.MeridianSymmetry.throughA p)) =
                  -Obelisk.MeridianSymmetry.depthBelowA p ∧
                (Obelisk.halfTurn (Obelisk.MeridianSymmetry.throughA p)).u = -y ∧
                  (Obelisk.halfTurn (Obelisk.MeridianSymmetry.throughA p)).v = 0
-/
#guard_msgs in
#check Obelisk.MeridianSymmetry.meridian_halfTurns

/-! ## Obelisk.Readings.MeridianSymmetry — `Obelisk/Readings/MeridianSymmetry.lean` -/

/--
info: inductive Obelisk.MeridianSymmetry.Sign : Type
number of parameters: 0
constructors:
Obelisk.MeridianSymmetry.Sign.pos : Obelisk.MeridianSymmetry.Sign
Obelisk.MeridianSymmetry.Sign.neg : Obelisk.MeridianSymmetry.Sign
-/
#guard_msgs in
#print Obelisk.MeridianSymmetry.Sign

/--
info: structure Obelisk.MeridianSymmetry.Sym : Type
number of parameters: 0
fields:
  Obelisk.MeridianSymmetry.Sym.swap : Bool
  Obelisk.MeridianSymmetry.Sym.ex : Obelisk.MeridianSymmetry.Sign
  Obelisk.MeridianSymmetry.Sym.ey : Obelisk.MeridianSymmetry.Sign
constructor:
  Obelisk.MeridianSymmetry.Sym.mk (swap : Bool) (ex ey : Obelisk.MeridianSymmetry.Sign) : Obelisk.MeridianSymmetry.Sym
-/
#guard_msgs in
#print Obelisk.MeridianSymmetry.Sym

/--
info: structure Obelisk.MeridianSymmetry.Plane : Type
number of parameters: 0
fields:
  Obelisk.MeridianSymmetry.Plane.x : Int
  Obelisk.MeridianSymmetry.Plane.y : Int
constructor:
  Obelisk.MeridianSymmetry.Plane.mk (x y : Int) : Obelisk.MeridianSymmetry.Plane
-/
#guard_msgs in
#print Obelisk.MeridianSymmetry.Plane

/--
info: inductive Obelisk.MeridianSymmetry.Coset : Type
number of parameters: 0
constructors:
Obelisk.MeridianSymmetry.Coset.axial : Obelisk.MeridianSymmetry.Coset
Obelisk.MeridianSymmetry.Coset.apex : Obelisk.MeridianSymmetry.Coset
Obelisk.MeridianSymmetry.Coset.wall : Obelisk.MeridianSymmetry.Coset
-/
#guard_msgs in
#print Obelisk.MeridianSymmetry.Coset
