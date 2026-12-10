import ObeliskV6.Bridges.NullVacuum

/-! # Guard entries for `ObeliskV6.Bridges.NullVacuum`. See `Guardrails.lean` for the rules. -/

set_option pp.funBinderTypes true
set_option pp.coercions.types true

/-! ## ObeliskV6.Bridges.NullVacuum — `core/ObeliskV6/Bridges/NullVacuum.lean` -/

/--
info: structure ObeliskV6.Bridges.NullVacuum.V : Type
number of parameters: 0
fields:
  ObeliskV6.Bridges.NullVacuum.V.t : Rat
  ObeliskV6.Bridges.NullVacuum.V.x : Rat
  ObeliskV6.Bridges.NullVacuum.V.y : Rat
  ObeliskV6.Bridges.NullVacuum.V.z : Rat
constructor:
  ObeliskV6.Bridges.NullVacuum.V.mk (t x y z : Rat) : ObeliskV6.Bridges.NullVacuum.V
-/
#guard_msgs in
#print ObeliskV6.Bridges.NullVacuum.V

/--
info: def ObeliskV6.Bridges.NullVacuum.eta : ObeliskV6.Bridges.NullVacuum.V → Rat :=
fun (v : ObeliskV6.Bridges.NullVacuum.V) => v.t * v.t - v.x * v.x - v.y * v.y - v.z * v.z
-/
#guard_msgs in
#print ObeliskV6.Bridges.NullVacuum.eta

/--
info: structure ObeliskV6.Bridges.NullVacuum.Sym : Type
number of parameters: 0
fields:
  ObeliskV6.Bridges.NullVacuum.Sym.h00 : Rat
  ObeliskV6.Bridges.NullVacuum.Sym.h01 : Rat
  ObeliskV6.Bridges.NullVacuum.Sym.h02 : Rat
  ObeliskV6.Bridges.NullVacuum.Sym.h03 : Rat
  ObeliskV6.Bridges.NullVacuum.Sym.h11 : Rat
  ObeliskV6.Bridges.NullVacuum.Sym.h12 : Rat
  ObeliskV6.Bridges.NullVacuum.Sym.h13 : Rat
  ObeliskV6.Bridges.NullVacuum.Sym.h22 : Rat
  ObeliskV6.Bridges.NullVacuum.Sym.h23 : Rat
  ObeliskV6.Bridges.NullVacuum.Sym.h33 : Rat
constructor:
  ObeliskV6.Bridges.NullVacuum.Sym.mk (h00 h01 h02 h03 h11 h12 h13 h22 h23 h33 : Rat) : ObeliskV6.Bridges.NullVacuum.Sym
-/
#guard_msgs in
#print ObeliskV6.Bridges.NullVacuum.Sym

/--
info: def ObeliskV6.Bridges.NullVacuum.form : ObeliskV6.Bridges.NullVacuum.Sym →
  ObeliskV6.Bridges.NullVacuum.V → ObeliskV6.Bridges.NullVacuum.V → Rat :=
fun (H : ObeliskV6.Bridges.NullVacuum.Sym) (u v : ObeliskV6.Bridges.NullVacuum.V) =>
  H.h00 * u.t * v.t + H.h01 * (u.t * v.x + u.x * v.t) + H.h02 * (u.t * v.y + u.y * v.t) +
                H.h03 * (u.t * v.z + u.z * v.t) +
              H.h11 * u.x * v.x +
            H.h12 * (u.x * v.y + u.y * v.x) +
          H.h13 * (u.x * v.z + u.z * v.x) +
        H.h22 * u.y * v.y +
      H.h23 * (u.y * v.z + u.z * v.y) +
    H.h33 * u.z * v.z
-/
#guard_msgs in
#print ObeliskV6.Bridges.NullVacuum.form

/--
info: def ObeliskV6.Bridges.NullVacuum.add : ObeliskV6.Bridges.NullVacuum.V →
  ObeliskV6.Bridges.NullVacuum.V → ObeliskV6.Bridges.NullVacuum.V :=
fun (u v : ObeliskV6.Bridges.NullVacuum.V) => { t := u.t + v.t, x := u.x + v.x, y := u.y + v.y, z := u.z + v.z }
-/
#guard_msgs in
#print ObeliskV6.Bridges.NullVacuum.add

/--
info: def ObeliskV6.Bridges.NullVacuum.sub : ObeliskV6.Bridges.NullVacuum.V →
  ObeliskV6.Bridges.NullVacuum.V → ObeliskV6.Bridges.NullVacuum.V :=
fun (u v : ObeliskV6.Bridges.NullVacuum.V) => { t := u.t - v.t, x := u.x - v.x, y := u.y - v.y, z := u.z - v.z }
-/
#guard_msgs in
#print ObeliskV6.Bridges.NullVacuum.sub

/--
info: def ObeliskV6.Bridges.NullVacuum.dot : ObeliskV6.Bridges.NullVacuum.V → ObeliskV6.Bridges.NullVacuum.V → Rat :=
fun (b v : ObeliskV6.Bridges.NullVacuum.V) => b.t * v.t + b.x * v.x + b.y * v.y + b.z * v.z
-/
#guard_msgs in
#print ObeliskV6.Bridges.NullVacuum.dot

/--
info: def ObeliskV6.Bridges.NullVacuum.quad : Rat →
  ObeliskV6.Bridges.NullVacuum.V → ObeliskV6.Bridges.NullVacuum.Sym → ObeliskV6.Bridges.NullVacuum.V → Rat :=
fun (a : Rat) (b : ObeliskV6.Bridges.NullVacuum.V) (H : ObeliskV6.Bridges.NullVacuum.Sym)
    (v : ObeliskV6.Bridges.NullVacuum.V) =>
  a + ObeliskV6.Bridges.NullVacuum.dot b v + ObeliskV6.Bridges.NullVacuum.form H v v / 2
-/
#guard_msgs in
#print ObeliskV6.Bridges.NullVacuum.quad

/--
info: 'ObeliskV6.Bridges.NullVacuum.second_diff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.NullVacuum.second_diff

/--
info: ObeliskV6.Bridges.NullVacuum.second_diff (a : Rat) (b : ObeliskV6.Bridges.NullVacuum.V)
  (H : ObeliskV6.Bridges.NullVacuum.Sym) (v k : ObeliskV6.Bridges.NullVacuum.V) :
  ObeliskV6.Bridges.NullVacuum.quad a b H (ObeliskV6.Bridges.NullVacuum.add v k) -
        2 * ObeliskV6.Bridges.NullVacuum.quad a b H v +
      ObeliskV6.Bridges.NullVacuum.quad a b H (ObeliskV6.Bridges.NullVacuum.sub v k) =
    ObeliskV6.Bridges.NullVacuum.form H k k
-/
#guard_msgs in
#check ObeliskV6.Bridges.NullVacuum.second_diff

/--
info: def ObeliskV6.Bridges.NullVacuum.n1 : ObeliskV6.Bridges.NullVacuum.V :=
{ t := 1, x := 1, y := 0, z := 0 }
-/
#guard_msgs in
#print ObeliskV6.Bridges.NullVacuum.n1

/--
info: def ObeliskV6.Bridges.NullVacuum.n2 : ObeliskV6.Bridges.NullVacuum.V :=
{ t := 1, x := -1, y := 0, z := 0 }
-/
#guard_msgs in
#print ObeliskV6.Bridges.NullVacuum.n2

/--
info: def ObeliskV6.Bridges.NullVacuum.n3 : ObeliskV6.Bridges.NullVacuum.V :=
{ t := 1, x := 0, y := 1, z := 0 }
-/
#guard_msgs in
#print ObeliskV6.Bridges.NullVacuum.n3

/--
info: def ObeliskV6.Bridges.NullVacuum.n4 : ObeliskV6.Bridges.NullVacuum.V :=
{ t := 1, x := 0, y := -1, z := 0 }
-/
#guard_msgs in
#print ObeliskV6.Bridges.NullVacuum.n4

/--
info: def ObeliskV6.Bridges.NullVacuum.n5 : ObeliskV6.Bridges.NullVacuum.V :=
{ t := 1, x := 0, y := 0, z := 1 }
-/
#guard_msgs in
#print ObeliskV6.Bridges.NullVacuum.n5

/--
info: def ObeliskV6.Bridges.NullVacuum.n6 : ObeliskV6.Bridges.NullVacuum.V :=
{ t := 1, x := 0, y := 0, z := -1 }
-/
#guard_msgs in
#print ObeliskV6.Bridges.NullVacuum.n6

/--
info: def ObeliskV6.Bridges.NullVacuum.n7 : ObeliskV6.Bridges.NullVacuum.V :=
{ t := 5, x := 3, y := 4, z := 0 }
-/
#guard_msgs in
#print ObeliskV6.Bridges.NullVacuum.n7

/--
info: def ObeliskV6.Bridges.NullVacuum.n8 : ObeliskV6.Bridges.NullVacuum.V :=
{ t := 5, x := 0, y := 3, z := 4 }
-/
#guard_msgs in
#print ObeliskV6.Bridges.NullVacuum.n8

/--
info: def ObeliskV6.Bridges.NullVacuum.n9 : ObeliskV6.Bridges.NullVacuum.V :=
{ t := 5, x := 4, y := 0, z := 3 }
-/
#guard_msgs in
#print ObeliskV6.Bridges.NullVacuum.n9

/--
info: 'ObeliskV6.Bridges.NullVacuum.nulls_null' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.NullVacuum.nulls_null

/--
info: ObeliskV6.Bridges.NullVacuum.nulls_null :
  ObeliskV6.Bridges.NullVacuum.eta ObeliskV6.Bridges.NullVacuum.n1 = 0 ∧
    ObeliskV6.Bridges.NullVacuum.eta ObeliskV6.Bridges.NullVacuum.n2 = 0 ∧
      ObeliskV6.Bridges.NullVacuum.eta ObeliskV6.Bridges.NullVacuum.n3 = 0 ∧
        ObeliskV6.Bridges.NullVacuum.eta ObeliskV6.Bridges.NullVacuum.n4 = 0 ∧
          ObeliskV6.Bridges.NullVacuum.eta ObeliskV6.Bridges.NullVacuum.n5 = 0 ∧
            ObeliskV6.Bridges.NullVacuum.eta ObeliskV6.Bridges.NullVacuum.n6 = 0 ∧
              ObeliskV6.Bridges.NullVacuum.eta ObeliskV6.Bridges.NullVacuum.n7 = 0 ∧
                ObeliskV6.Bridges.NullVacuum.eta ObeliskV6.Bridges.NullVacuum.n8 = 0 ∧
                  ObeliskV6.Bridges.NullVacuum.eta ObeliskV6.Bridges.NullVacuum.n9 = 0
-/
#guard_msgs in
#check ObeliskV6.Bridges.NullVacuum.nulls_null

/--
info: def ObeliskV6.Bridges.NullVacuum.NullFlat : ObeliskV6.Bridges.NullVacuum.Sym → Prop :=
fun (H : ObeliskV6.Bridges.NullVacuum.Sym) =>
  ObeliskV6.Bridges.NullVacuum.form H ObeliskV6.Bridges.NullVacuum.n1 ObeliskV6.Bridges.NullVacuum.n1 = 0 ∧
    ObeliskV6.Bridges.NullVacuum.form H ObeliskV6.Bridges.NullVacuum.n2 ObeliskV6.Bridges.NullVacuum.n2 = 0 ∧
      ObeliskV6.Bridges.NullVacuum.form H ObeliskV6.Bridges.NullVacuum.n3 ObeliskV6.Bridges.NullVacuum.n3 = 0 ∧
        ObeliskV6.Bridges.NullVacuum.form H ObeliskV6.Bridges.NullVacuum.n4 ObeliskV6.Bridges.NullVacuum.n4 = 0 ∧
          ObeliskV6.Bridges.NullVacuum.form H ObeliskV6.Bridges.NullVacuum.n5 ObeliskV6.Bridges.NullVacuum.n5 = 0 ∧
            ObeliskV6.Bridges.NullVacuum.form H ObeliskV6.Bridges.NullVacuum.n6 ObeliskV6.Bridges.NullVacuum.n6 = 0 ∧
              ObeliskV6.Bridges.NullVacuum.form H ObeliskV6.Bridges.NullVacuum.n7 ObeliskV6.Bridges.NullVacuum.n7 = 0 ∧
                ObeliskV6.Bridges.NullVacuum.form H ObeliskV6.Bridges.NullVacuum.n8 ObeliskV6.Bridges.NullVacuum.n8 =
                    0 ∧
                  ObeliskV6.Bridges.NullVacuum.form H ObeliskV6.Bridges.NullVacuum.n9 ObeliskV6.Bridges.NullVacuum.n9 =
                    0
-/
#guard_msgs in
#print ObeliskV6.Bridges.NullVacuum.NullFlat

/--
info: 'ObeliskV6.Bridges.NullVacuum.null_forces_eta' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.NullVacuum.null_forces_eta

/--
info: ObeliskV6.Bridges.NullVacuum.null_forces_eta (H : ObeliskV6.Bridges.NullVacuum.Sym)
  (h : ObeliskV6.Bridges.NullVacuum.NullFlat H) (v : ObeliskV6.Bridges.NullVacuum.V) :
  ObeliskV6.Bridges.NullVacuum.form H v v = H.h00 * ObeliskV6.Bridges.NullVacuum.eta v
-/
#guard_msgs in
#check ObeliskV6.Bridges.NullVacuum.null_forces_eta

/--
info: 'ObeliskV6.Bridges.NullVacuum.eta_null' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.NullVacuum.eta_null

/--
info: ObeliskV6.Bridges.NullVacuum.eta_null (c : Rat) (v : ObeliskV6.Bridges.NullVacuum.V)
  (hv : ObeliskV6.Bridges.NullVacuum.eta v = 0) : c * ObeliskV6.Bridges.NullVacuum.eta v = 0
-/
#guard_msgs in
#check ObeliskV6.Bridges.NullVacuum.eta_null

/--
info: def ObeliskV6.Bridges.NullVacuum.etaSym : Rat → ObeliskV6.Bridges.NullVacuum.Sym :=
fun (c : Rat) =>
  { h00 := c, h01 := 0, h02 := 0, h03 := 0, h11 := -c, h12 := 0, h13 := 0, h22 := -c, h23 := 0, h33 := -c }
-/
#guard_msgs in
#print ObeliskV6.Bridges.NullVacuum.etaSym

/--
info: 'ObeliskV6.Bridges.NullVacuum.etaSym_form' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.NullVacuum.etaSym_form

/--
info: ObeliskV6.Bridges.NullVacuum.etaSym_form (c : Rat) (v : ObeliskV6.Bridges.NullVacuum.V) :
  ObeliskV6.Bridges.NullVacuum.form (ObeliskV6.Bridges.NullVacuum.etaSym c) v v = c * ObeliskV6.Bridges.NullVacuum.eta v
-/
#guard_msgs in
#check ObeliskV6.Bridges.NullVacuum.etaSym_form

/--
info: def ObeliskV6.Bridges.NullVacuum.Vacuum : (ObeliskV6.Bridges.NullVacuum.V → Rat) → Prop :=
fun (f : ObeliskV6.Bridges.NullVacuum.V → Rat) =>
  ∀ (v : ObeliskV6.Bridges.NullVacuum.V),
    f (ObeliskV6.Bridges.NullVacuum.add v ObeliskV6.Bridges.NullVacuum.n1) - 2 * f v +
          f (ObeliskV6.Bridges.NullVacuum.sub v ObeliskV6.Bridges.NullVacuum.n1) =
        0 ∧
      f (ObeliskV6.Bridges.NullVacuum.add v ObeliskV6.Bridges.NullVacuum.n2) - 2 * f v +
            f (ObeliskV6.Bridges.NullVacuum.sub v ObeliskV6.Bridges.NullVacuum.n2) =
          0 ∧
        f (ObeliskV6.Bridges.NullVacuum.add v ObeliskV6.Bridges.NullVacuum.n3) - 2 * f v +
              f (ObeliskV6.Bridges.NullVacuum.sub v ObeliskV6.Bridges.NullVacuum.n3) =
            0 ∧
          f (ObeliskV6.Bridges.NullVacuum.add v ObeliskV6.Bridges.NullVacuum.n4) - 2 * f v +
                f (ObeliskV6.Bridges.NullVacuum.sub v ObeliskV6.Bridges.NullVacuum.n4) =
              0 ∧
            f (ObeliskV6.Bridges.NullVacuum.add v ObeliskV6.Bridges.NullVacuum.n5) - 2 * f v +
                  f (ObeliskV6.Bridges.NullVacuum.sub v ObeliskV6.Bridges.NullVacuum.n5) =
                0 ∧
              f (ObeliskV6.Bridges.NullVacuum.add v ObeliskV6.Bridges.NullVacuum.n6) - 2 * f v +
                    f (ObeliskV6.Bridges.NullVacuum.sub v ObeliskV6.Bridges.NullVacuum.n6) =
                  0 ∧
                f (ObeliskV6.Bridges.NullVacuum.add v ObeliskV6.Bridges.NullVacuum.n7) - 2 * f v +
                      f (ObeliskV6.Bridges.NullVacuum.sub v ObeliskV6.Bridges.NullVacuum.n7) =
                    0 ∧
                  f (ObeliskV6.Bridges.NullVacuum.add v ObeliskV6.Bridges.NullVacuum.n8) - 2 * f v +
                        f (ObeliskV6.Bridges.NullVacuum.sub v ObeliskV6.Bridges.NullVacuum.n8) =
                      0 ∧
                    f (ObeliskV6.Bridges.NullVacuum.add v ObeliskV6.Bridges.NullVacuum.n9) - 2 * f v +
                        f (ObeliskV6.Bridges.NullVacuum.sub v ObeliskV6.Bridges.NullVacuum.n9) =
                      0
-/
#guard_msgs in
#print ObeliskV6.Bridges.NullVacuum.Vacuum

/--
info: 'ObeliskV6.Bridges.NullVacuum.vacuum_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.NullVacuum.vacuum_iff

/--
info: ObeliskV6.Bridges.NullVacuum.vacuum_iff (a : Rat) (b : ObeliskV6.Bridges.NullVacuum.V)
  (H : ObeliskV6.Bridges.NullVacuum.Sym) :
  ObeliskV6.Bridges.NullVacuum.Vacuum (ObeliskV6.Bridges.NullVacuum.quad a b H) ↔
    ∀ (v : ObeliskV6.Bridges.NullVacuum.V),
      ObeliskV6.Bridges.NullVacuum.form H v v = H.h00 * ObeliskV6.Bridges.NullVacuum.eta v
-/
#guard_msgs in
#check ObeliskV6.Bridges.NullVacuum.vacuum_iff

/--
info: 'ObeliskV6.Bridges.NullVacuum.minkowski_vacuum' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.NullVacuum.minkowski_vacuum

/--
info: ObeliskV6.Bridges.NullVacuum.minkowski_vacuum (a : Rat) :
  ObeliskV6.Bridges.NullVacuum.Vacuum
    (ObeliskV6.Bridges.NullVacuum.quad a { t := 0, x := 0, y := 0, z := 0 } (ObeliskV6.Bridges.NullVacuum.etaSym 0))
-/
#guard_msgs in
#check ObeliskV6.Bridges.NullVacuum.minkowski_vacuum

/--
info: 'ObeliskV6.Bridges.NullVacuum.desitter_vacuum' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.NullVacuum.desitter_vacuum

/--
info: ObeliskV6.Bridges.NullVacuum.desitter_vacuum (h : Rat) :
  ObeliskV6.Bridges.NullVacuum.Vacuum
    (ObeliskV6.Bridges.NullVacuum.quad 0 { t := h, x := 0, y := 0, z := 0 } (ObeliskV6.Bridges.NullVacuum.etaSym 0))
-/
#guard_msgs in
#check ObeliskV6.Bridges.NullVacuum.desitter_vacuum

/--
info: 'ObeliskV6.Bridges.NullVacuum.focusing' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.NullVacuum.focusing

/--
info: ObeliskV6.Bridges.NullVacuum.focusing (f σ : Nat → Rat) (hf : ∀ (n : Nat), 0 < f n) (hσ : ∀ (n : Nat), 0 ≤ σ n)
  (heq : ∀ (n : Nat), f (n + 2) - 2 * f (n + 1) + f n = σ (n + 1) * f (n + 1)) (n : Nat) :
  0 ≤ f (n + 2) - 2 * f (n + 1) + f n
-/
#guard_msgs in
#check ObeliskV6.Bridges.NullVacuum.focusing

/--
info: 'ObeliskV6.Bridges.NullVacuum.focusing_sum' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.NullVacuum.focusing_sum

/--
info: ObeliskV6.Bridges.NullVacuum.focusing_sum (f : Nat → Rat) (h : ∀ (n : Nat), 0 ≤ f (n + 2) - 2 * f (n + 1) + f n)
  (N : Nat) : f 1 - f 0 ≤ f (N + 1) - f N
-/
#guard_msgs in
#check ObeliskV6.Bridges.NullVacuum.focusing_sum

/--
info: 'ObeliskV6.Bridges.NullVacuum.quadratic_vacua' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.NullVacuum.quadratic_vacua

/--
info: ObeliskV6.Bridges.NullVacuum.quadratic_vacua (a c : Rat) (b : ObeliskV6.Bridges.NullVacuum.V) :
  ObeliskV6.Bridges.NullVacuum.Vacuum (ObeliskV6.Bridges.NullVacuum.quad a b (ObeliskV6.Bridges.NullVacuum.etaSym c))
-/
#guard_msgs in
#check ObeliskV6.Bridges.NullVacuum.quadratic_vacua
