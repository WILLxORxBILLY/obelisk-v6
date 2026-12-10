import ObeliskV6.Fusion.Crossing

/-! # Guard entries for `ObeliskV6.Fusion.Crossing`. See `Guardrails.lean` for the rules. -/

set_option pp.funBinderTypes true
set_option pp.coercions.types true

/-! ## ObeliskV6.Fusion.Crossing — `core/ObeliskV6/Fusion/Crossing.lean` -/

/--
info: def ObeliskV6.Fusion.Crossing.loop : {α : Type} → [Lean.Grind.CommRing α] → α → α → α :=
fun {α : Type} [Lean.Grind.CommRing α] (A B : α) => -(A * A) - B * B
-/
#guard_msgs in
#print ObeliskV6.Fusion.Crossing.loop

/--
info: structure ObeliskV6.Fusion.Crossing.Two (α : Type) : Type
number of parameters: 1
fields:
  ObeliskV6.Fusion.Crossing.Two.one : α
  ObeliskV6.Fusion.Crossing.Two.e : α
constructor:
  ObeliskV6.Fusion.Crossing.Two.mk {α : Type} (one e : α) : ObeliskV6.Fusion.Crossing.Two α
-/
#guard_msgs in
#print ObeliskV6.Fusion.Crossing.Two

/--
info: def ObeliskV6.Fusion.Crossing.Two.mul : {α : Type} →
  [Lean.Grind.CommRing α] →
    α → ObeliskV6.Fusion.Crossing.Two α → ObeliskV6.Fusion.Crossing.Two α → ObeliskV6.Fusion.Crossing.Two α :=
fun {α : Type} [Lean.Grind.CommRing α] (d : α) (x y : ObeliskV6.Fusion.Crossing.Two α) =>
  { one := x.one * y.one, e := x.one * y.e + x.e * y.one + d * x.e * y.e }
-/
#guard_msgs in
#print ObeliskV6.Fusion.Crossing.Two.mul

/--
info: def ObeliskV6.Fusion.Crossing.Two.unit : {α : Type} → [Lean.Grind.CommRing α] → ObeliskV6.Fusion.Crossing.Two α :=
fun {α : Type} [Lean.Grind.CommRing α] => { one := 1, e := 0 }
-/
#guard_msgs in
#print ObeliskV6.Fusion.Crossing.Two.unit

/--
info: def ObeliskV6.Fusion.Crossing.cross : {α : Type} → α → α → ObeliskV6.Fusion.Crossing.Two α :=
fun {α : Type} (A B : α) => { one := A, e := B }
-/
#guard_msgs in
#print ObeliskV6.Fusion.Crossing.cross

/--
info: def ObeliskV6.Fusion.Crossing.close2 : {α : Type} → [Lean.Grind.CommRing α] → α → ObeliskV6.Fusion.Crossing.Two α → α :=
fun {α : Type} [Lean.Grind.CommRing α] (d : α) (x : ObeliskV6.Fusion.Crossing.Two α) => x.one * (d * d) + x.e * d
-/
#guard_msgs in
#print ObeliskV6.Fusion.Crossing.close2

/--
info: 'ObeliskV6.Fusion.Crossing.e_sq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Fusion.Crossing.e_sq

/--
info: ObeliskV6.Fusion.Crossing.e_sq {α : Type} [Lean.Grind.CommRing α] (d : α) :
  ObeliskV6.Fusion.Crossing.Two.mul d { one := 0, e := 1 } { one := 0, e := 1 } = { one := 0, e := d }
-/
#guard_msgs in
#check ObeliskV6.Fusion.Crossing.e_sq

/--
info: 'ObeliskV6.Fusion.Crossing.two_assoc' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Fusion.Crossing.two_assoc

/--
info: ObeliskV6.Fusion.Crossing.two_assoc {α : Type} [Lean.Grind.CommRing α] (d : α)
  (x y z : ObeliskV6.Fusion.Crossing.Two α) :
  ObeliskV6.Fusion.Crossing.Two.mul d (ObeliskV6.Fusion.Crossing.Two.mul d x y) z =
    ObeliskV6.Fusion.Crossing.Two.mul d x (ObeliskV6.Fusion.Crossing.Two.mul d y z)
-/
#guard_msgs in
#check ObeliskV6.Fusion.Crossing.two_assoc

/--
info: 'ObeliskV6.Fusion.Crossing.cross_inv' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Fusion.Crossing.cross_inv

/--
info: ObeliskV6.Fusion.Crossing.cross_inv {α : Type} [Lean.Grind.CommRing α] {A B : α} (hAB : A * B = 1) :
  ObeliskV6.Fusion.Crossing.Two.mul (ObeliskV6.Fusion.Crossing.loop A B) (ObeliskV6.Fusion.Crossing.cross A B)
      (ObeliskV6.Fusion.Crossing.cross B A) =
    ObeliskV6.Fusion.Crossing.Two.unit
-/
#guard_msgs in
#check ObeliskV6.Fusion.Crossing.cross_inv

/--
info: 'ObeliskV6.Fusion.Crossing.cross_sq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Fusion.Crossing.cross_sq

/--
info: ObeliskV6.Fusion.Crossing.cross_sq {α : Type} [Lean.Grind.CommRing α] {A B : α} (hAB : A * B = 1) :
  ObeliskV6.Fusion.Crossing.Two.mul (ObeliskV6.Fusion.Crossing.loop A B) (ObeliskV6.Fusion.Crossing.cross A B)
      (ObeliskV6.Fusion.Crossing.cross A B) =
    { one := A * A, e := 1 - B * B * B * B }
-/
#guard_msgs in
#check ObeliskV6.Fusion.Crossing.cross_sq

/--
info: 'ObeliskV6.Fusion.Crossing.cross_sq_eq_one_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Fusion.Crossing.cross_sq_eq_one_iff

/--
info: ObeliskV6.Fusion.Crossing.cross_sq_eq_one_iff {α : Type} [Lean.Grind.CommRing α] {A B : α} (hAB : A * B = 1) :
  ObeliskV6.Fusion.Crossing.Two.mul (ObeliskV6.Fusion.Crossing.loop A B) (ObeliskV6.Fusion.Crossing.cross A B)
        (ObeliskV6.Fusion.Crossing.cross A B) =
      ObeliskV6.Fusion.Crossing.Two.unit ↔
    A * A = 1
-/
#guard_msgs in
#check ObeliskV6.Fusion.Crossing.cross_sq_eq_one_iff

/--
info: 'ObeliskV6.Fusion.Crossing.cross_sq_eq_neg_one_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Fusion.Crossing.cross_sq_eq_neg_one_iff

/--
info: ObeliskV6.Fusion.Crossing.cross_sq_eq_neg_one_iff {α : Type} [Lean.Grind.CommRing α] {A B : α} (hAB : A * B = 1) :
  ObeliskV6.Fusion.Crossing.Two.mul (ObeliskV6.Fusion.Crossing.loop A B) (ObeliskV6.Fusion.Crossing.cross A B)
        (ObeliskV6.Fusion.Crossing.cross A B) =
      { one := -1, e := 0 } ↔
    A * A = -1
-/
#guard_msgs in
#check ObeliskV6.Fusion.Crossing.cross_sq_eq_neg_one_iff

/--
info: 'ObeliskV6.Fusion.Crossing.loop_boson' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Fusion.Crossing.loop_boson

/--
info: ObeliskV6.Fusion.Crossing.loop_boson {α : Type} [Lean.Grind.CommRing α] {A B : α} (hAB : A * B = 1) (h : A * A = 1) :
  ObeliskV6.Fusion.Crossing.loop A B = -2
-/
#guard_msgs in
#check ObeliskV6.Fusion.Crossing.loop_boson

/--
info: 'ObeliskV6.Fusion.Crossing.loop_fermion' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Fusion.Crossing.loop_fermion

/--
info: ObeliskV6.Fusion.Crossing.loop_fermion {α : Type} [Lean.Grind.CommRing α] {A B : α} (hAB : A * B = 1) (h : A * A = -1) :
  ObeliskV6.Fusion.Crossing.loop A B = 2
-/
#guard_msgs in
#check ObeliskV6.Fusion.Crossing.loop_fermion

/--
info: 'ObeliskV6.Fusion.Crossing.kink' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Fusion.Crossing.kink

/--
info: ObeliskV6.Fusion.Crossing.kink {α : Type} [Lean.Grind.CommRing α] {A B : α} (hAB : A * B = 1) :
  ObeliskV6.Fusion.Crossing.close2 (ObeliskV6.Fusion.Crossing.loop A B) (ObeliskV6.Fusion.Crossing.cross A B) =
    -(A * A * A) * ObeliskV6.Fusion.Crossing.loop A B
-/
#guard_msgs in
#check ObeliskV6.Fusion.Crossing.kink

/--
info: 'ObeliskV6.Fusion.Crossing.hopf' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Fusion.Crossing.hopf

/--
info: ObeliskV6.Fusion.Crossing.hopf {α : Type} [Lean.Grind.CommRing α] {A B : α} (hAB : A * B = 1) :
  ObeliskV6.Fusion.Crossing.close2 (ObeliskV6.Fusion.Crossing.loop A B)
        (ObeliskV6.Fusion.Crossing.Two.mul (ObeliskV6.Fusion.Crossing.loop A B) (ObeliskV6.Fusion.Crossing.cross A B)
          (ObeliskV6.Fusion.Crossing.cross A B)) -
      ObeliskV6.Fusion.Crossing.close2 (ObeliskV6.Fusion.Crossing.loop A B) ObeliskV6.Fusion.Crossing.Two.unit =
    -(ObeliskV6.Fusion.Crossing.loop A B * (ObeliskV6.Fusion.Crossing.loop A B + 2) *
        (ObeliskV6.Fusion.Crossing.loop A B - 1))
-/
#guard_msgs in
#check ObeliskV6.Fusion.Crossing.hopf

/--
info: 'ObeliskV6.Fusion.Crossing.hopf_boson' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Fusion.Crossing.hopf_boson

/--
info: ObeliskV6.Fusion.Crossing.hopf_boson {α : Type} [Lean.Grind.CommRing α] {A B : α} (hAB : A * B = 1) (h : A * A = 1) :
  ObeliskV6.Fusion.Crossing.close2 (ObeliskV6.Fusion.Crossing.loop A B)
      (ObeliskV6.Fusion.Crossing.Two.mul (ObeliskV6.Fusion.Crossing.loop A B) (ObeliskV6.Fusion.Crossing.cross A B)
        (ObeliskV6.Fusion.Crossing.cross A B)) =
    ObeliskV6.Fusion.Crossing.close2 (ObeliskV6.Fusion.Crossing.loop A B) ObeliskV6.Fusion.Crossing.Two.unit
-/
#guard_msgs in
#check ObeliskV6.Fusion.Crossing.hopf_boson

/--
info: 'ObeliskV6.Fusion.Crossing.hopf_fermion' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Fusion.Crossing.hopf_fermion

/--
info: ObeliskV6.Fusion.Crossing.hopf_fermion {α : Type} [Lean.Grind.CommRing α] {A B : α} (hAB : A * B = 1) (h : A * A = -1) :
  ObeliskV6.Fusion.Crossing.close2 (ObeliskV6.Fusion.Crossing.loop A B)
      (ObeliskV6.Fusion.Crossing.Two.mul (ObeliskV6.Fusion.Crossing.loop A B) (ObeliskV6.Fusion.Crossing.cross A B)
        (ObeliskV6.Fusion.Crossing.cross A B)) =
    -ObeliskV6.Fusion.Crossing.close2 (ObeliskV6.Fusion.Crossing.loop A B) ObeliskV6.Fusion.Crossing.Two.unit
-/
#guard_msgs in
#check ObeliskV6.Fusion.Crossing.hopf_fermion

/--
info: def ObeliskV6.Fusion.Crossing.cube : {α : Type} → [Lean.Grind.CommRing α] → α → α → ObeliskV6.Fusion.Crossing.Two α :=
fun {α : Type} [Lean.Grind.CommRing α] (A B : α) =>
  ObeliskV6.Fusion.Crossing.Two.mul (ObeliskV6.Fusion.Crossing.loop A B) (ObeliskV6.Fusion.Crossing.cross A B)
    (ObeliskV6.Fusion.Crossing.Two.mul (ObeliskV6.Fusion.Crossing.loop A B) (ObeliskV6.Fusion.Crossing.cross A B)
      (ObeliskV6.Fusion.Crossing.cross A B))
-/
#guard_msgs in
#print ObeliskV6.Fusion.Crossing.cube

/--
info: 'ObeliskV6.Fusion.Crossing.trefoil' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Fusion.Crossing.trefoil

/--
info: ObeliskV6.Fusion.Crossing.trefoil {α : Type} [Lean.Grind.CommRing α] {A B : α} (hAB : A * B = 1) :
  ObeliskV6.Fusion.Crossing.close2 (ObeliskV6.Fusion.Crossing.loop A B) (ObeliskV6.Fusion.Crossing.cube A B) -
      A * A * A * A * A * A *
        ObeliskV6.Fusion.Crossing.close2 (ObeliskV6.Fusion.Crossing.loop A B) (ObeliskV6.Fusion.Crossing.cross A B) =
    A * ObeliskV6.Fusion.Crossing.loop A B *
        (ObeliskV6.Fusion.Crossing.loop A B * ObeliskV6.Fusion.Crossing.loop A B - 4) *
      (ObeliskV6.Fusion.Crossing.loop A B * ObeliskV6.Fusion.Crossing.loop A B - 1)
-/
#guard_msgs in
#check ObeliskV6.Fusion.Crossing.trefoil

/--
info: 'ObeliskV6.Fusion.Crossing.loop_sq_classical' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Fusion.Crossing.loop_sq_classical

/--
info: ObeliskV6.Fusion.Crossing.loop_sq_classical {α : Type} [Lean.Grind.CommRing α] {A B : α} (hAB : A * B = 1)
  (h : A * A * A * A = 1) : ObeliskV6.Fusion.Crossing.loop A B * ObeliskV6.Fusion.Crossing.loop A B = 4
-/
#guard_msgs in
#check ObeliskV6.Fusion.Crossing.loop_sq_classical

/--
info: 'ObeliskV6.Fusion.Crossing.trefoil_classical' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Fusion.Crossing.trefoil_classical

/--
info: ObeliskV6.Fusion.Crossing.trefoil_classical {α : Type} [Lean.Grind.CommRing α] {A B : α} (hAB : A * B = 1)
  (h : A * A * A * A = 1) :
  ObeliskV6.Fusion.Crossing.close2 (ObeliskV6.Fusion.Crossing.loop A B) (ObeliskV6.Fusion.Crossing.cube A B) =
    A * A * A * A * A * A *
      ObeliskV6.Fusion.Crossing.close2 (ObeliskV6.Fusion.Crossing.loop A B) (ObeliskV6.Fusion.Crossing.cross A B)
-/
#guard_msgs in
#check ObeliskV6.Fusion.Crossing.trefoil_classical

/--
info: 'ObeliskV6.Fusion.Crossing.ising_loop' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Fusion.Crossing.ising_loop

/--
info: ObeliskV6.Fusion.Crossing.ising_loop {α : Type} [Lean.Grind.CommRing α] {A B : α} (hAB : A * B = 1)
  (h8 : A * A * A * A * A * A * A * A = -1) :
  ObeliskV6.Fusion.Crossing.loop A B * ObeliskV6.Fusion.Crossing.loop A B = 2
-/
#guard_msgs in
#check ObeliskV6.Fusion.Crossing.ising_loop

/--
info: 'ObeliskV6.Fusion.Crossing.trefoil_ising' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Fusion.Crossing.trefoil_ising

/--
info: ObeliskV6.Fusion.Crossing.trefoil_ising {α : Type} [Lean.Grind.CommRing α] {A B : α} (hAB : A * B = 1)
  (h8 : A * A * A * A * A * A * A * A = -1) :
  ObeliskV6.Fusion.Crossing.close2 (ObeliskV6.Fusion.Crossing.loop A B) (ObeliskV6.Fusion.Crossing.cube A B) =
    -(A * A * A * A * A * A *
        ObeliskV6.Fusion.Crossing.close2 (ObeliskV6.Fusion.Crossing.loop A B) (ObeliskV6.Fusion.Crossing.cross A B))
-/
#guard_msgs in
#check ObeliskV6.Fusion.Crossing.trefoil_ising

/--
info: structure ObeliskV6.Fusion.Crossing.Three (α : Type) : Type
number of parameters: 1
fields:
  ObeliskV6.Fusion.Crossing.Three.one : α
  ObeliskV6.Fusion.Crossing.Three.e1 : α
  ObeliskV6.Fusion.Crossing.Three.e2 : α
  ObeliskV6.Fusion.Crossing.Three.e12 : α
  ObeliskV6.Fusion.Crossing.Three.e21 : α
constructor:
  ObeliskV6.Fusion.Crossing.Three.mk {α : Type} (one e1 e2 e12 e21 : α) : ObeliskV6.Fusion.Crossing.Three α
-/
#guard_msgs in
#print ObeliskV6.Fusion.Crossing.Three

/--
info: def ObeliskV6.Fusion.Crossing.Three.mul : {α : Type} →
  [Lean.Grind.CommRing α] →
    α → ObeliskV6.Fusion.Crossing.Three α → ObeliskV6.Fusion.Crossing.Three α → ObeliskV6.Fusion.Crossing.Three α :=
fun {α : Type} [Lean.Grind.CommRing α] (d : α) (x y : ObeliskV6.Fusion.Crossing.Three α) =>
  { one := x.one * y.one,
    e1 := x.one * y.e1 + x.e1 * y.one + d * x.e1 * y.e1 + x.e1 * y.e21 + x.e12 * y.e1 + d * x.e12 * y.e21,
    e2 := x.one * y.e2 + x.e2 * y.one + d * x.e2 * y.e2 + x.e2 * y.e12 + x.e21 * y.e2 + d * x.e21 * y.e12,
    e12 := x.one * y.e12 + x.e12 * y.one + x.e1 * y.e2 + d * x.e1 * y.e12 + d * x.e12 * y.e2 + x.e12 * y.e12,
    e21 := x.one * y.e21 + x.e21 * y.one + x.e2 * y.e1 + d * x.e2 * y.e21 + d * x.e21 * y.e1 + x.e21 * y.e21 }
-/
#guard_msgs in
#print ObeliskV6.Fusion.Crossing.Three.mul

/--
info: def ObeliskV6.Fusion.Crossing.Three.unit : {α : Type} → [Lean.Grind.CommRing α] → ObeliskV6.Fusion.Crossing.Three α :=
fun {α : Type} [Lean.Grind.CommRing α] => { one := 1, e1 := 0, e2 := 0, e12 := 0, e21 := 0 }
-/
#guard_msgs in
#print ObeliskV6.Fusion.Crossing.Three.unit

/--
info: def ObeliskV6.Fusion.Crossing.close3 : {α : Type} →
  [Lean.Grind.CommRing α] → α → ObeliskV6.Fusion.Crossing.Three α → α :=
fun {α : Type} [Lean.Grind.CommRing α] (d : α) (x : ObeliskV6.Fusion.Crossing.Three α) =>
  x.one * (d * d * d) + (x.e1 + x.e2) * (d * d) + (x.e12 + x.e21) * d
-/
#guard_msgs in
#print ObeliskV6.Fusion.Crossing.close3

/--
info: def ObeliskV6.Fusion.Crossing.sigma1 : {α : Type} →
  [Lean.Grind.CommRing α] → α → α → ObeliskV6.Fusion.Crossing.Three α :=
fun {α : Type} [Lean.Grind.CommRing α] (A B : α) => { one := A, e1 := B, e2 := 0, e12 := 0, e21 := 0 }
-/
#guard_msgs in
#print ObeliskV6.Fusion.Crossing.sigma1

/--
info: def ObeliskV6.Fusion.Crossing.sigma2 : {α : Type} →
  [Lean.Grind.CommRing α] → α → α → ObeliskV6.Fusion.Crossing.Three α :=
fun {α : Type} [Lean.Grind.CommRing α] (A B : α) => { one := A, e1 := 0, e2 := B, e12 := 0, e21 := 0 }
-/
#guard_msgs in
#print ObeliskV6.Fusion.Crossing.sigma2

/--
info: 'ObeliskV6.Fusion.Crossing.three_assoc' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Fusion.Crossing.three_assoc

/--
info: ObeliskV6.Fusion.Crossing.three_assoc {α : Type} [Lean.Grind.CommRing α] (d : α)
  (x y z : ObeliskV6.Fusion.Crossing.Three α) :
  ObeliskV6.Fusion.Crossing.Three.mul d (ObeliskV6.Fusion.Crossing.Three.mul d x y) z =
    ObeliskV6.Fusion.Crossing.Three.mul d x (ObeliskV6.Fusion.Crossing.Three.mul d y z)
-/
#guard_msgs in
#check ObeliskV6.Fusion.Crossing.three_assoc

/--
info: 'ObeliskV6.Fusion.Crossing.sigma1_inv' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Fusion.Crossing.sigma1_inv

/--
info: ObeliskV6.Fusion.Crossing.sigma1_inv {α : Type} [Lean.Grind.CommRing α] {A B : α} (hAB : A * B = 1) :
  ObeliskV6.Fusion.Crossing.Three.mul (ObeliskV6.Fusion.Crossing.loop A B) (ObeliskV6.Fusion.Crossing.sigma1 A B)
      (ObeliskV6.Fusion.Crossing.sigma1 B A) =
    ObeliskV6.Fusion.Crossing.Three.unit
-/
#guard_msgs in
#check ObeliskV6.Fusion.Crossing.sigma1_inv

/--
info: 'ObeliskV6.Fusion.Crossing.sigma2_inv' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Fusion.Crossing.sigma2_inv

/--
info: ObeliskV6.Fusion.Crossing.sigma2_inv {α : Type} [Lean.Grind.CommRing α] {A B : α} (hAB : A * B = 1) :
  ObeliskV6.Fusion.Crossing.Three.mul (ObeliskV6.Fusion.Crossing.loop A B) (ObeliskV6.Fusion.Crossing.sigma2 A B)
      (ObeliskV6.Fusion.Crossing.sigma2 B A) =
    ObeliskV6.Fusion.Crossing.Three.unit
-/
#guard_msgs in
#check ObeliskV6.Fusion.Crossing.sigma2_inv

/--
info: 'ObeliskV6.Fusion.Crossing.braid' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Fusion.Crossing.braid

/--
info: ObeliskV6.Fusion.Crossing.braid {α : Type} [Lean.Grind.CommRing α] {A B : α} (hAB : A * B = 1) :
  ObeliskV6.Fusion.Crossing.Three.mul (ObeliskV6.Fusion.Crossing.loop A B)
      (ObeliskV6.Fusion.Crossing.Three.mul (ObeliskV6.Fusion.Crossing.loop A B) (ObeliskV6.Fusion.Crossing.sigma1 A B)
        (ObeliskV6.Fusion.Crossing.sigma2 A B))
      (ObeliskV6.Fusion.Crossing.sigma1 A B) =
    ObeliskV6.Fusion.Crossing.Three.mul (ObeliskV6.Fusion.Crossing.loop A B)
      (ObeliskV6.Fusion.Crossing.Three.mul (ObeliskV6.Fusion.Crossing.loop A B) (ObeliskV6.Fusion.Crossing.sigma2 A B)
        (ObeliskV6.Fusion.Crossing.sigma1 A B))
      (ObeliskV6.Fusion.Crossing.sigma2 A B)
-/
#guard_msgs in
#check ObeliskV6.Fusion.Crossing.braid

/--
info: def ObeliskV6.Fusion.Crossing.embed : {α : Type} →
  [Lean.Grind.CommRing α] → ObeliskV6.Fusion.Crossing.Two α → ObeliskV6.Fusion.Crossing.Three α :=
fun {α : Type} [Lean.Grind.CommRing α] (x : ObeliskV6.Fusion.Crossing.Two α) =>
  { one := x.one, e1 := x.e, e2 := 0, e12 := 0, e21 := 0 }
-/
#guard_msgs in
#print ObeliskV6.Fusion.Crossing.embed

/--
info: 'ObeliskV6.Fusion.Crossing.markov' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Fusion.Crossing.markov

/--
info: ObeliskV6.Fusion.Crossing.markov {α : Type} [Lean.Grind.CommRing α] (d : α) (x : ObeliskV6.Fusion.Crossing.Two α) :
  ObeliskV6.Fusion.Crossing.close3 d (ObeliskV6.Fusion.Crossing.embed x) = d * ObeliskV6.Fusion.Crossing.close2 d x
-/
#guard_msgs in
#check ObeliskV6.Fusion.Crossing.markov

/--
info: def ObeliskV6.Fusion.Crossing.figureEight : {α : Type} →
  [Lean.Grind.CommRing α] → α → α → ObeliskV6.Fusion.Crossing.Three α :=
fun {α : Type} [Lean.Grind.CommRing α] (A B : α) =>
  ObeliskV6.Fusion.Crossing.Three.mul (ObeliskV6.Fusion.Crossing.loop A B)
    (ObeliskV6.Fusion.Crossing.Three.mul (ObeliskV6.Fusion.Crossing.loop A B)
      (ObeliskV6.Fusion.Crossing.Three.mul (ObeliskV6.Fusion.Crossing.loop A B) (ObeliskV6.Fusion.Crossing.sigma1 A B)
        (ObeliskV6.Fusion.Crossing.sigma2 B A))
      (ObeliskV6.Fusion.Crossing.sigma1 A B))
    (ObeliskV6.Fusion.Crossing.sigma2 B A)
-/
#guard_msgs in
#print ObeliskV6.Fusion.Crossing.figureEight

/--
info: 'ObeliskV6.Fusion.Crossing.figure_eight' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Fusion.Crossing.figure_eight

/--
info: ObeliskV6.Fusion.Crossing.figure_eight {α : Type} [Lean.Grind.CommRing α] {A B : α} (hAB : A * B = 1) :
  ObeliskV6.Fusion.Crossing.close3 (ObeliskV6.Fusion.Crossing.loop A B) (ObeliskV6.Fusion.Crossing.figureEight A B) -
      ObeliskV6.Fusion.Crossing.loop A B =
    ObeliskV6.Fusion.Crossing.loop A B * (ObeliskV6.Fusion.Crossing.loop A B * ObeliskV6.Fusion.Crossing.loop A B - 4) *
      (ObeliskV6.Fusion.Crossing.loop A B * ObeliskV6.Fusion.Crossing.loop A B - 1)
-/
#guard_msgs in
#check ObeliskV6.Fusion.Crossing.figure_eight

/--
info: 'ObeliskV6.Fusion.Crossing.figure_eight_classical' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Fusion.Crossing.figure_eight_classical

/--
info: ObeliskV6.Fusion.Crossing.figure_eight_classical {α : Type} [Lean.Grind.CommRing α] {A B : α} (hAB : A * B = 1)
  (h : A * A * A * A = 1) :
  ObeliskV6.Fusion.Crossing.close3 (ObeliskV6.Fusion.Crossing.loop A B) (ObeliskV6.Fusion.Crossing.figureEight A B) =
    ObeliskV6.Fusion.Crossing.loop A B
-/
#guard_msgs in
#check ObeliskV6.Fusion.Crossing.figure_eight_classical

/--
info: 'ObeliskV6.Fusion.Crossing.figure_eight_ising' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Fusion.Crossing.figure_eight_ising

/--
info: ObeliskV6.Fusion.Crossing.figure_eight_ising {α : Type} [Lean.Grind.CommRing α] {A B : α} (hAB : A * B = 1)
  (h8 : A * A * A * A * A * A * A * A = -1) :
  ObeliskV6.Fusion.Crossing.close3 (ObeliskV6.Fusion.Crossing.loop A B) (ObeliskV6.Fusion.Crossing.figureEight A B) =
    -ObeliskV6.Fusion.Crossing.loop A B
-/
#guard_msgs in
#check ObeliskV6.Fusion.Crossing.figure_eight_ising
