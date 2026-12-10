import ObeliskV6.Fusion.Dimensions

/-! # Guard entries for `ObeliskV6.Fusion.Dimensions`. See `Guardrails.lean` for the rules. -/

set_option pp.funBinderTypes true
set_option pp.coercions.types true

/-! ## ObeliskV6.Fusion.Dimensions — `ObeliskV6/Fusion/Dimensions.lean` -/

/--
info: structure ObeliskV6.Fusion.Quad (p q : Int) : Type
number of parameters: 2
fields:
  ObeliskV6.Fusion.Quad.a : Int
  ObeliskV6.Fusion.Quad.b : Int
constructor:
  ObeliskV6.Fusion.Quad.mk {p q : Int} (a b : Int) : ObeliskV6.Fusion.Quad p q
-/
#guard_msgs in
#print ObeliskV6.Fusion.Quad

/--
info: def ObeliskV6.Fusion.Quad.add : {p q : Int} →
  ObeliskV6.Fusion.Quad p q → ObeliskV6.Fusion.Quad p q → ObeliskV6.Fusion.Quad p q :=
fun {p q : Int} (u v : ObeliskV6.Fusion.Quad p q) => { a := u.a + v.a, b := u.b + v.b }
-/
#guard_msgs in
#print ObeliskV6.Fusion.Quad.add

/--
info: def ObeliskV6.Fusion.Quad.mul : {p q : Int} →
  ObeliskV6.Fusion.Quad p q → ObeliskV6.Fusion.Quad p q → ObeliskV6.Fusion.Quad p q :=
fun {p q : Int} (u v : ObeliskV6.Fusion.Quad p q) =>
  { a := u.a * v.a + p * (u.b * v.b), b := u.a * v.b + u.b * v.a + q * (u.b * v.b) }
-/
#guard_msgs in
#print ObeliskV6.Fusion.Quad.mul

/--
info: def ObeliskV6.Fusion.Quad.ofNat : {p q : Int} → Nat → ObeliskV6.Fusion.Quad p q :=
fun {p q : Int} (n : Nat) => { a := (↑n : Int), b := 0 }
-/
#guard_msgs in
#print ObeliskV6.Fusion.Quad.ofNat

/--
info: def ObeliskV6.Fusion.Quad.nsmul : {p q : Int} → Nat → ObeliskV6.Fusion.Quad p q → ObeliskV6.Fusion.Quad p q :=
fun {p q : Int} (n : Nat) (u : ObeliskV6.Fusion.Quad p q) => { a := (↑n : Int) * u.a, b := (↑n : Int) * u.b }
-/
#guard_msgs in
#print ObeliskV6.Fusion.Quad.nsmul

/--
info: def ObeliskV6.Fusion.Quad.zero : {p q : Int} → ObeliskV6.Fusion.Quad p q :=
fun {p q : Int} => { a := 0, b := 0 }
-/
#guard_msgs in
#print ObeliskV6.Fusion.Quad.zero

/--
info: def ObeliskV6.Fusion.Quad.sumTo : {p q : Int} → (Nat → ObeliskV6.Fusion.Quad p q) → Nat → ObeliskV6.Fusion.Quad p q :=
fun {p q : Int} (f : Nat → ObeliskV6.Fusion.Quad p q) (x : Nat) => Nat.brecOn x (ObeliskV6.Fusion.Quad.sumTo._f f)
-/
#guard_msgs in
#print ObeliskV6.Fusion.Quad.sumTo

/--
info: def ObeliskV6.Fusion.IsCharacter : {p q : Int} →
  ObeliskV6.Fusion.FusionRing → (Nat → ObeliskV6.Fusion.Quad p q) → Bool :=
fun {p q : Int} (F : ObeliskV6.Fusion.FusionRing) (d : Nat → ObeliskV6.Fusion.Quad p q) =>
  d 0 == ObeliskV6.Fusion.Quad.ofNat 1 &&
    ObeliskV6.Fusion.allTo F.size fun (a : Nat) =>
      ObeliskV6.Fusion.allTo F.size fun (b : Nat) =>
        (d a).mul (d b) ==
          ObeliskV6.Fusion.Quad.sumTo (fun (c : Nat) => ObeliskV6.Fusion.Quad.nsmul (F.N a b c) (d c)) F.size
-/
#guard_msgs in
#print ObeliskV6.Fusion.IsCharacter

/--
info: def ObeliskV6.Fusion.globalDim : {p q : Int} →
  ObeliskV6.Fusion.FusionRing → (Nat → ObeliskV6.Fusion.Quad p q) → ObeliskV6.Fusion.Quad p q :=
fun {p q : Int} (F : ObeliskV6.Fusion.FusionRing) (d : Nat → ObeliskV6.Fusion.Quad p q) =>
  ObeliskV6.Fusion.Quad.sumTo (fun (a : Nat) => (d a).mul (d (F.dual a))) F.size
-/
#guard_msgs in
#print ObeliskV6.Fusion.globalDim

/--
info: def ObeliskV6.Fusion.isingDim : Nat → ObeliskV6.Fusion.Quad 2 0 :=
fun (x : Nat) =>
  match x with
  | 2 => { a := 0, b := 1 }
  | x => { a := 1, b := 0 }
-/
#guard_msgs in
#print ObeliskV6.Fusion.isingDim

/--
info: 'ObeliskV6.Fusion.ising_dim' does not depend on any axioms
-/
#guard_msgs in
#print axioms ObeliskV6.Fusion.ising_dim

/--
info: ObeliskV6.Fusion.ising_dim :
  ObeliskV6.Fusion.IsCharacter ObeliskV6.Fusion.ising ObeliskV6.Fusion.isingDim = true ∧
    ObeliskV6.Fusion.globalDim ObeliskV6.Fusion.ising ObeliskV6.Fusion.isingDim = { a := 4, b := 0 }
-/
#guard_msgs in
#check ObeliskV6.Fusion.ising_dim

/--
info: def ObeliskV6.Fusion.fibDim : Nat → ObeliskV6.Fusion.Quad 1 1 :=
fun (x : Nat) =>
  match x with
  | 1 => { a := 0, b := 1 }
  | x => { a := 1, b := 0 }
-/
#guard_msgs in
#print ObeliskV6.Fusion.fibDim

/--
info: 'ObeliskV6.Fusion.fib_dim' does not depend on any axioms
-/
#guard_msgs in
#print axioms ObeliskV6.Fusion.fib_dim

/--
info: ObeliskV6.Fusion.fib_dim :
  ObeliskV6.Fusion.IsCharacter ObeliskV6.Fusion.fib ObeliskV6.Fusion.fibDim = true ∧
    ObeliskV6.Fusion.globalDim ObeliskV6.Fusion.fib ObeliskV6.Fusion.fibDim = { a := 2, b := 1 }
-/
#guard_msgs in
#check ObeliskV6.Fusion.fib_dim

/--
info: 'ObeliskV6.Fusion.fib_tau_sq' does not depend on any axioms
-/
#guard_msgs in
#print axioms ObeliskV6.Fusion.fib_tau_sq

/--
info: ObeliskV6.Fusion.fib_tau_sq :
  (ObeliskV6.Fusion.fibDim 1).mul (ObeliskV6.Fusion.fibDim 1) =
    (ObeliskV6.Fusion.fibDim 0).add (ObeliskV6.Fusion.fibDim 1)
-/
#guard_msgs in
#check ObeliskV6.Fusion.fib_tau_sq

/--
info: def ObeliskV6.Fusion.repS3Dim : Nat → ObeliskV6.Fusion.Quad 0 0 :=
fun (x : Nat) =>
  match x with
  | 2 => { a := 2, b := 0 }
  | x => { a := 1, b := 0 }
-/
#guard_msgs in
#print ObeliskV6.Fusion.repS3Dim

/--
info: 'ObeliskV6.Fusion.repS3_dim' does not depend on any axioms
-/
#guard_msgs in
#print axioms ObeliskV6.Fusion.repS3_dim

/--
info: ObeliskV6.Fusion.repS3_dim :
  ObeliskV6.Fusion.IsCharacter ObeliskV6.Fusion.repS3 ObeliskV6.Fusion.repS3Dim = true ∧
    ObeliskV6.Fusion.globalDim ObeliskV6.Fusion.repS3 ObeliskV6.Fusion.repS3Dim = { a := 6, b := 0 }
-/
#guard_msgs in
#check ObeliskV6.Fusion.repS3_dim

/--
info: def ObeliskV6.Fusion.tyKleinDim : Nat → ObeliskV6.Fusion.Quad 0 0 :=
fun (x : Nat) =>
  match x with
  | 4 => { a := 2, b := 0 }
  | x => { a := 1, b := 0 }
-/
#guard_msgs in
#print ObeliskV6.Fusion.tyKleinDim

/--
info: 'ObeliskV6.Fusion.tyKlein_dim' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ObeliskV6.Fusion.tyKlein_dim

/--
info: ObeliskV6.Fusion.tyKlein_dim :
  ObeliskV6.Fusion.IsCharacter ObeliskV6.Fusion.tyKlein ObeliskV6.Fusion.tyKleinDim = true ∧
    ObeliskV6.Fusion.globalDim ObeliskV6.Fusion.tyKlein ObeliskV6.Fusion.tyKleinDim = { a := 8, b := 0 }
-/
#guard_msgs in
#check ObeliskV6.Fusion.tyKlein_dim

/--
info: def ObeliskV6.Fusion.tyDim : (n : Nat) → Nat → ObeliskV6.Fusion.Quad (↑n : Int) 0 :=
fun (n a : Nat) => if a = n then { a := 0, b := 1 } else { a := 1, b := 0 }
-/
#guard_msgs in
#print ObeliskV6.Fusion.tyDim

/--
info: 'ObeliskV6.Fusion.ty_dim' does not depend on any axioms
-/
#guard_msgs in
#print axioms ObeliskV6.Fusion.ty_dim

/--
info: ObeliskV6.Fusion.ty_dim :
  ObeliskV6.Fusion.IsCharacter ObeliskV6.Fusion.ty2 (ObeliskV6.Fusion.tyDim 2) = true ∧
    ObeliskV6.Fusion.globalDim ObeliskV6.Fusion.ty2 (ObeliskV6.Fusion.tyDim 2) = { a := 4, b := 0 } ∧
      ObeliskV6.Fusion.IsCharacter ObeliskV6.Fusion.ty3 (ObeliskV6.Fusion.tyDim 3) = true ∧
        ObeliskV6.Fusion.globalDim ObeliskV6.Fusion.ty3 (ObeliskV6.Fusion.tyDim 3) = { a := 6, b := 0 } ∧
          ObeliskV6.Fusion.IsCharacter ObeliskV6.Fusion.ty4 (ObeliskV6.Fusion.tyDim 4) = true ∧
            ObeliskV6.Fusion.globalDim ObeliskV6.Fusion.ty4 (ObeliskV6.Fusion.tyDim 4) = { a := 8, b := 0 } ∧
              ObeliskV6.Fusion.IsCharacter ObeliskV6.Fusion.ty5 (ObeliskV6.Fusion.tyDim 5) = true ∧
                ObeliskV6.Fusion.globalDim ObeliskV6.Fusion.ty5 (ObeliskV6.Fusion.tyDim 5) = { a := 10, b := 0 }
-/
#guard_msgs in
#check ObeliskV6.Fusion.ty_dim

/--
info: 'ObeliskV6.Fusion.ty_line_sq' does not depend on any axioms
-/
#guard_msgs in
#print axioms ObeliskV6.Fusion.ty_line_sq

/--
info: ObeliskV6.Fusion.ty_line_sq :
  (ObeliskV6.Fusion.tyDim 2 2).mul (ObeliskV6.Fusion.tyDim 2 2) =
      { a := (↑(ObeliskV6.Fusion.ty2.outcomes 2 2) : Int), b := 0 } ∧
    (ObeliskV6.Fusion.tyDim 3 3).mul (ObeliskV6.Fusion.tyDim 3 3) =
        { a := (↑(ObeliskV6.Fusion.ty3.outcomes 3 3) : Int), b := 0 } ∧
      (ObeliskV6.Fusion.tyDim 4 4).mul (ObeliskV6.Fusion.tyDim 4 4) =
          { a := (↑(ObeliskV6.Fusion.ty4.outcomes 4 4) : Int), b := 0 } ∧
        (ObeliskV6.Fusion.tyDim 5 5).mul (ObeliskV6.Fusion.tyDim 5 5) =
          { a := (↑(ObeliskV6.Fusion.ty5.outcomes 5 5) : Int), b := 0 }
-/
#guard_msgs in
#check ObeliskV6.Fusion.ty_line_sq

/--
info: 'ObeliskV6.Fusion.ty_unbiased' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Fusion.ty_unbiased

/--
info: ObeliskV6.Fusion.ty_unbiased :
  1 / (↑(ObeliskV6.Fusion.ty2.outcomes 2 2) : Rat) = 1 / 2 ∧
    1 / (↑(ObeliskV6.Fusion.ty3.outcomes 3 3) : Rat) = 1 / 3 ∧
      1 / (↑(ObeliskV6.Fusion.ty4.outcomes 4 4) : Rat) = 1 / 4 ∧
        1 / (↑(ObeliskV6.Fusion.ty5.outcomes 5 5) : Rat) = 1 / 5
-/
#guard_msgs in
#check ObeliskV6.Fusion.ty_unbiased
