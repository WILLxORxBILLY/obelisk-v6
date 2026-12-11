import ObeliskV6.Bridges.WilsonLift

/-! # Guard entries for `ObeliskV6.Bridges.WilsonLift`. See `Guardrails.lean` for the rules. -/

set_option pp.funBinderTypes true
set_option pp.coercions.types true

/-! ## ObeliskV6.Bridges.WilsonLift — `core/ObeliskV6/Bridges/WilsonLift.lean` -/

/--
info: def ObeliskV6.Bridges.WilsonLift.par1 : {n : Nat} → (Fin n → Nat) → List (Fin n) → Nat :=
fun {n : Nat} (f : Fin n → Nat) (L : List (Fin n)) => (List.map f L).sum
-/
#guard_msgs in
#print ObeliskV6.Bridges.WilsonLift.par1

/--
info: def ObeliskV6.Bridges.WilsonLift.par2 : {n : Nat} → (Fin n → Fin n → Nat) → List (Fin n × Fin n) → Nat :=
fun {n : Nat} (f : Fin n → Fin n → Nat) (L : List (Fin n × Fin n)) =>
  (List.map (fun (p : Fin n × Fin n) => f p.fst p.snd) L).sum
-/
#guard_msgs in
#print ObeliskV6.Bridges.WilsonLift.par2

/--
info: def ObeliskV6.Bridges.WilsonLift.par3 : {n : Nat} →
  (Fin n → Fin n → Fin n → Nat) → List (Fin n × Fin n × Fin n) → Nat :=
fun {n : Nat} (f : Fin n → Fin n → Fin n → Nat) (L : List (Fin n × Fin n × Fin n)) =>
  (List.map (fun (t : Fin n × Fin n × Fin n) => f t.fst t.snd.fst t.snd.snd) L).sum
-/
#guard_msgs in
#print ObeliskV6.Bridges.WilsonLift.par3

/--
info: def ObeliskV6.Bridges.WilsonLift.d1 : {n : Nat} → (Fin n → Fin n → Fin n) → (Fin n → Nat) → Fin n → Fin n → Nat :=
fun {n : Nat} (mul : Fin n → Fin n → Fin n) (β : Fin n → Nat) (g h : Fin n) => β h + β (mul g h) + β g
-/
#guard_msgs in
#print ObeliskV6.Bridges.WilsonLift.d1

/--
info: def ObeliskV6.Bridges.WilsonLift.d2 : {n : Nat} →
  (Fin n → Fin n → Fin n) → (Fin n → Fin n → Nat) → Fin n → Fin n → Fin n → Nat :=
fun {n : Nat} (mul : Fin n → Fin n → Fin n) (c : Fin n → Fin n → Nat) (g h k : Fin n) =>
  c h k + c (mul g h) k + c g (mul h k) + c g h
-/
#guard_msgs in
#print ObeliskV6.Bridges.WilsonLift.d2

/--
info: def ObeliskV6.Bridges.WilsonLift.faces1 : {n : Nat} → (Fin n → Fin n → Fin n) → List (Fin n × Fin n) → List (Fin n) :=
fun {n : Nat} (mul : Fin n → Fin n → Fin n) (z : List (Fin n × Fin n)) =>
  List.flatMap (fun (p : Fin n × Fin n) => [p.snd, mul p.fst p.snd, p.fst]) z
-/
#guard_msgs in
#print ObeliskV6.Bridges.WilsonLift.faces1

/--
info: def ObeliskV6.Bridges.WilsonLift.faces2 : {n : Nat} →
  (Fin n → Fin n → Fin n) → List (Fin n × Fin n × Fin n) → List (Fin n × Fin n) :=
fun {n : Nat} (mul : Fin n → Fin n → Fin n) (w : List (Fin n × Fin n × Fin n)) =>
  List.flatMap
    (fun (t : Fin n × Fin n × Fin n) =>
      [(t.snd.fst, t.snd.snd), (mul t.fst t.snd.fst, t.snd.snd), (t.fst, mul t.snd.fst t.snd.snd), (t.fst, t.snd.fst)])
    w
-/
#guard_msgs in
#print ObeliskV6.Bridges.WilsonLift.faces2

/--
info: 'ObeliskV6.Bridges.WilsonLift.par2_d1' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.WilsonLift.par2_d1

/--
info: ObeliskV6.Bridges.WilsonLift.par2_d1 {n : Nat} (mul : Fin n → Fin n → Fin n) (β : Fin n → Nat)
  (z : List (Fin n × Fin n)) :
  ObeliskV6.Bridges.WilsonLift.par2 (ObeliskV6.Bridges.WilsonLift.d1 mul β) z =
    ObeliskV6.Bridges.WilsonLift.par1 β (ObeliskV6.Bridges.WilsonLift.faces1 mul z)
-/
#guard_msgs in
#check ObeliskV6.Bridges.WilsonLift.par2_d1

/--
info: 'ObeliskV6.Bridges.WilsonLift.par3_d2' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.WilsonLift.par3_d2

/--
info: ObeliskV6.Bridges.WilsonLift.par3_d2 {n : Nat} (mul : Fin n → Fin n → Fin n) (c : Fin n → Fin n → Nat)
  (w : List (Fin n × Fin n × Fin n)) :
  ObeliskV6.Bridges.WilsonLift.par3 (ObeliskV6.Bridges.WilsonLift.d2 mul c) w =
    ObeliskV6.Bridges.WilsonLift.par2 c (ObeliskV6.Bridges.WilsonLift.faces2 mul w)
-/
#guard_msgs in
#check ObeliskV6.Bridges.WilsonLift.par3_d2

/--
info: 'ObeliskV6.Bridges.WilsonLift.sum_perm' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.WilsonLift.sum_perm

/--
info: ObeliskV6.Bridges.WilsonLift.sum_perm {α : Type} (f : α → Nat) {L M : List α} (h : L.Perm M) :
  (List.map f L).sum = (List.map f M).sum
-/
#guard_msgs in
#check ObeliskV6.Bridges.WilsonLift.sum_perm

/--
info: 'ObeliskV6.Bridges.WilsonLift.sum_double' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.WilsonLift.sum_double

/--
info: ObeliskV6.Bridges.WilsonLift.sum_double {α : Type} (f : α → Nat) (L : List α) :
  (List.map f (L ++ L)).sum = 2 * (List.map f L).sum
-/
#guard_msgs in
#check ObeliskV6.Bridges.WilsonLift.sum_double

/--
info: 'ObeliskV6.Bridges.WilsonLift.sum_even' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.WilsonLift.sum_even

/--
info: ObeliskV6.Bridges.WilsonLift.sum_even {α : Type} (f : α → Nat) (L : List α) (h : ∀ (x : α), x ∈ L → f x % 2 = 0) :
  (List.map f L).sum % 2 = 0
-/
#guard_msgs in
#check ObeliskV6.Bridges.WilsonLift.sum_even

/--
info: 'ObeliskV6.Bridges.WilsonLift.sum_add' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.WilsonLift.sum_add

/--
info: ObeliskV6.Bridges.WilsonLift.sum_add {α : Type} (f g : α → Nat) (L : List α) :
  (List.map (fun (x : α) => f x + g x) L).sum = (List.map f L).sum + (List.map g L).sum
-/
#guard_msgs in
#check ObeliskV6.Bridges.WilsonLift.sum_add

/--
info: def ObeliskV6.Bridges.WilsonLift.a : ObeliskV6.Bridges.QuaternionClass.Twisted.E → Nat :=
fun (g : ObeliskV6.Bridges.QuaternionClass.Twisted.E) => (↑g : Nat) % 4 % 2
-/
#guard_msgs in
#print ObeliskV6.Bridges.WilsonLift.a

/--
info: def ObeliskV6.Bridges.WilsonLift.b : ObeliskV6.Bridges.QuaternionClass.Twisted.E → Nat :=
fun (g : ObeliskV6.Bridges.QuaternionClass.Twisted.E) => (↑g : Nat) / 4 % 2
-/
#guard_msgs in
#print ObeliskV6.Bridges.WilsonLift.b

/--
info: def ObeliskV6.Bridges.WilsonLift.r : ObeliskV6.Bridges.QuaternionClass.Twisted.E → Nat :=
fun (g : ObeliskV6.Bridges.QuaternionClass.Twisted.E) => (↑g : Nat) % 4 / 2
-/
#guard_msgs in
#print ObeliskV6.Bridges.WilsonLift.r

/--
info: def ObeliskV6.Bridges.WilsonLift.s : ObeliskV6.Bridges.QuaternionClass.Twisted.E → Nat :=
fun (g : ObeliskV6.Bridges.QuaternionClass.Twisted.E) => (↑g : Nat) / 4 / 2
-/
#guard_msgs in
#print ObeliskV6.Bridges.WilsonLift.s

/--
info: def ObeliskV6.Bridges.WilsonLift.inH : ObeliskV6.Bridges.QuaternionClass.Twisted.E → Bool :=
fun (g : ObeliskV6.Bridges.QuaternionClass.Twisted.E) => decide ((↑g : Nat) % 4 % 2 = 0)
-/
#guard_msgs in
#print ObeliskV6.Bridges.WilsonLift.inH

/--
info: def ObeliskV6.Bridges.WilsonLift.inJ : ObeliskV6.Bridges.QuaternionClass.Twisted.E → Bool :=
fun (g : ObeliskV6.Bridges.QuaternionClass.Twisted.E) => decide ((↑g : Nat) % 4 % 2 = (↑g : Nat) / 4 % 2)
-/
#guard_msgs in
#print ObeliskV6.Bridges.WilsonLift.inJ

/--
info: 'ObeliskV6.Bridges.WilsonLift.a_hom' does not depend on any axioms
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.WilsonLift.a_hom

/--
info: ObeliskV6.Bridges.WilsonLift.a_hom (g h : ObeliskV6.Bridges.QuaternionClass.Twisted.E) :
  ObeliskV6.Bridges.WilsonLift.a (ObeliskV6.Bridges.QuaternionClass.Twisted.emul g h) =
    (ObeliskV6.Bridges.WilsonLift.a g + ObeliskV6.Bridges.WilsonLift.a h) % 2
-/
#guard_msgs in
#check ObeliskV6.Bridges.WilsonLift.a_hom

/--
info: 'ObeliskV6.Bridges.WilsonLift.b_hom' does not depend on any axioms
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.WilsonLift.b_hom

/--
info: ObeliskV6.Bridges.WilsonLift.b_hom (g h : ObeliskV6.Bridges.QuaternionClass.Twisted.E) :
  ObeliskV6.Bridges.WilsonLift.b (ObeliskV6.Bridges.QuaternionClass.Twisted.emul g h) =
    (ObeliskV6.Bridges.WilsonLift.b g + ObeliskV6.Bridges.WilsonLift.b h) % 2
-/
#guard_msgs in
#check ObeliskV6.Bridges.WilsonLift.b_hom

/--
info: 'ObeliskV6.Bridges.WilsonLift.stabilisers' does not depend on any axioms
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.WilsonLift.stabilisers

/--
info: ObeliskV6.Bridges.WilsonLift.stabilisers :
  (∀ (g h : ObeliskV6.Bridges.QuaternionClass.Twisted.E),
      ObeliskV6.Bridges.WilsonLift.inH g = true →
        ObeliskV6.Bridges.WilsonLift.inH h = true →
          ObeliskV6.Bridges.WilsonLift.inH (ObeliskV6.Bridges.QuaternionClass.Twisted.emul g h) = true ∧
            ObeliskV6.Bridges.QuaternionClass.Twisted.emul g h = ObeliskV6.Bridges.QuaternionClass.Twisted.emul h g) ∧
    ∀ (g h : ObeliskV6.Bridges.QuaternionClass.Twisted.E),
      ObeliskV6.Bridges.WilsonLift.inJ g = true →
        ObeliskV6.Bridges.WilsonLift.inJ h = true →
          ObeliskV6.Bridges.WilsonLift.inJ (ObeliskV6.Bridges.QuaternionClass.Twisted.emul g h) = true ∧
            ObeliskV6.Bridges.QuaternionClass.Twisted.emul g h = ObeliskV6.Bridges.QuaternionClass.Twisted.emul h g
-/
#guard_msgs in
#check ObeliskV6.Bridges.WilsonLift.stabilisers

/--
info: 'ObeliskV6.Bridges.WilsonLift.r_char' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.WilsonLift.r_char

/--
info: ObeliskV6.Bridges.WilsonLift.r_char :
  (∀ (g h : ObeliskV6.Bridges.QuaternionClass.Twisted.E),
      ObeliskV6.Bridges.WilsonLift.inH g = true →
        ObeliskV6.Bridges.WilsonLift.inH h = true →
          ObeliskV6.Bridges.WilsonLift.r (ObeliskV6.Bridges.QuaternionClass.Twisted.emul g h) =
            (ObeliskV6.Bridges.WilsonLift.r g + ObeliskV6.Bridges.WilsonLift.r h) % 2) ∧
    (∀ (g h : ObeliskV6.Bridges.QuaternionClass.Twisted.E),
        ObeliskV6.Bridges.WilsonLift.inJ g = true →
          ObeliskV6.Bridges.WilsonLift.inJ h = true →
            ObeliskV6.Bridges.WilsonLift.r (ObeliskV6.Bridges.QuaternionClass.Twisted.emul g h) =
              (ObeliskV6.Bridges.WilsonLift.r g + ObeliskV6.Bridges.WilsonLift.r h) % 2) ∧
      ObeliskV6.Bridges.WilsonLift.r (ObeliskV6.Bridges.QuaternionClass.Twisted.emul 1 1) ≠
        (ObeliskV6.Bridges.WilsonLift.r 1 + ObeliskV6.Bridges.WilsonLift.r 1) % 2
-/
#guard_msgs in
#check ObeliskV6.Bridges.WilsonLift.r_char

/--
info: @[reducible] def ObeliskV6.Bridges.WilsonLift.Gf : Type :=
Fin 8
-/
#guard_msgs in
#print ObeliskV6.Bridges.WilsonLift.Gf

/--
info: def ObeliskV6.Bridges.WilsonLift.gmul : ObeliskV6.Bridges.WilsonLift.Gf →
  ObeliskV6.Bridges.WilsonLift.Gf → ObeliskV6.Bridges.WilsonLift.Gf :=
fun (u v : ObeliskV6.Bridges.WilsonLift.Gf) =>
  ⟨4 * (((↑u : Nat) / 4 + (↑v : Nat) / 4) % 2) + ((↑u : Nat) % 4 + (↑v : Nat) % 4) % 4, ⋯⟩
-/
#guard_msgs in
#print ObeliskV6.Bridges.WilsonLift.gmul

/--
info: def ObeliskV6.Bridges.WilsonLift.pE : ObeliskV6.Bridges.QuaternionClass.Twisted.E → ObeliskV6.Bridges.WilsonLift.Gf :=
fun (g : ObeliskV6.Bridges.QuaternionClass.Twisted.E) => ⟨4 * ObeliskV6.Bridges.WilsonLift.a g + (↑g : Nat) / 4, ⋯⟩
-/
#guard_msgs in
#print ObeliskV6.Bridges.WilsonLift.pE

/--
info: def ObeliskV6.Bridges.WilsonLift.toKE : ObeliskV6.Bridges.QuaternionClass.Twisted.E → Nat × Nat :=
fun (g : ObeliskV6.Bridges.QuaternionClass.Twisted.E) =>
  (ObeliskV6.Bridges.WilsonLift.a g, ObeliskV6.Bridges.WilsonLift.b g)
-/
#guard_msgs in
#print ObeliskV6.Bridges.WilsonLift.toKE

/--
info: def ObeliskV6.Bridges.WilsonLift.toKG : ObeliskV6.Bridges.WilsonLift.Gf → Nat × Nat :=
fun (u : ObeliskV6.Bridges.WilsonLift.Gf) => ((↑u : Nat) / 4, (↑u : Nat) % 4 % 2)
-/
#guard_msgs in
#print ObeliskV6.Bridges.WilsonLift.toKG

/--
info: def ObeliskV6.Bridges.WilsonLift.split : ObeliskV6.Bridges.QuaternionClass.Twisted.E →
  Fin 2 → ObeliskV6.Bridges.QuaternionClass.Twisted.E × ObeliskV6.Bridges.WilsonLift.Gf :=
fun (g : ObeliskV6.Bridges.QuaternionClass.Twisted.E) (ε : Fin 2) =>
  (g, ObeliskV6.Bridges.WilsonLift.gmul (ObeliskV6.Bridges.WilsonLift.pE g) (if (↑ε : Nat) = 0 then 0 else 2))
-/
#guard_msgs in
#print ObeliskV6.Bridges.WilsonLift.split

/--
info: 'ObeliskV6.Bridges.WilsonLift.pE_hom' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.WilsonLift.pE_hom

/--
info: ObeliskV6.Bridges.WilsonLift.pE_hom (g h : ObeliskV6.Bridges.QuaternionClass.Twisted.E) :
  ObeliskV6.Bridges.WilsonLift.pE (ObeliskV6.Bridges.QuaternionClass.Twisted.emul g h) =
    ObeliskV6.Bridges.WilsonLift.gmul (ObeliskV6.Bridges.WilsonLift.pE g) (ObeliskV6.Bridges.WilsonLift.pE h)
-/
#guard_msgs in
#check ObeliskV6.Bridges.WilsonLift.pE_hom

/--
info: 'ObeliskV6.Bridges.WilsonLift.fibre_split' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.WilsonLift.fibre_split

/--
info: ObeliskV6.Bridges.WilsonLift.fibre_split :
  (∀ (g : ObeliskV6.Bridges.QuaternionClass.Twisted.E) (ε : Fin 2),
      ObeliskV6.Bridges.WilsonLift.toKE (ObeliskV6.Bridges.WilsonLift.split g ε).fst =
        ObeliskV6.Bridges.WilsonLift.toKG (ObeliskV6.Bridges.WilsonLift.split g ε).snd) ∧
    (∀ (g : ObeliskV6.Bridges.QuaternionClass.Twisted.E) (ε : Fin 2) (h : ObeliskV6.Bridges.QuaternionClass.Twisted.E)
        (δ : Fin 2),
        ObeliskV6.Bridges.WilsonLift.split (ObeliskV6.Bridges.QuaternionClass.Twisted.emul g h)
            ⟨((↑ε : Nat) + (↑δ : Nat)) % 2, ⋯⟩ =
          (ObeliskV6.Bridges.QuaternionClass.Twisted.emul (ObeliskV6.Bridges.WilsonLift.split g ε).fst
              (ObeliskV6.Bridges.WilsonLift.split h δ).fst,
            ObeliskV6.Bridges.WilsonLift.gmul (ObeliskV6.Bridges.WilsonLift.split g ε).snd
              (ObeliskV6.Bridges.WilsonLift.split h δ).snd)) ∧
      (∀ (g : ObeliskV6.Bridges.QuaternionClass.Twisted.E) (ε : Fin 2) (h : ObeliskV6.Bridges.QuaternionClass.Twisted.E)
          (δ : Fin 2),
          ObeliskV6.Bridges.WilsonLift.split g ε = ObeliskV6.Bridges.WilsonLift.split h δ → g = h ∧ ε = δ) ∧
        ∀ (g : ObeliskV6.Bridges.QuaternionClass.Twisted.E) (u : ObeliskV6.Bridges.WilsonLift.Gf),
          ObeliskV6.Bridges.WilsonLift.toKE g = ObeliskV6.Bridges.WilsonLift.toKG u →
            ∃ (ε : Fin 2), ObeliskV6.Bridges.WilsonLift.split g ε = (g, u)
-/
#guard_msgs in
#check ObeliskV6.Bridges.WilsonLift.fibre_split

/--
info: @[reducible] def ObeliskV6.Bridges.WilsonLift.W : Type :=
Fin 4
-/
#guard_msgs in
#print ObeliskV6.Bridges.WilsonLift.W

/--
info: def ObeliskV6.Bridges.WilsonLift.wadd : ObeliskV6.Bridges.WilsonLift.W →
  ObeliskV6.Bridges.WilsonLift.W → ObeliskV6.Bridges.WilsonLift.W :=
fun (x y : ObeliskV6.Bridges.WilsonLift.W) => ⟨((↑x : Nat) ^^^ (↑y : Nat)) % 4, ⋯⟩
-/
#guard_msgs in
#print ObeliskV6.Bridges.WilsonLift.wadd

/--
info: def ObeliskV6.Bridges.WilsonLift.mbit : ObeliskV6.Bridges.WilsonLift.W → Nat :=
fun (x : ObeliskV6.Bridges.WilsonLift.W) => (↑x : Nat) / 2
-/
#guard_msgs in
#print ObeliskV6.Bridges.WilsonLift.mbit

/--
info: def ObeliskV6.Bridges.WilsonLift.fbit : ObeliskV6.Bridges.WilsonLift.W → Nat :=
fun (x : ObeliskV6.Bridges.WilsonLift.W) => (↑x : Nat) % 2
-/
#guard_msgs in
#print ObeliskV6.Bridges.WilsonLift.fbit

/--
info: def ObeliskV6.Bridges.WilsonLift.ρ : ObeliskV6.Bridges.QuaternionClass.Twisted.E →
  ObeliskV6.Bridges.WilsonLift.W → ObeliskV6.Bridges.WilsonLift.W :=
fun (g : ObeliskV6.Bridges.QuaternionClass.Twisted.E) (x : ObeliskV6.Bridges.WilsonLift.W) =>
  if ObeliskV6.Bridges.WilsonLift.b g = 1 ∧ ObeliskV6.Bridges.WilsonLift.mbit x = 1 then
    ObeliskV6.Bridges.WilsonLift.wadd x 1
  else x
-/
#guard_msgs in
#print ObeliskV6.Bridges.WilsonLift.ρ

/--
info: def ObeliskV6.Bridges.WilsonLift.Crossed : (ObeliskV6.Bridges.QuaternionClass.Twisted.E →
    ObeliskV6.Bridges.WilsonLift.W) →
  Prop :=
fun (q : ObeliskV6.Bridges.QuaternionClass.Twisted.E → ObeliskV6.Bridges.WilsonLift.W) =>
  ∀ (g h : ObeliskV6.Bridges.QuaternionClass.Twisted.E),
    q (ObeliskV6.Bridges.QuaternionClass.Twisted.emul g h) =
      ObeliskV6.Bridges.WilsonLift.wadd (q g) (ObeliskV6.Bridges.WilsonLift.ρ g (q h))
-/
#guard_msgs in
#print ObeliskV6.Bridges.WilsonLift.Crossed

/--
info: 'ObeliskV6.Bridges.WilsonLift.fbit_law' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.WilsonLift.fbit_law

/--
info: ObeliskV6.Bridges.WilsonLift.fbit_law (g : ObeliskV6.Bridges.QuaternionClass.Twisted.E)
  (x y : ObeliskV6.Bridges.WilsonLift.W) :
  ObeliskV6.Bridges.WilsonLift.fbit (ObeliskV6.Bridges.WilsonLift.wadd x (ObeliskV6.Bridges.WilsonLift.ρ g y)) =
      (ObeliskV6.Bridges.WilsonLift.fbit x + ObeliskV6.Bridges.WilsonLift.fbit y +
          ObeliskV6.Bridges.WilsonLift.b g * ObeliskV6.Bridges.WilsonLift.mbit y) %
        2 ∧
    ObeliskV6.Bridges.WilsonLift.mbit (ObeliskV6.Bridges.WilsonLift.wadd x (ObeliskV6.Bridges.WilsonLift.ρ g y)) =
      (ObeliskV6.Bridges.WilsonLift.mbit x + ObeliskV6.Bridges.WilsonLift.mbit y) % 2
-/
#guard_msgs in
#check ObeliskV6.Bridges.WilsonLift.fbit_law

/--
info: 'ObeliskV6.Bridges.WilsonLift.bb_coboundary' does not depend on any axioms
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.WilsonLift.bb_coboundary

/--
info: ObeliskV6.Bridges.WilsonLift.bb_coboundary (g h : ObeliskV6.Bridges.QuaternionClass.Twisted.E) :
  (ObeliskV6.Bridges.WilsonLift.b g * ObeliskV6.Bridges.WilsonLift.b h +
        ObeliskV6.Bridges.WilsonLift.d1 ObeliskV6.Bridges.QuaternionClass.Twisted.emul ObeliskV6.Bridges.WilsonLift.s g
          h) %
      2 =
    0
-/
#guard_msgs in
#check ObeliskV6.Bridges.WilsonLift.bb_coboundary

/--
info: def ObeliskV6.Bridges.WilsonLift.qb : ObeliskV6.Bridges.QuaternionClass.Twisted.E → ObeliskV6.Bridges.WilsonLift.W :=
fun (g : ObeliskV6.Bridges.QuaternionClass.Twisted.E) => ⟨[0, 2, 1, 3].getD ((↑g : Nat) / 4) 0 % 4, ⋯⟩
-/
#guard_msgs in
#print ObeliskV6.Bridges.WilsonLift.qb

/--
info: 'ObeliskV6.Bridges.WilsonLift.b_lifts' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.WilsonLift.b_lifts

/--
info: ObeliskV6.Bridges.WilsonLift.b_lifts :
  (∀ (g h : ObeliskV6.Bridges.QuaternionClass.Twisted.E),
      ObeliskV6.Bridges.WilsonLift.qb (ObeliskV6.Bridges.QuaternionClass.Twisted.emul g h) =
        ObeliskV6.Bridges.WilsonLift.wadd (ObeliskV6.Bridges.WilsonLift.qb g)
          (ObeliskV6.Bridges.WilsonLift.ρ g (ObeliskV6.Bridges.WilsonLift.qb h))) ∧
    ∀ (g : ObeliskV6.Bridges.QuaternionClass.Twisted.E),
      ObeliskV6.Bridges.WilsonLift.mbit (ObeliskV6.Bridges.WilsonLift.qb g) = ObeliskV6.Bridges.WilsonLift.b g
-/
#guard_msgs in
#check ObeliskV6.Bridges.WilsonLift.b_lifts

/--
info: def ObeliskV6.Bridges.WilsonLift.zA : List
  (ObeliskV6.Bridges.QuaternionClass.Twisted.E × ObeliskV6.Bridges.QuaternionClass.Twisted.E) :=
[(14, 14), (15, 15)]
-/
#guard_msgs in
#print ObeliskV6.Bridges.WilsonLift.zA

/--
info: 'ObeliskV6.Bridges.WilsonLift.zA_closed' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.WilsonLift.zA_closed

/--
info: ObeliskV6.Bridges.WilsonLift.zA_closed :
  (ObeliskV6.Bridges.WilsonLift.faces1 ObeliskV6.Bridges.QuaternionClass.Twisted.emul
        ObeliskV6.Bridges.WilsonLift.zA).Perm
    ([14, 8, 15] ++ [14, 8, 15])
-/
#guard_msgs in
#check ObeliskV6.Bridges.WilsonLift.zA_closed

/--
info: 'ObeliskV6.Bridges.WilsonLift.a_no_lift' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.WilsonLift.a_no_lift

/--
info: ObeliskV6.Bridges.WilsonLift.a_no_lift :
  ¬∃ (q : ObeliskV6.Bridges.QuaternionClass.Twisted.E → ObeliskV6.Bridges.WilsonLift.W),
      ObeliskV6.Bridges.WilsonLift.Crossed q ∧
        ∀ (g : ObeliskV6.Bridges.QuaternionClass.Twisted.E),
          ObeliskV6.Bridges.WilsonLift.mbit (q g) = ObeliskV6.Bridges.WilsonLift.a g
-/
#guard_msgs in
#check ObeliskV6.Bridges.WilsonLift.a_no_lift

/--
info: def ObeliskV6.Bridges.WilsonLift.brb : ObeliskV6.Bridges.QuaternionClass.Twisted.E →
  ObeliskV6.Bridges.QuaternionClass.Twisted.E → ObeliskV6.Bridges.QuaternionClass.Twisted.E → Nat :=
fun (g h k : ObeliskV6.Bridges.QuaternionClass.Twisted.E) =>
  ObeliskV6.Bridges.WilsonLift.b g * ObeliskV6.Bridges.WilsonLift.r h * ObeliskV6.Bridges.WilsonLift.b k
-/
#guard_msgs in
#print ObeliskV6.Bridges.WilsonLift.brb

/--
info: def ObeliskV6.Bridges.WilsonLift.ηJ : List
  (ObeliskV6.Bridges.QuaternionClass.Twisted.E × ObeliskV6.Bridges.QuaternionClass.Twisted.E) :=
[(5, 7), (5, 15), (7, 7), (7, 15), (8, 2), (8, 7), (8, 10), (8, 15), (10, 2), (10, 7), (10, 10), (10, 15), (13, 2),
  (13, 10), (15, 2), (15, 10)]
-/
#guard_msgs in
#print ObeliskV6.Bridges.WilsonLift.ηJ

/--
info: def ObeliskV6.Bridges.WilsonLift.ηH : List
  (ObeliskV6.Bridges.QuaternionClass.Twisted.E × ObeliskV6.Bridges.QuaternionClass.Twisted.E) :=
[(4, 6), (4, 14), (6, 6), (6, 14), (8, 2), (8, 6), (8, 10), (8, 14), (10, 2), (10, 6), (10, 10), (10, 14), (12, 2),
  (12, 10), (14, 2), (14, 10)]
-/
#guard_msgs in
#print ObeliskV6.Bridges.WilsonLift.ηH

/--
info: def ObeliskV6.Bridges.WilsonLift.ind : List
    (ObeliskV6.Bridges.QuaternionClass.Twisted.E × ObeliskV6.Bridges.QuaternionClass.Twisted.E) →
  ObeliskV6.Bridges.QuaternionClass.Twisted.E → ObeliskV6.Bridges.QuaternionClass.Twisted.E → Nat :=
fun (L : List (ObeliskV6.Bridges.QuaternionClass.Twisted.E × ObeliskV6.Bridges.QuaternionClass.Twisted.E))
    (g h : ObeliskV6.Bridges.QuaternionClass.Twisted.E) =>
  if L.contains (g, h) = true then 1 else 0
-/
#guard_msgs in
#print ObeliskV6.Bridges.WilsonLift.ind

/--
info: 'ObeliskV6.Bridges.WilsonLift.lift_one' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.WilsonLift.lift_one

/--
info: ObeliskV6.Bridges.WilsonLift.lift_one (g h k : ObeliskV6.Bridges.QuaternionClass.Twisted.E) :
  ObeliskV6.Bridges.WilsonLift.inJ g = true →
    ObeliskV6.Bridges.WilsonLift.inJ h = true →
      ObeliskV6.Bridges.WilsonLift.inJ k = true →
        (ObeliskV6.Bridges.WilsonLift.brb g h k +
              ObeliskV6.Bridges.WilsonLift.d2 ObeliskV6.Bridges.QuaternionClass.Twisted.emul
                (ObeliskV6.Bridges.WilsonLift.ind ObeliskV6.Bridges.WilsonLift.ηJ) g h k) %
            2 =
          0
-/
#guard_msgs in
#check ObeliskV6.Bridges.WilsonLift.lift_one

/--
info: 'ObeliskV6.Bridges.WilsonLift.lift_two' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.WilsonLift.lift_two

/--
info: ObeliskV6.Bridges.WilsonLift.lift_two (g h k : ObeliskV6.Bridges.QuaternionClass.Twisted.E) :
  ObeliskV6.Bridges.WilsonLift.inH g = true →
    ObeliskV6.Bridges.WilsonLift.inH h = true →
      ObeliskV6.Bridges.WilsonLift.inH k = true →
        (ObeliskV6.Bridges.WilsonLift.brb g h k +
              ObeliskV6.Bridges.WilsonLift.d2 ObeliskV6.Bridges.QuaternionClass.Twisted.emul
                (ObeliskV6.Bridges.WilsonLift.ind ObeliskV6.Bridges.WilsonLift.ηH) g h k) %
            2 =
          0
-/
#guard_msgs in
#check ObeliskV6.Bridges.WilsonLift.lift_two

/--
info: def ObeliskV6.Bridges.WilsonLift.br : ObeliskV6.Bridges.QuaternionClass.Twisted.E →
  ObeliskV6.Bridges.QuaternionClass.Twisted.E → Nat :=
fun (g h : ObeliskV6.Bridges.QuaternionClass.Twisted.E) =>
  ObeliskV6.Bridges.WilsonLift.b g * ObeliskV6.Bridges.WilsonLift.r h
-/
#guard_msgs in
#print ObeliskV6.Bridges.WilsonLift.br

/--
info: def ObeliskV6.Bridges.WilsonLift.InImage : (ObeliskV6.Bridges.QuaternionClass.Twisted.E →
    ObeliskV6.Bridges.QuaternionClass.Twisted.E → Nat) →
  (ObeliskV6.Bridges.QuaternionClass.Twisted.E → ObeliskV6.Bridges.QuaternionClass.Twisted.E → Nat) → Prop :=
fun (xH xJ : ObeliskV6.Bridges.QuaternionClass.Twisted.E → ObeliskV6.Bridges.QuaternionClass.Twisted.E → Nat) =>
  ∃ (c : ObeliskV6.Bridges.QuaternionClass.Twisted.E → ObeliskV6.Bridges.QuaternionClass.Twisted.E → Nat),
    ∃ (βH : ObeliskV6.Bridges.QuaternionClass.Twisted.E → Nat),
      ∃ (βJ : ObeliskV6.Bridges.QuaternionClass.Twisted.E → Nat),
        (∀ (g h k : ObeliskV6.Bridges.QuaternionClass.Twisted.E),
            ObeliskV6.Bridges.WilsonLift.d2 ObeliskV6.Bridges.QuaternionClass.Twisted.emul c g h k % 2 = 0) ∧
          (∀ (g h : ObeliskV6.Bridges.QuaternionClass.Twisted.E),
              ObeliskV6.Bridges.WilsonLift.inH g = true →
                ObeliskV6.Bridges.WilsonLift.inH h = true →
                  (c g h + ObeliskV6.Bridges.WilsonLift.d1 ObeliskV6.Bridges.QuaternionClass.Twisted.emul βH g h +
                        xH g h) %
                      2 =
                    0) ∧
            ∀ (g h : ObeliskV6.Bridges.QuaternionClass.Twisted.E),
              ObeliskV6.Bridges.WilsonLift.inJ g = true →
                ObeliskV6.Bridges.WilsonLift.inJ h = true →
                  (c g h + ObeliskV6.Bridges.WilsonLift.d1 ObeliskV6.Bridges.QuaternionClass.Twisted.emul βJ g h +
                        xJ g h) %
                      2 =
                    0
-/
#guard_msgs in
#print ObeliskV6.Bridges.WilsonLift.InImage

/--
info: 'ObeliskV6.Bridges.WilsonLift.not_in_image' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.WilsonLift.not_in_image

/--
info: ObeliskV6.Bridges.WilsonLift.not_in_image
  (xH xJ : ObeliskV6.Bridges.QuaternionClass.Twisted.E → ObeliskV6.Bridges.QuaternionClass.Twisted.E → Nat)
  (w :
    List
      (ObeliskV6.Bridges.QuaternionClass.Twisted.E ×
        ObeliskV6.Bridges.QuaternionClass.Twisted.E × ObeliskV6.Bridges.QuaternionClass.Twisted.E))
  (zH zJ Q D : List (ObeliskV6.Bridges.QuaternionClass.Twisted.E × ObeliskV6.Bridges.QuaternionClass.Twisted.E))
  (QH QJ : List ObeliskV6.Bridges.QuaternionClass.Twisted.E)
  (hw :
    (ObeliskV6.Bridges.WilsonLift.faces2 ObeliskV6.Bridges.QuaternionClass.Twisted.emul w ++ (D ++ D)).Perm
      (zH ++ zJ ++ (Q ++ Q)))
  (hH : (ObeliskV6.Bridges.WilsonLift.faces1 ObeliskV6.Bridges.QuaternionClass.Twisted.emul zH).Perm (QH ++ QH))
  (hJ : (ObeliskV6.Bridges.WilsonLift.faces1 ObeliskV6.Bridges.QuaternionClass.Twisted.emul zJ).Perm (QJ ++ QJ))
  (sH :
    ∀ (p : ObeliskV6.Bridges.QuaternionClass.Twisted.E × ObeliskV6.Bridges.QuaternionClass.Twisted.E),
      p ∈ zH → ObeliskV6.Bridges.WilsonLift.inH p.fst = true ∧ ObeliskV6.Bridges.WilsonLift.inH p.snd = true)
  (sJ :
    ∀ (p : ObeliskV6.Bridges.QuaternionClass.Twisted.E × ObeliskV6.Bridges.QuaternionClass.Twisted.E),
      p ∈ zJ → ObeliskV6.Bridges.WilsonLift.inJ p.fst = true ∧ ObeliskV6.Bridges.WilsonLift.inJ p.snd = true)
  (odd : (ObeliskV6.Bridges.WilsonLift.par2 xH zH + ObeliskV6.Bridges.WilsonLift.par2 xJ zJ) % 2 = 1) :
  ¬ObeliskV6.Bridges.WilsonLift.InImage xH xJ
-/
#guard_msgs in
#check ObeliskV6.Bridges.WilsonLift.not_in_image

/--
info: def ObeliskV6.Bridges.WilsonLift.wB : List
  (ObeliskV6.Bridges.QuaternionClass.Twisted.E ×
    ObeliskV6.Bridges.QuaternionClass.Twisted.E × ObeliskV6.Bridges.QuaternionClass.Twisted.E) :=
[(14, 14, 15), (14, 15, 12), (15, 12, 12)]
-/
#guard_msgs in
#print ObeliskV6.Bridges.WilsonLift.wB

/--
info: def ObeliskV6.Bridges.WilsonLift.zHB : List
  (ObeliskV6.Bridges.QuaternionClass.Twisted.E × ObeliskV6.Bridges.QuaternionClass.Twisted.E) :=
[(12, 12), (14, 14)]
-/
#guard_msgs in
#print ObeliskV6.Bridges.WilsonLift.zHB

/--
info: def ObeliskV6.Bridges.WilsonLift.zJB : List
  (ObeliskV6.Bridges.QuaternionClass.Twisted.E × ObeliskV6.Bridges.QuaternionClass.Twisted.E) :=
[(8, 15), (15, 8)]
-/
#guard_msgs in
#print ObeliskV6.Bridges.WilsonLift.zJB

/--
info: def ObeliskV6.Bridges.WilsonLift.QB : List
  (ObeliskV6.Bridges.QuaternionClass.Twisted.E × ObeliskV6.Bridges.QuaternionClass.Twisted.E) :=
[(14, 15), (14, 11), (15, 12), (11, 12)]
-/
#guard_msgs in
#print ObeliskV6.Bridges.WilsonLift.QB

/--
info: 'ObeliskV6.Bridges.WilsonLift.wB_faces' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.WilsonLift.wB_faces

/--
info: ObeliskV6.Bridges.WilsonLift.wB_faces :
  (ObeliskV6.Bridges.WilsonLift.faces2 ObeliskV6.Bridges.QuaternionClass.Twisted.emul ObeliskV6.Bridges.WilsonLift.wB ++
        ([] ++ [])).Perm
    (ObeliskV6.Bridges.WilsonLift.zHB ++ ObeliskV6.Bridges.WilsonLift.zJB ++
      (ObeliskV6.Bridges.WilsonLift.QB ++ ObeliskV6.Bridges.WilsonLift.QB))
-/
#guard_msgs in
#check ObeliskV6.Bridges.WilsonLift.wB_faces

/--
info: 'ObeliskV6.Bridges.WilsonLift.zHB_closed' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.WilsonLift.zHB_closed

/--
info: ObeliskV6.Bridges.WilsonLift.zHB_closed :
  (ObeliskV6.Bridges.WilsonLift.faces1 ObeliskV6.Bridges.QuaternionClass.Twisted.emul
        ObeliskV6.Bridges.WilsonLift.zHB).Perm
    ([12, 8, 14] ++ [12, 8, 14])
-/
#guard_msgs in
#check ObeliskV6.Bridges.WilsonLift.zHB_closed

/--
info: 'ObeliskV6.Bridges.WilsonLift.zJB_closed' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.WilsonLift.zJB_closed

/--
info: ObeliskV6.Bridges.WilsonLift.zJB_closed :
  (ObeliskV6.Bridges.WilsonLift.faces1 ObeliskV6.Bridges.QuaternionClass.Twisted.emul
        ObeliskV6.Bridges.WilsonLift.zJB).Perm
    ([15, 7, 8] ++ [15, 7, 8])
-/
#guard_msgs in
#check ObeliskV6.Bridges.WilsonLift.zJB_closed

/--
info: 'ObeliskV6.Bridges.WilsonLift.zHB_in' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.WilsonLift.zHB_in

/--
info: ObeliskV6.Bridges.WilsonLift.zHB_in
  (p : ObeliskV6.Bridges.QuaternionClass.Twisted.E × ObeliskV6.Bridges.QuaternionClass.Twisted.E) :
  p ∈ ObeliskV6.Bridges.WilsonLift.zHB →
    ObeliskV6.Bridges.WilsonLift.inH p.fst = true ∧ ObeliskV6.Bridges.WilsonLift.inH p.snd = true
-/
#guard_msgs in
#check ObeliskV6.Bridges.WilsonLift.zHB_in

/--
info: 'ObeliskV6.Bridges.WilsonLift.zJB_in' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.WilsonLift.zJB_in

/--
info: ObeliskV6.Bridges.WilsonLift.zJB_in
  (p : ObeliskV6.Bridges.QuaternionClass.Twisted.E × ObeliskV6.Bridges.QuaternionClass.Twisted.E) :
  p ∈ ObeliskV6.Bridges.WilsonLift.zJB →
    ObeliskV6.Bridges.WilsonLift.inJ p.fst = true ∧ ObeliskV6.Bridges.WilsonLift.inJ p.snd = true
-/
#guard_msgs in
#check ObeliskV6.Bridges.WilsonLift.zJB_in

/--
info: 'ObeliskV6.Bridges.WilsonLift.branch_obstruction' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.WilsonLift.branch_obstruction

/--
info: ObeliskV6.Bridges.WilsonLift.branch_obstruction :
  ¬ObeliskV6.Bridges.WilsonLift.InImage ObeliskV6.Bridges.WilsonLift.br
      fun (x x_1 : ObeliskV6.Bridges.QuaternionClass.Twisted.E) => 0
-/
#guard_msgs in
#check ObeliskV6.Bridges.WilsonLift.branch_obstruction

/--
info: 'ObeliskV6.Bridges.WilsonLift.branch_obstruction_both' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.WilsonLift.branch_obstruction_both

/--
info: ObeliskV6.Bridges.WilsonLift.branch_obstruction_both :
  ¬ObeliskV6.Bridges.WilsonLift.InImage ObeliskV6.Bridges.WilsonLift.br ObeliskV6.Bridges.WilsonLift.br
-/
#guard_msgs in
#check ObeliskV6.Bridges.WilsonLift.branch_obstruction_both

/--
info: def ObeliskV6.Bridges.WilsonLift.wJ : List
  (ObeliskV6.Bridges.QuaternionClass.Twisted.E ×
    ObeliskV6.Bridges.QuaternionClass.Twisted.E × ObeliskV6.Bridges.QuaternionClass.Twisted.E) :=
[(14, 13, 15), (14, 15, 2), (15, 12, 2), (15, 14, 15), (15, 15, 12)]
-/
#guard_msgs in
#print ObeliskV6.Bridges.WilsonLift.wJ

/--
info: def ObeliskV6.Bridges.WilsonLift.zHJ : List
  (ObeliskV6.Bridges.QuaternionClass.Twisted.E × ObeliskV6.Bridges.QuaternionClass.Twisted.E) :=
[(8, 12), (10, 8), (12, 2), (14, 10)]
-/
#guard_msgs in
#print ObeliskV6.Bridges.WilsonLift.zHJ

/--
info: def ObeliskV6.Bridges.WilsonLift.zJJ : List
  (ObeliskV6.Bridges.QuaternionClass.Twisted.E × ObeliskV6.Bridges.QuaternionClass.Twisted.E) :=
[(10, 8), (13, 15), (15, 2), (15, 15)]
-/
#guard_msgs in
#print ObeliskV6.Bridges.WilsonLift.zJJ

/--
info: def ObeliskV6.Bridges.WilsonLift.QJ' : List
  (ObeliskV6.Bridges.QuaternionClass.Twisted.E × ObeliskV6.Bridges.QuaternionClass.Twisted.E) :=
[(9, 15), (14, 13), (11, 2), (14, 15), (15, 14), (15, 12), (15, 11)]
-/
#guard_msgs in
#print ObeliskV6.Bridges.WilsonLift.QJ'

/--
info: 'ObeliskV6.Bridges.WilsonLift.wJ_faces' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.WilsonLift.wJ_faces

/--
info: ObeliskV6.Bridges.WilsonLift.wJ_faces :
  (ObeliskV6.Bridges.WilsonLift.faces2 ObeliskV6.Bridges.QuaternionClass.Twisted.emul ObeliskV6.Bridges.WilsonLift.wJ ++
        ([(10, 8)] ++ [(10, 8)])).Perm
    (ObeliskV6.Bridges.WilsonLift.zHJ ++ ObeliskV6.Bridges.WilsonLift.zJJ ++
      (ObeliskV6.Bridges.WilsonLift.QJ' ++ ObeliskV6.Bridges.WilsonLift.QJ'))
-/
#guard_msgs in
#check ObeliskV6.Bridges.WilsonLift.wJ_faces

/--
info: 'ObeliskV6.Bridges.WilsonLift.zHJ_closed' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.WilsonLift.zHJ_closed

/--
info: ObeliskV6.Bridges.WilsonLift.zHJ_closed :
  (ObeliskV6.Bridges.WilsonLift.faces1 ObeliskV6.Bridges.QuaternionClass.Twisted.emul
        ObeliskV6.Bridges.WilsonLift.zHJ).Perm
    ([12, 4, 8, 2, 10, 14] ++ [12, 4, 8, 2, 10, 14])
-/
#guard_msgs in
#check ObeliskV6.Bridges.WilsonLift.zHJ_closed

/--
info: 'ObeliskV6.Bridges.WilsonLift.zJJ_closed' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.WilsonLift.zJJ_closed

/--
info: ObeliskV6.Bridges.WilsonLift.zJJ_closed :
  (ObeliskV6.Bridges.WilsonLift.faces1 ObeliskV6.Bridges.QuaternionClass.Twisted.emul
        ObeliskV6.Bridges.WilsonLift.zJJ).Perm
    ([8, 2, 10, 15, 15, 13] ++ [8, 2, 10, 15, 15, 13])
-/
#guard_msgs in
#check ObeliskV6.Bridges.WilsonLift.zJJ_closed

/--
info: 'ObeliskV6.Bridges.WilsonLift.zHJ_in' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.WilsonLift.zHJ_in

/--
info: ObeliskV6.Bridges.WilsonLift.zHJ_in
  (p : ObeliskV6.Bridges.QuaternionClass.Twisted.E × ObeliskV6.Bridges.QuaternionClass.Twisted.E) :
  p ∈ ObeliskV6.Bridges.WilsonLift.zHJ →
    ObeliskV6.Bridges.WilsonLift.inH p.fst = true ∧ ObeliskV6.Bridges.WilsonLift.inH p.snd = true
-/
#guard_msgs in
#check ObeliskV6.Bridges.WilsonLift.zHJ_in

/--
info: 'ObeliskV6.Bridges.WilsonLift.zJJ_in' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.WilsonLift.zJJ_in

/--
info: ObeliskV6.Bridges.WilsonLift.zJJ_in
  (p : ObeliskV6.Bridges.QuaternionClass.Twisted.E × ObeliskV6.Bridges.QuaternionClass.Twisted.E) :
  p ∈ ObeliskV6.Bridges.WilsonLift.zJJ →
    ObeliskV6.Bridges.WilsonLift.inJ p.fst = true ∧ ObeliskV6.Bridges.WilsonLift.inJ p.snd = true
-/
#guard_msgs in
#check ObeliskV6.Bridges.WilsonLift.zJJ_in

/--
info: 'ObeliskV6.Bridges.WilsonLift.branch_obstruction_J' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.WilsonLift.branch_obstruction_J

/--
info: ObeliskV6.Bridges.WilsonLift.branch_obstruction_J :
  ¬ObeliskV6.Bridges.WilsonLift.InImage (fun (x x_1 : ObeliskV6.Bridges.QuaternionClass.Twisted.E) => 0)
      ObeliskV6.Bridges.WilsonLift.br
-/
#guard_msgs in
#check ObeliskV6.Bridges.WilsonLift.branch_obstruction_J
