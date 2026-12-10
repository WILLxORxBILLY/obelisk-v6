import Obelisk.Readings.Pairing.PairingSpectator

/-! # Guard entries for `Obelisk.Readings.Pairing.PairingSpectator`. See `Guardrails.lean` for the rules. -/

set_option pp.funBinderTypes true
set_option pp.coercions.types true

/-! ## `Obelisk/Readings/Pairing/PairingSpectator.lean` -/

/--
info: 'ObeliskPairing.PairingSpectator.Spectator.spectator' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ObeliskPairing.PairingSpectator.Spectator.spectator

/--
info: ObeliskPairing.PairingSpectator.Spectator.spectator {S U O : Type} (σ : Obelisk.Ceiling.Sys S U O) (V : S → S)
  (hstep : ∀ (x : S), V (σ.step x) = σ.step (V x)) (hinj : ∀ (u : U), V (σ.inj u) = σ.inj u)
  (hadd : ∀ (x y : S), V (σ.add x y) = σ.add (V x) (V y)) (hread : ∀ (x : S), σ.read (V x) = σ.read x) (us : List U)
  (x : S) : σ.read (σ.run (V x) us) = σ.read (σ.run x us)
-/
#guard_msgs in
#check ObeliskPairing.PairingSpectator.Spectator.spectator

/--
info: @[reducible] def ObeliskPairing.PairingSpectator.Spectator.L : Type :=
Fin 16
-/
#guard_msgs in
#print ObeliskPairing.PairingSpectator.Spectator.L

/--
info: @[reducible] def ObeliskPairing.PairingSpectator.Spectator.State : Type :=
ObeliskPairing.PairingSpectator.Spectator.L → ObeliskPairing.PairingSpectator.Spectator.L → Int
-/
#guard_msgs in
#print ObeliskPairing.PairingSpectator.Spectator.State

/--
info: @[reducible] def ObeliskPairing.PairingSpectator.Spectator.Term : Type :=
Int × ObeliskPairing.PairingSpectator.Spectator.L × ObeliskPairing.PairingSpectator.Spectator.L
-/
#guard_msgs in
#print ObeliskPairing.PairingSpectator.Spectator.Term

/--
info: def ObeliskPairing.PairingSpectator.Spectator.dot : ObeliskPairing.PairingSpectator.Spectator.L →
  ObeliskPairing.PairingSpectator.Spectator.L → Bool :=
fun (a b : ObeliskPairing.PairingSpectator.Spectator.L) =>
  have c := (↑a : Nat) &&& (↑b : Nat);
  c.testBit 0 ^^ c.testBit 1 ^^ c.testBit 2 ^^ c.testBit 3
-/
#guard_msgs in
#print ObeliskPairing.PairingSpectator.Spectator.dot

/--
info: def ObeliskPairing.PairingSpectator.Spectator.sgn : Bool → Int :=
fun (b : Bool) => if b = true then -1 else 1
-/
#guard_msgs in
#print ObeliskPairing.PairingSpectator.Spectator.sgn

/--
info: def ObeliskPairing.PairingSpectator.Spectator.kap : ObeliskPairing.PairingSpectator.Spectator.L →
  ObeliskPairing.PairingSpectator.Spectator.L →
    ObeliskPairing.PairingSpectator.Spectator.L → ObeliskPairing.PairingSpectator.Spectator.L → Int :=
fun (a b c d : ObeliskPairing.PairingSpectator.Spectator.L) =>
  ObeliskPairing.PairingSpectator.Spectator.sgn (ObeliskPairing.PairingSpectator.Spectator.dot b c) -
    ObeliskPairing.PairingSpectator.Spectator.sgn (ObeliskPairing.PairingSpectator.Spectator.dot d a)
-/
#guard_msgs in
#print ObeliskPairing.PairingSpectator.Spectator.kap

/--
info: def ObeliskPairing.PairingSpectator.Spectator.step : List ObeliskPairing.PairingSpectator.Spectator.Term →
  ObeliskPairing.PairingSpectator.Spectator.State → ObeliskPairing.PairingSpectator.Spectator.State :=
fun (H : List ObeliskPairing.PairingSpectator.Spectator.Term) (ρ : ObeliskPairing.PairingSpectator.Spectator.State)
    (x z : ObeliskPairing.PairingSpectator.Spectator.L) =>
  (List.map
      (fun (t : ObeliskPairing.PairingSpectator.Spectator.Term) =>
        t.fst * ObeliskPairing.PairingSpectator.Spectator.kap t.snd.fst t.snd.snd (t.snd.fst ^^^ x) (t.snd.snd ^^^ z) *
          ρ (t.snd.fst ^^^ x) (t.snd.snd ^^^ z))
      H).sum
-/
#guard_msgs in
#print ObeliskPairing.PairingSpectator.Spectator.step

/--
info: def ObeliskPairing.PairingSpectator.Spectator.read : List ObeliskPairing.PairingSpectator.Spectator.Term →
  ObeliskPairing.PairingSpectator.Spectator.State → Int :=
fun (O : List ObeliskPairing.PairingSpectator.Spectator.Term) (ρ : ObeliskPairing.PairingSpectator.Spectator.State) =>
  (List.map
      (fun (t : ObeliskPairing.PairingSpectator.Spectator.Term) =>
        t.fst *
            ObeliskPairing.PairingSpectator.Spectator.sgn
              (ObeliskPairing.PairingSpectator.Spectator.dot t.snd.snd t.snd.fst) *
          ρ t.snd.fst t.snd.snd)
      O).sum
-/
#guard_msgs in
#print ObeliskPairing.PairingSpectator.Spectator.read

/--
info: def ObeliskPairing.PairingSpectator.Spectator.sys : List ObeliskPairing.PairingSpectator.Spectator.Term →
  List ObeliskPairing.PairingSpectator.Spectator.Term →
    ObeliskPairing.PairingSpectator.Spectator.State →
      Obelisk.Ceiling.Sys ObeliskPairing.PairingSpectator.Spectator.State Int Int :=
fun (H O : List ObeliskPairing.PairingSpectator.Spectator.Term) (D : ObeliskPairing.PairingSpectator.Spectator.State) =>
  { step := ObeliskPairing.PairingSpectator.Spectator.step H,
    inj := fun (u : Int) (x z : ObeliskPairing.PairingSpectator.Spectator.L) => u * D x z,
    add :=
      fun (f g : ObeliskPairing.PairingSpectator.Spectator.State) (x z : ObeliskPairing.PairingSpectator.Spectator.L) =>
      f x z + g x z,
    read := ObeliskPairing.PairingSpectator.Spectator.read O }
-/
#guard_msgs in
#print ObeliskPairing.PairingSpectator.Spectator.sys

/--
info: def ObeliskPairing.PairingSpectator.Spectator.relabel : (ObeliskPairing.PairingSpectator.Spectator.L →
    ObeliskPairing.PairingSpectator.Spectator.L) →
  ObeliskPairing.PairingSpectator.Spectator.State → ObeliskPairing.PairingSpectator.Spectator.State :=
fun (p : ObeliskPairing.PairingSpectator.Spectator.L → ObeliskPairing.PairingSpectator.Spectator.L)
    (ρ : ObeliskPairing.PairingSpectator.Spectator.State) (x z : ObeliskPairing.PairingSpectator.Spectator.L) =>
  ρ (p x) (p z)
-/
#guard_msgs in
#print ObeliskPairing.PairingSpectator.Spectator.relabel

/--
info: def ObeliskPairing.PairingSpectator.Spectator.tmap : (ObeliskPairing.PairingSpectator.Spectator.L →
    ObeliskPairing.PairingSpectator.Spectator.L) →
  ObeliskPairing.PairingSpectator.Spectator.Term → ObeliskPairing.PairingSpectator.Spectator.Term :=
fun (p : ObeliskPairing.PairingSpectator.Spectator.L → ObeliskPairing.PairingSpectator.Spectator.L)
    (t : ObeliskPairing.PairingSpectator.Spectator.Term) =>
  (t.fst, p t.snd.fst, p t.snd.snd)
-/
#guard_msgs in
#print ObeliskPairing.PairingSpectator.Spectator.tmap

/--
info: 'ObeliskPairing.PairingSpectator.Spectator.perm_sum' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskPairing.PairingSpectator.Spectator.perm_sum

/--
info: ObeliskPairing.PairingSpectator.Spectator.perm_sum {l1 l2 : List Int} (h : l1.Perm l2) : l1.sum = l2.sum
-/
#guard_msgs in
#check ObeliskPairing.PairingSpectator.Spectator.perm_sum

/--
info: 'ObeliskPairing.PairingSpectator.Spectator.step_relabel' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskPairing.PairingSpectator.Spectator.step_relabel

/--
info: ObeliskPairing.PairingSpectator.Spectator.step_relabel
  (p : ObeliskPairing.PairingSpectator.Spectator.L → ObeliskPairing.PairingSpectator.Spectator.L)
  (hinv : ∀ (a : ObeliskPairing.PairingSpectator.Spectator.L), p (p a) = a)
  (hxor : ∀ (a b : ObeliskPairing.PairingSpectator.Spectator.L), p (a ^^^ b) = p a ^^^ p b)
  (hdot :
    ∀ (a b : ObeliskPairing.PairingSpectator.Spectator.L),
      ObeliskPairing.PairingSpectator.Spectator.dot (p a) (p b) = ObeliskPairing.PairingSpectator.Spectator.dot a b)
  (H : List ObeliskPairing.PairingSpectator.Spectator.Term)
  (hH : (List.map (ObeliskPairing.PairingSpectator.Spectator.tmap p) H).Perm H)
  (ρ : ObeliskPairing.PairingSpectator.Spectator.State) :
  ObeliskPairing.PairingSpectator.Spectator.relabel p (ObeliskPairing.PairingSpectator.Spectator.step H ρ) =
    ObeliskPairing.PairingSpectator.Spectator.step H (ObeliskPairing.PairingSpectator.Spectator.relabel p ρ)
-/
#guard_msgs in
#check ObeliskPairing.PairingSpectator.Spectator.step_relabel

/--
info: 'ObeliskPairing.PairingSpectator.Spectator.read_relabel' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskPairing.PairingSpectator.Spectator.read_relabel

/--
info: ObeliskPairing.PairingSpectator.Spectator.read_relabel
  (p : ObeliskPairing.PairingSpectator.Spectator.L → ObeliskPairing.PairingSpectator.Spectator.L)
  (hinv : ∀ (a : ObeliskPairing.PairingSpectator.Spectator.L), p (p a) = a)
  (hxor : ∀ (a b : ObeliskPairing.PairingSpectator.Spectator.L), p (a ^^^ b) = p a ^^^ p b)
  (hdot :
    ∀ (a b : ObeliskPairing.PairingSpectator.Spectator.L),
      ObeliskPairing.PairingSpectator.Spectator.dot (p a) (p b) = ObeliskPairing.PairingSpectator.Spectator.dot a b)
  (O : List ObeliskPairing.PairingSpectator.Spectator.Term)
  (hO : (List.map (ObeliskPairing.PairingSpectator.Spectator.tmap p) O).Perm O)
  (ρ : ObeliskPairing.PairingSpectator.Spectator.State) :
  ObeliskPairing.PairingSpectator.Spectator.read O (ObeliskPairing.PairingSpectator.Spectator.relabel p ρ) =
    ObeliskPairing.PairingSpectator.Spectator.read O ρ
-/
#guard_msgs in
#check ObeliskPairing.PairingSpectator.Spectator.read_relabel

/--
info: 'ObeliskPairing.PairingSpectator.Spectator.relabel_spectator' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskPairing.PairingSpectator.Spectator.relabel_spectator

/--
info: ObeliskPairing.PairingSpectator.Spectator.relabel_spectator
  (p : ObeliskPairing.PairingSpectator.Spectator.L → ObeliskPairing.PairingSpectator.Spectator.L)
  (hinv : ∀ (a : ObeliskPairing.PairingSpectator.Spectator.L), p (p a) = a)
  (hxor : ∀ (a b : ObeliskPairing.PairingSpectator.Spectator.L), p (a ^^^ b) = p a ^^^ p b)
  (hdot :
    ∀ (a b : ObeliskPairing.PairingSpectator.Spectator.L),
      ObeliskPairing.PairingSpectator.Spectator.dot (p a) (p b) = ObeliskPairing.PairingSpectator.Spectator.dot a b)
  (H O : List ObeliskPairing.PairingSpectator.Spectator.Term) (D : ObeliskPairing.PairingSpectator.Spectator.State)
  (hH : (List.map (ObeliskPairing.PairingSpectator.Spectator.tmap p) H).Perm H)
  (hO : (List.map (ObeliskPairing.PairingSpectator.Spectator.tmap p) O).Perm O)
  (hD : ∀ (x z : ObeliskPairing.PairingSpectator.Spectator.L), D (p x) (p z) = D x z) (us : List Int)
  (ρ : ObeliskPairing.PairingSpectator.Spectator.State) :
  ObeliskPairing.PairingSpectator.Spectator.read O
      ((ObeliskPairing.PairingSpectator.Spectator.sys H O D).run (ObeliskPairing.PairingSpectator.Spectator.relabel p ρ)
        us) =
    ObeliskPairing.PairingSpectator.Spectator.read O ((ObeliskPairing.PairingSpectator.Spectator.sys H O D).run ρ us)
-/
#guard_msgs in
#check ObeliskPairing.PairingSpectator.Spectator.relabel_spectator

/--
info: def ObeliskPairing.PairingSpectator.Spectator.pi12 : ObeliskPairing.PairingSpectator.Spectator.L →
  ObeliskPairing.PairingSpectator.Spectator.L :=
fun (a : ObeliskPairing.PairingSpectator.Spectator.L) =>
  if (↑a : Nat).testBit 1 = (↑a : Nat).testBit 2 then a else a ^^^ 6
-/
#guard_msgs in
#print ObeliskPairing.PairingSpectator.Spectator.pi12

/--
info: 'ObeliskPairing.PairingSpectator.Spectator.pi12_inv' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ObeliskPairing.PairingSpectator.Spectator.pi12_inv

/--
info: ObeliskPairing.PairingSpectator.Spectator.pi12_inv (a : ObeliskPairing.PairingSpectator.Spectator.L) :
  ObeliskPairing.PairingSpectator.Spectator.pi12 (ObeliskPairing.PairingSpectator.Spectator.pi12 a) = a
-/
#guard_msgs in
#check ObeliskPairing.PairingSpectator.Spectator.pi12_inv

/--
info: 'ObeliskPairing.PairingSpectator.Spectator.pi12_xor' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ObeliskPairing.PairingSpectator.Spectator.pi12_xor

/--
info: ObeliskPairing.PairingSpectator.Spectator.pi12_xor (a b : ObeliskPairing.PairingSpectator.Spectator.L) :
  ObeliskPairing.PairingSpectator.Spectator.pi12 (a ^^^ b) =
    ObeliskPairing.PairingSpectator.Spectator.pi12 a ^^^ ObeliskPairing.PairingSpectator.Spectator.pi12 b
-/
#guard_msgs in
#check ObeliskPairing.PairingSpectator.Spectator.pi12_xor

/--
info: 'ObeliskPairing.PairingSpectator.Spectator.pi12_dot' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ObeliskPairing.PairingSpectator.Spectator.pi12_dot

/--
info: ObeliskPairing.PairingSpectator.Spectator.pi12_dot (a b : ObeliskPairing.PairingSpectator.Spectator.L) :
  ObeliskPairing.PairingSpectator.Spectator.dot (ObeliskPairing.PairingSpectator.Spectator.pi12 a)
      (ObeliskPairing.PairingSpectator.Spectator.pi12 b) =
    ObeliskPairing.PairingSpectator.Spectator.dot a b
-/
#guard_msgs in
#check ObeliskPairing.PairingSpectator.Spectator.pi12_dot

/--
info: def ObeliskPairing.PairingSpectator.Spectator.ofList : List ObeliskPairing.PairingSpectator.Spectator.Term →
  ObeliskPairing.PairingSpectator.Spectator.State :=
fun (T : List ObeliskPairing.PairingSpectator.Spectator.Term) (x z : ObeliskPairing.PairingSpectator.Spectator.L) =>
  (List.map
      (fun (t : ObeliskPairing.PairingSpectator.Spectator.Term) => if t.snd.fst = x ∧ t.snd.snd = z then t.fst else 0)
      T).sum
-/
#guard_msgs in
#print ObeliskPairing.PairingSpectator.Spectator.ofList

/--
info: def ObeliskPairing.PairingSpectator.Spectator.LA : List ObeliskPairing.PairingSpectator.Spectator.Term :=
[(1, 0, 0), (-1, 0, 3), (-1, 0, 12), (1, 0, 15), (-1, 3, 0), (1, 3, 3), (1, 3, 12), (-1, 3, 15), (-1, 12, 0),
  (1, 12, 3), (1, 12, 12), (-1, 12, 15), (1, 15, 0), (-1, 15, 3), (-1, 15, 12), (1, 15, 15)]
-/
#guard_msgs in
#print ObeliskPairing.PairingSpectator.Spectator.LA

/--
info: def ObeliskPairing.PairingSpectator.Spectator.LB : List ObeliskPairing.PairingSpectator.Spectator.Term :=
[(1, 0, 0), (-1, 0, 5), (-1, 0, 10), (1, 0, 15), (-1, 5, 0), (1, 5, 5), (1, 5, 10), (-1, 5, 15), (-1, 10, 0),
  (1, 10, 5), (1, 10, 10), (-1, 10, 15), (1, 15, 0), (-1, 15, 5), (-1, 15, 10), (1, 15, 15)]
-/
#guard_msgs in
#print ObeliskPairing.PairingSpectator.Spectator.LB

/--
info: def ObeliskPairing.PairingSpectator.Spectator.LC : List ObeliskPairing.PairingSpectator.Spectator.Term :=
[(1, 0, 0), (-1, 0, 6), (-1, 0, 9), (1, 0, 15), (-1, 6, 0), (1, 6, 6), (1, 6, 9), (-1, 6, 15), (-1, 9, 0), (1, 9, 6),
  (1, 9, 9), (-1, 9, 15), (1, 15, 0), (-1, 15, 6), (-1, 15, 9), (1, 15, 15)]
-/
#guard_msgs in
#print ObeliskPairing.PairingSpectator.Spectator.LC

/--
info: def ObeliskPairing.PairingSpectator.Spectator.rA : ObeliskPairing.PairingSpectator.Spectator.State :=
ObeliskPairing.PairingSpectator.Spectator.ofList ObeliskPairing.PairingSpectator.Spectator.LA
-/
#guard_msgs in
#print ObeliskPairing.PairingSpectator.Spectator.rA

/--
info: def ObeliskPairing.PairingSpectator.Spectator.rB : ObeliskPairing.PairingSpectator.Spectator.State :=
ObeliskPairing.PairingSpectator.Spectator.ofList ObeliskPairing.PairingSpectator.Spectator.LB
-/
#guard_msgs in
#print ObeliskPairing.PairingSpectator.Spectator.rB

/--
info: def ObeliskPairing.PairingSpectator.Spectator.rC : ObeliskPairing.PairingSpectator.Spectator.State :=
ObeliskPairing.PairingSpectator.Spectator.ofList ObeliskPairing.PairingSpectator.Spectator.LC
-/
#guard_msgs in
#print ObeliskPairing.PairingSpectator.Spectator.rC

/--
info: 'ObeliskPairing.PairingSpectator.Spectator.relabel_A' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskPairing.PairingSpectator.Spectator.relabel_A

/--
info: ObeliskPairing.PairingSpectator.Spectator.relabel_A :
  ObeliskPairing.PairingSpectator.Spectator.relabel ObeliskPairing.PairingSpectator.Spectator.pi12
      ObeliskPairing.PairingSpectator.Spectator.rA =
    ObeliskPairing.PairingSpectator.Spectator.rB
-/
#guard_msgs in
#check ObeliskPairing.PairingSpectator.Spectator.relabel_A

/--
info: def ObeliskPairing.PairingSpectator.Spectator.swap2 : ObeliskPairing.PairingSpectator.Spectator.L →
  List ObeliskPairing.PairingSpectator.Spectator.Term :=
fun (m : ObeliskPairing.PairingSpectator.Spectator.L) => [(1, 0, 0), (1, m, 0), (-1, m, m), (1, 0, m)]
-/
#guard_msgs in
#print ObeliskPairing.PairingSpectator.Spectator.swap2

/--
info: def ObeliskPairing.PairingSpectator.Spectator.Zq : ObeliskPairing.PairingSpectator.Spectator.L →
  List ObeliskPairing.PairingSpectator.Spectator.Term :=
fun (m : ObeliskPairing.PairingSpectator.Spectator.L) => [(1, 0, m)]
-/
#guard_msgs in
#print ObeliskPairing.PairingSpectator.Spectator.Zq

/--
info: def ObeliskPairing.PairingSpectator.Spectator.portZ0 : List ObeliskPairing.PairingSpectator.Spectator.Term :=
ObeliskPairing.PairingSpectator.Spectator.Zq 1
-/
#guard_msgs in
#print ObeliskPairing.PairingSpectator.Spectator.portZ0

/--
info: def ObeliskPairing.PairingSpectator.Spectator.portX0 : List ObeliskPairing.PairingSpectator.Spectator.Term :=
[(1, 1, 0)]
-/
#guard_msgs in
#print ObeliskPairing.PairingSpectator.Spectator.portX0

/--
info: def ObeliskPairing.PairingSpectator.Spectator.portZ0Z1 : List ObeliskPairing.PairingSpectator.Spectator.Term :=
ObeliskPairing.PairingSpectator.Spectator.Zq 3
-/
#guard_msgs in
#print ObeliskPairing.PairingSpectator.Spectator.portZ0Z1

/--
info: def ObeliskPairing.PairingSpectator.Spectator.Hsym : List ObeliskPairing.PairingSpectator.Spectator.Term :=
ObeliskPairing.PairingSpectator.Spectator.swap2 3 ++ ObeliskPairing.PairingSpectator.Spectator.swap2 5 ++
    ObeliskPairing.PairingSpectator.Spectator.Zq 2 ++
  ObeliskPairing.PairingSpectator.Spectator.Zq 4
-/
#guard_msgs in
#print ObeliskPairing.PairingSpectator.Spectator.Hsym

/--
info: def ObeliskPairing.PairingSpectator.Spectator.Hpure : List ObeliskPairing.PairingSpectator.Spectator.Term :=
ObeliskPairing.PairingSpectator.Spectator.swap2 6
-/
#guard_msgs in
#print ObeliskPairing.PairingSpectator.Spectator.Hpure

/--
info: def ObeliskPairing.PairingSpectator.Spectator.Hdep : List ObeliskPairing.PairingSpectator.Spectator.Term :=
ObeliskPairing.PairingSpectator.Spectator.swap2 3 ++ ObeliskPairing.PairingSpectator.Spectator.Zq 2
-/
#guard_msgs in
#print ObeliskPairing.PairingSpectator.Spectator.Hdep

/--
info: def ObeliskPairing.PairingSpectator.Spectator.Hxx : List ObeliskPairing.PairingSpectator.Spectator.Term :=
[(1, 3, 0)] ++ ObeliskPairing.PairingSpectator.Spectator.Zq 2
-/
#guard_msgs in
#print ObeliskPairing.PairingSpectator.Spectator.Hxx

/--
info: def ObeliskPairing.PairingSpectator.Spectator.Hsep : List ObeliskPairing.PairingSpectator.Spectator.Term :=
[(1, 9, 0)] ++ ObeliskPairing.PairingSpectator.Spectator.Zq 8 ++ ObeliskPairing.PairingSpectator.Spectator.swap2 6 ++
  ObeliskPairing.PairingSpectator.Spectator.Zq 2
-/
#guard_msgs in
#print ObeliskPairing.PairingSpectator.Spectator.Hsep

/--
info: def ObeliskPairing.PairingSpectator.Spectator.driveZ0 : ObeliskPairing.PairingSpectator.Spectator.State :=
ObeliskPairing.PairingSpectator.Spectator.ofList ObeliskPairing.PairingSpectator.Spectator.portZ0
-/
#guard_msgs in
#print ObeliskPairing.PairingSpectator.Spectator.driveZ0

/--
info: 'ObeliskPairing.PairingSpectator.Spectator.Hsym_sym' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskPairing.PairingSpectator.Spectator.Hsym_sym

/--
info: ObeliskPairing.PairingSpectator.Spectator.Hsym_sym :
  (List.map (ObeliskPairing.PairingSpectator.Spectator.tmap ObeliskPairing.PairingSpectator.Spectator.pi12)
        ObeliskPairing.PairingSpectator.Spectator.Hsym).Perm
    ObeliskPairing.PairingSpectator.Spectator.Hsym
-/
#guard_msgs in
#check ObeliskPairing.PairingSpectator.Spectator.Hsym_sym

/--
info: 'ObeliskPairing.PairingSpectator.Spectator.Hpure_sym' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskPairing.PairingSpectator.Spectator.Hpure_sym

/--
info: ObeliskPairing.PairingSpectator.Spectator.Hpure_sym :
  (List.map (ObeliskPairing.PairingSpectator.Spectator.tmap ObeliskPairing.PairingSpectator.Spectator.pi12)
        ObeliskPairing.PairingSpectator.Spectator.Hpure).Perm
    ObeliskPairing.PairingSpectator.Spectator.Hpure
-/
#guard_msgs in
#check ObeliskPairing.PairingSpectator.Spectator.Hpure_sym

/--
info: 'ObeliskPairing.PairingSpectator.Spectator.portZ0_sym' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskPairing.PairingSpectator.Spectator.portZ0_sym

/--
info: ObeliskPairing.PairingSpectator.Spectator.portZ0_sym :
  (List.map (ObeliskPairing.PairingSpectator.Spectator.tmap ObeliskPairing.PairingSpectator.Spectator.pi12)
        ObeliskPairing.PairingSpectator.Spectator.portZ0).Perm
    ObeliskPairing.PairingSpectator.Spectator.portZ0
-/
#guard_msgs in
#check ObeliskPairing.PairingSpectator.Spectator.portZ0_sym

/--
info: 'ObeliskPairing.PairingSpectator.Spectator.driveZ0_sym' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ObeliskPairing.PairingSpectator.Spectator.driveZ0_sym

/--
info: ObeliskPairing.PairingSpectator.Spectator.driveZ0_sym (x z : ObeliskPairing.PairingSpectator.Spectator.L) :
  ObeliskPairing.PairingSpectator.Spectator.driveZ0 (ObeliskPairing.PairingSpectator.Spectator.pi12 x)
      (ObeliskPairing.PairingSpectator.Spectator.pi12 z) =
    ObeliskPairing.PairingSpectator.Spectator.driveZ0 x z
-/
#guard_msgs in
#check ObeliskPairing.PairingSpectator.Spectator.driveZ0_sym

/--
info: 'ObeliskPairing.PairingSpectator.Spectator.Hsym_blind_AB' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskPairing.PairingSpectator.Spectator.Hsym_blind_AB

/--
info: ObeliskPairing.PairingSpectator.Spectator.Hsym_blind_AB (us : List Int) :
  ObeliskPairing.PairingSpectator.Spectator.read ObeliskPairing.PairingSpectator.Spectator.portZ0
      ((ObeliskPairing.PairingSpectator.Spectator.sys ObeliskPairing.PairingSpectator.Spectator.Hsym
            ObeliskPairing.PairingSpectator.Spectator.portZ0 ObeliskPairing.PairingSpectator.Spectator.driveZ0).run
        ObeliskPairing.PairingSpectator.Spectator.rB us) =
    ObeliskPairing.PairingSpectator.Spectator.read ObeliskPairing.PairingSpectator.Spectator.portZ0
      ((ObeliskPairing.PairingSpectator.Spectator.sys ObeliskPairing.PairingSpectator.Spectator.Hsym
            ObeliskPairing.PairingSpectator.Spectator.portZ0 ObeliskPairing.PairingSpectator.Spectator.driveZ0).run
        ObeliskPairing.PairingSpectator.Spectator.rA us)
-/
#guard_msgs in
#check ObeliskPairing.PairingSpectator.Spectator.Hsym_blind_AB

/--
info: 'ObeliskPairing.PairingSpectator.Spectator.Hpure_blind_AB' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskPairing.PairingSpectator.Spectator.Hpure_blind_AB

/--
info: ObeliskPairing.PairingSpectator.Spectator.Hpure_blind_AB (us : List Int) :
  ObeliskPairing.PairingSpectator.Spectator.read ObeliskPairing.PairingSpectator.Spectator.portZ0
      ((ObeliskPairing.PairingSpectator.Spectator.sys ObeliskPairing.PairingSpectator.Spectator.Hpure
            ObeliskPairing.PairingSpectator.Spectator.portZ0 ObeliskPairing.PairingSpectator.Spectator.driveZ0).run
        ObeliskPairing.PairingSpectator.Spectator.rB us) =
    ObeliskPairing.PairingSpectator.Spectator.read ObeliskPairing.PairingSpectator.Spectator.portZ0
      ((ObeliskPairing.PairingSpectator.Spectator.sys ObeliskPairing.PairingSpectator.Spectator.Hpure
            ObeliskPairing.PairingSpectator.Spectator.portZ0 ObeliskPairing.PairingSpectator.Spectator.driveZ0).run
        ObeliskPairing.PairingSpectator.Spectator.rA us)
-/
#guard_msgs in
#check ObeliskPairing.PairingSpectator.Spectator.Hpure_blind_AB

/--
info: def ObeliskPairing.PairingSpectator.Spectator.zeroD : ObeliskPairing.PairingSpectator.Spectator.State :=
fun (x x_1 : ObeliskPairing.PairingSpectator.Spectator.L) => 0
-/
#guard_msgs in
#print ObeliskPairing.PairingSpectator.Spectator.zeroD

/--
info: def ObeliskPairing.PairingSpectator.Spectator.tr : List ObeliskPairing.PairingSpectator.Spectator.Term →
  List ObeliskPairing.PairingSpectator.Spectator.Term → ObeliskPairing.PairingSpectator.Spectator.State → Nat → Int :=
fun (H O : List ObeliskPairing.PairingSpectator.Spectator.Term) (ρ : ObeliskPairing.PairingSpectator.Spectator.State)
    (k : Nat) =>
  ObeliskPairing.PairingSpectator.Spectator.read O
    ((ObeliskPairing.PairingSpectator.Spectator.sys H O ObeliskPairing.PairingSpectator.Spectator.zeroD).run ρ
      (List.replicate k 0))
-/
#guard_msgs in
#print ObeliskPairing.PairingSpectator.Spectator.tr

/--
info: 'ObeliskPairing.PairingSpectator.Spectator.one_endpoint_blind_0' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ObeliskPairing.PairingSpectator.Spectator.one_endpoint_blind_0

/--
info: ObeliskPairing.PairingSpectator.Spectator.one_endpoint_blind_0 :
  ObeliskPairing.PairingSpectator.Spectator.tr [] ObeliskPairing.PairingSpectator.Spectator.portZ0
        ObeliskPairing.PairingSpectator.Spectator.rA 0 =
      0 ∧
    ObeliskPairing.PairingSpectator.Spectator.tr [] ObeliskPairing.PairingSpectator.Spectator.portZ0
          ObeliskPairing.PairingSpectator.Spectator.rB 0 =
        0 ∧
      ObeliskPairing.PairingSpectator.Spectator.tr [] ObeliskPairing.PairingSpectator.Spectator.portZ0
            ObeliskPairing.PairingSpectator.Spectator.rC 0 =
          0 ∧
        ObeliskPairing.PairingSpectator.Spectator.tr [] ObeliskPairing.PairingSpectator.Spectator.portX0
              ObeliskPairing.PairingSpectator.Spectator.rA 0 =
            0 ∧
          ObeliskPairing.PairingSpectator.Spectator.tr [] ObeliskPairing.PairingSpectator.Spectator.portX0
                ObeliskPairing.PairingSpectator.Spectator.rB 0 =
              0 ∧
            ObeliskPairing.PairingSpectator.Spectator.tr [] ObeliskPairing.PairingSpectator.Spectator.portX0
                ObeliskPairing.PairingSpectator.Spectator.rC 0 =
              0
-/
#guard_msgs in
#check ObeliskPairing.PairingSpectator.Spectator.one_endpoint_blind_0

/--
info: 'ObeliskPairing.PairingSpectator.Spectator.two_endpoint_sees' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ObeliskPairing.PairingSpectator.Spectator.two_endpoint_sees

/--
info: ObeliskPairing.PairingSpectator.Spectator.two_endpoint_sees :
  ObeliskPairing.PairingSpectator.Spectator.tr [] ObeliskPairing.PairingSpectator.Spectator.portZ0Z1
        ObeliskPairing.PairingSpectator.Spectator.rA 0 =
      -1 ∧
    ObeliskPairing.PairingSpectator.Spectator.tr [] ObeliskPairing.PairingSpectator.Spectator.portZ0Z1
        ObeliskPairing.PairingSpectator.Spectator.rB 0 =
      0
-/
#guard_msgs in
#check ObeliskPairing.PairingSpectator.Spectator.two_endpoint_sees

/--
info: 'ObeliskPairing.PairingSpectator.Spectator.Hdep_sees' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ObeliskPairing.PairingSpectator.Spectator.Hdep_sees

/--
info: ObeliskPairing.PairingSpectator.Spectator.Hdep_sees :
  ObeliskPairing.PairingSpectator.Spectator.tr ObeliskPairing.PairingSpectator.Spectator.Hdep
        ObeliskPairing.PairingSpectator.Spectator.portZ0 ObeliskPairing.PairingSpectator.Spectator.rA 2 =
      -8 ∧
    ObeliskPairing.PairingSpectator.Spectator.tr ObeliskPairing.PairingSpectator.Spectator.Hdep
        ObeliskPairing.PairingSpectator.Spectator.portZ0 ObeliskPairing.PairingSpectator.Spectator.rB 2 =
      0
-/
#guard_msgs in
#check ObeliskPairing.PairingSpectator.Spectator.Hdep_sees

/--
info: 'ObeliskPairing.PairingSpectator.Spectator.Hxx_sees' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ObeliskPairing.PairingSpectator.Spectator.Hxx_sees

/--
info: ObeliskPairing.PairingSpectator.Spectator.Hxx_sees :
  ObeliskPairing.PairingSpectator.Spectator.tr ObeliskPairing.PairingSpectator.Spectator.Hxx
        ObeliskPairing.PairingSpectator.Spectator.portZ0 ObeliskPairing.PairingSpectator.Spectator.rA 2 =
      -4 ∧
    ObeliskPairing.PairingSpectator.Spectator.tr ObeliskPairing.PairingSpectator.Spectator.Hxx
        ObeliskPairing.PairingSpectator.Spectator.portZ0 ObeliskPairing.PairingSpectator.Spectator.rB 2 =
      0
-/
#guard_msgs in
#check ObeliskPairing.PairingSpectator.Spectator.Hxx_sees

/--
info: 'ObeliskPairing.PairingSpectator.Spectator.Hsym_sees_C' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ObeliskPairing.PairingSpectator.Spectator.Hsym_sees_C

/--
info: ObeliskPairing.PairingSpectator.Spectator.Hsym_sees_C :
  ObeliskPairing.PairingSpectator.Spectator.tr ObeliskPairing.PairingSpectator.Spectator.Hsym
        ObeliskPairing.PairingSpectator.Spectator.portZ0 ObeliskPairing.PairingSpectator.Spectator.rA 2 =
      -8 ∧
    ObeliskPairing.PairingSpectator.Spectator.tr ObeliskPairing.PairingSpectator.Spectator.Hsym
        ObeliskPairing.PairingSpectator.Spectator.portZ0 ObeliskPairing.PairingSpectator.Spectator.rC 2 =
      0
-/
#guard_msgs in
#check ObeliskPairing.PairingSpectator.Spectator.Hsym_sees_C

/--
info: 'ObeliskPairing.PairingSpectator.Spectator.Hsep_equal_AB_upto4' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ObeliskPairing.PairingSpectator.Spectator.Hsep_equal_AB_upto4

/--
info: ObeliskPairing.PairingSpectator.Spectator.Hsep_equal_AB_upto4 (k : Nat) :
  k ≤ 4 →
    ObeliskPairing.PairingSpectator.Spectator.tr ObeliskPairing.PairingSpectator.Spectator.Hsep
        ObeliskPairing.PairingSpectator.Spectator.portZ0 ObeliskPairing.PairingSpectator.Spectator.rA k =
      ObeliskPairing.PairingSpectator.Spectator.tr ObeliskPairing.PairingSpectator.Spectator.Hsep
        ObeliskPairing.PairingSpectator.Spectator.portZ0 ObeliskPairing.PairingSpectator.Spectator.rB k
-/
#guard_msgs in
#check ObeliskPairing.PairingSpectator.Spectator.Hsep_equal_AB_upto4

/--
info: 'ObeliskPairing.PairingSpectator.Spectator.Hsep_sees_C' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ObeliskPairing.PairingSpectator.Spectator.Hsep_sees_C

/--
info: ObeliskPairing.PairingSpectator.Spectator.Hsep_sees_C :
  ObeliskPairing.PairingSpectator.Spectator.tr ObeliskPairing.PairingSpectator.Spectator.Hsep
        ObeliskPairing.PairingSpectator.Spectator.portZ0 ObeliskPairing.PairingSpectator.Spectator.rA 2 =
      0 ∧
    ObeliskPairing.PairingSpectator.Spectator.tr ObeliskPairing.PairingSpectator.Spectator.Hsep
        ObeliskPairing.PairingSpectator.Spectator.portZ0 ObeliskPairing.PairingSpectator.Spectator.rC 2 =
      -4
-/
#guard_msgs in
#check ObeliskPairing.PairingSpectator.Spectator.Hsep_sees_C
