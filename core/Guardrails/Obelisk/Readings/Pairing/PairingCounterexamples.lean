import Obelisk.Readings.Pairing.PairingCounterexamples

/-! # Guard entries for `Obelisk.Readings.Pairing.PairingCounterexamples`. See `Guardrails.lean` for the rules. -/

set_option pp.funBinderTypes true
set_option pp.coercions.types true

/-! ## `Obelisk/Readings/Pairing/PairingCounterexamples.lean` -/

/--
info: def ObeliskPairing.PairingCounterexamples.PairingCounterexamples.Bounded : ObeliskPairing.PairingCounterexamples.PairingCounterexamples.Ratio →
  ObeliskPairing.PairingCounterexamples.PairingCounterexamples.Cell → Prop :=
fun (r : ObeliskPairing.PairingCounterexamples.PairingCounterexamples.Ratio)
    (c : ObeliskPairing.PairingCounterexamples.PairingCounterexamples.Cell) =>
  c.x ≤ c.y ∧ r.q * c.y ≤ r.p * c.x
-/
#guard_msgs in
#print ObeliskPairing.PairingCounterexamples.PairingCounterexamples.Bounded

/--
info: def ObeliskPairing.PairingCounterexamples.PairingCounterexamples.touches : ObeliskPairing.PairingCounterexamples.PairingCounterexamples.Ratio →
  Nat → Nat → Prop :=
fun (r : ObeliskPairing.PairingCounterexamples.PairingCounterexamples.Ratio) (x u : Nat) =>
  r.q * x ≤ r.p * u ∧ r.q * u ≤ r.p * x
-/
#guard_msgs in
#print ObeliskPairing.PairingCounterexamples.PairingCounterexamples.touches

/--
info: 'ObeliskPairing.PairingCounterexamples.PairingCounterexamples.common_value_touches' does not depend on any axioms
-/
#guard_msgs in
#print axioms ObeliskPairing.PairingCounterexamples.PairingCounterexamples.common_value_touches

/--
info: ObeliskPairing.PairingCounterexamples.PairingCounterexamples.common_value_touches
  (r : ObeliskPairing.PairingCounterexamples.PairingCounterexamples.Ratio) {d f y : Nat}
  (hd : ObeliskPairing.PairingCounterexamples.PairingCounterexamples.Bounded r { x := d, y := y })
  (hf : ObeliskPairing.PairingCounterexamples.PairingCounterexamples.Bounded r { x := f, y := y }) :
  ObeliskPairing.PairingCounterexamples.PairingCounterexamples.touches r d f
-/
#guard_msgs in
#check ObeliskPairing.PairingCounterexamples.PairingCounterexamples.common_value_touches

/--
info: 'ObeliskPairing.PairingCounterexamples.PairingCounterexamples.relay_needs_touch' does not depend on any axioms
-/
#guard_msgs in
#print axioms ObeliskPairing.PairingCounterexamples.PairingCounterexamples.relay_needs_touch

/--
info: ObeliskPairing.PairingCounterexamples.PairingCounterexamples.relay_needs_touch
  (r : ObeliskPairing.PairingCounterexamples.PairingCounterexamples.Ratio) (d e f : Nat)
  (h :
    ∃ (y : Nat),
      (ObeliskPairing.PairingCounterexamples.PairingCounterexamples.Bounded r { x := d, y := y } ∧
          ObeliskPairing.PairingCounterexamples.PairingCounterexamples.Bounded r { x := e, y := y }) ∧
        ObeliskPairing.PairingCounterexamples.PairingCounterexamples.Bounded r { x := e, y := y } ∧
          ObeliskPairing.PairingCounterexamples.PairingCounterexamples.Bounded r { x := f, y := y }) :
  ObeliskPairing.PairingCounterexamples.PairingCounterexamples.touches r d f
-/
#guard_msgs in
#check ObeliskPairing.PairingCounterexamples.PairingCounterexamples.relay_needs_touch

/--
info: def ObeliskPairing.PairingCounterexamples.PairingCounterexamples.rho2 : ObeliskPairing.PairingCounterexamples.PairingCounterexamples.Ratio :=
{ p := 2, q := 1, q_pos := ObeliskPairing.PairingCounterexamples.PairingCounterexamples.rho2._proof_1,
  q_le_p := ObeliskPairing.PairingCounterexamples.PairingCounterexamples.rho2._proof_2 }
-/
#guard_msgs in
#print ObeliskPairing.PairingCounterexamples.PairingCounterexamples.rho2

/--
info: 'ObeliskPairing.PairingCounterexamples.PairingCounterexamples.not_touch_2_5' does not depend on any axioms
-/
#guard_msgs in
#print axioms ObeliskPairing.PairingCounterexamples.PairingCounterexamples.not_touch_2_5

/--
info: ObeliskPairing.PairingCounterexamples.PairingCounterexamples.not_touch_2_5 :
  ¬ObeliskPairing.PairingCounterexamples.PairingCounterexamples.touches
      ObeliskPairing.PairingCounterexamples.PairingCounterexamples.rho2 2 5
-/
#guard_msgs in
#check ObeliskPairing.PairingCounterexamples.PairingCounterexamples.not_touch_2_5

/--
info: @[reducible] def ObeliskPairing.PairingCounterexamples.PairingCounterexamples.L : Type :=
Fin 16
-/
#guard_msgs in
#print ObeliskPairing.PairingCounterexamples.PairingCounterexamples.L

/--
info: @[reducible] def ObeliskPairing.PairingCounterexamples.PairingCounterexamples.State : Type :=
ObeliskPairing.PairingCounterexamples.PairingCounterexamples.L →
  ObeliskPairing.PairingCounterexamples.PairingCounterexamples.L → Int
-/
#guard_msgs in
#print ObeliskPairing.PairingCounterexamples.PairingCounterexamples.State

/--
info: @[reducible] def ObeliskPairing.PairingCounterexamples.PairingCounterexamples.Term : Type :=
Int ×
  ObeliskPairing.PairingCounterexamples.PairingCounterexamples.L ×
    ObeliskPairing.PairingCounterexamples.PairingCounterexamples.L
-/
#guard_msgs in
#print ObeliskPairing.PairingCounterexamples.PairingCounterexamples.Term

/--
info: def ObeliskPairing.PairingCounterexamples.PairingCounterexamples.dot : ObeliskPairing.PairingCounterexamples.PairingCounterexamples.L →
  ObeliskPairing.PairingCounterexamples.PairingCounterexamples.L → Bool :=
fun (a b : ObeliskPairing.PairingCounterexamples.PairingCounterexamples.L) =>
  have c := (↑a : Nat) &&& (↑b : Nat);
  c.testBit 0 ^^ c.testBit 1 ^^ c.testBit 2 ^^ c.testBit 3
-/
#guard_msgs in
#print ObeliskPairing.PairingCounterexamples.PairingCounterexamples.dot

/--
info: def ObeliskPairing.PairingCounterexamples.PairingCounterexamples.sgn : Bool → Int :=
fun (b : Bool) => if b = true then -1 else 1
-/
#guard_msgs in
#print ObeliskPairing.PairingCounterexamples.PairingCounterexamples.sgn

/--
info: def ObeliskPairing.PairingCounterexamples.PairingCounterexamples.kap : ObeliskPairing.PairingCounterexamples.PairingCounterexamples.L →
  ObeliskPairing.PairingCounterexamples.PairingCounterexamples.L →
    ObeliskPairing.PairingCounterexamples.PairingCounterexamples.L →
      ObeliskPairing.PairingCounterexamples.PairingCounterexamples.L → Int :=
fun (a b c d : ObeliskPairing.PairingCounterexamples.PairingCounterexamples.L) =>
  ObeliskPairing.PairingCounterexamples.PairingCounterexamples.sgn
      (ObeliskPairing.PairingCounterexamples.PairingCounterexamples.dot b c) -
    ObeliskPairing.PairingCounterexamples.PairingCounterexamples.sgn
      (ObeliskPairing.PairingCounterexamples.PairingCounterexamples.dot d a)
-/
#guard_msgs in
#print ObeliskPairing.PairingCounterexamples.PairingCounterexamples.kap

/--
info: def ObeliskPairing.PairingCounterexamples.PairingCounterexamples.step : List
    ObeliskPairing.PairingCounterexamples.PairingCounterexamples.Term →
  ObeliskPairing.PairingCounterexamples.PairingCounterexamples.State →
    ObeliskPairing.PairingCounterexamples.PairingCounterexamples.State :=
fun (H : List ObeliskPairing.PairingCounterexamples.PairingCounterexamples.Term)
    (ρ : ObeliskPairing.PairingCounterexamples.PairingCounterexamples.State)
    (x z : ObeliskPairing.PairingCounterexamples.PairingCounterexamples.L) =>
  (List.map
      (fun (t : ObeliskPairing.PairingCounterexamples.PairingCounterexamples.Term) =>
        t.fst *
            ObeliskPairing.PairingCounterexamples.PairingCounterexamples.kap t.snd.fst t.snd.snd (t.snd.fst ^^^ x)
              (t.snd.snd ^^^ z) *
          ρ (t.snd.fst ^^^ x) (t.snd.snd ^^^ z))
      H).sum
-/
#guard_msgs in
#print ObeliskPairing.PairingCounterexamples.PairingCounterexamples.step

/--
info: def ObeliskPairing.PairingCounterexamples.PairingCounterexamples.read : List
    ObeliskPairing.PairingCounterexamples.PairingCounterexamples.Term →
  ObeliskPairing.PairingCounterexamples.PairingCounterexamples.State → Int :=
fun (O : List ObeliskPairing.PairingCounterexamples.PairingCounterexamples.Term)
    (ρ : ObeliskPairing.PairingCounterexamples.PairingCounterexamples.State) =>
  (List.map
      (fun (t : ObeliskPairing.PairingCounterexamples.PairingCounterexamples.Term) =>
        t.fst *
            ObeliskPairing.PairingCounterexamples.PairingCounterexamples.sgn
              (ObeliskPairing.PairingCounterexamples.PairingCounterexamples.dot t.snd.snd t.snd.fst) *
          ρ t.snd.fst t.snd.snd)
      O).sum
-/
#guard_msgs in
#print ObeliskPairing.PairingCounterexamples.PairingCounterexamples.read

/--
info: def ObeliskPairing.PairingCounterexamples.PairingCounterexamples.ofList : List
    ObeliskPairing.PairingCounterexamples.PairingCounterexamples.Term →
  ObeliskPairing.PairingCounterexamples.PairingCounterexamples.State :=
fun (T : List ObeliskPairing.PairingCounterexamples.PairingCounterexamples.Term)
    (x z : ObeliskPairing.PairingCounterexamples.PairingCounterexamples.L) =>
  (List.map
      (fun (t : ObeliskPairing.PairingCounterexamples.PairingCounterexamples.Term) =>
        if t.snd.fst = x ∧ t.snd.snd = z then t.fst else 0)
      T).sum
-/
#guard_msgs in
#print ObeliskPairing.PairingCounterexamples.PairingCounterexamples.ofList

/--
info: def ObeliskPairing.PairingCounterexamples.PairingCounterexamples.LA : List
  ObeliskPairing.PairingCounterexamples.PairingCounterexamples.Term :=
[(1, 0, 0), (-1, 0, 3), (-1, 0, 12), (1, 0, 15), (-1, 3, 0), (1, 3, 3), (1, 3, 12), (-1, 3, 15), (-1, 12, 0),
  (1, 12, 3), (1, 12, 12), (-1, 12, 15), (1, 15, 0), (-1, 15, 3), (-1, 15, 12), (1, 15, 15)]
-/
#guard_msgs in
#print ObeliskPairing.PairingCounterexamples.PairingCounterexamples.LA

/--
info: def ObeliskPairing.PairingCounterexamples.PairingCounterexamples.LB : List
  ObeliskPairing.PairingCounterexamples.PairingCounterexamples.Term :=
[(1, 0, 0), (-1, 0, 5), (-1, 0, 10), (1, 0, 15), (-1, 5, 0), (1, 5, 5), (1, 5, 10), (-1, 5, 15), (-1, 10, 0),
  (1, 10, 5), (1, 10, 10), (-1, 10, 15), (1, 15, 0), (-1, 15, 5), (-1, 15, 10), (1, 15, 15)]
-/
#guard_msgs in
#print ObeliskPairing.PairingCounterexamples.PairingCounterexamples.LB

/--
info: def ObeliskPairing.PairingCounterexamples.PairingCounterexamples.LC : List
  ObeliskPairing.PairingCounterexamples.PairingCounterexamples.Term :=
[(1, 0, 0), (-1, 0, 6), (-1, 0, 9), (1, 0, 15), (-1, 6, 0), (1, 6, 6), (1, 6, 9), (-1, 6, 15), (-1, 9, 0), (1, 9, 6),
  (1, 9, 9), (-1, 9, 15), (1, 15, 0), (-1, 15, 6), (-1, 15, 9), (1, 15, 15)]
-/
#guard_msgs in
#print ObeliskPairing.PairingCounterexamples.PairingCounterexamples.LC

/--
info: def ObeliskPairing.PairingCounterexamples.PairingCounterexamples.rA : ObeliskPairing.PairingCounterexamples.PairingCounterexamples.State :=
ObeliskPairing.PairingCounterexamples.PairingCounterexamples.ofList
  ObeliskPairing.PairingCounterexamples.PairingCounterexamples.LA
-/
#guard_msgs in
#print ObeliskPairing.PairingCounterexamples.PairingCounterexamples.rA

/--
info: def ObeliskPairing.PairingCounterexamples.PairingCounterexamples.rB : ObeliskPairing.PairingCounterexamples.PairingCounterexamples.State :=
ObeliskPairing.PairingCounterexamples.PairingCounterexamples.ofList
  ObeliskPairing.PairingCounterexamples.PairingCounterexamples.LB
-/
#guard_msgs in
#print ObeliskPairing.PairingCounterexamples.PairingCounterexamples.rB

/--
info: def ObeliskPairing.PairingCounterexamples.PairingCounterexamples.rC : ObeliskPairing.PairingCounterexamples.PairingCounterexamples.State :=
ObeliskPairing.PairingCounterexamples.PairingCounterexamples.ofList
  ObeliskPairing.PairingCounterexamples.PairingCounterexamples.LC
-/
#guard_msgs in
#print ObeliskPairing.PairingCounterexamples.PairingCounterexamples.rC

/--
info: def ObeliskPairing.PairingCounterexamples.PairingCounterexamples.swap2 : ObeliskPairing.PairingCounterexamples.PairingCounterexamples.L →
  List ObeliskPairing.PairingCounterexamples.PairingCounterexamples.Term :=
fun (m : ObeliskPairing.PairingCounterexamples.PairingCounterexamples.L) =>
  [(1, 0, 0), (1, m, 0), (-1, m, m), (1, 0, m)]
-/
#guard_msgs in
#print ObeliskPairing.PairingCounterexamples.PairingCounterexamples.swap2

/--
info: def ObeliskPairing.PairingCounterexamples.PairingCounterexamples.Zq : ObeliskPairing.PairingCounterexamples.PairingCounterexamples.L →
  List ObeliskPairing.PairingCounterexamples.PairingCounterexamples.Term :=
fun (m : ObeliskPairing.PairingCounterexamples.PairingCounterexamples.L) => [(1, 0, m)]
-/
#guard_msgs in
#print ObeliskPairing.PairingCounterexamples.PairingCounterexamples.Zq

/--
info: def ObeliskPairing.PairingCounterexamples.PairingCounterexamples.portZ0 : List
  ObeliskPairing.PairingCounterexamples.PairingCounterexamples.Term :=
ObeliskPairing.PairingCounterexamples.PairingCounterexamples.Zq 1
-/
#guard_msgs in
#print ObeliskPairing.PairingCounterexamples.PairingCounterexamples.portZ0

/--
info: def ObeliskPairing.PairingCounterexamples.PairingCounterexamples.Hpure : List
  ObeliskPairing.PairingCounterexamples.PairingCounterexamples.Term :=
ObeliskPairing.PairingCounterexamples.PairingCounterexamples.swap2 6
-/
#guard_msgs in
#print ObeliskPairing.PairingCounterexamples.PairingCounterexamples.Hpure

/--
info: def ObeliskPairing.PairingCounterexamples.PairingCounterexamples.it : List
    ObeliskPairing.PairingCounterexamples.PairingCounterexamples.Term →
  Nat →
    ObeliskPairing.PairingCounterexamples.PairingCounterexamples.State →
      ObeliskPairing.PairingCounterexamples.PairingCounterexamples.State :=
fun (H : List ObeliskPairing.PairingCounterexamples.PairingCounterexamples.Term) (x : Nat)
    (x_1 : ObeliskPairing.PairingCounterexamples.PairingCounterexamples.State) =>
  Nat.brecOn (motive := fun (x : Nat) =>
    ObeliskPairing.PairingCounterexamples.PairingCounterexamples.State →
      ObeliskPairing.PairingCounterexamples.PairingCounterexamples.State)
    x (ObeliskPairing.PairingCounterexamples.PairingCounterexamples.it._f H) x_1
-/
#guard_msgs in
#print ObeliskPairing.PairingCounterexamples.PairingCounterexamples.it

/--
info: def ObeliskPairing.PairingCounterexamples.PairingCounterexamples.tr : List
    ObeliskPairing.PairingCounterexamples.PairingCounterexamples.Term →
  List ObeliskPairing.PairingCounterexamples.PairingCounterexamples.Term →
    ObeliskPairing.PairingCounterexamples.PairingCounterexamples.State → Nat → Int :=
fun (H O : List ObeliskPairing.PairingCounterexamples.PairingCounterexamples.Term)
    (ρ : ObeliskPairing.PairingCounterexamples.PairingCounterexamples.State) (k : Nat) =>
  ObeliskPairing.PairingCounterexamples.PairingCounterexamples.read O
    (ObeliskPairing.PairingCounterexamples.PairingCounterexamples.it H k ρ)
-/
#guard_msgs in
#print ObeliskPairing.PairingCounterexamples.PairingCounterexamples.tr

/--
info: 'ObeliskPairing.PairingCounterexamples.PairingCounterexamples.Hpure_port_commutes' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ObeliskPairing.PairingCounterexamples.PairingCounterexamples.Hpure_port_commutes

/--
info: ObeliskPairing.PairingCounterexamples.PairingCounterexamples.Hpure_port_commutes
  (x z : ObeliskPairing.PairingCounterexamples.PairingCounterexamples.L) :
  ObeliskPairing.PairingCounterexamples.PairingCounterexamples.step
      ObeliskPairing.PairingCounterexamples.PairingCounterexamples.Hpure
      (ObeliskPairing.PairingCounterexamples.PairingCounterexamples.ofList
        ObeliskPairing.PairingCounterexamples.PairingCounterexamples.portZ0)
      x z =
    0
-/
#guard_msgs in
#check ObeliskPairing.PairingCounterexamples.PairingCounterexamples.Hpure_port_commutes

/--
info: 'ObeliskPairing.PairingCounterexamples.PairingCounterexamples.Hpure_blind_all' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ObeliskPairing.PairingCounterexamples.PairingCounterexamples.Hpure_blind_all

/--
info: ObeliskPairing.PairingCounterexamples.PairingCounterexamples.Hpure_blind_all (k : Nat) :
  k ≤ 4 →
    ObeliskPairing.PairingCounterexamples.PairingCounterexamples.tr
          ObeliskPairing.PairingCounterexamples.PairingCounterexamples.Hpure
          ObeliskPairing.PairingCounterexamples.PairingCounterexamples.portZ0
          ObeliskPairing.PairingCounterexamples.PairingCounterexamples.rA k =
        0 ∧
      ObeliskPairing.PairingCounterexamples.PairingCounterexamples.tr
            ObeliskPairing.PairingCounterexamples.PairingCounterexamples.Hpure
            ObeliskPairing.PairingCounterexamples.PairingCounterexamples.portZ0
            ObeliskPairing.PairingCounterexamples.PairingCounterexamples.rB k =
          0 ∧
        ObeliskPairing.PairingCounterexamples.PairingCounterexamples.tr
            ObeliskPairing.PairingCounterexamples.PairingCounterexamples.Hpure
            ObeliskPairing.PairingCounterexamples.PairingCounterexamples.portZ0
            ObeliskPairing.PairingCounterexamples.PairingCounterexamples.rC k =
          0
-/
#guard_msgs in
#check ObeliskPairing.PairingCounterexamples.PairingCounterexamples.Hpure_blind_all

/--
info: def ObeliskPairing.PairingCounterexamples.PairingCounterexamples.nbhd : {S : Type} →
  (S → S → Prop) → (S → Prop) → S → Prop :=
fun {S : Type} (adj : S → S → Prop) (X : S → Prop) (s : S) => X s ∨ ∃ (t : S), X t ∧ adj t s
-/
#guard_msgs in
#print ObeliskPairing.PairingCounterexamples.PairingCounterexamples.nbhd

/--
info: def ObeliskPairing.PairingCounterexamples.PairingCounterexamples.ball : {S : Type} →
  (S → S → Prop) → Nat → (S → Prop) → S → Prop :=
fun {S : Type} (adj : S → S → Prop) (x : Nat) (x_1 : S → Prop) =>
  Nat.brecOn (motive := fun (x : Nat) => (S → Prop) → S → Prop) x
    (ObeliskPairing.PairingCounterexamples.PairingCounterexamples.ball._f adj) x_1
-/
#guard_msgs in
#print ObeliskPairing.PairingCounterexamples.PairingCounterexamples.ball

/--
info: def ObeliskPairing.PairingCounterexamples.PairingCounterexamples.IsLocal : {S : Type} →
  (S → S → Prop) → (S → Prop) → Prop :=
fun {S : Type} (adj : S → S → Prop) (T : S → Prop) => ∀ (s t : S), T s → T t → s = t ∨ adj s t
-/
#guard_msgs in
#print ObeliskPairing.PairingCounterexamples.PairingCounterexamples.IsLocal

/--
info: def ObeliskPairing.PairingCounterexamples.PairingCounterexamples.adjSep : Nat → Nat → Prop :=
fun (t s : Nat) => t = 0 ∧ s = 3 ∨ t = 3 ∧ s = 0 ∨ t = 1 ∧ s = 2 ∨ t = 2 ∧ s = 1
-/
#guard_msgs in
#print ObeliskPairing.PairingCounterexamples.PairingCounterexamples.adjSep

/--
info: 'ObeliskPairing.PairingCounterexamples.PairingCounterexamples.sep_terms_local' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskPairing.PairingCounterexamples.PairingCounterexamples.sep_terms_local

/--
info: ObeliskPairing.PairingCounterexamples.PairingCounterexamples.sep_terms_local :
  (ObeliskPairing.PairingCounterexamples.PairingCounterexamples.IsLocal
      ObeliskPairing.PairingCounterexamples.PairingCounterexamples.adjSep fun (s : Nat) => s = 0 ∨ s = 3) ∧
    ObeliskPairing.PairingCounterexamples.PairingCounterexamples.IsLocal
      ObeliskPairing.PairingCounterexamples.PairingCounterexamples.adjSep fun (s : Nat) => s = 1 ∨ s = 2
-/
#guard_msgs in
#check ObeliskPairing.PairingCounterexamples.PairingCounterexamples.sep_terms_local

/--
info: 'ObeliskPairing.PairingCounterexamples.PairingCounterexamples.ball_sep' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskPairing.PairingCounterexamples.PairingCounterexamples.ball_sep

/--
info: ObeliskPairing.PairingCounterexamples.PairingCounterexamples.ball_sep (K s : Nat) :
  ObeliskPairing.PairingCounterexamples.PairingCounterexamples.ball
      ObeliskPairing.PairingCounterexamples.PairingCounterexamples.adjSep K (fun (s : Nat) => s = 0) s →
    s = 0 ∨ s = 3
-/
#guard_msgs in
#check ObeliskPairing.PairingCounterexamples.PairingCounterexamples.ball_sep

/--
info: 'ObeliskPairing.PairingCounterexamples.PairingCounterexamples.marg_AB_03' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ObeliskPairing.PairingCounterexamples.PairingCounterexamples.marg_AB_03

/--
info: ObeliskPairing.PairingCounterexamples.PairingCounterexamples.marg_AB_03
  (x z : ObeliskPairing.PairingCounterexamples.PairingCounterexamples.L) :
  (↑x : Nat) &&& 6 = 0 →
    (↑z : Nat) &&& 6 = 0 →
      ObeliskPairing.PairingCounterexamples.PairingCounterexamples.rA x z =
        ObeliskPairing.PairingCounterexamples.PairingCounterexamples.rB x z
-/
#guard_msgs in
#check ObeliskPairing.PairingCounterexamples.PairingCounterexamples.marg_AB_03

/--
info: 'ObeliskPairing.PairingCounterexamples.PairingCounterexamples.marg_C_03' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ObeliskPairing.PairingCounterexamples.PairingCounterexamples.marg_C_03

/--
info: ObeliskPairing.PairingCounterexamples.PairingCounterexamples.marg_C_03 :
  ObeliskPairing.PairingCounterexamples.PairingCounterexamples.rA 0 9 = 0 ∧
    ObeliskPairing.PairingCounterexamples.PairingCounterexamples.rC 0 9 = -1
-/
#guard_msgs in
#check ObeliskPairing.PairingCounterexamples.PairingCounterexamples.marg_C_03

/--
info: def ObeliskPairing.PairingCounterexamples.PairingCounterexamples.adjSym : Nat → Nat → Prop :=
fun (t s : Nat) => t = 0 ∧ s = 1 ∨ t = 1 ∧ s = 0 ∨ t = 0 ∧ s = 2 ∨ t = 2 ∧ s = 0
-/
#guard_msgs in
#print ObeliskPairing.PairingCounterexamples.PairingCounterexamples.adjSym

/--
info: 'ObeliskPairing.PairingCounterexamples.PairingCounterexamples.ball_sym_has_1' does not depend on any axioms
-/
#guard_msgs in
#print axioms ObeliskPairing.PairingCounterexamples.PairingCounterexamples.ball_sym_has_1

/--
info: ObeliskPairing.PairingCounterexamples.PairingCounterexamples.ball_sym_has_1 :
  ObeliskPairing.PairingCounterexamples.PairingCounterexamples.ball
    ObeliskPairing.PairingCounterexamples.PairingCounterexamples.adjSym 1 (fun (s : Nat) => s = 0) 1
-/
#guard_msgs in
#check ObeliskPairing.PairingCounterexamples.PairingCounterexamples.ball_sym_has_1

/--
info: 'ObeliskPairing.PairingCounterexamples.PairingCounterexamples.marg_AB_01_differ' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ObeliskPairing.PairingCounterexamples.PairingCounterexamples.marg_AB_01_differ

/--
info: ObeliskPairing.PairingCounterexamples.PairingCounterexamples.marg_AB_01_differ :
  ObeliskPairing.PairingCounterexamples.PairingCounterexamples.rA 0 3 = -1 ∧
    ObeliskPairing.PairingCounterexamples.PairingCounterexamples.rB 0 3 = 0
-/
#guard_msgs in
#check ObeliskPairing.PairingCounterexamples.PairingCounterexamples.marg_AB_01_differ

/--
info: 'ObeliskPairing.PairingCounterexamples.PairingCounterexamples.swap01_alone_blind' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ObeliskPairing.PairingCounterexamples.PairingCounterexamples.swap01_alone_blind

/--
info: ObeliskPairing.PairingCounterexamples.PairingCounterexamples.swap01_alone_blind (k : Nat) :
  k ≤ 4 →
    ObeliskPairing.PairingCounterexamples.PairingCounterexamples.tr
          (ObeliskPairing.PairingCounterexamples.PairingCounterexamples.swap2 3)
          ObeliskPairing.PairingCounterexamples.PairingCounterexamples.portZ0
          ObeliskPairing.PairingCounterexamples.PairingCounterexamples.rA k =
        0 ∧
      ObeliskPairing.PairingCounterexamples.PairingCounterexamples.tr
          (ObeliskPairing.PairingCounterexamples.PairingCounterexamples.swap2 3)
          ObeliskPairing.PairingCounterexamples.PairingCounterexamples.portZ0
          ObeliskPairing.PairingCounterexamples.PairingCounterexamples.rB k =
        0
-/
#guard_msgs in
#check ObeliskPairing.PairingCounterexamples.PairingCounterexamples.swap01_alone_blind

/-! ## Obelisk.Readings.Pairing.PairingCounterexamples — `Obelisk/Readings/Pairing/PairingCounterexamples.lean` -/

/--
info: structure ObeliskPairing.PairingCounterexamples.PairingCounterexamples.Ratio : Type
number of parameters: 0
fields:
  ObeliskPairing.PairingCounterexamples.PairingCounterexamples.Ratio.p : Nat
  ObeliskPairing.PairingCounterexamples.PairingCounterexamples.Ratio.q : Nat
  ObeliskPairing.PairingCounterexamples.PairingCounterexamples.Ratio.q_pos : 0 < self.q
  ObeliskPairing.PairingCounterexamples.PairingCounterexamples.Ratio.q_le_p : self.q ≤ self.p
constructor:
  ObeliskPairing.PairingCounterexamples.PairingCounterexamples.Ratio.mk (p q : Nat) (q_pos : 0 < q) (q_le_p : q ≤ p) :
    ObeliskPairing.PairingCounterexamples.PairingCounterexamples.Ratio
-/
#guard_msgs in
#print ObeliskPairing.PairingCounterexamples.PairingCounterexamples.Ratio

/--
info: structure ObeliskPairing.PairingCounterexamples.PairingCounterexamples.Cell : Type
number of parameters: 0
fields:
  ObeliskPairing.PairingCounterexamples.PairingCounterexamples.Cell.x : Nat
  ObeliskPairing.PairingCounterexamples.PairingCounterexamples.Cell.y : Nat
constructor:
  ObeliskPairing.PairingCounterexamples.PairingCounterexamples.Cell.mk (x y : Nat) :
    ObeliskPairing.PairingCounterexamples.PairingCounterexamples.Cell
-/
#guard_msgs in
#print ObeliskPairing.PairingCounterexamples.PairingCounterexamples.Cell
