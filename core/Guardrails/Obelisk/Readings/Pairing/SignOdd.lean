import Obelisk.Readings.Pairing.SignOdd

/-! # Guard entries for `Obelisk.Readings.Pairing.SignOdd`. See `Guardrails.lean` for the rules. -/

set_option pp.funBinderTypes true
set_option pp.coercions.types true

/-! ## `Obelisk/Readings/Pairing/SignOdd.lean` -/

/--
info: @[reducible] def ObeliskPairing.SignOdd.SignOdd.L : Type :=
Fin 16
-/
#guard_msgs in
#print ObeliskPairing.SignOdd.SignOdd.L

/--
info: @[reducible] def ObeliskPairing.SignOdd.SignOdd.State : Type :=
ObeliskPairing.SignOdd.SignOdd.L → ObeliskPairing.SignOdd.SignOdd.L → Int
-/
#guard_msgs in
#print ObeliskPairing.SignOdd.SignOdd.State

/--
info: @[reducible] def ObeliskPairing.SignOdd.SignOdd.Term : Type :=
Int × ObeliskPairing.SignOdd.SignOdd.L × ObeliskPairing.SignOdd.SignOdd.L
-/
#guard_msgs in
#print ObeliskPairing.SignOdd.SignOdd.Term

/--
info: def ObeliskPairing.SignOdd.SignOdd.dot : ObeliskPairing.SignOdd.SignOdd.L → ObeliskPairing.SignOdd.SignOdd.L → Bool :=
fun (a b : ObeliskPairing.SignOdd.SignOdd.L) =>
  have c := (↑a : Nat) &&& (↑b : Nat);
  c.testBit 0 ^^ c.testBit 1 ^^ c.testBit 2 ^^ c.testBit 3
-/
#guard_msgs in
#print ObeliskPairing.SignOdd.SignOdd.dot

/--
info: def ObeliskPairing.SignOdd.SignOdd.sgn : Bool → Int :=
fun (b : Bool) => if b = true then -1 else 1
-/
#guard_msgs in
#print ObeliskPairing.SignOdd.SignOdd.sgn

/--
info: def ObeliskPairing.SignOdd.SignOdd.kap : ObeliskPairing.SignOdd.SignOdd.L →
  ObeliskPairing.SignOdd.SignOdd.L → ObeliskPairing.SignOdd.SignOdd.L → ObeliskPairing.SignOdd.SignOdd.L → Int :=
fun (a b c d : ObeliskPairing.SignOdd.SignOdd.L) =>
  ObeliskPairing.SignOdd.SignOdd.sgn (ObeliskPairing.SignOdd.SignOdd.dot b c) -
    ObeliskPairing.SignOdd.SignOdd.sgn (ObeliskPairing.SignOdd.SignOdd.dot d a)
-/
#guard_msgs in
#print ObeliskPairing.SignOdd.SignOdd.kap

/--
info: def ObeliskPairing.SignOdd.SignOdd.step : List ObeliskPairing.SignOdd.SignOdd.Term →
  ObeliskPairing.SignOdd.SignOdd.State → ObeliskPairing.SignOdd.SignOdd.State :=
fun (H : List ObeliskPairing.SignOdd.SignOdd.Term) (ρ : ObeliskPairing.SignOdd.SignOdd.State)
    (x z : ObeliskPairing.SignOdd.SignOdd.L) =>
  (List.map
      (fun (t : ObeliskPairing.SignOdd.SignOdd.Term) =>
        t.fst * ObeliskPairing.SignOdd.SignOdd.kap t.snd.fst t.snd.snd (t.snd.fst ^^^ x) (t.snd.snd ^^^ z) *
          ρ (t.snd.fst ^^^ x) (t.snd.snd ^^^ z))
      H).sum
-/
#guard_msgs in
#print ObeliskPairing.SignOdd.SignOdd.step

/--
info: def ObeliskPairing.SignOdd.SignOdd.read : List ObeliskPairing.SignOdd.SignOdd.Term →
  ObeliskPairing.SignOdd.SignOdd.State → Int :=
fun (O : List ObeliskPairing.SignOdd.SignOdd.Term) (ρ : ObeliskPairing.SignOdd.SignOdd.State) =>
  (List.map
      (fun (t : ObeliskPairing.SignOdd.SignOdd.Term) =>
        t.fst * ObeliskPairing.SignOdd.SignOdd.sgn (ObeliskPairing.SignOdd.SignOdd.dot t.snd.snd t.snd.fst) *
          ρ t.snd.fst t.snd.snd)
      O).sum
-/
#guard_msgs in
#print ObeliskPairing.SignOdd.SignOdd.read

/--
info: def ObeliskPairing.SignOdd.SignOdd.sys : List ObeliskPairing.SignOdd.SignOdd.Term →
  List ObeliskPairing.SignOdd.SignOdd.Term →
    ObeliskPairing.SignOdd.SignOdd.State → Obelisk.Ceiling.Sys ObeliskPairing.SignOdd.SignOdd.State Int Int :=
fun (H O : List ObeliskPairing.SignOdd.SignOdd.Term) (D : ObeliskPairing.SignOdd.SignOdd.State) =>
  { step := ObeliskPairing.SignOdd.SignOdd.step H,
    inj := fun (u : Int) (x z : ObeliskPairing.SignOdd.SignOdd.L) => u * D x z,
    add := fun (f g : ObeliskPairing.SignOdd.SignOdd.State) (x z : ObeliskPairing.SignOdd.SignOdd.L) => f x z + g x z,
    read := ObeliskPairing.SignOdd.SignOdd.read O }
-/
#guard_msgs in
#print ObeliskPairing.SignOdd.SignOdd.sys

/--
info: def ObeliskPairing.SignOdd.SignOdd.ofList : List ObeliskPairing.SignOdd.SignOdd.Term →
  ObeliskPairing.SignOdd.SignOdd.State :=
fun (T : List ObeliskPairing.SignOdd.SignOdd.Term) (x z : ObeliskPairing.SignOdd.SignOdd.L) =>
  (List.map (fun (t : ObeliskPairing.SignOdd.SignOdd.Term) => if t.snd.fst = x ∧ t.snd.snd = z then t.fst else 0) T).sum
-/
#guard_msgs in
#print ObeliskPairing.SignOdd.SignOdd.ofList

/--
info: def ObeliskPairing.SignOdd.SignOdd.LA : List ObeliskPairing.SignOdd.SignOdd.Term :=
[(1, 0, 0), (-1, 0, 3), (-1, 0, 12), (1, 0, 15), (-1, 3, 0), (1, 3, 3), (1, 3, 12), (-1, 3, 15), (-1, 12, 0),
  (1, 12, 3), (1, 12, 12), (-1, 12, 15), (1, 15, 0), (-1, 15, 3), (-1, 15, 12), (1, 15, 15)]
-/
#guard_msgs in
#print ObeliskPairing.SignOdd.SignOdd.LA

/--
info: def ObeliskPairing.SignOdd.SignOdd.LB : List ObeliskPairing.SignOdd.SignOdd.Term :=
[(1, 0, 0), (-1, 0, 5), (-1, 0, 10), (1, 0, 15), (-1, 5, 0), (1, 5, 5), (1, 5, 10), (-1, 5, 15), (-1, 10, 0),
  (1, 10, 5), (1, 10, 10), (-1, 10, 15), (1, 15, 0), (-1, 15, 5), (-1, 15, 10), (1, 15, 15)]
-/
#guard_msgs in
#print ObeliskPairing.SignOdd.SignOdd.LB

/--
info: def ObeliskPairing.SignOdd.SignOdd.LC : List ObeliskPairing.SignOdd.SignOdd.Term :=
[(1, 0, 0), (-1, 0, 6), (-1, 0, 9), (1, 0, 15), (-1, 6, 0), (1, 6, 6), (1, 6, 9), (-1, 6, 15), (-1, 9, 0), (1, 9, 6),
  (1, 9, 9), (-1, 9, 15), (1, 15, 0), (-1, 15, 6), (-1, 15, 9), (1, 15, 15)]
-/
#guard_msgs in
#print ObeliskPairing.SignOdd.SignOdd.LC

/--
info: def ObeliskPairing.SignOdd.SignOdd.rA : ObeliskPairing.SignOdd.SignOdd.State :=
ObeliskPairing.SignOdd.SignOdd.ofList ObeliskPairing.SignOdd.SignOdd.LA
-/
#guard_msgs in
#print ObeliskPairing.SignOdd.SignOdd.rA

/--
info: def ObeliskPairing.SignOdd.SignOdd.rB : ObeliskPairing.SignOdd.SignOdd.State :=
ObeliskPairing.SignOdd.SignOdd.ofList ObeliskPairing.SignOdd.SignOdd.LB
-/
#guard_msgs in
#print ObeliskPairing.SignOdd.SignOdd.rB

/--
info: def ObeliskPairing.SignOdd.SignOdd.rC : ObeliskPairing.SignOdd.SignOdd.State :=
ObeliskPairing.SignOdd.SignOdd.ofList ObeliskPairing.SignOdd.SignOdd.LC
-/
#guard_msgs in
#print ObeliskPairing.SignOdd.SignOdd.rC

/--
info: def ObeliskPairing.SignOdd.SignOdd.swap2 : ObeliskPairing.SignOdd.SignOdd.L →
  List ObeliskPairing.SignOdd.SignOdd.Term :=
fun (m : ObeliskPairing.SignOdd.SignOdd.L) => [(1, 0, 0), (1, m, 0), (-1, m, m), (1, 0, m)]
-/
#guard_msgs in
#print ObeliskPairing.SignOdd.SignOdd.swap2

/--
info: def ObeliskPairing.SignOdd.SignOdd.Zq : ObeliskPairing.SignOdd.SignOdd.L → List ObeliskPairing.SignOdd.SignOdd.Term :=
fun (m : ObeliskPairing.SignOdd.SignOdd.L) => [(1, 0, m)]
-/
#guard_msgs in
#print ObeliskPairing.SignOdd.SignOdd.Zq

/--
info: def ObeliskPairing.SignOdd.SignOdd.portZ0 : List ObeliskPairing.SignOdd.SignOdd.Term :=
ObeliskPairing.SignOdd.SignOdd.Zq 1
-/
#guard_msgs in
#print ObeliskPairing.SignOdd.SignOdd.portZ0

/--
info: def ObeliskPairing.SignOdd.SignOdd.portX0 : List ObeliskPairing.SignOdd.SignOdd.Term :=
[(1, 1, 0)]
-/
#guard_msgs in
#print ObeliskPairing.SignOdd.SignOdd.portX0

/--
info: def ObeliskPairing.SignOdd.SignOdd.portW0 : List ObeliskPairing.SignOdd.SignOdd.Term :=
[(1, 1, 1)]
-/
#guard_msgs in
#print ObeliskPairing.SignOdd.SignOdd.portW0

/--
info: 'ObeliskPairing.SignOdd.SignOdd.dot_xor_left' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ObeliskPairing.SignOdd.SignOdd.dot_xor_left

/--
info: ObeliskPairing.SignOdd.SignOdd.dot_xor_left (a b c : ObeliskPairing.SignOdd.SignOdd.L) :
  ObeliskPairing.SignOdd.SignOdd.dot (a ^^^ b) c =
    (ObeliskPairing.SignOdd.SignOdd.dot a c ^^ ObeliskPairing.SignOdd.SignOdd.dot b c)
-/
#guard_msgs in
#check ObeliskPairing.SignOdd.SignOdd.dot_xor_left

/--
info: 'ObeliskPairing.SignOdd.SignOdd.dot_comm' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ObeliskPairing.SignOdd.SignOdd.dot_comm

/--
info: ObeliskPairing.SignOdd.SignOdd.dot_comm (a b : ObeliskPairing.SignOdd.SignOdd.L) :
  ObeliskPairing.SignOdd.SignOdd.dot a b = ObeliskPairing.SignOdd.SignOdd.dot b a
-/
#guard_msgs in
#check ObeliskPairing.SignOdd.SignOdd.dot_comm

/--
info: 'ObeliskPairing.SignOdd.SignOdd.dot_xor_right' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ObeliskPairing.SignOdd.SignOdd.dot_xor_right

/--
info: ObeliskPairing.SignOdd.SignOdd.dot_xor_right (a b c : ObeliskPairing.SignOdd.SignOdd.L) :
  ObeliskPairing.SignOdd.SignOdd.dot a (b ^^^ c) =
    (ObeliskPairing.SignOdd.SignOdd.dot a b ^^ ObeliskPairing.SignOdd.SignOdd.dot a c)
-/
#guard_msgs in
#check ObeliskPairing.SignOdd.SignOdd.dot_xor_right

/--
info: 'ObeliskPairing.SignOdd.SignOdd.xor_cancel' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ObeliskPairing.SignOdd.SignOdd.xor_cancel

/--
info: ObeliskPairing.SignOdd.SignOdd.xor_cancel (a x : ObeliskPairing.SignOdd.SignOdd.L) : a ^^^ (a ^^^ x) = x
-/
#guard_msgs in
#check ObeliskPairing.SignOdd.SignOdd.xor_cancel

/--
info: 'ObeliskPairing.SignOdd.SignOdd.sum_map_mul' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ObeliskPairing.SignOdd.SignOdd.sum_map_mul

/--
info: ObeliskPairing.SignOdd.SignOdd.sum_map_mul {α : Type} (s : Int) (f : α → Int) (l : List α) :
  (List.map (fun (t : α) => s * f t) l).sum = s * (List.map f l).sum
-/
#guard_msgs in
#check ObeliskPairing.SignOdd.SignOdd.sum_map_mul

/--
info: 'ObeliskPairing.SignOdd.SignOdd.sum_map_zero' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ObeliskPairing.SignOdd.SignOdd.sum_map_zero

/--
info: ObeliskPairing.SignOdd.SignOdd.sum_map_zero {α : Type} (f : α → Int) (l : List α) :
  (∀ (t : α), t ∈ l → f t = 0) → (List.map f l).sum = 0
-/
#guard_msgs in
#check ObeliskPairing.SignOdd.SignOdd.sum_map_zero

/--
info: 'ObeliskPairing.SignOdd.SignOdd.odd_reading_zero' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskPairing.SignOdd.SignOdd.odd_reading_zero

/--
info: ObeliskPairing.SignOdd.SignOdd.odd_reading_zero {S U : Type} (σ : Obelisk.Ceiling.Sys S U Int) (V : S → S)
  (hstep : ∀ (x : S), V (σ.step x) = σ.step (V x)) (hinj : ∀ (u : U), V (σ.inj u) = σ.inj u)
  (hadd : ∀ (x y : S), V (σ.add x y) = σ.add (V x) (V y)) (hread : ∀ (x : S), σ.read (V x) = -σ.read x) (x : S)
  (hx : V x = x) (us : List U) : σ.read (σ.run x us) = 0
-/
#guard_msgs in
#check ObeliskPairing.SignOdd.SignOdd.odd_reading_zero

/--
info: def ObeliskPairing.SignOdd.SignOdd.Sg : (ObeliskPairing.SignOdd.SignOdd.L → ObeliskPairing.SignOdd.SignOdd.L → Int) →
  ObeliskPairing.SignOdd.SignOdd.State → ObeliskPairing.SignOdd.SignOdd.State :=
fun (χ : ObeliskPairing.SignOdd.SignOdd.L → ObeliskPairing.SignOdd.SignOdd.L → Int)
    (ρ : ObeliskPairing.SignOdd.SignOdd.State) (x z : ObeliskPairing.SignOdd.SignOdd.L) =>
  χ x z * ρ x z
-/
#guard_msgs in
#print ObeliskPairing.SignOdd.SignOdd.Sg

/--
info: 'ObeliskPairing.SignOdd.SignOdd.step_sign' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskPairing.SignOdd.SignOdd.step_sign

/--
info: ObeliskPairing.SignOdd.SignOdd.step_sign (χ : ObeliskPairing.SignOdd.SignOdd.L → ObeliskPairing.SignOdd.SignOdd.L → Int)
  (ε : Int) (H : List ObeliskPairing.SignOdd.SignOdd.Term)
  (hH :
    ∀ (t : ObeliskPairing.SignOdd.SignOdd.Term),
      t ∈ H →
        ∀ (x z : ObeliskPairing.SignOdd.SignOdd.L),
          χ x z * ObeliskPairing.SignOdd.SignOdd.kap t.snd.fst t.snd.snd (t.snd.fst ^^^ x) (t.snd.snd ^^^ z) =
            ε *
              (χ (t.snd.fst ^^^ x) (t.snd.snd ^^^ z) *
                ObeliskPairing.SignOdd.SignOdd.kap t.snd.fst t.snd.snd (t.snd.fst ^^^ x) (t.snd.snd ^^^ z)))
  (ρ : ObeliskPairing.SignOdd.SignOdd.State) (x z : ObeliskPairing.SignOdd.SignOdd.L) :
  χ x z * ObeliskPairing.SignOdd.SignOdd.step H ρ x z =
    ε * ObeliskPairing.SignOdd.SignOdd.step H (ObeliskPairing.SignOdd.SignOdd.Sg χ ρ) x z
-/
#guard_msgs in
#check ObeliskPairing.SignOdd.SignOdd.step_sign

/--
info: 'ObeliskPairing.SignOdd.SignOdd.read_odd' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskPairing.SignOdd.SignOdd.read_odd

/--
info: ObeliskPairing.SignOdd.SignOdd.read_odd (χ : ObeliskPairing.SignOdd.SignOdd.L → ObeliskPairing.SignOdd.SignOdd.L → Int)
  (O : List ObeliskPairing.SignOdd.SignOdd.Term)
  (hO : ∀ (t : ObeliskPairing.SignOdd.SignOdd.Term), t ∈ O → χ t.snd.fst t.snd.snd = -1)
  (ρ : ObeliskPairing.SignOdd.SignOdd.State) :
  ObeliskPairing.SignOdd.SignOdd.read O (ObeliskPairing.SignOdd.SignOdd.Sg χ ρ) =
    -ObeliskPairing.SignOdd.SignOdd.read O ρ
-/
#guard_msgs in
#check ObeliskPairing.SignOdd.SignOdd.read_odd

/--
info: def ObeliskPairing.SignOdd.SignOdd.chi : ObeliskPairing.SignOdd.SignOdd.L →
  ObeliskPairing.SignOdd.SignOdd.L → ObeliskPairing.SignOdd.SignOdd.L → ObeliskPairing.SignOdd.SignOdd.L → Int :=
fun (u v x z : ObeliskPairing.SignOdd.SignOdd.L) =>
  ObeliskPairing.SignOdd.SignOdd.sgn (ObeliskPairing.SignOdd.SignOdd.dot u x ^^ ObeliskPairing.SignOdd.SignOdd.dot v z)
-/
#guard_msgs in
#print ObeliskPairing.SignOdd.SignOdd.chi

/--
info: 'ObeliskPairing.SignOdd.SignOdd.chi_mul' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ObeliskPairing.SignOdd.SignOdd.chi_mul

/--
info: ObeliskPairing.SignOdd.SignOdd.chi_mul (u v a b x z : ObeliskPairing.SignOdd.SignOdd.L) :
  ObeliskPairing.SignOdd.SignOdd.chi u v (a ^^^ x) (b ^^^ z) =
    ObeliskPairing.SignOdd.SignOdd.chi u v a b * ObeliskPairing.SignOdd.SignOdd.chi u v x z
-/
#guard_msgs in
#check ObeliskPairing.SignOdd.SignOdd.chi_mul

/--
info: 'ObeliskPairing.SignOdd.SignOdd.chi_hH' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ObeliskPairing.SignOdd.SignOdd.chi_hH

/--
info: ObeliskPairing.SignOdd.SignOdd.chi_hH (u v : ObeliskPairing.SignOdd.SignOdd.L)
  (H : List ObeliskPairing.SignOdd.SignOdd.Term)
  (hH :
    ∀ (t : ObeliskPairing.SignOdd.SignOdd.Term), t ∈ H → ObeliskPairing.SignOdd.SignOdd.chi u v t.snd.fst t.snd.snd = 1)
  (t : ObeliskPairing.SignOdd.SignOdd.Term) :
  t ∈ H →
    ∀ (x z : ObeliskPairing.SignOdd.SignOdd.L),
      ObeliskPairing.SignOdd.SignOdd.chi u v x z *
          ObeliskPairing.SignOdd.SignOdd.kap t.snd.fst t.snd.snd (t.snd.fst ^^^ x) (t.snd.snd ^^^ z) =
        1 *
          (ObeliskPairing.SignOdd.SignOdd.chi u v (t.snd.fst ^^^ x) (t.snd.snd ^^^ z) *
            ObeliskPairing.SignOdd.SignOdd.kap t.snd.fst t.snd.snd (t.snd.fst ^^^ x) (t.snd.snd ^^^ z))
-/
#guard_msgs in
#check ObeliskPairing.SignOdd.SignOdd.chi_hH

/--
info: @[reducible] def ObeliskPairing.SignOdd.SignOdd.fixedBy : (ObeliskPairing.SignOdd.SignOdd.L →
    ObeliskPairing.SignOdd.SignOdd.L → Int) →
  ObeliskPairing.SignOdd.SignOdd.State → Prop :=
fun (χ : ObeliskPairing.SignOdd.SignOdd.L → ObeliskPairing.SignOdd.SignOdd.L → Int)
    (ρ : ObeliskPairing.SignOdd.SignOdd.State) =>
  ∀ (x z : ObeliskPairing.SignOdd.SignOdd.L), χ x z * ρ x z = ρ x z
-/
#guard_msgs in
#print ObeliskPairing.SignOdd.SignOdd.fixedBy

/--
info: 'ObeliskPairing.SignOdd.SignOdd.chi_odd_transcript' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskPairing.SignOdd.SignOdd.chi_odd_transcript

/--
info: ObeliskPairing.SignOdd.SignOdd.chi_odd_transcript (u v : ObeliskPairing.SignOdd.SignOdd.L)
  (H O : List ObeliskPairing.SignOdd.SignOdd.Term) (D ρ : ObeliskPairing.SignOdd.SignOdd.State)
  (hH :
    ∀ (t : ObeliskPairing.SignOdd.SignOdd.Term), t ∈ H → ObeliskPairing.SignOdd.SignOdd.chi u v t.snd.fst t.snd.snd = 1)
  (hO :
    ∀ (t : ObeliskPairing.SignOdd.SignOdd.Term),
      t ∈ O → ObeliskPairing.SignOdd.SignOdd.chi u v t.snd.fst t.snd.snd = -1)
  (hD : ObeliskPairing.SignOdd.SignOdd.fixedBy (ObeliskPairing.SignOdd.SignOdd.chi u v) D)
  (hρ : ObeliskPairing.SignOdd.SignOdd.fixedBy (ObeliskPairing.SignOdd.SignOdd.chi u v) ρ) (us : List Int) :
  ObeliskPairing.SignOdd.SignOdd.read O ((ObeliskPairing.SignOdd.SignOdd.sys H O D).run ρ us) = 0
-/
#guard_msgs in
#check ObeliskPairing.SignOdd.SignOdd.chi_odd_transcript

/--
info: def ObeliskPairing.SignOdd.SignOdd.tau : ObeliskPairing.SignOdd.SignOdd.L → ObeliskPairing.SignOdd.SignOdd.L → Int :=
fun (x z : ObeliskPairing.SignOdd.SignOdd.L) =>
  ObeliskPairing.SignOdd.SignOdd.sgn (ObeliskPairing.SignOdd.SignOdd.dot x z)
-/
#guard_msgs in
#print ObeliskPairing.SignOdd.SignOdd.tau

/--
info: 'ObeliskPairing.SignOdd.SignOdd.tau_kap'' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ObeliskPairing.SignOdd.SignOdd.tau_kap'

/--
info: ObeliskPairing.SignOdd.SignOdd.tau_kap' (a b x z : ObeliskPairing.SignOdd.SignOdd.L) :
  ObeliskPairing.SignOdd.SignOdd.tau (a ^^^ x) (b ^^^ z) * ObeliskPairing.SignOdd.SignOdd.kap a b x z =
    -(ObeliskPairing.SignOdd.SignOdd.tau a b * ObeliskPairing.SignOdd.SignOdd.tau x z *
        ObeliskPairing.SignOdd.SignOdd.kap a b x z)
-/
#guard_msgs in
#check ObeliskPairing.SignOdd.SignOdd.tau_kap'

/--
info: 'ObeliskPairing.SignOdd.SignOdd.tau_kap' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ObeliskPairing.SignOdd.SignOdd.tau_kap

/--
info: ObeliskPairing.SignOdd.SignOdd.tau_kap (a b x z : ObeliskPairing.SignOdd.SignOdd.L) :
  ObeliskPairing.SignOdd.SignOdd.tau x z * ObeliskPairing.SignOdd.SignOdd.kap a b (a ^^^ x) (b ^^^ z) =
    -(ObeliskPairing.SignOdd.SignOdd.tau a b *
        (ObeliskPairing.SignOdd.SignOdd.tau (a ^^^ x) (b ^^^ z) *
          ObeliskPairing.SignOdd.SignOdd.kap a b (a ^^^ x) (b ^^^ z)))
-/
#guard_msgs in
#check ObeliskPairing.SignOdd.SignOdd.tau_kap

/--
info: 'ObeliskPairing.SignOdd.SignOdd.tau_hH' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ObeliskPairing.SignOdd.SignOdd.tau_hH

/--
info: ObeliskPairing.SignOdd.SignOdd.tau_hH (H : List ObeliskPairing.SignOdd.SignOdd.Term)
  (hH : ∀ (t : ObeliskPairing.SignOdd.SignOdd.Term), t ∈ H → ObeliskPairing.SignOdd.SignOdd.tau t.snd.fst t.snd.snd = 1)
  (t : ObeliskPairing.SignOdd.SignOdd.Term) :
  t ∈ H →
    ∀ (x z : ObeliskPairing.SignOdd.SignOdd.L),
      ObeliskPairing.SignOdd.SignOdd.tau x z *
          ObeliskPairing.SignOdd.SignOdd.kap t.snd.fst t.snd.snd (t.snd.fst ^^^ x) (t.snd.snd ^^^ z) =
        -1 *
          (ObeliskPairing.SignOdd.SignOdd.tau (t.snd.fst ^^^ x) (t.snd.snd ^^^ z) *
            ObeliskPairing.SignOdd.SignOdd.kap t.snd.fst t.snd.snd (t.snd.fst ^^^ x) (t.snd.snd ^^^ z))
-/
#guard_msgs in
#check ObeliskPairing.SignOdd.SignOdd.tau_hH

/--
info: def ObeliskPairing.SignOdd.SignOdd.it : List ObeliskPairing.SignOdd.SignOdd.Term →
  Nat → ObeliskPairing.SignOdd.SignOdd.State → ObeliskPairing.SignOdd.SignOdd.State :=
fun (H : List ObeliskPairing.SignOdd.SignOdd.Term) (x : Nat) (x_1 : ObeliskPairing.SignOdd.SignOdd.State) =>
  Nat.brecOn (motive := fun (x : Nat) => ObeliskPairing.SignOdd.SignOdd.State → ObeliskPairing.SignOdd.SignOdd.State) x
    (ObeliskPairing.SignOdd.SignOdd.it._f H) x_1
-/
#guard_msgs in
#print ObeliskPairing.SignOdd.SignOdd.it

/--
info: def ObeliskPairing.SignOdd.SignOdd.tr : List ObeliskPairing.SignOdd.SignOdd.Term →
  List ObeliskPairing.SignOdd.SignOdd.Term → ObeliskPairing.SignOdd.SignOdd.State → Nat → Int :=
fun (H O : List ObeliskPairing.SignOdd.SignOdd.Term) (ρ : ObeliskPairing.SignOdd.SignOdd.State) (k : Nat) =>
  ObeliskPairing.SignOdd.SignOdd.read O (ObeliskPairing.SignOdd.SignOdd.it H k ρ)
-/
#guard_msgs in
#print ObeliskPairing.SignOdd.SignOdd.tr

/--
info: def ObeliskPairing.SignOdd.SignOdd.Eig : (ObeliskPairing.SignOdd.SignOdd.L → ObeliskPairing.SignOdd.SignOdd.L → Int) →
  Int → ObeliskPairing.SignOdd.SignOdd.State → Prop :=
fun (χ : ObeliskPairing.SignOdd.SignOdd.L → ObeliskPairing.SignOdd.SignOdd.L → Int) (s : Int)
    (ρ : ObeliskPairing.SignOdd.SignOdd.State) =>
  ∀ (x z : ObeliskPairing.SignOdd.SignOdd.L), χ x z * ρ x z = s * ρ x z
-/
#guard_msgs in
#print ObeliskPairing.SignOdd.SignOdd.Eig

/--
info: 'ObeliskPairing.SignOdd.SignOdd.step_smul' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskPairing.SignOdd.SignOdd.step_smul

/--
info: ObeliskPairing.SignOdd.SignOdd.step_smul (H : List ObeliskPairing.SignOdd.SignOdd.Term) (s : Int)
  (ρ : ObeliskPairing.SignOdd.SignOdd.State) (x z : ObeliskPairing.SignOdd.SignOdd.L) :
  ObeliskPairing.SignOdd.SignOdd.step H (fun (x z : ObeliskPairing.SignOdd.SignOdd.L) => s * ρ x z) x z =
    s * ObeliskPairing.SignOdd.SignOdd.step H ρ x z
-/
#guard_msgs in
#check ObeliskPairing.SignOdd.SignOdd.step_smul

/--
info: 'ObeliskPairing.SignOdd.SignOdd.step_eig' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskPairing.SignOdd.SignOdd.step_eig

/--
info: ObeliskPairing.SignOdd.SignOdd.step_eig (χ : ObeliskPairing.SignOdd.SignOdd.L → ObeliskPairing.SignOdd.SignOdd.L → Int)
  (ε : Int) (H : List ObeliskPairing.SignOdd.SignOdd.Term)
  (hH :
    ∀ (t : ObeliskPairing.SignOdd.SignOdd.Term),
      t ∈ H →
        ∀ (x z : ObeliskPairing.SignOdd.SignOdd.L),
          χ x z * ObeliskPairing.SignOdd.SignOdd.kap t.snd.fst t.snd.snd (t.snd.fst ^^^ x) (t.snd.snd ^^^ z) =
            ε *
              (χ (t.snd.fst ^^^ x) (t.snd.snd ^^^ z) *
                ObeliskPairing.SignOdd.SignOdd.kap t.snd.fst t.snd.snd (t.snd.fst ^^^ x) (t.snd.snd ^^^ z)))
  (s : Int) (ρ : ObeliskPairing.SignOdd.SignOdd.State) (hρ : ObeliskPairing.SignOdd.SignOdd.Eig χ s ρ) :
  ObeliskPairing.SignOdd.SignOdd.Eig χ (ε * s) (ObeliskPairing.SignOdd.SignOdd.step H ρ)
-/
#guard_msgs in
#check ObeliskPairing.SignOdd.SignOdd.step_eig

/--
info: 'ObeliskPairing.SignOdd.SignOdd.it_eig' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskPairing.SignOdd.SignOdd.it_eig

/--
info: ObeliskPairing.SignOdd.SignOdd.it_eig (χ : ObeliskPairing.SignOdd.SignOdd.L → ObeliskPairing.SignOdd.SignOdd.L → Int)
  (ε : Int) (H : List ObeliskPairing.SignOdd.SignOdd.Term)
  (hH :
    ∀ (t : ObeliskPairing.SignOdd.SignOdd.Term),
      t ∈ H →
        ∀ (x z : ObeliskPairing.SignOdd.SignOdd.L),
          χ x z * ObeliskPairing.SignOdd.SignOdd.kap t.snd.fst t.snd.snd (t.snd.fst ^^^ x) (t.snd.snd ^^^ z) =
            ε *
              (χ (t.snd.fst ^^^ x) (t.snd.snd ^^^ z) *
                ObeliskPairing.SignOdd.SignOdd.kap t.snd.fst t.snd.snd (t.snd.fst ^^^ x) (t.snd.snd ^^^ z)))
  (s : Int) (ρ : ObeliskPairing.SignOdd.SignOdd.State) (hρ : ObeliskPairing.SignOdd.SignOdd.Eig χ s ρ) (k : Nat) :
  ObeliskPairing.SignOdd.SignOdd.Eig χ (ε ^ k * s) (ObeliskPairing.SignOdd.SignOdd.it H k ρ)
-/
#guard_msgs in
#check ObeliskPairing.SignOdd.SignOdd.it_eig

/--
info: 'ObeliskPairing.SignOdd.SignOdd.read_zero_of_eig' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskPairing.SignOdd.SignOdd.read_zero_of_eig

/--
info: ObeliskPairing.SignOdd.SignOdd.read_zero_of_eig
  (χ : ObeliskPairing.SignOdd.SignOdd.L → ObeliskPairing.SignOdd.SignOdd.L → Int)
  (O : List ObeliskPairing.SignOdd.SignOdd.Term) (η s : Int) (ρ : ObeliskPairing.SignOdd.SignOdd.State)
  (hO : ∀ (t : ObeliskPairing.SignOdd.SignOdd.Term), t ∈ O → χ t.snd.fst t.snd.snd = η)
  (hρ : ObeliskPairing.SignOdd.SignOdd.Eig χ s ρ) (hη : η = 1 ∨ η = -1) (hs : s = 1 ∨ s = -1) (hne : η ≠ s) :
  ObeliskPairing.SignOdd.SignOdd.read O ρ = 0
-/
#guard_msgs in
#check ObeliskPairing.SignOdd.SignOdd.read_zero_of_eig

/--
info: 'ObeliskPairing.SignOdd.SignOdd.neg_one_pow' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskPairing.SignOdd.SignOdd.neg_one_pow

/--
info: ObeliskPairing.SignOdd.SignOdd.neg_one_pow (k : Nat) : (-1) ^ k = 1 ∧ k % 2 = 0 ∨ (-1) ^ k = -1 ∧ k % 2 = 1
-/
#guard_msgs in
#check ObeliskPairing.SignOdd.SignOdd.neg_one_pow

/--
info: 'ObeliskPairing.SignOdd.SignOdd.transpose_odd_zero' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskPairing.SignOdd.SignOdd.transpose_odd_zero

/--
info: ObeliskPairing.SignOdd.SignOdd.transpose_odd_zero (H O : List ObeliskPairing.SignOdd.SignOdd.Term)
  (ρ : ObeliskPairing.SignOdd.SignOdd.State)
  (hH : ∀ (t : ObeliskPairing.SignOdd.SignOdd.Term), t ∈ H → ObeliskPairing.SignOdd.SignOdd.tau t.snd.fst t.snd.snd = 1)
  (hO : ∀ (t : ObeliskPairing.SignOdd.SignOdd.Term), t ∈ O → ObeliskPairing.SignOdd.SignOdd.tau t.snd.fst t.snd.snd = 1)
  (hρ : ObeliskPairing.SignOdd.SignOdd.fixedBy ObeliskPairing.SignOdd.SignOdd.tau ρ) (k : Nat) (hk : k % 2 = 1) :
  ObeliskPairing.SignOdd.SignOdd.tr H O ρ k = 0
-/
#guard_msgs in
#check ObeliskPairing.SignOdd.SignOdd.transpose_odd_zero

/--
info: 'ObeliskPairing.SignOdd.SignOdd.transpose_even_zero' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskPairing.SignOdd.SignOdd.transpose_even_zero

/--
info: ObeliskPairing.SignOdd.SignOdd.transpose_even_zero (H O : List ObeliskPairing.SignOdd.SignOdd.Term)
  (ρ : ObeliskPairing.SignOdd.SignOdd.State)
  (hH : ∀ (t : ObeliskPairing.SignOdd.SignOdd.Term), t ∈ H → ObeliskPairing.SignOdd.SignOdd.tau t.snd.fst t.snd.snd = 1)
  (hO :
    ∀ (t : ObeliskPairing.SignOdd.SignOdd.Term), t ∈ O → ObeliskPairing.SignOdd.SignOdd.tau t.snd.fst t.snd.snd = -1)
  (hρ : ObeliskPairing.SignOdd.SignOdd.fixedBy ObeliskPairing.SignOdd.SignOdd.tau ρ) (k : Nat) (hk : k % 2 = 0) :
  ObeliskPairing.SignOdd.SignOdd.tr H O ρ k = 0
-/
#guard_msgs in
#check ObeliskPairing.SignOdd.SignOdd.transpose_even_zero

/--
info: def ObeliskPairing.SignOdd.SignOdd.exH : List ObeliskPairing.SignOdd.SignOdd.L →
  List ObeliskPairing.SignOdd.SignOdd.Term :=
fun (ms : List ObeliskPairing.SignOdd.SignOdd.L) => List.flatMap ObeliskPairing.SignOdd.SignOdd.swap2 ms
-/
#guard_msgs in
#print ObeliskPairing.SignOdd.SignOdd.exH

/--
info: 'ObeliskPairing.SignOdd.SignOdd.swap2_chars' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ObeliskPairing.SignOdd.SignOdd.swap2_chars

/--
info: ObeliskPairing.SignOdd.SignOdd.swap2_chars (m : ObeliskPairing.SignOdd.SignOdd.L) :
  ObeliskPairing.SignOdd.SignOdd.dot 15 m = false →
    ∀ (t : ObeliskPairing.SignOdd.SignOdd.Term),
      t ∈ ObeliskPairing.SignOdd.SignOdd.swap2 m →
        ObeliskPairing.SignOdd.SignOdd.chi 15 0 t.snd.fst t.snd.snd = 1 ∧
          ObeliskPairing.SignOdd.SignOdd.chi 0 15 t.snd.fst t.snd.snd = 1
-/
#guard_msgs in
#check ObeliskPairing.SignOdd.SignOdd.swap2_chars

/--
info: 'ObeliskPairing.SignOdd.SignOdd.exH_fixed' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskPairing.SignOdd.SignOdd.exH_fixed

/--
info: ObeliskPairing.SignOdd.SignOdd.exH_fixed (ms : List ObeliskPairing.SignOdd.SignOdd.L)
  (hms : ∀ (m : ObeliskPairing.SignOdd.SignOdd.L), m ∈ ms → ObeliskPairing.SignOdd.SignOdd.dot 15 m = false)
  (t : ObeliskPairing.SignOdd.SignOdd.Term) :
  t ∈ ObeliskPairing.SignOdd.SignOdd.exH ms →
    ObeliskPairing.SignOdd.SignOdd.chi 15 0 t.snd.fst t.snd.snd = 1 ∧
      ObeliskPairing.SignOdd.SignOdd.chi 0 15 t.snd.fst t.snd.snd = 1
-/
#guard_msgs in
#check ObeliskPairing.SignOdd.SignOdd.exH_fixed

/--
info: 'ObeliskPairing.SignOdd.SignOdd.rA_fixed' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ObeliskPairing.SignOdd.SignOdd.rA_fixed

/--
info: ObeliskPairing.SignOdd.SignOdd.rA_fixed :
  ObeliskPairing.SignOdd.SignOdd.fixedBy (ObeliskPairing.SignOdd.SignOdd.chi 15 0) ObeliskPairing.SignOdd.SignOdd.rA ∧
    ObeliskPairing.SignOdd.SignOdd.fixedBy (ObeliskPairing.SignOdd.SignOdd.chi 0 15) ObeliskPairing.SignOdd.SignOdd.rA ∧
      ObeliskPairing.SignOdd.SignOdd.fixedBy ObeliskPairing.SignOdd.SignOdd.tau ObeliskPairing.SignOdd.SignOdd.rA
-/
#guard_msgs in
#check ObeliskPairing.SignOdd.SignOdd.rA_fixed

/--
info: 'ObeliskPairing.SignOdd.SignOdd.rB_fixed' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ObeliskPairing.SignOdd.SignOdd.rB_fixed

/--
info: ObeliskPairing.SignOdd.SignOdd.rB_fixed :
  ObeliskPairing.SignOdd.SignOdd.fixedBy (ObeliskPairing.SignOdd.SignOdd.chi 15 0) ObeliskPairing.SignOdd.SignOdd.rB ∧
    ObeliskPairing.SignOdd.SignOdd.fixedBy (ObeliskPairing.SignOdd.SignOdd.chi 0 15) ObeliskPairing.SignOdd.SignOdd.rB ∧
      ObeliskPairing.SignOdd.SignOdd.fixedBy ObeliskPairing.SignOdd.SignOdd.tau ObeliskPairing.SignOdd.SignOdd.rB
-/
#guard_msgs in
#check ObeliskPairing.SignOdd.SignOdd.rB_fixed

/--
info: 'ObeliskPairing.SignOdd.SignOdd.rC_fixed' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ObeliskPairing.SignOdd.SignOdd.rC_fixed

/--
info: ObeliskPairing.SignOdd.SignOdd.rC_fixed :
  ObeliskPairing.SignOdd.SignOdd.fixedBy (ObeliskPairing.SignOdd.SignOdd.chi 15 0) ObeliskPairing.SignOdd.SignOdd.rC ∧
    ObeliskPairing.SignOdd.SignOdd.fixedBy (ObeliskPairing.SignOdd.SignOdd.chi 0 15) ObeliskPairing.SignOdd.SignOdd.rC ∧
      ObeliskPairing.SignOdd.SignOdd.fixedBy ObeliskPairing.SignOdd.SignOdd.tau ObeliskPairing.SignOdd.SignOdd.rC
-/
#guard_msgs in
#check ObeliskPairing.SignOdd.SignOdd.rC_fixed

/--
info: 'ObeliskPairing.SignOdd.SignOdd.pairing_fixed' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ObeliskPairing.SignOdd.SignOdd.pairing_fixed

/--
info: ObeliskPairing.SignOdd.SignOdd.pairing_fixed (ρ : ObeliskPairing.SignOdd.SignOdd.State)
  (hρ :
    ρ = ObeliskPairing.SignOdd.SignOdd.rA ∨
      ρ = ObeliskPairing.SignOdd.SignOdd.rB ∨ ρ = ObeliskPairing.SignOdd.SignOdd.rC) :
  ObeliskPairing.SignOdd.SignOdd.fixedBy (ObeliskPairing.SignOdd.SignOdd.chi 15 0) ρ ∧
    ObeliskPairing.SignOdd.SignOdd.fixedBy (ObeliskPairing.SignOdd.SignOdd.chi 0 15) ρ ∧
      ObeliskPairing.SignOdd.SignOdd.fixedBy ObeliskPairing.SignOdd.SignOdd.tau ρ
-/
#guard_msgs in
#check ObeliskPairing.SignOdd.SignOdd.pairing_fixed

/--
info: 'ObeliskPairing.SignOdd.SignOdd.ports_odd' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ObeliskPairing.SignOdd.SignOdd.ports_odd

/--
info: ObeliskPairing.SignOdd.SignOdd.ports_odd :
  (∀ (t : ObeliskPairing.SignOdd.SignOdd.Term),
      t ∈ ObeliskPairing.SignOdd.SignOdd.portX0 → ObeliskPairing.SignOdd.SignOdd.chi 15 0 t.snd.fst t.snd.snd = -1) ∧
    (∀ (t : ObeliskPairing.SignOdd.SignOdd.Term),
        t ∈ ObeliskPairing.SignOdd.SignOdd.portW0 → ObeliskPairing.SignOdd.SignOdd.chi 15 0 t.snd.fst t.snd.snd = -1) ∧
      ∀ (t : ObeliskPairing.SignOdd.SignOdd.Term),
        t ∈ ObeliskPairing.SignOdd.SignOdd.portZ0 → ObeliskPairing.SignOdd.SignOdd.chi 0 15 t.snd.fst t.snd.snd = -1
-/
#guard_msgs in
#check ObeliskPairing.SignOdd.SignOdd.ports_odd

/--
info: 'ObeliskPairing.SignOdd.SignOdd.exchange_blind' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskPairing.SignOdd.SignOdd.exchange_blind

/--
info: ObeliskPairing.SignOdd.SignOdd.exchange_blind (ms : List ObeliskPairing.SignOdd.SignOdd.L)
  (hms : ∀ (m : ObeliskPairing.SignOdd.SignOdd.L), m ∈ ms → ObeliskPairing.SignOdd.SignOdd.dot 15 m = false)
  (ρ : ObeliskPairing.SignOdd.SignOdd.State)
  (hρ :
    ρ = ObeliskPairing.SignOdd.SignOdd.rA ∨
      ρ = ObeliskPairing.SignOdd.SignOdd.rB ∨ ρ = ObeliskPairing.SignOdd.SignOdd.rC)
  (D : ObeliskPairing.SignOdd.SignOdd.State)
  (hD :
    ObeliskPairing.SignOdd.SignOdd.fixedBy (ObeliskPairing.SignOdd.SignOdd.chi 15 0) D ∧
      ObeliskPairing.SignOdd.SignOdd.fixedBy (ObeliskPairing.SignOdd.SignOdd.chi 0 15) D)
  (us : List Int) :
  ObeliskPairing.SignOdd.SignOdd.read ObeliskPairing.SignOdd.SignOdd.portX0
        ((ObeliskPairing.SignOdd.SignOdd.sys (ObeliskPairing.SignOdd.SignOdd.exH ms)
              ObeliskPairing.SignOdd.SignOdd.portX0 D).run
          ρ us) =
      0 ∧
    ObeliskPairing.SignOdd.SignOdd.read ObeliskPairing.SignOdd.SignOdd.portW0
          ((ObeliskPairing.SignOdd.SignOdd.sys (ObeliskPairing.SignOdd.SignOdd.exH ms)
                ObeliskPairing.SignOdd.SignOdd.portW0 D).run
            ρ us) =
        0 ∧
      ObeliskPairing.SignOdd.SignOdd.read ObeliskPairing.SignOdd.SignOdd.portZ0
          ((ObeliskPairing.SignOdd.SignOdd.sys (ObeliskPairing.SignOdd.SignOdd.exH ms)
                ObeliskPairing.SignOdd.SignOdd.portZ0 D).run
            ρ us) =
        0
-/
#guard_msgs in
#check ObeliskPairing.SignOdd.SignOdd.exchange_blind

/--
info: def ObeliskPairing.SignOdd.SignOdd.ZSW12 : List ObeliskPairing.SignOdd.SignOdd.Term :=
[(1, 0, 1), (1, 6, 1), (-1, 6, 7), (1, 0, 7)]
-/
#guard_msgs in
#print ObeliskPairing.SignOdd.SignOdd.ZSW12

/--
info: def ObeliskPairing.SignOdd.SignOdd.Hcoup : List ObeliskPairing.SignOdd.SignOdd.Term :=
ObeliskPairing.SignOdd.SignOdd.ZSW12 ++ ObeliskPairing.SignOdd.SignOdd.swap2 3 ++ ObeliskPairing.SignOdd.SignOdd.Zq 2
-/
#guard_msgs in
#print ObeliskPairing.SignOdd.SignOdd.Hcoup

/--
info: 'ObeliskPairing.SignOdd.SignOdd.Hcoup_fixed' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ObeliskPairing.SignOdd.SignOdd.Hcoup_fixed

/--
info: ObeliskPairing.SignOdd.SignOdd.Hcoup_fixed (t : ObeliskPairing.SignOdd.SignOdd.Term) :
  t ∈ ObeliskPairing.SignOdd.SignOdd.Hcoup → ObeliskPairing.SignOdd.SignOdd.chi 15 0 t.snd.fst t.snd.snd = 1
-/
#guard_msgs in
#check ObeliskPairing.SignOdd.SignOdd.Hcoup_fixed

/--
info: 'ObeliskPairing.SignOdd.SignOdd.coupling_blind' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskPairing.SignOdd.SignOdd.coupling_blind

/--
info: ObeliskPairing.SignOdd.SignOdd.coupling_blind (ρ : ObeliskPairing.SignOdd.SignOdd.State)
  (hρ :
    ρ = ObeliskPairing.SignOdd.SignOdd.rA ∨
      ρ = ObeliskPairing.SignOdd.SignOdd.rB ∨ ρ = ObeliskPairing.SignOdd.SignOdd.rC)
  (D : ObeliskPairing.SignOdd.SignOdd.State)
  (hD : ObeliskPairing.SignOdd.SignOdd.fixedBy (ObeliskPairing.SignOdd.SignOdd.chi 15 0) D) (us : List Int) :
  ObeliskPairing.SignOdd.SignOdd.read ObeliskPairing.SignOdd.SignOdd.portX0
        ((ObeliskPairing.SignOdd.SignOdd.sys ObeliskPairing.SignOdd.SignOdd.Hcoup ObeliskPairing.SignOdd.SignOdd.portX0
              D).run
          ρ us) =
      0 ∧
    ObeliskPairing.SignOdd.SignOdd.read ObeliskPairing.SignOdd.SignOdd.portW0
        ((ObeliskPairing.SignOdd.SignOdd.sys ObeliskPairing.SignOdd.SignOdd.Hcoup ObeliskPairing.SignOdd.SignOdd.portW0
              D).run
          ρ us) =
      0
-/
#guard_msgs in
#check ObeliskPairing.SignOdd.SignOdd.coupling_blind

/--
info: 'ObeliskPairing.SignOdd.SignOdd.zero_drive_fixed' does not depend on any axioms
-/
#guard_msgs in
#print axioms ObeliskPairing.SignOdd.SignOdd.zero_drive_fixed

/--
info: ObeliskPairing.SignOdd.SignOdd.zero_drive_fixed
  (χ : ObeliskPairing.SignOdd.SignOdd.L → ObeliskPairing.SignOdd.SignOdd.L → Int) :
  ObeliskPairing.SignOdd.SignOdd.fixedBy χ fun (x x_1 : ObeliskPairing.SignOdd.SignOdd.L) => 0
-/
#guard_msgs in
#check ObeliskPairing.SignOdd.SignOdd.zero_drive_fixed

/--
info: 'ObeliskPairing.SignOdd.SignOdd.exchange_port_moves' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ObeliskPairing.SignOdd.SignOdd.exchange_port_moves

/--
info: ObeliskPairing.SignOdd.SignOdd.exchange_port_moves :
  ¬∀ (x z : ObeliskPairing.SignOdd.SignOdd.L),
      ObeliskPairing.SignOdd.SignOdd.step (ObeliskPairing.SignOdd.SignOdd.exH [3, 5, 10, 12])
          (ObeliskPairing.SignOdd.SignOdd.ofList ObeliskPairing.SignOdd.SignOdd.portX0) x z =
        0
-/
#guard_msgs in
#check ObeliskPairing.SignOdd.SignOdd.exchange_port_moves

/--
info: 'ObeliskPairing.SignOdd.SignOdd.Hcoup_port_moves' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ObeliskPairing.SignOdd.SignOdd.Hcoup_port_moves

/--
info: ObeliskPairing.SignOdd.SignOdd.Hcoup_port_moves :
  ¬∀ (x z : ObeliskPairing.SignOdd.SignOdd.L),
      ObeliskPairing.SignOdd.SignOdd.step ObeliskPairing.SignOdd.SignOdd.Hcoup
          (ObeliskPairing.SignOdd.SignOdd.ofList ObeliskPairing.SignOdd.SignOdd.portX0) x z =
        0
-/
#guard_msgs in
#check ObeliskPairing.SignOdd.SignOdd.Hcoup_port_moves

/--
info: 'ObeliskPairing.SignOdd.SignOdd.Hcoup_Z0_sees' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ObeliskPairing.SignOdd.SignOdd.Hcoup_Z0_sees

/--
info: ObeliskPairing.SignOdd.SignOdd.Hcoup_Z0_sees :
  ObeliskPairing.SignOdd.SignOdd.tr ObeliskPairing.SignOdd.SignOdd.Hcoup ObeliskPairing.SignOdd.SignOdd.portZ0
        ObeliskPairing.SignOdd.SignOdd.rA 2 =
      0 ∧
    ObeliskPairing.SignOdd.SignOdd.tr ObeliskPairing.SignOdd.SignOdd.Hcoup ObeliskPairing.SignOdd.SignOdd.portZ0
        ObeliskPairing.SignOdd.SignOdd.rB 2 =
      8
-/
#guard_msgs in
#check ObeliskPairing.SignOdd.SignOdd.Hcoup_Z0_sees

/--
info: def ObeliskPairing.SignOdd.SignOdd.Hdep : List ObeliskPairing.SignOdd.SignOdd.Term :=
ObeliskPairing.SignOdd.SignOdd.swap2 3 ++ ObeliskPairing.SignOdd.SignOdd.Zq 2
-/
#guard_msgs in
#print ObeliskPairing.SignOdd.SignOdd.Hdep

/--
info: def ObeliskPairing.SignOdd.SignOdd.portX0W1 : List ObeliskPairing.SignOdd.SignOdd.Term :=
[(1, 3, 2)]
-/
#guard_msgs in
#print ObeliskPairing.SignOdd.SignOdd.portX0W1

/--
info: 'ObeliskPairing.SignOdd.SignOdd.Hdep_sym' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ObeliskPairing.SignOdd.SignOdd.Hdep_sym

/--
info: ObeliskPairing.SignOdd.SignOdd.Hdep_sym (t : ObeliskPairing.SignOdd.SignOdd.Term) :
  t ∈ ObeliskPairing.SignOdd.SignOdd.Hdep → ObeliskPairing.SignOdd.SignOdd.tau t.snd.fst t.snd.snd = 1
-/
#guard_msgs in
#check ObeliskPairing.SignOdd.SignOdd.Hdep_sym

/--
info: 'ObeliskPairing.SignOdd.SignOdd.Hcoup_sym' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ObeliskPairing.SignOdd.SignOdd.Hcoup_sym

/--
info: ObeliskPairing.SignOdd.SignOdd.Hcoup_sym (t : ObeliskPairing.SignOdd.SignOdd.Term) :
  t ∈ ObeliskPairing.SignOdd.SignOdd.Hcoup → ObeliskPairing.SignOdd.SignOdd.tau t.snd.fst t.snd.snd = 1
-/
#guard_msgs in
#check ObeliskPairing.SignOdd.SignOdd.Hcoup_sym

/--
info: 'ObeliskPairing.SignOdd.SignOdd.portZ0_sym' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ObeliskPairing.SignOdd.SignOdd.portZ0_sym

/--
info: ObeliskPairing.SignOdd.SignOdd.portZ0_sym (t : ObeliskPairing.SignOdd.SignOdd.Term) :
  t ∈ ObeliskPairing.SignOdd.SignOdd.portZ0 → ObeliskPairing.SignOdd.SignOdd.tau t.snd.fst t.snd.snd = 1
-/
#guard_msgs in
#check ObeliskPairing.SignOdd.SignOdd.portZ0_sym

/--
info: 'ObeliskPairing.SignOdd.SignOdd.portX0W1_anti' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ObeliskPairing.SignOdd.SignOdd.portX0W1_anti

/--
info: ObeliskPairing.SignOdd.SignOdd.portX0W1_anti (t : ObeliskPairing.SignOdd.SignOdd.Term) :
  t ∈ ObeliskPairing.SignOdd.SignOdd.portX0W1 → ObeliskPairing.SignOdd.SignOdd.tau t.snd.fst t.snd.snd = -1
-/
#guard_msgs in
#check ObeliskPairing.SignOdd.SignOdd.portX0W1_anti

/--
info: 'ObeliskPairing.SignOdd.SignOdd.Hdep_Z0_odd_zero' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskPairing.SignOdd.SignOdd.Hdep_Z0_odd_zero

/--
info: ObeliskPairing.SignOdd.SignOdd.Hdep_Z0_odd_zero (ρ : ObeliskPairing.SignOdd.SignOdd.State)
  (hρ :
    ρ = ObeliskPairing.SignOdd.SignOdd.rA ∨
      ρ = ObeliskPairing.SignOdd.SignOdd.rB ∨ ρ = ObeliskPairing.SignOdd.SignOdd.rC)
  (k : Nat) (hk : k % 2 = 1) :
  ObeliskPairing.SignOdd.SignOdd.tr ObeliskPairing.SignOdd.SignOdd.Hdep ObeliskPairing.SignOdd.SignOdd.portZ0 ρ k = 0
-/
#guard_msgs in
#check ObeliskPairing.SignOdd.SignOdd.Hdep_Z0_odd_zero

/--
info: 'ObeliskPairing.SignOdd.SignOdd.Hdep_X0W1_even_zero' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskPairing.SignOdd.SignOdd.Hdep_X0W1_even_zero

/--
info: ObeliskPairing.SignOdd.SignOdd.Hdep_X0W1_even_zero (ρ : ObeliskPairing.SignOdd.SignOdd.State)
  (hρ :
    ρ = ObeliskPairing.SignOdd.SignOdd.rA ∨
      ρ = ObeliskPairing.SignOdd.SignOdd.rB ∨ ρ = ObeliskPairing.SignOdd.SignOdd.rC)
  (k : Nat) (hk : k % 2 = 0) :
  ObeliskPairing.SignOdd.SignOdd.tr ObeliskPairing.SignOdd.SignOdd.Hdep ObeliskPairing.SignOdd.SignOdd.portX0W1 ρ k = 0
-/
#guard_msgs in
#check ObeliskPairing.SignOdd.SignOdd.Hdep_X0W1_even_zero

/--
info: 'ObeliskPairing.SignOdd.SignOdd.Hcoup_Z0_odd_zero' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskPairing.SignOdd.SignOdd.Hcoup_Z0_odd_zero

/--
info: ObeliskPairing.SignOdd.SignOdd.Hcoup_Z0_odd_zero (ρ : ObeliskPairing.SignOdd.SignOdd.State)
  (hρ :
    ρ = ObeliskPairing.SignOdd.SignOdd.rA ∨
      ρ = ObeliskPairing.SignOdd.SignOdd.rB ∨ ρ = ObeliskPairing.SignOdd.SignOdd.rC)
  (k : Nat) (hk : k % 2 = 1) :
  ObeliskPairing.SignOdd.SignOdd.tr ObeliskPairing.SignOdd.SignOdd.Hcoup ObeliskPairing.SignOdd.SignOdd.portZ0 ρ k = 0
-/
#guard_msgs in
#check ObeliskPairing.SignOdd.SignOdd.Hcoup_Z0_odd_zero

/--
info: 'ObeliskPairing.SignOdd.SignOdd.Hdep_survivors' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ObeliskPairing.SignOdd.SignOdd.Hdep_survivors

/--
info: ObeliskPairing.SignOdd.SignOdd.Hdep_survivors :
  ObeliskPairing.SignOdd.SignOdd.tr ObeliskPairing.SignOdd.SignOdd.Hdep ObeliskPairing.SignOdd.SignOdd.portZ0
        ObeliskPairing.SignOdd.SignOdd.rA 2 =
      -8 ∧
    ObeliskPairing.SignOdd.SignOdd.tr ObeliskPairing.SignOdd.SignOdd.Hdep ObeliskPairing.SignOdd.SignOdd.portX0W1
        ObeliskPairing.SignOdd.SignOdd.rA 1 =
      -2
-/
#guard_msgs in
#check ObeliskPairing.SignOdd.SignOdd.Hdep_survivors
