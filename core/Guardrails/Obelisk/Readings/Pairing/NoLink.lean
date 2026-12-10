import Obelisk.Readings.Pairing.NoLink

/-! # Guard entries for `Obelisk.Readings.Pairing.NoLink`. See `Guardrails.lean` for the rules. -/

set_option pp.funBinderTypes true
set_option pp.coercions.types true

/-! ## `Obelisk/Readings/Pairing/NoLink.lean` -/

/--
info: @[reducible] def ObeliskPairing.NoLink.NoLink.G : Type :=
Int × Int
-/
#guard_msgs in
#print ObeliskPairing.NoLink.NoLink.G

/--
info: def ObeliskPairing.NoLink.NoLink.gadd : ObeliskPairing.NoLink.NoLink.G →
  ObeliskPairing.NoLink.NoLink.G → ObeliskPairing.NoLink.NoLink.G :=
fun (a b : ObeliskPairing.NoLink.NoLink.G) => (a.fst + b.fst, a.snd + b.snd)
-/
#guard_msgs in
#print ObeliskPairing.NoLink.NoLink.gadd

/--
info: def ObeliskPairing.NoLink.NoLink.gmul : ObeliskPairing.NoLink.NoLink.G →
  ObeliskPairing.NoLink.NoLink.G → ObeliskPairing.NoLink.NoLink.G :=
fun (a b : ObeliskPairing.NoLink.NoLink.G) => (a.fst * b.fst - a.snd * b.snd, a.fst * b.snd + a.snd * b.fst)
-/
#guard_msgs in
#print ObeliskPairing.NoLink.NoLink.gmul

/--
info: def ObeliskPairing.NoLink.NoLink.gconj : ObeliskPairing.NoLink.NoLink.G → ObeliskPairing.NoLink.NoLink.G :=
fun (a : ObeliskPairing.NoLink.NoLink.G) => (a.fst, -a.snd)
-/
#guard_msgs in
#print ObeliskPairing.NoLink.NoLink.gconj

/--
info: def ObeliskPairing.NoLink.NoLink.gI : ObeliskPairing.NoLink.NoLink.G :=
(0, 1)
-/
#guard_msgs in
#print ObeliskPairing.NoLink.NoLink.gI

/--
info: def ObeliskPairing.NoLink.NoLink.gneg : ObeliskPairing.NoLink.NoLink.G → ObeliskPairing.NoLink.NoLink.G :=
fun (a : ObeliskPairing.NoLink.NoLink.G) => (-a.fst, -a.snd)
-/
#guard_msgs in
#print ObeliskPairing.NoLink.NoLink.gneg

/--
info: def ObeliskPairing.NoLink.NoLink.gsmul : ObeliskPairing.NoLink.NoLink.G →
  List ObeliskPairing.NoLink.NoLink.G → List ObeliskPairing.NoLink.NoLink.G :=
fun (c : ObeliskPairing.NoLink.NoLink.G) (v : List ObeliskPairing.NoLink.NoLink.G) =>
  List.map (ObeliskPairing.NoLink.NoLink.gmul c) v
-/
#guard_msgs in
#print ObeliskPairing.NoLink.NoLink.gsmul

/--
info: def ObeliskPairing.NoLink.NoLink.ip : List ObeliskPairing.NoLink.NoLink.G →
  List ObeliskPairing.NoLink.NoLink.G → ObeliskPairing.NoLink.NoLink.G :=
fun (x x_1 : List ObeliskPairing.NoLink.NoLink.G) =>
  List.brecOn (motive := fun (x : List ObeliskPairing.NoLink.NoLink.G) =>
    List ObeliskPairing.NoLink.NoLink.G → ObeliskPairing.NoLink.NoLink.G) x ObeliskPairing.NoLink.NoLink.ip._f x_1
-/
#guard_msgs in
#print ObeliskPairing.NoLink.NoLink.ip

/--
info: def ObeliskPairing.NoLink.NoLink.tpOf : {V : Type} → (V → V → ObeliskPairing.NoLink.NoLink.G) → V → V → Int :=
fun {V : Type} (ip' : V → V → ObeliskPairing.NoLink.NoLink.G) (u v : V) =>
  (ip' u v).fst * (ip' u v).fst + (ip' u v).snd * (ip' u v).snd
-/
#guard_msgs in
#print ObeliskPairing.NoLink.NoLink.tpOf

/--
info: def ObeliskPairing.NoLink.NoLink.nmOf : {V : Type} → (V → V → ObeliskPairing.NoLink.NoLink.G) → V → Int :=
fun {V : Type} (ip' : V → V → ObeliskPairing.NoLink.NoLink.G) (u : V) => (ip' u u).fst
-/
#guard_msgs in
#print ObeliskPairing.NoLink.NoLink.nmOf

/--
info: def ObeliskPairing.NoLink.NoLink.tp : List ObeliskPairing.NoLink.NoLink.G → List ObeliskPairing.NoLink.NoLink.G → Int :=
fun (u v : List ObeliskPairing.NoLink.NoLink.G) => ObeliskPairing.NoLink.NoLink.tpOf ObeliskPairing.NoLink.NoLink.ip u v
-/
#guard_msgs in
#print ObeliskPairing.NoLink.NoLink.tp

/--
info: def ObeliskPairing.NoLink.NoLink.nm : List ObeliskPairing.NoLink.NoLink.G → Int :=
fun (u : List ObeliskPairing.NoLink.NoLink.G) => ObeliskPairing.NoLink.NoLink.nmOf ObeliskPairing.NoLink.NoLink.ip u
-/
#guard_msgs in
#print ObeliskPairing.NoLink.NoLink.nm

/--
info: def ObeliskPairing.NoLink.NoLink.realV : List Int → List ObeliskPairing.NoLink.NoLink.G :=
fun (l : List Int) => List.map (fun (x : Int) => (x, 0)) l
-/
#guard_msgs in
#print ObeliskPairing.NoLink.NoLink.realV

/--
info: def ObeliskPairing.NoLink.NoLink.par : Nat → Nat → Bool :=
fun (x x_1 : Nat) => Nat.brecOn (motive := fun (x : Nat) => Nat → Bool) x ObeliskPairing.NoLink.NoLink.par._f x_1
-/
#guard_msgs in
#print ObeliskPairing.NoLink.NoLink.par

/--
info: def ObeliskPairing.NoLink.NoLink.cross : Nat → Nat → Nat → Bool :=
fun (x x_1 x_2 : Nat) =>
  Nat.brecOn (motive := fun (x : Nat) => Nat → Nat → Bool) x ObeliskPairing.NoLink.NoLink.cross._f x_1 x_2
-/
#guard_msgs in
#print ObeliskPairing.NoLink.NoLink.cross

/--
info: def ObeliskPairing.NoLink.NoLink.sgn : Bool → Int :=
fun (b : Bool) => if b = true then -1 else 1
-/
#guard_msgs in
#print ObeliskPairing.NoLink.NoLink.sgn

/--
info: @[reducible] def ObeliskPairing.NoLink.NoLink.MSt : Type :=
List (Int × Int × Nat)
-/
#guard_msgs in
#print ObeliskPairing.NoLink.NoLink.MSt

/--
info: def ObeliskPairing.NoLink.NoLink.gsum : List (Int × Int) → Int × Int :=
fun (l : List (Int × Int)) => ((List.map Prod.fst l).sum, (List.map Prod.snd l).sum)
-/
#guard_msgs in
#print ObeliskPairing.NoLink.NoLink.gsum

/--
info: def ObeliskPairing.NoLink.NoLink.coefC : ObeliskPairing.NoLink.NoLink.MSt → Nat → Int × Int :=
fun (ψ : ObeliskPairing.NoLink.NoLink.MSt) (L : Nat) =>
  ObeliskPairing.NoLink.NoLink.gsum
    (List.map (fun (t : Int × Int × Nat) => (t.fst, t.snd.fst))
      (List.filter (fun (t : Int × Int × Nat) => t.snd.snd == L) ψ))
-/
#guard_msgs in
#print ObeliskPairing.NoLink.NoLink.coefC

/--
info: def ObeliskPairing.NoLink.NoLink.ovl : Nat →
  ObeliskPairing.NoLink.NoLink.MSt → ObeliskPairing.NoLink.NoLink.MSt → Int × Int :=
fun (n : Nat) (ψ φ : ObeliskPairing.NoLink.NoLink.MSt) =>
  ObeliskPairing.NoLink.NoLink.gsum
    (List.map
      (fun (x : Int × Int × Nat) =>
        (ObeliskPairing.NoLink.NoLink.sgn (ObeliskPairing.NoLink.NoLink.cross n x.snd.snd x.snd.snd) *
            (x.fst * (ObeliskPairing.NoLink.NoLink.coefC φ x.snd.snd).fst -
              x.snd.fst * (ObeliskPairing.NoLink.NoLink.coefC φ x.snd.snd).snd),
          ObeliskPairing.NoLink.NoLink.sgn (ObeliskPairing.NoLink.NoLink.cross n x.snd.snd x.snd.snd) *
            (x.fst * (ObeliskPairing.NoLink.NoLink.coefC φ x.snd.snd).snd +
              x.snd.fst * (ObeliskPairing.NoLink.NoLink.coefC φ x.snd.snd).fst)))
      ψ)
-/
#guard_msgs in
#print ObeliskPairing.NoLink.NoLink.ovl

/--
info: def ObeliskPairing.NoLink.NoLink.A4 : ObeliskPairing.NoLink.NoLink.MSt :=
[(1, 0, 0), (0, 1, 3), (0, 1, 12), (-1, 0, 15)]
-/
#guard_msgs in
#print ObeliskPairing.NoLink.NoLink.A4

/--
info: def ObeliskPairing.NoLink.NoLink.B4 : ObeliskPairing.NoLink.NoLink.MSt :=
[(1, 0, 0), (0, 1, 5), (0, -1, 10), (-1, 0, 15)]
-/
#guard_msgs in
#print ObeliskPairing.NoLink.NoLink.B4

/--
info: def ObeliskPairing.NoLink.NoLink.C4 : ObeliskPairing.NoLink.NoLink.MSt :=
[(1, 0, 0), (0, 1, 6), (0, 1, 9), (-1, 0, 15)]
-/
#guard_msgs in
#print ObeliskPairing.NoLink.NoLink.C4

/--
info: 'ObeliskPairing.NoLink.NoLink.maj_density_half' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ObeliskPairing.NoLink.NoLink.maj_density_half

/--
info: ObeliskPairing.NoLink.NoLink.maj_density_half :
  ObeliskPairing.NoLink.NoLink.ovl 4 ObeliskPairing.NoLink.NoLink.A4 ObeliskPairing.NoLink.NoLink.A4 = (4, 0) ∧
    ObeliskPairing.NoLink.NoLink.ovl 4 ObeliskPairing.NoLink.NoLink.B4 ObeliskPairing.NoLink.NoLink.B4 = (4, 0) ∧
      ObeliskPairing.NoLink.NoLink.ovl 4 ObeliskPairing.NoLink.NoLink.C4 ObeliskPairing.NoLink.NoLink.C4 = (4, 0) ∧
        2 * (ObeliskPairing.NoLink.NoLink.ovl 4 ObeliskPairing.NoLink.NoLink.A4 ObeliskPairing.NoLink.NoLink.B4).fst =
            (ObeliskPairing.NoLink.NoLink.ovl 4 ObeliskPairing.NoLink.NoLink.A4 ObeliskPairing.NoLink.NoLink.A4).fst ∧
          2 * (ObeliskPairing.NoLink.NoLink.ovl 4 ObeliskPairing.NoLink.NoLink.A4 ObeliskPairing.NoLink.NoLink.C4).fst =
              (ObeliskPairing.NoLink.NoLink.ovl 4 ObeliskPairing.NoLink.NoLink.A4 ObeliskPairing.NoLink.NoLink.A4).fst ∧
            2 *
                (ObeliskPairing.NoLink.NoLink.ovl 4 ObeliskPairing.NoLink.NoLink.B4
                    ObeliskPairing.NoLink.NoLink.C4).fst =
              (ObeliskPairing.NoLink.NoLink.ovl 4 ObeliskPairing.NoLink.NoLink.B4 ObeliskPairing.NoLink.NoLink.B4).fst
-/
#guard_msgs in
#check ObeliskPairing.NoLink.NoLink.maj_density_half

/--
info: @[reducible] def ObeliskPairing.NoLink.NoLink.L : Type :=
Fin 16
-/
#guard_msgs in
#print ObeliskPairing.NoLink.NoLink.L

/--
info: @[reducible] def ObeliskPairing.NoLink.NoLink.State : Type :=
ObeliskPairing.NoLink.NoLink.L → ObeliskPairing.NoLink.NoLink.L → Int
-/
#guard_msgs in
#print ObeliskPairing.NoLink.NoLink.State

/--
info: @[reducible] def ObeliskPairing.NoLink.NoLink.Term : Type :=
Int × ObeliskPairing.NoLink.NoLink.L × ObeliskPairing.NoLink.NoLink.L
-/
#guard_msgs in
#print ObeliskPairing.NoLink.NoLink.Term

/--
info: def ObeliskPairing.NoLink.NoLink.dot : ObeliskPairing.NoLink.NoLink.L → ObeliskPairing.NoLink.NoLink.L → Bool :=
fun (a b : ObeliskPairing.NoLink.NoLink.L) =>
  have c := (↑a : Nat) &&& (↑b : Nat);
  c.testBit 0 ^^ c.testBit 1 ^^ c.testBit 2 ^^ c.testBit 3
-/
#guard_msgs in
#print ObeliskPairing.NoLink.NoLink.dot

/--
info: def ObeliskPairing.NoLink.NoLink.ofList : List ObeliskPairing.NoLink.NoLink.Term → ObeliskPairing.NoLink.NoLink.State :=
fun (T : List ObeliskPairing.NoLink.NoLink.Term) (x z : ObeliskPairing.NoLink.NoLink.L) =>
  (List.map (fun (t : ObeliskPairing.NoLink.NoLink.Term) => if t.snd.fst = x ∧ t.snd.snd = z then t.fst else 0) T).sum
-/
#guard_msgs in
#print ObeliskPairing.NoLink.NoLink.ofList

/--
info: def ObeliskPairing.NoLink.NoLink.LA : List ObeliskPairing.NoLink.NoLink.Term :=
[(1, 0, 0), (-1, 0, 3), (-1, 0, 12), (1, 0, 15), (-1, 3, 0), (1, 3, 3), (1, 3, 12), (-1, 3, 15), (-1, 12, 0),
  (1, 12, 3), (1, 12, 12), (-1, 12, 15), (1, 15, 0), (-1, 15, 3), (-1, 15, 12), (1, 15, 15)]
-/
#guard_msgs in
#print ObeliskPairing.NoLink.NoLink.LA

/--
info: def ObeliskPairing.NoLink.NoLink.LB : List ObeliskPairing.NoLink.NoLink.Term :=
[(1, 0, 0), (-1, 0, 5), (-1, 0, 10), (1, 0, 15), (-1, 5, 0), (1, 5, 5), (1, 5, 10), (-1, 5, 15), (-1, 10, 0),
  (1, 10, 5), (1, 10, 10), (-1, 10, 15), (1, 15, 0), (-1, 15, 5), (-1, 15, 10), (1, 15, 15)]
-/
#guard_msgs in
#print ObeliskPairing.NoLink.NoLink.LB

/--
info: def ObeliskPairing.NoLink.NoLink.LC : List ObeliskPairing.NoLink.NoLink.Term :=
[(1, 0, 0), (-1, 0, 6), (-1, 0, 9), (1, 0, 15), (-1, 6, 0), (1, 6, 6), (1, 6, 9), (-1, 6, 15), (-1, 9, 0), (1, 9, 6),
  (1, 9, 9), (-1, 9, 15), (1, 15, 0), (-1, 15, 6), (-1, 15, 9), (1, 15, 15)]
-/
#guard_msgs in
#print ObeliskPairing.NoLink.NoLink.LC

/--
info: def ObeliskPairing.NoLink.NoLink.ovlS : List ObeliskPairing.NoLink.NoLink.Term →
  List ObeliskPairing.NoLink.NoLink.Term → Int :=
fun (ψ φ : List ObeliskPairing.NoLink.NoLink.Term) =>
  (List.map
      (fun (t : ObeliskPairing.NoLink.NoLink.Term) =>
        t.fst * ObeliskPairing.NoLink.NoLink.ofList φ t.snd.fst t.snd.snd *
          ObeliskPairing.NoLink.NoLink.sgn (ObeliskPairing.NoLink.NoLink.dot t.snd.snd t.snd.fst))
      ψ).sum
-/
#guard_msgs in
#print ObeliskPairing.NoLink.NoLink.ovlS

/--
info: 'ObeliskPairing.NoLink.NoLink.singlet_density_quarter' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ObeliskPairing.NoLink.NoLink.singlet_density_quarter

/--
info: ObeliskPairing.NoLink.NoLink.singlet_density_quarter :
  ObeliskPairing.NoLink.NoLink.ovlS ObeliskPairing.NoLink.NoLink.LA ObeliskPairing.NoLink.NoLink.LA = 16 ∧
    ObeliskPairing.NoLink.NoLink.ovlS ObeliskPairing.NoLink.NoLink.LB ObeliskPairing.NoLink.NoLink.LB = 16 ∧
      ObeliskPairing.NoLink.NoLink.ovlS ObeliskPairing.NoLink.NoLink.LC ObeliskPairing.NoLink.NoLink.LC = 16 ∧
        4 * ObeliskPairing.NoLink.NoLink.ovlS ObeliskPairing.NoLink.NoLink.LA ObeliskPairing.NoLink.NoLink.LB = 16 ∧
          4 * ObeliskPairing.NoLink.NoLink.ovlS ObeliskPairing.NoLink.NoLink.LA ObeliskPairing.NoLink.NoLink.LC = 16 ∧
            4 * ObeliskPairing.NoLink.NoLink.ovlS ObeliskPairing.NoLink.NoLink.LB ObeliskPairing.NoLink.NoLink.LC = 16
-/
#guard_msgs in
#check ObeliskPairing.NoLink.NoLink.singlet_density_quarter

/--
info: def ObeliskPairing.NoLink.NoLink.aA : List ObeliskPairing.NoLink.NoLink.G :=
[(0, 0), (0, 0), (0, 0), (1, 0)]
-/
#guard_msgs in
#print ObeliskPairing.NoLink.NoLink.aA

/--
info: def ObeliskPairing.NoLink.NoLink.aB : List ObeliskPairing.NoLink.NoLink.G :=
[(1, 0), (0, 0), (0, 0), (0, 1)]
-/
#guard_msgs in
#print ObeliskPairing.NoLink.NoLink.aB

/--
info: def ObeliskPairing.NoLink.NoLink.aC : List ObeliskPairing.NoLink.NoLink.G :=
[(1, 0), (0, 0), (0, 0), (-1, 0)]
-/
#guard_msgs in
#print ObeliskPairing.NoLink.NoLink.aC

/--
info: def ObeliskPairing.NoLink.NoLink.gact : Nat →
  List ObeliskPairing.NoLink.NoLink.G → List ObeliskPairing.NoLink.NoLink.G :=
fun (i : Nat) (v : List ObeliskPairing.NoLink.NoLink.G) =>
  match i, v with
  | 0, [x0, x1, x2, x3] => [x2, x3, x0, x1]
  | 1, [x0, x1, x2, x3] =>
    [ObeliskPairing.NoLink.NoLink.gmul (ObeliskPairing.NoLink.NoLink.gneg ObeliskPairing.NoLink.NoLink.gI) x2,
      ObeliskPairing.NoLink.NoLink.gmul (ObeliskPairing.NoLink.NoLink.gneg ObeliskPairing.NoLink.NoLink.gI) x3,
      ObeliskPairing.NoLink.NoLink.gmul ObeliskPairing.NoLink.NoLink.gI x0,
      ObeliskPairing.NoLink.NoLink.gmul ObeliskPairing.NoLink.NoLink.gI x1]
  | 2, [x0, x1, x2, x3] => [x1, x0, ObeliskPairing.NoLink.NoLink.gneg x3, ObeliskPairing.NoLink.NoLink.gneg x2]
  | 3, [x0, x1, x2, x3] =>
    [ObeliskPairing.NoLink.NoLink.gmul (ObeliskPairing.NoLink.NoLink.gneg ObeliskPairing.NoLink.NoLink.gI) x1,
      ObeliskPairing.NoLink.NoLink.gmul ObeliskPairing.NoLink.NoLink.gI x0,
      ObeliskPairing.NoLink.NoLink.gmul ObeliskPairing.NoLink.NoLink.gI x3,
      ObeliskPairing.NoLink.NoLink.gmul (ObeliskPairing.NoLink.NoLink.gneg ObeliskPairing.NoLink.NoLink.gI) x2]
  | x, v => v
-/
#guard_msgs in
#print ObeliskPairing.NoLink.NoLink.gact

/--
info: def ObeliskPairing.NoLink.NoLink.gstr : Nat →
  List ObeliskPairing.NoLink.NoLink.G → List ObeliskPairing.NoLink.NoLink.G :=
fun (m : Nat) (v : List ObeliskPairing.NoLink.NoLink.G) =>
  List.foldr
    (fun (i : Nat) (acc : List ObeliskPairing.NoLink.NoLink.G) =>
      if m.testBit i = true then ObeliskPairing.NoLink.NoLink.gact i acc else acc)
    v (List.range 4)
-/
#guard_msgs in
#print ObeliskPairing.NoLink.NoLink.gstr

/--
info: def ObeliskPairing.NoLink.NoLink.e : Nat → List ObeliskPairing.NoLink.NoLink.G :=
fun (j : Nat) => List.map (fun (k : Nat) => if k = j then (1, 0) else (0, 0)) (List.range 4)
-/
#guard_msgs in
#print ObeliskPairing.NoLink.NoLink.e

/--
info: 'ObeliskPairing.NoLink.NoLink.jw_matches_cross' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ObeliskPairing.NoLink.NoLink.jw_matches_cross

/--
info: ObeliskPairing.NoLink.NoLink.jw_matches_cross (a b : Fin 16) (j : Fin 4) :
  ObeliskPairing.NoLink.NoLink.gstr (↑a : Nat)
      (ObeliskPairing.NoLink.NoLink.gstr (↑b : Nat) (ObeliskPairing.NoLink.NoLink.e (↑j : Nat))) =
    ObeliskPairing.NoLink.NoLink.gsmul
      (ObeliskPairing.NoLink.NoLink.sgn (ObeliskPairing.NoLink.NoLink.cross 4 (↑a : Nat) (↑b : Nat)), 0)
      (ObeliskPairing.NoLink.NoLink.gstr ((↑a : Nat) ^^^ (↑b : Nat)) (ObeliskPairing.NoLink.NoLink.e (↑j : Nat)))
-/
#guard_msgs in
#check ObeliskPairing.NoLink.NoLink.jw_matches_cross

/--
info: 'ObeliskPairing.NoLink.NoLink.maj_vectors_are_states' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ObeliskPairing.NoLink.NoLink.maj_vectors_are_states

/--
info: ObeliskPairing.NoLink.NoLink.maj_vectors_are_states (m : Fin 16) :
  ObeliskPairing.NoLink.NoLink.gsmul (ObeliskPairing.NoLink.NoLink.nm ObeliskPairing.NoLink.NoLink.aA, 0)
        [ObeliskPairing.NoLink.NoLink.coefC ObeliskPairing.NoLink.NoLink.A4 (↑m : Nat)] =
      ObeliskPairing.NoLink.NoLink.gsmul
        (ObeliskPairing.NoLink.NoLink.sgn (ObeliskPairing.NoLink.NoLink.cross 4 (↑m : Nat) (↑m : Nat)), 0)
        [ObeliskPairing.NoLink.NoLink.ip ObeliskPairing.NoLink.NoLink.aA
            (ObeliskPairing.NoLink.NoLink.gstr (↑m : Nat) ObeliskPairing.NoLink.NoLink.aA)] ∧
    ObeliskPairing.NoLink.NoLink.gsmul (ObeliskPairing.NoLink.NoLink.nm ObeliskPairing.NoLink.NoLink.aB, 0)
          [ObeliskPairing.NoLink.NoLink.coefC ObeliskPairing.NoLink.NoLink.B4 (↑m : Nat)] =
        ObeliskPairing.NoLink.NoLink.gsmul
          (ObeliskPairing.NoLink.NoLink.sgn (ObeliskPairing.NoLink.NoLink.cross 4 (↑m : Nat) (↑m : Nat)), 0)
          [ObeliskPairing.NoLink.NoLink.ip ObeliskPairing.NoLink.NoLink.aB
              (ObeliskPairing.NoLink.NoLink.gstr (↑m : Nat) ObeliskPairing.NoLink.NoLink.aB)] ∧
      ObeliskPairing.NoLink.NoLink.gsmul (ObeliskPairing.NoLink.NoLink.nm ObeliskPairing.NoLink.NoLink.aC, 0)
          [ObeliskPairing.NoLink.NoLink.coefC ObeliskPairing.NoLink.NoLink.C4 (↑m : Nat)] =
        ObeliskPairing.NoLink.NoLink.gsmul
          (ObeliskPairing.NoLink.NoLink.sgn (ObeliskPairing.NoLink.NoLink.cross 4 (↑m : Nat) (↑m : Nat)), 0)
          [ObeliskPairing.NoLink.NoLink.ip ObeliskPairing.NoLink.NoLink.aC
              (ObeliskPairing.NoLink.NoLink.gstr (↑m : Nat) ObeliskPairing.NoLink.NoLink.aC)]
-/
#guard_msgs in
#check ObeliskPairing.NoLink.NoLink.maj_vectors_are_states

/--
info: def ObeliskPairing.NoLink.NoLink.sAi : List Int :=
[0, 0, 0, 0, 0, 1, -1, 0, 0, -1, 1, 0, 0, 0, 0, 0]
-/
#guard_msgs in
#print ObeliskPairing.NoLink.NoLink.sAi

/--
info: def ObeliskPairing.NoLink.NoLink.sBi : List Int :=
[0, 0, 0, 1, 0, 0, -1, 0, 0, -1, 0, 0, 1, 0, 0, 0]
-/
#guard_msgs in
#print ObeliskPairing.NoLink.NoLink.sBi

/--
info: def ObeliskPairing.NoLink.NoLink.sCi : List Int :=
[0, 0, 0, 1, 0, -1, 0, 0, 0, 0, -1, 0, 1, 0, 0, 0]
-/
#guard_msgs in
#print ObeliskPairing.NoLink.NoLink.sCi

/--
info: def ObeliskPairing.NoLink.NoLink.sA : List ObeliskPairing.NoLink.NoLink.G :=
ObeliskPairing.NoLink.NoLink.realV ObeliskPairing.NoLink.NoLink.sAi
-/
#guard_msgs in
#print ObeliskPairing.NoLink.NoLink.sA

/--
info: def ObeliskPairing.NoLink.NoLink.sB : List ObeliskPairing.NoLink.NoLink.G :=
ObeliskPairing.NoLink.NoLink.realV ObeliskPairing.NoLink.NoLink.sBi
-/
#guard_msgs in
#print ObeliskPairing.NoLink.NoLink.sB

/--
info: def ObeliskPairing.NoLink.NoLink.sC : List ObeliskPairing.NoLink.NoLink.G :=
ObeliskPairing.NoLink.NoLink.realV ObeliskPairing.NoLink.NoLink.sCi
-/
#guard_msgs in
#print ObeliskPairing.NoLink.NoLink.sC

/--
info: def ObeliskPairing.NoLink.NoLink.pauliExp : List Int →
  ObeliskPairing.NoLink.NoLink.L → ObeliskPairing.NoLink.NoLink.L → Int :=
fun (v : List Int) (x z : ObeliskPairing.NoLink.NoLink.L) =>
  (List.map
      (fun (k : Nat) =>
        v.getD (k ^^^ (↑x : Nat)) 0 * v.getD k 0 *
          ObeliskPairing.NoLink.NoLink.sgn (ObeliskPairing.NoLink.NoLink.dot z ⟨k % 16, ⋯⟩))
      (List.range 16)).sum
-/
#guard_msgs in
#print ObeliskPairing.NoLink.NoLink.pauliExp

/--
info: 'ObeliskPairing.NoLink.NoLink.singlet_vectors_are_states' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ObeliskPairing.NoLink.NoLink.singlet_vectors_are_states

/--
info: ObeliskPairing.NoLink.NoLink.singlet_vectors_are_states (x z : ObeliskPairing.NoLink.NoLink.L) :
  4 * ObeliskPairing.NoLink.NoLink.ofList ObeliskPairing.NoLink.NoLink.LA x z =
      ObeliskPairing.NoLink.NoLink.pauliExp ObeliskPairing.NoLink.NoLink.sAi x z ∧
    4 * ObeliskPairing.NoLink.NoLink.ofList ObeliskPairing.NoLink.NoLink.LB x z =
        ObeliskPairing.NoLink.NoLink.pauliExp ObeliskPairing.NoLink.NoLink.sBi x z ∧
      4 * ObeliskPairing.NoLink.NoLink.ofList ObeliskPairing.NoLink.NoLink.LC x z =
        ObeliskPairing.NoLink.NoLink.pauliExp ObeliskPairing.NoLink.NoLink.sCi x z
-/
#guard_msgs in
#check ObeliskPairing.NoLink.NoLink.singlet_vectors_are_states

/--
info: 'ObeliskPairing.NoLink.NoLink.maj_half' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ObeliskPairing.NoLink.NoLink.maj_half

/--
info: ObeliskPairing.NoLink.NoLink.maj_half :
  2 * ObeliskPairing.NoLink.NoLink.tp ObeliskPairing.NoLink.NoLink.aA ObeliskPairing.NoLink.NoLink.aB =
      ObeliskPairing.NoLink.NoLink.nm ObeliskPairing.NoLink.NoLink.aA *
        ObeliskPairing.NoLink.NoLink.nm ObeliskPairing.NoLink.NoLink.aB ∧
    2 * ObeliskPairing.NoLink.NoLink.tp ObeliskPairing.NoLink.NoLink.aA ObeliskPairing.NoLink.NoLink.aC =
        ObeliskPairing.NoLink.NoLink.nm ObeliskPairing.NoLink.NoLink.aA *
          ObeliskPairing.NoLink.NoLink.nm ObeliskPairing.NoLink.NoLink.aC ∧
      2 * ObeliskPairing.NoLink.NoLink.tp ObeliskPairing.NoLink.NoLink.aB ObeliskPairing.NoLink.NoLink.aC =
        ObeliskPairing.NoLink.NoLink.nm ObeliskPairing.NoLink.NoLink.aB *
          ObeliskPairing.NoLink.NoLink.nm ObeliskPairing.NoLink.NoLink.aC
-/
#guard_msgs in
#check ObeliskPairing.NoLink.NoLink.maj_half

/--
info: 'ObeliskPairing.NoLink.NoLink.singlet_quarter' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ObeliskPairing.NoLink.NoLink.singlet_quarter

/--
info: ObeliskPairing.NoLink.NoLink.singlet_quarter :
  4 * ObeliskPairing.NoLink.NoLink.tp ObeliskPairing.NoLink.NoLink.sA ObeliskPairing.NoLink.NoLink.sB =
      ObeliskPairing.NoLink.NoLink.nm ObeliskPairing.NoLink.NoLink.sA *
        ObeliskPairing.NoLink.NoLink.nm ObeliskPairing.NoLink.NoLink.sB ∧
    4 * ObeliskPairing.NoLink.NoLink.tp ObeliskPairing.NoLink.NoLink.sA ObeliskPairing.NoLink.NoLink.sC =
        ObeliskPairing.NoLink.NoLink.nm ObeliskPairing.NoLink.NoLink.sA *
          ObeliskPairing.NoLink.NoLink.nm ObeliskPairing.NoLink.NoLink.sC ∧
      4 * ObeliskPairing.NoLink.NoLink.tp ObeliskPairing.NoLink.NoLink.sB ObeliskPairing.NoLink.NoLink.sC =
        ObeliskPairing.NoLink.NoLink.nm ObeliskPairing.NoLink.NoLink.sB *
          ObeliskPairing.NoLink.NoLink.nm ObeliskPairing.NoLink.NoLink.sC
-/
#guard_msgs in
#check ObeliskPairing.NoLink.NoLink.singlet_quarter

/--
info: 'ObeliskPairing.NoLink.NoLink.spans_two' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ObeliskPairing.NoLink.NoLink.spans_two

/--
info: ObeliskPairing.NoLink.NoLink.spans_two :
  ObeliskPairing.NoLink.NoLink.aC =
      List.zipWith ObeliskPairing.NoLink.NoLink.gadd
        (ObeliskPairing.NoLink.NoLink.gsmul (-1, -1) ObeliskPairing.NoLink.NoLink.aA) ObeliskPairing.NoLink.NoLink.aB ∧
    ObeliskPairing.NoLink.NoLink.sC =
        List.zipWith ObeliskPairing.NoLink.NoLink.gadd
          (ObeliskPairing.NoLink.NoLink.gsmul (-1, 0) ObeliskPairing.NoLink.NoLink.sA) ObeliskPairing.NoLink.NoLink.sB ∧
      ObeliskPairing.NoLink.NoLink.nm ObeliskPairing.NoLink.NoLink.aA *
              ObeliskPairing.NoLink.NoLink.nm ObeliskPairing.NoLink.NoLink.aB -
            ObeliskPairing.NoLink.NoLink.tp ObeliskPairing.NoLink.NoLink.aA ObeliskPairing.NoLink.NoLink.aB =
          1 ∧
        ObeliskPairing.NoLink.NoLink.nm ObeliskPairing.NoLink.NoLink.sA *
              ObeliskPairing.NoLink.NoLink.nm ObeliskPairing.NoLink.NoLink.sB -
            ObeliskPairing.NoLink.NoLink.tp ObeliskPairing.NoLink.NoLink.sA ObeliskPairing.NoLink.NoLink.sB =
          12
-/
#guard_msgs in
#check ObeliskPairing.NoLink.NoLink.spans_two

/--
info: 'ObeliskPairing.NoLink.NoLink.norms_ne_zero' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ObeliskPairing.NoLink.NoLink.norms_ne_zero

/--
info: ObeliskPairing.NoLink.NoLink.norms_ne_zero :
  ObeliskPairing.NoLink.NoLink.nm ObeliskPairing.NoLink.NoLink.aA ≠ 0 ∧
    ObeliskPairing.NoLink.NoLink.nm ObeliskPairing.NoLink.NoLink.aB ≠ 0 ∧
      ObeliskPairing.NoLink.NoLink.nm ObeliskPairing.NoLink.NoLink.aC ≠ 0 ∧
        ObeliskPairing.NoLink.NoLink.nm ObeliskPairing.NoLink.NoLink.sA ≠ 0 ∧
          ObeliskPairing.NoLink.NoLink.nm ObeliskPairing.NoLink.NoLink.sB ≠ 0 ∧
            ObeliskPairing.NoLink.NoLink.nm ObeliskPairing.NoLink.NoLink.sC ≠ 0
-/
#guard_msgs in
#check ObeliskPairing.NoLink.NoLink.norms_ne_zero

/--
info: 'ObeliskPairing.NoLink.NoLink.key' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskPairing.NoLink.NoLink.key

/--
info: ObeliskPairing.NoLink.NoLink.key (k₁ k₂ p q : Int) (hk : k₁ ≠ k₂) (hT : q * (k₁ * p) = p * (k₂ * q)) (hN : k₁ * p ≠ 0)
  (hM : k₂ * q ≠ 0) : False
-/
#guard_msgs in
#check ObeliskPairing.NoLink.NoLink.key

/--
info: 'ObeliskPairing.NoLink.NoLink.no_tp_map' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskPairing.NoLink.NoLink.no_tp_map

/--
info: ObeliskPairing.NoLink.NoLink.no_tp_map {V W : Type} (tp₁ : V → V → Int) (nm₁ : V → Int) (tp₂ : W → W → Int)
  (nm₂ : W → Int) (T : V → W) (hT : ∀ (u v : V), tp₂ (T u) (T v) * (nm₁ u * nm₁ v) = tp₁ u v * (nm₂ (T u) * nm₂ (T v)))
  (k₁ k₂ : Int) (hk : k₁ ≠ k₂) (a b : V) (h₁ : k₁ * tp₁ a b = nm₁ a * nm₁ b)
  (h₂ : k₂ * tp₂ (T a) (T b) = nm₂ (T a) * nm₂ (T b)) (hN : nm₁ a * nm₁ b ≠ 0) (hM : nm₂ (T a) * nm₂ (T b) ≠ 0) : False
-/
#guard_msgs in
#check ObeliskPairing.NoLink.NoLink.no_tp_map

/--
info: 'ObeliskPairing.NoLink.NoLink.isometry_tp' does not depend on any axioms
-/
#guard_msgs in
#print axioms ObeliskPairing.NoLink.NoLink.isometry_tp

/--
info: ObeliskPairing.NoLink.NoLink.isometry_tp {V W : Type} (ip₁ : V → V → ObeliskPairing.NoLink.NoLink.G)
  (ip₂ : W → W → ObeliskPairing.NoLink.NoLink.G) (T : V → W) (hT : ∀ (u v : V), ip₂ (T u) (T v) = ip₁ u v) (u v : V) :
  ObeliskPairing.NoLink.NoLink.tpOf ip₂ (T u) (T v) *
      (ObeliskPairing.NoLink.NoLink.nmOf ip₁ u * ObeliskPairing.NoLink.NoLink.nmOf ip₁ v) =
    ObeliskPairing.NoLink.NoLink.tpOf ip₁ u v *
      (ObeliskPairing.NoLink.NoLink.nmOf ip₂ (T u) * ObeliskPairing.NoLink.NoLink.nmOf ip₂ (T v))
-/
#guard_msgs in
#check ObeliskPairing.NoLink.NoLink.isometry_tp

/--
info: 'ObeliskPairing.NoLink.NoLink.no_isometry' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskPairing.NoLink.NoLink.no_isometry

/--
info: ObeliskPairing.NoLink.NoLink.no_isometry {V W : Type} (ip₁ : V → V → ObeliskPairing.NoLink.NoLink.G)
  (ip₂ : W → W → ObeliskPairing.NoLink.NoLink.G) (T : V → W) (hT : ∀ (u v : V), ip₂ (T u) (T v) = ip₁ u v) (a b : V)
  (h45 :
    2 * ObeliskPairing.NoLink.NoLink.tpOf ip₁ a b =
      ObeliskPairing.NoLink.NoLink.nmOf ip₁ a * ObeliskPairing.NoLink.NoLink.nmOf ip₁ b)
  (h60 :
    4 * ObeliskPairing.NoLink.NoLink.tpOf ip₂ (T a) (T b) =
      ObeliskPairing.NoLink.NoLink.nmOf ip₂ (T a) * ObeliskPairing.NoLink.NoLink.nmOf ip₂ (T b))
  (hN : ObeliskPairing.NoLink.NoLink.nmOf ip₁ a * ObeliskPairing.NoLink.NoLink.nmOf ip₁ b ≠ 0) : False
-/
#guard_msgs in
#check ObeliskPairing.NoLink.NoLink.no_isometry

/--
info: 'ObeliskPairing.NoLink.NoLink.no_link_maj_to_singlet' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskPairing.NoLink.NoLink.no_link_maj_to_singlet

/--
info: ObeliskPairing.NoLink.NoLink.no_link_maj_to_singlet
  (T : List ObeliskPairing.NoLink.NoLink.G → List ObeliskPairing.NoLink.NoLink.G)
  (hT :
    ∀ (u v : List ObeliskPairing.NoLink.NoLink.G),
      ObeliskPairing.NoLink.NoLink.tp (T u) (T v) *
          (ObeliskPairing.NoLink.NoLink.nm u * ObeliskPairing.NoLink.NoLink.nm v) =
        ObeliskPairing.NoLink.NoLink.tp u v *
          (ObeliskPairing.NoLink.NoLink.nm (T u) * ObeliskPairing.NoLink.NoLink.nm (T v))) :
  ¬(T ObeliskPairing.NoLink.NoLink.aA = ObeliskPairing.NoLink.NoLink.sA ∧
      T ObeliskPairing.NoLink.NoLink.aB = ObeliskPairing.NoLink.NoLink.sB ∧
        T ObeliskPairing.NoLink.NoLink.aC = ObeliskPairing.NoLink.NoLink.sC)
-/
#guard_msgs in
#check ObeliskPairing.NoLink.NoLink.no_link_maj_to_singlet

/--
info: 'ObeliskPairing.NoLink.NoLink.no_link_singlet_to_maj' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskPairing.NoLink.NoLink.no_link_singlet_to_maj

/--
info: ObeliskPairing.NoLink.NoLink.no_link_singlet_to_maj
  (T : List ObeliskPairing.NoLink.NoLink.G → List ObeliskPairing.NoLink.NoLink.G)
  (hT :
    ∀ (u v : List ObeliskPairing.NoLink.NoLink.G),
      ObeliskPairing.NoLink.NoLink.tp (T u) (T v) *
          (ObeliskPairing.NoLink.NoLink.nm u * ObeliskPairing.NoLink.NoLink.nm v) =
        ObeliskPairing.NoLink.NoLink.tp u v *
          (ObeliskPairing.NoLink.NoLink.nm (T u) * ObeliskPairing.NoLink.NoLink.nm (T v))) :
  ¬(T ObeliskPairing.NoLink.NoLink.sA = ObeliskPairing.NoLink.NoLink.aA ∧
      T ObeliskPairing.NoLink.NoLink.sB = ObeliskPairing.NoLink.NoLink.aB ∧
        T ObeliskPairing.NoLink.NoLink.sC = ObeliskPairing.NoLink.NoLink.aC)
-/
#guard_msgs in
#check ObeliskPairing.NoLink.NoLink.no_link_singlet_to_maj

/--
info: 'ObeliskPairing.NoLink.NoLink.no_isometric_link' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskPairing.NoLink.NoLink.no_isometric_link

/--
info: ObeliskPairing.NoLink.NoLink.no_isometric_link
  (T : List ObeliskPairing.NoLink.NoLink.G → List ObeliskPairing.NoLink.NoLink.G)
  (hT :
    ∀ (u v : List ObeliskPairing.NoLink.NoLink.G),
      ObeliskPairing.NoLink.NoLink.ip (T u) (T v) = ObeliskPairing.NoLink.NoLink.ip u v)
  (u v : List ObeliskPairing.NoLink.NoLink.G)
  (h60 :
    4 * ObeliskPairing.NoLink.NoLink.tp u v = ObeliskPairing.NoLink.NoLink.nm u * ObeliskPairing.NoLink.NoLink.nm v) :
  ¬(T ObeliskPairing.NoLink.NoLink.aA = u ∧ T ObeliskPairing.NoLink.NoLink.aB = v)
-/
#guard_msgs in
#check ObeliskPairing.NoLink.NoLink.no_isometric_link

/--
info: def ObeliskPairing.NoLink.NoLink.Tm : List (List ObeliskPairing.NoLink.NoLink.G) :=
[[], [], [], [(2, 0), (0, 0), (0, 0), (0, 0)], [], [(-1, -1), (0, 0), (0, 0), (1, -1)],
  [(-1, 1), (0, 0), (0, 0), (-1, 1)], [], [], [(-1, 1), (0, 0), (0, 0), (-1, 1)], [(-1, -1), (0, 0), (0, 0), (1, -1)],
  [], [(2, 0), (0, 0), (0, 0), (0, 0)], [], [], []]
-/
#guard_msgs in
#print ObeliskPairing.NoLink.NoLink.Tm

/--
info: def ObeliskPairing.NoLink.NoLink.applyT : List ObeliskPairing.NoLink.NoLink.G → List ObeliskPairing.NoLink.NoLink.G :=
fun (v : List ObeliskPairing.NoLink.NoLink.G) =>
  List.map
    (fun (row : List ObeliskPairing.NoLink.NoLink.G) =>
      if row = [] then (0, 0) else ObeliskPairing.NoLink.NoLink.ip (List.map ObeliskPairing.NoLink.NoLink.gconj row) v)
    ObeliskPairing.NoLink.NoLink.Tm
-/
#guard_msgs in
#print ObeliskPairing.NoLink.NoLink.applyT

/--
info: 'ObeliskPairing.NoLink.NoLink.linear_link' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ObeliskPairing.NoLink.NoLink.linear_link

/--
info: ObeliskPairing.NoLink.NoLink.linear_link :
  ObeliskPairing.NoLink.NoLink.applyT ObeliskPairing.NoLink.NoLink.aA =
      ObeliskPairing.NoLink.NoLink.gsmul (1, -1) ObeliskPairing.NoLink.NoLink.sA ∧
    ObeliskPairing.NoLink.NoLink.applyT ObeliskPairing.NoLink.NoLink.aB =
        ObeliskPairing.NoLink.NoLink.gsmul (2, 0) ObeliskPairing.NoLink.NoLink.sB ∧
      ObeliskPairing.NoLink.NoLink.applyT ObeliskPairing.NoLink.NoLink.aC =
        ObeliskPairing.NoLink.NoLink.gsmul (2, 0) ObeliskPairing.NoLink.NoLink.sC
-/
#guard_msgs in
#check ObeliskPairing.NoLink.NoLink.linear_link

/--
info: 'ObeliskPairing.NoLink.NoLink.linear_link_not_isometric' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ObeliskPairing.NoLink.NoLink.linear_link_not_isometric

/--
info: ObeliskPairing.NoLink.NoLink.linear_link_not_isometric :
  ObeliskPairing.NoLink.NoLink.nm (ObeliskPairing.NoLink.NoLink.applyT ObeliskPairing.NoLink.NoLink.aA) = 8 ∧
    ObeliskPairing.NoLink.NoLink.nm ObeliskPairing.NoLink.NoLink.aA = 1 ∧
      ObeliskPairing.NoLink.NoLink.nm (ObeliskPairing.NoLink.NoLink.applyT ObeliskPairing.NoLink.NoLink.aB) = 16 ∧
        ObeliskPairing.NoLink.NoLink.nm ObeliskPairing.NoLink.NoLink.aB = 2 ∧
          4 *
              ObeliskPairing.NoLink.NoLink.tp (ObeliskPairing.NoLink.NoLink.applyT ObeliskPairing.NoLink.NoLink.aA)
                (ObeliskPairing.NoLink.NoLink.applyT ObeliskPairing.NoLink.NoLink.aB) =
            ObeliskPairing.NoLink.NoLink.nm (ObeliskPairing.NoLink.NoLink.applyT ObeliskPairing.NoLink.NoLink.aA) *
              ObeliskPairing.NoLink.NoLink.nm (ObeliskPairing.NoLink.NoLink.applyT ObeliskPairing.NoLink.NoLink.aB)
-/
#guard_msgs in
#check ObeliskPairing.NoLink.NoLink.linear_link_not_isometric
