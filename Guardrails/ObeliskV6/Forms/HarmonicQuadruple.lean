import ObeliskV6.Forms.HarmonicQuadruple

/-! # Guard entries for `ObeliskV6.Forms.HarmonicQuadruple`. See `Guardrails.lean` for the rules. -/

set_option pp.funBinderTypes true
set_option pp.coercions.types true

/-! ## ObeliskV6.Forms.HarmonicQuadruple — `ObeliskV6/Forms/HarmonicQuadruple.lean` -/

/--
info: structure ObeliskV6.Forms.HarmonicQuadruple.M2 (α : Type) : Type
number of parameters: 1
fields:
  ObeliskV6.Forms.HarmonicQuadruple.M2.a : α
  ObeliskV6.Forms.HarmonicQuadruple.M2.b : α
  ObeliskV6.Forms.HarmonicQuadruple.M2.c : α
  ObeliskV6.Forms.HarmonicQuadruple.M2.d : α
constructor:
  ObeliskV6.Forms.HarmonicQuadruple.M2.mk {α : Type} (a b c d : α) : ObeliskV6.Forms.HarmonicQuadruple.M2 α
-/
#guard_msgs in
#print ObeliskV6.Forms.HarmonicQuadruple.M2

/--
info: def ObeliskV6.Forms.HarmonicQuadruple.M2.mul : {α : Type} →
  [Mul α] →
    [Add α] →
      ObeliskV6.Forms.HarmonicQuadruple.M2 α →
        ObeliskV6.Forms.HarmonicQuadruple.M2 α → ObeliskV6.Forms.HarmonicQuadruple.M2 α :=
fun {α : Type} [Mul α] [Add α] (M N : ObeliskV6.Forms.HarmonicQuadruple.M2 α) =>
  { a := M.a * N.a + M.b * N.c, b := M.a * N.b + M.b * N.d, c := M.c * N.a + M.d * N.c, d := M.c * N.b + M.d * N.d }
-/
#guard_msgs in
#print ObeliskV6.Forms.HarmonicQuadruple.M2.mul

/--
info: def ObeliskV6.Forms.HarmonicQuadruple.M2.neg : {α : Type} →
  [Neg α] → ObeliskV6.Forms.HarmonicQuadruple.M2 α → ObeliskV6.Forms.HarmonicQuadruple.M2 α :=
fun {α : Type} [Neg α] (M : ObeliskV6.Forms.HarmonicQuadruple.M2 α) => { a := -M.a, b := -M.b, c := -M.c, d := -M.d }
-/
#guard_msgs in
#print ObeliskV6.Forms.HarmonicQuadruple.M2.neg

/--
info: def ObeliskV6.Forms.HarmonicQuadruple.M2.tr : {α : Type} →
  ObeliskV6.Forms.HarmonicQuadruple.M2 α → ObeliskV6.Forms.HarmonicQuadruple.M2 α :=
fun {α : Type} (M : ObeliskV6.Forms.HarmonicQuadruple.M2 α) => { a := M.a, b := M.c, c := M.b, d := M.d }
-/
#guard_msgs in
#print ObeliskV6.Forms.HarmonicQuadruple.M2.tr

/--
info: def ObeliskV6.Forms.HarmonicQuadruple.M2.one : {α : Type} →
  [OfNat α 0] → [OfNat α 1] → ObeliskV6.Forms.HarmonicQuadruple.M2 α :=
fun {α : Type} [OfNat α 0] [OfNat α 1] => { a := 1, b := 0, c := 0, d := 1 }
-/
#guard_msgs in
#print ObeliskV6.Forms.HarmonicQuadruple.M2.one

/--
info: def ObeliskV6.Forms.HarmonicQuadruple.X : ObeliskV6.Forms.HarmonicQuadruple.M2 Int :=
{ a := 0, b := 1, c := 1, d := 0 }
-/
#guard_msgs in
#print ObeliskV6.Forms.HarmonicQuadruple.X

/--
info: def ObeliskV6.Forms.HarmonicQuadruple.Z : ObeliskV6.Forms.HarmonicQuadruple.M2 Int :=
{ a := 1, b := 0, c := 0, d := -1 }
-/
#guard_msgs in
#print ObeliskV6.Forms.HarmonicQuadruple.Z

/--
info: 'ObeliskV6.Forms.HarmonicQuadruple.X_sq' does not depend on any axioms
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.HarmonicQuadruple.X_sq

/--
info: ObeliskV6.Forms.HarmonicQuadruple.X_sq :
  ObeliskV6.Forms.HarmonicQuadruple.X.mul ObeliskV6.Forms.HarmonicQuadruple.X = ObeliskV6.Forms.HarmonicQuadruple.M2.one
-/
#guard_msgs in
#check ObeliskV6.Forms.HarmonicQuadruple.X_sq

/--
info: 'ObeliskV6.Forms.HarmonicQuadruple.Z_sq' does not depend on any axioms
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.HarmonicQuadruple.Z_sq

/--
info: ObeliskV6.Forms.HarmonicQuadruple.Z_sq :
  ObeliskV6.Forms.HarmonicQuadruple.Z.mul ObeliskV6.Forms.HarmonicQuadruple.Z = ObeliskV6.Forms.HarmonicQuadruple.M2.one
-/
#guard_msgs in
#check ObeliskV6.Forms.HarmonicQuadruple.Z_sq

/--
info: 'ObeliskV6.Forms.HarmonicQuadruple.lifts_anticommute' does not depend on any axioms
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.HarmonicQuadruple.lifts_anticommute

/--
info: ObeliskV6.Forms.HarmonicQuadruple.lifts_anticommute :
  ObeliskV6.Forms.HarmonicQuadruple.X.mul ObeliskV6.Forms.HarmonicQuadruple.Z =
    (ObeliskV6.Forms.HarmonicQuadruple.Z.mul ObeliskV6.Forms.HarmonicQuadruple.X).neg
-/
#guard_msgs in
#check ObeliskV6.Forms.HarmonicQuadruple.lifts_anticommute

/--
info: 'ObeliskV6.Forms.HarmonicQuadruple.lifts_do_not_commute' does not depend on any axioms
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.HarmonicQuadruple.lifts_do_not_commute

/--
info: ObeliskV6.Forms.HarmonicQuadruple.lifts_do_not_commute :
  ObeliskV6.Forms.HarmonicQuadruple.X.mul ObeliskV6.Forms.HarmonicQuadruple.Z ≠
    ObeliskV6.Forms.HarmonicQuadruple.Z.mul ObeliskV6.Forms.HarmonicQuadruple.X
-/
#guard_msgs in
#check ObeliskV6.Forms.HarmonicQuadruple.lifts_do_not_commute

/--
info: 'ObeliskV6.Forms.HarmonicQuadruple.XZ_sq' does not depend on any axioms
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.HarmonicQuadruple.XZ_sq

/--
info: ObeliskV6.Forms.HarmonicQuadruple.XZ_sq :
  (ObeliskV6.Forms.HarmonicQuadruple.X.mul ObeliskV6.Forms.HarmonicQuadruple.Z).mul
      (ObeliskV6.Forms.HarmonicQuadruple.X.mul ObeliskV6.Forms.HarmonicQuadruple.Z) =
    ObeliskV6.Forms.HarmonicQuadruple.M2.one.neg
-/
#guard_msgs in
#check ObeliskV6.Forms.HarmonicQuadruple.XZ_sq

/--
info: def ObeliskV6.Forms.HarmonicQuadruple.Sends : ObeliskV6.Forms.HarmonicQuadruple.M2 Rat → Rat × Rat → Rat × Rat → Prop :=
fun (M : ObeliskV6.Forms.HarmonicQuadruple.M2 Rat) (p q : Rat × Rat) =>
  (M.a * p.fst + M.b * p.snd) * q.snd - (M.c * p.fst + M.d * p.snd) * q.fst = 0
-/
#guard_msgs in
#print ObeliskV6.Forms.HarmonicQuadruple.Sends

/--
info: def ObeliskV6.Forms.HarmonicQuadruple.Same : Rat × Rat → Rat × Rat → Prop :=
fun (p q : Rat × Rat) => p.fst * q.snd - p.snd * q.fst = 0
-/
#guard_msgs in
#print ObeliskV6.Forms.HarmonicQuadruple.Same

/--
info: def ObeliskV6.Forms.HarmonicQuadruple.zero : Rat × Rat :=
(0, 1)
-/
#guard_msgs in
#print ObeliskV6.Forms.HarmonicQuadruple.zero

/--
info: def ObeliskV6.Forms.HarmonicQuadruple.infty : Rat × Rat :=
(1, 0)
-/
#guard_msgs in
#print ObeliskV6.Forms.HarmonicQuadruple.infty

/--
info: def ObeliskV6.Forms.HarmonicQuadruple.one : Rat × Rat :=
(1, 1)
-/
#guard_msgs in
#print ObeliskV6.Forms.HarmonicQuadruple.one

/--
info: def ObeliskV6.Forms.HarmonicQuadruple.pt : Rat → Rat × Rat :=
fun (c : Rat) => (c, 1)
-/
#guard_msgs in
#print ObeliskV6.Forms.HarmonicQuadruple.pt

/--
info: def ObeliskV6.Forms.HarmonicQuadruple.det : ObeliskV6.Forms.HarmonicQuadruple.M2 Rat → Rat :=
fun (M : ObeliskV6.Forms.HarmonicQuadruple.M2 Rat) => M.a * M.d - M.b * M.c
-/
#guard_msgs in
#print ObeliskV6.Forms.HarmonicQuadruple.det

/--
info: def ObeliskV6.Forms.HarmonicQuadruple.toRat : ObeliskV6.Forms.HarmonicQuadruple.M2 Int →
  ObeliskV6.Forms.HarmonicQuadruple.M2 Rat :=
fun (M : ObeliskV6.Forms.HarmonicQuadruple.M2 Int) =>
  { a := (↑M.a : Rat), b := (↑M.b : Rat), c := (↑M.c : Rat), d := (↑M.d : Rat) }
-/
#guard_msgs in
#print ObeliskV6.Forms.HarmonicQuadruple.toRat

/--
info: 'ObeliskV6.Forms.HarmonicQuadruple.neither_forced' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.HarmonicQuadruple.neither_forced

/--
info: ObeliskV6.Forms.HarmonicQuadruple.neither_forced (M : ObeliskV6.Forms.HarmonicQuadruple.M2 Rat) (c : Rat)
  (hM : ObeliskV6.Forms.HarmonicQuadruple.det M ≠ 0)
  (h0 :
    ObeliskV6.Forms.HarmonicQuadruple.Sends M ObeliskV6.Forms.HarmonicQuadruple.zero
      ObeliskV6.Forms.HarmonicQuadruple.zero)
  (hi :
    ObeliskV6.Forms.HarmonicQuadruple.Sends M ObeliskV6.Forms.HarmonicQuadruple.infty
      ObeliskV6.Forms.HarmonicQuadruple.infty)
  (h1 :
    ObeliskV6.Forms.HarmonicQuadruple.Sends M ObeliskV6.Forms.HarmonicQuadruple.one
      (ObeliskV6.Forms.HarmonicQuadruple.pt c))
  (hc :
    ObeliskV6.Forms.HarmonicQuadruple.Sends M (ObeliskV6.Forms.HarmonicQuadruple.pt c)
      ObeliskV6.Forms.HarmonicQuadruple.one)
  (hne : c ≠ 1) : c = -1
-/
#guard_msgs in
#check ObeliskV6.Forms.HarmonicQuadruple.neither_forced

/--
info: def ObeliskV6.Forms.HarmonicQuadruple.bracket : Rat × Rat → Rat × Rat → Rat :=
fun (p q : Rat × Rat) => p.fst * q.snd - p.snd * q.fst
-/
#guard_msgs in
#print ObeliskV6.Forms.HarmonicQuadruple.bracket

/--
info: 'ObeliskV6.Forms.HarmonicQuadruple.cross_ratio' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.HarmonicQuadruple.cross_ratio

/--
info: ObeliskV6.Forms.HarmonicQuadruple.cross_ratio :
  ObeliskV6.Forms.HarmonicQuadruple.bracket ObeliskV6.Forms.HarmonicQuadruple.zero
          ObeliskV6.Forms.HarmonicQuadruple.one *
        ObeliskV6.Forms.HarmonicQuadruple.bracket ObeliskV6.Forms.HarmonicQuadruple.infty
          (ObeliskV6.Forms.HarmonicQuadruple.pt (-1)) =
      -(ObeliskV6.Forms.HarmonicQuadruple.bracket ObeliskV6.Forms.HarmonicQuadruple.zero
            (ObeliskV6.Forms.HarmonicQuadruple.pt (-1)) *
          ObeliskV6.Forms.HarmonicQuadruple.bracket ObeliskV6.Forms.HarmonicQuadruple.infty
            ObeliskV6.Forms.HarmonicQuadruple.one) ∧
    ObeliskV6.Forms.HarmonicQuadruple.bracket ObeliskV6.Forms.HarmonicQuadruple.zero
          (ObeliskV6.Forms.HarmonicQuadruple.pt (-1)) *
        ObeliskV6.Forms.HarmonicQuadruple.bracket ObeliskV6.Forms.HarmonicQuadruple.infty
          ObeliskV6.Forms.HarmonicQuadruple.one ≠
      0
-/
#guard_msgs in
#check ObeliskV6.Forms.HarmonicQuadruple.cross_ratio

/--
info: 'ObeliskV6.Forms.HarmonicQuadruple.first_swap_forced' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.HarmonicQuadruple.first_swap_forced

/--
info: ObeliskV6.Forms.HarmonicQuadruple.first_swap_forced (M : ObeliskV6.Forms.HarmonicQuadruple.M2 Rat)
  (h0 :
    ObeliskV6.Forms.HarmonicQuadruple.Sends M ObeliskV6.Forms.HarmonicQuadruple.zero
      ObeliskV6.Forms.HarmonicQuadruple.zero)
  (hi :
    ObeliskV6.Forms.HarmonicQuadruple.Sends M ObeliskV6.Forms.HarmonicQuadruple.infty
      ObeliskV6.Forms.HarmonicQuadruple.infty)
  (h1 :
    ObeliskV6.Forms.HarmonicQuadruple.Sends M ObeliskV6.Forms.HarmonicQuadruple.one
      (ObeliskV6.Forms.HarmonicQuadruple.pt (-1))) :
  M.b = 0 ∧ M.c = 0 ∧ M.d = -M.a
-/
#guard_msgs in
#check ObeliskV6.Forms.HarmonicQuadruple.first_swap_forced

/--
info: 'ObeliskV6.Forms.HarmonicQuadruple.second_swap_forced' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.HarmonicQuadruple.second_swap_forced

/--
info: ObeliskV6.Forms.HarmonicQuadruple.second_swap_forced (M : ObeliskV6.Forms.HarmonicQuadruple.M2 Rat)
  (h0 :
    ObeliskV6.Forms.HarmonicQuadruple.Sends M ObeliskV6.Forms.HarmonicQuadruple.zero
      ObeliskV6.Forms.HarmonicQuadruple.infty)
  (hi :
    ObeliskV6.Forms.HarmonicQuadruple.Sends M ObeliskV6.Forms.HarmonicQuadruple.infty
      ObeliskV6.Forms.HarmonicQuadruple.zero)
  (h1 :
    ObeliskV6.Forms.HarmonicQuadruple.Sends M ObeliskV6.Forms.HarmonicQuadruple.one
      ObeliskV6.Forms.HarmonicQuadruple.one) :
  M.a = 0 ∧
    M.d = 0 ∧
      M.c = M.b ∧
        ObeliskV6.Forms.HarmonicQuadruple.Sends M (ObeliskV6.Forms.HarmonicQuadruple.pt (-1))
          (ObeliskV6.Forms.HarmonicQuadruple.pt (-1))
-/
#guard_msgs in
#check ObeliskV6.Forms.HarmonicQuadruple.second_swap_forced

/--
info: 'ObeliskV6.Forms.HarmonicQuadruple.swaps_realised' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.HarmonicQuadruple.swaps_realised

/--
info: ObeliskV6.Forms.HarmonicQuadruple.swaps_realised :
  ObeliskV6.Forms.HarmonicQuadruple.Sends (ObeliskV6.Forms.HarmonicQuadruple.toRat ObeliskV6.Forms.HarmonicQuadruple.Z)
      ObeliskV6.Forms.HarmonicQuadruple.zero ObeliskV6.Forms.HarmonicQuadruple.zero ∧
    ObeliskV6.Forms.HarmonicQuadruple.Sends
        (ObeliskV6.Forms.HarmonicQuadruple.toRat ObeliskV6.Forms.HarmonicQuadruple.Z)
        ObeliskV6.Forms.HarmonicQuadruple.infty ObeliskV6.Forms.HarmonicQuadruple.infty ∧
      ObeliskV6.Forms.HarmonicQuadruple.Sends
          (ObeliskV6.Forms.HarmonicQuadruple.toRat ObeliskV6.Forms.HarmonicQuadruple.Z)
          ObeliskV6.Forms.HarmonicQuadruple.one (ObeliskV6.Forms.HarmonicQuadruple.pt (-1)) ∧
        ObeliskV6.Forms.HarmonicQuadruple.Sends
            (ObeliskV6.Forms.HarmonicQuadruple.toRat ObeliskV6.Forms.HarmonicQuadruple.Z)
            (ObeliskV6.Forms.HarmonicQuadruple.pt (-1)) ObeliskV6.Forms.HarmonicQuadruple.one ∧
          ObeliskV6.Forms.HarmonicQuadruple.Sends
              (ObeliskV6.Forms.HarmonicQuadruple.toRat ObeliskV6.Forms.HarmonicQuadruple.X)
              ObeliskV6.Forms.HarmonicQuadruple.zero ObeliskV6.Forms.HarmonicQuadruple.infty ∧
            ObeliskV6.Forms.HarmonicQuadruple.Sends
                (ObeliskV6.Forms.HarmonicQuadruple.toRat ObeliskV6.Forms.HarmonicQuadruple.X)
                ObeliskV6.Forms.HarmonicQuadruple.infty ObeliskV6.Forms.HarmonicQuadruple.zero ∧
              ObeliskV6.Forms.HarmonicQuadruple.Sends
                  (ObeliskV6.Forms.HarmonicQuadruple.toRat ObeliskV6.Forms.HarmonicQuadruple.X)
                  ObeliskV6.Forms.HarmonicQuadruple.one ObeliskV6.Forms.HarmonicQuadruple.one ∧
                ObeliskV6.Forms.HarmonicQuadruple.Sends
                  (ObeliskV6.Forms.HarmonicQuadruple.toRat ObeliskV6.Forms.HarmonicQuadruple.X)
                  (ObeliskV6.Forms.HarmonicQuadruple.pt (-1)) (ObeliskV6.Forms.HarmonicQuadruple.pt (-1))
-/
#guard_msgs in
#check ObeliskV6.Forms.HarmonicQuadruple.swaps_realised

/--
info: def ObeliskV6.Forms.HarmonicQuadruple.apply : ObeliskV6.Forms.HarmonicQuadruple.M2 Rat → Rat × Rat → Rat × Rat :=
fun (M : ObeliskV6.Forms.HarmonicQuadruple.M2 Rat) (p : Rat × Rat) =>
  (M.a * p.fst + M.b * p.snd, M.c * p.fst + M.d * p.snd)
-/
#guard_msgs in
#print ObeliskV6.Forms.HarmonicQuadruple.apply

/--
info: 'ObeliskV6.Forms.HarmonicQuadruple.swaps_commute_projectively' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.HarmonicQuadruple.swaps_commute_projectively

/--
info: ObeliskV6.Forms.HarmonicQuadruple.swaps_commute_projectively (p : Rat × Rat) :
  ObeliskV6.Forms.HarmonicQuadruple.Same
    (ObeliskV6.Forms.HarmonicQuadruple.apply
      (ObeliskV6.Forms.HarmonicQuadruple.toRat
        (ObeliskV6.Forms.HarmonicQuadruple.X.mul ObeliskV6.Forms.HarmonicQuadruple.Z))
      p)
    (ObeliskV6.Forms.HarmonicQuadruple.apply
      (ObeliskV6.Forms.HarmonicQuadruple.toRat
        (ObeliskV6.Forms.HarmonicQuadruple.Z.mul ObeliskV6.Forms.HarmonicQuadruple.X))
      p)
-/
#guard_msgs in
#check ObeliskV6.Forms.HarmonicQuadruple.swaps_commute_projectively

/--
info: structure ObeliskV6.Forms.HarmonicQuadruple.Word : Type
number of parameters: 0
fields:
  ObeliskV6.Forms.HarmonicQuadruple.Word.s : Bool
  ObeliskV6.Forms.HarmonicQuadruple.Word.i : Bool
  ObeliskV6.Forms.HarmonicQuadruple.Word.j : Bool
constructor:
  ObeliskV6.Forms.HarmonicQuadruple.Word.mk (s i j : Bool) : ObeliskV6.Forms.HarmonicQuadruple.Word
-/
#guard_msgs in
#print ObeliskV6.Forms.HarmonicQuadruple.Word

/--
info: def ObeliskV6.Forms.HarmonicQuadruple.bv : Bool → Int :=
fun (b : Bool) => if b = true then 1 else 0
-/
#guard_msgs in
#print ObeliskV6.Forms.HarmonicQuadruple.bv

/--
info: def ObeliskV6.Forms.HarmonicQuadruple.Word.mul : ObeliskV6.Forms.HarmonicQuadruple.Word →
  ObeliskV6.Forms.HarmonicQuadruple.Word → ObeliskV6.Forms.HarmonicQuadruple.Word :=
fun (w w' : ObeliskV6.Forms.HarmonicQuadruple.Word) =>
  { s := w.s ^^ w'.s ^^ w.j && w'.i, i := w.i ^^ w'.i, j := w.j ^^ w'.j }
-/
#guard_msgs in
#print ObeliskV6.Forms.HarmonicQuadruple.Word.mul

/--
info: def ObeliskV6.Forms.HarmonicQuadruple.Word.one : ObeliskV6.Forms.HarmonicQuadruple.Word :=
{ s := false, i := false, j := false }
-/
#guard_msgs in
#print ObeliskV6.Forms.HarmonicQuadruple.Word.one

/--
info: def ObeliskV6.Forms.HarmonicQuadruple.Word.inv : ObeliskV6.Forms.HarmonicQuadruple.Word →
  ObeliskV6.Forms.HarmonicQuadruple.Word :=
fun (w : ObeliskV6.Forms.HarmonicQuadruple.Word) => { s := w.s ^^ w.i && w.j, i := w.i, j := w.j }
-/
#guard_msgs in
#print ObeliskV6.Forms.HarmonicQuadruple.Word.inv

/--
info: def ObeliskV6.Forms.HarmonicQuadruple.allWords : List ObeliskV6.Forms.HarmonicQuadruple.Word :=
List.flatMap
  (fun (s : Bool) =>
    List.flatMap (fun (i : Bool) => List.map (fun (j : Bool) => { s := s, i := i, j := j }) [false, true])
      [false, true])
  [false, true]
-/
#guard_msgs in
#print ObeliskV6.Forms.HarmonicQuadruple.allWords

/--
info: def ObeliskV6.Forms.HarmonicQuadruple.Mpow : ObeliskV6.Forms.HarmonicQuadruple.M2 Int →
  Bool → ObeliskV6.Forms.HarmonicQuadruple.M2 Int :=
fun (M : ObeliskV6.Forms.HarmonicQuadruple.M2 Int) (b : Bool) =>
  if b = true then M else ObeliskV6.Forms.HarmonicQuadruple.M2.one
-/
#guard_msgs in
#print ObeliskV6.Forms.HarmonicQuadruple.Mpow

/--
info: def ObeliskV6.Forms.HarmonicQuadruple.Word.matrix : ObeliskV6.Forms.HarmonicQuadruple.Word →
  ObeliskV6.Forms.HarmonicQuadruple.M2 Int :=
fun (w : ObeliskV6.Forms.HarmonicQuadruple.Word) =>
  have m :=
    (ObeliskV6.Forms.HarmonicQuadruple.Mpow ObeliskV6.Forms.HarmonicQuadruple.X w.i).mul
      (ObeliskV6.Forms.HarmonicQuadruple.Mpow ObeliskV6.Forms.HarmonicQuadruple.Z w.j);
  if w.s = true then m.neg else m
-/
#guard_msgs in
#print ObeliskV6.Forms.HarmonicQuadruple.Word.matrix

/--
info: 'ObeliskV6.Forms.HarmonicQuadruple.word_mul_matrix' does not depend on any axioms
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.HarmonicQuadruple.word_mul_matrix

/--
info: ObeliskV6.Forms.HarmonicQuadruple.word_mul_matrix :
  (ObeliskV6.Forms.HarmonicQuadruple.allWords.all fun (w : ObeliskV6.Forms.HarmonicQuadruple.Word) =>
      ObeliskV6.Forms.HarmonicQuadruple.allWords.all fun (w' : ObeliskV6.Forms.HarmonicQuadruple.Word) =>
        (w.mul w').matrix == w.matrix.mul w'.matrix) =
    true
-/
#guard_msgs in
#check ObeliskV6.Forms.HarmonicQuadruple.word_mul_matrix

/--
info: 'ObeliskV6.Forms.HarmonicQuadruple.word_matrix_injective' does not depend on any axioms
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.HarmonicQuadruple.word_matrix_injective

/--
info: ObeliskV6.Forms.HarmonicQuadruple.word_matrix_injective :
  (ObeliskV6.Forms.HarmonicQuadruple.allWords.all fun (w : ObeliskV6.Forms.HarmonicQuadruple.Word) =>
      ObeliskV6.Forms.HarmonicQuadruple.allWords.all fun (w' : ObeliskV6.Forms.HarmonicQuadruple.Word) =>
        (w.matrix == w'.matrix) == (w == w')) =
    true
-/
#guard_msgs in
#check ObeliskV6.Forms.HarmonicQuadruple.word_matrix_injective

/--
info: 'ObeliskV6.Forms.HarmonicQuadruple.word_all' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.HarmonicQuadruple.word_all

/--
info: ObeliskV6.Forms.HarmonicQuadruple.word_all (w : ObeliskV6.Forms.HarmonicQuadruple.Word) :
  w ∈ ObeliskV6.Forms.HarmonicQuadruple.allWords
-/
#guard_msgs in
#check ObeliskV6.Forms.HarmonicQuadruple.word_all

/--
info: 'ObeliskV6.Forms.HarmonicQuadruple.word_group' does not depend on any axioms
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.HarmonicQuadruple.word_group

/--
info: ObeliskV6.Forms.HarmonicQuadruple.word_group :
  (∀ (a b c : ObeliskV6.Forms.HarmonicQuadruple.Word), (a.mul b).mul c = a.mul (b.mul c)) ∧
    (∀ (a : ObeliskV6.Forms.HarmonicQuadruple.Word),
        ObeliskV6.Forms.HarmonicQuadruple.Word.one.mul a = a ∧ a.mul ObeliskV6.Forms.HarmonicQuadruple.Word.one = a) ∧
      ∀ (a : ObeliskV6.Forms.HarmonicQuadruple.Word),
        a.mul a.inv = ObeliskV6.Forms.HarmonicQuadruple.Word.one ∧
          a.inv.mul a = ObeliskV6.Forms.HarmonicQuadruple.Word.one
-/
#guard_msgs in
#check ObeliskV6.Forms.HarmonicQuadruple.word_group

/--
info: def ObeliskV6.Forms.HarmonicQuadruple.wX : ObeliskV6.Forms.HarmonicQuadruple.Word :=
{ s := false, i := true, j := false }
-/
#guard_msgs in
#print ObeliskV6.Forms.HarmonicQuadruple.wX

/--
info: def ObeliskV6.Forms.HarmonicQuadruple.wZ : ObeliskV6.Forms.HarmonicQuadruple.Word :=
{ s := false, i := false, j := true }
-/
#guard_msgs in
#print ObeliskV6.Forms.HarmonicQuadruple.wZ

/--
info: def ObeliskV6.Forms.HarmonicQuadruple.wXZ : ObeliskV6.Forms.HarmonicQuadruple.Word :=
ObeliskV6.Forms.HarmonicQuadruple.wX.mul ObeliskV6.Forms.HarmonicQuadruple.wZ
-/
#guard_msgs in
#print ObeliskV6.Forms.HarmonicQuadruple.wXZ

/--
info: 'ObeliskV6.Forms.HarmonicQuadruple.word_dihedral' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.HarmonicQuadruple.word_dihedral

/--
info: ObeliskV6.Forms.HarmonicQuadruple.word_dihedral :
  ObeliskV6.Forms.HarmonicQuadruple.allWords.length = 8 ∧
    ObeliskV6.Forms.HarmonicQuadruple.allWords.Nodup ∧
      ObeliskV6.Forms.HarmonicQuadruple.wXZ ≠ ObeliskV6.Forms.HarmonicQuadruple.Word.one ∧
        ObeliskV6.Forms.HarmonicQuadruple.wXZ.mul ObeliskV6.Forms.HarmonicQuadruple.wXZ ≠
            ObeliskV6.Forms.HarmonicQuadruple.Word.one ∧
          (ObeliskV6.Forms.HarmonicQuadruple.wXZ.mul ObeliskV6.Forms.HarmonicQuadruple.wXZ).mul
                ObeliskV6.Forms.HarmonicQuadruple.wXZ ≠
              ObeliskV6.Forms.HarmonicQuadruple.Word.one ∧
            ((ObeliskV6.Forms.HarmonicQuadruple.wXZ.mul ObeliskV6.Forms.HarmonicQuadruple.wXZ).mul
                      ObeliskV6.Forms.HarmonicQuadruple.wXZ).mul
                  ObeliskV6.Forms.HarmonicQuadruple.wXZ =
                ObeliskV6.Forms.HarmonicQuadruple.Word.one ∧
              ObeliskV6.Forms.HarmonicQuadruple.wX ≠ ObeliskV6.Forms.HarmonicQuadruple.Word.one ∧
                ObeliskV6.Forms.HarmonicQuadruple.wX.mul ObeliskV6.Forms.HarmonicQuadruple.wX =
                    ObeliskV6.Forms.HarmonicQuadruple.Word.one ∧
                  (ObeliskV6.Forms.HarmonicQuadruple.wX.mul ObeliskV6.Forms.HarmonicQuadruple.wXZ).mul
                        ObeliskV6.Forms.HarmonicQuadruple.wX =
                      ObeliskV6.Forms.HarmonicQuadruple.wXZ.inv ∧
                    ¬ObeliskV6.Forms.HarmonicQuadruple.wX ∈
                        [ObeliskV6.Forms.HarmonicQuadruple.Word.one, ObeliskV6.Forms.HarmonicQuadruple.wXZ,
                          ObeliskV6.Forms.HarmonicQuadruple.wXZ.mul ObeliskV6.Forms.HarmonicQuadruple.wXZ,
                          (ObeliskV6.Forms.HarmonicQuadruple.wXZ.mul ObeliskV6.Forms.HarmonicQuadruple.wXZ).mul
                            ObeliskV6.Forms.HarmonicQuadruple.wXZ]
-/
#guard_msgs in
#check ObeliskV6.Forms.HarmonicQuadruple.word_dihedral

/--
info: 'ObeliskV6.Forms.HarmonicQuadruple.invariant_form_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.HarmonicQuadruple.invariant_form_iff

/--
info: ObeliskV6.Forms.HarmonicQuadruple.invariant_form_iff (a b d : Int) :
  (ObeliskV6.Forms.HarmonicQuadruple.toRat ObeliskV6.Forms.HarmonicQuadruple.X).tr.mul
          ({ a := (↑a : Rat), b := (↑b : Rat), c := (↑b : Rat), d := (↑d : Rat) }.mul
            (ObeliskV6.Forms.HarmonicQuadruple.toRat ObeliskV6.Forms.HarmonicQuadruple.X)) =
        { a := (↑a : Rat), b := (↑b : Rat), c := (↑b : Rat), d := (↑d : Rat) } ∧
      (ObeliskV6.Forms.HarmonicQuadruple.toRat ObeliskV6.Forms.HarmonicQuadruple.Z).tr.mul
          ({ a := (↑a : Rat), b := (↑b : Rat), c := (↑b : Rat), d := (↑d : Rat) }.mul
            (ObeliskV6.Forms.HarmonicQuadruple.toRat ObeliskV6.Forms.HarmonicQuadruple.Z)) =
        { a := (↑a : Rat), b := (↑b : Rat), c := (↑b : Rat), d := (↑d : Rat) } ↔
    a = d ∧ b = 0
-/
#guard_msgs in
#check ObeliskV6.Forms.HarmonicQuadruple.invariant_form_iff

/--
info: 'ObeliskV6.Forms.HarmonicQuadruple.square_round' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.HarmonicQuadruple.square_round

/--
info: ObeliskV6.Forms.HarmonicQuadruple.square_round (a b : Int) :
  { a := b, b := a, c := a, d := -b }.mul { a := b, b := a, c := a, d := -b } =
      { a := a * a + b * b, b := 0, c := 0, d := a * a + b * b } ∧
    { a := b, b := a, c := a, d := -b } =
      { a := a * ObeliskV6.Forms.HarmonicQuadruple.X.a + b * ObeliskV6.Forms.HarmonicQuadruple.Z.a,
        b := a * ObeliskV6.Forms.HarmonicQuadruple.X.b + b * ObeliskV6.Forms.HarmonicQuadruple.Z.b,
        c := a * ObeliskV6.Forms.HarmonicQuadruple.X.c + b * ObeliskV6.Forms.HarmonicQuadruple.Z.c,
        d := a * ObeliskV6.Forms.HarmonicQuadruple.X.d + b * ObeliskV6.Forms.HarmonicQuadruple.Z.d }
-/
#guard_msgs in
#check ObeliskV6.Forms.HarmonicQuadruple.square_round

/--
info: structure ObeliskV6.Forms.HarmonicQuadruple.CliffordC : Type
number of parameters: 0
fields:
  ObeliskV6.Forms.HarmonicQuadruple.CliffordC.e0 : Rat
  ObeliskV6.Forms.HarmonicQuadruple.CliffordC.e1 : Rat
  ObeliskV6.Forms.HarmonicQuadruple.CliffordC.e2 : Rat
  ObeliskV6.Forms.HarmonicQuadruple.CliffordC.e3 : Rat
constructor:
  ObeliskV6.Forms.HarmonicQuadruple.CliffordC.mk (e0 e1 e2 e3 : Rat) : ObeliskV6.Forms.HarmonicQuadruple.CliffordC
-/
#guard_msgs in
#print ObeliskV6.Forms.HarmonicQuadruple.CliffordC

/--
info: def ObeliskV6.Forms.HarmonicQuadruple.mulC : Rat →
  ObeliskV6.Forms.HarmonicQuadruple.CliffordC →
    ObeliskV6.Forms.HarmonicQuadruple.CliffordC → ObeliskV6.Forms.HarmonicQuadruple.CliffordC :=
fun (c : Rat) (p q : ObeliskV6.Forms.HarmonicQuadruple.CliffordC) =>
  { e0 := p.e0 * q.e0 + p.e1 * q.e1 + p.e2 * q.e2 + 2 * c * p.e2 * q.e1 - p.e3 * q.e3,
    e1 := p.e0 * q.e1 + p.e1 * q.e0 - p.e2 * q.e3 + p.e3 * q.e2 + 2 * c * p.e3 * q.e1,
    e2 := p.e0 * q.e2 + p.e2 * q.e0 + p.e1 * q.e3 - p.e3 * q.e1 + 2 * c * p.e2 * q.e3,
    e3 := p.e0 * q.e3 + p.e3 * q.e0 + p.e1 * q.e2 - p.e2 * q.e1 + 2 * c * p.e3 * q.e3 }
-/
#guard_msgs in
#print ObeliskV6.Forms.HarmonicQuadruple.mulC

/--
info: 'ObeliskV6.Forms.HarmonicQuadruple.mulC_relations' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.HarmonicQuadruple.mulC_relations

/--
info: ObeliskV6.Forms.HarmonicQuadruple.mulC_relations (c : Rat) :
  ObeliskV6.Forms.HarmonicQuadruple.mulC c { e0 := 0, e1 := 1, e2 := 0, e3 := 0 }
        { e0 := 0, e1 := 1, e2 := 0, e3 := 0 } =
      { e0 := 1, e1 := 0, e2 := 0, e3 := 0 } ∧
    ObeliskV6.Forms.HarmonicQuadruple.mulC c { e0 := 0, e1 := 0, e2 := 1, e3 := 0 }
          { e0 := 0, e1 := 0, e2 := 1, e3 := 0 } =
        { e0 := 1, e1 := 0, e2 := 0, e3 := 0 } ∧
      ObeliskV6.Forms.HarmonicQuadruple.mulC c { e0 := 0, e1 := 1, e2 := 0, e3 := 0 }
            { e0 := 0, e1 := 0, e2 := 1, e3 := 0 } =
          { e0 := 0, e1 := 0, e2 := 0, e3 := 1 } ∧
        ObeliskV6.Forms.HarmonicQuadruple.mulC c { e0 := 0, e1 := 0, e2 := 1, e3 := 0 }
            { e0 := 0, e1 := 1, e2 := 0, e3 := 0 } =
          { e0 := 2 * c, e1 := 0, e2 := 0, e3 := -1 }
-/
#guard_msgs in
#check ObeliskV6.Forms.HarmonicQuadruple.mulC_relations

/--
info: 'ObeliskV6.Forms.HarmonicQuadruple.mulC_assoc' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.HarmonicQuadruple.mulC_assoc

/--
info: ObeliskV6.Forms.HarmonicQuadruple.mulC_assoc (c : Rat) (p q r : ObeliskV6.Forms.HarmonicQuadruple.CliffordC) :
  ObeliskV6.Forms.HarmonicQuadruple.mulC c (ObeliskV6.Forms.HarmonicQuadruple.mulC c p q) r =
    ObeliskV6.Forms.HarmonicQuadruple.mulC c p (ObeliskV6.Forms.HarmonicQuadruple.mulC c q r)
-/
#guard_msgs in
#check ObeliskV6.Forms.HarmonicQuadruple.mulC_assoc

/--
info: 'ObeliskV6.Forms.HarmonicQuadruple.square_c' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.HarmonicQuadruple.square_c

/--
info: ObeliskV6.Forms.HarmonicQuadruple.square_c (c a b : Rat) :
  ObeliskV6.Forms.HarmonicQuadruple.mulC c { e0 := 0, e1 := a, e2 := b, e3 := 0 }
      { e0 := 0, e1 := a, e2 := b, e3 := 0 } =
    { e0 := a * a + 2 * c * a * b + b * b, e1 := 0, e2 := 0, e3 := 0 }
-/
#guard_msgs in
#check ObeliskV6.Forms.HarmonicQuadruple.square_c

/--
info: def ObeliskV6.Forms.HarmonicQuadruple.qc : Rat → Rat → Rat → Rat :=
fun (c a b : Rat) => a * a + 2 * c * a * b + b * b
-/
#guard_msgs in
#print ObeliskV6.Forms.HarmonicQuadruple.qc

/--
info: 'ObeliskV6.Forms.HarmonicQuadruple.round_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.HarmonicQuadruple.round_iff

/--
info: ObeliskV6.Forms.HarmonicQuadruple.round_iff (c : Rat) :
  (∀ (a b : Rat), ObeliskV6.Forms.HarmonicQuadruple.qc c (-b) a = ObeliskV6.Forms.HarmonicQuadruple.qc c a b) ↔ c = 0
-/
#guard_msgs in
#check ObeliskV6.Forms.HarmonicQuadruple.round_iff

/--
info: 'ObeliskV6.Forms.HarmonicQuadruple.round_rotation' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.HarmonicQuadruple.round_rotation

/--
info: ObeliskV6.Forms.HarmonicQuadruple.round_rotation (p q a b : Rat) (h : p * p + q * q = 1) :
  ObeliskV6.Forms.HarmonicQuadruple.qc 0 (p * a - q * b) (q * a + p * b) = ObeliskV6.Forms.HarmonicQuadruple.qc 0 a b
-/
#guard_msgs in
#check ObeliskV6.Forms.HarmonicQuadruple.round_rotation

/--
info: def ObeliskV6.Forms.HarmonicQuadruple.mulComm : ObeliskV6.Forms.HarmonicQuadruple.CliffordC →
  ObeliskV6.Forms.HarmonicQuadruple.CliffordC → ObeliskV6.Forms.HarmonicQuadruple.CliffordC :=
fun (p q : ObeliskV6.Forms.HarmonicQuadruple.CliffordC) =>
  { e0 := p.e0 * q.e0 + p.e1 * q.e1 + p.e2 * q.e2 + p.e3 * q.e3,
    e1 := p.e0 * q.e1 + p.e1 * q.e0 + p.e2 * q.e3 + p.e3 * q.e2,
    e2 := p.e0 * q.e2 + p.e2 * q.e0 + p.e1 * q.e3 + p.e3 * q.e1,
    e3 := p.e0 * q.e3 + p.e3 * q.e0 + p.e1 * q.e2 + p.e2 * q.e1 }
-/
#guard_msgs in
#print ObeliskV6.Forms.HarmonicQuadruple.mulComm

/--
info: 'ObeliskV6.Forms.HarmonicQuadruple.square_comm' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.HarmonicQuadruple.square_comm

/--
info: ObeliskV6.Forms.HarmonicQuadruple.square_comm (a b : Rat) :
  ObeliskV6.Forms.HarmonicQuadruple.mulComm { e0 := 0, e1 := a, e2 := b, e3 := 0 }
      { e0 := 0, e1 := a, e2 := b, e3 := 0 } =
    { e0 := a * a + b * b, e1 := 0, e2 := 0, e3 := 2 * a * b }
-/
#guard_msgs in
#check ObeliskV6.Forms.HarmonicQuadruple.square_comm

/--
info: 'ObeliskV6.Forms.HarmonicQuadruple.comm_probes' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.HarmonicQuadruple.comm_probes

/--
info: ObeliskV6.Forms.HarmonicQuadruple.comm_probes (a b : Rat) :
  ObeliskV6.Forms.HarmonicQuadruple.mulComm { e0 := 0, e1 := a, e2 := b, e3 := 0 }
        { e0 := 0, e1 := a, e2 := b, e3 := 0 } =
      { e0 := 1, e1 := 0, e2 := 0, e3 := 0 } ↔
    (a = 1 ∨ a = -1) ∧ b = 0 ∨ a = 0 ∧ (b = 1 ∨ b = -1)
-/
#guard_msgs in
#check ObeliskV6.Forms.HarmonicQuadruple.comm_probes

/--
info: structure ObeliskV6.Forms.HarmonicQuadruple.CommState : Type
number of parameters: 0
fields:
  ObeliskV6.Forms.HarmonicQuadruple.CommState.pp : Rat
  ObeliskV6.Forms.HarmonicQuadruple.CommState.pm : Rat
  ObeliskV6.Forms.HarmonicQuadruple.CommState.mp : Rat
  ObeliskV6.Forms.HarmonicQuadruple.CommState.mm : Rat
constructor:
  ObeliskV6.Forms.HarmonicQuadruple.CommState.mk (pp pm mp mm : Rat) : ObeliskV6.Forms.HarmonicQuadruple.CommState
-/
#guard_msgs in
#print ObeliskV6.Forms.HarmonicQuadruple.CommState

/--
info: def ObeliskV6.Forms.HarmonicQuadruple.CommState.Valid : ObeliskV6.Forms.HarmonicQuadruple.CommState → Prop :=
fun (w : ObeliskV6.Forms.HarmonicQuadruple.CommState) =>
  0 ≤ w.pp ∧ 0 ≤ w.pm ∧ 0 ≤ w.mp ∧ 0 ≤ w.mm ∧ w.pp + w.pm + w.mp + w.mm = 1
-/
#guard_msgs in
#print ObeliskV6.Forms.HarmonicQuadruple.CommState.Valid

/--
info: def ObeliskV6.Forms.HarmonicQuadruple.CommState.x : ObeliskV6.Forms.HarmonicQuadruple.CommState → Rat :=
fun (w : ObeliskV6.Forms.HarmonicQuadruple.CommState) => w.pp + w.pm - w.mp - w.mm
-/
#guard_msgs in
#print ObeliskV6.Forms.HarmonicQuadruple.CommState.x

/--
info: def ObeliskV6.Forms.HarmonicQuadruple.CommState.z : ObeliskV6.Forms.HarmonicQuadruple.CommState → Rat :=
fun (w : ObeliskV6.Forms.HarmonicQuadruple.CommState) => w.pp - w.pm + w.mp - w.mm
-/
#guard_msgs in
#print ObeliskV6.Forms.HarmonicQuadruple.CommState.z

/--
info: 'ObeliskV6.Forms.HarmonicQuadruple.comm_response_square' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.HarmonicQuadruple.comm_response_square

/--
info: ObeliskV6.Forms.HarmonicQuadruple.comm_response_square (w : ObeliskV6.Forms.HarmonicQuadruple.CommState)
  (hw : w.Valid) : -1 ≤ w.x ∧ w.x ≤ 1 ∧ -1 ≤ w.z ∧ w.z ≤ 1
-/
#guard_msgs in
#check ObeliskV6.Forms.HarmonicQuadruple.comm_response_square

/--
info: 'ObeliskV6.Forms.HarmonicQuadruple.comm_square_realised' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.HarmonicQuadruple.comm_square_realised

/--
info: ObeliskV6.Forms.HarmonicQuadruple.comm_square_realised (x z : Rat) (hx : -1 ≤ x ∧ x ≤ 1) (hz : -1 ≤ z ∧ z ≤ 1) :
  ∃ (w : ObeliskV6.Forms.HarmonicQuadruple.CommState), w.Valid ∧ w.x = x ∧ w.z = z
-/
#guard_msgs in
#check ObeliskV6.Forms.HarmonicQuadruple.comm_square_realised

/--
info: def ObeliskV6.Forms.HarmonicQuadruple.rho : Rat → Rat → ObeliskV6.Forms.HarmonicQuadruple.M2 Rat :=
fun (x z : Rat) => { a := (1 + z) / 2, b := x / 2, c := x / 2, d := (1 - z) / 2 }
-/
#guard_msgs in
#print ObeliskV6.Forms.HarmonicQuadruple.rho

/--
info: 'ObeliskV6.Forms.HarmonicQuadruple.det_rho' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.HarmonicQuadruple.det_rho

/--
info: ObeliskV6.Forms.HarmonicQuadruple.det_rho (x z : Rat) :
  4 * ObeliskV6.Forms.HarmonicQuadruple.det (ObeliskV6.Forms.HarmonicQuadruple.rho x z) = 1 - x * x - z * z
-/
#guard_msgs in
#check ObeliskV6.Forms.HarmonicQuadruple.det_rho

/--
info: 'ObeliskV6.Forms.HarmonicQuadruple.corner_not_state' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.HarmonicQuadruple.corner_not_state

/--
info: ObeliskV6.Forms.HarmonicQuadruple.corner_not_state :
  ObeliskV6.Forms.HarmonicQuadruple.det (ObeliskV6.Forms.HarmonicQuadruple.rho 1 1) < 0 ∧
    ∃ (w : ObeliskV6.Forms.HarmonicQuadruple.CommState), w.Valid ∧ w.x = 1 ∧ w.z = 1
-/
#guard_msgs in
#check ObeliskV6.Forms.HarmonicQuadruple.corner_not_state

/--
info: 'ObeliskV6.Forms.HarmonicQuadruple.cone_not_pyramid' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.HarmonicQuadruple.cone_not_pyramid

/--
info: ObeliskV6.Forms.HarmonicQuadruple.cone_not_pyramid : 3 / 5 * (3 / 5) + 4 / 5 * (4 / 5) = 1 * 1 ∧ 3 / 5 < 1 ∧ 4 / 5 < 1
-/
#guard_msgs in
#check ObeliskV6.Forms.HarmonicQuadruple.cone_not_pyramid
