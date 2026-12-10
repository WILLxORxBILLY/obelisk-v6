import ObeliskV6.Bridges.FourStates

/-! # Guard entries for `ObeliskV6.Bridges.FourStates`. See `Guardrails.lean` for the rules. -/

set_option pp.funBinderTypes true
set_option pp.coercions.types true

/-! ## ObeliskV6.Bridges.FourStates — `core/ObeliskV6/Bridges/FourStates.lean` -/

/--
info: @[reducible] def ObeliskV6.Bridges.FourStates.S : Type :=
Bool × Bool
-/
#guard_msgs in
#print ObeliskV6.Bridges.FourStates.S

/--
info: def ObeliskV6.Bridges.FourStates.isS : ObeliskV6.Bridges.FourStates.S :=
(true, false)
-/
#guard_msgs in
#print ObeliskV6.Bridges.FourStates.isS

/--
info: def ObeliskV6.Bridges.FourStates.isNotS : ObeliskV6.Bridges.FourStates.S :=
(false, true)
-/
#guard_msgs in
#print ObeliskV6.Bridges.FourStates.isNotS

/--
info: def ObeliskV6.Bridges.FourStates.bothS : ObeliskV6.Bridges.FourStates.S :=
(true, true)
-/
#guard_msgs in
#print ObeliskV6.Bridges.FourStates.bothS

/--
info: def ObeliskV6.Bridges.FourStates.neitherS : ObeliskV6.Bridges.FourStates.S :=
(false, false)
-/
#guard_msgs in
#print ObeliskV6.Bridges.FourStates.neitherS

/--
info: def ObeliskV6.Bridges.FourStates.all4 : List ObeliskV6.Bridges.FourStates.S :=
[ObeliskV6.Bridges.FourStates.neitherS, ObeliskV6.Bridges.FourStates.isS, ObeliskV6.Bridges.FourStates.isNotS,
  ObeliskV6.Bridges.FourStates.bothS]
-/
#guard_msgs in
#print ObeliskV6.Bridges.FourStates.all4

/--
info: def ObeliskV6.Bridges.FourStates.d1 : ObeliskV6.Bridges.FourStates.S → ObeliskV6.Bridges.FourStates.S :=
fun (p : ObeliskV6.Bridges.FourStates.S) => (p.snd, p.fst)
-/
#guard_msgs in
#print ObeliskV6.Bridges.FourStates.d1

/--
info: def ObeliskV6.Bridges.FourStates.d2 : ObeliskV6.Bridges.FourStates.S → ObeliskV6.Bridges.FourStates.S :=
fun (p : ObeliskV6.Bridges.FourStates.S) => (!p.snd, !p.fst)
-/
#guard_msgs in
#print ObeliskV6.Bridges.FourStates.d2

/--
info: 'ObeliskV6.Bridges.FourStates.dualities_match' does not depend on any axioms
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.FourStates.dualities_match

/--
info: ObeliskV6.Bridges.FourStates.dualities_match :
  ObeliskV6.Bridges.FourStates.d1 ObeliskV6.Bridges.FourStates.isS = ObeliskV6.Bridges.FourStates.isNotS ∧
    ObeliskV6.Bridges.FourStates.d1 ObeliskV6.Bridges.FourStates.isNotS = ObeliskV6.Bridges.FourStates.isS ∧
      ObeliskV6.Bridges.FourStates.d1 ObeliskV6.Bridges.FourStates.bothS = ObeliskV6.Bridges.FourStates.bothS ∧
        ObeliskV6.Bridges.FourStates.d1 ObeliskV6.Bridges.FourStates.neitherS = ObeliskV6.Bridges.FourStates.neitherS ∧
          ObeliskV6.Bridges.FourStates.d2 ObeliskV6.Bridges.FourStates.bothS = ObeliskV6.Bridges.FourStates.neitherS ∧
            ObeliskV6.Bridges.FourStates.d2 ObeliskV6.Bridges.FourStates.neitherS = ObeliskV6.Bridges.FourStates.bothS ∧
              ObeliskV6.Bridges.FourStates.d2 ObeliskV6.Bridges.FourStates.isS = ObeliskV6.Bridges.FourStates.isS ∧
                ObeliskV6.Bridges.FourStates.d2 ObeliskV6.Bridges.FourStates.isNotS =
                  ObeliskV6.Bridges.FourStates.isNotS
-/
#guard_msgs in
#check ObeliskV6.Bridges.FourStates.dualities_match

/--
info: 'ObeliskV6.Bridges.FourStates.no_equivariant_merge' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.FourStates.no_equivariant_merge

/--
info: ObeliskV6.Bridges.FourStates.no_equivariant_merge
  (m : ObeliskV6.Bridges.FourStates.S → ObeliskV6.Bridges.FourStates.S → ObeliskV6.Bridges.FourStates.S)
  (hc : ∀ (x y : ObeliskV6.Bridges.FourStates.S), m x y = m y x)
  (h1 :
    ∀ (x y : ObeliskV6.Bridges.FourStates.S),
      m (ObeliskV6.Bridges.FourStates.d1 x) (ObeliskV6.Bridges.FourStates.d1 y) =
        ObeliskV6.Bridges.FourStates.d1 (m x y))
  (h2 :
    ∀ (x y : ObeliskV6.Bridges.FourStates.S),
      m (ObeliskV6.Bridges.FourStates.d2 x) (ObeliskV6.Bridges.FourStates.d2 y) =
        ObeliskV6.Bridges.FourStates.d2 (m x y)) :
  False
-/
#guard_msgs in
#check ObeliskV6.Bridges.FourStates.no_equivariant_merge

/--
info: def ObeliskV6.Bridges.FourStates.meet : ObeliskV6.Bridges.FourStates.S →
  ObeliskV6.Bridges.FourStates.S → ObeliskV6.Bridges.FourStates.S :=
fun (p q : ObeliskV6.Bridges.FourStates.S) => (p.fst && q.fst, p.snd && q.snd)
-/
#guard_msgs in
#print ObeliskV6.Bridges.FourStates.meet

/--
info: def ObeliskV6.Bridges.FourStates.join : ObeliskV6.Bridges.FourStates.S →
  ObeliskV6.Bridges.FourStates.S → ObeliskV6.Bridges.FourStates.S :=
fun (p q : ObeliskV6.Bridges.FourStates.S) => (p.fst || q.fst, p.snd || q.snd)
-/
#guard_msgs in
#print ObeliskV6.Bridges.FourStates.join

/--
info: def ObeliskV6.Bridges.FourStates.R : ObeliskV6.Bridges.FourStates.S →
  ObeliskV6.Bridges.FourStates.S → ObeliskV6.Bridges.FourStates.S × ObeliskV6.Bridges.FourStates.S :=
fun (p q : ObeliskV6.Bridges.FourStates.S) =>
  (ObeliskV6.Bridges.FourStates.meet p q, ObeliskV6.Bridges.FourStates.join p q)
-/
#guard_msgs in
#print ObeliskV6.Bridges.FourStates.R

/--
info: def ObeliskV6.Bridges.FourStates.R12 : ObeliskV6.Bridges.FourStates.S ×
    ObeliskV6.Bridges.FourStates.S × ObeliskV6.Bridges.FourStates.S →
  ObeliskV6.Bridges.FourStates.S × ObeliskV6.Bridges.FourStates.S × ObeliskV6.Bridges.FourStates.S :=
fun (t : ObeliskV6.Bridges.FourStates.S × ObeliskV6.Bridges.FourStates.S × ObeliskV6.Bridges.FourStates.S) =>
  have r := ObeliskV6.Bridges.FourStates.R t.fst t.snd.fst;
  (r.fst, r.snd, t.snd.snd)
-/
#guard_msgs in
#print ObeliskV6.Bridges.FourStates.R12

/--
info: def ObeliskV6.Bridges.FourStates.R23 : ObeliskV6.Bridges.FourStates.S ×
    ObeliskV6.Bridges.FourStates.S × ObeliskV6.Bridges.FourStates.S →
  ObeliskV6.Bridges.FourStates.S × ObeliskV6.Bridges.FourStates.S × ObeliskV6.Bridges.FourStates.S :=
fun (t : ObeliskV6.Bridges.FourStates.S × ObeliskV6.Bridges.FourStates.S × ObeliskV6.Bridges.FourStates.S) =>
  have r := ObeliskV6.Bridges.FourStates.R t.snd.fst t.snd.snd;
  (t.fst, r.fst, r.snd)
-/
#guard_msgs in
#print ObeliskV6.Bridges.FourStates.R23

/--
info: def ObeliskV6.Bridges.FourStates.triples : List
  (ObeliskV6.Bridges.FourStates.S × ObeliskV6.Bridges.FourStates.S × ObeliskV6.Bridges.FourStates.S) :=
List.flatMap
  (fun (a : ObeliskV6.Bridges.FourStates.S) =>
    List.flatMap
      (fun (b : ObeliskV6.Bridges.FourStates.S) =>
        List.map (fun (c : ObeliskV6.Bridges.FourStates.S) => (a, b, c)) ObeliskV6.Bridges.FourStates.all4)
      ObeliskV6.Bridges.FourStates.all4)
  ObeliskV6.Bridges.FourStates.all4
-/
#guard_msgs in
#print ObeliskV6.Bridges.FourStates.triples

/--
info: def ObeliskV6.Bridges.FourStates.bv : Bool → Nat :=
fun (b : Bool) => if b = true then 1 else 0
-/
#guard_msgs in
#print ObeliskV6.Bridges.FourStates.bv

/--
info: 'ObeliskV6.Bridges.FourStates.R_is_isNot' does not depend on any axioms
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.FourStates.R_is_isNot

/--
info: ObeliskV6.Bridges.FourStates.R_is_isNot :
  ObeliskV6.Bridges.FourStates.R ObeliskV6.Bridges.FourStates.isS ObeliskV6.Bridges.FourStates.isNotS =
    (ObeliskV6.Bridges.FourStates.neitherS, ObeliskV6.Bridges.FourStates.bothS)
-/
#guard_msgs in
#check ObeliskV6.Bridges.FourStates.R_is_isNot

/--
info: 'ObeliskV6.Bridges.FourStates.R_idempotent' does not depend on any axioms
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.FourStates.R_idempotent

/--
info: ObeliskV6.Bridges.FourStates.R_idempotent :
  (ObeliskV6.Bridges.FourStates.all4.all fun (p : ObeliskV6.Bridges.FourStates.S) =>
      ObeliskV6.Bridges.FourStates.all4.all fun (q : ObeliskV6.Bridges.FourStates.S) =>
        ObeliskV6.Bridges.FourStates.R (ObeliskV6.Bridges.FourStates.R p q).fst
            (ObeliskV6.Bridges.FourStates.R p q).snd ==
          ObeliskV6.Bridges.FourStates.R p q) =
    true
-/
#guard_msgs in
#check ObeliskV6.Bridges.FourStates.R_idempotent

/--
info: 'ObeliskV6.Bridges.FourStates.R_conserves' does not depend on any axioms
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.FourStates.R_conserves

/--
info: ObeliskV6.Bridges.FourStates.R_conserves :
  (ObeliskV6.Bridges.FourStates.all4.all fun (p : ObeliskV6.Bridges.FourStates.S) =>
      ObeliskV6.Bridges.FourStates.all4.all fun (q : ObeliskV6.Bridges.FourStates.S) =>
        ObeliskV6.Bridges.FourStates.bv (ObeliskV6.Bridges.FourStates.R p q).fst.fst +
              ObeliskV6.Bridges.FourStates.bv (ObeliskV6.Bridges.FourStates.R p q).snd.fst ==
            ObeliskV6.Bridges.FourStates.bv p.fst + ObeliskV6.Bridges.FourStates.bv q.fst &&
          ObeliskV6.Bridges.FourStates.bv (ObeliskV6.Bridges.FourStates.R p q).fst.snd +
              ObeliskV6.Bridges.FourStates.bv (ObeliskV6.Bridges.FourStates.R p q).snd.snd ==
            ObeliskV6.Bridges.FourStates.bv p.snd + ObeliskV6.Bridges.FourStates.bv q.snd) =
    true
-/
#guard_msgs in
#check ObeliskV6.Bridges.FourStates.R_conserves

/--
info: 'ObeliskV6.Bridges.FourStates.R_not_injective' does not depend on any axioms
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.FourStates.R_not_injective

/--
info: ObeliskV6.Bridges.FourStates.R_not_injective :
  ObeliskV6.Bridges.FourStates.R ObeliskV6.Bridges.FourStates.isS ObeliskV6.Bridges.FourStates.isNotS =
      ObeliskV6.Bridges.FourStates.R ObeliskV6.Bridges.FourStates.neitherS ObeliskV6.Bridges.FourStates.bothS ∧
    (ObeliskV6.Bridges.FourStates.isS, ObeliskV6.Bridges.FourStates.isNotS) ≠
      (ObeliskV6.Bridges.FourStates.neitherS, ObeliskV6.Bridges.FourStates.bothS)
-/
#guard_msgs in
#check ObeliskV6.Bridges.FourStates.R_not_injective

/--
info: 'ObeliskV6.Bridges.FourStates.R_yang_baxter' does not depend on any axioms
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.FourStates.R_yang_baxter

/--
info: ObeliskV6.Bridges.FourStates.R_yang_baxter :
  (ObeliskV6.Bridges.FourStates.triples.all
      fun (t : ObeliskV6.Bridges.FourStates.S × ObeliskV6.Bridges.FourStates.S × ObeliskV6.Bridges.FourStates.S) =>
      ObeliskV6.Bridges.FourStates.R12 (ObeliskV6.Bridges.FourStates.R23 (ObeliskV6.Bridges.FourStates.R12 t)) ==
        ObeliskV6.Bridges.FourStates.R23 (ObeliskV6.Bridges.FourStates.R12 (ObeliskV6.Bridges.FourStates.R23 t))) =
    true
-/
#guard_msgs in
#check ObeliskV6.Bridges.FourStates.R_yang_baxter

/--
info: def ObeliskV6.Bridges.FourStates.unordered : List (ObeliskV6.Bridges.FourStates.S × ObeliskV6.Bridges.FourStates.S) :=
[(ObeliskV6.Bridges.FourStates.neitherS, ObeliskV6.Bridges.FourStates.neitherS),
  (ObeliskV6.Bridges.FourStates.neitherS, ObeliskV6.Bridges.FourStates.isS),
  (ObeliskV6.Bridges.FourStates.neitherS, ObeliskV6.Bridges.FourStates.isNotS),
  (ObeliskV6.Bridges.FourStates.neitherS, ObeliskV6.Bridges.FourStates.bothS),
  (ObeliskV6.Bridges.FourStates.isS, ObeliskV6.Bridges.FourStates.isS),
  (ObeliskV6.Bridges.FourStates.isS, ObeliskV6.Bridges.FourStates.isNotS),
  (ObeliskV6.Bridges.FourStates.isS, ObeliskV6.Bridges.FourStates.bothS),
  (ObeliskV6.Bridges.FourStates.isNotS, ObeliskV6.Bridges.FourStates.isNotS),
  (ObeliskV6.Bridges.FourStates.isNotS, ObeliskV6.Bridges.FourStates.bothS),
  (ObeliskV6.Bridges.FourStates.bothS, ObeliskV6.Bridges.FourStates.bothS)]
-/
#guard_msgs in
#print ObeliskV6.Bridges.FourStates.unordered

/--
info: 'ObeliskV6.Bridges.FourStates.R_loses_one' does not depend on any axioms
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.FourStates.R_loses_one

/--
info: ObeliskV6.Bridges.FourStates.R_loses_one :
  (List.map
            (fun (p : ObeliskV6.Bridges.FourStates.S × ObeliskV6.Bridges.FourStates.S) =>
              ObeliskV6.Bridges.FourStates.R p.fst p.snd)
            ObeliskV6.Bridges.FourStates.unordered).eraseDups.length =
      9 ∧
    ObeliskV6.Bridges.FourStates.unordered.length = 10
-/
#guard_msgs in
#check ObeliskV6.Bridges.FourStates.R_loses_one

/--
info: def ObeliskV6.Bridges.FourStates.sq4 : Nat → Nat → Nat :=
fun (x y : Nat) => (2 * x + 4 - y % 4) % 4
-/
#guard_msgs in
#print ObeliskV6.Bridges.FourStates.sq4

/--
info: def ObeliskV6.Bridges.FourStates.Bq : Nat × Nat → Nat × Nat :=
fun (p : Nat × Nat) => (ObeliskV6.Bridges.FourStates.sq4 p.fst p.snd, p.fst)
-/
#guard_msgs in
#print ObeliskV6.Bridges.FourStates.Bq

/--
info: def ObeliskV6.Bridges.FourStates.Bqinv : Nat × Nat → Nat × Nat :=
fun (p : Nat × Nat) => (p.snd, ObeliskV6.Bridges.FourStates.sq4 p.snd p.fst)
-/
#guard_msgs in
#print ObeliskV6.Bridges.FourStates.Bqinv

/--
info: def ObeliskV6.Bridges.FourStates.L4 : List Nat :=
[0, 1, 2, 3]
-/
#guard_msgs in
#print ObeliskV6.Bridges.FourStates.L4

/--
info: def ObeliskV6.Bridges.FourStates.pairs4 : List (Nat × Nat) :=
List.flatMap (fun (a : Nat) => List.map (fun (b : Nat) => (a, b)) ObeliskV6.Bridges.FourStates.L4)
  ObeliskV6.Bridges.FourStates.L4
-/
#guard_msgs in
#print ObeliskV6.Bridges.FourStates.pairs4

/--
info: 'ObeliskV6.Bridges.FourStates.B_invertible' does not depend on any axioms
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.FourStates.B_invertible

/--
info: ObeliskV6.Bridges.FourStates.B_invertible :
  (ObeliskV6.Bridges.FourStates.pairs4.all fun (p : Nat × Nat) =>
      ObeliskV6.Bridges.FourStates.Bqinv (ObeliskV6.Bridges.FourStates.Bq p) == p &&
        ObeliskV6.Bridges.FourStates.Bq (ObeliskV6.Bridges.FourStates.Bqinv p) == p) =
    true
-/
#guard_msgs in
#check ObeliskV6.Bridges.FourStates.B_invertible

/--
info: def ObeliskV6.Bridges.FourStates.B12 : Nat × Nat × Nat → Nat × Nat × Nat :=
fun (t : Nat × Nat × Nat) =>
  have r := ObeliskV6.Bridges.FourStates.Bq (t.fst, t.snd.fst);
  (r.fst, r.snd, t.snd.snd)
-/
#guard_msgs in
#print ObeliskV6.Bridges.FourStates.B12

/--
info: def ObeliskV6.Bridges.FourStates.B23 : Nat × Nat × Nat → Nat × Nat × Nat :=
fun (t : Nat × Nat × Nat) =>
  have r := ObeliskV6.Bridges.FourStates.Bq (t.snd.fst, t.snd.snd);
  (t.fst, r.fst, r.snd)
-/
#guard_msgs in
#print ObeliskV6.Bridges.FourStates.B23

/--
info: 'ObeliskV6.Bridges.FourStates.B_braid' does not depend on any axioms
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.FourStates.B_braid

/--
info: ObeliskV6.Bridges.FourStates.B_braid :
  ((List.flatMap
          (fun (a : Nat) =>
            List.flatMap (fun (b : Nat) => List.map (fun (c : Nat) => (a, b, c)) ObeliskV6.Bridges.FourStates.L4)
              ObeliskV6.Bridges.FourStates.L4)
          ObeliskV6.Bridges.FourStates.L4).all
      fun (t : Nat × Nat × Nat) =>
      ObeliskV6.Bridges.FourStates.B12 (ObeliskV6.Bridges.FourStates.B23 (ObeliskV6.Bridges.FourStates.B12 t)) ==
        ObeliskV6.Bridges.FourStates.B23 (ObeliskV6.Bridges.FourStates.B12 (ObeliskV6.Bridges.FourStates.B23 t))) =
    true
-/
#guard_msgs in
#check ObeliskV6.Bridges.FourStates.B_braid

/--
info: 'ObeliskV6.Bridges.FourStates.B_order' does not depend on any axioms
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.FourStates.B_order

/--
info: ObeliskV6.Bridges.FourStates.B_order :
  (ObeliskV6.Bridges.FourStates.pairs4.any fun (p : Nat × Nat) =>
        ObeliskV6.Bridges.FourStates.Bq (ObeliskV6.Bridges.FourStates.Bq p) != p) =
      true ∧
    (ObeliskV6.Bridges.FourStates.pairs4.all fun (p : Nat × Nat) =>
        ObeliskV6.Bridges.FourStates.Bq
            (ObeliskV6.Bridges.FourStates.Bq (ObeliskV6.Bridges.FourStates.Bq (ObeliskV6.Bridges.FourStates.Bq p))) ==
          p) =
      true
-/
#guard_msgs in
#check ObeliskV6.Bridges.FourStates.B_order

/--
info: 'ObeliskV6.Bridges.FourStates.hopf_colourings' does not depend on any axioms
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.FourStates.hopf_colourings

/--
info: ObeliskV6.Bridges.FourStates.hopf_colourings :
  (List.filter (fun (p : Nat × Nat) => ObeliskV6.Bridges.FourStates.Bq (ObeliskV6.Bridges.FourStates.Bq p) == p)
          ObeliskV6.Bridges.FourStates.pairs4).length =
      8 ∧
    ObeliskV6.Bridges.FourStates.pairs4.length = 16
-/
#guard_msgs in
#check ObeliskV6.Bridges.FourStates.hopf_colourings

/--
info: def ObeliskV6.Bridges.FourStates.q1 : Nat → Nat :=
fun (y : Nat) => ObeliskV6.Bridges.FourStates.sq4 1 y
-/
#guard_msgs in
#print ObeliskV6.Bridges.FourStates.q1

/--
info: def ObeliskV6.Bridges.FourStates.q2 : Nat → Nat :=
fun (y : Nat) => ObeliskV6.Bridges.FourStates.sq4 0 y
-/
#guard_msgs in
#print ObeliskV6.Bridges.FourStates.q2

/--
info: 'ObeliskV6.Bridges.FourStates.inner_is_klein' does not depend on any axioms
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.FourStates.inner_is_klein

/--
info: ObeliskV6.Bridges.FourStates.inner_is_klein :
  ObeliskV6.Bridges.FourStates.q1 0 = 2 ∧
    ObeliskV6.Bridges.FourStates.q1 2 = 0 ∧
      ObeliskV6.Bridges.FourStates.q1 1 = 1 ∧
        ObeliskV6.Bridges.FourStates.q1 3 = 3 ∧
          ObeliskV6.Bridges.FourStates.q2 1 = 3 ∧
            ObeliskV6.Bridges.FourStates.q2 3 = 1 ∧
              ObeliskV6.Bridges.FourStates.q2 0 = 0 ∧
                ObeliskV6.Bridges.FourStates.q2 2 = 2 ∧
                  (ObeliskV6.Bridges.FourStates.L4.all fun (x : Nat) =>
                        ObeliskV6.Bridges.FourStates.L4.all fun (y : Nat) =>
                          ObeliskV6.Bridges.FourStates.sq4 x y == ObeliskV6.Bridges.FourStates.sq4 (x % 2) y) =
                      true ∧
                    (ObeliskV6.Bridges.FourStates.L4.all fun (y : Nat) =>
                        ObeliskV6.Bridges.FourStates.q1 (ObeliskV6.Bridges.FourStates.q2 y) ==
                          ObeliskV6.Bridges.FourStates.q2 (ObeliskV6.Bridges.FourStates.q1 y)) =
                      true
-/
#guard_msgs in
#check ObeliskV6.Bridges.FourStates.inner_is_klein

/--
info: 'ObeliskV6.Bridges.FourStates.B_equivariant' does not depend on any axioms
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.FourStates.B_equivariant

/--
info: ObeliskV6.Bridges.FourStates.B_equivariant :
  (ObeliskV6.Bridges.FourStates.pairs4.all fun (p : Nat × Nat) =>
      ObeliskV6.Bridges.FourStates.Bq (ObeliskV6.Bridges.FourStates.q1 p.fst, ObeliskV6.Bridges.FourStates.q1 p.snd) ==
          (ObeliskV6.Bridges.FourStates.q1 (ObeliskV6.Bridges.FourStates.Bq p).fst,
            ObeliskV6.Bridges.FourStates.q1 (ObeliskV6.Bridges.FourStates.Bq p).snd) &&
        ObeliskV6.Bridges.FourStates.Bq
            (ObeliskV6.Bridges.FourStates.q2 p.fst, ObeliskV6.Bridges.FourStates.q2 p.snd) ==
          (ObeliskV6.Bridges.FourStates.q2 (ObeliskV6.Bridges.FourStates.Bq p).fst,
            ObeliskV6.Bridges.FourStates.q2 (ObeliskV6.Bridges.FourStates.Bq p).snd)) =
    true
-/
#guard_msgs in
#check ObeliskV6.Bridges.FourStates.B_equivariant

/--
info: def ObeliskV6.Bridges.FourStates.fuse : ObeliskV6.Bridges.FourStates.S →
  ObeliskV6.Bridges.FourStates.S → ObeliskV6.Bridges.FourStates.S :=
fun (p q : ObeliskV6.Bridges.FourStates.S) => (p.fst ^^ q.fst, p.snd ^^ q.snd)
-/
#guard_msgs in
#print ObeliskV6.Bridges.FourStates.fuse

/--
info: 'ObeliskV6.Bridges.FourStates.d2_moves_unit' does not depend on any axioms
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.FourStates.d2_moves_unit

/--
info: ObeliskV6.Bridges.FourStates.d2_moves_unit :
  ObeliskV6.Bridges.FourStates.d2 ObeliskV6.Bridges.FourStates.neitherS ≠ ObeliskV6.Bridges.FourStates.neitherS
-/
#guard_msgs in
#check ObeliskV6.Bridges.FourStates.d2_moves_unit

/--
info: 'ObeliskV6.Bridges.FourStates.d1_is_em' does not depend on any axioms
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.FourStates.d1_is_em

/--
info: ObeliskV6.Bridges.FourStates.d1_is_em :
  ObeliskV6.Bridges.FourStates.d1 ObeliskV6.Bridges.FourStates.neitherS = ObeliskV6.Bridges.FourStates.neitherS ∧
    ObeliskV6.Bridges.FourStates.d1 ObeliskV6.Bridges.FourStates.bothS = ObeliskV6.Bridges.FourStates.bothS ∧
      ObeliskV6.Bridges.FourStates.d1 ObeliskV6.Bridges.FourStates.isS = ObeliskV6.Bridges.FourStates.isNotS ∧
        (ObeliskV6.Bridges.FourStates.all4.all fun (p : ObeliskV6.Bridges.FourStates.S) =>
            ObeliskV6.Bridges.FourStates.all4.all fun (q : ObeliskV6.Bridges.FourStates.S) =>
              ObeliskV6.Bridges.FourStates.d1 (ObeliskV6.Bridges.FourStates.fuse p q) ==
                ObeliskV6.Bridges.FourStates.fuse (ObeliskV6.Bridges.FourStates.d1 p)
                  (ObeliskV6.Bridges.FourStates.d1 q)) =
          true
-/
#guard_msgs in
#check ObeliskV6.Bridges.FourStates.d1_is_em

/--
info: 'ObeliskV6.Bridges.FourStates.merge_not_fusion' does not depend on any axioms
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.FourStates.merge_not_fusion

/--
info: ObeliskV6.Bridges.FourStates.merge_not_fusion :
  ObeliskV6.Bridges.FourStates.join ObeliskV6.Bridges.FourStates.isS ObeliskV6.Bridges.FourStates.isS =
      ObeliskV6.Bridges.FourStates.isS ∧
    ObeliskV6.Bridges.FourStates.fuse ObeliskV6.Bridges.FourStates.isS ObeliskV6.Bridges.FourStates.isS =
      ObeliskV6.Bridges.FourStates.neitherS
-/
#guard_msgs in
#check ObeliskV6.Bridges.FourStates.merge_not_fusion

/--
info: 'ObeliskV6.Bridges.FourStates.holonomy_gauge_invariant' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.FourStates.holonomy_gauge_invariant

/--
info: ObeliskV6.Bridges.FourStates.holonomy_gauge_invariant (e v : Nat → Bool) (m : Nat) (hm : 0 < m) :
  ObeliskV6.Cocycles.SpinRing.holonomy (fun (i : Nat) => e i ^^ (v i ^^ v ((i + 1) % m))) m =
    ObeliskV6.Cocycles.SpinRing.holonomy e m
-/
#guard_msgs in
#check ObeliskV6.Bridges.FourStates.holonomy_gauge_invariant
