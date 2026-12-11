import ObeliskV6.Bridges.SwapPartition

/-! # Guard entries for `ObeliskV6.Bridges.SwapPartition`. See `Guardrails.lean` for the rules. -/

set_option pp.funBinderTypes true
set_option pp.coercions.types true

/-! ## ObeliskV6.Bridges.SwapPartition — `core/ObeliskV6/Bridges/SwapPartition.lean` -/

/--
info: def ObeliskV6.Bridges.SwapPartition.extT : ObeliskV6.Bridges.SwapExtension.Gt →
  ObeliskV6.Bridges.SwapExtension.Gt → ObeliskV6.Bridges.QuaternionClass.Q → ObeliskV6.Bridges.SwapExtension.Gt :=
fun (A B : ObeliskV6.Bridges.SwapExtension.Gt) (q : ObeliskV6.Bridges.QuaternionClass.Q) =>
  have k := ObeliskV6.Bridges.SwapExtension.tmul A B;
  have m := ObeliskV6.Bridges.SwapExtension.tmul A A;
  match (↑q : Nat) with
  | 0 => 0
  | 1 => A
  | 2 => B
  | 3 => k
  | 4 => m
  | 5 => ObeliskV6.Bridges.SwapExtension.tmul m A
  | 6 => ObeliskV6.Bridges.SwapExtension.tmul m B
  | x => ObeliskV6.Bridges.SwapExtension.tmul m k
-/
#guard_msgs in
#print ObeliskV6.Bridges.SwapPartition.extT

/--
info: def ObeliskV6.Bridges.SwapPartition.isHomT : ObeliskV6.Bridges.SwapExtension.Gt × ObeliskV6.Bridges.SwapExtension.Gt →
  Bool :=
fun (p : ObeliskV6.Bridges.SwapExtension.Gt × ObeliskV6.Bridges.SwapExtension.Gt) =>
  (List.finRange 8).all fun (g : Fin 8) =>
    (List.finRange 8).all fun (h : Fin 8) =>
      ObeliskV6.Bridges.SwapPartition.extT p.fst p.snd (ObeliskV6.Bridges.QuaternionClass.mul g h) ==
        ObeliskV6.Bridges.SwapExtension.tmul (ObeliskV6.Bridges.SwapPartition.extT p.fst p.snd g)
          (ObeliskV6.Bridges.SwapPartition.extT p.fst p.snd h)
-/
#guard_msgs in
#print ObeliskV6.Bridges.SwapPartition.isHomT

/--
info: def ObeliskV6.Bridges.SwapPartition.homsT : List
  (ObeliskV6.Bridges.SwapExtension.Gt × ObeliskV6.Bridges.SwapExtension.Gt) :=
List.filter ObeliskV6.Bridges.SwapPartition.isHomT
  (List.flatMap (fun (a : Fin 32) => List.map (fun (b : Fin 32) => (a, b)) (List.finRange 32)) (List.finRange 32))
-/
#guard_msgs in
#print ObeliskV6.Bridges.SwapPartition.homsT

/--
info: def ObeliskV6.Bridges.SwapPartition.sig : ObeliskV6.Bridges.SwapExtension.Gt → Nat :=
fun (u : ObeliskV6.Bridges.SwapExtension.Gt) => (↑u : Nat) / 16
-/
#guard_msgs in
#print ObeliskV6.Bridges.SwapPartition.sig

/--
info: def ObeliskV6.Bridges.SwapPartition.crossT : ObeliskV6.Bridges.SwapExtension.Gt →
  List
      (Int ×
        ObeliskV6.Bridges.SwapExtension.Gt × ObeliskV6.Bridges.SwapExtension.Gt × ObeliskV6.Bridges.SwapExtension.Gt) →
    List
      (Int ×
        ObeliskV6.Bridges.SwapExtension.Gt ×
          ObeliskV6.Bridges.SwapExtension.Gt ×
            ObeliskV6.Bridges.SwapExtension.Gt × ObeliskV6.Bridges.SwapExtension.Gt) :=
fun (g : ObeliskV6.Bridges.SwapExtension.Gt)
    (c :
      List
        (Int ×
          ObeliskV6.Bridges.SwapExtension.Gt ×
            ObeliskV6.Bridges.SwapExtension.Gt × ObeliskV6.Bridges.SwapExtension.Gt)) =>
  List.flatMap
    (fun
        (s :
          Int ×
            ObeliskV6.Bridges.SwapExtension.Gt ×
              ObeliskV6.Bridges.SwapExtension.Gt × ObeliskV6.Bridges.SwapExtension.Gt) =>
      [(s.fst, g, s.snd.fst, s.snd.snd.fst, s.snd.snd.snd), (-s.fst, s.snd.fst, g, s.snd.snd.fst, s.snd.snd.snd),
        (s.fst, s.snd.fst, s.snd.snd.fst, g, s.snd.snd.snd), (-s.fst, s.snd.fst, s.snd.snd.fst, s.snd.snd.snd, g)])
    c
-/
#guard_msgs in
#print ObeliskV6.Bridges.SwapPartition.crossT

/--
info: def ObeliskV6.Bridges.SwapPartition.pushT : ObeliskV6.Bridges.SwapExtension.Gt × ObeliskV6.Bridges.SwapExtension.Gt →
  List
    (Int ×
      ObeliskV6.Bridges.SwapExtension.Gt × ObeliskV6.Bridges.SwapExtension.Gt × ObeliskV6.Bridges.SwapExtension.Gt) :=
fun (p : ObeliskV6.Bridges.SwapExtension.Gt × ObeliskV6.Bridges.SwapExtension.Gt) =>
  List.map
    (fun
        (t :
          Int ×
            ObeliskV6.Bridges.QuaternionClass.Q ×
              ObeliskV6.Bridges.QuaternionClass.Q × ObeliskV6.Bridges.QuaternionClass.Q) =>
      (t.fst, ObeliskV6.Bridges.SwapPartition.extT p.fst p.snd t.snd.fst,
        ObeliskV6.Bridges.SwapPartition.extT p.fst p.snd t.snd.snd.fst,
        ObeliskV6.Bridges.SwapPartition.extT p.fst p.snd t.snd.snd.snd))
    ObeliskV6.Bridges.QuaternionClass.cyc
-/
#guard_msgs in
#print ObeliskV6.Bridges.SwapPartition.pushT

/--
info: def ObeliskV6.Bridges.SwapPartition.par : (ObeliskV6.Bridges.SwapExtension.Gt →
    ObeliskV6.Bridges.SwapExtension.Gt →
      ObeliskV6.Bridges.SwapExtension.Gt → ObeliskV6.Bridges.SwapExtension.Gt → Nat) →
  List
      (Int ×
        ObeliskV6.Bridges.SwapExtension.Gt ×
          ObeliskV6.Bridges.SwapExtension.Gt ×
            ObeliskV6.Bridges.SwapExtension.Gt × ObeliskV6.Bridges.SwapExtension.Gt) →
    Int :=
fun
    (w :
      ObeliskV6.Bridges.SwapExtension.Gt →
        ObeliskV6.Bridges.SwapExtension.Gt →
          ObeliskV6.Bridges.SwapExtension.Gt → ObeliskV6.Bridges.SwapExtension.Gt → Nat)
    (c :
      List
        (Int ×
          ObeliskV6.Bridges.SwapExtension.Gt ×
            ObeliskV6.Bridges.SwapExtension.Gt ×
              ObeliskV6.Bridges.SwapExtension.Gt × ObeliskV6.Bridges.SwapExtension.Gt)) =>
  (List.map
        (fun
            (t :
              Int ×
                ObeliskV6.Bridges.SwapExtension.Gt ×
                  ObeliskV6.Bridges.SwapExtension.Gt ×
                    ObeliskV6.Bridges.SwapExtension.Gt × ObeliskV6.Bridges.SwapExtension.Gt) =>
          t.fst * (↑(w t.snd.fst t.snd.snd.fst t.snd.snd.snd.fst t.snd.snd.snd.snd) : Int))
        c).sum %
    2
-/
#guard_msgs in
#print ObeliskV6.Bridges.SwapPartition.par

/--
info: def ObeliskV6.Bridges.SwapPartition.centT : ObeliskV6.Bridges.SwapExtension.Gt × ObeliskV6.Bridges.SwapExtension.Gt →
  List ObeliskV6.Bridges.SwapExtension.Gt :=
fun (p : ObeliskV6.Bridges.SwapExtension.Gt × ObeliskV6.Bridges.SwapExtension.Gt) =>
  List.filter
    (fun (g : ObeliskV6.Bridges.SwapExtension.Gt) =>
      ObeliskV6.Bridges.SwapExtension.tmul g p.fst == ObeliskV6.Bridges.SwapExtension.tmul p.fst g &&
        ObeliskV6.Bridges.SwapExtension.tmul g p.snd == ObeliskV6.Bridges.SwapExtension.tmul p.snd g)
    (List.finRange 32)
-/
#guard_msgs in
#print ObeliskV6.Bridges.SwapPartition.centT

/--
info: def ObeliskV6.Bridges.SwapPartition.zSum : (ObeliskV6.Bridges.SwapExtension.Gt →
    ObeliskV6.Bridges.SwapExtension.Gt →
      ObeliskV6.Bridges.SwapExtension.Gt → ObeliskV6.Bridges.SwapExtension.Gt → Nat) →
  List (ObeliskV6.Bridges.SwapExtension.Gt × ObeliskV6.Bridges.SwapExtension.Gt) → Int :=
fun
    (w :
      ObeliskV6.Bridges.SwapExtension.Gt →
        ObeliskV6.Bridges.SwapExtension.Gt →
          ObeliskV6.Bridges.SwapExtension.Gt → ObeliskV6.Bridges.SwapExtension.Gt → Nat)
    (l : List (ObeliskV6.Bridges.SwapExtension.Gt × ObeliskV6.Bridges.SwapExtension.Gt)) =>
  (List.map
      (fun (p : ObeliskV6.Bridges.SwapExtension.Gt × ObeliskV6.Bridges.SwapExtension.Gt) =>
        (List.map
            (fun (g : ObeliskV6.Bridges.SwapExtension.Gt) =>
              if
                  ObeliskV6.Bridges.SwapPartition.par w
                      (ObeliskV6.Bridges.SwapPartition.crossT g (ObeliskV6.Bridges.SwapPartition.pushT p)) =
                    0 then
                1
              else -1)
            (ObeliskV6.Bridges.SwapPartition.centT p)).sum)
      l).sum
-/
#guard_msgs in
#print ObeliskV6.Bridges.SwapPartition.zSum

/--
info: def ObeliskV6.Bridges.SwapPartition.thirtytwoZ : (ObeliskV6.Bridges.SwapExtension.Gt →
    ObeliskV6.Bridges.SwapExtension.Gt →
      ObeliskV6.Bridges.SwapExtension.Gt → ObeliskV6.Bridges.SwapExtension.Gt → Nat) →
  Int :=
fun
    (w :
      ObeliskV6.Bridges.SwapExtension.Gt →
        ObeliskV6.Bridges.SwapExtension.Gt →
          ObeliskV6.Bridges.SwapExtension.Gt → ObeliskV6.Bridges.SwapExtension.Gt → Nat) =>
  ObeliskV6.Bridges.SwapPartition.zSum w ObeliskV6.Bridges.SwapPartition.homsT
-/
#guard_msgs in
#print ObeliskV6.Bridges.SwapPartition.thirtytwoZ

/--
info: 'ObeliskV6.Bridges.SwapPartition.zSum_append' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.SwapPartition.zSum_append

/--
info: ObeliskV6.Bridges.SwapPartition.zSum_append
  (w :
    ObeliskV6.Bridges.SwapExtension.Gt →
      ObeliskV6.Bridges.SwapExtension.Gt →
        ObeliskV6.Bridges.SwapExtension.Gt → ObeliskV6.Bridges.SwapExtension.Gt → Nat)
  (l l' : List (ObeliskV6.Bridges.SwapExtension.Gt × ObeliskV6.Bridges.SwapExtension.Gt)) :
  ObeliskV6.Bridges.SwapPartition.zSum w (l ++ l') =
    ObeliskV6.Bridges.SwapPartition.zSum w l + ObeliskV6.Bridges.SwapPartition.zSum w l'
-/
#guard_msgs in
#check ObeliskV6.Bridges.SwapPartition.zSum_append

/--
info: def ObeliskV6.Bridges.SwapPartition.homs0 : List
  (ObeliskV6.Bridges.SwapExtension.Gt × ObeliskV6.Bridges.SwapExtension.Gt) :=
[(0, 0), (0, 4), (0, 8), (0, 12), (0, 16), (0, 19), (0, 20), (0, 23), (0, 24), (0, 27), (0, 28), (0, 31), (1, 2),
  (1, 3), (1, 6), (1, 7), (1, 10), (1, 11), (1, 14), (1, 15), (2, 1), (2, 3), (2, 5), (2, 7), (2, 9), (2, 11)]
-/
#guard_msgs in
#print ObeliskV6.Bridges.SwapPartition.homs0

/--
info: def ObeliskV6.Bridges.SwapPartition.homs1 : List
  (ObeliskV6.Bridges.SwapExtension.Gt × ObeliskV6.Bridges.SwapExtension.Gt) :=
[(2, 13), (2, 15), (3, 1), (3, 2), (3, 5), (3, 6), (3, 9), (3, 10), (3, 13), (3, 14), (4, 0), (4, 4), (4, 8), (4, 12),
  (4, 16), (4, 19), (4, 20), (4, 23), (4, 24), (4, 27), (4, 28), (4, 31), (5, 2), (5, 3), (5, 6), (5, 7)]
-/
#guard_msgs in
#print ObeliskV6.Bridges.SwapPartition.homs1

/--
info: def ObeliskV6.Bridges.SwapPartition.homs2 : List
  (ObeliskV6.Bridges.SwapExtension.Gt × ObeliskV6.Bridges.SwapExtension.Gt) :=
[(5, 10), (5, 11), (5, 14), (5, 15), (6, 1), (6, 3), (6, 5), (6, 7), (6, 9), (6, 11), (6, 13), (6, 15), (7, 1), (7, 2),
  (7, 5), (7, 6), (7, 9), (7, 10), (7, 13), (7, 14), (8, 0), (8, 4), (8, 8), (8, 12), (8, 16), (8, 19)]
-/
#guard_msgs in
#print ObeliskV6.Bridges.SwapPartition.homs2

/--
info: def ObeliskV6.Bridges.SwapPartition.homs3 : List
  (ObeliskV6.Bridges.SwapExtension.Gt × ObeliskV6.Bridges.SwapExtension.Gt) :=
[(8, 20), (8, 23), (8, 24), (8, 27), (8, 28), (8, 31), (9, 2), (9, 3), (9, 6), (9, 7), (9, 10), (9, 11), (9, 14),
  (9, 15), (10, 1), (10, 3), (10, 5), (10, 7), (10, 9), (10, 11), (10, 13), (10, 15), (11, 1), (11, 2), (11, 5),
  (11, 6)]
-/
#guard_msgs in
#print ObeliskV6.Bridges.SwapPartition.homs3

/--
info: def ObeliskV6.Bridges.SwapPartition.homs4 : List
  (ObeliskV6.Bridges.SwapExtension.Gt × ObeliskV6.Bridges.SwapExtension.Gt) :=
[(11, 9), (11, 10), (11, 13), (11, 14), (12, 0), (12, 4), (12, 8), (12, 12), (12, 16), (12, 19), (12, 20), (12, 23),
  (12, 24), (12, 27), (12, 28), (12, 31), (13, 2), (13, 3), (13, 6), (13, 7), (13, 10), (13, 11), (13, 14), (13, 15),
  (14, 1), (14, 3)]
-/
#guard_msgs in
#print ObeliskV6.Bridges.SwapPartition.homs4

/--
info: def ObeliskV6.Bridges.SwapPartition.homs5 : List
  (ObeliskV6.Bridges.SwapExtension.Gt × ObeliskV6.Bridges.SwapExtension.Gt) :=
[(14, 5), (14, 7), (14, 9), (14, 11), (14, 13), (14, 15), (15, 1), (15, 2), (15, 5), (15, 6), (15, 9), (15, 10),
  (15, 13), (15, 14), (16, 0), (16, 4), (16, 8), (16, 12), (16, 16), (16, 20), (16, 24), (16, 28), (19, 0), (19, 4),
  (19, 8), (19, 12)]
-/
#guard_msgs in
#print ObeliskV6.Bridges.SwapPartition.homs5

/--
info: def ObeliskV6.Bridges.SwapPartition.homs6 : List
  (ObeliskV6.Bridges.SwapExtension.Gt × ObeliskV6.Bridges.SwapExtension.Gt) :=
[(19, 19), (19, 23), (19, 27), (19, 31), (20, 0), (20, 4), (20, 8), (20, 12), (20, 16), (20, 20), (20, 24), (20, 28),
  (23, 0), (23, 4), (23, 8), (23, 12), (23, 19), (23, 23), (23, 27), (23, 31), (24, 0), (24, 4), (24, 8), (24, 12),
  (24, 16), (24, 20)]
-/
#guard_msgs in
#print ObeliskV6.Bridges.SwapPartition.homs6

/--
info: def ObeliskV6.Bridges.SwapPartition.homs7 : List
  (ObeliskV6.Bridges.SwapExtension.Gt × ObeliskV6.Bridges.SwapExtension.Gt) :=
[(24, 24), (24, 28), (27, 0), (27, 4), (27, 8), (27, 12), (27, 19), (27, 23), (27, 27), (27, 31), (28, 0), (28, 4),
  (28, 8), (28, 12), (28, 16), (28, 20), (28, 24), (28, 28), (31, 0), (31, 4), (31, 8), (31, 12), (31, 19), (31, 23),
  (31, 27), (31, 31)]
-/
#guard_msgs in
#print ObeliskV6.Bridges.SwapPartition.homs7

/--
info: 'ObeliskV6.Bridges.SwapPartition.homsT_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.SwapPartition.homsT_eq

/--
info: ObeliskV6.Bridges.SwapPartition.homsT_eq :
  ObeliskV6.Bridges.SwapPartition.homsT =
    ObeliskV6.Bridges.SwapPartition.homs0 ++ ObeliskV6.Bridges.SwapPartition.homs1 ++
                ObeliskV6.Bridges.SwapPartition.homs2 ++
              ObeliskV6.Bridges.SwapPartition.homs3 ++
            ObeliskV6.Bridges.SwapPartition.homs4 ++
          ObeliskV6.Bridges.SwapPartition.homs5 ++
        ObeliskV6.Bridges.SwapPartition.homs6 ++
      ObeliskV6.Bridges.SwapPartition.homs7
-/
#guard_msgs in
#check ObeliskV6.Bridges.SwapPartition.homsT_eq

/--
info: 'ObeliskV6.Bridges.SwapPartition.homsT_length' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.SwapPartition.homsT_length

/--
info: ObeliskV6.Bridges.SwapPartition.homsT_length : ObeliskV6.Bridges.SwapPartition.homsT.length = 208
-/
#guard_msgs in
#check ObeliskV6.Bridges.SwapPartition.homsT_length

/--
info: 'ObeliskV6.Bridges.SwapPartition.homsT_odd' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.SwapPartition.homsT_odd

/--
info: ObeliskV6.Bridges.SwapPartition.homsT_odd :
  (List.filter
        (fun (p : ObeliskV6.Bridges.SwapExtension.Gt × ObeliskV6.Bridges.SwapExtension.Gt) =>
          ObeliskV6.Bridges.SwapPartition.sig p.fst == 1 || ObeliskV6.Bridges.SwapPartition.sig p.snd == 1)
        ObeliskV6.Bridges.SwapPartition.homsT).length =
    96
-/
#guard_msgs in
#check ObeliskV6.Bridges.SwapPartition.homsT_odd

/--
info: 'ObeliskV6.Bridges.SwapPartition.thirtytwoZ_split' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.SwapPartition.thirtytwoZ_split

/--
info: ObeliskV6.Bridges.SwapPartition.thirtytwoZ_split
  (w :
    ObeliskV6.Bridges.SwapExtension.Gt →
      ObeliskV6.Bridges.SwapExtension.Gt →
        ObeliskV6.Bridges.SwapExtension.Gt → ObeliskV6.Bridges.SwapExtension.Gt → Nat) :
  ObeliskV6.Bridges.SwapPartition.thirtytwoZ w =
    ObeliskV6.Bridges.SwapPartition.zSum w ObeliskV6.Bridges.SwapPartition.homs0 +
                  ObeliskV6.Bridges.SwapPartition.zSum w ObeliskV6.Bridges.SwapPartition.homs1 +
                ObeliskV6.Bridges.SwapPartition.zSum w ObeliskV6.Bridges.SwapPartition.homs2 +
              ObeliskV6.Bridges.SwapPartition.zSum w ObeliskV6.Bridges.SwapPartition.homs3 +
            ObeliskV6.Bridges.SwapPartition.zSum w ObeliskV6.Bridges.SwapPartition.homs4 +
          ObeliskV6.Bridges.SwapPartition.zSum w ObeliskV6.Bridges.SwapPartition.homs5 +
        ObeliskV6.Bridges.SwapPartition.zSum w ObeliskV6.Bridges.SwapPartition.homs6 +
      ObeliskV6.Bridges.SwapPartition.zSum w ObeliskV6.Bridges.SwapPartition.homs7
-/
#guard_msgs in
#check ObeliskV6.Bridges.SwapPartition.thirtytwoZ_split

/--
info: 'ObeliskV6.Bridges.SwapPartition.untwisted_0' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.SwapPartition.untwisted_0

/--
info: ObeliskV6.Bridges.SwapPartition.untwisted_0 :
  ObeliskV6.Bridges.SwapPartition.zSum (fun (x x_1 x_2 x_3 : ObeliskV6.Bridges.SwapExtension.Gt) => 0)
      ObeliskV6.Bridges.SwapPartition.homs0 =
    248
-/
#guard_msgs in
#check ObeliskV6.Bridges.SwapPartition.untwisted_0

/--
info: 'ObeliskV6.Bridges.SwapPartition.untwisted_1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.SwapPartition.untwisted_1

/--
info: ObeliskV6.Bridges.SwapPartition.untwisted_1 :
  ObeliskV6.Bridges.SwapPartition.zSum (fun (x x_1 x_2 x_3 : ObeliskV6.Bridges.SwapExtension.Gt) => 0)
      ObeliskV6.Bridges.SwapPartition.homs1 =
    248
-/
#guard_msgs in
#check ObeliskV6.Bridges.SwapPartition.untwisted_1

/--
info: 'ObeliskV6.Bridges.SwapPartition.untwisted_2' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.SwapPartition.untwisted_2

/--
info: ObeliskV6.Bridges.SwapPartition.untwisted_2 :
  ObeliskV6.Bridges.SwapPartition.zSum (fun (x x_1 x_2 x_3 : ObeliskV6.Bridges.SwapExtension.Gt) => 0)
      ObeliskV6.Bridges.SwapPartition.homs2 =
    224
-/
#guard_msgs in
#check ObeliskV6.Bridges.SwapPartition.untwisted_2

/--
info: 'ObeliskV6.Bridges.SwapPartition.untwisted_3' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.SwapPartition.untwisted_3

/--
info: ObeliskV6.Bridges.SwapPartition.untwisted_3 :
  ObeliskV6.Bridges.SwapPartition.zSum (fun (x x_1 x_2 x_3 : ObeliskV6.Bridges.SwapExtension.Gt) => 0)
      ObeliskV6.Bridges.SwapPartition.homs3 =
    128
-/
#guard_msgs in
#check ObeliskV6.Bridges.SwapPartition.untwisted_3

/--
info: 'ObeliskV6.Bridges.SwapPartition.untwisted_4' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.SwapPartition.untwisted_4

/--
info: ObeliskV6.Bridges.SwapPartition.untwisted_4 :
  ObeliskV6.Bridges.SwapPartition.zSum (fun (x x_1 x_2 x_3 : ObeliskV6.Bridges.SwapExtension.Gt) => 0)
      ObeliskV6.Bridges.SwapPartition.homs4 =
    248
-/
#guard_msgs in
#check ObeliskV6.Bridges.SwapPartition.untwisted_4

/--
info: 'ObeliskV6.Bridges.SwapPartition.untwisted_5' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.SwapPartition.untwisted_5

/--
info: ObeliskV6.Bridges.SwapPartition.untwisted_5 :
  ObeliskV6.Bridges.SwapPartition.zSum (fun (x x_1 x_2 x_3 : ObeliskV6.Bridges.SwapExtension.Gt) => 0)
      ObeliskV6.Bridges.SwapPartition.homs5 =
    152
-/
#guard_msgs in
#check ObeliskV6.Bridges.SwapPartition.untwisted_5

/--
info: 'ObeliskV6.Bridges.SwapPartition.untwisted_6' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.SwapPartition.untwisted_6

/--
info: ObeliskV6.Bridges.SwapPartition.untwisted_6 :
  ObeliskV6.Bridges.SwapPartition.zSum (fun (x x_1 x_2 x_3 : ObeliskV6.Bridges.SwapExtension.Gt) => 0)
      ObeliskV6.Bridges.SwapPartition.homs6 =
    208
-/
#guard_msgs in
#check ObeliskV6.Bridges.SwapPartition.untwisted_6

/--
info: 'ObeliskV6.Bridges.SwapPartition.untwisted_7' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.SwapPartition.untwisted_7

/--
info: ObeliskV6.Bridges.SwapPartition.untwisted_7 :
  ObeliskV6.Bridges.SwapPartition.zSum (fun (x x_1 x_2 x_3 : ObeliskV6.Bridges.SwapExtension.Gt) => 0)
      ObeliskV6.Bridges.SwapPartition.homs7 =
    208
-/
#guard_msgs in
#check ObeliskV6.Bridges.SwapPartition.untwisted_7

/--
info: 'ObeliskV6.Bridges.SwapPartition.omega_0' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.SwapPartition.omega_0

/--
info: ObeliskV6.Bridges.SwapPartition.omega_0 :
  ObeliskV6.Bridges.SwapPartition.zSum ObeliskV6.Bridges.OmegaExtension.Omega ObeliskV6.Bridges.SwapPartition.homs0 =
    192
-/
#guard_msgs in
#check ObeliskV6.Bridges.SwapPartition.omega_0

/--
info: 'ObeliskV6.Bridges.SwapPartition.omega_1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.SwapPartition.omega_1

/--
info: ObeliskV6.Bridges.SwapPartition.omega_1 :
  ObeliskV6.Bridges.SwapPartition.zSum ObeliskV6.Bridges.OmegaExtension.Omega ObeliskV6.Bridges.SwapPartition.homs1 = 96
-/
#guard_msgs in
#check ObeliskV6.Bridges.SwapPartition.omega_1

/--
info: 'ObeliskV6.Bridges.SwapPartition.omega_2' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.SwapPartition.omega_2

/--
info: ObeliskV6.Bridges.SwapPartition.omega_2 :
  ObeliskV6.Bridges.SwapPartition.zSum ObeliskV6.Bridges.OmegaExtension.Omega ObeliskV6.Bridges.SwapPartition.homs2 = 64
-/
#guard_msgs in
#check ObeliskV6.Bridges.SwapPartition.omega_2

/--
info: 'ObeliskV6.Bridges.SwapPartition.omega_3' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.SwapPartition.omega_3

/--
info: ObeliskV6.Bridges.SwapPartition.omega_3 :
  ObeliskV6.Bridges.SwapPartition.zSum ObeliskV6.Bridges.OmegaExtension.Omega ObeliskV6.Bridges.SwapPartition.homs3 = 0
-/
#guard_msgs in
#check ObeliskV6.Bridges.SwapPartition.omega_3

/--
info: 'ObeliskV6.Bridges.SwapPartition.omega_4' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.SwapPartition.omega_4

/--
info: ObeliskV6.Bridges.SwapPartition.omega_4 :
  ObeliskV6.Bridges.SwapPartition.zSum ObeliskV6.Bridges.OmegaExtension.Omega ObeliskV6.Bridges.SwapPartition.homs4 = 64
-/
#guard_msgs in
#check ObeliskV6.Bridges.SwapPartition.omega_4

/--
info: 'ObeliskV6.Bridges.SwapPartition.omega_5' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.SwapPartition.omega_5

/--
info: ObeliskV6.Bridges.SwapPartition.omega_5 :
  ObeliskV6.Bridges.SwapPartition.zSum ObeliskV6.Bridges.OmegaExtension.Omega ObeliskV6.Bridges.SwapPartition.homs5 = 48
-/
#guard_msgs in
#check ObeliskV6.Bridges.SwapPartition.omega_5

/--
info: 'ObeliskV6.Bridges.SwapPartition.omega_6' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.SwapPartition.omega_6

/--
info: ObeliskV6.Bridges.SwapPartition.omega_6 :
  ObeliskV6.Bridges.SwapPartition.zSum ObeliskV6.Bridges.OmegaExtension.Omega ObeliskV6.Bridges.SwapPartition.homs6 = 88
-/
#guard_msgs in
#check ObeliskV6.Bridges.SwapPartition.omega_6

/--
info: 'ObeliskV6.Bridges.SwapPartition.omega_7' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.SwapPartition.omega_7

/--
info: ObeliskV6.Bridges.SwapPartition.omega_7 :
  ObeliskV6.Bridges.SwapPartition.zSum ObeliskV6.Bridges.OmegaExtension.Omega ObeliskV6.Bridges.SwapPartition.homs7 = 56
-/
#guard_msgs in
#check ObeliskV6.Bridges.SwapPartition.omega_7

/--
info: 'ObeliskV6.Bridges.SwapPartition.partition_Gt' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.SwapPartition.partition_Gt

/--
info: ObeliskV6.Bridges.SwapPartition.partition_Gt :
  (ObeliskV6.Bridges.SwapPartition.thirtytwoZ fun (x x_1 x_2 x_3 : ObeliskV6.Bridges.SwapExtension.Gt) => 0) = 1664 ∧
    ObeliskV6.Bridges.SwapPartition.thirtytwoZ ObeliskV6.Bridges.OmegaExtension.Omega = 608
-/
#guard_msgs in
#check ObeliskV6.Bridges.SwapPartition.partition_Gt

/--
info: def ObeliskV6.Bridges.SwapPartition.k1 : ObeliskV6.Bridges.SwapExtension.Gt →
  ObeliskV6.Bridges.SwapExtension.Gt → ObeliskV6.Bridges.SwapExtension.Gt → ObeliskV6.Bridges.SwapExtension.Gt → Nat :=
fun (p q r z : ObeliskV6.Bridges.SwapExtension.Gt) =>
  ObeliskV6.Bridges.SwapPartition.sig p * ObeliskV6.Bridges.SwapPartition.sig q *
      ObeliskV6.Bridges.SwapPartition.sig r *
    ObeliskV6.Bridges.OmegaExtension.ta z
-/
#guard_msgs in
#print ObeliskV6.Bridges.SwapPartition.k1

/--
info: def ObeliskV6.Bridges.SwapPartition.k2 : ObeliskV6.Bridges.SwapExtension.Gt →
  ObeliskV6.Bridges.SwapExtension.Gt → ObeliskV6.Bridges.SwapExtension.Gt → ObeliskV6.Bridges.SwapExtension.Gt → Nat :=
fun (p q r z : ObeliskV6.Bridges.SwapExtension.Gt) =>
  ObeliskV6.Bridges.SwapPartition.sig p * ObeliskV6.Bridges.OmegaExtension.ta q *
      ObeliskV6.Bridges.OmegaExtension.ta r *
    ObeliskV6.Bridges.OmegaExtension.ta z
-/
#guard_msgs in
#print ObeliskV6.Bridges.SwapPartition.k2

/--
info: def ObeliskV6.Bridges.SwapPartition.k3 : ObeliskV6.Bridges.SwapExtension.Gt →
  ObeliskV6.Bridges.SwapExtension.Gt → ObeliskV6.Bridges.SwapExtension.Gt → ObeliskV6.Bridges.SwapExtension.Gt → Nat :=
fun (p q r z : ObeliskV6.Bridges.SwapExtension.Gt) =>
  ObeliskV6.Bridges.SwapPartition.sig p *
    ObeliskV6.Bridges.OmegaExtension.cbar (ObeliskV6.Bridges.OmegaExtension.toΓ q)
      (ObeliskV6.Bridges.OmegaExtension.toΓ r) (ObeliskV6.Bridges.OmegaExtension.toΓ z)
-/
#guard_msgs in
#print ObeliskV6.Bridges.SwapPartition.k3

/--
info: def ObeliskV6.Bridges.SwapPartition.OmegaPlus : Nat →
  Nat →
    Nat →
      ObeliskV6.Bridges.SwapExtension.Gt →
        ObeliskV6.Bridges.SwapExtension.Gt →
          ObeliskV6.Bridges.SwapExtension.Gt → ObeliskV6.Bridges.SwapExtension.Gt → Nat :=
fun (e1 e2 e3 : Nat) (p q r z : ObeliskV6.Bridges.SwapExtension.Gt) =>
  ObeliskV6.Bridges.OmegaExtension.Omega p q r z + e1 * ObeliskV6.Bridges.SwapPartition.k1 p q r z +
      e2 * ObeliskV6.Bridges.SwapPartition.k2 p q r z +
    e3 * ObeliskV6.Bridges.SwapPartition.k3 p q r z
-/
#guard_msgs in
#print ObeliskV6.Bridges.SwapPartition.OmegaPlus

/--
info: 'ObeliskV6.Bridges.SwapPartition.k_vanish_even' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.SwapPartition.k_vanish_even

/--
info: ObeliskV6.Bridges.SwapPartition.k_vanish_even (p q r z : ObeliskV6.Bridges.SwapExtension.Gt) :
  ObeliskV6.Bridges.SwapPartition.sig p = 0 →
    ObeliskV6.Bridges.SwapPartition.sig q = 0 →
      ObeliskV6.Bridges.SwapPartition.sig r = 0 →
        ObeliskV6.Bridges.SwapPartition.sig z = 0 →
          ObeliskV6.Bridges.SwapPartition.k1 p q r z = 0 ∧
            ObeliskV6.Bridges.SwapPartition.k2 p q r z = 0 ∧ ObeliskV6.Bridges.SwapPartition.k3 p q r z = 0
-/
#guard_msgs in
#check ObeliskV6.Bridges.SwapPartition.k_vanish_even

/--
info: 'ObeliskV6.Bridges.SwapPartition.partition_coset_000' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.SwapPartition.partition_coset_000

/--
info: ObeliskV6.Bridges.SwapPartition.partition_coset_000 :
  ObeliskV6.Bridges.SwapPartition.thirtytwoZ (ObeliskV6.Bridges.SwapPartition.OmegaPlus 0 0 0) = 608
-/
#guard_msgs in
#check ObeliskV6.Bridges.SwapPartition.partition_coset_000
