import ObeliskV6.Bridges.QuaternionPartitionFunction

/-! # Guard entries for `ObeliskV6.Bridges.QuaternionPartitionFunction`. See `Guardrails.lean` for the rules. -/

set_option pp.funBinderTypes true
set_option pp.coercions.types true

/-! ## ObeliskV6.Bridges.QuaternionPartitionFunction — `core/ObeliskV6/Bridges/QuaternionPartitionFunction.lean` -/

/--
info: def ObeliskV6.Bridges.QuaternionPartitionFunction.extG : ObeliskV6.Bridges.QuaternionFourClass.G →
  ObeliskV6.Bridges.QuaternionFourClass.G →
    ObeliskV6.Bridges.QuaternionClass.Q → ObeliskV6.Bridges.QuaternionFourClass.G :=
fun (A B : ObeliskV6.Bridges.QuaternionFourClass.G) (q : ObeliskV6.Bridges.QuaternionClass.Q) =>
  have k := ObeliskV6.Bridges.QuaternionFourClass.gmul A B;
  have m := ObeliskV6.Bridges.QuaternionFourClass.gmul A A;
  match (↑q : Nat) with
  | 0 => 0
  | 1 => A
  | 2 => B
  | 3 => k
  | 4 => m
  | 5 => ObeliskV6.Bridges.QuaternionFourClass.gmul m A
  | 6 => ObeliskV6.Bridges.QuaternionFourClass.gmul m B
  | x => ObeliskV6.Bridges.QuaternionFourClass.gmul m k
-/
#guard_msgs in
#print ObeliskV6.Bridges.QuaternionPartitionFunction.extG

/--
info: def ObeliskV6.Bridges.QuaternionPartitionFunction.isHomG : ObeliskV6.Bridges.QuaternionFourClass.G ×
    ObeliskV6.Bridges.QuaternionFourClass.G →
  Bool :=
fun (p : ObeliskV6.Bridges.QuaternionFourClass.G × ObeliskV6.Bridges.QuaternionFourClass.G) =>
  (List.finRange 8).all fun (g : Fin 8) =>
    (List.finRange 8).all fun (h : Fin 8) =>
      ObeliskV6.Bridges.QuaternionPartitionFunction.extG p.fst p.snd (ObeliskV6.Bridges.QuaternionClass.mul g h) ==
        ObeliskV6.Bridges.QuaternionFourClass.gmul (ObeliskV6.Bridges.QuaternionPartitionFunction.extG p.fst p.snd g)
          (ObeliskV6.Bridges.QuaternionPartitionFunction.extG p.fst p.snd h)
-/
#guard_msgs in
#print ObeliskV6.Bridges.QuaternionPartitionFunction.isHomG

/--
info: def ObeliskV6.Bridges.QuaternionPartitionFunction.homsG : List
  (ObeliskV6.Bridges.QuaternionFourClass.G × ObeliskV6.Bridges.QuaternionFourClass.G) :=
List.filter ObeliskV6.Bridges.QuaternionPartitionFunction.isHomG
  (List.flatMap (fun (a : Fin 16) => List.map (fun (b : Fin 16) => (a, b)) (List.finRange 16)) (List.finRange 16))
-/
#guard_msgs in
#print ObeliskV6.Bridges.QuaternionPartitionFunction.homsG

/--
info: 'ObeliskV6.Bridges.QuaternionPartitionFunction.homsG_length' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.QuaternionPartitionFunction.homsG_length

/--
info: ObeliskV6.Bridges.QuaternionPartitionFunction.homsG_length :
  ObeliskV6.Bridges.QuaternionPartitionFunction.homsG.length = 112
-/
#guard_msgs in
#check ObeliskV6.Bridges.QuaternionPartitionFunction.homsG_length

/--
info: def ObeliskV6.Bridges.QuaternionPartitionFunction.push : ObeliskV6.Bridges.QuaternionFourClass.G ×
    ObeliskV6.Bridges.QuaternionFourClass.G →
  List
      (Int ×
        ObeliskV6.Bridges.QuaternionClass.Q ×
          ObeliskV6.Bridges.QuaternionClass.Q × ObeliskV6.Bridges.QuaternionClass.Q) →
    List
      (Int ×
        ObeliskV6.Bridges.QuaternionFourClass.G ×
          ObeliskV6.Bridges.QuaternionFourClass.G × ObeliskV6.Bridges.QuaternionFourClass.G) :=
fun (p : ObeliskV6.Bridges.QuaternionFourClass.G × ObeliskV6.Bridges.QuaternionFourClass.G)
    (c :
      List
        (Int ×
          ObeliskV6.Bridges.QuaternionClass.Q ×
            ObeliskV6.Bridges.QuaternionClass.Q × ObeliskV6.Bridges.QuaternionClass.Q)) =>
  List.map
    (fun
        (t :
          Int ×
            ObeliskV6.Bridges.QuaternionClass.Q ×
              ObeliskV6.Bridges.QuaternionClass.Q × ObeliskV6.Bridges.QuaternionClass.Q) =>
      (t.fst, ObeliskV6.Bridges.QuaternionPartitionFunction.extG p.fst p.snd t.snd.fst,
        ObeliskV6.Bridges.QuaternionPartitionFunction.extG p.fst p.snd t.snd.snd.fst,
        ObeliskV6.Bridges.QuaternionPartitionFunction.extG p.fst p.snd t.snd.snd.snd))
    c
-/
#guard_msgs in
#print ObeliskV6.Bridges.QuaternionPartitionFunction.push

/--
info: def ObeliskV6.Bridges.QuaternionPartitionFunction.pint : (ObeliskV6.Bridges.QuaternionFourClass.G →
    ObeliskV6.Bridges.QuaternionFourClass.G →
      ObeliskV6.Bridges.QuaternionFourClass.G → ObeliskV6.Bridges.QuaternionFourClass.G → Nat) →
  List
      (Int ×
        ObeliskV6.Bridges.QuaternionFourClass.G ×
          ObeliskV6.Bridges.QuaternionFourClass.G ×
            ObeliskV6.Bridges.QuaternionFourClass.G × ObeliskV6.Bridges.QuaternionFourClass.G) →
    Int :=
fun
    (w :
      ObeliskV6.Bridges.QuaternionFourClass.G →
        ObeliskV6.Bridges.QuaternionFourClass.G →
          ObeliskV6.Bridges.QuaternionFourClass.G → ObeliskV6.Bridges.QuaternionFourClass.G → Nat)
    (c :
      List
        (Int ×
          ObeliskV6.Bridges.QuaternionFourClass.G ×
            ObeliskV6.Bridges.QuaternionFourClass.G ×
              ObeliskV6.Bridges.QuaternionFourClass.G × ObeliskV6.Bridges.QuaternionFourClass.G)) =>
  (List.map
      (fun
          (t :
            Int ×
              ObeliskV6.Bridges.QuaternionFourClass.G ×
                ObeliskV6.Bridges.QuaternionFourClass.G ×
                  ObeliskV6.Bridges.QuaternionFourClass.G × ObeliskV6.Bridges.QuaternionFourClass.G) =>
        t.fst * (↑(w t.snd.fst t.snd.snd.fst t.snd.snd.snd.fst t.snd.snd.snd.snd) : Int))
      c).sum
-/
#guard_msgs in
#print ObeliskV6.Bridges.QuaternionPartitionFunction.pint

/--
info: def ObeliskV6.Bridges.QuaternionPartitionFunction.phase : (ObeliskV6.Bridges.QuaternionFourClass.G →
    ObeliskV6.Bridges.QuaternionFourClass.G →
      ObeliskV6.Bridges.QuaternionFourClass.G → ObeliskV6.Bridges.QuaternionFourClass.G → Nat) →
  List
      (Int ×
        ObeliskV6.Bridges.QuaternionFourClass.G ×
          ObeliskV6.Bridges.QuaternionFourClass.G ×
            ObeliskV6.Bridges.QuaternionFourClass.G × ObeliskV6.Bridges.QuaternionFourClass.G) →
    Int :=
fun
    (w :
      ObeliskV6.Bridges.QuaternionFourClass.G →
        ObeliskV6.Bridges.QuaternionFourClass.G →
          ObeliskV6.Bridges.QuaternionFourClass.G → ObeliskV6.Bridges.QuaternionFourClass.G → Nat)
    (c :
      List
        (Int ×
          ObeliskV6.Bridges.QuaternionFourClass.G ×
            ObeliskV6.Bridges.QuaternionFourClass.G ×
              ObeliskV6.Bridges.QuaternionFourClass.G × ObeliskV6.Bridges.QuaternionFourClass.G)) =>
  if ObeliskV6.Bridges.QuaternionPartitionFunction.pint w c % 2 = 0 then 1 else -1
-/
#guard_msgs in
#print ObeliskV6.Bridges.QuaternionPartitionFunction.phase

/--
info: def ObeliskV6.Bridges.QuaternionPartitionFunction.sixteenZ : (ObeliskV6.Bridges.QuaternionFourClass.G →
    ObeliskV6.Bridges.QuaternionFourClass.G →
      ObeliskV6.Bridges.QuaternionFourClass.G → ObeliskV6.Bridges.QuaternionFourClass.G → Nat) →
  List
      (Int ×
        ObeliskV6.Bridges.QuaternionClass.Q ×
          ObeliskV6.Bridges.QuaternionClass.Q × ObeliskV6.Bridges.QuaternionClass.Q) →
    List (ObeliskV6.Bridges.QuaternionFourClass.G × ObeliskV6.Bridges.QuaternionFourClass.G) → Int :=
fun
    (w :
      ObeliskV6.Bridges.QuaternionFourClass.G →
        ObeliskV6.Bridges.QuaternionFourClass.G →
          ObeliskV6.Bridges.QuaternionFourClass.G → ObeliskV6.Bridges.QuaternionFourClass.G → Nat)
    (cy :
      List
        (Int ×
          ObeliskV6.Bridges.QuaternionClass.Q ×
            ObeliskV6.Bridges.QuaternionClass.Q × ObeliskV6.Bridges.QuaternionClass.Q))
    (hs : List (ObeliskV6.Bridges.QuaternionFourClass.G × ObeliskV6.Bridges.QuaternionFourClass.G)) =>
  (List.map
      (fun (p : ObeliskV6.Bridges.QuaternionFourClass.G × ObeliskV6.Bridges.QuaternionFourClass.G) =>
        (List.map
            (fun (g : ObeliskV6.Bridges.QuaternionFourClass.G) =>
              ObeliskV6.Bridges.QuaternionPartitionFunction.phase w
                (ObeliskV6.Bridges.QuaternionFourClass.crossL g
                  (ObeliskV6.Bridges.QuaternionPartitionFunction.push p cy)))
            (List.filter
              (fun (g : ObeliskV6.Bridges.QuaternionFourClass.G) =>
                ObeliskV6.Bridges.QuaternionFourClass.gmul g p.fst ==
                    ObeliskV6.Bridges.QuaternionFourClass.gmul p.fst g &&
                  ObeliskV6.Bridges.QuaternionFourClass.gmul g p.snd ==
                    ObeliskV6.Bridges.QuaternionFourClass.gmul p.snd g)
              (List.finRange 16))).sum)
      hs).sum
-/
#guard_msgs in
#print ObeliskV6.Bridges.QuaternionPartitionFunction.sixteenZ

/--
info: 'ObeliskV6.Bridges.QuaternionPartitionFunction.partition_S1_S3Q8' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.QuaternionPartitionFunction.partition_S1_S3Q8

/--
info: ObeliskV6.Bridges.QuaternionPartitionFunction.partition_S1_S3Q8 :
  ObeliskV6.Bridges.QuaternionPartitionFunction.sixteenZ
        (fun (x x_1 x_2 x_3 : ObeliskV6.Bridges.QuaternionFourClass.G) => 0) ObeliskV6.Bridges.QuaternionClass.cyc
        ObeliskV6.Bridges.QuaternionPartitionFunction.homsG =
      640 ∧
    ObeliskV6.Bridges.QuaternionPartitionFunction.sixteenZ ObeliskV6.Bridges.QuaternionFourClass.om
          ObeliskV6.Bridges.QuaternionClass.cyc ObeliskV6.Bridges.QuaternionPartitionFunction.homsG =
        256 ∧
      ObeliskV6.Bridges.QuaternionPartitionFunction.sixteenZ ObeliskV6.Bridges.QuaternionFourClass.xa3
          ObeliskV6.Bridges.QuaternionClass.cyc ObeliskV6.Bridges.QuaternionPartitionFunction.homsG =
        448
-/
#guard_msgs in
#check ObeliskV6.Bridges.QuaternionPartitionFunction.partition_S1_S3Q8

/--
info: 'ObeliskV6.Bridges.QuaternionPartitionFunction.twisted_ne_untwisted' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.QuaternionPartitionFunction.twisted_ne_untwisted

/--
info: ObeliskV6.Bridges.QuaternionPartitionFunction.twisted_ne_untwisted :
  ObeliskV6.Bridges.QuaternionPartitionFunction.sixteenZ ObeliskV6.Bridges.QuaternionFourClass.om
      ObeliskV6.Bridges.QuaternionClass.cyc ObeliskV6.Bridges.QuaternionPartitionFunction.homsG ≠
    ObeliskV6.Bridges.QuaternionPartitionFunction.sixteenZ
      (fun (x x_1 x_2 x_3 : ObeliskV6.Bridges.QuaternionFourClass.G) => 0) ObeliskV6.Bridges.QuaternionClass.cyc
      ObeliskV6.Bridges.QuaternionPartitionFunction.homsG
-/
#guard_msgs in
#check ObeliskV6.Bridges.QuaternionPartitionFunction.twisted_ne_untwisted

/--
info: def ObeliskV6.Bridges.QuaternionPartitionFunction.invols : List ObeliskV6.Bridges.QuaternionFourClass.G :=
List.filter (fun (h : ObeliskV6.Bridges.QuaternionFourClass.G) => ObeliskV6.Bridges.QuaternionFourClass.gmul h h == 0)
  (List.finRange 16)
-/
#guard_msgs in
#print ObeliskV6.Bridges.QuaternionPartitionFunction.invols

/--
info: def ObeliskV6.Bridges.QuaternionPartitionFunction.sixteenZRP3 : (ObeliskV6.Bridges.QuaternionFourClass.G →
    ObeliskV6.Bridges.QuaternionFourClass.G →
      ObeliskV6.Bridges.QuaternionFourClass.G → ObeliskV6.Bridges.QuaternionFourClass.G → Nat) →
  Int :=
fun
    (w :
      ObeliskV6.Bridges.QuaternionFourClass.G →
        ObeliskV6.Bridges.QuaternionFourClass.G →
          ObeliskV6.Bridges.QuaternionFourClass.G → ObeliskV6.Bridges.QuaternionFourClass.G → Nat) =>
  (List.map
      (fun (h : ObeliskV6.Bridges.QuaternionFourClass.G) =>
        (List.map
            (fun (g : ObeliskV6.Bridges.QuaternionFourClass.G) =>
              ObeliskV6.Bridges.QuaternionPartitionFunction.phase w
                (ObeliskV6.Bridges.QuaternionFourClass.crossL g
                  (List.map
                    (fun
                        (t :
                          Int ×
                            ObeliskV6.Bridges.QuaternionFourClass.G ×
                              ObeliskV6.Bridges.QuaternionFourClass.G × ObeliskV6.Bridges.QuaternionFourClass.G) =>
                      (t.fst, if (↑t.snd.fst : Nat) = 8 then h else 0, if (↑t.snd.snd.fst : Nat) = 8 then h else 0,
                        if (↑t.snd.snd.snd : Nat) = 8 then h else 0))
                    ObeliskV6.Bridges.QuaternionFourClass.L3)))
            (List.filter
              (fun (g : ObeliskV6.Bridges.QuaternionFourClass.G) =>
                ObeliskV6.Bridges.QuaternionFourClass.gmul g h == ObeliskV6.Bridges.QuaternionFourClass.gmul h g)
              (List.finRange 16))).sum)
      ObeliskV6.Bridges.QuaternionPartitionFunction.invols).sum
-/
#guard_msgs in
#print ObeliskV6.Bridges.QuaternionPartitionFunction.sixteenZRP3

/--
info: 'ObeliskV6.Bridges.QuaternionPartitionFunction.partition_S1_RP3' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.QuaternionPartitionFunction.partition_S1_RP3

/--
info: ObeliskV6.Bridges.QuaternionPartitionFunction.partition_S1_RP3 :
  (ObeliskV6.Bridges.QuaternionPartitionFunction.sixteenZRP3
        fun (x x_1 x_2 x_3 : ObeliskV6.Bridges.QuaternionFourClass.G) => 0) =
      64 ∧
    ObeliskV6.Bridges.QuaternionPartitionFunction.sixteenZRP3 ObeliskV6.Bridges.QuaternionFourClass.om = 64 ∧
      ObeliskV6.Bridges.QuaternionPartitionFunction.sixteenZRP3 ObeliskV6.Bridges.QuaternionFourClass.xa3 = 32
-/
#guard_msgs in
#check ObeliskV6.Bridges.QuaternionPartitionFunction.partition_S1_RP3
