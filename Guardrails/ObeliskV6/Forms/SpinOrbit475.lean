import ObeliskV6.Forms.SpinOrbit475

/-! # Guard entries for `ObeliskV6.Forms.SpinOrbit475`. See `Guardrails.lean` for the rules. -/

set_option pp.funBinderTypes true
set_option pp.coercions.types true

/-! ## ObeliskV6.Forms.SpinOrbit475 — `ObeliskV6/Forms/SpinOrbit475.lean` -/

/--
info: @[reducible] def ObeliskV6.Forms.SpinOrbit475.Word8 : Type :=
List Nat
-/
#guard_msgs in
#print ObeliskV6.Forms.SpinOrbit475.Word8

/--
info: def ObeliskV6.Forms.SpinOrbit475.addW : ObeliskV6.Forms.SpinOrbit475.Word8 →
  ObeliskV6.Forms.SpinOrbit475.Word8 → ObeliskV6.Forms.SpinOrbit475.Word8 :=
fun (u v : ObeliskV6.Forms.SpinOrbit475.Word8) => List.zipWith (fun (x y : Nat) => (x + y) % 4) u v
-/
#guard_msgs in
#print ObeliskV6.Forms.SpinOrbit475.addW

/--
info: def ObeliskV6.Forms.SpinOrbit475.smulW : Nat →
  ObeliskV6.Forms.SpinOrbit475.Word8 → ObeliskV6.Forms.SpinOrbit475.Word8 :=
fun (k : Nat) (u : ObeliskV6.Forms.SpinOrbit475.Word8) => List.map (fun (x : Nat) => k * x % 4) u
-/
#guard_msgs in
#print ObeliskV6.Forms.SpinOrbit475.smulW

/--
info: def ObeliskV6.Forms.SpinOrbit475.q4 : ObeliskV6.Forms.SpinOrbit475.Word8 → Nat :=
fun (w : ObeliskV6.Forms.SpinOrbit475.Word8) =>
  (List.getD w 0 0 * List.getD w 4 0 + List.getD w 1 0 * List.getD w 5 0 + List.getD w 2 0 * List.getD w 6 0 +
      List.getD w 3 0 * List.getD w 7 0) %
    4
-/
#guard_msgs in
#print ObeliskV6.Forms.SpinOrbit475.q4

/--
info: def ObeliskV6.Forms.SpinOrbit475.beta4 : ObeliskV6.Forms.SpinOrbit475.Word8 →
  ObeliskV6.Forms.SpinOrbit475.Word8 → Nat :=
fun (u v : ObeliskV6.Forms.SpinOrbit475.Word8) =>
  (List.getD u 0 0 * List.getD v 4 0 + List.getD u 4 0 * List.getD v 0 0 + List.getD u 1 0 * List.getD v 5 0 +
              List.getD u 5 0 * List.getD v 1 0 +
            List.getD u 2 0 * List.getD v 6 0 +
          List.getD u 6 0 * List.getD v 2 0 +
        List.getD u 3 0 * List.getD v 7 0 +
      List.getD u 7 0 * List.getD v 3 0) %
    4
-/
#guard_msgs in
#print ObeliskV6.Forms.SpinOrbit475.beta4

/--
info: def ObeliskV6.Forms.SpinOrbit475.nu475 : ObeliskV6.Forms.SpinOrbit475.Word8 :=
[0, 0, 0, 0, 0, 2, 2, 0]
-/
#guard_msgs in
#print ObeliskV6.Forms.SpinOrbit475.nu475

/--
info: def ObeliskV6.Forms.SpinOrbit475.orbit475Gens : List ObeliskV6.Forms.SpinOrbit475.Word8 :=
[[1, 1, 0, 0, 1, 1, 0, 0], [3, 3, 2, 2, 1, 1, 0, 0], [3, 1, 0, 0, 3, 1, 0, 0], [3, 0, 3, 0, 1, 0, 1, 0],
  [3, 0, 2, 1, 1, 0, 0, 1]]
-/
#guard_msgs in
#print ObeliskV6.Forms.SpinOrbit475.orbit475Gens

/--
info: def ObeliskV6.Forms.SpinOrbit475.getDigit : Nat → Nat → Nat :=
fun (w i : Nat) => w >>> (2 * i) &&& 3
-/
#guard_msgs in
#print ObeliskV6.Forms.SpinOrbit475.getDigit

/--
info: def ObeliskV6.Forms.SpinOrbit475.addPacked : Nat → Nat → Nat :=
fun (u v : Nat) =>
  List.foldl
    (fun (acc i : Nat) =>
      acc ||| ((ObeliskV6.Forms.SpinOrbit475.getDigit u i + ObeliskV6.Forms.SpinOrbit475.getDigit v i) % 4) <<< (2 * i))
    0 (List.range 8)
-/
#guard_msgs in
#print ObeliskV6.Forms.SpinOrbit475.addPacked

/--
info: def ObeliskV6.Forms.SpinOrbit475.packWord : ObeliskV6.Forms.SpinOrbit475.Word8 → Nat :=
fun (l : ObeliskV6.Forms.SpinOrbit475.Word8) =>
  List.foldl (fun (acc i : Nat) => acc ||| (List.getD l i 0 % 4) <<< (2 * i)) 0 (List.range 8)
-/
#guard_msgs in
#print ObeliskV6.Forms.SpinOrbit475.packWord

/--
info: def ObeliskV6.Forms.SpinOrbit475.q4P : Nat → Nat :=
fun (w : Nat) =>
  (ObeliskV6.Forms.SpinOrbit475.getDigit w 0 * ObeliskV6.Forms.SpinOrbit475.getDigit w 4 +
          ObeliskV6.Forms.SpinOrbit475.getDigit w 1 * ObeliskV6.Forms.SpinOrbit475.getDigit w 5 +
        ObeliskV6.Forms.SpinOrbit475.getDigit w 2 * ObeliskV6.Forms.SpinOrbit475.getDigit w 6 +
      ObeliskV6.Forms.SpinOrbit475.getDigit w 3 * ObeliskV6.Forms.SpinOrbit475.getDigit w 7) %
    4
-/
#guard_msgs in
#print ObeliskV6.Forms.SpinOrbit475.q4P

/--
info: def ObeliskV6.Forms.SpinOrbit475.beta4P : Nat → Nat → Nat :=
fun (u v : Nat) =>
  (ObeliskV6.Forms.SpinOrbit475.getDigit u 0 * ObeliskV6.Forms.SpinOrbit475.getDigit v 4 +
                  ObeliskV6.Forms.SpinOrbit475.getDigit u 4 * ObeliskV6.Forms.SpinOrbit475.getDigit v 0 +
                ObeliskV6.Forms.SpinOrbit475.getDigit u 1 * ObeliskV6.Forms.SpinOrbit475.getDigit v 5 +
              ObeliskV6.Forms.SpinOrbit475.getDigit u 5 * ObeliskV6.Forms.SpinOrbit475.getDigit v 1 +
            ObeliskV6.Forms.SpinOrbit475.getDigit u 2 * ObeliskV6.Forms.SpinOrbit475.getDigit v 6 +
          ObeliskV6.Forms.SpinOrbit475.getDigit u 6 * ObeliskV6.Forms.SpinOrbit475.getDigit v 2 +
        ObeliskV6.Forms.SpinOrbit475.getDigit u 3 * ObeliskV6.Forms.SpinOrbit475.getDigit v 7 +
      ObeliskV6.Forms.SpinOrbit475.getDigit u 7 * ObeliskV6.Forms.SpinOrbit475.getDigit v 3) %
    4
-/
#guard_msgs in
#print ObeliskV6.Forms.SpinOrbit475.beta4P

/--
info: def ObeliskV6.Forms.SpinOrbit475.orbit475GensP : List Nat :=
List.map ObeliskV6.Forms.SpinOrbit475.packWord ObeliskV6.Forms.SpinOrbit475.orbit475Gens
-/
#guard_msgs in
#print ObeliskV6.Forms.SpinOrbit475.orbit475GensP

/--
info: def ObeliskV6.Forms.SpinOrbit475.expandGenP : List Nat → Nat → List Nat :=
fun (words : List Nat) (g : Nat) =>
  have g2 := ObeliskV6.Forms.SpinOrbit475.addPacked g g;
  have g3 := ObeliskV6.Forms.SpinOrbit475.addPacked g2 g;
  List.foldl
    (fun (acc : List Nat) (w : Nat) =>
      have l1 := if acc.contains w = true then acc else w :: acc;
      have w1 := ObeliskV6.Forms.SpinOrbit475.addPacked w g;
      have l2 := if l1.contains w1 = true then l1 else w1 :: l1;
      have w2 := ObeliskV6.Forms.SpinOrbit475.addPacked w g2;
      have l3 := if l2.contains w2 = true then l2 else w2 :: l2;
      have w3 := ObeliskV6.Forms.SpinOrbit475.addPacked w g3;
      if l3.contains w3 = true then l3 else w3 :: l3)
    [] words
-/
#guard_msgs in
#print ObeliskV6.Forms.SpinOrbit475.expandGenP

/--
info: def ObeliskV6.Forms.SpinOrbit475.orbit475P : List Nat :=
List.foldl ObeliskV6.Forms.SpinOrbit475.expandGenP [0] ObeliskV6.Forms.SpinOrbit475.orbit475GensP
-/
#guard_msgs in
#print ObeliskV6.Forms.SpinOrbit475.orbit475P

/--
info: def ObeliskV6.Forms.SpinOrbit475.nu475P : Nat :=
ObeliskV6.Forms.SpinOrbit475.packWord ObeliskV6.Forms.SpinOrbit475.nu475
-/
#guard_msgs in
#print ObeliskV6.Forms.SpinOrbit475.nu475P

/--
info: 'ObeliskV6.Forms.SpinOrbit475.orbit475_size' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.SpinOrbit475.orbit475_size

/--
info: ObeliskV6.Forms.SpinOrbit475.orbit475_size :
  ObeliskV6.Forms.SpinOrbit475.orbit475P.length = 256 ∧ ObeliskV6.Forms.SpinOrbit475.orbit475P.Nodup
-/
#guard_msgs in
#check ObeliskV6.Forms.SpinOrbit475.orbit475_size

/--
info: 'ObeliskV6.Forms.SpinOrbit475.orbit475_closed' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.SpinOrbit475.orbit475_closed

/--
info: ObeliskV6.Forms.SpinOrbit475.orbit475_closed :
  have cs := ObeliskV6.Forms.SpinOrbit475.orbit475P;
  have gs := ObeliskV6.Forms.SpinOrbit475.orbit475GensP;
  cs.contains 0 = true ∧
    (cs.all fun (u : Nat) => gs.all fun (g : Nat) => cs.contains (ObeliskV6.Forms.SpinOrbit475.addPacked u g)) = true
-/
#guard_msgs in
#check ObeliskV6.Forms.SpinOrbit475.orbit475_closed

/--
info: 'ObeliskV6.Forms.SpinOrbit475.orbit475_self_dual_odd' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.SpinOrbit475.orbit475_self_dual_odd

/--
info: ObeliskV6.Forms.SpinOrbit475.orbit475_self_dual_odd :
  have cs := ObeliskV6.Forms.SpinOrbit475.orbit475P;
  have gs := ObeliskV6.Forms.SpinOrbit475.orbit475GensP;
  (cs.all fun (u : Nat) => gs.all fun (g : Nat) => ObeliskV6.Forms.SpinOrbit475.beta4P u g == 0) = true ∧
    (gs.all fun (u : Nat) => gs.all fun (v : Nat) => ObeliskV6.Forms.SpinOrbit475.beta4P u v == 0) = true ∧
      (cs.all fun (u : Nat) => ObeliskV6.Forms.SpinOrbit475.q4P u == 0 || ObeliskV6.Forms.SpinOrbit475.q4P u == 2) =
          true ∧
        (cs.any fun (u : Nat) => ObeliskV6.Forms.SpinOrbit475.q4P u == 2) = true
-/
#guard_msgs in
#check ObeliskV6.Forms.SpinOrbit475.orbit475_self_dual_odd

/--
info: 'ObeliskV6.Forms.SpinOrbit475.orbit475_non_product_chiral_supports' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.SpinOrbit475.orbit475_non_product_chiral_supports

/--
info: ObeliskV6.Forms.SpinOrbit475.orbit475_non_product_chiral_supports :
  have cs := ObeliskV6.Forms.SpinOrbit475.orbit475P;
  cs.contains (ObeliskV6.Forms.SpinOrbit475.packWord [1, 1, 0, 0, 1, 1, 0, 0]) = true ∧
    cs.contains (ObeliskV6.Forms.SpinOrbit475.packWord [0, 0, 1, 1, 0, 0, 1, 1]) = true ∧
      cs.contains (ObeliskV6.Forms.SpinOrbit475.packWord [1, 0, 1, 0, 3, 0, 3, 0]) = true ∧
        cs.contains (ObeliskV6.Forms.SpinOrbit475.packWord [0, 1, 0, 1, 0, 3, 0, 3]) = true ∧
          cs.contains (ObeliskV6.Forms.SpinOrbit475.packWord [1, 0, 1, 0, 1, 0, 1, 0]) = false
-/
#guard_msgs in
#check ObeliskV6.Forms.SpinOrbit475.orbit475_non_product_chiral_supports

/--
info: 'ObeliskV6.Forms.SpinOrbit475.orbit475_ramond_shift' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.SpinOrbit475.orbit475_ramond_shift

/--
info: ObeliskV6.Forms.SpinOrbit475.orbit475_ramond_shift :
  have cs := ObeliskV6.Forms.SpinOrbit475.orbit475P;
  have nu := ObeliskV6.Forms.SpinOrbit475.nu475P;
  (cs.all fun (c : Nat) => ObeliskV6.Forms.SpinOrbit475.beta4P nu c == ObeliskV6.Forms.SpinOrbit475.q4P c) = true
-/
#guard_msgs in
#check ObeliskV6.Forms.SpinOrbit475.orbit475_ramond_shift

/--
info: def ObeliskV6.Forms.SpinOrbit475.blockKind : Nat → Nat → Nat :=
fun (a b : Nat) =>
  match a % 4, b % 4 with
  | 0, 0 => 0
  | 2, 2 => 1
  | 0, 2 => 2
  | 2, 0 => 2
  | 1, 1 => 3
  | 3, 3 => 3
  | 1, 3 => 4
  | 3, 1 => 4
  | 0, 1 => 5
  | 0, 3 => 5
  | 1, 0 => 5
  | 3, 0 => 5
  | x, x_1 => 6
-/
#guard_msgs in
#print ObeliskV6.Forms.SpinOrbit475.blockKind

/--
info: def ObeliskV6.Forms.SpinOrbit475.sortInsert : Nat → List Nat → List Nat :=
fun (x : Nat) (x_1 : List Nat) => List.brecOn x_1 (ObeliskV6.Forms.SpinOrbit475.sortInsert._f x)
-/
#guard_msgs in
#print ObeliskV6.Forms.SpinOrbit475.sortInsert

/--
info: def ObeliskV6.Forms.SpinOrbit475.sortList : List Nat → List Nat :=
fun (x : List Nat) => List.brecOn x ObeliskV6.Forms.SpinOrbit475.sortList._f
-/
#guard_msgs in
#print ObeliskV6.Forms.SpinOrbit475.sortList

/--
info: def ObeliskV6.Forms.SpinOrbit475.wordMonomialP : Nat → List Nat :=
fun (c : Nat) =>
  have s := ObeliskV6.Forms.SpinOrbit475.addPacked c ObeliskV6.Forms.SpinOrbit475.nu475P;
  ObeliskV6.Forms.SpinOrbit475.sortList
    [ObeliskV6.Forms.SpinOrbit475.blockKind (ObeliskV6.Forms.SpinOrbit475.getDigit s 0)
        (ObeliskV6.Forms.SpinOrbit475.getDigit s 4),
      ObeliskV6.Forms.SpinOrbit475.blockKind (ObeliskV6.Forms.SpinOrbit475.getDigit s 1)
        (ObeliskV6.Forms.SpinOrbit475.getDigit s 5),
      ObeliskV6.Forms.SpinOrbit475.blockKind (ObeliskV6.Forms.SpinOrbit475.getDigit s 2)
        (ObeliskV6.Forms.SpinOrbit475.getDigit s 6),
      ObeliskV6.Forms.SpinOrbit475.blockKind (ObeliskV6.Forms.SpinOrbit475.getDigit s 3)
        (ObeliskV6.Forms.SpinOrbit475.getDigit s 7)]
-/
#guard_msgs in
#print ObeliskV6.Forms.SpinOrbit475.wordMonomialP

/--
info: def ObeliskV6.Forms.SpinOrbit475.wordSignP : Nat → Int :=
fun (c : Nat) => if (ObeliskV6.Forms.SpinOrbit475.q4P c == 0) = true then 1 else -1
-/
#guard_msgs in
#print ObeliskV6.Forms.SpinOrbit475.wordSignP

/--
info: def ObeliskV6.Forms.SpinOrbit475.addTerm : List Nat → Int → List (List Nat × Int) → List (List Nat × Int) :=
fun (m : List Nat) (sgn : Int) (x : List (List Nat × Int)) =>
  List.brecOn x (ObeliskV6.Forms.SpinOrbit475.addTerm._f m sgn)
-/
#guard_msgs in
#print ObeliskV6.Forms.SpinOrbit475.addTerm

/--
info: def ObeliskV6.Forms.SpinOrbit475.monomialCensus : List (List Nat × Int) :=
List.filter (fun (kv : List Nat × Int) => kv.snd != 0)
  (List.foldl
    (fun (acc : List (List Nat × Int)) (c : Nat) =>
      ObeliskV6.Forms.SpinOrbit475.addTerm (ObeliskV6.Forms.SpinOrbit475.wordMonomialP c)
        (ObeliskV6.Forms.SpinOrbit475.wordSignP c) acc)
    [] ObeliskV6.Forms.SpinOrbit475.orbit475P)
-/
#guard_msgs in
#print ObeliskV6.Forms.SpinOrbit475.monomialCensus

/--
info: 'ObeliskV6.Forms.SpinOrbit475.orbit475_monomial_census' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.SpinOrbit475.orbit475_monomial_census

/--
info: ObeliskV6.Forms.SpinOrbit475.orbit475_monomial_census :
  ObeliskV6.Forms.SpinOrbit475.monomialCensus.length = 6 ∧
    ObeliskV6.Forms.SpinOrbit475.monomialCensus.contains ([0, 0, 2, 2], 8) = true ∧
      ObeliskV6.Forms.SpinOrbit475.monomialCensus.contains ([0, 1, 2, 2], 16) = true ∧
        ObeliskV6.Forms.SpinOrbit475.monomialCensus.contains ([0, 2, 3, 4], -32) = true ∧
          ObeliskV6.Forms.SpinOrbit475.monomialCensus.contains ([1, 1, 2, 2], 8) = true ∧
            ObeliskV6.Forms.SpinOrbit475.monomialCensus.contains ([1, 2, 3, 4], -32) = true ∧
              ObeliskV6.Forms.SpinOrbit475.monomialCensus.contains ([3, 3, 4, 4], 32) = true
-/
#guard_msgs in
#check ObeliskV6.Forms.SpinOrbit475.orbit475_monomial_census

/--
info: def ObeliskV6.Forms.SpinOrbit475.blockT00 : Rat → Rat → Rat → Rat → Rat → Rat → Rat :=
fun (A B C Ab Bb Cb : Rat) => (A ^ 3 * Ab ^ 3 + 3 * A * Ab * B ^ 2 * Bb ^ 2 + C ^ 3 * Cb ^ 3) / 2
-/
#guard_msgs in
#print ObeliskV6.Forms.SpinOrbit475.blockT00

/--
info: def ObeliskV6.Forms.SpinOrbit475.blockT22 : Rat → Rat → Rat → Rat → Rat → Rat → Rat :=
fun (A B C Ab Bb Cb : Rat) => (A ^ 3 * Ab ^ 3 + 3 * A * Ab * B ^ 2 * Bb ^ 2 - C ^ 3 * Cb ^ 3) / 2
-/
#guard_msgs in
#print ObeliskV6.Forms.SpinOrbit475.blockT22

/--
info: def ObeliskV6.Forms.SpinOrbit475.blockT02 : Rat → Rat → Rat → Rat → Rat :=
fun (A B Ab Bb : Rat) => B * Bb * (3 * A ^ 2 * Ab ^ 2 + B ^ 2 * Bb ^ 2) / 2
-/
#guard_msgs in
#print ObeliskV6.Forms.SpinOrbit475.blockT02

/--
info: def ObeliskV6.Forms.SpinOrbit475.blockT11 : Rat → Rat → Rat → Rat → Rat :=
fun (A B Ab Bb : Rat) => Ab * B * (3 * A ^ 2 * Bb ^ 2 + Ab ^ 2 * B ^ 2) / 2
-/
#guard_msgs in
#print ObeliskV6.Forms.SpinOrbit475.blockT11

/--
info: def ObeliskV6.Forms.SpinOrbit475.blockT13 : Rat → Rat → Rat → Rat → Rat :=
fun (A B Ab Bb : Rat) => A * Bb * (A ^ 2 * Bb ^ 2 + 3 * Ab ^ 2 * B ^ 2) / 2
-/
#guard_msgs in
#print ObeliskV6.Forms.SpinOrbit475.blockT13

/--
info: def ObeliskV6.Forms.SpinOrbit475.orbit475GroupedPoly : Rat → Rat → Rat → Rat → Rat → Rat :=
fun (t00 t22 t02 t11 t13 : Rat) =>
  8 * t00 ^ 2 * t02 ^ 2 + 16 * t00 * t22 * t02 ^ 2 + 8 * t22 ^ 2 * t02 ^ 2 - 32 * t00 * t02 * t11 * t13 -
      32 * t22 * t02 * t11 * t13 +
    32 * t11 ^ 2 * t13 ^ 2
-/
#guard_msgs in
#print ObeliskV6.Forms.SpinOrbit475.orbit475GroupedPoly

/--
info: 'ObeliskV6.Forms.SpinOrbit475.orbit475_grouped_eq_square' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.SpinOrbit475.orbit475_grouped_eq_square

/--
info: ObeliskV6.Forms.SpinOrbit475.orbit475_grouped_eq_square (t00 t22 t02 t11 t13 : Rat) :
  ObeliskV6.Forms.SpinOrbit475.orbit475GroupedPoly t00 t22 t02 t11 t13 = 8 * ((t00 + t22) * t02 - 2 * t11 * t13) ^ 2
-/
#guard_msgs in
#check ObeliskV6.Forms.SpinOrbit475.orbit475_grouped_eq_square

/--
info: 'ObeliskV6.Forms.SpinOrbit475.orbit475_witten_index_all_weights' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.SpinOrbit475.orbit475_witten_index_all_weights

/--
info: ObeliskV6.Forms.SpinOrbit475.orbit475_witten_index_all_weights (A B C Ab Bb Cb eta6 etab6 : Rat)
  (hjac : 2 * eta6 = A * B * (A ^ 4 - B ^ 4)) (hjacb : 2 * etab6 = Ab * Bb * (Ab ^ 4 - Bb ^ 4)) :
  ObeliskV6.Forms.SpinOrbit475.orbit475GroupedPoly (ObeliskV6.Forms.SpinOrbit475.blockT00 A B C Ab Bb Cb)
      (ObeliskV6.Forms.SpinOrbit475.blockT22 A B C Ab Bb Cb) (ObeliskV6.Forms.SpinOrbit475.blockT02 A B Ab Bb)
      (ObeliskV6.Forms.SpinOrbit475.blockT11 A B Ab Bb) (ObeliskV6.Forms.SpinOrbit475.blockT13 A B Ab Bb) =
    288 * eta6 ^ 2 * etab6 ^ 2
-/
#guard_msgs in
#check ObeliskV6.Forms.SpinOrbit475.orbit475_witten_index_all_weights
