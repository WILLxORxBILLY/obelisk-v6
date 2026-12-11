import ObeliskV6.Bridges.PairingGram

/-! # Guard entries for `ObeliskV6.Bridges.PairingGram`. See `Guardrails.lean` for the rules. -/

set_option pp.funBinderTypes true
set_option pp.coercions.types true

/-! ## ObeliskV6.Bridges.PairingGram — `core/ObeliskV6/Bridges/PairingGram.lean` -/

/--
info: @[reducible] def ObeliskV6.Bridges.PairingGram.Pairing : Type :=
List Nat
-/
#guard_msgs in
#print ObeliskV6.Bridges.PairingGram.Pairing

/--
info: def ObeliskV6.Bridges.PairingGram.partner : ObeliskV6.Bridges.PairingGram.Pairing → Nat → Nat :=
fun (p : ObeliskV6.Bridges.PairingGram.Pairing) (i : Nat) => List.getD p i i
-/
#guard_msgs in
#print ObeliskV6.Bridges.PairingGram.partner

/--
info: def ObeliskV6.Bridges.PairingGram.isPairing : ObeliskV6.Bridges.PairingGram.Pairing → Bool :=
fun (p : ObeliskV6.Bridges.PairingGram.Pairing) =>
  (List.range (List.length p)).all fun (i : Nat) =>
    decide (ObeliskV6.Bridges.PairingGram.partner p i < List.length p) &&
        ObeliskV6.Bridges.PairingGram.partner p i != i &&
      ObeliskV6.Bridges.PairingGram.partner p (ObeliskV6.Bridges.PairingGram.partner p i) == i
-/
#guard_msgs in
#print ObeliskV6.Bridges.PairingGram.isPairing

/--
info: def ObeliskV6.Bridges.PairingGram.nonCrossing : ObeliskV6.Bridges.PairingGram.Pairing → Bool :=
fun (p : ObeliskV6.Bridges.PairingGram.Pairing) =>
  (List.range (List.length p)).all fun (i : Nat) =>
    (List.range (List.length p)).all fun (j : Nat) =>
      !(decide (i < j) && decide (j < ObeliskV6.Bridges.PairingGram.partner p i) &&
          decide (ObeliskV6.Bridges.PairingGram.partner p i < ObeliskV6.Bridges.PairingGram.partner p j))
-/
#guard_msgs in
#print ObeliskV6.Bridges.PairingGram.nonCrossing

/--
info: def ObeliskV6.Bridges.PairingGram.matchingsF : Nat → List Nat → List (List (Nat × Nat)) :=
fun (x : Nat) (x_1 : List Nat) =>
  Nat.brecOn (motive := fun (x : Nat) => List Nat → List (List (Nat × Nat))) x
    ObeliskV6.Bridges.PairingGram.matchingsF._f x_1
-/
#guard_msgs in
#print ObeliskV6.Bridges.PairingGram.matchingsF

/--
info: def ObeliskV6.Bridges.PairingGram.toPartner : Nat → List (Nat × Nat) → ObeliskV6.Bridges.PairingGram.Pairing :=
fun (n : Nat) (m : List (Nat × Nat)) =>
  List.map
    (fun (i : Nat) =>
      match List.find? (fun (e : Nat × Nat) => e.fst == i || e.snd == i) m with
      | some e => if (e.fst == i) = true then e.snd else e.fst
      | none => i)
    (List.range n)
-/
#guard_msgs in
#print ObeliskV6.Bridges.PairingGram.toPartner

/--
info: def ObeliskV6.Bridges.PairingGram.pairings : Nat → List ObeliskV6.Bridges.PairingGram.Pairing :=
fun (n : Nat) =>
  List.map (ObeliskV6.Bridges.PairingGram.toPartner n) (ObeliskV6.Bridges.PairingGram.matchingsF n (List.range n))
-/
#guard_msgs in
#print ObeliskV6.Bridges.PairingGram.pairings

/--
info: def ObeliskV6.Bridges.PairingGram.ncPairings : Nat → List ObeliskV6.Bridges.PairingGram.Pairing :=
fun (n : Nat) => List.filter ObeliskV6.Bridges.PairingGram.nonCrossing (ObeliskV6.Bridges.PairingGram.pairings n)
-/
#guard_msgs in
#print ObeliskV6.Bridges.PairingGram.ncPairings

/--
info: def ObeliskV6.Bridges.PairingGram.p₁ : ObeliskV6.Bridges.PairingGram.Pairing :=
[1, 0, 3, 2]
-/
#guard_msgs in
#print ObeliskV6.Bridges.PairingGram.p₁

/--
info: def ObeliskV6.Bridges.PairingGram.p₂ : ObeliskV6.Bridges.PairingGram.Pairing :=
[3, 2, 1, 0]
-/
#guard_msgs in
#print ObeliskV6.Bridges.PairingGram.p₂

/--
info: 'ObeliskV6.Bridges.PairingGram.p₁_isPairing' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.PairingGram.p₁_isPairing

/--
info: ObeliskV6.Bridges.PairingGram.p₁_isPairing :
  ObeliskV6.Bridges.PairingGram.isPairing ObeliskV6.Bridges.PairingGram.p₁ = true
-/
#guard_msgs in
#check ObeliskV6.Bridges.PairingGram.p₁_isPairing

/--
info: 'ObeliskV6.Bridges.PairingGram.p₂_isPairing' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.PairingGram.p₂_isPairing

/--
info: ObeliskV6.Bridges.PairingGram.p₂_isPairing :
  ObeliskV6.Bridges.PairingGram.isPairing ObeliskV6.Bridges.PairingGram.p₂ = true
-/
#guard_msgs in
#check ObeliskV6.Bridges.PairingGram.p₂_isPairing

/--
info: 'ObeliskV6.Bridges.PairingGram.nonCrossing_four' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.PairingGram.nonCrossing_four

/--
info: ObeliskV6.Bridges.PairingGram.nonCrossing_four :
  (ObeliskV6.Bridges.PairingGram.pairings 4).length = 3 ∧
    ObeliskV6.Bridges.PairingGram.ncPairings 4 = [ObeliskV6.Bridges.PairingGram.p₁, ObeliskV6.Bridges.PairingGram.p₂]
-/
#guard_msgs in
#check ObeliskV6.Bridges.PairingGram.nonCrossing_four

/--
info: 'ObeliskV6.Bridges.PairingGram.nonCrossing_six_count' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.PairingGram.nonCrossing_six_count

/--
info: ObeliskV6.Bridges.PairingGram.nonCrossing_six_count :
  (ObeliskV6.Bridges.PairingGram.pairings 6).length = 15 ∧ (ObeliskV6.Bridges.PairingGram.ncPairings 6).length = 5
-/
#guard_msgs in
#check ObeliskV6.Bridges.PairingGram.nonCrossing_six_count

/--
info: def ObeliskV6.Bridges.PairingGram.step : ObeliskV6.Bridges.PairingGram.Pairing →
  ObeliskV6.Bridges.PairingGram.Pairing → Nat → Nat :=
fun (p q : ObeliskV6.Bridges.PairingGram.Pairing) (i : Nat) =>
  ObeliskV6.Bridges.PairingGram.partner p (ObeliskV6.Bridges.PairingGram.partner q i)
-/
#guard_msgs in
#print ObeliskV6.Bridges.PairingGram.step

/--
info: def ObeliskV6.Bridges.PairingGram.stepIter : ObeliskV6.Bridges.PairingGram.Pairing →
  ObeliskV6.Bridges.PairingGram.Pairing → Nat → Nat → Nat :=
fun (p q : ObeliskV6.Bridges.PairingGram.Pairing) (x x_1 : Nat) =>
  Nat.brecOn (motive := fun (x : Nat) => Nat → Nat) x (ObeliskV6.Bridges.PairingGram.stepIter._f p q) x_1
-/
#guard_msgs in
#print ObeliskV6.Bridges.PairingGram.stepIter

/--
info: def ObeliskV6.Bridges.PairingGram.loopMin : ObeliskV6.Bridges.PairingGram.Pairing →
  ObeliskV6.Bridges.PairingGram.Pairing → Nat → Bool :=
fun (p q : ObeliskV6.Bridges.PairingGram.Pairing) (i : Nat) =>
  (List.range (List.length p)).all fun (k : Nat) =>
    decide (i ≤ ObeliskV6.Bridges.PairingGram.stepIter p q k i) &&
      decide (i ≤ ObeliskV6.Bridges.PairingGram.partner q (ObeliskV6.Bridges.PairingGram.stepIter p q k i))
-/
#guard_msgs in
#print ObeliskV6.Bridges.PairingGram.loopMin

/--
info: def ObeliskV6.Bridges.PairingGram.loops : ObeliskV6.Bridges.PairingGram.Pairing →
  ObeliskV6.Bridges.PairingGram.Pairing → Nat :=
fun (p q : ObeliskV6.Bridges.PairingGram.Pairing) =>
  (List.filter (ObeliskV6.Bridges.PairingGram.loopMin p q) (List.range (List.length p))).length
-/
#guard_msgs in
#print ObeliskV6.Bridges.PairingGram.loops

/--
info: 'ObeliskV6.Bridges.PairingGram.loops_table' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.PairingGram.loops_table

/--
info: ObeliskV6.Bridges.PairingGram.loops_table :
  ObeliskV6.Bridges.PairingGram.loops ObeliskV6.Bridges.PairingGram.p₁ ObeliskV6.Bridges.PairingGram.p₁ = 2 ∧
    ObeliskV6.Bridges.PairingGram.loops ObeliskV6.Bridges.PairingGram.p₁ ObeliskV6.Bridges.PairingGram.p₂ = 1 ∧
      ObeliskV6.Bridges.PairingGram.loops ObeliskV6.Bridges.PairingGram.p₂ ObeliskV6.Bridges.PairingGram.p₁ = 1 ∧
        ObeliskV6.Bridges.PairingGram.loops ObeliskV6.Bridges.PairingGram.p₂ ObeliskV6.Bridges.PairingGram.p₂ = 2
-/
#guard_msgs in
#check ObeliskV6.Bridges.PairingGram.loops_table

/--
info: 'ObeliskV6.Bridges.PairingGram.loops_p₁_p₁' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.PairingGram.loops_p₁_p₁

/--
info: ObeliskV6.Bridges.PairingGram.loops_p₁_p₁ :
  ObeliskV6.Bridges.PairingGram.loops ObeliskV6.Bridges.PairingGram.p₁ ObeliskV6.Bridges.PairingGram.p₁ = 2
-/
#guard_msgs in
#check ObeliskV6.Bridges.PairingGram.loops_p₁_p₁

/--
info: 'ObeliskV6.Bridges.PairingGram.loops_p₁_p₂' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.PairingGram.loops_p₁_p₂

/--
info: ObeliskV6.Bridges.PairingGram.loops_p₁_p₂ :
  ObeliskV6.Bridges.PairingGram.loops ObeliskV6.Bridges.PairingGram.p₁ ObeliskV6.Bridges.PairingGram.p₂ = 1
-/
#guard_msgs in
#check ObeliskV6.Bridges.PairingGram.loops_p₁_p₂

/--
info: 'ObeliskV6.Bridges.PairingGram.loops_p₂_p₂' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.PairingGram.loops_p₂_p₂

/--
info: ObeliskV6.Bridges.PairingGram.loops_p₂_p₂ :
  ObeliskV6.Bridges.PairingGram.loops ObeliskV6.Bridges.PairingGram.p₂ ObeliskV6.Bridges.PairingGram.p₂ = 2
-/
#guard_msgs in
#check ObeliskV6.Bridges.PairingGram.loops_p₂_p₂

/--
info: def ObeliskV6.Bridges.PairingGram.overlapSq : Rat → Rat :=
fun (d : Rat) =>
  (d ^ ObeliskV6.Bridges.PairingGram.loops ObeliskV6.Bridges.PairingGram.p₁ ObeliskV6.Bridges.PairingGram.p₂) ^ 2 /
    (d ^ ObeliskV6.Bridges.PairingGram.loops ObeliskV6.Bridges.PairingGram.p₁ ObeliskV6.Bridges.PairingGram.p₁ *
      d ^ ObeliskV6.Bridges.PairingGram.loops ObeliskV6.Bridges.PairingGram.p₂ ObeliskV6.Bridges.PairingGram.p₂)
-/
#guard_msgs in
#print ObeliskV6.Bridges.PairingGram.overlapSq

/--
info: 'ObeliskV6.Bridges.PairingGram.overlapSq_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.PairingGram.overlapSq_eq

/--
info: ObeliskV6.Bridges.PairingGram.overlapSq_eq (d : Rat) (hd : d ≠ 0) :
  ObeliskV6.Bridges.PairingGram.overlapSq d = 1 / d ^ 2
-/
#guard_msgs in
#check ObeliskV6.Bridges.PairingGram.overlapSq_eq

/--
info: 'ObeliskV6.Bridges.PairingGram.gram_two_overlap' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.PairingGram.gram_two_overlap

/--
info: ObeliskV6.Bridges.PairingGram.gram_two_overlap (D : Rat) (hD : D ≠ 0) :
  D ^ ObeliskV6.Bridges.PairingGram.loops ObeliskV6.Bridges.PairingGram.p₁ ObeliskV6.Bridges.PairingGram.p₂ /
      D ^
        ((ObeliskV6.Bridges.PairingGram.loops ObeliskV6.Bridges.PairingGram.p₁ ObeliskV6.Bridges.PairingGram.p₁ +
            ObeliskV6.Bridges.PairingGram.loops ObeliskV6.Bridges.PairingGram.p₂ ObeliskV6.Bridges.PairingGram.p₂) /
          2) =
    1 / D
-/
#guard_msgs in
#check ObeliskV6.Bridges.PairingGram.gram_two_overlap

/--
info: def ObeliskV6.Bridges.PairingGram.gramC : Rat → Rat :=
fun (d : Rat) => 2 * ObeliskV6.Bridges.PairingGram.overlapSq d - 1
-/
#guard_msgs in
#print ObeliskV6.Bridges.PairingGram.gramC

/--
info: 'ObeliskV6.Bridges.PairingGram.gramC_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.PairingGram.gramC_eq

/--
info: ObeliskV6.Bridges.PairingGram.gramC_eq (d : Rat) (hd : d ≠ 0) : ObeliskV6.Bridges.PairingGram.gramC d = 2 / d ^ 2 - 1
-/
#guard_msgs in
#check ObeliskV6.Bridges.PairingGram.gramC_eq

/--
info: def ObeliskV6.Bridges.PairingGram.loopTable : List ObeliskV6.Bridges.PairingGram.Pairing → List (List Nat) :=
fun (ps : List ObeliskV6.Bridges.PairingGram.Pairing) =>
  List.map
    (fun (p : ObeliskV6.Bridges.PairingGram.Pairing) =>
      List.map (fun (q : ObeliskV6.Bridges.PairingGram.Pairing) => ObeliskV6.Bridges.PairingGram.loops p q) ps)
    ps
-/
#guard_msgs in
#print ObeliskV6.Bridges.PairingGram.loopTable

/--
info: def ObeliskV6.Bridges.PairingGram.gram : Rat → List ObeliskV6.Bridges.PairingGram.Pairing → List (List Rat) :=
fun (d : Rat) (ps : List ObeliskV6.Bridges.PairingGram.Pairing) =>
  List.map (fun (x : List Nat) => List.map (fun (x : Nat) => d ^ x) x) (ObeliskV6.Bridges.PairingGram.loopTable ps)
-/
#guard_msgs in
#print ObeliskV6.Bridges.PairingGram.gram

/--
info: def ObeliskV6.Bridges.PairingGram.detF : Nat → List (List Rat) → Rat :=
fun (x : Nat) (x_1 : List (List Rat)) =>
  Nat.brecOn (motive := fun (x : Nat) => List (List Rat) → Rat) x ObeliskV6.Bridges.PairingGram.detF._f x_1
-/
#guard_msgs in
#print ObeliskV6.Bridges.PairingGram.detF

/--
info: def ObeliskV6.Bridges.PairingGram.det : List (List Rat) → Rat :=
fun (M : List (List Rat)) => ObeliskV6.Bridges.PairingGram.detF M.length M
-/
#guard_msgs in
#print ObeliskV6.Bridges.PairingGram.det

/--
info: 'ObeliskV6.Bridges.PairingGram.loopTable_four' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.PairingGram.loopTable_four

/--
info: ObeliskV6.Bridges.PairingGram.loopTable_four :
  ObeliskV6.Bridges.PairingGram.loopTable [ObeliskV6.Bridges.PairingGram.p₁, ObeliskV6.Bridges.PairingGram.p₂] =
    [[2, 1], [1, 2]]
-/
#guard_msgs in
#check ObeliskV6.Bridges.PairingGram.loopTable_four

/--
info: 'ObeliskV6.Bridges.PairingGram.gram_two_det' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.PairingGram.gram_two_det

/--
info: ObeliskV6.Bridges.PairingGram.gram_two_det (d : Rat) :
  ObeliskV6.Bridges.PairingGram.det
      (ObeliskV6.Bridges.PairingGram.gram d [ObeliskV6.Bridges.PairingGram.p₁, ObeliskV6.Bridges.PairingGram.p₂]) =
    d ^ 2 * (d - 1) * (d + 1)
-/
#guard_msgs in
#check ObeliskV6.Bridges.PairingGram.gram_two_det

/--
info: 'ObeliskV6.Bridges.PairingGram.gram_two_det_zero_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.PairingGram.gram_two_det_zero_iff

/--
info: ObeliskV6.Bridges.PairingGram.gram_two_det_zero_iff (d : Rat) (hd : d ≠ 0) :
  ObeliskV6.Bridges.PairingGram.det
        (ObeliskV6.Bridges.PairingGram.gram d [ObeliskV6.Bridges.PairingGram.p₁, ObeliskV6.Bridges.PairingGram.p₂]) =
      0 ↔
    d = 1 ∨ d = -1
-/
#guard_msgs in
#check ObeliskV6.Bridges.PairingGram.gram_two_det_zero_iff

/--
info: 'ObeliskV6.Bridges.PairingGram.ncPairings_six' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.PairingGram.ncPairings_six

/--
info: ObeliskV6.Bridges.PairingGram.ncPairings_six :
  ObeliskV6.Bridges.PairingGram.ncPairings 6 =
    [[1, 0, 3, 2, 5, 4], [1, 0, 5, 4, 3, 2], [3, 2, 1, 0, 5, 4], [5, 2, 1, 4, 3, 0], [5, 4, 3, 2, 1, 0]]
-/
#guard_msgs in
#check ObeliskV6.Bridges.PairingGram.ncPairings_six

/--
info: 'ObeliskV6.Bridges.PairingGram.loops_table_six' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.PairingGram.loops_table_six

/--
info: ObeliskV6.Bridges.PairingGram.loops_table_six :
  ObeliskV6.Bridges.PairingGram.loopTable (ObeliskV6.Bridges.PairingGram.ncPairings 6) =
    [[3, 2, 2, 1, 2], [2, 3, 1, 2, 1], [2, 1, 3, 2, 1], [1, 2, 2, 3, 2], [2, 1, 1, 2, 3]]
-/
#guard_msgs in
#check ObeliskV6.Bridges.PairingGram.loops_table_six

/--
info: 'ObeliskV6.Bridges.PairingGram.gram_three_det' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.PairingGram.gram_three_det

/--
info: ObeliskV6.Bridges.PairingGram.gram_three_det (d : Rat) :
  ObeliskV6.Bridges.PairingGram.det
      (ObeliskV6.Bridges.PairingGram.gram d (ObeliskV6.Bridges.PairingGram.ncPairings 6)) =
    d ^ 5 * (d - 1) ^ 4 * (d + 1) ^ 4 * (d ^ 2 - 2)
-/
#guard_msgs in
#check ObeliskV6.Bridges.PairingGram.gram_three_det

/--
info: 'ObeliskV6.Bridges.PairingGram.pow_pos' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.PairingGram.pow_pos

/--
info: ObeliskV6.Bridges.PairingGram.pow_pos (d : Rat) (hd : 0 < d) (n : Nat) : 0 < d ^ n
-/
#guard_msgs in
#check ObeliskV6.Bridges.PairingGram.pow_pos

/--
info: 'ObeliskV6.Bridges.PairingGram.gram_three_det_zero_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.PairingGram.gram_three_det_zero_iff

/--
info: ObeliskV6.Bridges.PairingGram.gram_three_det_zero_iff (d : Rat) (hd : 0 < d) :
  ObeliskV6.Bridges.PairingGram.det
        (ObeliskV6.Bridges.PairingGram.gram d (ObeliskV6.Bridges.PairingGram.ncPairings 6)) =
      0 ↔
    d = 1 ∨ d ^ 2 = 2
-/
#guard_msgs in
#check ObeliskV6.Bridges.PairingGram.gram_three_det_zero_iff
