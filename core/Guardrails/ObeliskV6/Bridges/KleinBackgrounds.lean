import ObeliskV6.Bridges.KleinBackgrounds

/-! # Guard entries for `ObeliskV6.Bridges.KleinBackgrounds`. See `Guardrails.lean` for the rules. -/

set_option pp.funBinderTypes true
set_option pp.coercions.types true

/-! ## ObeliskV6.Bridges.KleinBackgrounds — `core/ObeliskV6/Bridges/KleinBackgrounds.lean` -/

/--
info: def ObeliskV6.Bridges.KleinBackgrounds.sgb : ObeliskV6.Bridges.QuaternionClass.Twisted.E → Int :=
fun (g : ObeliskV6.Bridges.QuaternionClass.Twisted.E) => if ObeliskV6.Bridges.WilsonLift.b g = 1 then -1 else 1
-/
#guard_msgs in
#print ObeliskV6.Bridges.KleinBackgrounds.sgb

/--
info: 'ObeliskV6.Bridges.KleinBackgrounds.klein_relations' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.KleinBackgrounds.klein_relations

/--
info: ObeliskV6.Bridges.KleinBackgrounds.klein_relations :
  ObeliskV6.Bridges.QuaternionClass.Twisted.emul 4 12 = 0 ∧
    ObeliskV6.Bridges.QuaternionClass.Twisted.emul (ObeliskV6.Bridges.QuaternionClass.Twisted.emul 4 2) 12 = 2 ∧
      ObeliskV6.Bridges.QuaternionClass.Twisted.emul 5 13 = 0 ∧
        ObeliskV6.Bridges.QuaternionClass.Twisted.emul (ObeliskV6.Bridges.QuaternionClass.Twisted.emul 5 2) 13 = 2 ∧
          ObeliskV6.Bridges.QuaternionClass.Twisted.emul 2 2 = 0 ∧
            ObeliskV6.Bridges.WilsonLift.b 4 = 1 ∧
              ObeliskV6.Bridges.WilsonLift.b 5 = 1 ∧ ObeliskV6.Bridges.WilsonLift.b 2 = 0
-/
#guard_msgs in
#check ObeliskV6.Bridges.KleinBackgrounds.klein_relations

/--
info: def ObeliskV6.Bridges.KleinBackgrounds.bd1 : List
    (Int × ObeliskV6.Bridges.QuaternionClass.Twisted.E × ObeliskV6.Bridges.QuaternionClass.Twisted.E) →
  List (Int × ObeliskV6.Bridges.QuaternionClass.Twisted.E) :=
fun (c : List (Int × ObeliskV6.Bridges.QuaternionClass.Twisted.E × ObeliskV6.Bridges.QuaternionClass.Twisted.E)) =>
  List.flatMap
    (fun (t : Int × ObeliskV6.Bridges.QuaternionClass.Twisted.E × ObeliskV6.Bridges.QuaternionClass.Twisted.E) =>
      [(t.fst * ObeliskV6.Bridges.KleinBackgrounds.sgb t.snd.fst, t.snd.snd),
        (-t.fst, ObeliskV6.Bridges.QuaternionClass.Twisted.emul t.snd.fst t.snd.snd), (t.fst, t.snd.fst)])
    c
-/
#guard_msgs in
#print ObeliskV6.Bridges.KleinBackgrounds.bd1

/--
info: def ObeliskV6.Bridges.KleinBackgrounds.neg1 : Int × ObeliskV6.Bridges.QuaternionClass.Twisted.E →
  Int × ObeliskV6.Bridges.QuaternionClass.Twisted.E :=
fun (t : Int × ObeliskV6.Bridges.QuaternionClass.Twisted.E) => (-t.fst, t.snd)
-/
#guard_msgs in
#print ObeliskV6.Bridges.KleinBackgrounds.neg1

/--
info: def ObeliskV6.Bridges.KleinBackgrounds.KH : List
  (Int × ObeliskV6.Bridges.QuaternionClass.Twisted.E × ObeliskV6.Bridges.QuaternionClass.Twisted.E) :=
[(1, 2, 4), (1, 6, 2)]
-/
#guard_msgs in
#print ObeliskV6.Bridges.KleinBackgrounds.KH

/--
info: def ObeliskV6.Bridges.KleinBackgrounds.KJ : List
  (Int × ObeliskV6.Bridges.QuaternionClass.Twisted.E × ObeliskV6.Bridges.QuaternionClass.Twisted.E) :=
[(1, 2, 5), (1, 7, 2)]
-/
#guard_msgs in
#print ObeliskV6.Bridges.KleinBackgrounds.KJ

/--
info: 'ObeliskV6.Bridges.KleinBackgrounds.KH_in' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.KleinBackgrounds.KH_in

/--
info: ObeliskV6.Bridges.KleinBackgrounds.KH_in
  (t : Int × ObeliskV6.Bridges.QuaternionClass.Twisted.E × ObeliskV6.Bridges.QuaternionClass.Twisted.E) :
  t ∈ ObeliskV6.Bridges.KleinBackgrounds.KH →
    ObeliskV6.Bridges.WilsonLift.inH t.snd.fst = true ∧ ObeliskV6.Bridges.WilsonLift.inH t.snd.snd = true
-/
#guard_msgs in
#check ObeliskV6.Bridges.KleinBackgrounds.KH_in

/--
info: 'ObeliskV6.Bridges.KleinBackgrounds.KJ_in' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.KleinBackgrounds.KJ_in

/--
info: ObeliskV6.Bridges.KleinBackgrounds.KJ_in
  (t : Int × ObeliskV6.Bridges.QuaternionClass.Twisted.E × ObeliskV6.Bridges.QuaternionClass.Twisted.E) :
  t ∈ ObeliskV6.Bridges.KleinBackgrounds.KJ →
    ObeliskV6.Bridges.WilsonLift.inJ t.snd.fst = true ∧ ObeliskV6.Bridges.WilsonLift.inJ t.snd.snd = true
-/
#guard_msgs in
#check ObeliskV6.Bridges.KleinBackgrounds.KJ_in

/--
info: 'ObeliskV6.Bridges.KleinBackgrounds.KH_cycle' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.KleinBackgrounds.KH_cycle

/--
info: ObeliskV6.Bridges.KleinBackgrounds.KH_cycle :
  (ObeliskV6.Bridges.KleinBackgrounds.bd1 ObeliskV6.Bridges.KleinBackgrounds.KH).Perm
    ([(1, 4), (1, 2), (1, 6)] ++ List.map ObeliskV6.Bridges.KleinBackgrounds.neg1 [(1, 4), (1, 2), (1, 6)])
-/
#guard_msgs in
#check ObeliskV6.Bridges.KleinBackgrounds.KH_cycle

/--
info: 'ObeliskV6.Bridges.KleinBackgrounds.KJ_cycle' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.KleinBackgrounds.KJ_cycle

/--
info: ObeliskV6.Bridges.KleinBackgrounds.KJ_cycle :
  (ObeliskV6.Bridges.KleinBackgrounds.bd1 ObeliskV6.Bridges.KleinBackgrounds.KJ).Perm
    ([(1, 5), (1, 2), (1, 7)] ++ List.map ObeliskV6.Bridges.KleinBackgrounds.neg1 [(1, 5), (1, 2), (1, 7)])
-/
#guard_msgs in
#check ObeliskV6.Bridges.KleinBackgrounds.KJ_cycle

/--
info: def ObeliskV6.Bridges.KleinBackgrounds.N : List
  (Int ×
    ObeliskV6.Bridges.QuaternionClass.Twisted.E ×
      ObeliskV6.Bridges.QuaternionClass.Twisted.E × ObeliskV6.Bridges.QuaternionClass.Twisted.E) :=
[(-1, 1, 1, 4), (1, 1, 1, 5), (1, 1, 6, 2)]
-/
#guard_msgs in
#print ObeliskV6.Bridges.KleinBackgrounds.N

/--
info: def ObeliskV6.Bridges.KleinBackgrounds.NP : List
  (Int × ObeliskV6.Bridges.QuaternionClass.Twisted.E × ObeliskV6.Bridges.QuaternionClass.Twisted.E) :=
[(1, 1, 1), (1, 1, 5), (1, 1, 6), (1, 1, 4)]
-/
#guard_msgs in
#print ObeliskV6.Bridges.KleinBackgrounds.NP

/--
info: 'ObeliskV6.Bridges.KleinBackgrounds.N_boundary' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.KleinBackgrounds.N_boundary

/--
info: ObeliskV6.Bridges.KleinBackgrounds.N_boundary :
  (ObeliskV6.Bridges.QuaternionClass.bd ObeliskV6.Bridges.QuaternionClass.Twisted.emul
        ObeliskV6.Bridges.KleinBackgrounds.sgb ObeliskV6.Bridges.KleinBackgrounds.N).Perm
    (ObeliskV6.Bridges.KleinBackgrounds.KH ++
        List.map ObeliskV6.Bridges.QuaternionClass.negc ObeliskV6.Bridges.KleinBackgrounds.KJ ++
      (ObeliskV6.Bridges.KleinBackgrounds.NP ++
        List.map ObeliskV6.Bridges.QuaternionClass.negc ObeliskV6.Bridges.KleinBackgrounds.NP))
-/
#guard_msgs in
#check ObeliskV6.Bridges.KleinBackgrounds.N_boundary

/--
info: 'ObeliskV6.Bridges.KleinBackgrounds.pair2_append' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.KleinBackgrounds.pair2_append

/--
info: ObeliskV6.Bridges.KleinBackgrounds.pair2_append
  (η : ObeliskV6.Bridges.QuaternionClass.Twisted.E → ObeliskV6.Bridges.QuaternionClass.Twisted.E → Rat)
  (L M : List (Int × ObeliskV6.Bridges.QuaternionClass.Twisted.E × ObeliskV6.Bridges.QuaternionClass.Twisted.E)) :
  ObeliskV6.Bridges.QuaternionClass.pair2 η (L ++ M) =
    ObeliskV6.Bridges.QuaternionClass.pair2 η L + ObeliskV6.Bridges.QuaternionClass.pair2 η M
-/
#guard_msgs in
#check ObeliskV6.Bridges.KleinBackgrounds.pair2_append

/--
info: 'ObeliskV6.Bridges.KleinBackgrounds.pair2_neg' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.KleinBackgrounds.pair2_neg

/--
info: ObeliskV6.Bridges.KleinBackgrounds.pair2_neg
  (η : ObeliskV6.Bridges.QuaternionClass.Twisted.E → ObeliskV6.Bridges.QuaternionClass.Twisted.E → Rat)
  (L : List (Int × ObeliskV6.Bridges.QuaternionClass.Twisted.E × ObeliskV6.Bridges.QuaternionClass.Twisted.E)) :
  ObeliskV6.Bridges.QuaternionClass.pair2 η (List.map ObeliskV6.Bridges.QuaternionClass.negc L) =
    -ObeliskV6.Bridges.QuaternionClass.pair2 η L
-/
#guard_msgs in
#check ObeliskV6.Bridges.KleinBackgrounds.pair2_neg

/--
info: 'ObeliskV6.Bridges.KleinBackgrounds.full_group_blind' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.KleinBackgrounds.full_group_blind

/--
info: ObeliskV6.Bridges.KleinBackgrounds.full_group_blind
  (η : ObeliskV6.Bridges.QuaternionClass.Twisted.E → ObeliskV6.Bridges.QuaternionClass.Twisted.E → Rat)
  (hη :
    ∀ (g h k : ObeliskV6.Bridges.QuaternionClass.Twisted.E),
      ∃ (m : Int),
        ObeliskV6.Bridges.QuaternionClass.δ2 ObeliskV6.Bridges.QuaternionClass.Twisted.emul
            ObeliskV6.Bridges.KleinBackgrounds.sgb η g h k =
          (↑m : Rat)) :
  ∃ (m : Int),
    ObeliskV6.Bridges.QuaternionClass.pair2 η ObeliskV6.Bridges.KleinBackgrounds.KH -
        ObeliskV6.Bridges.QuaternionClass.pair2 η ObeliskV6.Bridges.KleinBackgrounds.KJ =
      (↑m : Rat)
-/
#guard_msgs in
#check ObeliskV6.Bridges.KleinBackgrounds.full_group_blind

/--
info: 'ObeliskV6.Bridges.KleinBackgrounds.relative_sign' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.KleinBackgrounds.relative_sign

/--
info: ObeliskV6.Bridges.KleinBackgrounds.relative_sign :
  (List.map
          (fun (t : Int × ObeliskV6.Bridges.QuaternionClass.Twisted.E × ObeliskV6.Bridges.QuaternionClass.Twisted.E) =>
            ObeliskV6.Bridges.WilsonLift.b t.snd.fst * ObeliskV6.Bridges.WilsonLift.r t.snd.snd)
          ObeliskV6.Bridges.KleinBackgrounds.KH).sum =
      1 ∧
    (List.map
          (fun (t : Int × ObeliskV6.Bridges.QuaternionClass.Twisted.E × ObeliskV6.Bridges.QuaternionClass.Twisted.E) =>
            ObeliskV6.Bridges.WilsonLift.b t.snd.fst * ObeliskV6.Bridges.WilsonLift.r t.snd.snd)
          ObeliskV6.Bridges.KleinBackgrounds.KJ).sum =
      1
-/
#guard_msgs in
#check ObeliskV6.Bridges.KleinBackgrounds.relative_sign
