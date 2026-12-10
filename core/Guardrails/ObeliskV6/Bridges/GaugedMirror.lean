import ObeliskV6.Bridges.GaugedMirror

/-! # Guard entries for `ObeliskV6.Bridges.GaugedMirror`. See `Guardrails.lean` for the rules. -/

set_option pp.funBinderTypes true
set_option pp.coercions.types true

/-! ## ObeliskV6.Bridges.GaugedMirror — `core/ObeliskV6/Bridges/GaugedMirror.lean` -/

/--
info: @[reducible] def ObeliskV6.Bridges.GaugedMirror.I3 : Type :=
Fin 3
-/
#guard_msgs in
#print ObeliskV6.Bridges.GaugedMirror.I3

/--
info: def ObeliskV6.Bridges.GaugedMirror.ifuse : ObeliskV6.Bridges.GaugedMirror.I3 →
  ObeliskV6.Bridges.GaugedMirror.I3 → List ObeliskV6.Bridges.GaugedMirror.I3 :=
fun (a b : ObeliskV6.Bridges.GaugedMirror.I3) =>
  match (↑a : Nat), (↑b : Nat) with
  | 0, x => [b]
  | x, 0 => [a]
  | 1, 1 => [0]
  | 1, 2 => [2]
  | 2, 1 => [2]
  | x, x_1 => [0, 1]
-/
#guard_msgs in
#print ObeliskV6.Bridges.GaugedMirror.ifuse

/--
info: def ObeliskV6.Bridges.GaugedMirror.h : ObeliskV6.Bridges.GaugedMirror.I3 → Nat :=
fun (a : ObeliskV6.Bridges.GaugedMirror.I3) => if (↑a : Nat) = 0 then 0 else if (↑a : Nat) = 1 then 8 else 1
-/
#guard_msgs in
#print ObeliskV6.Bridges.GaugedMirror.h

/--
info: @[reducible] def ObeliskV6.Bridges.GaugedMirror.P : Type :=
ObeliskV6.Bridges.GaugedMirror.I3 × ObeliskV6.Bridges.GaugedMirror.I3
-/
#guard_msgs in
#print ObeliskV6.Bridges.GaugedMirror.P

/--
info: def ObeliskV6.Bridges.GaugedMirror.tw : ObeliskV6.Bridges.GaugedMirror.P → Nat :=
fun (p : ObeliskV6.Bridges.GaugedMirror.P) =>
  (ObeliskV6.Bridges.GaugedMirror.h p.fst + 16 - ObeliskV6.Bridges.GaugedMirror.h p.snd) % 16
-/
#guard_msgs in
#print ObeliskV6.Bridges.GaugedMirror.tw

/--
info: def ObeliskV6.Bridges.GaugedMirror.nsig : ObeliskV6.Bridges.GaugedMirror.P → Nat :=
fun (p : ObeliskV6.Bridges.GaugedMirror.P) =>
  (if (↑p.fst : Nat) = 2 then 1 else 0) + if (↑p.snd : Nat) = 2 then 1 else 0
-/
#guard_msgs in
#print ObeliskV6.Bridges.GaugedMirror.nsig

/--
info: def ObeliskV6.Bridges.GaugedMirror.dimP : ObeliskV6.Bridges.GaugedMirror.P → Nat × Nat :=
fun (p : ObeliskV6.Bridges.GaugedMirror.P) =>
  if ObeliskV6.Bridges.GaugedMirror.nsig p = 0 then (1, 0)
  else if ObeliskV6.Bridges.GaugedMirror.nsig p = 1 then (0, 1) else (2, 0)
-/
#guard_msgs in
#print ObeliskV6.Bridges.GaugedMirror.dimP

/--
info: def ObeliskV6.Bridges.GaugedMirror.all9 : List ObeliskV6.Bridges.GaugedMirror.P :=
List.flatMap
  (fun (a : ObeliskV6.Bridges.GaugedMirror.I3) =>
    List.map (fun (b : ObeliskV6.Bridges.GaugedMirror.I3) => (a, b)) [0, 1, 2])
  [0, 1, 2]
-/
#guard_msgs in
#print ObeliskV6.Bridges.GaugedMirror.all9

/--
info: def ObeliskV6.Bridges.GaugedMirror.pfuse : ObeliskV6.Bridges.GaugedMirror.P →
  ObeliskV6.Bridges.GaugedMirror.P → List ObeliskV6.Bridges.GaugedMirror.P :=
fun (p q : ObeliskV6.Bridges.GaugedMirror.P) =>
  List.flatMap
    (fun (a : ObeliskV6.Bridges.GaugedMirror.I3) =>
      List.map (fun (b : ObeliskV6.Bridges.GaugedMirror.I3) => (a, b))
        (ObeliskV6.Bridges.GaugedMirror.ifuse p.snd q.snd))
    (ObeliskV6.Bridges.GaugedMirror.ifuse p.fst q.fst)
-/
#guard_msgs in
#print ObeliskV6.Bridges.GaugedMirror.pfuse

/--
info: def ObeliskV6.Bridges.GaugedMirror.gaugeCharge : ObeliskV6.Bridges.GaugedMirror.P :=
(1, 1)
-/
#guard_msgs in
#print ObeliskV6.Bridges.GaugedMirror.gaugeCharge

/--
info: def ObeliskV6.Bridges.GaugedMirror.unconfined : ObeliskV6.Bridges.GaugedMirror.P → Bool :=
fun (p : ObeliskV6.Bridges.GaugedMirror.P) => ((↑p.fst : Nat) == 2) == ((↑p.snd : Nat) == 2)
-/
#guard_msgs in
#print ObeliskV6.Bridges.GaugedMirror.unconfined

/--
info: 'ObeliskV6.Bridges.GaugedMirror.gaugeCharge_boson' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.GaugedMirror.gaugeCharge_boson

/--
info: ObeliskV6.Bridges.GaugedMirror.gaugeCharge_boson :
  ObeliskV6.Bridges.GaugedMirror.tw ObeliskV6.Bridges.GaugedMirror.gaugeCharge = 0
-/
#guard_msgs in
#check ObeliskV6.Bridges.GaugedMirror.gaugeCharge_boson

/--
info: 'ObeliskV6.Bridges.GaugedMirror.unconfined_iff' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.GaugedMirror.unconfined_iff

/--
info: ObeliskV6.Bridges.GaugedMirror.unconfined_iff (p : ObeliskV6.Bridges.GaugedMirror.P) :
  p ∈ ObeliskV6.Bridges.GaugedMirror.all9 →
    ObeliskV6.Bridges.GaugedMirror.unconfined p =
      ((↑p.fst : Nat) == 2 && (↑p.snd : Nat) == 2 || (↑p.fst : Nat) != 2 && (↑p.snd : Nat) != 2)
-/
#guard_msgs in
#check ObeliskV6.Bridges.GaugedMirror.unconfined_iff

/--
info: def ObeliskV6.Bridges.GaugedMirror.toWord : ObeliskV6.Bridges.GaugedMirror.P → ObeliskV6.Cocycles.Z2xZ2.G :=
fun (p : ObeliskV6.Bridges.GaugedMirror.P) =>
  if (p.fst == p.snd) = true then ObeliskV6.Cocycles.Z2xZ2.zero else ObeliskV6.Bridges.LadderBoundaries.gXZ
-/
#guard_msgs in
#print ObeliskV6.Bridges.GaugedMirror.toWord

/--
info: 'ObeliskV6.Bridges.GaugedMirror.toWord_twist' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.GaugedMirror.toWord_twist

/--
info: ObeliskV6.Bridges.GaugedMirror.toWord_twist (p : ObeliskV6.Bridges.GaugedMirror.P) :
  p ∈ ObeliskV6.Bridges.GaugedMirror.all9 →
    ObeliskV6.Bridges.GaugedMirror.unconfined p = true →
      ObeliskV6.Bridges.GaugedMirror.nsig p = 0 →
        ObeliskV6.Bridges.GaugedMirror.tw p =
          8 * (ObeliskV6.Bridges.OneFormSandwich.qf (ObeliskV6.Bridges.GaugedMirror.toWord p)).toNat
-/
#guard_msgs in
#check ObeliskV6.Bridges.GaugedMirror.toWord_twist

/--
info: 'ObeliskV6.Bridges.GaugedMirror.gauge_identifies' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.GaugedMirror.gauge_identifies

/--
info: ObeliskV6.Bridges.GaugedMirror.gauge_identifies :
  ObeliskV6.Bridges.GaugedMirror.pfuse (0, 0) ObeliskV6.Bridges.GaugedMirror.gaugeCharge = [(1, 1)] ∧
    ObeliskV6.Bridges.GaugedMirror.pfuse (0, 1) ObeliskV6.Bridges.GaugedMirror.gaugeCharge = [(1, 0)]
-/
#guard_msgs in
#check ObeliskV6.Bridges.GaugedMirror.gauge_identifies

/--
info: 'ObeliskV6.Bridges.GaugedMirror.σσ_fixed' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.GaugedMirror.σσ_fixed

/--
info: ObeliskV6.Bridges.GaugedMirror.σσ_fixed :
  ObeliskV6.Bridges.GaugedMirror.pfuse (2, 2) ObeliskV6.Bridges.GaugedMirror.gaugeCharge = [(2, 2)] ∧
    ObeliskV6.Bridges.GaugedMirror.tw (2, 2) = 0 ∧ ObeliskV6.Bridges.GaugedMirror.dimP (2, 2) = (2, 0)
-/
#guard_msgs in
#check ObeliskV6.Bridges.GaugedMirror.σσ_fixed

/--
info: 'ObeliskV6.Bridges.GaugedMirror.defects' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.GaugedMirror.defects

/--
info: ObeliskV6.Bridges.GaugedMirror.defects :
  List.filter (fun (p : ObeliskV6.Bridges.GaugedMirror.P) => !ObeliskV6.Bridges.GaugedMirror.unconfined p)
        ObeliskV6.Bridges.GaugedMirror.all9 =
      [(0, 2), (1, 2), (2, 0), (2, 1)] ∧
    ObeliskV6.Bridges.GaugedMirror.pfuse (2, 0) ObeliskV6.Bridges.GaugedMirror.gaugeCharge = [(2, 1)] ∧
      ObeliskV6.Bridges.GaugedMirror.pfuse (0, 2) ObeliskV6.Bridges.GaugedMirror.gaugeCharge = [(1, 2)] ∧
        ObeliskV6.Bridges.GaugedMirror.dimP (2, 0) = (0, 1) ∧
          ObeliskV6.Bridges.GaugedMirror.dimP (0, 2) = (0, 1) ∧
            ObeliskV6.Bridges.GaugedMirror.tw (2, 0) = 1 ∧
              ObeliskV6.Bridges.GaugedMirror.tw (2, 1) = 9 ∧
                ObeliskV6.Bridges.GaugedMirror.tw (0, 2) = 15 ∧ ObeliskV6.Bridges.GaugedMirror.tw (1, 2) = 7
-/
#guard_msgs in
#check ObeliskV6.Bridges.GaugedMirror.defects

/--
info: def ObeliskV6.Bridges.GaugedMirror.subsetOf : Nat → List ObeliskV6.Bridges.GaugedMirror.P :=
fun (m : Nat) =>
  List.filterMap
    (fun (x : ObeliskV6.Bridges.GaugedMirror.P × Nat) =>
      match x with
      | (p, i) => if m.testBit i = true then some p else none)
    (ObeliskV6.Bridges.GaugedMirror.all9.zip (List.range 9))
-/
#guard_msgs in
#print ObeliskV6.Bridges.GaugedMirror.subsetOf

/--
info: def ObeliskV6.Bridges.GaugedMirror.closed : List ObeliskV6.Bridges.GaugedMirror.P → Bool :=
fun (s : List ObeliskV6.Bridges.GaugedMirror.P) =>
  s.all fun (p : ObeliskV6.Bridges.GaugedMirror.P) =>
    s.all fun (q : ObeliskV6.Bridges.GaugedMirror.P) =>
      (ObeliskV6.Bridges.GaugedMirror.pfuse p q).all fun (x : ObeliskV6.Bridges.GaugedMirror.P) => s.contains x
-/
#guard_msgs in
#print ObeliskV6.Bridges.GaugedMirror.closed

/--
info: def ObeliskV6.Bridges.GaugedMirror.totalDim : List ObeliskV6.Bridges.GaugedMirror.P → Nat × Nat :=
fun (s : List ObeliskV6.Bridges.GaugedMirror.P) =>
  List.foldl
    (fun (acc : Nat × Nat) (p : ObeliskV6.Bridges.GaugedMirror.P) =>
      (acc.fst + (ObeliskV6.Bridges.GaugedMirror.dimP p).fst, acc.snd + (ObeliskV6.Bridges.GaugedMirror.dimP p).snd))
    (0, 0) s
-/
#guard_msgs in
#print ObeliskV6.Bridges.GaugedMirror.totalDim

/--
info: def ObeliskV6.Bridges.GaugedMirror.s2 : ObeliskV6.Bridges.GaugedMirror.I3 →
  ObeliskV6.Bridges.GaugedMirror.I3 → Int × Int :=
fun (a b : ObeliskV6.Bridges.GaugedMirror.I3) =>
  match (↑a : Nat), (↑b : Nat) with
  | 2, 2 => (0, 0)
  | 2, 1 => (0, -1)
  | 1, 2 => (0, -1)
  | 2, 0 => (0, 1)
  | 0, 2 => (0, 1)
  | x, x_1 => (1, 0)
-/
#guard_msgs in
#print ObeliskV6.Bridges.GaugedMirror.s2

/--
info: def ObeliskV6.Bridges.GaugedMirror.zmul : Int × Int → Int × Int → Int × Int :=
fun (x y : Int × Int) => (x.fst * y.fst + 2 * x.snd * y.snd, x.fst * y.snd + x.snd * y.fst)
-/
#guard_msgs in
#print ObeliskV6.Bridges.GaugedMirror.zmul

/--
info: def ObeliskV6.Bridges.GaugedMirror.S4 : ObeliskV6.Bridges.GaugedMirror.P →
  ObeliskV6.Bridges.GaugedMirror.P → Int × Int :=
fun (p q : ObeliskV6.Bridges.GaugedMirror.P) =>
  ObeliskV6.Bridges.GaugedMirror.zmul (ObeliskV6.Bridges.GaugedMirror.s2 p.fst q.fst)
    (ObeliskV6.Bridges.GaugedMirror.s2 p.snd q.snd)
-/
#guard_msgs in
#print ObeliskV6.Bridges.GaugedMirror.S4

/--
info: def ObeliskV6.Bridges.GaugedMirror.sInv : List ObeliskV6.Bridges.GaugedMirror.P → Bool :=
fun (s : List ObeliskV6.Bridges.GaugedMirror.P) =>
  ObeliskV6.Bridges.GaugedMirror.all9.all fun (p : ObeliskV6.Bridges.GaugedMirror.P) =>
    have v :=
      List.foldl
        (fun (acc : Int × Int) (q : ObeliskV6.Bridges.GaugedMirror.P) =>
          (acc.fst + (ObeliskV6.Bridges.GaugedMirror.S4 p q).fst,
            acc.snd + (ObeliskV6.Bridges.GaugedMirror.S4 p q).snd))
        (0, 0) s;
    v == if s.contains p = true then (4, 0) else (0, 0)
-/
#guard_msgs in
#print ObeliskV6.Bridges.GaugedMirror.sInv

/--
info: def ObeliskV6.Bridges.GaugedMirror.bosonicCand : List ObeliskV6.Bridges.GaugedMirror.P → Bool :=
fun (s : List ObeliskV6.Bridges.GaugedMirror.P) =>
  (s.contains (0, 0) && s.all fun (p : ObeliskV6.Bridges.GaugedMirror.P) => ObeliskV6.Bridges.GaugedMirror.tw p == 0) &&
    ObeliskV6.Bridges.GaugedMirror.sInv s
-/
#guard_msgs in
#print ObeliskV6.Bridges.GaugedMirror.bosonicCand

/--
info: def ObeliskV6.Bridges.GaugedMirror.fermionicCand : List ObeliskV6.Bridges.GaugedMirror.P → Bool :=
fun (s : List ObeliskV6.Bridges.GaugedMirror.P) =>
  (((s.contains (0, 0) &&
            s.all fun (p : ObeliskV6.Bridges.GaugedMirror.P) => ObeliskV6.Bridges.GaugedMirror.nsig p == 0) &&
          ObeliskV6.Bridges.GaugedMirror.closed s &&
        s.all fun (p : ObeliskV6.Bridges.GaugedMirror.P) =>
          ObeliskV6.Bridges.GaugedMirror.tw p == 0 || ObeliskV6.Bridges.GaugedMirror.tw p == 8) &&
      s.any fun (p : ObeliskV6.Bridges.GaugedMirror.P) => ObeliskV6.Bridges.GaugedMirror.tw p == 8) &&
    ObeliskV6.Bridges.GaugedMirror.totalDim s == (4, 0)
-/
#guard_msgs in
#print ObeliskV6.Bridges.GaugedMirror.fermionicCand

/--
info: 'ObeliskV6.Bridges.GaugedMirror.bosonic_lagrangian_unique' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.GaugedMirror.bosonic_lagrangian_unique

/--
info: ObeliskV6.Bridges.GaugedMirror.bosonic_lagrangian_unique :
  List.filter ObeliskV6.Bridges.GaugedMirror.bosonicCand
      (List.map ObeliskV6.Bridges.GaugedMirror.subsetOf (List.range 512)) =
    [[(0, 0), (1, 1), (2, 2)]]
-/
#guard_msgs in
#check ObeliskV6.Bridges.GaugedMirror.bosonic_lagrangian_unique

/--
info: 'ObeliskV6.Bridges.GaugedMirror.fermionic_lagrangian_unique' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.GaugedMirror.fermionic_lagrangian_unique

/--
info: ObeliskV6.Bridges.GaugedMirror.fermionic_lagrangian_unique :
  List.filter ObeliskV6.Bridges.GaugedMirror.fermionicCand
      (List.map ObeliskV6.Bridges.GaugedMirror.subsetOf (List.range 512)) =
    [[(0, 0), (0, 1), (1, 0), (1, 1)]]
-/
#guard_msgs in
#check ObeliskV6.Bridges.GaugedMirror.fermionic_lagrangian_unique
