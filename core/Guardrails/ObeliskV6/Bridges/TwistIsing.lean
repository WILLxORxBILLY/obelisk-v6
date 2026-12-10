import ObeliskV6.Bridges.TwistIsing

/-! # Guard entries for `ObeliskV6.Bridges.TwistIsing`. See `Guardrails.lean` for the rules. -/

set_option pp.funBinderTypes true
set_option pp.coercions.types true

/-! ## ObeliskV6.Bridges.TwistIsing — `core/ObeliskV6/Bridges/TwistIsing.lean` -/

/--
info: def ObeliskV6.Bridges.TwistIsing.p : Nat → Nat :=
fun (a : Nat) => (ObeliskV6.Bridges.TwistDefects.toProd a).fst
-/
#guard_msgs in
#print ObeliskV6.Bridges.TwistIsing.p

/--
info: def ObeliskV6.Bridges.TwistIsing.overK : Nat → Nat → Nat → Nat :=
fun (a b k : Nat) =>
  List.foldl (fun (s c : Nat) => s + ObeliskV6.Bridges.TwistDefects.twistRing.N a b c) 0
    (List.filter (fun (c : Nat) => ObeliskV6.Bridges.TwistIsing.p c == k) (List.range 6))
-/
#guard_msgs in
#print ObeliskV6.Bridges.TwistIsing.overK

/--
info: 'ObeliskV6.Bridges.TwistIsing.onto_ising' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.TwistIsing.onto_ising

/--
info: ObeliskV6.Bridges.TwistIsing.onto_ising (a : Nat) :
  a < 6 →
    ∀ (b : Nat),
      b < 6 →
        ∀ (k : Nat),
          k < 3 →
            ObeliskV6.Bridges.TwistIsing.overK a b k =
              ObeliskV6.Fusion.ising.N (ObeliskV6.Bridges.TwistIsing.p a) (ObeliskV6.Bridges.TwistIsing.p b) k
-/
#guard_msgs in
#check ObeliskV6.Bridges.TwistIsing.onto_ising

/--
info: 'ObeliskV6.Bridges.TwistIsing.onto_fusion_ising' does not depend on any axioms
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.TwistIsing.onto_fusion_ising

/--
info: ObeliskV6.Bridges.TwistIsing.onto_fusion_ising :
  ObeliskV6.Bridges.TwistIsing.p 4 = ObeliskV6.Fusion.isingLabel ObeliskV6.Fusion.Ising.L.N ∧
    ObeliskV6.Bridges.TwistIsing.p 5 = ObeliskV6.Fusion.isingLabel ObeliskV6.Fusion.Ising.L.N ∧
      ObeliskV6.Bridges.TwistIsing.p 3 = ObeliskV6.Fusion.isingLabel ObeliskV6.Fusion.Ising.L.eta ∧
        ObeliskV6.Bridges.TwistIsing.p 0 = ObeliskV6.Fusion.isingLabel ObeliskV6.Fusion.Ising.L.one ∧
          ObeliskV6.Fusion.Ising.fus ObeliskV6.Fusion.Ising.L.N ObeliskV6.Fusion.Ising.L.N
                ObeliskV6.Fusion.Ising.L.one =
              1 ∧
            ObeliskV6.Fusion.Ising.fus ObeliskV6.Fusion.Ising.L.N ObeliskV6.Fusion.Ising.L.N
                ObeliskV6.Fusion.Ising.L.eta =
              1
-/
#guard_msgs in
#check ObeliskV6.Bridges.TwistIsing.onto_fusion_ising

/--
info: 'ObeliskV6.Bridges.TwistIsing.dim_preserved' does not depend on any axioms
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.TwistIsing.dim_preserved

/--
info: ObeliskV6.Bridges.TwistIsing.dim_preserved (a : Nat) :
  a < 6 → ObeliskV6.Bridges.TwistDefects.twistDim a = ObeliskV6.Fusion.isingDim (ObeliskV6.Bridges.TwistIsing.p a)
-/
#guard_msgs in
#check ObeliskV6.Bridges.TwistIsing.dim_preserved
