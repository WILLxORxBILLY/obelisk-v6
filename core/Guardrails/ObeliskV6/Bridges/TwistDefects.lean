import ObeliskV6.Bridges.TwistDefects

/-! # Guard entries for `ObeliskV6.Bridges.TwistDefects`. See `Guardrails.lean` for the rules. -/

set_option pp.funBinderTypes true
set_option pp.coercions.types true

/-! ## ObeliskV6.Bridges.TwistDefects — `core/ObeliskV6/Bridges/TwistDefects.lean` -/

/--
info: def ObeliskV6.Bridges.TwistDefects.twistN : Nat → Nat → Nat → Nat :=
fun (a b c : Nat) =>
  if a < 4 ∧ b < 4 then if c = a ^^^ b then 1 else 0
  else
    if a < 4 then if c = if a = 0 ∨ a = 3 then b else 9 - b then 1 else 0
    else
      if b < 4 then if c = if b = 0 ∨ b = 3 then a else 9 - a then 1 else 0
      else if a = b then if c = 0 ∨ c = 3 then 1 else 0 else if c = 1 ∨ c = 2 then 1 else 0
-/
#guard_msgs in
#print ObeliskV6.Bridges.TwistDefects.twistN

/--
info: def ObeliskV6.Bridges.TwistDefects.twistTable : ObeliskV6.Fusion.Table :=
{ size := 6, N := ObeliskV6.Bridges.TwistDefects.twistN, dual := fun (a : Nat) => a }
-/
#guard_msgs in
#print ObeliskV6.Bridges.TwistDefects.twistTable

/--
info: def ObeliskV6.Bridges.TwistDefects.twistRing : ObeliskV6.Fusion.FusionRing :=
ObeliskV6.Fusion.FusionRing.ofChecks ObeliskV6.Bridges.TwistDefects.twistTable
  ObeliskV6.Bridges.TwistDefects.twistRing._proof_1 ObeliskV6.Bridges.TwistDefects.twistRing._proof_2
  ObeliskV6.Bridges.TwistDefects.twistRing._proof_3 ObeliskV6.Bridges.TwistDefects.twistRing._proof_4
  ObeliskV6.Bridges.TwistDefects.twistRing._proof_5 ObeliskV6.Bridges.TwistDefects.twistRing._proof_6
-/
#guard_msgs in
#print ObeliskV6.Bridges.TwistDefects.twistRing

/--
info: 'ObeliskV6.Bridges.TwistDefects.twist_is_bombin' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.TwistDefects.twist_is_bombin

/--
info: ObeliskV6.Bridges.TwistDefects.twist_is_bombin :
  ObeliskV6.Cited.TwistDefects.TwistFusion ObeliskV6.Bridges.TwistDefects.twistRing.N
-/
#guard_msgs in
#check ObeliskV6.Bridges.TwistDefects.twist_is_bombin

/--
info: def ObeliskV6.Bridges.TwistDefects.toProd : Nat → Nat × Nat :=
fun (x : Nat) =>
  match x with
  | 0 => (0, 0)
  | 1 => (0, 1)
  | 2 => (1, 1)
  | 3 => (1, 0)
  | 4 => (2, 0)
  | x => (2, 1)
-/
#guard_msgs in
#print ObeliskV6.Bridges.TwistDefects.toProd

/--
info: 'ObeliskV6.Bridges.TwistDefects.twist_is_ising_times_vec2' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.TwistDefects.twist_is_ising_times_vec2

/--
info: ObeliskV6.Bridges.TwistDefects.twist_is_ising_times_vec2 (a : Nat) :
  a < 6 →
    ∀ (b : Nat),
      b < 6 →
        ∀ (c : Nat),
          c < 6 →
            ObeliskV6.Bridges.TwistDefects.twistRing.N a b c =
              ObeliskV6.Fusion.ising.N (ObeliskV6.Bridges.TwistDefects.toProd a).fst
                  (ObeliskV6.Bridges.TwistDefects.toProd b).fst (ObeliskV6.Bridges.TwistDefects.toProd c).fst *
                ObeliskV6.Fusion.vec2.N (ObeliskV6.Bridges.TwistDefects.toProd a).snd
                  (ObeliskV6.Bridges.TwistDefects.toProd b).snd (ObeliskV6.Bridges.TwistDefects.toProd c).snd
-/
#guard_msgs in
#check ObeliskV6.Bridges.TwistDefects.twist_is_ising_times_vec2

/--
info: 'ObeliskV6.Bridges.TwistDefects.four_classes_split' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.TwistDefects.four_classes_split

/--
info: ObeliskV6.Bridges.TwistDefects.four_classes_split :
  ObeliskV6.Bridges.TwistDefects.twistRing.N 4 4 0 + ObeliskV6.Bridges.TwistDefects.twistRing.N 4 5 0 = 1 ∧
    ObeliskV6.Bridges.TwistDefects.twistRing.N 4 4 1 + ObeliskV6.Bridges.TwistDefects.twistRing.N 4 5 1 = 1 ∧
      ObeliskV6.Bridges.TwistDefects.twistRing.N 4 4 2 + ObeliskV6.Bridges.TwistDefects.twistRing.N 4 5 2 = 1 ∧
        ObeliskV6.Bridges.TwistDefects.twistRing.N 4 4 3 + ObeliskV6.Bridges.TwistDefects.twistRing.N 4 5 3 = 1 ∧
          ObeliskV6.Bridges.TwistDefects.twistRing.N 4 4 1 = 0 ∧ ObeliskV6.Bridges.TwistDefects.twistRing.N 4 5 0 = 0
-/
#guard_msgs in
#check ObeliskV6.Bridges.TwistDefects.four_classes_split

/--
info: def ObeliskV6.Bridges.TwistDefects.twistDim : Nat → ObeliskV6.Fusion.Quad 2 0 :=
fun (a : Nat) => if a ≥ 4 then { a := 0, b := 1 } else { a := 1, b := 0 }
-/
#guard_msgs in
#print ObeliskV6.Bridges.TwistDefects.twistDim

/--
info: 'ObeliskV6.Bridges.TwistDefects.twist_dim' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.TwistDefects.twist_dim

/--
info: ObeliskV6.Bridges.TwistDefects.twist_dim :
  ObeliskV6.Fusion.IsCharacter ObeliskV6.Bridges.TwistDefects.twistRing ObeliskV6.Bridges.TwistDefects.twistDim = true ∧
    ObeliskV6.Fusion.globalDim ObeliskV6.Bridges.TwistDefects.twistRing ObeliskV6.Bridges.TwistDefects.twistDim =
      { a := 8, b := 0 }
-/
#guard_msgs in
#check ObeliskV6.Bridges.TwistDefects.twist_dim

/--
info: 'ObeliskV6.Bridges.TwistDefects.twist_rung' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.TwistDefects.twist_rung

/--
info: ObeliskV6.Bridges.TwistDefects.twist_rung :
  ObeliskV6.Bridges.Ladder.Rung ObeliskV6.Bridges.TwistDefects.twistRing 4 2 = true ∧
    ObeliskV6.Bridges.Ladder.Rung ObeliskV6.Bridges.TwistDefects.twistRing 5 2 = true ∧
      ObeliskV6.Bridges.Ladder.Rung ObeliskV6.Fusion.tyKlein 4 4 = true
-/
#guard_msgs in
#check ObeliskV6.Bridges.TwistDefects.twist_rung
