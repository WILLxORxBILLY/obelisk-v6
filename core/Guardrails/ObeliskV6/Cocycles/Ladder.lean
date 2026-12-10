import ObeliskV6.Cocycles.Ladder

/-! # Guard entries for `ObeliskV6.Cocycles.Ladder`. See `Guardrails.lean` for the rules. -/

set_option pp.funBinderTypes true
set_option pp.coercions.types true

/-! ## ObeliskV6.Cocycles.Ladder — `ObeliskV6/Cocycles/Ladder.lean` -/

/--
info: def ObeliskV6.Cocycles.Ladder.vb : Bool → Int :=
fun (b : Bool) => if b = true then 1 else 0
-/
#guard_msgs in
#print ObeliskV6.Cocycles.Ladder.vb

/--
info: def ObeliskV6.Cocycles.Ladder.pi5 : Bool → Bool → Bool → Bool → Bool → Int :=
fun (a b c d e : Bool) =>
  ObeliskV6.Cocycles.Ladder.vb a * ObeliskV6.Cocycles.Ladder.vb b * ObeliskV6.Cocycles.Ladder.vb c *
      ObeliskV6.Cocycles.Ladder.vb d *
    ObeliskV6.Cocycles.Ladder.vb e
-/
#guard_msgs in
#print ObeliskV6.Cocycles.Ladder.pi5

/--
info: def ObeliskV6.Cocycles.Ladder.d5 : (Bool → Bool → Bool → Bool → Bool → Int) →
  Bool → Bool → Bool → Bool → Bool → Bool → Int :=
fun (f : Bool → Bool → Bool → Bool → Bool → Int) (g1 g2 g3 g4 g5 g6 : Bool) =>
  f g2 g3 g4 g5 g6 - f (g1 ^^ g2) g3 g4 g5 g6 + f g1 (g2 ^^ g3) g4 g5 g6 - f g1 g2 (g3 ^^ g4) g5 g6 +
        f g1 g2 g3 (g4 ^^ g5) g6 -
      f g1 g2 g3 g4 (g5 ^^ g6) +
    f g1 g2 g3 g4 g5
-/
#guard_msgs in
#print ObeliskV6.Cocycles.Ladder.d5

/--
info: def ObeliskV6.Cocycles.Ladder.bools : List Bool :=
[false, true]
-/
#guard_msgs in
#print ObeliskV6.Cocycles.Ladder.bools

/--
info: 'ObeliskV6.Cocycles.Ladder.pi5_cocycle' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Cocycles.Ladder.pi5_cocycle

/--
info: ObeliskV6.Cocycles.Ladder.pi5_cocycle :
  (ObeliskV6.Cocycles.Ladder.bools.all fun (g1 : Bool) =>
      ObeliskV6.Cocycles.Ladder.bools.all fun (g2 : Bool) =>
        ObeliskV6.Cocycles.Ladder.bools.all fun (g3 : Bool) =>
          ObeliskV6.Cocycles.Ladder.bools.all fun (g4 : Bool) =>
            ObeliskV6.Cocycles.Ladder.bools.all fun (g5 : Bool) =>
              ObeliskV6.Cocycles.Ladder.bools.all fun (g6 : Bool) =>
                ObeliskV6.Cocycles.Ladder.d5 ObeliskV6.Cocycles.Ladder.pi5 g1 g2 g3 g4 g5 g6 % 2 == 0) =
    true
-/
#guard_msgs in
#check ObeliskV6.Cocycles.Ladder.pi5_cocycle

/--
info: def ObeliskV6.Cocycles.Ladder.cob5Q : (Bool → Bool → Bool → Bool → Rat) → Bool → Bool → Bool → Bool → Bool → Rat :=
fun (β : Bool → Bool → Bool → Bool → Rat) (g1 g2 g3 g4 g5 : Bool) =>
  β g2 g3 g4 g5 - β (g1 ^^ g2) g3 g4 g5 + β g1 (g2 ^^ g3) g4 g5 - β g1 g2 (g3 ^^ g4) g5 + β g1 g2 g3 (g4 ^^ g5) -
    β g1 g2 g3 g4
-/
#guard_msgs in
#print ObeliskV6.Cocycles.Ladder.cob5Q

/--
info: def ObeliskV6.Cocycles.Ladder.I5 : (Bool → Bool → Bool → Bool → Bool → Rat) → Rat :=
fun (f : Bool → Bool → Bool → Bool → Bool → Rat) =>
  f true false true false true + f true false true true true + f true true true false true + f true true true true true
-/
#guard_msgs in
#print ObeliskV6.Cocycles.Ladder.I5

/--
info: 'ObeliskV6.Cocycles.Ladder.I5_kills_coboundary' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Cocycles.Ladder.I5_kills_coboundary

/--
info: ObeliskV6.Cocycles.Ladder.I5_kills_coboundary (β : Bool → Bool → Bool → Bool → Rat) :
  ObeliskV6.Cocycles.Ladder.I5 (ObeliskV6.Cocycles.Ladder.cob5Q β) = 0
-/
#guard_msgs in
#check ObeliskV6.Cocycles.Ladder.I5_kills_coboundary

/--
info: 'ObeliskV6.Cocycles.Ladder.pi5_not_coboundary_Q' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Cocycles.Ladder.pi5_not_coboundary_Q

/--
info: ObeliskV6.Cocycles.Ladder.pi5_not_coboundary_Q :
  ¬∃ (β : Bool → Bool → Bool → Bool → Rat),
      ∀ (g1 g2 g3 g4 g5 : Bool),
        ∃ (m : Int),
          (↑(ObeliskV6.Cocycles.Ladder.pi5 g1 g2 g3 g4 g5) : Rat) / 2 -
              ObeliskV6.Cocycles.Ladder.cob5Q β g1 g2 g3 g4 g5 =
            (↑m : Rat)
-/
#guard_msgs in
#check ObeliskV6.Cocycles.Ladder.pi5_not_coboundary_Q
