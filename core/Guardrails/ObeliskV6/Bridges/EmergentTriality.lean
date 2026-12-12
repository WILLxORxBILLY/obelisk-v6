import ObeliskV6.Bridges.EmergentTriality

/-! # Guard entries for `ObeliskV6.Bridges.EmergentTriality`. See `Guardrails.lean` for the rules. -/

set_option pp.funBinderTypes true
set_option pp.coercions.types true

/-! ## ObeliskV6.Bridges.EmergentTriality — `core/ObeliskV6/Bridges/EmergentTriality.lean` -/

/--
info: 'ObeliskV6.Bridges.EmergentTriality.cup_cocycle' does not depend on any axioms
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.EmergentTriality.cup_cocycle

/--
info: ObeliskV6.Bridges.EmergentTriality.cup_cocycle {α : Type} (addA : α → α → α) (b : α → α → Bool)
  (hbL : ∀ (x y z : α), b (addA x y) z = (b x z ^^ b y z)) (hbR : ∀ (x y z : α), b x (addA y z) = (b x y ^^ b x z))
  (a₁ b₁ c₁ d₁ : Bool) (a₂ b₂ c₂ d₂ : α) :
  have f := fun (x y z : Bool × α) => x.fst && b y.snd z.snd;
  have addP := fun (x y : Bool × α) => (x.fst ^^ y.fst, addA x.snd y.snd);
  (f (b₁, b₂) (c₁, c₂) (d₁, d₂) ^^ f (addP (a₁, a₂) (b₁, b₂)) (c₁, c₂) (d₁, d₂) ^^
          f (a₁, a₂) (addP (b₁, b₂) (c₁, c₂)) (d₁, d₂) ^^
        f (a₁, a₂) (b₁, b₂) (addP (c₁, c₂) (d₁, d₂)) ^^
      f (a₁, a₂) (b₁, b₂) (c₁, c₂)) =
    false
-/
#guard_msgs in
#check ObeliskV6.Bridges.EmergentTriality.cup_cocycle

/--
info: @[reducible] def ObeliskV6.Bridges.EmergentTriality.G1 : Type :=
Bool × ObeliskV6.Cocycles.Z2xZ2.G
-/
#guard_msgs in
#print ObeliskV6.Bridges.EmergentTriality.G1

/--
info: def ObeliskV6.Bridges.EmergentTriality.add1 : ObeliskV6.Bridges.EmergentTriality.G1 →
  ObeliskV6.Bridges.EmergentTriality.G1 → ObeliskV6.Bridges.EmergentTriality.G1 :=
fun (a b : ObeliskV6.Bridges.EmergentTriality.G1) => (a.fst ^^ b.fst, ObeliskV6.Cocycles.Z2xZ2.add a.snd b.snd)
-/
#guard_msgs in
#print ObeliskV6.Bridges.EmergentTriality.add1

/--
info: def ObeliskV6.Bridges.EmergentTriality.omegaCellB : ObeliskV6.Cocycles.Z2xZ2.G → ObeliskV6.Cocycles.Z2xZ2.G → Bool :=
fun (a b : ObeliskV6.Cocycles.Z2xZ2.G) => a.fst && b.snd
-/
#guard_msgs in
#print ObeliskV6.Bridges.EmergentTriality.omegaCellB

/--
info: 'ObeliskV6.Bridges.EmergentTriality.omegaCellB_eq_signedWords' does not depend on any axioms
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.EmergentTriality.omegaCellB_eq_signedWords

/--
info: ObeliskV6.Bridges.EmergentTriality.omegaCellB_eq_signedWords (a b : ObeliskV6.Cocycles.Z2xZ2.G) :
  (if ObeliskV6.Bridges.EmergentTriality.omegaCellB a b = true then 1 else 0) = ObeliskV6.Bridges.SignedWords.omega a b
-/
#guard_msgs in
#check ObeliskV6.Bridges.EmergentTriality.omegaCellB_eq_signedWords

/--
info: 'ObeliskV6.Bridges.EmergentTriality.omegaCellB_add_left' does not depend on any axioms
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.EmergentTriality.omegaCellB_add_left

/--
info: ObeliskV6.Bridges.EmergentTriality.omegaCellB_add_left (x y z : ObeliskV6.Cocycles.Z2xZ2.G) :
  ObeliskV6.Bridges.EmergentTriality.omegaCellB (ObeliskV6.Cocycles.Z2xZ2.add x y) z =
    (ObeliskV6.Bridges.EmergentTriality.omegaCellB x z ^^ ObeliskV6.Bridges.EmergentTriality.omegaCellB y z)
-/
#guard_msgs in
#check ObeliskV6.Bridges.EmergentTriality.omegaCellB_add_left

/--
info: 'ObeliskV6.Bridges.EmergentTriality.omegaCellB_add_right' does not depend on any axioms
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.EmergentTriality.omegaCellB_add_right

/--
info: ObeliskV6.Bridges.EmergentTriality.omegaCellB_add_right (x y z : ObeliskV6.Cocycles.Z2xZ2.G) :
  ObeliskV6.Bridges.EmergentTriality.omegaCellB x (ObeliskV6.Cocycles.Z2xZ2.add y z) =
    (ObeliskV6.Bridges.EmergentTriality.omegaCellB x y ^^ ObeliskV6.Bridges.EmergentTriality.omegaCellB x z)
-/
#guard_msgs in
#check ObeliskV6.Bridges.EmergentTriality.omegaCellB_add_right

/--
info: def ObeliskV6.Bridges.EmergentTriality.omega1 : ObeliskV6.Bridges.EmergentTriality.G1 →
  ObeliskV6.Bridges.EmergentTriality.G1 → ObeliskV6.Bridges.EmergentTriality.G1 → Bool :=
fun (a b c : ObeliskV6.Bridges.EmergentTriality.G1) =>
  a.fst && ObeliskV6.Bridges.EmergentTriality.omegaCellB b.snd c.snd
-/
#guard_msgs in
#print ObeliskV6.Bridges.EmergentTriality.omega1

/--
info: def ObeliskV6.Bridges.EmergentTriality.d4B1 : (ObeliskV6.Bridges.EmergentTriality.G1 →
    ObeliskV6.Bridges.EmergentTriality.G1 → ObeliskV6.Bridges.EmergentTriality.G1 → Bool) →
  ObeliskV6.Bridges.EmergentTriality.G1 →
    ObeliskV6.Bridges.EmergentTriality.G1 →
      ObeliskV6.Bridges.EmergentTriality.G1 → ObeliskV6.Bridges.EmergentTriality.G1 → Bool :=
fun
    (f :
      ObeliskV6.Bridges.EmergentTriality.G1 →
        ObeliskV6.Bridges.EmergentTriality.G1 → ObeliskV6.Bridges.EmergentTriality.G1 → Bool)
    (a b c d : ObeliskV6.Bridges.EmergentTriality.G1) =>
  f b c d ^^ f (ObeliskV6.Bridges.EmergentTriality.add1 a b) c d ^^
        f a (ObeliskV6.Bridges.EmergentTriality.add1 b c) d ^^
      f a b (ObeliskV6.Bridges.EmergentTriality.add1 c d) ^^
    f a b c
-/
#guard_msgs in
#print ObeliskV6.Bridges.EmergentTriality.d4B1

/--
info: 'ObeliskV6.Bridges.EmergentTriality.omega1_cocycle' does not depend on any axioms
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.EmergentTriality.omega1_cocycle

/--
info: ObeliskV6.Bridges.EmergentTriality.omega1_cocycle (a b c d : ObeliskV6.Bridges.EmergentTriality.G1) :
  ObeliskV6.Bridges.EmergentTriality.d4B1 ObeliskV6.Bridges.EmergentTriality.omega1 a b c d = false
-/
#guard_msgs in
#check ObeliskV6.Bridges.EmergentTriality.omega1_cocycle

/--
info: def ObeliskV6.Bridges.EmergentTriality.alpha1 : ObeliskV6.Bridges.EmergentTriality.G1 →
  ObeliskV6.Bridges.EmergentTriality.G1 → ObeliskV6.Bridges.EmergentTriality.G1 → Bool :=
fun (g x y : ObeliskV6.Bridges.EmergentTriality.G1) =>
  ObeliskV6.Bridges.EmergentTriality.omega1 g x y ^^ ObeliskV6.Bridges.EmergentTriality.omega1 x y g ^^
    ObeliskV6.Bridges.EmergentTriality.omega1 x g y
-/
#guard_msgs in
#print ObeliskV6.Bridges.EmergentTriality.alpha1

/--
info: def ObeliskV6.Bridges.EmergentTriality.gamma1 : ObeliskV6.Bridges.EmergentTriality.G1 →
  ObeliskV6.Bridges.EmergentTriality.G1 → ObeliskV6.Bridges.EmergentTriality.G1 → Bool :=
fun (g h x : ObeliskV6.Bridges.EmergentTriality.G1) =>
  ObeliskV6.Bridges.EmergentTriality.omega1 g h x ^^ ObeliskV6.Bridges.EmergentTriality.omega1 x g h ^^
    ObeliskV6.Bridges.EmergentTriality.omega1 g x h
-/
#guard_msgs in
#print ObeliskV6.Bridges.EmergentTriality.gamma1

/--
info: def ObeliskV6.Bridges.EmergentTriality.comm1 : ObeliskV6.Bridges.EmergentTriality.G1 →
  ObeliskV6.Bridges.EmergentTriality.G1 → ObeliskV6.Bridges.EmergentTriality.G1 → Bool :=
fun (g x y : ObeliskV6.Bridges.EmergentTriality.G1) =>
  ObeliskV6.Bridges.EmergentTriality.alpha1 g x y ^^ ObeliskV6.Bridges.EmergentTriality.alpha1 g y x
-/
#guard_msgs in
#print ObeliskV6.Bridges.EmergentTriality.comm1

/--
info: def ObeliskV6.Bridges.EmergentTriality.sQuad1 : ObeliskV6.Bridges.EmergentTriality.G1 →
  ObeliskV6.Bridges.EmergentTriality.G1 → Bool :=
fun (g x : ObeliskV6.Bridges.EmergentTriality.G1) =>
  ObeliskV6.Bridges.EmergentTriality.gamma1 g g x ^^ ObeliskV6.Bridges.EmergentTriality.alpha1 g x x
-/
#guard_msgs in
#print ObeliskV6.Bridges.EmergentTriality.sQuad1

/--
info: def ObeliskV6.Bridges.EmergentTriality.nappe1 : ObeliskV6.Bridges.EmergentTriality.G1 :=
(true, ObeliskV6.Cocycles.Z2xZ2.zero)
-/
#guard_msgs in
#print ObeliskV6.Bridges.EmergentTriality.nappe1

/--
info: 'ObeliskV6.Bridges.EmergentTriality.alpha1_nappe_eq_cell' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.EmergentTriality.alpha1_nappe_eq_cell

/--
info: ObeliskV6.Bridges.EmergentTriality.alpha1_nappe_eq_cell (x y : ObeliskV6.Cocycles.Z2xZ2.G) :
  ObeliskV6.Bridges.EmergentTriality.alpha1 ObeliskV6.Bridges.EmergentTriality.nappe1 (false, x) (false, y) =
    ObeliskV6.Bridges.EmergentTriality.omegaCellB x y
-/
#guard_msgs in
#check ObeliskV6.Bridges.EmergentTriality.alpha1_nappe_eq_cell

/--
info: 'ObeliskV6.Bridges.EmergentTriality.comm1_nappe_eq_chiB' does not depend on any axioms
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.EmergentTriality.comm1_nappe_eq_chiB

/--
info: ObeliskV6.Bridges.EmergentTriality.comm1_nappe_eq_chiB (x y : ObeliskV6.Cocycles.Z2xZ2.G) :
  ObeliskV6.Bridges.EmergentTriality.comm1 ObeliskV6.Bridges.EmergentTriality.nappe1 (false, x) (false, y) =
    ObeliskV6.Bridges.RefinementTable.chiB x y
-/
#guard_msgs in
#check ObeliskV6.Bridges.EmergentTriality.comm1_nappe_eq_chiB

/--
info: 'ObeliskV6.Bridges.EmergentTriality.sQuad1_nappe_eq_words_refinement' does not depend on any axioms
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.EmergentTriality.sQuad1_nappe_eq_words_refinement

/--
info: ObeliskV6.Bridges.EmergentTriality.sQuad1_nappe_eq_words_refinement (x : ObeliskV6.Cocycles.Z2xZ2.G) :
  ObeliskV6.Bridges.EmergentTriality.sQuad1 ObeliskV6.Bridges.EmergentTriality.nappe1 (false, x) =
    ObeliskV6.Bridges.RefinementTable.refine (false, false) x
-/
#guard_msgs in
#check ObeliskV6.Bridges.EmergentTriality.sQuad1_nappe_eq_words_refinement

/--
info: 'ObeliskV6.Bridges.EmergentTriality.sQuad1_nappe_isRefinement' does not depend on any axioms
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.EmergentTriality.sQuad1_nappe_isRefinement

/--
info: ObeliskV6.Bridges.EmergentTriality.sQuad1_nappe_isRefinement :
  (ObeliskV6.Bridges.RefinementTable.isRefinement fun (x : ObeliskV6.Cocycles.Z2xZ2.G) =>
      ObeliskV6.Bridges.EmergentTriality.sQuad1 ObeliskV6.Bridges.EmergentTriality.nappe1 (false, x)) =
    true
-/
#guard_msgs in
#check ObeliskV6.Bridges.EmergentTriality.sQuad1_nappe_isRefinement

/--
info: 'ObeliskV6.Bridges.EmergentTriality.magic_square_parity_frustration' does not depend on any axioms
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.EmergentTriality.magic_square_parity_frustration

/--
info: ObeliskV6.Bridges.EmergentTriality.magic_square_parity_frustration :
  (ObeliskV6.Bridges.EmergentTriality.sQuad1 ObeliskV6.Bridges.EmergentTriality.nappe1
            (false, ObeliskV6.Bridges.RefinementTable.gX) ^^
          ObeliskV6.Bridges.EmergentTriality.sQuad1 ObeliskV6.Bridges.EmergentTriality.nappe1
            (false, ObeliskV6.Bridges.RefinementTable.gZ) ^^
        ObeliskV6.Bridges.EmergentTriality.sQuad1 ObeliskV6.Bridges.EmergentTriality.nappe1
          (false, ObeliskV6.Bridges.RefinementTable.gXZ)) =
      true ∧
    ObeliskV6.Bridges.EmergentTriality.comm1 ObeliskV6.Bridges.EmergentTriality.nappe1
          (false, ObeliskV6.Bridges.RefinementTable.gX) (false, ObeliskV6.Bridges.RefinementTable.gZ) =
        true ∧
      ObeliskV6.Bridges.EmergentTriality.sQuad1 ObeliskV6.Bridges.EmergentTriality.nappe1
            (false, ObeliskV6.Bridges.RefinementTable.gX) =
          false ∧
        ObeliskV6.Bridges.EmergentTriality.sQuad1 ObeliskV6.Bridges.EmergentTriality.nappe1
              (false, ObeliskV6.Bridges.RefinementTable.gZ) =
            false ∧
          ObeliskV6.Bridges.EmergentTriality.sQuad1 ObeliskV6.Bridges.EmergentTriality.nappe1
              (false, ObeliskV6.Bridges.RefinementTable.gXZ) =
            true
-/
#guard_msgs in
#check ObeliskV6.Bridges.EmergentTriality.magic_square_parity_frustration

/--
info: 'ObeliskV6.Bridges.EmergentTriality.magic_square_classical_gap_witness' does not depend on any axioms
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.EmergentTriality.magic_square_classical_gap_witness

/--
info: ObeliskV6.Bridges.EmergentTriality.magic_square_classical_gap_witness :
  (ObeliskV6.Bridges.EmergentTriality.sQuad1 ObeliskV6.Bridges.EmergentTriality.nappe1
            (false, ObeliskV6.Bridges.RefinementTable.gX) ^^
          ObeliskV6.Bridges.EmergentTriality.sQuad1 ObeliskV6.Bridges.EmergentTriality.nappe1
            (false, ObeliskV6.Bridges.RefinementTable.gZ) ^^
        ObeliskV6.Bridges.EmergentTriality.sQuad1 ObeliskV6.Bridges.EmergentTriality.nappe1
          (false, ObeliskV6.Bridges.RefinementTable.gXZ)) =
      true ∧
    ObeliskV6.Bridges.Games.MagicSquare.winsCount 0 0 = 8
-/
#guard_msgs in
#check ObeliskV6.Bridges.EmergentTriality.magic_square_classical_gap_witness

/--
info: @[reducible] def ObeliskV6.Bridges.EmergentTriality.W2 : Type :=
ObeliskV6.Cocycles.Z2xZ2.G × ObeliskV6.Cocycles.Z2xZ2.G
-/
#guard_msgs in
#print ObeliskV6.Bridges.EmergentTriality.W2

/--
info: @[reducible] def ObeliskV6.Bridges.EmergentTriality.G2 : Type :=
(Bool × Bool) × ObeliskV6.Bridges.EmergentTriality.W2
-/
#guard_msgs in
#print ObeliskV6.Bridges.EmergentTriality.G2

/--
info: def ObeliskV6.Bridges.EmergentTriality.addW2 : ObeliskV6.Bridges.EmergentTriality.W2 →
  ObeliskV6.Bridges.EmergentTriality.W2 → ObeliskV6.Bridges.EmergentTriality.W2 :=
fun (u v : ObeliskV6.Bridges.EmergentTriality.W2) =>
  (ObeliskV6.Cocycles.Z2xZ2.add u.fst v.fst, ObeliskV6.Cocycles.Z2xZ2.add u.snd v.snd)
-/
#guard_msgs in
#print ObeliskV6.Bridges.EmergentTriality.addW2

/--
info: def ObeliskV6.Bridges.EmergentTriality.zeroW2 : ObeliskV6.Bridges.EmergentTriality.W2 :=
(ObeliskV6.Cocycles.Z2xZ2.zero, ObeliskV6.Cocycles.Z2xZ2.zero)
-/
#guard_msgs in
#print ObeliskV6.Bridges.EmergentTriality.zeroW2

/--
info: def ObeliskV6.Bridges.EmergentTriality.J2 : ObeliskV6.Bridges.EmergentTriality.W2 →
  ObeliskV6.Bridges.EmergentTriality.W2 :=
fun (w : ObeliskV6.Bridges.EmergentTriality.W2) =>
  (ObeliskV6.Bridges.DistinctionGroup.dIs w.snd,
    ObeliskV6.Cocycles.Z2xZ2.add (ObeliskV6.Bridges.DistinctionGroup.dIs w.fst) w.snd)
-/
#guard_msgs in
#print ObeliskV6.Bridges.EmergentTriality.J2

/--
info: 'ObeliskV6.Bridges.EmergentTriality.dIs_add' does not depend on any axioms
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.EmergentTriality.dIs_add

/--
info: ObeliskV6.Bridges.EmergentTriality.dIs_add (x y : ObeliskV6.Cocycles.Z2xZ2.G) :
  ObeliskV6.Bridges.DistinctionGroup.dIs (ObeliskV6.Cocycles.Z2xZ2.add x y) =
    ObeliskV6.Cocycles.Z2xZ2.add (ObeliskV6.Bridges.DistinctionGroup.dIs x) (ObeliskV6.Bridges.DistinctionGroup.dIs y)
-/
#guard_msgs in
#check ObeliskV6.Bridges.EmergentTriality.dIs_add

/--
info: 'ObeliskV6.Bridges.EmergentTriality.dIs_twice' does not depend on any axioms
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.EmergentTriality.dIs_twice

/--
info: ObeliskV6.Bridges.EmergentTriality.dIs_twice (x : ObeliskV6.Cocycles.Z2xZ2.G) :
  ObeliskV6.Bridges.DistinctionGroup.dIs (ObeliskV6.Bridges.DistinctionGroup.dIs x) = x
-/
#guard_msgs in
#check ObeliskV6.Bridges.EmergentTriality.dIs_twice

/--
info: 'ObeliskV6.Bridges.EmergentTriality.add_self_G' does not depend on any axioms
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.EmergentTriality.add_self_G

/--
info: ObeliskV6.Bridges.EmergentTriality.add_self_G (x : ObeliskV6.Cocycles.Z2xZ2.G) :
  ObeliskV6.Cocycles.Z2xZ2.add x x = ObeliskV6.Cocycles.Z2xZ2.zero
-/
#guard_msgs in
#check ObeliskV6.Bridges.EmergentTriality.add_self_G

/--
info: 'ObeliskV6.Bridges.EmergentTriality.add_assoc_G' does not depend on any axioms
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.EmergentTriality.add_assoc_G

/--
info: ObeliskV6.Bridges.EmergentTriality.add_assoc_G (x y z : ObeliskV6.Cocycles.Z2xZ2.G) :
  ObeliskV6.Cocycles.Z2xZ2.add (ObeliskV6.Cocycles.Z2xZ2.add x y) z =
    ObeliskV6.Cocycles.Z2xZ2.add x (ObeliskV6.Cocycles.Z2xZ2.add y z)
-/
#guard_msgs in
#check ObeliskV6.Bridges.EmergentTriality.add_assoc_G

/--
info: 'ObeliskV6.Bridges.EmergentTriality.add_zero_G' does not depend on any axioms
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.EmergentTriality.add_zero_G

/--
info: ObeliskV6.Bridges.EmergentTriality.add_zero_G (x : ObeliskV6.Cocycles.Z2xZ2.G) :
  ObeliskV6.Cocycles.Z2xZ2.add x ObeliskV6.Cocycles.Z2xZ2.zero = x
-/
#guard_msgs in
#check ObeliskV6.Bridges.EmergentTriality.add_zero_G

/--
info: 'ObeliskV6.Bridges.EmergentTriality.J2_linear' does not depend on any axioms
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.EmergentTriality.J2_linear

/--
info: ObeliskV6.Bridges.EmergentTriality.J2_linear (u v : ObeliskV6.Bridges.EmergentTriality.W2) :
  ObeliskV6.Bridges.EmergentTriality.J2 (ObeliskV6.Bridges.EmergentTriality.addW2 u v) =
    ObeliskV6.Bridges.EmergentTriality.addW2 (ObeliskV6.Bridges.EmergentTriality.J2 u)
      (ObeliskV6.Bridges.EmergentTriality.J2 v)
-/
#guard_msgs in
#check ObeliskV6.Bridges.EmergentTriality.J2_linear

/--
info: 'ObeliskV6.Bridges.EmergentTriality.J2_triality' does not depend on any axioms
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.EmergentTriality.J2_triality

/--
info: ObeliskV6.Bridges.EmergentTriality.J2_triality (w : ObeliskV6.Bridges.EmergentTriality.W2) :
  ObeliskV6.Bridges.EmergentTriality.addW2
      (ObeliskV6.Bridges.EmergentTriality.addW2
        (ObeliskV6.Bridges.EmergentTriality.J2 (ObeliskV6.Bridges.EmergentTriality.J2 w))
        (ObeliskV6.Bridges.EmergentTriality.J2 w))
      w =
    ObeliskV6.Bridges.EmergentTriality.zeroW2
-/
#guard_msgs in
#check ObeliskV6.Bridges.EmergentTriality.J2_triality

/--
info: 'ObeliskV6.Bridges.EmergentTriality.J2_cube' does not depend on any axioms
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.EmergentTriality.J2_cube

/--
info: ObeliskV6.Bridges.EmergentTriality.J2_cube (w : ObeliskV6.Bridges.EmergentTriality.W2) :
  ObeliskV6.Bridges.EmergentTriality.J2
      (ObeliskV6.Bridges.EmergentTriality.J2 (ObeliskV6.Bridges.EmergentTriality.J2 w)) =
    w
-/
#guard_msgs in
#check ObeliskV6.Bridges.EmergentTriality.J2_cube

/--
info: def ObeliskV6.Bridges.EmergentTriality.P2 : ObeliskV6.Bridges.EmergentTriality.W2 →
  ObeliskV6.Bridges.EmergentTriality.W2 → Bool :=
fun (u v : ObeliskV6.Bridges.EmergentTriality.W2) =>
  ObeliskV6.Bridges.RefinementTable.chiB u.fst v.fst ^^ ObeliskV6.Bridges.RefinementTable.chiB u.snd v.snd
-/
#guard_msgs in
#print ObeliskV6.Bridges.EmergentTriality.P2

/--
info: def ObeliskV6.Bridges.EmergentTriality.Q2 : ObeliskV6.Bridges.EmergentTriality.W2 →
  ObeliskV6.Bridges.EmergentTriality.W2 → Bool :=
fun (u v : ObeliskV6.Bridges.EmergentTriality.W2) =>
  ObeliskV6.Bridges.EmergentTriality.P2 (ObeliskV6.Bridges.EmergentTriality.J2 u) v
-/
#guard_msgs in
#print ObeliskV6.Bridges.EmergentTriality.Q2

/--
info: def ObeliskV6.Bridges.EmergentTriality.R2 : ObeliskV6.Bridges.EmergentTriality.W2 →
  ObeliskV6.Bridges.EmergentTriality.W2 → Bool :=
fun (u v : ObeliskV6.Bridges.EmergentTriality.W2) =>
  ObeliskV6.Bridges.EmergentTriality.P2 u v ^^ ObeliskV6.Bridges.EmergentTriality.Q2 u v
-/
#guard_msgs in
#print ObeliskV6.Bridges.EmergentTriality.R2

/--
info: 'ObeliskV6.Bridges.EmergentTriality.P2_eq_manyCells_symp' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.EmergentTriality.P2_eq_manyCells_symp

/--
info: ObeliskV6.Bridges.EmergentTriality.P2_eq_manyCells_symp (u v : ObeliskV6.Bridges.EmergentTriality.W2) :
  ObeliskV6.Bridges.EmergentTriality.P2 u v =
    ObeliskV6.Bridges.ManyCells.symp [u.fst.fst, u.snd.fst] [u.fst.snd, u.snd.snd] [v.fst.fst, v.snd.fst]
      [v.fst.snd, v.snd.snd]
-/
#guard_msgs in
#check ObeliskV6.Bridges.EmergentTriality.P2_eq_manyCells_symp

/--
info: 'ObeliskV6.Bridges.EmergentTriality.J2_selfAdjoint' does not depend on any axioms
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.EmergentTriality.J2_selfAdjoint

/--
info: ObeliskV6.Bridges.EmergentTriality.J2_selfAdjoint (u v : ObeliskV6.Bridges.EmergentTriality.W2) :
  ObeliskV6.Bridges.EmergentTriality.P2 (ObeliskV6.Bridges.EmergentTriality.J2 u) v =
    ObeliskV6.Bridges.EmergentTriality.P2 u (ObeliskV6.Bridges.EmergentTriality.J2 v)
-/
#guard_msgs in
#check ObeliskV6.Bridges.EmergentTriality.J2_selfAdjoint

/--
info: 'ObeliskV6.Bridges.EmergentTriality.P2_nondegenerate' does not depend on any axioms
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.EmergentTriality.P2_nondegenerate

/--
info: ObeliskV6.Bridges.EmergentTriality.P2_nondegenerate (u : ObeliskV6.Bridges.EmergentTriality.W2)
  (hu : u ≠ ObeliskV6.Bridges.EmergentTriality.zeroW2) :
  ∃ (v : ObeliskV6.Bridges.EmergentTriality.W2), ObeliskV6.Bridges.EmergentTriality.P2 u v = true
-/
#guard_msgs in
#check ObeliskV6.Bridges.EmergentTriality.P2_nondegenerate

/--
info: 'ObeliskV6.Bridges.EmergentTriality.Q2_nondegenerate' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.EmergentTriality.Q2_nondegenerate

/--
info: ObeliskV6.Bridges.EmergentTriality.Q2_nondegenerate (u : ObeliskV6.Bridges.EmergentTriality.W2)
  (hu : u ≠ ObeliskV6.Bridges.EmergentTriality.zeroW2) :
  ∃ (v : ObeliskV6.Bridges.EmergentTriality.W2), ObeliskV6.Bridges.EmergentTriality.Q2 u v = true
-/
#guard_msgs in
#check ObeliskV6.Bridges.EmergentTriality.Q2_nondegenerate

/--
info: 'ObeliskV6.Bridges.EmergentTriality.R2_nondegenerate' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.EmergentTriality.R2_nondegenerate

/--
info: ObeliskV6.Bridges.EmergentTriality.R2_nondegenerate (u : ObeliskV6.Bridges.EmergentTriality.W2)
  (hu : u ≠ ObeliskV6.Bridges.EmergentTriality.zeroW2) :
  ∃ (v : ObeliskV6.Bridges.EmergentTriality.W2), ObeliskV6.Bridges.EmergentTriality.R2 u v = true
-/
#guard_msgs in
#check ObeliskV6.Bridges.EmergentTriality.R2_nondegenerate

/--
info: def ObeliskV6.Bridges.EmergentTriality.e1W2 : ObeliskV6.Bridges.EmergentTriality.W2 :=
((true, false), false, false)
-/
#guard_msgs in
#print ObeliskV6.Bridges.EmergentTriality.e1W2

/--
info: def ObeliskV6.Bridges.EmergentTriality.f1W2 : ObeliskV6.Bridges.EmergentTriality.W2 :=
((false, true), false, false)
-/
#guard_msgs in
#print ObeliskV6.Bridges.EmergentTriality.f1W2

/--
info: def ObeliskV6.Bridges.EmergentTriality.lagE : List ObeliskV6.Bridges.EmergentTriality.W2 :=
[ObeliskV6.Bridges.EmergentTriality.zeroW2, ObeliskV6.Bridges.EmergentTriality.e1W2,
  ObeliskV6.Bridges.EmergentTriality.J2 ObeliskV6.Bridges.EmergentTriality.e1W2,
  ObeliskV6.Bridges.EmergentTriality.addW2 ObeliskV6.Bridges.EmergentTriality.e1W2
    (ObeliskV6.Bridges.EmergentTriality.J2 ObeliskV6.Bridges.EmergentTriality.e1W2)]
-/
#guard_msgs in
#print ObeliskV6.Bridges.EmergentTriality.lagE

/--
info: def ObeliskV6.Bridges.EmergentTriality.lagF : List ObeliskV6.Bridges.EmergentTriality.W2 :=
[ObeliskV6.Bridges.EmergentTriality.zeroW2, ObeliskV6.Bridges.EmergentTriality.f1W2,
  ObeliskV6.Bridges.EmergentTriality.J2 ObeliskV6.Bridges.EmergentTriality.f1W2,
  ObeliskV6.Bridges.EmergentTriality.addW2 ObeliskV6.Bridges.EmergentTriality.f1W2
    (ObeliskV6.Bridges.EmergentTriality.J2 ObeliskV6.Bridges.EmergentTriality.f1W2)]
-/
#guard_msgs in
#print ObeliskV6.Bridges.EmergentTriality.lagF

/--
info: 'ObeliskV6.Bridges.EmergentTriality.lagE_isotropic_all_three' does not depend on any axioms
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.EmergentTriality.lagE_isotropic_all_three

/--
info: ObeliskV6.Bridges.EmergentTriality.lagE_isotropic_all_three :
  (ObeliskV6.Bridges.EmergentTriality.lagE.all fun (u : ObeliskV6.Bridges.EmergentTriality.W2) =>
      ObeliskV6.Bridges.EmergentTriality.lagE.all fun (v : ObeliskV6.Bridges.EmergentTriality.W2) =>
        !ObeliskV6.Bridges.EmergentTriality.P2 u v && !ObeliskV6.Bridges.EmergentTriality.Q2 u v &&
          !ObeliskV6.Bridges.EmergentTriality.R2 u v) =
    true
-/
#guard_msgs in
#check ObeliskV6.Bridges.EmergentTriality.lagE_isotropic_all_three

/--
info: 'ObeliskV6.Bridges.EmergentTriality.lagF_isotropic_all_three' does not depend on any axioms
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.EmergentTriality.lagF_isotropic_all_three

/--
info: ObeliskV6.Bridges.EmergentTriality.lagF_isotropic_all_three :
  (ObeliskV6.Bridges.EmergentTriality.lagF.all fun (u : ObeliskV6.Bridges.EmergentTriality.W2) =>
      ObeliskV6.Bridges.EmergentTriality.lagF.all fun (v : ObeliskV6.Bridges.EmergentTriality.W2) =>
        !ObeliskV6.Bridges.EmergentTriality.P2 u v && !ObeliskV6.Bridges.EmergentTriality.Q2 u v &&
          !ObeliskV6.Bridges.EmergentTriality.R2 u v) =
    true
-/
#guard_msgs in
#check ObeliskV6.Bridges.EmergentTriality.lagF_isotropic_all_three

/--
info: def ObeliskV6.Bridges.EmergentTriality.bP : ObeliskV6.Bridges.EmergentTriality.W2 →
  ObeliskV6.Bridges.EmergentTriality.W2 → Bool :=
fun (u v : ObeliskV6.Bridges.EmergentTriality.W2) => u.fst.fst && v.fst.snd ^^ u.snd.fst && v.snd.snd
-/
#guard_msgs in
#print ObeliskV6.Bridges.EmergentTriality.bP

/--
info: def ObeliskV6.Bridges.EmergentTriality.bQ : ObeliskV6.Bridges.EmergentTriality.W2 →
  ObeliskV6.Bridges.EmergentTriality.W2 → Bool :=
fun (u v : ObeliskV6.Bridges.EmergentTriality.W2) =>
  u.fst.fst && v.snd.fst ^^ u.fst.snd && v.snd.snd ^^ u.snd.fst && v.snd.snd
-/
#guard_msgs in
#print ObeliskV6.Bridges.EmergentTriality.bQ

/--
info: 'ObeliskV6.Bridges.EmergentTriality.bP_eq_manyCells_wordSign' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.EmergentTriality.bP_eq_manyCells_wordSign

/--
info: ObeliskV6.Bridges.EmergentTriality.bP_eq_manyCells_wordSign (u v : ObeliskV6.Bridges.EmergentTriality.W2) :
  ObeliskV6.Bridges.EmergentTriality.bP u v =
    ObeliskV6.Bridges.ManyCells.wordSign [u.fst.snd, u.snd.snd] [u.fst.fst, u.snd.fst] [v.fst.snd, v.snd.snd]
      [v.fst.fst, v.snd.fst]
-/
#guard_msgs in
#check ObeliskV6.Bridges.EmergentTriality.bP_eq_manyCells_wordSign

/--
info: 'ObeliskV6.Bridges.EmergentTriality.bP_comm_eq_P2' does not depend on any axioms
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.EmergentTriality.bP_comm_eq_P2

/--
info: ObeliskV6.Bridges.EmergentTriality.bP_comm_eq_P2 (u v : ObeliskV6.Bridges.EmergentTriality.W2) :
  (ObeliskV6.Bridges.EmergentTriality.bP u v ^^ ObeliskV6.Bridges.EmergentTriality.bP v u) =
    ObeliskV6.Bridges.EmergentTriality.P2 u v
-/
#guard_msgs in
#check ObeliskV6.Bridges.EmergentTriality.bP_comm_eq_P2

/--
info: 'ObeliskV6.Bridges.EmergentTriality.bQ_comm_eq_Q2' does not depend on any axioms
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.EmergentTriality.bQ_comm_eq_Q2

/--
info: ObeliskV6.Bridges.EmergentTriality.bQ_comm_eq_Q2 (u v : ObeliskV6.Bridges.EmergentTriality.W2) :
  (ObeliskV6.Bridges.EmergentTriality.bQ u v ^^ ObeliskV6.Bridges.EmergentTriality.bQ v u) =
    ObeliskV6.Bridges.EmergentTriality.Q2 u v
-/
#guard_msgs in
#check ObeliskV6.Bridges.EmergentTriality.bQ_comm_eq_Q2

/--
info: 'ObeliskV6.Bridges.EmergentTriality.bP_add_left' does not depend on any axioms
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.EmergentTriality.bP_add_left

/--
info: ObeliskV6.Bridges.EmergentTriality.bP_add_left (x y z : ObeliskV6.Bridges.EmergentTriality.W2) :
  ObeliskV6.Bridges.EmergentTriality.bP (ObeliskV6.Bridges.EmergentTriality.addW2 x y) z =
    (ObeliskV6.Bridges.EmergentTriality.bP x z ^^ ObeliskV6.Bridges.EmergentTriality.bP y z)
-/
#guard_msgs in
#check ObeliskV6.Bridges.EmergentTriality.bP_add_left

/--
info: 'ObeliskV6.Bridges.EmergentTriality.bP_add_right' does not depend on any axioms
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.EmergentTriality.bP_add_right

/--
info: ObeliskV6.Bridges.EmergentTriality.bP_add_right (x y z : ObeliskV6.Bridges.EmergentTriality.W2) :
  ObeliskV6.Bridges.EmergentTriality.bP x (ObeliskV6.Bridges.EmergentTriality.addW2 y z) =
    (ObeliskV6.Bridges.EmergentTriality.bP x y ^^ ObeliskV6.Bridges.EmergentTriality.bP x z)
-/
#guard_msgs in
#check ObeliskV6.Bridges.EmergentTriality.bP_add_right

/--
info: 'ObeliskV6.Bridges.EmergentTriality.bQ_add_left' does not depend on any axioms
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.EmergentTriality.bQ_add_left

/--
info: ObeliskV6.Bridges.EmergentTriality.bQ_add_left (x y z : ObeliskV6.Bridges.EmergentTriality.W2) :
  ObeliskV6.Bridges.EmergentTriality.bQ (ObeliskV6.Bridges.EmergentTriality.addW2 x y) z =
    (ObeliskV6.Bridges.EmergentTriality.bQ x z ^^ ObeliskV6.Bridges.EmergentTriality.bQ y z)
-/
#guard_msgs in
#check ObeliskV6.Bridges.EmergentTriality.bQ_add_left

/--
info: 'ObeliskV6.Bridges.EmergentTriality.bQ_add_right' does not depend on any axioms
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.EmergentTriality.bQ_add_right

/--
info: ObeliskV6.Bridges.EmergentTriality.bQ_add_right (x y z : ObeliskV6.Bridges.EmergentTriality.W2) :
  ObeliskV6.Bridges.EmergentTriality.bQ x (ObeliskV6.Bridges.EmergentTriality.addW2 y z) =
    (ObeliskV6.Bridges.EmergentTriality.bQ x y ^^ ObeliskV6.Bridges.EmergentTriality.bQ x z)
-/
#guard_msgs in
#check ObeliskV6.Bridges.EmergentTriality.bQ_add_right

/--
info: def ObeliskV6.Bridges.EmergentTriality.add2 : ObeliskV6.Bridges.EmergentTriality.G2 →
  ObeliskV6.Bridges.EmergentTriality.G2 → ObeliskV6.Bridges.EmergentTriality.G2 :=
fun (a b : ObeliskV6.Bridges.EmergentTriality.G2) =>
  ((a.fst.fst ^^ b.fst.fst, a.fst.snd ^^ b.fst.snd), ObeliskV6.Bridges.EmergentTriality.addW2 a.snd b.snd)
-/
#guard_msgs in
#print ObeliskV6.Bridges.EmergentTriality.add2

/--
info: def ObeliskV6.Bridges.EmergentTriality.omega2 : ObeliskV6.Bridges.EmergentTriality.G2 →
  ObeliskV6.Bridges.EmergentTriality.G2 → ObeliskV6.Bridges.EmergentTriality.G2 → Bool :=
fun (a b c : ObeliskV6.Bridges.EmergentTriality.G2) =>
  a.fst.fst && ObeliskV6.Bridges.EmergentTriality.bP b.snd c.snd ^^
    a.fst.snd && ObeliskV6.Bridges.EmergentTriality.bQ b.snd c.snd
-/
#guard_msgs in
#print ObeliskV6.Bridges.EmergentTriality.omega2

/--
info: def ObeliskV6.Bridges.EmergentTriality.d4B2 : (ObeliskV6.Bridges.EmergentTriality.G2 →
    ObeliskV6.Bridges.EmergentTriality.G2 → ObeliskV6.Bridges.EmergentTriality.G2 → Bool) →
  ObeliskV6.Bridges.EmergentTriality.G2 →
    ObeliskV6.Bridges.EmergentTriality.G2 →
      ObeliskV6.Bridges.EmergentTriality.G2 → ObeliskV6.Bridges.EmergentTriality.G2 → Bool :=
fun
    (f :
      ObeliskV6.Bridges.EmergentTriality.G2 →
        ObeliskV6.Bridges.EmergentTriality.G2 → ObeliskV6.Bridges.EmergentTriality.G2 → Bool)
    (a b c d : ObeliskV6.Bridges.EmergentTriality.G2) =>
  f b c d ^^ f (ObeliskV6.Bridges.EmergentTriality.add2 a b) c d ^^
        f a (ObeliskV6.Bridges.EmergentTriality.add2 b c) d ^^
      f a b (ObeliskV6.Bridges.EmergentTriality.add2 c d) ^^
    f a b c
-/
#guard_msgs in
#print ObeliskV6.Bridges.EmergentTriality.d4B2

/--
info: 'ObeliskV6.Bridges.EmergentTriality.omega2_cocycle' does not depend on any axioms
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.EmergentTriality.omega2_cocycle

/--
info: ObeliskV6.Bridges.EmergentTriality.omega2_cocycle (a b c d : ObeliskV6.Bridges.EmergentTriality.G2) :
  ObeliskV6.Bridges.EmergentTriality.d4B2 ObeliskV6.Bridges.EmergentTriality.omega2 a b c d = false
-/
#guard_msgs in
#check ObeliskV6.Bridges.EmergentTriality.omega2_cocycle
