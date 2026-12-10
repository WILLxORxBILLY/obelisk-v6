import ObeliskV6.Bridges.LadderBoundaries

/-! # Guard entries for `ObeliskV6.Bridges.LadderBoundaries`. See `Guardrails.lean` for the rules. -/

set_option pp.funBinderTypes true
set_option pp.coercions.types true

/-! ## ObeliskV6.Bridges.LadderBoundaries — `ObeliskV6/Bridges/LadderBoundaries.lean` -/

/--
info: def ObeliskV6.Bridges.LadderBoundaries.gX : ObeliskV6.Cocycles.Z2xZ2.G :=
(false, true)
-/
#guard_msgs in
#print ObeliskV6.Bridges.LadderBoundaries.gX

/--
info: def ObeliskV6.Bridges.LadderBoundaries.gZ : ObeliskV6.Cocycles.Z2xZ2.G :=
(true, false)
-/
#guard_msgs in
#print ObeliskV6.Bridges.LadderBoundaries.gZ

/--
info: def ObeliskV6.Bridges.LadderBoundaries.gXZ : ObeliskV6.Cocycles.Z2xZ2.G :=
(true, true)
-/
#guard_msgs in
#print ObeliskV6.Bridges.LadderBoundaries.gXZ

/--
info: 'ObeliskV6.Bridges.LadderBoundaries.subgroup_words' does not depend on any axioms
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.LadderBoundaries.subgroup_words

/--
info: ObeliskV6.Bridges.LadderBoundaries.subgroup_words :
  ObeliskV6.Bridges.SignedWords.W ObeliskV6.Bridges.LadderBoundaries.gX = ObeliskV6.Forms.HarmonicQuadruple.wX ∧
    ObeliskV6.Bridges.SignedWords.W ObeliskV6.Bridges.LadderBoundaries.gZ = ObeliskV6.Forms.HarmonicQuadruple.wZ ∧
      ObeliskV6.Bridges.SignedWords.W ObeliskV6.Bridges.LadderBoundaries.gXZ = ObeliskV6.Forms.HarmonicQuadruple.wXZ
-/
#guard_msgs in
#check ObeliskV6.Bridges.LadderBoundaries.subgroup_words

/--
info: 'ObeliskV6.Bridges.LadderBoundaries.trivialised_by_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.LadderBoundaries.trivialised_by_zero

/--
info: ObeliskV6.Bridges.LadderBoundaries.trivialised_by_zero :
  ObeliskV6.Bridges.LadderFive.vanishesOn ObeliskV6.Bridges.LadderFive.c1 ObeliskV6.Bridges.LadderBoundaries.gX = true ∧
    ObeliskV6.Bridges.LadderFive.vanishesOn ObeliskV6.Bridges.LadderFive.c1 ObeliskV6.Bridges.LadderBoundaries.gZ =
        true ∧
      ObeliskV6.Bridges.LadderFive.vanishesOn ObeliskV6.Bridges.LadderFive.c1 ObeliskV6.Bridges.LadderBoundaries.gXZ =
        true
-/
#guard_msgs in
#check ObeliskV6.Bridges.LadderBoundaries.trivialised_by_zero

/--
info: def ObeliskV6.Bridges.LadderBoundaries.vanishes4On : (ObeliskV6.Cocycles.Z2xZ2.G →
    ObeliskV6.Cocycles.Z2xZ2.G → ObeliskV6.Cocycles.Z2xZ2.G → ObeliskV6.Cocycles.Z2xZ2.G → Int) →
  ObeliskV6.Cocycles.Z2xZ2.G → Bool :=
fun
    (f :
      ObeliskV6.Cocycles.Z2xZ2.G →
        ObeliskV6.Cocycles.Z2xZ2.G → ObeliskV6.Cocycles.Z2xZ2.G → ObeliskV6.Cocycles.Z2xZ2.G → Int)
    (u : ObeliskV6.Cocycles.Z2xZ2.G) =>
  (ObeliskV6.Bridges.LadderFive.sub u).all fun (a : ObeliskV6.Cocycles.Z2xZ2.G) =>
    (ObeliskV6.Bridges.LadderFive.sub u).all fun (b : ObeliskV6.Cocycles.Z2xZ2.G) =>
      (ObeliskV6.Bridges.LadderFive.sub u).all fun (c : ObeliskV6.Cocycles.Z2xZ2.G) =>
        (ObeliskV6.Bridges.LadderFive.sub u).all fun (d : ObeliskV6.Cocycles.Z2xZ2.G) => f a b c d == 0
-/
#guard_msgs in
#print ObeliskV6.Bridges.LadderBoundaries.vanishes4On

/--
info: def ObeliskV6.Bridges.LadderBoundaries.gnum : ObeliskV6.Cocycles.Z2xZ2.G →
  ObeliskV6.Cocycles.Z2xZ2.G → ObeliskV6.Cocycles.Z2xZ2.G → ObeliskV6.Cocycles.Z2xZ2.G → Int :=
fun (u a b c : ObeliskV6.Cocycles.Z2xZ2.G) =>
  ((if (a == u) = true then 1 else 0) * if (b == u) = true then 1 else 0) * if (c == u) = true then 1 else 0
-/
#guard_msgs in
#print ObeliskV6.Bridges.LadderBoundaries.gnum

/--
info: def ObeliskV6.Bridges.LadderBoundaries.cob4I : (ObeliskV6.Cocycles.Z2xZ2.G →
    ObeliskV6.Cocycles.Z2xZ2.G → ObeliskV6.Cocycles.Z2xZ2.G → Int) →
  ObeliskV6.Cocycles.Z2xZ2.G →
    ObeliskV6.Cocycles.Z2xZ2.G → ObeliskV6.Cocycles.Z2xZ2.G → ObeliskV6.Cocycles.Z2xZ2.G → Int :=
fun (f : ObeliskV6.Cocycles.Z2xZ2.G → ObeliskV6.Cocycles.Z2xZ2.G → ObeliskV6.Cocycles.Z2xZ2.G → Int)
    (a b c d : ObeliskV6.Cocycles.Z2xZ2.G) =>
  f b c d - f (ObeliskV6.Cocycles.Z2xZ2.add a b) c d + f a (ObeliskV6.Cocycles.Z2xZ2.add b c) d -
      f a b (ObeliskV6.Cocycles.Z2xZ2.add c d) +
    f a b c
-/
#guard_msgs in
#print ObeliskV6.Bridges.LadderBoundaries.cob4I

/--
info: 'ObeliskV6.Bridges.LadderBoundaries.pi_on_subgroups' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.LadderBoundaries.pi_on_subgroups

/--
info: ObeliskV6.Bridges.LadderBoundaries.pi_on_subgroups :
  ObeliskV6.Bridges.LadderBoundaries.vanishes4On ObeliskV6.Cocycles.Z2xZ2.pi ObeliskV6.Bridges.LadderBoundaries.gX =
      true ∧
    ObeliskV6.Bridges.LadderBoundaries.vanishes4On ObeliskV6.Cocycles.Z2xZ2.pi ObeliskV6.Bridges.LadderBoundaries.gZ =
        true ∧
      ((ObeliskV6.Bridges.LadderFive.sub ObeliskV6.Bridges.LadderBoundaries.gXZ).all
          fun (a : ObeliskV6.Cocycles.Z2xZ2.G) =>
          (ObeliskV6.Bridges.LadderFive.sub ObeliskV6.Bridges.LadderBoundaries.gXZ).all
            fun (b : ObeliskV6.Cocycles.Z2xZ2.G) =>
            (ObeliskV6.Bridges.LadderFive.sub ObeliskV6.Bridges.LadderBoundaries.gXZ).all
              fun (c : ObeliskV6.Cocycles.Z2xZ2.G) =>
              (ObeliskV6.Bridges.LadderFive.sub ObeliskV6.Bridges.LadderBoundaries.gXZ).all
                fun (d : ObeliskV6.Cocycles.Z2xZ2.G) =>
                (2 * ObeliskV6.Cocycles.Z2xZ2.pi a b c d -
                      ObeliskV6.Bridges.LadderBoundaries.cob4I
                        (ObeliskV6.Bridges.LadderBoundaries.gnum ObeliskV6.Bridges.LadderBoundaries.gXZ) a b c d) %
                    4 ==
                  0) =
        true
-/
#guard_msgs in
#check ObeliskV6.Bridges.LadderBoundaries.pi_on_subgroups

/--
info: 'ObeliskV6.Bridges.LadderBoundaries.carried_by_pair' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.LadderBoundaries.carried_by_pair

/--
info: ObeliskV6.Bridges.LadderBoundaries.carried_by_pair :
  (¬∃ (β :
        ObeliskV6.Cocycles.Z2xZ2.G →
          ObeliskV6.Cocycles.Z2xZ2.G → ObeliskV6.Cocycles.Z2xZ2.G → ObeliskV6.Cocycles.Z2xZ2.G → Rat),
        ∀ (a b c d e : ObeliskV6.Cocycles.Z2xZ2.G),
          ∃ (m : Int),
            (↑(ObeliskV6.Bridges.LadderFive.c1 a b c d e) : Rat) / 2 - ObeliskV6.Bridges.LadderFive.cob5Q β a b c d e =
              (↑m : Rat)) ∧
    ObeliskV6.Bridges.LadderFive.vanishesOn ObeliskV6.Bridges.LadderFive.c1 ObeliskV6.Bridges.LadderBoundaries.gX =
        true ∧
      ObeliskV6.Bridges.LadderFive.vanishesOn ObeliskV6.Bridges.LadderFive.c1 ObeliskV6.Bridges.LadderBoundaries.gZ =
          true ∧
        ObeliskV6.Bridges.LadderFive.vanishesOn ObeliskV6.Bridges.LadderFive.c1 ObeliskV6.Bridges.LadderBoundaries.gXZ =
          true
-/
#guard_msgs in
#check ObeliskV6.Bridges.LadderBoundaries.carried_by_pair

/--
info: def ObeliskV6.Bridges.LadderBoundaries.proj : ObeliskV6.Forms.HarmonicQuadruple.Word → ObeliskV6.Cocycles.Z2xZ2.G :=
fun (w : ObeliskV6.Forms.HarmonicQuadruple.Word) => (w.j, w.i)
-/
#guard_msgs in
#print ObeliskV6.Bridges.LadderBoundaries.proj

/--
info: def ObeliskV6.Bridges.LadderBoundaries.eta : ObeliskV6.Forms.HarmonicQuadruple.Word → Int :=
fun (w : ObeliskV6.Forms.HarmonicQuadruple.Word) => if w.s = true then 1 else 0
-/
#guard_msgs in
#print ObeliskV6.Bridges.LadderBoundaries.eta

/--
info: 'ObeliskV6.Bridges.LadderBoundaries.proj_hom' does not depend on any axioms
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.LadderBoundaries.proj_hom

/--
info: ObeliskV6.Bridges.LadderBoundaries.proj_hom :
  (ObeliskV6.Forms.HarmonicQuadruple.allWords.all fun (w : ObeliskV6.Forms.HarmonicQuadruple.Word) =>
      ObeliskV6.Forms.HarmonicQuadruple.allWords.all fun (x : ObeliskV6.Forms.HarmonicQuadruple.Word) =>
        ObeliskV6.Bridges.LadderBoundaries.proj (w.mul x) ==
          ObeliskV6.Cocycles.Z2xZ2.add (ObeliskV6.Bridges.LadderBoundaries.proj w)
            (ObeliskV6.Bridges.LadderBoundaries.proj x)) =
    true
-/
#guard_msgs in
#check ObeliskV6.Bridges.LadderBoundaries.proj_hom

/--
info: 'ObeliskV6.Bridges.LadderBoundaries.omega_is_delta_eta' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.LadderBoundaries.omega_is_delta_eta

/--
info: ObeliskV6.Bridges.LadderBoundaries.omega_is_delta_eta :
  (ObeliskV6.Forms.HarmonicQuadruple.allWords.all fun (w : ObeliskV6.Forms.HarmonicQuadruple.Word) =>
      ObeliskV6.Forms.HarmonicQuadruple.allWords.all fun (x : ObeliskV6.Forms.HarmonicQuadruple.Word) =>
        (ObeliskV6.Bridges.LadderBoundaries.eta x - ObeliskV6.Bridges.LadderBoundaries.eta (w.mul x) +
                ObeliskV6.Bridges.LadderBoundaries.eta w -
              ObeliskV6.Bridges.LadderFive.om (ObeliskV6.Bridges.LadderBoundaries.proj w)
                (ObeliskV6.Bridges.LadderBoundaries.proj x)) %
            2 ==
          0) =
    true
-/
#guard_msgs in
#check ObeliskV6.Bridges.LadderBoundaries.omega_is_delta_eta

/--
info: def ObeliskV6.Bridges.LadderBoundaries.bD : ObeliskV6.Forms.HarmonicQuadruple.Word →
  ObeliskV6.Forms.HarmonicQuadruple.Word →
    ObeliskV6.Forms.HarmonicQuadruple.Word → ObeliskV6.Forms.HarmonicQuadruple.Word → Int :=
fun (x1 x2 x3 x4 : ObeliskV6.Forms.HarmonicQuadruple.Word) =>
  ObeliskV6.Bridges.LadderBoundaries.eta x1 *
    ObeliskV6.Bridges.LadderFive.sq1omega (ObeliskV6.Bridges.LadderBoundaries.proj x2)
      (ObeliskV6.Bridges.LadderBoundaries.proj x3) (ObeliskV6.Bridges.LadderBoundaries.proj x4)
-/
#guard_msgs in
#print ObeliskV6.Bridges.LadderBoundaries.bD

/--
info: def ObeliskV6.Bridges.LadderBoundaries.cob5D : (ObeliskV6.Forms.HarmonicQuadruple.Word →
    ObeliskV6.Forms.HarmonicQuadruple.Word →
      ObeliskV6.Forms.HarmonicQuadruple.Word → ObeliskV6.Forms.HarmonicQuadruple.Word → Int) →
  ObeliskV6.Forms.HarmonicQuadruple.Word →
    ObeliskV6.Forms.HarmonicQuadruple.Word →
      ObeliskV6.Forms.HarmonicQuadruple.Word →
        ObeliskV6.Forms.HarmonicQuadruple.Word → ObeliskV6.Forms.HarmonicQuadruple.Word → Int :=
fun
    (f :
      ObeliskV6.Forms.HarmonicQuadruple.Word →
        ObeliskV6.Forms.HarmonicQuadruple.Word →
          ObeliskV6.Forms.HarmonicQuadruple.Word → ObeliskV6.Forms.HarmonicQuadruple.Word → Int)
    (x1 x2 x3 x4 x5 : ObeliskV6.Forms.HarmonicQuadruple.Word) =>
  f x2 x3 x4 x5 - f (x1.mul x2) x3 x4 x5 + f x1 (x2.mul x3) x4 x5 - f x1 x2 (x3.mul x4) x5 + f x1 x2 x3 (x4.mul x5) -
    f x1 x2 x3 x4
-/
#guard_msgs in
#print ObeliskV6.Bridges.LadderBoundaries.cob5D

/--
info: 'ObeliskV6.Bridges.LadderBoundaries.dihedral_pullback_trivial' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.LadderBoundaries.dihedral_pullback_trivial

/--
info: ObeliskV6.Bridges.LadderBoundaries.dihedral_pullback_trivial :
  (ObeliskV6.Forms.HarmonicQuadruple.allWords.all fun (x1 : ObeliskV6.Forms.HarmonicQuadruple.Word) =>
      ObeliskV6.Forms.HarmonicQuadruple.allWords.all fun (x2 : ObeliskV6.Forms.HarmonicQuadruple.Word) =>
        ObeliskV6.Forms.HarmonicQuadruple.allWords.all fun (x3 : ObeliskV6.Forms.HarmonicQuadruple.Word) =>
          ObeliskV6.Forms.HarmonicQuadruple.allWords.all fun (x4 : ObeliskV6.Forms.HarmonicQuadruple.Word) =>
            ObeliskV6.Forms.HarmonicQuadruple.allWords.all fun (x5 : ObeliskV6.Forms.HarmonicQuadruple.Word) =>
              (ObeliskV6.Bridges.LadderFive.c1 (ObeliskV6.Bridges.LadderBoundaries.proj x1)
                      (ObeliskV6.Bridges.LadderBoundaries.proj x2) (ObeliskV6.Bridges.LadderBoundaries.proj x3)
                      (ObeliskV6.Bridges.LadderBoundaries.proj x4) (ObeliskV6.Bridges.LadderBoundaries.proj x5) -
                    ObeliskV6.Bridges.LadderBoundaries.cob5D ObeliskV6.Bridges.LadderBoundaries.bD x1 x2 x3 x4 x5) %
                  2 ==
                0) =
    true
-/
#guard_msgs in
#check ObeliskV6.Bridges.LadderBoundaries.dihedral_pullback_trivial

/--
info: def ObeliskV6.Bridges.LadderBoundaries.basisC : ObeliskV6.Cocycles.Z2xZ2.G →
  ObeliskV6.Forms.HarmonicQuadruple.CliffordC :=
fun (a : ObeliskV6.Cocycles.Z2xZ2.G) =>
  match a with
  | (false, false) => { e0 := 1, e1 := 0, e2 := 0, e3 := 0 }
  | (false, true) => { e0 := 0, e1 := 1, e2 := 0, e3 := 0 }
  | (true, false) => { e0 := 0, e1 := 0, e2 := 1, e3 := 0 }
  | (true, true) => { e0 := 0, e1 := 0, e2 := 0, e3 := 1 }
-/
#guard_msgs in
#print ObeliskV6.Bridges.LadderBoundaries.basisC

/--
info: 'ObeliskV6.Bridges.LadderBoundaries.comm_words_no_sign' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.LadderBoundaries.comm_words_no_sign

/--
info: ObeliskV6.Bridges.LadderBoundaries.comm_words_no_sign (a b : ObeliskV6.Cocycles.Z2xZ2.G) :
  ObeliskV6.Forms.HarmonicQuadruple.mulComm (ObeliskV6.Bridges.LadderBoundaries.basisC a)
      (ObeliskV6.Bridges.LadderBoundaries.basisC b) =
    ObeliskV6.Bridges.LadderBoundaries.basisC (ObeliskV6.Cocycles.Z2xZ2.add a b)
-/
#guard_msgs in
#check ObeliskV6.Bridges.LadderBoundaries.comm_words_no_sign

/--
info: def ObeliskV6.Bridges.LadderBoundaries.c1Of : (ObeliskV6.Cocycles.Z2xZ2.G → ObeliskV6.Cocycles.Z2xZ2.G → Int) →
  ObeliskV6.Cocycles.Z2xZ2.G →
    ObeliskV6.Cocycles.Z2xZ2.G →
      ObeliskV6.Cocycles.Z2xZ2.G → ObeliskV6.Cocycles.Z2xZ2.G → ObeliskV6.Cocycles.Z2xZ2.G → Int :=
fun (w : ObeliskV6.Cocycles.Z2xZ2.G → ObeliskV6.Cocycles.Z2xZ2.G → Int) (a b c d e : ObeliskV6.Cocycles.Z2xZ2.G) =>
  w a b * (ObeliskV6.Bridges.LadderFive.d3I w c d e / 2 % 2)
-/
#guard_msgs in
#print ObeliskV6.Bridges.LadderBoundaries.c1Of

/--
info: 'ObeliskV6.Bridges.LadderBoundaries.c1Of_omega' does not depend on any axioms
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.LadderBoundaries.c1Of_omega

/--
info: ObeliskV6.Bridges.LadderBoundaries.c1Of_omega (a b c d e : ObeliskV6.Cocycles.Z2xZ2.G) :
  ObeliskV6.Bridges.LadderBoundaries.c1Of ObeliskV6.Bridges.LadderFive.om a b c d e =
    ObeliskV6.Bridges.LadderFive.c1 a b c d e
-/
#guard_msgs in
#check ObeliskV6.Bridges.LadderBoundaries.c1Of_omega

/--
info: 'ObeliskV6.Bridges.LadderBoundaries.comm_class_zero' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.LadderBoundaries.comm_class_zero

/--
info: ObeliskV6.Bridges.LadderBoundaries.comm_class_zero (a b c d e : ObeliskV6.Cocycles.Z2xZ2.G) :
  ObeliskV6.Bridges.LadderBoundaries.c1Of (fun (x x_1 : ObeliskV6.Cocycles.Z2xZ2.G) => 0) a b c d e = 0
-/
#guard_msgs in
#check ObeliskV6.Bridges.LadderBoundaries.comm_class_zero
