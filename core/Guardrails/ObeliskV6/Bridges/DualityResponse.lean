import ObeliskV6.Bridges.DualityResponse

/-! # Guard entries for `ObeliskV6.Bridges.DualityResponse`. See `Guardrails.lean` for the rules. -/

set_option pp.funBinderTypes true
set_option pp.coercions.types true

/-! ## ObeliskV6.Bridges.DualityResponse — `core/ObeliskV6/Bridges/DualityResponse.lean` -/

/--
info: 'ObeliskV6.Bridges.DualityResponse.invariance_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.DualityResponse.invariance_iff

/--
info: ObeliskV6.Bridges.DualityResponse.invariance_iff {R : Type} [Lean.Grind.CommRing R] (a b c κ : R) :
  c - a * κ = κ * (a + b * κ) ↔ b * κ * κ + 2 * a * κ - c = 0
-/
#guard_msgs in
#check ObeliskV6.Bridges.DualityResponse.invariance_iff

/--
info: 'ObeliskV6.Bridges.DualityResponse.completion' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.DualityResponse.completion

/--
info: ObeliskV6.Bridges.DualityResponse.completion {R : Type} [Lean.Grind.CommRing R] (a b c κ : R)
  (h : b * κ * κ + 2 * a * κ - c = 0) : (b * κ + a) * (b * κ + a) = a * a + b * c
-/
#guard_msgs in
#check ObeliskV6.Bridges.DualityResponse.completion

/--
info: 'ObeliskV6.Bridges.DualityResponse.boundary_b_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.DualityResponse.boundary_b_zero

/--
info: ObeliskV6.Bridges.DualityResponse.boundary_b_zero (a c κ : Rat) (hs : a * a + 0 * c = 0) (hc : c ≠ 0) :
  ¬0 * κ * κ + 2 * a * κ - c = 0
-/
#guard_msgs in
#check ObeliskV6.Bridges.DualityResponse.boundary_b_zero

/--
info: def ObeliskV6.Bridges.DualityResponse.one2 : ObeliskV6.Forms.HarmonicQuadruple.M2 Int :=
ObeliskV6.Forms.HarmonicQuadruple.M2.one
-/
#guard_msgs in
#print ObeliskV6.Bridges.DualityResponse.one2

/--
info: def ObeliskV6.Bridges.DualityResponse.scal : Int →
  ObeliskV6.Forms.HarmonicQuadruple.M2 Int → ObeliskV6.Forms.HarmonicQuadruple.M2 Int :=
fun (k : Int) (M : ObeliskV6.Forms.HarmonicQuadruple.M2 Int) =>
  { a := k * M.a, b := k * M.b, c := k * M.c, d := k * M.d }
-/
#guard_msgs in
#print ObeliskV6.Bridges.DualityResponse.scal

/--
info: def ObeliskV6.Bridges.DualityResponse.add2 : ObeliskV6.Forms.HarmonicQuadruple.M2 Int →
  ObeliskV6.Forms.HarmonicQuadruple.M2 Int → ObeliskV6.Forms.HarmonicQuadruple.M2 Int :=
fun (M N : ObeliskV6.Forms.HarmonicQuadruple.M2 Int) =>
  { a := M.a + N.a, b := M.b + N.b, c := M.c + N.c, d := M.d + N.d }
-/
#guard_msgs in
#print ObeliskV6.Bridges.DualityResponse.add2

/--
info: def ObeliskV6.Bridges.DualityResponse.genEq : Int →
  Int → Int → ObeliskV6.Forms.HarmonicQuadruple.M2 Int → ObeliskV6.Forms.HarmonicQuadruple.M2 Int :=
fun (a b c : Int) (κ : ObeliskV6.Forms.HarmonicQuadruple.M2 Int) =>
  ObeliskV6.Bridges.DualityResponse.add2
    (ObeliskV6.Bridges.DualityResponse.add2 (ObeliskV6.Bridges.DualityResponse.scal b (κ.mul κ))
      (ObeliskV6.Bridges.DualityResponse.scal (2 * a) κ))
    (ObeliskV6.Bridges.DualityResponse.scal (-c) ObeliskV6.Bridges.DualityResponse.one2)
-/
#guard_msgs in
#print ObeliskV6.Bridges.DualityResponse.genEq

/--
info: def ObeliskV6.Bridges.DualityResponse.mX : ObeliskV6.Forms.HarmonicQuadruple.M2 Int :=
{ a := 0, b := 1, c := 1, d := 0 }
-/
#guard_msgs in
#print ObeliskV6.Bridges.DualityResponse.mX

/--
info: def ObeliskV6.Bridges.DualityResponse.mZ : ObeliskV6.Forms.HarmonicQuadruple.M2 Int :=
{ a := 1, b := 0, c := 0, d := -1 }
-/
#guard_msgs in
#print ObeliskV6.Bridges.DualityResponse.mZ

/--
info: def ObeliskV6.Bridges.DualityResponse.mXZ : ObeliskV6.Forms.HarmonicQuadruple.M2 Int :=
{ a := 0, b := -1, c := 1, d := 0 }
-/
#guard_msgs in
#print ObeliskV6.Bridges.DualityResponse.mXZ

/--
info: def ObeliskV6.Bridges.DualityResponse.zero2 : ObeliskV6.Forms.HarmonicQuadruple.M2 Int :=
{ a := 0, b := 0, c := 0, d := 0 }
-/
#guard_msgs in
#print ObeliskV6.Bridges.DualityResponse.zero2

/--
info: 'ObeliskV6.Bridges.DualityResponse.generators_2x2' does not depend on any axioms
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.DualityResponse.generators_2x2

/--
info: ObeliskV6.Bridges.DualityResponse.generators_2x2 :
  ObeliskV6.Bridges.DualityResponse.genEq 0 (-1) 1 ObeliskV6.Bridges.DualityResponse.mXZ =
      ObeliskV6.Bridges.DualityResponse.zero2 ∧
    ObeliskV6.Bridges.DualityResponse.mXZ.mul ObeliskV6.Bridges.DualityResponse.mXZ =
        ObeliskV6.Bridges.DualityResponse.scal (-1) ObeliskV6.Bridges.DualityResponse.one2 ∧
      ObeliskV6.Bridges.DualityResponse.genEq 0 1 1 ObeliskV6.Bridges.DualityResponse.mX =
          ObeliskV6.Bridges.DualityResponse.zero2 ∧
        ObeliskV6.Bridges.DualityResponse.mX.mul ObeliskV6.Bridges.DualityResponse.mX =
            ObeliskV6.Bridges.DualityResponse.one2 ∧
          ObeliskV6.Bridges.DualityResponse.genEq 1 0 0 ObeliskV6.Bridges.DualityResponse.zero2 =
            ObeliskV6.Bridges.DualityResponse.zero2
-/
#guard_msgs in
#check ObeliskV6.Bridges.DualityResponse.generators_2x2

/--
info: 'ObeliskV6.Bridges.DualityResponse.exterior_no_J' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.DualityResponse.exterior_no_J

/--
info: ObeliskV6.Bridges.DualityResponse.exterior_no_J (κ : ObeliskV6.Forms.HarmonicQuadruple.M2 Int)
  (h : ObeliskV6.Bridges.DualityResponse.genEq 0 1 1 κ = ObeliskV6.Bridges.DualityResponse.zero2) :
  κ.mul κ = ObeliskV6.Bridges.DualityResponse.one2
-/
#guard_msgs in
#check ObeliskV6.Bridges.DualityResponse.exterior_no_J

/--
info: 'ObeliskV6.Bridges.DualityResponse.exterior_Z_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.DualityResponse.exterior_Z_zero

/--
info: ObeliskV6.Bridges.DualityResponse.exterior_Z_zero (κ : ObeliskV6.Forms.HarmonicQuadruple.M2 Int)
  (h : ObeliskV6.Bridges.DualityResponse.genEq 1 0 0 κ = ObeliskV6.Bridges.DualityResponse.zero2) :
  κ = ObeliskV6.Bridges.DualityResponse.zero2
-/
#guard_msgs in
#check ObeliskV6.Bridges.DualityResponse.exterior_Z_zero

/--
info: @[reducible] def ObeliskV6.Bridges.DualityResponse.Form2 : Type :=
Nat → Int
-/
#guard_msgs in
#print ObeliskV6.Bridges.DualityResponse.Form2

/--
info: def ObeliskV6.Bridges.DualityResponse.six : List Nat :=
[0, 1, 2, 3, 4, 5]
-/
#guard_msgs in
#print ObeliskV6.Bridges.DualityResponse.six

/--
info: def ObeliskV6.Bridges.DualityResponse.wedgeCoef : Nat → Nat → Int :=
fun (i j : Nat) => if (i + 3 == j || j + 3 == i) = true then 1 else 0
-/
#guard_msgs in
#print ObeliskV6.Bridges.DualityResponse.wedgeCoef

/--
info: def ObeliskV6.Bridges.DualityResponse.wedge : ObeliskV6.Bridges.DualityResponse.Form2 →
  ObeliskV6.Bridges.DualityResponse.Form2 → Int :=
fun (F G : ObeliskV6.Bridges.DualityResponse.Form2) =>
  List.foldl
    (fun (s : Int) (i : Nat) =>
      List.foldl (fun (t : Int) (j : Nat) => t + F i * ObeliskV6.Bridges.DualityResponse.wedgeCoef i j * G j) s
        ObeliskV6.Bridges.DualityResponse.six)
    0 ObeliskV6.Bridges.DualityResponse.six
-/
#guard_msgs in
#print ObeliskV6.Bridges.DualityResponse.wedge

/--
info: def ObeliskV6.Bridges.DualityResponse.basis : Nat → ObeliskV6.Bridges.DualityResponse.Form2 :=
fun (i j : Nat) => if (i == j) = true then 1 else 0
-/
#guard_msgs in
#print ObeliskV6.Bridges.DualityResponse.basis

/--
info: def ObeliskV6.Bridges.DualityResponse.plusV : Nat → ObeliskV6.Bridges.DualityResponse.Form2 :=
fun (i j : Nat) => if (j == i || j == i + 3) = true then 1 else 0
-/
#guard_msgs in
#print ObeliskV6.Bridges.DualityResponse.plusV

/--
info: def ObeliskV6.Bridges.DualityResponse.minusV : Nat → ObeliskV6.Bridges.DualityResponse.Form2 :=
fun (i j : Nat) => if (j == i) = true then 1 else if (j == i + 3) = true then -1 else 0
-/
#guard_msgs in
#print ObeliskV6.Bridges.DualityResponse.minusV

/--
info: 'ObeliskV6.Bridges.DualityResponse.wedge_symmetric' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.DualityResponse.wedge_symmetric

/--
info: ObeliskV6.Bridges.DualityResponse.wedge_symmetric :
  (ObeliskV6.Bridges.DualityResponse.six.all fun (i : Nat) =>
      ObeliskV6.Bridges.DualityResponse.six.all fun (j : Nat) =>
        ObeliskV6.Bridges.DualityResponse.wedgeCoef i j == ObeliskV6.Bridges.DualityResponse.wedgeCoef j i) =
    true
-/
#guard_msgs in
#check ObeliskV6.Bridges.DualityResponse.wedge_symmetric

/--
info: 'ObeliskV6.Bridges.DualityResponse.wedge_signature' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.DualityResponse.wedge_signature

/--
info: ObeliskV6.Bridges.DualityResponse.wedge_signature :
  ([0, 1, 2].all fun (i : Nat) =>
        ObeliskV6.Bridges.DualityResponse.wedge (ObeliskV6.Bridges.DualityResponse.plusV i)
                (ObeliskV6.Bridges.DualityResponse.plusV i) ==
              2 &&
            ObeliskV6.Bridges.DualityResponse.wedge (ObeliskV6.Bridges.DualityResponse.minusV i)
                (ObeliskV6.Bridges.DualityResponse.minusV i) ==
              -2 &&
          ObeliskV6.Bridges.DualityResponse.wedge (ObeliskV6.Bridges.DualityResponse.plusV i)
              (ObeliskV6.Bridges.DualityResponse.minusV i) ==
            0) =
      true ∧
    ([0, 1, 2].all fun (i : Nat) =>
        [0, 1, 2].all fun (j : Nat) =>
          i == j ||
            ObeliskV6.Bridges.DualityResponse.wedge (ObeliskV6.Bridges.DualityResponse.plusV i)
                    (ObeliskV6.Bridges.DualityResponse.plusV j) ==
                  0 &&
                ObeliskV6.Bridges.DualityResponse.wedge (ObeliskV6.Bridges.DualityResponse.minusV i)
                    (ObeliskV6.Bridges.DualityResponse.minusV j) ==
                  0 &&
              ObeliskV6.Bridges.DualityResponse.wedge (ObeliskV6.Bridges.DualityResponse.plusV i)
                  (ObeliskV6.Bridges.DualityResponse.minusV j) ==
                0) =
      true
-/
#guard_msgs in
#check ObeliskV6.Bridges.DualityResponse.wedge_signature

/--
info: def ObeliskV6.Bridges.DualityResponse.omegaPair : ObeliskV6.Bridges.DualityResponse.Form2 →
  ObeliskV6.Bridges.DualityResponse.Form2 →
    ObeliskV6.Bridges.DualityResponse.Form2 → ObeliskV6.Bridges.DualityResponse.Form2 → Int :=
fun (F H F' H' : ObeliskV6.Bridges.DualityResponse.Form2) =>
  ObeliskV6.Bridges.DualityResponse.wedge F H' - ObeliskV6.Bridges.DualityResponse.wedge H F'
-/
#guard_msgs in
#print ObeliskV6.Bridges.DualityResponse.omegaPair

/--
info: 'ObeliskV6.Bridges.DualityResponse.lagrangian_is_selfadjoint' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.DualityResponse.lagrangian_is_selfadjoint

/--
info: ObeliskV6.Bridges.DualityResponse.lagrangian_is_selfadjoint
  (κ : ObeliskV6.Bridges.DualityResponse.Form2 → ObeliskV6.Bridges.DualityResponse.Form2)
  (F F' : ObeliskV6.Bridges.DualityResponse.Form2) :
  ObeliskV6.Bridges.DualityResponse.omegaPair F (κ F) F' (κ F') = 0 ↔
    ObeliskV6.Bridges.DualityResponse.wedge F (κ F') = ObeliskV6.Bridges.DualityResponse.wedge (κ F) F'
-/
#guard_msgs in
#check ObeliskV6.Bridges.DualityResponse.lagrangian_is_selfadjoint

/--
info: def ObeliskV6.Bridges.DualityResponse.op : (Nat → Nat → Int) →
  ObeliskV6.Bridges.DualityResponse.Form2 → ObeliskV6.Bridges.DualityResponse.Form2 :=
fun (M : Nat → Nat → Int) (F : ObeliskV6.Bridges.DualityResponse.Form2) (r : Nat) =>
  List.foldl (fun (s : Int) (c : Nat) => s + M r c * F c) 0 ObeliskV6.Bridges.DualityResponse.six
-/
#guard_msgs in
#print ObeliskV6.Bridges.DualityResponse.op

/--
info: def ObeliskV6.Bridges.DualityResponse.jMinus : Nat → Nat → Int :=
fun (r c : Nat) =>
  if (r == c + 3 && decide (c < 3)) = true then -1 else if (c == r + 3 && decide (r < 3)) = true then 1 else 0
-/
#guard_msgs in
#print ObeliskV6.Bridges.DualityResponse.jMinus

/--
info: def ObeliskV6.Bridges.DualityResponse.jPlus : Nat → Nat → Int :=
fun (r c : Nat) =>
  if (r == c + 3 && decide (c < 3)) = true then 1 else if (c == r + 3 && decide (r < 3)) = true then 1 else 0
-/
#guard_msgs in
#print ObeliskV6.Bridges.DualityResponse.jPlus

/--
info: def ObeliskV6.Bridges.DualityResponse.selfAdjoint : (Nat → Nat → Int) → Bool :=
fun (M : Nat → Nat → Int) =>
  ObeliskV6.Bridges.DualityResponse.six.all fun (i : Nat) =>
    ObeliskV6.Bridges.DualityResponse.six.all fun (j : Nat) =>
      ObeliskV6.Bridges.DualityResponse.wedge (ObeliskV6.Bridges.DualityResponse.basis i)
          (ObeliskV6.Bridges.DualityResponse.op M (ObeliskV6.Bridges.DualityResponse.basis j)) ==
        ObeliskV6.Bridges.DualityResponse.wedge
          (ObeliskV6.Bridges.DualityResponse.op M (ObeliskV6.Bridges.DualityResponse.basis i))
          (ObeliskV6.Bridges.DualityResponse.basis j)
-/
#guard_msgs in
#print ObeliskV6.Bridges.DualityResponse.selfAdjoint

/--
info: def ObeliskV6.Bridges.DualityResponse.squaresToB : (Nat → Nat → Int) → Int → Bool :=
fun (M : Nat → Nat → Int) (k : Int) =>
  ObeliskV6.Bridges.DualityResponse.six.all fun (i : Nat) =>
    ObeliskV6.Bridges.DualityResponse.six.all fun (j : Nat) =>
      ObeliskV6.Bridges.DualityResponse.op M
          (ObeliskV6.Bridges.DualityResponse.op M (ObeliskV6.Bridges.DualityResponse.basis i)) j ==
        k * ObeliskV6.Bridges.DualityResponse.basis i j
-/
#guard_msgs in
#print ObeliskV6.Bridges.DualityResponse.squaresToB

/--
info: 'ObeliskV6.Bridges.DualityResponse.minkowski_star' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.DualityResponse.minkowski_star

/--
info: ObeliskV6.Bridges.DualityResponse.minkowski_star :
  ObeliskV6.Bridges.DualityResponse.squaresToB ObeliskV6.Bridges.DualityResponse.jMinus (-1) = true ∧
    ObeliskV6.Bridges.DualityResponse.selfAdjoint ObeliskV6.Bridges.DualityResponse.jMinus = true
-/
#guard_msgs in
#check ObeliskV6.Bridges.DualityResponse.minkowski_star

/--
info: 'ObeliskV6.Bridges.DualityResponse.euclid_control' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.DualityResponse.euclid_control

/--
info: ObeliskV6.Bridges.DualityResponse.euclid_control :
  ObeliskV6.Bridges.DualityResponse.squaresToB ObeliskV6.Bridges.DualityResponse.jPlus 1 = true ∧
    ObeliskV6.Bridges.DualityResponse.selfAdjoint ObeliskV6.Bridges.DualityResponse.jPlus = true
-/
#guard_msgs in
#check ObeliskV6.Bridges.DualityResponse.euclid_control

/--
info: 'ObeliskV6.Bridges.DualityResponse.light_cone_from_interior' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.DualityResponse.light_cone_from_interior

/--
info: ObeliskV6.Bridges.DualityResponse.light_cone_from_interior (lorentzianConformal : (Nat → Nat → Int) → Prop)
  (h :
    ObeliskV6.Cited.PremetricLightCone.ClosureSymmetryGivesMetric
      (fun (M : Nat → Nat → Int) => ObeliskV6.Bridges.DualityResponse.squaresToB M (-1) = true)
      (fun (M : Nat → Nat → Int) => ObeliskV6.Bridges.DualityResponse.selfAdjoint M = true) lorentzianConformal) :
  lorentzianConformal ObeliskV6.Bridges.DualityResponse.jMinus
-/
#guard_msgs in
#check ObeliskV6.Bridges.DualityResponse.light_cone_from_interior

/--
info: def ObeliskV6.Bridges.DualityResponse.det2 : ObeliskV6.Forms.HarmonicQuadruple.M2 Int → Int :=
fun (M : ObeliskV6.Forms.HarmonicQuadruple.M2 Int) => M.a * M.d - M.b * M.c
-/
#guard_msgs in
#print ObeliskV6.Bridges.DualityResponse.det2

/--
info: def ObeliskV6.Bridges.DualityResponse.mS : ObeliskV6.Forms.HarmonicQuadruple.M2 Int :=
ObeliskV6.Bridges.DualityResponse.mXZ
-/
#guard_msgs in
#print ObeliskV6.Bridges.DualityResponse.mS

/--
info: def ObeliskV6.Bridges.DualityResponse.mT : ObeliskV6.Forms.HarmonicQuadruple.M2 Int :=
{ a := 1, b := 1, c := 0, d := 1 }
-/
#guard_msgs in
#print ObeliskV6.Bridges.DualityResponse.mT

/--
info: 'ObeliskV6.Bridges.DualityResponse.words_in_SL2' does not depend on any axioms
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.DualityResponse.words_in_SL2

/--
info: ObeliskV6.Bridges.DualityResponse.words_in_SL2 :
  ObeliskV6.Bridges.DualityResponse.det2 ObeliskV6.Bridges.DualityResponse.mX = -1 ∧
    ObeliskV6.Bridges.DualityResponse.det2 ObeliskV6.Bridges.DualityResponse.mZ = -1 ∧
      ObeliskV6.Bridges.DualityResponse.det2 ObeliskV6.Bridges.DualityResponse.mXZ = 1 ∧
        ObeliskV6.Bridges.DualityResponse.mS.mul ObeliskV6.Bridges.DualityResponse.mS =
            ObeliskV6.Bridges.DualityResponse.scal (-1) ObeliskV6.Bridges.DualityResponse.one2 ∧
          ObeliskV6.Bridges.DualityResponse.mX.mul ObeliskV6.Bridges.DualityResponse.mZ =
            ObeliskV6.Bridges.DualityResponse.mXZ
-/
#guard_msgs in
#check ObeliskV6.Bridges.DualityResponse.words_in_SL2

/--
info: def ObeliskV6.Bridges.DualityResponse.act2 : ObeliskV6.Forms.HarmonicQuadruple.M2 Int →
  ObeliskV6.Cocycles.Z2xZ2.G → ObeliskV6.Cocycles.Z2xZ2.G :=
fun (M : ObeliskV6.Forms.HarmonicQuadruple.M2 Int) (g : ObeliskV6.Cocycles.Z2xZ2.G) =>
  have x := if g.fst = true then 1 else 0;
  have y := if g.snd = true then 1 else 0;
  ((M.a * x + M.b * y) % 2 == 1, (M.c * x + M.d * y) % 2 == 1)
-/
#guard_msgs in
#print ObeliskV6.Bridges.DualityResponse.act2

/--
info: 'ObeliskV6.Bridges.DualityResponse.S_mod2_is_swap' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.DualityResponse.S_mod2_is_swap

/--
info: ObeliskV6.Bridges.DualityResponse.S_mod2_is_swap :
  (ObeliskV6.Cocycles.Z2xZ2.allG.all fun (g : ObeliskV6.Cocycles.Z2xZ2.G) =>
      ObeliskV6.Bridges.DualityResponse.act2 ObeliskV6.Bridges.DualityResponse.mS g ==
        ObeliskV6.Bridges.LadderSurface.swap g) =
    true
-/
#guard_msgs in
#check ObeliskV6.Bridges.DualityResponse.S_mod2_is_swap

/--
info: 'ObeliskV6.Bridges.DualityResponse.ST_mod2_is_cycle' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.DualityResponse.ST_mod2_is_cycle

/--
info: ObeliskV6.Bridges.DualityResponse.ST_mod2_is_cycle :
  (ObeliskV6.Cocycles.Z2xZ2.allG.all fun (g : ObeliskV6.Cocycles.Z2xZ2.G) =>
      ObeliskV6.Bridges.DualityResponse.act2
          (ObeliskV6.Bridges.DualityResponse.mS.mul ObeliskV6.Bridges.DualityResponse.mT)
          (ObeliskV6.Bridges.DualityResponse.act2
            (ObeliskV6.Bridges.DualityResponse.mS.mul ObeliskV6.Bridges.DualityResponse.mT) g) ==
        ObeliskV6.Bridges.LadderSurface.cycle g) =
    true
-/
#guard_msgs in
#check ObeliskV6.Bridges.DualityResponse.ST_mod2_is_cycle
