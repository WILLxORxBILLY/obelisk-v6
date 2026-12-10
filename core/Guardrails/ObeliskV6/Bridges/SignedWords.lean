import ObeliskV6.Bridges.SignedWords

/-! # Guard entries for `ObeliskV6.Bridges.SignedWords`. See `Guardrails.lean` for the rules. -/

set_option pp.funBinderTypes true
set_option pp.coercions.types true

/-! ## ObeliskV6.Bridges.SignedWords — `ObeliskV6/Bridges/SignedWords.lean` -/

/--
info: def ObeliskV6.Bridges.SignedWords.W : ObeliskV6.Cocycles.Z2xZ2.G → ObeliskV6.Forms.HarmonicQuadruple.Word :=
fun (a : ObeliskV6.Cocycles.Z2xZ2.G) => { s := false, i := a.snd, j := a.fst }
-/
#guard_msgs in
#print ObeliskV6.Bridges.SignedWords.W

/--
info: def ObeliskV6.Bridges.SignedWords.omega : ObeliskV6.Cocycles.Z2xZ2.G → ObeliskV6.Cocycles.Z2xZ2.G → Int :=
fun (a b : ObeliskV6.Cocycles.Z2xZ2.G) => ObeliskV6.Cocycles.Z2xZ2.v a.fst * ObeliskV6.Cocycles.Z2xZ2.v b.snd
-/
#guard_msgs in
#print ObeliskV6.Bridges.SignedWords.omega

/--
info: def ObeliskV6.Bridges.SignedWords.toBool : Int → Bool :=
fun (n : Int) => n % 2 == 1
-/
#guard_msgs in
#print ObeliskV6.Bridges.SignedWords.toBool

/--
info: 'ObeliskV6.Bridges.SignedWords.lift_mul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.SignedWords.lift_mul

/--
info: ObeliskV6.Bridges.SignedWords.lift_mul (a b : ObeliskV6.Cocycles.Z2xZ2.G) :
  (ObeliskV6.Bridges.SignedWords.W a).mul (ObeliskV6.Bridges.SignedWords.W b) =
    { s := ObeliskV6.Bridges.SignedWords.toBool (ObeliskV6.Bridges.SignedWords.omega a b),
      i := (ObeliskV6.Cocycles.Z2xZ2.add a b).snd, j := (ObeliskV6.Cocycles.Z2xZ2.add a b).fst }
-/
#guard_msgs in
#check ObeliskV6.Bridges.SignedWords.lift_mul

/--
info: def ObeliskV6.Bridges.SignedWords.d2 : (ObeliskV6.Cocycles.Z2xZ2.G → ObeliskV6.Cocycles.Z2xZ2.G → Int) →
  ObeliskV6.Cocycles.Z2xZ2.G → ObeliskV6.Cocycles.Z2xZ2.G → ObeliskV6.Cocycles.Z2xZ2.G → Int :=
fun (f : ObeliskV6.Cocycles.Z2xZ2.G → ObeliskV6.Cocycles.Z2xZ2.G → Int) (a b c : ObeliskV6.Cocycles.Z2xZ2.G) =>
  f b c - f (ObeliskV6.Cocycles.Z2xZ2.add a b) c + f a (ObeliskV6.Cocycles.Z2xZ2.add b c) - f a b
-/
#guard_msgs in
#print ObeliskV6.Bridges.SignedWords.d2

/--
info: 'ObeliskV6.Bridges.SignedWords.omega_cocycle' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.SignedWords.omega_cocycle

/--
info: ObeliskV6.Bridges.SignedWords.omega_cocycle :
  (ObeliskV6.Cocycles.Z2xZ2.allG.all fun (a : ObeliskV6.Cocycles.Z2xZ2.G) =>
      ObeliskV6.Cocycles.Z2xZ2.allG.all fun (b : ObeliskV6.Cocycles.Z2xZ2.G) =>
        ObeliskV6.Cocycles.Z2xZ2.allG.all fun (c : ObeliskV6.Cocycles.Z2xZ2.G) =>
          ObeliskV6.Bridges.SignedWords.d2 ObeliskV6.Bridges.SignedWords.omega a b c % 2 == 0) =
    true
-/
#guard_msgs in
#check ObeliskV6.Bridges.SignedWords.omega_cocycle

/--
info: 'ObeliskV6.Bridges.SignedWords.omega_not_coboundary_Q' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.SignedWords.omega_not_coboundary_Q

/--
info: ObeliskV6.Bridges.SignedWords.omega_not_coboundary_Q :
  ¬∃ (β : ObeliskV6.Cocycles.Z2xZ2.G → Rat),
      ∀ (a b : ObeliskV6.Cocycles.Z2xZ2.G),
        ∃ (m : Int),
          (↑(ObeliskV6.Bridges.SignedWords.omega a b) : Rat) / 2 - (β a + β b - β (ObeliskV6.Cocycles.Z2xZ2.add a b)) =
            (↑m : Rat)
-/
#guard_msgs in
#check ObeliskV6.Bridges.SignedWords.omega_not_coboundary_Q

/--
info: 'ObeliskV6.Bridges.SignedWords.lift_commutator' does not depend on any axioms
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.SignedWords.lift_commutator

/--
info: ObeliskV6.Bridges.SignedWords.lift_commutator :
  (ObeliskV6.Bridges.SignedWords.W (true, false)).mul (ObeliskV6.Bridges.SignedWords.W (false, true)) ≠
      (ObeliskV6.Bridges.SignedWords.W (false, true)).mul (ObeliskV6.Bridges.SignedWords.W (true, false)) ∧
    ((ObeliskV6.Bridges.SignedWords.W (true, false)).mul (ObeliskV6.Bridges.SignedWords.W (false, true))).i =
        ((ObeliskV6.Bridges.SignedWords.W (false, true)).mul (ObeliskV6.Bridges.SignedWords.W (true, false))).i ∧
      ((ObeliskV6.Bridges.SignedWords.W (true, false)).mul (ObeliskV6.Bridges.SignedWords.W (false, true))).j =
          ((ObeliskV6.Bridges.SignedWords.W (false, true)).mul (ObeliskV6.Bridges.SignedWords.W (true, false))).j ∧
        ObeliskV6.Bridges.SignedWords.W (true, false) = ObeliskV6.Forms.HarmonicQuadruple.wZ ∧
          ObeliskV6.Bridges.SignedWords.W (false, true) = ObeliskV6.Forms.HarmonicQuadruple.wX
-/
#guard_msgs in
#check ObeliskV6.Bridges.SignedWords.lift_commutator

/--
info: def ObeliskV6.Bridges.SignedWords.sigma : ObeliskV6.Cocycles.Z2xZ2.G → ObeliskV6.Cocycles.Z2xZ2.G → Int :=
fun (c d : ObeliskV6.Cocycles.Z2xZ2.G) => ObeliskV6.Cocycles.Z2xZ2.v c.snd * ObeliskV6.Cocycles.Z2xZ2.v d.snd
-/
#guard_msgs in
#print ObeliskV6.Bridges.SignedWords.sigma

/--
info: def ObeliskV6.Bridges.SignedWords.Y : ObeliskV6.Cocycles.Z2xZ2.G → ObeliskV6.Forms.HarmonicQuadruple.Word :=
fun (a : ObeliskV6.Cocycles.Z2xZ2.G) =>
  if a.snd = true then ObeliskV6.Forms.HarmonicQuadruple.wXZ else ObeliskV6.Forms.HarmonicQuadruple.Word.one
-/
#guard_msgs in
#print ObeliskV6.Bridges.SignedWords.Y

/--
info: 'ObeliskV6.Bridges.SignedWords.xz_lift_mul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.SignedWords.xz_lift_mul

/--
info: ObeliskV6.Bridges.SignedWords.xz_lift_mul (a b : ObeliskV6.Cocycles.Z2xZ2.G) :
  (ObeliskV6.Bridges.SignedWords.Y a).mul (ObeliskV6.Bridges.SignedWords.Y b) =
    { s := ObeliskV6.Bridges.SignedWords.toBool (ObeliskV6.Bridges.SignedWords.sigma a b), i := false, j := false }.mul
      (ObeliskV6.Bridges.SignedWords.Y (ObeliskV6.Cocycles.Z2xZ2.add a b))
-/
#guard_msgs in
#check ObeliskV6.Bridges.SignedWords.xz_lift_mul

/--
info: 'ObeliskV6.Bridges.SignedWords.pi_eq_cup' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.SignedWords.pi_eq_cup

/--
info: ObeliskV6.Bridges.SignedWords.pi_eq_cup (a b c d : ObeliskV6.Cocycles.Z2xZ2.G) :
  ObeliskV6.Cocycles.Z2xZ2.pi a b c d =
    ObeliskV6.Bridges.SignedWords.omega a b * ObeliskV6.Bridges.SignedWords.sigma c d
-/
#guard_msgs in
#check ObeliskV6.Bridges.SignedWords.pi_eq_cup

/--
info: def ObeliskV6.Bridges.SignedWords.toSym : ObeliskV6.Forms.HarmonicQuadruple.Word → Obelisk.MeridianSymmetry.Sym :=
fun (w : ObeliskV6.Forms.HarmonicQuadruple.Word) =>
  match w.s, w.i, w.j with
  | false, false, false => Obelisk.MeridianSymmetry.e
  | false, false, true => Obelisk.MeridianSymmetry.sy
  | false, true, false => Obelisk.MeridianSymmetry.s1
  | false, true, true => Obelisk.MeridianSymmetry.r
  | true, false, false => Obelisk.MeridianSymmetry.c
  | true, false, true => Obelisk.MeridianSymmetry.sx
  | true, true, false => Obelisk.MeridianSymmetry.s2
  | true, true, true => Obelisk.MeridianSymmetry.r3
-/
#guard_msgs in
#print ObeliskV6.Bridges.SignedWords.toSym

/--
info: 'ObeliskV6.Bridges.SignedWords.toSym_mul' does not depend on any axioms
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.SignedWords.toSym_mul

/--
info: ObeliskV6.Bridges.SignedWords.toSym_mul :
  (ObeliskV6.Forms.HarmonicQuadruple.allWords.all fun (w : ObeliskV6.Forms.HarmonicQuadruple.Word) =>
      ObeliskV6.Forms.HarmonicQuadruple.allWords.all fun (w' : ObeliskV6.Forms.HarmonicQuadruple.Word) =>
        ObeliskV6.Bridges.SignedWords.toSym (w.mul w') ==
          (ObeliskV6.Bridges.SignedWords.toSym w).mul (ObeliskV6.Bridges.SignedWords.toSym w')) =
    true
-/
#guard_msgs in
#check ObeliskV6.Bridges.SignedWords.toSym_mul

/--
info: 'ObeliskV6.Bridges.SignedWords.toSym_bijective' does not depend on any axioms
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.SignedWords.toSym_bijective

/--
info: ObeliskV6.Bridges.SignedWords.toSym_bijective :
  (List.map ObeliskV6.Bridges.SignedWords.toSym ObeliskV6.Forms.HarmonicQuadruple.allWords).Nodup ∧
    (Obelisk.MeridianSymmetry.elts.all fun (g : Obelisk.MeridianSymmetry.Sym) =>
        (List.map ObeliskV6.Bridges.SignedWords.toSym ObeliskV6.Forms.HarmonicQuadruple.allWords).any
          fun (h : Obelisk.MeridianSymmetry.Sym) => decide (h = g)) =
      true
-/
#guard_msgs in
#check ObeliskV6.Bridges.SignedWords.toSym_bijective

/--
info: 'ObeliskV6.Bridges.SignedWords.toSym_generators' does not depend on any axioms
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.SignedWords.toSym_generators

/--
info: ObeliskV6.Bridges.SignedWords.toSym_generators :
  ObeliskV6.Bridges.SignedWords.toSym ObeliskV6.Forms.HarmonicQuadruple.wX = Obelisk.MeridianSymmetry.s1 ∧
    ObeliskV6.Bridges.SignedWords.toSym ObeliskV6.Forms.HarmonicQuadruple.wZ = Obelisk.MeridianSymmetry.sy ∧
      ObeliskV6.Bridges.SignedWords.toSym ObeliskV6.Forms.HarmonicQuadruple.wXZ = Obelisk.MeridianSymmetry.r ∧
        ObeliskV6.Bridges.SignedWords.toSym { s := true, i := false, j := false } = Obelisk.MeridianSymmetry.c
-/
#guard_msgs in
#check ObeliskV6.Bridges.SignedWords.toSym_generators

/--
info: 'ObeliskV6.Bridges.SignedWords.act_matrix' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.SignedWords.act_matrix

/--
info: ObeliskV6.Bridges.SignedWords.act_matrix (w : ObeliskV6.Forms.HarmonicQuadruple.Word) (x y : Int) :
  Obelisk.MeridianSymmetry.act (ObeliskV6.Bridges.SignedWords.toSym w) { x := x, y := y } =
    { x := w.matrix.a * x + w.matrix.b * y, y := w.matrix.c * x + w.matrix.d * y }
-/
#guard_msgs in
#check ObeliskV6.Bridges.SignedWords.act_matrix

/--
info: def ObeliskV6.Bridges.SignedWords.chi : Nat → ObeliskV6.Forms.HarmonicQuadruple.Word → Int :=
fun (k : Nat) (w : ObeliskV6.Forms.HarmonicQuadruple.Word) =>
  if k = 4 then w.matrix.a + w.matrix.d
  else (if k % 2 = 1 ∧ w.i = true then -1 else 1) * if k / 2 % 2 = 1 ∧ w.j = true then -1 else 1
-/
#guard_msgs in
#print ObeliskV6.Bridges.SignedWords.chi

/--
info: def ObeliskV6.Bridges.SignedWords.fuseChi : Nat → Nat → ObeliskV6.Forms.HarmonicQuadruple.Word → Int :=
fun (i j : Nat) (w : ObeliskV6.Forms.HarmonicQuadruple.Word) =>
  (↑(ObeliskV6.Fusion.tyKlein.N i j 0) : Int) * ObeliskV6.Bridges.SignedWords.chi 0 w +
          (↑(ObeliskV6.Fusion.tyKlein.N i j 1) : Int) * ObeliskV6.Bridges.SignedWords.chi 1 w +
        (↑(ObeliskV6.Fusion.tyKlein.N i j 2) : Int) * ObeliskV6.Bridges.SignedWords.chi 2 w +
      (↑(ObeliskV6.Fusion.tyKlein.N i j 3) : Int) * ObeliskV6.Bridges.SignedWords.chi 3 w +
    (↑(ObeliskV6.Fusion.tyKlein.N i j 4) : Int) * ObeliskV6.Bridges.SignedWords.chi 4 w
-/
#guard_msgs in
#print ObeliskV6.Bridges.SignedWords.fuseChi

/--
info: 'ObeliskV6.Bridges.SignedWords.characters_fuse' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.SignedWords.characters_fuse

/--
info: ObeliskV6.Bridges.SignedWords.characters_fuse (w : ObeliskV6.Forms.HarmonicQuadruple.Word) (i : Nat) (hi : i < 5)
  (j : Nat) (hj : j < 5) :
  ObeliskV6.Bridges.SignedWords.chi i w * ObeliskV6.Bridges.SignedWords.chi j w =
    ObeliskV6.Bridges.SignedWords.fuseChi i j w
-/
#guard_msgs in
#check ObeliskV6.Bridges.SignedWords.characters_fuse

/--
info: 'ObeliskV6.Bridges.SignedWords.trace_one_is_dim' does not depend on any axioms
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.SignedWords.trace_one_is_dim

/--
info: ObeliskV6.Bridges.SignedWords.trace_one_is_dim :
  ObeliskV6.Bridges.SignedWords.chi 4 ObeliskV6.Forms.HarmonicQuadruple.Word.one = 2 ∧
    ObeliskV6.Fusion.tyKleinDim 4 = { a := 2, b := 0 }
-/
#guard_msgs in
#check ObeliskV6.Bridges.SignedWords.trace_one_is_dim

/--
info: 'ObeliskV6.Bridges.SignedWords.datum_klein_not_projective' does not depend on any axioms
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.SignedWords.datum_klein_not_projective

/--
info: ObeliskV6.Bridges.SignedWords.datum_klein_not_projective :
  List.map (fun (g : ObeliskV6.Cocycles.Z2xZ2.G) => ObeliskV6.Bridges.TwoCategoryDatum.toSym g)
        ObeliskV6.Cocycles.Z2xZ2.allG =
      [Obelisk.MeridianSymmetry.e, Obelisk.MeridianSymmetry.sy, Obelisk.MeridianSymmetry.sx,
        Obelisk.MeridianSymmetry.c] ∧
    [Obelisk.MeridianSymmetry.e, Obelisk.MeridianSymmetry.sy, Obelisk.MeridianSymmetry.sx, Obelisk.MeridianSymmetry.c] =
        List.map ObeliskV6.Bridges.SignedWords.toSym
          [ObeliskV6.Forms.HarmonicQuadruple.Word.one, ObeliskV6.Forms.HarmonicQuadruple.wZ,
            { s := true, i := false, j := true }, { s := true, i := false, j := false }] ∧
      (List.map (fun (w : ObeliskV6.Forms.HarmonicQuadruple.Word) => (w.i, w.j))
            [ObeliskV6.Forms.HarmonicQuadruple.Word.one, ObeliskV6.Forms.HarmonicQuadruple.wZ,
              { s := true, i := false, j := true }, { s := true, i := false, j := false }]).eraseDups =
        [(false, false), (false, true)]
-/
#guard_msgs in
#check ObeliskV6.Bridges.SignedWords.datum_klein_not_projective

/--
info: 'ObeliskV6.Bridges.SignedWords.boundary_angle_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.SignedWords.boundary_angle_iff

/--
info: ObeliskV6.Bridges.SignedWords.boundary_angle_iff (Q : ObeliskV6.Forms.BinaryForm.Form) :
  2 * (Q.pair { t := 1, x := 0, z := 0 } * Q.pair { t := 1, x := 0, z := 0 }) =
      Q.pair Q * { t := 1, x := 0, z := 0 }.pair { t := 1, x := 0, z := 0 } ↔
    Q.det = 0
-/
#guard_msgs in
#check ObeliskV6.Bridges.SignedWords.boundary_angle_iff

/--
info: 'ObeliskV6.Bridges.SignedWords.S_prod' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.SignedWords.S_prod

/--
info: ObeliskV6.Bridges.SignedWords.S_prod (n : Nat) (f g : Nat → Rat) :
  (ObeliskV6.Sums.S n fun (i : Nat) => ObeliskV6.Sums.S n fun (j : Nat) => f i * g j) =
    ObeliskV6.Sums.S n f * ObeliskV6.Sums.S n g
-/
#guard_msgs in
#check ObeliskV6.Bridges.SignedWords.S_prod

/--
info: 'ObeliskV6.Bridges.SignedWords.S_one' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.SignedWords.S_one

/--
info: ObeliskV6.Bridges.SignedWords.S_one (n : Nat) : (ObeliskV6.Sums.S n fun (x : Nat) => 1) = (↑n : Rat)
-/
#guard_msgs in
#check ObeliskV6.Bridges.SignedWords.S_one

/--
info: 'ObeliskV6.Bridges.SignedWords.S_delta' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.SignedWords.S_delta

/--
info: ObeliskV6.Bridges.SignedWords.S_delta (n : Nat) :
  (ObeliskV6.Sums.S n fun (i : Nat) =>
      ObeliskV6.Sums.S n fun (j : Nat) => (if i = j then 1 else 0) * if j = i then 1 else 0) =
    (↑n : Rat)
-/
#guard_msgs in
#check ObeliskV6.Bridges.SignedWords.S_delta

/--
info: 'ObeliskV6.Bridges.SignedWords.rank_one_angle' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.SignedWords.rank_one_angle

/--
info: ObeliskV6.Bridges.SignedWords.rank_one_angle (n : Nat) (lam : Rat) (vv : Nat → Rat) :
  have P := fun (i j : Nat) => lam * vv i * vv j;
  have Id := fun (i j : Nat) => if i = j then 1 else 0;
  have tr := ObeliskV6.Sums.S n fun (i : Nat) => P i i;
  have trP2 := ObeliskV6.Sums.S n fun (i : Nat) => ObeliskV6.Sums.S n fun (j : Nat) => P i j * P j i;
  have trI2 := ObeliskV6.Sums.S n fun (i : Nat) => ObeliskV6.Sums.S n fun (j : Nat) => Id i j * Id j i;
  trI2 = (↑n : Rat) ∧ trP2 = tr * tr ∧ (↑n : Rat) * (tr * tr) = trP2 * trI2
-/
#guard_msgs in
#check ObeliskV6.Bridges.SignedWords.rank_one_angle

/--
info: def ObeliskV6.Bridges.SignedWords.proj : Rat → Rat → ObeliskV6.Forms.HarmonicQuadruple.M2 Rat :=
fun (u v : Rat) =>
  { a := u * u / (u * u + v * v), b := u * v / (u * u + v * v), c := u * v / (u * u + v * v),
    d := v * v / (u * u + v * v) }
-/
#guard_msgs in
#print ObeliskV6.Bridges.SignedWords.proj

/--
info: def ObeliskV6.Bridges.SignedWords.trace : ObeliskV6.Forms.HarmonicQuadruple.M2 Rat → Rat :=
fun (M : ObeliskV6.Forms.HarmonicQuadruple.M2 Rat) => M.a + M.d
-/
#guard_msgs in
#print ObeliskV6.Bridges.SignedWords.trace

/--
info: def ObeliskV6.Bridges.SignedWords.omegaState : ObeliskV6.Forms.HarmonicQuadruple.M2 Rat :=
{ a := 1 / 2, b := 0, c := 0, d := 1 / 2 }
-/
#guard_msgs in
#print ObeliskV6.Bridges.SignedWords.omegaState

/--
info: 'ObeliskV6.Bridges.SignedWords.distinctions_unbiased' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.SignedWords.distinctions_unbiased

/--
info: ObeliskV6.Bridges.SignedWords.distinctions_unbiased :
  have isP := ObeliskV6.Bridges.SignedWords.proj 0 1;
  have isNot := ObeliskV6.Bridges.SignedWords.proj 1 0;
  have both := ObeliskV6.Bridges.SignedWords.proj 1 1;
  have neither := ObeliskV6.Bridges.SignedWords.proj (-1) 1;
  ObeliskV6.Bridges.SignedWords.trace (isP.mul both) = 1 / 2 ∧
    ObeliskV6.Bridges.SignedWords.trace (isP.mul neither) = 1 / 2 ∧
      ObeliskV6.Bridges.SignedWords.trace (isNot.mul both) = 1 / 2 ∧
        ObeliskV6.Bridges.SignedWords.trace (isNot.mul neither) = 1 / 2 ∧
          ObeliskV6.Bridges.SignedWords.trace (isP.mul isNot) = 0 ∧
            ObeliskV6.Bridges.SignedWords.trace (both.mul neither) = 0 ∧
              ObeliskV6.Bridges.SignedWords.trace (isP.mul ObeliskV6.Bridges.SignedWords.omegaState) = 1 / 2 ∧
                ObeliskV6.Bridges.SignedWords.trace (both.mul ObeliskV6.Bridges.SignedWords.omegaState) = 1 / 2
-/
#guard_msgs in
#check ObeliskV6.Bridges.SignedWords.distinctions_unbiased

/--
info: 'ObeliskV6.Bridges.SignedWords.angle_is_dimension' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.SignedWords.angle_is_dimension

/--
info: ObeliskV6.Bridges.SignedWords.angle_is_dimension :
  1 / 2 = 1 / (↑(ObeliskV6.Fusion.ty2.outcomes 2 2) : Rat) ∧
    1 / 3 = 1 / (↑(ObeliskV6.Fusion.ty3.outcomes 3 3) : Rat) ∧
      1 / 4 = 1 / (↑(ObeliskV6.Fusion.ty4.outcomes 4 4) : Rat) ∧
        1 / 5 = 1 / (↑(ObeliskV6.Fusion.ty5.outcomes 5 5) : Rat)
-/
#guard_msgs in
#check ObeliskV6.Bridges.SignedWords.angle_is_dimension

/-! ## ObeliskV6.Bridges.SignedWords — `core/ObeliskV6/Bridges/SignedWords.lean` -/

/--
info: 'ObeliskV6.Bridges.SignedWords.angle_matches_ty_number' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.SignedWords.angle_matches_ty_number

/--
info: ObeliskV6.Bridges.SignedWords.angle_matches_ty_number :
  1 / 2 = 1 / (↑(ObeliskV6.Fusion.ty2.outcomes 2 2) : Rat) ∧
    1 / 3 = 1 / (↑(ObeliskV6.Fusion.ty3.outcomes 3 3) : Rat) ∧
      1 / 4 = 1 / (↑(ObeliskV6.Fusion.ty4.outcomes 4 4) : Rat) ∧
        1 / 5 = 1 / (↑(ObeliskV6.Fusion.ty5.outcomes 5 5) : Rat)
-/
#guard_msgs in
#check ObeliskV6.Bridges.SignedWords.angle_matches_ty_number
