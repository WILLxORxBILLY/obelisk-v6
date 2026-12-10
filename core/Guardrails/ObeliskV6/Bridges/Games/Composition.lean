import ObeliskV6.Bridges.Games.Composition

/-! # Guard entries for `ObeliskV6.Bridges.Games.Composition`. See `Guardrails.lean` for the rules. -/

set_option pp.funBinderTypes true
set_option pp.coercions.types true

/-! ## ObeliskV6.Bridges.Games.Composition — `core/ObeliskV6/Bridges/Games/Composition.lean` -/

/--
info: def ObeliskV6.Bridges.Games.Composition.m : ObeliskV6.Forms.HarmonicQuadruple.M2 Rat →
  ObeliskV6.Forms.HarmonicQuadruple.M2 Rat → ObeliskV6.Forms.HarmonicQuadruple.M2 Rat :=
fun (P Q : ObeliskV6.Forms.HarmonicQuadruple.M2 Rat) => P.mul Q
-/
#guard_msgs in
#print ObeliskV6.Bridges.Games.Composition.m

/--
info: def ObeliskV6.Bridges.Games.Composition.ad : ObeliskV6.Forms.HarmonicQuadruple.M2 Rat →
  ObeliskV6.Forms.HarmonicQuadruple.M2 Rat → ObeliskV6.Forms.HarmonicQuadruple.M2 Rat :=
fun (P Q : ObeliskV6.Forms.HarmonicQuadruple.M2 Rat) =>
  { a := P.a + Q.a, b := P.b + Q.b, c := P.c + Q.c, d := P.d + Q.d }
-/
#guard_msgs in
#print ObeliskV6.Bridges.Games.Composition.ad

/--
info: def ObeliskV6.Bridges.Games.Composition.sc : Rat →
  ObeliskV6.Forms.HarmonicQuadruple.M2 Rat → ObeliskV6.Forms.HarmonicQuadruple.M2 Rat :=
fun (t : Rat) (P : ObeliskV6.Forms.HarmonicQuadruple.M2 Rat) =>
  { a := t * P.a, b := t * P.b, c := t * P.c, d := t * P.d }
-/
#guard_msgs in
#print ObeliskV6.Bridges.Games.Composition.sc

/--
info: def ObeliskV6.Bridges.Games.Composition.I2 : ObeliskV6.Forms.HarmonicQuadruple.M2 Rat :=
{ a := 1, b := 0, c := 0, d := 1 }
-/
#guard_msgs in
#print ObeliskV6.Bridges.Games.Composition.I2

/--
info: def ObeliskV6.Bridges.Games.Composition.br : ObeliskV6.Forms.HarmonicQuadruple.M2 Rat →
  ObeliskV6.Forms.HarmonicQuadruple.M2 Rat → ObeliskV6.Forms.HarmonicQuadruple.M2 Rat :=
fun (P Q : ObeliskV6.Forms.HarmonicQuadruple.M2 Rat) =>
  ObeliskV6.Bridges.Games.Composition.ad (ObeliskV6.Bridges.Games.Composition.m P Q)
    (ObeliskV6.Bridges.Games.Composition.sc (-1) (ObeliskV6.Bridges.Games.Composition.m Q P))
-/
#guard_msgs in
#print ObeliskV6.Bridges.Games.Composition.br

/--
info: 'ObeliskV6.Bridges.Games.Composition.group_commutator' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.Games.Composition.group_commutator

/--
info: ObeliskV6.Bridges.Games.Composition.group_commutator (A B : ObeliskV6.Forms.HarmonicQuadruple.M2 Rat) (t : Rat) :
  ObeliskV6.Bridges.Games.Composition.m
      (ObeliskV6.Bridges.Games.Composition.m
        (ObeliskV6.Bridges.Games.Composition.m
          (ObeliskV6.Bridges.Games.Composition.ad ObeliskV6.Bridges.Games.Composition.I2
            (ObeliskV6.Bridges.Games.Composition.sc t A))
          (ObeliskV6.Bridges.Games.Composition.ad ObeliskV6.Bridges.Games.Composition.I2
            (ObeliskV6.Bridges.Games.Composition.sc t B)))
        (ObeliskV6.Bridges.Games.Composition.ad ObeliskV6.Bridges.Games.Composition.I2
          (ObeliskV6.Bridges.Games.Composition.sc (-t) A)))
      (ObeliskV6.Bridges.Games.Composition.ad ObeliskV6.Bridges.Games.Composition.I2
        (ObeliskV6.Bridges.Games.Composition.sc (-t) B)) =
    ObeliskV6.Bridges.Games.Composition.ad
      (ObeliskV6.Bridges.Games.Composition.ad
        (ObeliskV6.Bridges.Games.Composition.ad ObeliskV6.Bridges.Games.Composition.I2
          (ObeliskV6.Bridges.Games.Composition.sc (t * t)
            (ObeliskV6.Bridges.Games.Composition.ad (ObeliskV6.Bridges.Games.Composition.br A B)
              (ObeliskV6.Bridges.Games.Composition.sc (-1)
                (ObeliskV6.Bridges.Games.Composition.ad (ObeliskV6.Bridges.Games.Composition.m A A)
                  (ObeliskV6.Bridges.Games.Composition.m B B))))))
        (ObeliskV6.Bridges.Games.Composition.sc (t * t * t)
          (ObeliskV6.Bridges.Games.Composition.ad
            (ObeliskV6.Bridges.Games.Composition.m (ObeliskV6.Bridges.Games.Composition.ad A B)
              (ObeliskV6.Bridges.Games.Composition.m A B))
            (ObeliskV6.Bridges.Games.Composition.sc (-1)
              (ObeliskV6.Bridges.Games.Composition.m (ObeliskV6.Bridges.Games.Composition.m A B)
                (ObeliskV6.Bridges.Games.Composition.ad A B))))))
      (ObeliskV6.Bridges.Games.Composition.sc (t * t * t * t)
        (ObeliskV6.Bridges.Games.Composition.m (ObeliskV6.Bridges.Games.Composition.m A B)
          (ObeliskV6.Bridges.Games.Composition.m A B)))
-/
#guard_msgs in
#check ObeliskV6.Bridges.Games.Composition.group_commutator

/--
info: def ObeliskV6.Bridges.Games.Composition.Xr : ObeliskV6.Forms.HarmonicQuadruple.M2 Rat :=
{ a := 0, b := 1, c := 1, d := 0 }
-/
#guard_msgs in
#print ObeliskV6.Bridges.Games.Composition.Xr

/--
info: def ObeliskV6.Bridges.Games.Composition.Zr : ObeliskV6.Forms.HarmonicQuadruple.M2 Rat :=
{ a := 1, b := 0, c := 0, d := -1 }
-/
#guard_msgs in
#print ObeliskV6.Bridges.Games.Composition.Zr

/--
info: 'ObeliskV6.Bridges.Games.Composition.exterior_compose_interior' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.Games.Composition.exterior_compose_interior

/--
info: ObeliskV6.Bridges.Games.Composition.exterior_compose_interior :
  ObeliskV6.Bridges.Games.Composition.m ObeliskV6.Bridges.Games.Composition.Xr ObeliskV6.Bridges.Games.Composition.Xr =
      ObeliskV6.Bridges.Games.Composition.I2 ∧
    ObeliskV6.Bridges.Games.Composition.m ObeliskV6.Bridges.Games.Composition.Zr
          ObeliskV6.Bridges.Games.Composition.Zr =
        ObeliskV6.Bridges.Games.Composition.I2 ∧
      ObeliskV6.Bridges.Games.Composition.br ObeliskV6.Bridges.Games.Composition.Xr
            ObeliskV6.Bridges.Games.Composition.Zr =
          ObeliskV6.Bridges.Games.Composition.sc 2
            (ObeliskV6.Bridges.Games.Composition.m ObeliskV6.Bridges.Games.Composition.Xr
              ObeliskV6.Bridges.Games.Composition.Zr) ∧
        ObeliskV6.Bridges.Games.Composition.m
            (ObeliskV6.Bridges.Games.Composition.br ObeliskV6.Bridges.Games.Composition.Xr
              ObeliskV6.Bridges.Games.Composition.Zr)
            (ObeliskV6.Bridges.Games.Composition.br ObeliskV6.Bridges.Games.Composition.Xr
              ObeliskV6.Bridges.Games.Composition.Zr) =
          ObeliskV6.Bridges.Games.Composition.sc (-4) ObeliskV6.Bridges.Games.Composition.I2
-/
#guard_msgs in
#check ObeliskV6.Bridges.Games.Composition.exterior_compose_interior

/--
info: 'ObeliskV6.Bridges.Games.Composition.rating_unique' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.Games.Composition.rating_unique

/--
info: ObeliskV6.Bridges.Games.Composition.rating_unique {S β : Type} [Lean.Grind.CommRing β] (r s : S → β)
  (h : ∀ (i j : S), r i - r j = s i - s j) (i0 i : S) : r i = s i + (r i0 - s i0)
-/
#guard_msgs in
#check ObeliskV6.Bridges.Games.Composition.rating_unique

/--
info: def ObeliskV6.Bridges.Games.Composition.Jr : ObeliskV6.Forms.HarmonicQuadruple.M2 Rat :=
{ a := 0, b := 1, c := -1, d := 0 }
-/
#guard_msgs in
#print ObeliskV6.Bridges.Games.Composition.Jr

/--
info: def ObeliskV6.Bridges.Games.Composition.Jinv : ObeliskV6.Forms.HarmonicQuadruple.M2 Rat :=
{ a := 0, b := -1, c := 1, d := 0 }
-/
#guard_msgs in
#print ObeliskV6.Bridges.Games.Composition.Jinv

/--
info: 'ObeliskV6.Bridges.Games.Composition.symmetries_commute' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.Games.Composition.symmetries_commute

/--
info: ObeliskV6.Bridges.Games.Composition.symmetries_commute (M : ObeliskV6.Forms.HarmonicQuadruple.M2 Rat) :
  ObeliskV6.Bridges.Games.Composition.m
      (ObeliskV6.Bridges.Games.Composition.m ObeliskV6.Bridges.Games.Composition.Xr
        (ObeliskV6.Bridges.Games.Composition.m
          (ObeliskV6.Bridges.Games.Composition.m ObeliskV6.Bridges.Games.Composition.Jr M)
          ObeliskV6.Bridges.Games.Composition.Jinv))
      ObeliskV6.Bridges.Games.Composition.Xr =
    ObeliskV6.Bridges.Games.Composition.m
      (ObeliskV6.Bridges.Games.Composition.m ObeliskV6.Bridges.Games.Composition.Jr
        (ObeliskV6.Bridges.Games.Composition.m
          (ObeliskV6.Bridges.Games.Composition.m ObeliskV6.Bridges.Games.Composition.Xr M)
          ObeliskV6.Bridges.Games.Composition.Xr))
      ObeliskV6.Bridges.Games.Composition.Jinv
-/
#guard_msgs in
#check ObeliskV6.Bridges.Games.Composition.symmetries_commute

/--
info: 'ObeliskV6.Bridges.Games.Composition.lifts_anticommute_XJ' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.Games.Composition.lifts_anticommute_XJ

/--
info: ObeliskV6.Bridges.Games.Composition.lifts_anticommute_XJ :
  ObeliskV6.Bridges.Games.Composition.m ObeliskV6.Bridges.Games.Composition.Xr ObeliskV6.Bridges.Games.Composition.Jr =
    ObeliskV6.Bridges.Games.Composition.sc (-1)
      (ObeliskV6.Bridges.Games.Composition.m ObeliskV6.Bridges.Games.Composition.Jr
        ObeliskV6.Bridges.Games.Composition.Xr)
-/
#guard_msgs in
#check ObeliskV6.Bridges.Games.Composition.lifts_anticommute_XJ

/--
info: def ObeliskV6.Bridges.Games.Composition.frame : Rat × Rat → Rat × Rat → Rat × Rat → Rat × Rat → Rat × Rat :=
fun (a b c v : Rat × Rat) =>
  (ObeliskV6.Forms.HarmonicQuadruple.bracket v a * ObeliskV6.Forms.HarmonicQuadruple.bracket c b,
    ObeliskV6.Forms.HarmonicQuadruple.bracket v b * ObeliskV6.Forms.HarmonicQuadruple.bracket c a)
-/
#guard_msgs in
#print ObeliskV6.Bridges.Games.Composition.frame

/--
info: def ObeliskV6.Bridges.Games.Composition.frameMat : Rat × Rat →
  Rat × Rat → Rat × Rat → ObeliskV6.Forms.HarmonicQuadruple.M2 Rat :=
fun (a b c : Rat × Rat) =>
  { a := ObeliskV6.Forms.HarmonicQuadruple.bracket c b * a.snd,
    b := -(ObeliskV6.Forms.HarmonicQuadruple.bracket c b * a.fst),
    c := ObeliskV6.Forms.HarmonicQuadruple.bracket c a * b.snd,
    d := -(ObeliskV6.Forms.HarmonicQuadruple.bracket c a * b.fst) }
-/
#guard_msgs in
#print ObeliskV6.Bridges.Games.Composition.frameMat

/--
info: 'ObeliskV6.Bridges.Games.Composition.frame_linear' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.Games.Composition.frame_linear

/--
info: ObeliskV6.Bridges.Games.Composition.frame_linear (a b c v : Rat × Rat) :
  ObeliskV6.Bridges.Games.Composition.frame a b c v =
    ObeliskV6.Forms.HarmonicQuadruple.apply (ObeliskV6.Bridges.Games.Composition.frameMat a b c) v
-/
#guard_msgs in
#check ObeliskV6.Bridges.Games.Composition.frame_linear

/--
info: 'ObeliskV6.Bridges.Games.Composition.frame_det' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.Games.Composition.frame_det

/--
info: ObeliskV6.Bridges.Games.Composition.frame_det (a b c : Rat × Rat) :
  ObeliskV6.Forms.HarmonicQuadruple.det (ObeliskV6.Bridges.Games.Composition.frameMat a b c) =
    ObeliskV6.Forms.HarmonicQuadruple.bracket c b * ObeliskV6.Forms.HarmonicQuadruple.bracket c a *
      ObeliskV6.Forms.HarmonicQuadruple.bracket a b
-/
#guard_msgs in
#check ObeliskV6.Bridges.Games.Composition.frame_det

/--
info: 'ObeliskV6.Bridges.Games.Composition.frame_a' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.Games.Composition.frame_a

/--
info: ObeliskV6.Bridges.Games.Composition.frame_a (a b c : Rat × Rat) :
  ObeliskV6.Forms.HarmonicQuadruple.Same (ObeliskV6.Bridges.Games.Composition.frame a b c a)
    ObeliskV6.Forms.HarmonicQuadruple.zero
-/
#guard_msgs in
#check ObeliskV6.Bridges.Games.Composition.frame_a

/--
info: 'ObeliskV6.Bridges.Games.Composition.frame_b' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.Games.Composition.frame_b

/--
info: ObeliskV6.Bridges.Games.Composition.frame_b (a b c : Rat × Rat) :
  ObeliskV6.Forms.HarmonicQuadruple.Same (ObeliskV6.Bridges.Games.Composition.frame a b c b)
    ObeliskV6.Forms.HarmonicQuadruple.infty
-/
#guard_msgs in
#check ObeliskV6.Bridges.Games.Composition.frame_b

/--
info: 'ObeliskV6.Bridges.Games.Composition.frame_c' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.Games.Composition.frame_c

/--
info: ObeliskV6.Bridges.Games.Composition.frame_c (a b c : Rat × Rat) :
  ObeliskV6.Forms.HarmonicQuadruple.Same (ObeliskV6.Bridges.Games.Composition.frame a b c c)
    ObeliskV6.Forms.HarmonicQuadruple.one
-/
#guard_msgs in
#check ObeliskV6.Bridges.Games.Composition.frame_c

/--
info: 'ObeliskV6.Bridges.Games.Composition.frame_d' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.Games.Composition.frame_d

/--
info: ObeliskV6.Bridges.Games.Composition.frame_d (a b c d : Rat × Rat) :
  ObeliskV6.Bridges.Games.Composition.frame a b c d =
    (ObeliskV6.Bridges.Games.CrossRatio.crossDen a b c d, ObeliskV6.Bridges.Games.CrossRatio.crossNum a b c d)
-/
#guard_msgs in
#check ObeliskV6.Bridges.Games.Composition.frame_d

/--
info: 'ObeliskV6.Bridges.Games.Composition.same_frame_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.Games.Composition.same_frame_iff

/--
info: ObeliskV6.Bridges.Games.Composition.same_frame_iff (a b c d a' b' c' d' : Rat × Rat) :
  ObeliskV6.Forms.HarmonicQuadruple.Same (ObeliskV6.Bridges.Games.Composition.frame a b c d)
      (ObeliskV6.Bridges.Games.Composition.frame a' b' c' d') ↔
    ObeliskV6.Bridges.Games.CrossRatio.crossDen a b c d * ObeliskV6.Bridges.Games.CrossRatio.crossNum a' b' c' d' =
      ObeliskV6.Bridges.Games.CrossRatio.crossNum a b c d * ObeliskV6.Bridges.Games.CrossRatio.crossDen a' b' c' d'
-/
#guard_msgs in
#check ObeliskV6.Bridges.Games.Composition.same_frame_iff
