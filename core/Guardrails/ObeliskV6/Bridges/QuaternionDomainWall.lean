import ObeliskV6.Bridges.QuaternionDomainWall

/-! # Guard entries for `ObeliskV6.Bridges.QuaternionDomainWall`. See `Guardrails.lean` for the rules. -/

set_option pp.funBinderTypes true
set_option pp.coercions.types true

/-! ## ObeliskV6.Bridges.QuaternionDomainWall — `core/ObeliskV6/Bridges/QuaternionDomainWall.lean` -/

/--
info: def ObeliskV6.Bridges.QuaternionDomainWall.actF : Int × Int × Int × Int → Int × Int × Int × Int :=
fun (v : Int × Int × Int × Int) => (v.fst, v.snd.fst, -v.snd.snd.fst, -v.snd.snd.snd)
-/
#guard_msgs in
#print ObeliskV6.Bridges.QuaternionDomainWall.actF

/--
info: def ObeliskV6.Bridges.QuaternionDomainWall.actC : Int × Int × Int × Int → Int × Int × Int × Int :=
fun (v : Int × Int × Int × Int) => (v.fst, -v.snd.fst, v.snd.snd.fst, -v.snd.snd.snd)
-/
#guard_msgs in
#print ObeliskV6.Bridges.QuaternionDomainWall.actC

/--
info: def ObeliskV6.Bridges.QuaternionDomainWall.nappe : Int × Int × Int × Int → Int × Int × Int × Int :=
fun (v : Int × Int × Int × Int) => (-v.fst, -v.snd.fst, -v.snd.snd.fst, -v.snd.snd.snd)
-/
#guard_msgs in
#print ObeliskV6.Bridges.QuaternionDomainWall.nappe

/--
info: 'ObeliskV6.Bridges.QuaternionDomainWall.nappe_central' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.QuaternionDomainWall.nappe_central

/--
info: ObeliskV6.Bridges.QuaternionDomainWall.nappe_central (v : Int × Int × Int × Int) :
  ObeliskV6.Bridges.QuaternionDomainWall.nappe (ObeliskV6.Bridges.QuaternionDomainWall.actF v) =
      ObeliskV6.Bridges.QuaternionDomainWall.actF (ObeliskV6.Bridges.QuaternionDomainWall.nappe v) ∧
    ObeliskV6.Bridges.QuaternionDomainWall.nappe (ObeliskV6.Bridges.QuaternionDomainWall.actC v) =
        ObeliskV6.Bridges.QuaternionDomainWall.actC (ObeliskV6.Bridges.QuaternionDomainWall.nappe v) ∧
      ObeliskV6.Bridges.QuaternionDomainWall.nappe (ObeliskV6.Bridges.QuaternionDomainWall.nappe v) = v
-/
#guard_msgs in
#check ObeliskV6.Bridges.QuaternionDomainWall.nappe_central

/--
info: 'ObeliskV6.Bridges.QuaternionDomainWall.obstruction_residues' does not depend on any axioms
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.QuaternionDomainWall.obstruction_residues

/--
info: ObeliskV6.Bridges.QuaternionDomainWall.obstruction_residues :
  ObeliskV6.Cited.QuaternionEmbedding.classSign ObeliskV6.Cited.QuaternionEmbedding.obstruction = 1
-/
#guard_msgs in
#check ObeliskV6.Bridges.QuaternionDomainWall.obstruction_residues

/--
info: 'ObeliskV6.Bridges.QuaternionDomainWall.symbol_2t_nonzero' does not depend on any axioms
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.QuaternionDomainWall.symbol_2t_nonzero

/--
info: ObeliskV6.Bridges.QuaternionDomainWall.symbol_2t_nonzero :
  ObeliskV6.Cited.QuaternionEmbedding.classSign [(1, 0, 0, 1)] = -1
-/
#guard_msgs in
#check ObeliskV6.Bridges.QuaternionDomainWall.symbol_2t_nonzero

/--
info: 'ObeliskV6.Bridges.QuaternionDomainWall.field_gives_Q8' does not depend on any axioms
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.QuaternionDomainWall.field_gives_Q8

/--
info: ObeliskV6.Bridges.QuaternionDomainWall.field_gives_Q8 (isZero : List (Nat × Nat × Nat × Nat) → Prop) (hasQ8 : Prop)
  (hF : ObeliskV6.Cited.QuaternionEmbedding.FaddeevSymbols isZero)
  (hW : ObeliskV6.Cited.QuaternionEmbedding.WittQ8 isZero hasQ8) : hasQ8
-/
#guard_msgs in
#check ObeliskV6.Bridges.QuaternionDomainWall.field_gives_Q8

/--
info: 'ObeliskV6.Bridges.QuaternionDomainWall.slant_unique' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.QuaternionDomainWall.slant_unique

/--
info: ObeliskV6.Bridges.QuaternionDomainWall.slant_unique (p q r : ObeliskV6.Bridges.QuaternionClass.Q) :
  ObeliskV6.Bridges.QuaternionBoundaries.slant ObeliskV6.Bridges.QuaternionFourClass.om
          (ObeliskV6.Bridges.QuaternionBoundaries.emb 0 p) (ObeliskV6.Bridges.QuaternionBoundaries.emb 0 q)
          (ObeliskV6.Bridges.QuaternionBoundaries.emb 0 r) %
        2 =
      ObeliskV6.Bridges.QuaternionClass.c3 p q r % 2 ∧
    ObeliskV6.Bridges.QuaternionBoundaries.slant ObeliskV6.Bridges.QuaternionFourClass.xa3
          (ObeliskV6.Bridges.QuaternionBoundaries.emb 0 p) (ObeliskV6.Bridges.QuaternionBoundaries.emb 0 q)
          (ObeliskV6.Bridges.QuaternionBoundaries.emb 0 r) =
        0 ∧
      ObeliskV6.Bridges.QuaternionBoundaries.slant ObeliskV6.Bridges.QuaternionFourClass.ya3
          (ObeliskV6.Bridges.QuaternionBoundaries.emb 0 p) (ObeliskV6.Bridges.QuaternionBoundaries.emb 0 q)
          (ObeliskV6.Bridges.QuaternionBoundaries.emb 0 r) =
        0
-/
#guard_msgs in
#check ObeliskV6.Bridges.QuaternionDomainWall.slant_unique

/--
info: 'ObeliskV6.Bridges.QuaternionDomainWall.tt_central' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.QuaternionDomainWall.tt_central

/--
info: ObeliskV6.Bridges.QuaternionDomainWall.tt_central (g : ObeliskV6.Bridges.QuaternionFourClass.G) :
  ObeliskV6.Bridges.QuaternionFourClass.gmul ObeliskV6.Bridges.QuaternionFourClass.tt g =
    ObeliskV6.Bridges.QuaternionFourClass.gmul g ObeliskV6.Bridges.QuaternionFourClass.tt
-/
#guard_msgs in
#check ObeliskV6.Bridges.QuaternionDomainWall.tt_central

/--
info: 'ObeliskV6.Bridges.QuaternionDomainWall.emb_hom' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.QuaternionDomainWall.emb_hom

/--
info: ObeliskV6.Bridges.QuaternionDomainWall.emb_hom (p q : ObeliskV6.Bridges.QuaternionClass.Q) :
  ObeliskV6.Bridges.QuaternionFourClass.gmul (ObeliskV6.Bridges.QuaternionBoundaries.emb 0 p)
      (ObeliskV6.Bridges.QuaternionBoundaries.emb 0 q) =
    ObeliskV6.Bridges.QuaternionBoundaries.emb 0 (ObeliskV6.Bridges.QuaternionClass.mul p q)
-/
#guard_msgs in
#check ObeliskV6.Bridges.QuaternionDomainWall.emb_hom

/--
info: def ObeliskV6.Bridges.QuaternionDomainWall.slantQ : (ObeliskV6.Bridges.QuaternionFourClass.G →
    ObeliskV6.Bridges.QuaternionFourClass.G →
      ObeliskV6.Bridges.QuaternionFourClass.G → ObeliskV6.Bridges.QuaternionFourClass.G → Rat) →
  ObeliskV6.Bridges.QuaternionFourClass.G →
    ObeliskV6.Bridges.QuaternionFourClass.G → ObeliskV6.Bridges.QuaternionFourClass.G → Rat :=
fun
    (f :
      ObeliskV6.Bridges.QuaternionFourClass.G →
        ObeliskV6.Bridges.QuaternionFourClass.G →
          ObeliskV6.Bridges.QuaternionFourClass.G → ObeliskV6.Bridges.QuaternionFourClass.G → Rat)
    (p q r : ObeliskV6.Bridges.QuaternionFourClass.G) =>
  f ObeliskV6.Bridges.QuaternionFourClass.tt p q r - f p ObeliskV6.Bridges.QuaternionFourClass.tt q r +
      f p q ObeliskV6.Bridges.QuaternionFourClass.tt r -
    f p q r ObeliskV6.Bridges.QuaternionFourClass.tt
-/
#guard_msgs in
#print ObeliskV6.Bridges.QuaternionDomainWall.slantQ

/--
info: def ObeliskV6.Bridges.QuaternionDomainWall.islant : (ObeliskV6.Bridges.QuaternionFourClass.G →
    ObeliskV6.Bridges.QuaternionFourClass.G → ObeliskV6.Bridges.QuaternionFourClass.G → Rat) →
  ObeliskV6.Bridges.QuaternionFourClass.G → ObeliskV6.Bridges.QuaternionFourClass.G → Rat :=
fun
    (η :
      ObeliskV6.Bridges.QuaternionFourClass.G →
        ObeliskV6.Bridges.QuaternionFourClass.G → ObeliskV6.Bridges.QuaternionFourClass.G → Rat)
    (p q : ObeliskV6.Bridges.QuaternionFourClass.G) =>
  η ObeliskV6.Bridges.QuaternionFourClass.tt p q - η p ObeliskV6.Bridges.QuaternionFourClass.tt q +
    η p q ObeliskV6.Bridges.QuaternionFourClass.tt
-/
#guard_msgs in
#print ObeliskV6.Bridges.QuaternionDomainWall.islant

/--
info: 'ObeliskV6.Bridges.QuaternionDomainWall.slant_cob' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.QuaternionDomainWall.slant_cob

/--
info: ObeliskV6.Bridges.QuaternionDomainWall.slant_cob
  (η :
    ObeliskV6.Bridges.QuaternionFourClass.G →
      ObeliskV6.Bridges.QuaternionFourClass.G → ObeliskV6.Bridges.QuaternionFourClass.G → Rat)
  (p q r : ObeliskV6.Bridges.QuaternionFourClass.G) :
  ObeliskV6.Bridges.QuaternionDomainWall.slantQ
      (ObeliskV6.Cited.PointedMorita.cob3 ObeliskV6.Bridges.QuaternionFourClass.gmul η) p q r =
    -(ObeliskV6.Bridges.QuaternionDomainWall.islant η q r -
            ObeliskV6.Bridges.QuaternionDomainWall.islant η (ObeliskV6.Bridges.QuaternionFourClass.gmul p q) r +
          ObeliskV6.Bridges.QuaternionDomainWall.islant η p (ObeliskV6.Bridges.QuaternionFourClass.gmul q r) -
        ObeliskV6.Bridges.QuaternionDomainWall.islant η p q)
-/
#guard_msgs in
#check ObeliskV6.Bridges.QuaternionDomainWall.slant_cob

/--
info: def ObeliskV6.Bridges.QuaternionDomainWall.sp : (ObeliskV6.Bridges.QuaternionFourClass.G →
    ObeliskV6.Bridges.QuaternionFourClass.G →
      ObeliskV6.Bridges.QuaternionFourClass.G → ObeliskV6.Bridges.QuaternionFourClass.G → Rat) →
  Rat :=
fun
    (f :
      ObeliskV6.Bridges.QuaternionFourClass.G →
        ObeliskV6.Bridges.QuaternionFourClass.G →
          ObeliskV6.Bridges.QuaternionFourClass.G → ObeliskV6.Bridges.QuaternionFourClass.G → Rat) =>
  ObeliskV6.Bridges.QuaternionClass.pair3
    (fun (p q r : Fin 8) =>
      ObeliskV6.Bridges.QuaternionDomainWall.slantQ f (ObeliskV6.Bridges.QuaternionBoundaries.emb 0 p)
        (ObeliskV6.Bridges.QuaternionBoundaries.emb 0 q) (ObeliskV6.Bridges.QuaternionBoundaries.emb 0 r))
    ObeliskV6.Bridges.QuaternionClass.cyc
-/
#guard_msgs in
#print ObeliskV6.Bridges.QuaternionDomainWall.sp

/--
info: 'ObeliskV6.Bridges.QuaternionDomainWall.pair3_congr' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.QuaternionDomainWall.pair3_congr

/--
info: ObeliskV6.Bridges.QuaternionDomainWall.pair3_congr
  (f g :
    ObeliskV6.Bridges.QuaternionClass.Q →
      ObeliskV6.Bridges.QuaternionClass.Q → ObeliskV6.Bridges.QuaternionClass.Q → Rat)
  (h : ∀ (a b d : ObeliskV6.Bridges.QuaternionClass.Q), f a b d = g a b d)
  (c :
    List
      (Int ×
        ObeliskV6.Bridges.QuaternionClass.Q ×
          ObeliskV6.Bridges.QuaternionClass.Q × ObeliskV6.Bridges.QuaternionClass.Q)) :
  ObeliskV6.Bridges.QuaternionClass.pair3 f c = ObeliskV6.Bridges.QuaternionClass.pair3 g c
-/
#guard_msgs in
#check ObeliskV6.Bridges.QuaternionDomainWall.pair3_congr

/--
info: 'ObeliskV6.Bridges.QuaternionDomainWall.sp_cob' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.QuaternionDomainWall.sp_cob

/--
info: ObeliskV6.Bridges.QuaternionDomainWall.sp_cob
  (η :
    ObeliskV6.Bridges.QuaternionFourClass.G →
      ObeliskV6.Bridges.QuaternionFourClass.G → ObeliskV6.Bridges.QuaternionFourClass.G → Rat) :
  ObeliskV6.Bridges.QuaternionDomainWall.sp
      (ObeliskV6.Cited.PointedMorita.cob3 ObeliskV6.Bridges.QuaternionFourClass.gmul η) =
    0
-/
#guard_msgs in
#check ObeliskV6.Bridges.QuaternionDomainWall.sp_cob

/--
info: 'ObeliskV6.Bridges.QuaternionDomainWall.pair3_add' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.QuaternionDomainWall.pair3_add

/--
info: ObeliskV6.Bridges.QuaternionDomainWall.pair3_add
  (f g :
    ObeliskV6.Bridges.QuaternionClass.Q →
      ObeliskV6.Bridges.QuaternionClass.Q → ObeliskV6.Bridges.QuaternionClass.Q → Rat)
  (c :
    List
      (Int ×
        ObeliskV6.Bridges.QuaternionClass.Q ×
          ObeliskV6.Bridges.QuaternionClass.Q × ObeliskV6.Bridges.QuaternionClass.Q)) :
  ObeliskV6.Bridges.QuaternionClass.pair3 (fun (a b d : Fin 8) => f a b d + g a b d) c =
    ObeliskV6.Bridges.QuaternionClass.pair3 f c + ObeliskV6.Bridges.QuaternionClass.pair3 g c
-/
#guard_msgs in
#check ObeliskV6.Bridges.QuaternionDomainWall.pair3_add

/--
info: 'ObeliskV6.Bridges.QuaternionDomainWall.sp_add' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.QuaternionDomainWall.sp_add

/--
info: ObeliskV6.Bridges.QuaternionDomainWall.sp_add
  (f g :
    ObeliskV6.Bridges.QuaternionFourClass.G →
      ObeliskV6.Bridges.QuaternionFourClass.G →
        ObeliskV6.Bridges.QuaternionFourClass.G → ObeliskV6.Bridges.QuaternionFourClass.G → Rat) :
  (ObeliskV6.Bridges.QuaternionDomainWall.sp fun (a b d e : ObeliskV6.Bridges.QuaternionFourClass.G) =>
      f a b d e + g a b d e) =
    ObeliskV6.Bridges.QuaternionDomainWall.sp f + ObeliskV6.Bridges.QuaternionDomainWall.sp g
-/
#guard_msgs in
#check ObeliskV6.Bridges.QuaternionDomainWall.sp_add

/--
info: 'ObeliskV6.Bridges.QuaternionDomainWall.sp_int' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.QuaternionDomainWall.sp_int

/--
info: ObeliskV6.Bridges.QuaternionDomainWall.sp_int
  (f g :
    ObeliskV6.Bridges.QuaternionFourClass.G →
      ObeliskV6.Bridges.QuaternionFourClass.G →
        ObeliskV6.Bridges.QuaternionFourClass.G → ObeliskV6.Bridges.QuaternionFourClass.G → Rat)
  (h : ∀ (a b d e : ObeliskV6.Bridges.QuaternionFourClass.G), ∃ (m : Int), f a b d e - g a b d e = (↑m : Rat)) :
  ∃ (M : Int), ObeliskV6.Bridges.QuaternionDomainWall.sp f - ObeliskV6.Bridges.QuaternionDomainWall.sp g = (↑M : Rat)
-/
#guard_msgs in
#check ObeliskV6.Bridges.QuaternionDomainWall.sp_int

/--
info: 'ObeliskV6.Bridges.QuaternionDomainWall.sp_om' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.QuaternionDomainWall.sp_om

/--
info: ObeliskV6.Bridges.QuaternionDomainWall.sp_om :
  ∃ (N : Int),
    ObeliskV6.Bridges.QuaternionDomainWall.sp
        (ObeliskV6.Bridges.QuaternionFourClass.half4 ObeliskV6.Bridges.QuaternionFourClass.om) =
      -3 / 2 + (↑N : Rat)
-/
#guard_msgs in
#check ObeliskV6.Bridges.QuaternionDomainWall.sp_om

/--
info: 'ObeliskV6.Bridges.QuaternionDomainWall.not_int_of_three_halves' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.QuaternionDomainWall.not_int_of_three_halves

/--
info: ObeliskV6.Bridges.QuaternionDomainWall.not_int_of_three_halves (r : Rat) (M N : Int) (hr : r = -3 / 2 + (↑N : Rat))
  (hM : r = (↑M : Rat)) : False
-/
#guard_msgs in
#check ObeliskV6.Bridges.QuaternionDomainWall.not_int_of_three_halves

/--
info: 'ObeliskV6.Bridges.QuaternionDomainWall.forced_twist' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.QuaternionDomainWall.forced_twist

/--
info: ObeliskV6.Bridges.QuaternionDomainWall.forced_twist
  (hK :
    ObeliskV6.Cited.PointedMorita.SpannedBy3 ObeliskV6.Bridges.QuaternionFourClass.gmul
      (ObeliskV6.Bridges.QuaternionFourClass.half4 ObeliskV6.Bridges.QuaternionFourClass.om)
      (ObeliskV6.Bridges.QuaternionFourClass.half4 ObeliskV6.Bridges.QuaternionFourClass.xa3)
      (ObeliskV6.Bridges.QuaternionFourClass.half4 ObeliskV6.Bridges.QuaternionFourClass.ya3))
  (f :
    ObeliskV6.Bridges.QuaternionFourClass.G →
      ObeliskV6.Bridges.QuaternionFourClass.G →
        ObeliskV6.Bridges.QuaternionFourClass.G → ObeliskV6.Bridges.QuaternionFourClass.G → Rat)
  (hf : ObeliskV6.Cited.PointedMorita.CocycleQZ ObeliskV6.Bridges.QuaternionFourClass.gmul f)
  (hi :
    ObeliskV6.Cited.PointedMorita.TrivialOn ObeliskV6.Bridges.QuaternionFourClass.gmul
      ObeliskV6.Bridges.QuaternionFourClass.Mi f)
  (hj :
    ObeliskV6.Cited.PointedMorita.TrivialOn ObeliskV6.Bridges.QuaternionFourClass.gmul
      ObeliskV6.Bridges.QuaternionFourClass.Mj f)
  (hs : ∀ (M : Int), ObeliskV6.Bridges.QuaternionDomainWall.sp f ≠ (↑M : Rat)) :
  ObeliskV6.Cited.PointedMorita.TrivialOn ObeliskV6.Bridges.QuaternionFourClass.gmul
    ObeliskV6.Bridges.QuaternionFourClass.univ fun (g h k l : Fin 16) =>
    f g h k l - ObeliskV6.Bridges.QuaternionFourClass.half4 ObeliskV6.Bridges.QuaternionFourClass.om g h k l
-/
#guard_msgs in
#check ObeliskV6.Bridges.QuaternionDomainWall.forced_twist

/--
info: 'ObeliskV6.Bridges.QuaternionDomainWall.forced_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.QuaternionDomainWall.forced_zero

/--
info: ObeliskV6.Bridges.QuaternionDomainWall.forced_zero
  (hK :
    ObeliskV6.Cited.PointedMorita.SpannedBy3 ObeliskV6.Bridges.QuaternionFourClass.gmul
      (ObeliskV6.Bridges.QuaternionFourClass.half4 ObeliskV6.Bridges.QuaternionFourClass.om)
      (ObeliskV6.Bridges.QuaternionFourClass.half4 ObeliskV6.Bridges.QuaternionFourClass.xa3)
      (ObeliskV6.Bridges.QuaternionFourClass.half4 ObeliskV6.Bridges.QuaternionFourClass.ya3))
  (f :
    ObeliskV6.Bridges.QuaternionFourClass.G →
      ObeliskV6.Bridges.QuaternionFourClass.G →
        ObeliskV6.Bridges.QuaternionFourClass.G → ObeliskV6.Bridges.QuaternionFourClass.G → Rat)
  (hf : ObeliskV6.Cited.PointedMorita.CocycleQZ ObeliskV6.Bridges.QuaternionFourClass.gmul f)
  (hi :
    ObeliskV6.Cited.PointedMorita.TrivialOn ObeliskV6.Bridges.QuaternionFourClass.gmul
      ObeliskV6.Bridges.QuaternionFourClass.Mi f)
  (hj :
    ObeliskV6.Cited.PointedMorita.TrivialOn ObeliskV6.Bridges.QuaternionFourClass.gmul
      ObeliskV6.Bridges.QuaternionFourClass.Mj f)
  (hs : ∃ (M : Int), ObeliskV6.Bridges.QuaternionDomainWall.sp f = (↑M : Rat)) :
  ObeliskV6.Cited.PointedMorita.TrivialOn ObeliskV6.Bridges.QuaternionFourClass.gmul
    ObeliskV6.Bridges.QuaternionFourClass.univ f
-/
#guard_msgs in
#check ObeliskV6.Bridges.QuaternionDomainWall.forced_zero
