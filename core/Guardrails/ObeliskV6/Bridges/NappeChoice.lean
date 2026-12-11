import ObeliskV6.Bridges.NappeChoice

/-! # Guard entries for `ObeliskV6.Bridges.NappeChoice`. See `Guardrails.lean` for the rules. -/

set_option pp.funBinderTypes true
set_option pp.coercions.types true

/-! ## ObeliskV6.Bridges.NappeChoice — `core/ObeliskV6/Bridges/NappeChoice.lean` -/

/--
info: @[reducible] def ObeliskV6.Bridges.NappeChoice.V : Type :=
Int × Int × Int × Int
-/
#guard_msgs in
#print ObeliskV6.Bridges.NappeChoice.V

/--
info: def ObeliskV6.Bridges.NappeChoice.v0 : ObeliskV6.Bridges.NappeChoice.V :=
(1, 1, 1, 1)
-/
#guard_msgs in
#print ObeliskV6.Bridges.NappeChoice.v0

/--
info: 'ObeliskV6.Bridges.NappeChoice.squares' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.NappeChoice.squares

/--
info: ObeliskV6.Bridges.NappeChoice.squares (v : ObeliskV6.Bridges.NappeChoice.V) :
  ObeliskV6.Bridges.QuaternionDomainWall.actF (ObeliskV6.Bridges.QuaternionDomainWall.actF v) = v ∧
    ObeliskV6.Bridges.QuaternionDomainWall.actC (ObeliskV6.Bridges.QuaternionDomainWall.actC v) = v ∧
      ObeliskV6.Bridges.QuaternionDomainWall.nappe (ObeliskV6.Bridges.QuaternionDomainWall.nappe v) = v
-/
#guard_msgs in
#check ObeliskV6.Bridges.NappeChoice.squares

/--
info: 'ObeliskV6.Bridges.NappeChoice.commutes' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.NappeChoice.commutes

/--
info: ObeliskV6.Bridges.NappeChoice.commutes (v : ObeliskV6.Bridges.NappeChoice.V) :
  ObeliskV6.Bridges.QuaternionDomainWall.nappe (ObeliskV6.Bridges.QuaternionDomainWall.actF v) =
      ObeliskV6.Bridges.QuaternionDomainWall.actF (ObeliskV6.Bridges.QuaternionDomainWall.nappe v) ∧
    ObeliskV6.Bridges.QuaternionDomainWall.nappe (ObeliskV6.Bridges.QuaternionDomainWall.actC v) =
      ObeliskV6.Bridges.QuaternionDomainWall.actC (ObeliskV6.Bridges.QuaternionDomainWall.nappe v)
-/
#guard_msgs in
#check ObeliskV6.Bridges.NappeChoice.commutes

/--
info: 'ObeliskV6.Bridges.NappeChoice.eight_distinct' does not depend on any axioms
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.NappeChoice.eight_distinct

/--
info: ObeliskV6.Bridges.NappeChoice.eight_distinct :
  ObeliskV6.Bridges.NappeChoice.v0 = (1, 1, 1, 1) ∧
    ObeliskV6.Bridges.QuaternionDomainWall.actF ObeliskV6.Bridges.NappeChoice.v0 = (1, 1, -1, -1) ∧
      ObeliskV6.Bridges.QuaternionDomainWall.actC ObeliskV6.Bridges.NappeChoice.v0 = (1, -1, 1, -1) ∧
        ObeliskV6.Bridges.QuaternionDomainWall.actF
              (ObeliskV6.Bridges.QuaternionDomainWall.actC ObeliskV6.Bridges.NappeChoice.v0) =
            (1, -1, -1, 1) ∧
          ObeliskV6.Bridges.QuaternionDomainWall.nappe ObeliskV6.Bridges.NappeChoice.v0 = (-1, -1, -1, -1) ∧
            ObeliskV6.Bridges.QuaternionDomainWall.nappe
                  (ObeliskV6.Bridges.QuaternionDomainWall.actF ObeliskV6.Bridges.NappeChoice.v0) =
                (-1, -1, 1, 1) ∧
              ObeliskV6.Bridges.QuaternionDomainWall.nappe
                    (ObeliskV6.Bridges.QuaternionDomainWall.actC ObeliskV6.Bridges.NappeChoice.v0) =
                  (-1, 1, -1, 1) ∧
                ObeliskV6.Bridges.QuaternionDomainWall.nappe
                    (ObeliskV6.Bridges.QuaternionDomainWall.actF
                      (ObeliskV6.Bridges.QuaternionDomainWall.actC ObeliskV6.Bridges.NappeChoice.v0)) =
                  (-1, 1, 1, -1)
-/
#guard_msgs in
#check ObeliskV6.Bridges.NappeChoice.eight_distinct

/--
info: 'ObeliskV6.Bridges.NappeChoice.nappe_is_factor' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.NappeChoice.nappe_is_factor

/--
info: ObeliskV6.Bridges.NappeChoice.nappe_is_factor (v : ObeliskV6.Bridges.NappeChoice.V) :
  ObeliskV6.Bridges.QuaternionDomainWall.nappe (ObeliskV6.Bridges.QuaternionDomainWall.nappe v) = v ∧
    ObeliskV6.Bridges.QuaternionDomainWall.nappe (ObeliskV6.Bridges.QuaternionDomainWall.actF v) =
        ObeliskV6.Bridges.QuaternionDomainWall.actF (ObeliskV6.Bridges.QuaternionDomainWall.nappe v) ∧
      ObeliskV6.Bridges.QuaternionDomainWall.nappe (ObeliskV6.Bridges.QuaternionDomainWall.actC v) =
          ObeliskV6.Bridges.QuaternionDomainWall.actC (ObeliskV6.Bridges.QuaternionDomainWall.nappe v) ∧
        ObeliskV6.Bridges.QuaternionDomainWall.nappe ObeliskV6.Bridges.NappeChoice.v0 ≠
            ObeliskV6.Bridges.NappeChoice.v0 ∧
          ObeliskV6.Bridges.QuaternionDomainWall.nappe ObeliskV6.Bridges.NappeChoice.v0 ≠
              ObeliskV6.Bridges.QuaternionDomainWall.actF ObeliskV6.Bridges.NappeChoice.v0 ∧
            ObeliskV6.Bridges.QuaternionDomainWall.nappe ObeliskV6.Bridges.NappeChoice.v0 ≠
                ObeliskV6.Bridges.QuaternionDomainWall.actC ObeliskV6.Bridges.NappeChoice.v0 ∧
              ObeliskV6.Bridges.QuaternionDomainWall.nappe ObeliskV6.Bridges.NappeChoice.v0 ≠
                ObeliskV6.Bridges.QuaternionDomainWall.actF
                  (ObeliskV6.Bridges.QuaternionDomainWall.actC ObeliskV6.Bridges.NappeChoice.v0)
-/
#guard_msgs in
#check ObeliskV6.Bridges.NappeChoice.nappe_is_factor

/--
info: 'ObeliskV6.Bridges.NappeChoice.spin_minus_covers_identity' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.NappeChoice.spin_minus_covers_identity

/--
info: ObeliskV6.Bridges.NappeChoice.spin_minus_covers_identity :
  ObeliskV6.Bridges.ConeSign.bmul ObeliskV6.Bridges.ConeSign.Fhat ObeliskV6.Bridges.ConeSign.Fhat = (-1, 0) ∧
    ObeliskV6.Bridges.QuaternionDomainWall.nappe ObeliskV6.Bridges.NappeChoice.v0 ≠ ObeliskV6.Bridges.NappeChoice.v0
-/
#guard_msgs in
#check ObeliskV6.Bridges.NappeChoice.spin_minus_covers_identity

/--
info: def ObeliskV6.Bridges.NappeChoice.qMinus : ObeliskV6.Bridges.QuaternionClass.Q :=
⟨4, ObeliskV6.Bridges.NappeChoice.qMinus._proof_1⟩
-/
#guard_msgs in
#print ObeliskV6.Bridges.NappeChoice.qMinus

/--
info: def ObeliskV6.Bridges.NappeChoice.gMinus : ObeliskV6.Bridges.QuaternionFourClass.G :=
ObeliskV6.Bridges.QuaternionFourClass.ι ObeliskV6.Bridges.NappeChoice.qMinus
-/
#guard_msgs in
#print ObeliskV6.Bridges.NappeChoice.gMinus

/--
info: 'ObeliskV6.Bridges.NappeChoice.aa_iota' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.NappeChoice.aa_iota

/--
info: ObeliskV6.Bridges.NappeChoice.aa_iota (q : ObeliskV6.Bridges.QuaternionClass.Q) :
  ObeliskV6.Bridges.QuaternionFourClass.aa (ObeliskV6.Bridges.QuaternionFourClass.ι q) = 0
-/
#guard_msgs in
#check ObeliskV6.Bridges.NappeChoice.aa_iota

/--
info: 'ObeliskV6.Bridges.NappeChoice.aa_gMinus' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.NappeChoice.aa_gMinus

/--
info: ObeliskV6.Bridges.NappeChoice.aa_gMinus :
  ObeliskV6.Bridges.QuaternionFourClass.aa ObeliskV6.Bridges.NappeChoice.gMinus = 0
-/
#guard_msgs in
#check ObeliskV6.Bridges.NappeChoice.aa_gMinus

/--
info: def ObeliskV6.Bridges.NappeChoice.crossAt : ObeliskV6.Bridges.QuaternionFourClass.G →
  List
      (Int ×
        ObeliskV6.Bridges.QuaternionClass.Q ×
          ObeliskV6.Bridges.QuaternionClass.Q × ObeliskV6.Bridges.QuaternionClass.Q) →
    List
      (Int ×
        ObeliskV6.Bridges.QuaternionFourClass.G ×
          ObeliskV6.Bridges.QuaternionFourClass.G ×
            ObeliskV6.Bridges.QuaternionFourClass.G × ObeliskV6.Bridges.QuaternionFourClass.G) :=
fun (z : ObeliskV6.Bridges.QuaternionFourClass.G)
    (c :
      List
        (Int ×
          ObeliskV6.Bridges.QuaternionClass.Q ×
            ObeliskV6.Bridges.QuaternionClass.Q × ObeliskV6.Bridges.QuaternionClass.Q)) =>
  List.flatMap
    (fun
        (s :
          Int ×
            ObeliskV6.Bridges.QuaternionClass.Q ×
              ObeliskV6.Bridges.QuaternionClass.Q × ObeliskV6.Bridges.QuaternionClass.Q) =>
      have g := ObeliskV6.Bridges.QuaternionFourClass.ι s.snd.fst;
      have h := ObeliskV6.Bridges.QuaternionFourClass.ι s.snd.snd.fst;
      have k := ObeliskV6.Bridges.QuaternionFourClass.ι s.snd.snd.snd;
      [(-s.fst, z, g, h, k), (s.fst, g, z, h, k), (-s.fst, g, h, z, k), (s.fst, g, h, k, z)])
    c
-/
#guard_msgs in
#print ObeliskV6.Bridges.NappeChoice.crossAt

/--
info: 'ObeliskV6.Bridges.NappeChoice.aa_crossAt' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.NappeChoice.aa_crossAt

/--
info: ObeliskV6.Bridges.NappeChoice.aa_crossAt {z : ObeliskV6.Bridges.QuaternionFourClass.G}
  (hz : ObeliskV6.Bridges.QuaternionFourClass.aa z = 0)
  {c :
    List
      (Int ×
        ObeliskV6.Bridges.QuaternionClass.Q ×
          ObeliskV6.Bridges.QuaternionClass.Q × ObeliskV6.Bridges.QuaternionClass.Q)}
  {t :
    Int ×
      ObeliskV6.Bridges.QuaternionFourClass.G ×
        ObeliskV6.Bridges.QuaternionFourClass.G ×
          ObeliskV6.Bridges.QuaternionFourClass.G × ObeliskV6.Bridges.QuaternionFourClass.G}
  (ht : t ∈ ObeliskV6.Bridges.NappeChoice.crossAt z c) : ObeliskV6.Bridges.QuaternionFourClass.aa t.snd.snd.snd.snd = 0
-/
#guard_msgs in
#check ObeliskV6.Bridges.NappeChoice.aa_crossAt

/--
info: 'ObeliskV6.Bridges.NappeChoice.om_of_aa_zero' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.NappeChoice.om_of_aa_zero

/--
info: ObeliskV6.Bridges.NappeChoice.om_of_aa_zero {l : ObeliskV6.Bridges.QuaternionFourClass.G}
  (hl : ObeliskV6.Bridges.QuaternionFourClass.aa l = 0) (g h k : ObeliskV6.Bridges.QuaternionFourClass.G) :
  ObeliskV6.Bridges.QuaternionFourClass.om g h k l = 0
-/
#guard_msgs in
#check ObeliskV6.Bridges.NappeChoice.om_of_aa_zero

/--
info: 'ObeliskV6.Bridges.NappeChoice.int_mul_zero_div' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.NappeChoice.int_mul_zero_div

/--
info: ObeliskV6.Bridges.NappeChoice.int_mul_zero_div (n : Int) : (↑n : Rat) * ((↑0 : Rat) / 2) = 0
-/
#guard_msgs in
#check ObeliskV6.Bridges.NappeChoice.int_mul_zero_div

/--
info: 'ObeliskV6.Bridges.NappeChoice.pair4_of_om_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.NappeChoice.pair4_of_om_zero

/--
info: ObeliskV6.Bridges.NappeChoice.pair4_of_om_zero
  {c :
    List
      (Int ×
        ObeliskV6.Bridges.QuaternionFourClass.G ×
          ObeliskV6.Bridges.QuaternionFourClass.G ×
            ObeliskV6.Bridges.QuaternionFourClass.G × ObeliskV6.Bridges.QuaternionFourClass.G)}
  (h :
    ∀
      (t :
        Int ×
          ObeliskV6.Bridges.QuaternionFourClass.G ×
            ObeliskV6.Bridges.QuaternionFourClass.G ×
              ObeliskV6.Bridges.QuaternionFourClass.G × ObeliskV6.Bridges.QuaternionFourClass.G),
      t ∈ c →
        ObeliskV6.Bridges.QuaternionFourClass.om t.snd.fst t.snd.snd.fst t.snd.snd.snd.fst t.snd.snd.snd.snd = 0) :
  ObeliskV6.Bridges.QuaternionFourClass.pair4
      (ObeliskV6.Bridges.QuaternionFourClass.half4 ObeliskV6.Bridges.QuaternionFourClass.om) c =
    0
-/
#guard_msgs in
#check ObeliskV6.Bridges.NappeChoice.pair4_of_om_zero

/--
info: 'ObeliskV6.Bridges.NappeChoice.minus_circle_pairs' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.NappeChoice.minus_circle_pairs

/--
info: ObeliskV6.Bridges.NappeChoice.minus_circle_pairs :
  ObeliskV6.Bridges.QuaternionFourClass.pair4
      (ObeliskV6.Bridges.QuaternionFourClass.half4 ObeliskV6.Bridges.QuaternionFourClass.om)
      (ObeliskV6.Bridges.NappeChoice.crossAt ObeliskV6.Bridges.NappeChoice.gMinus
        ObeliskV6.Bridges.QuaternionClass.cyc) =
    0
-/
#guard_msgs in
#check ObeliskV6.Bridges.NappeChoice.minus_circle_pairs

/--
info: 'ObeliskV6.Bridges.NappeChoice.theories_differ' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.NappeChoice.theories_differ

/--
info: ObeliskV6.Bridges.NappeChoice.theories_differ :
  ObeliskV6.Bridges.QuaternionFourClass.pair4
        (ObeliskV6.Bridges.QuaternionFourClass.half4 ObeliskV6.Bridges.QuaternionFourClass.om)
        ObeliskV6.Bridges.QuaternionFourClass.C4 =
      -3 / 2 ∧
    ObeliskV6.Bridges.QuaternionFourClass.pair4
        (ObeliskV6.Bridges.QuaternionFourClass.half4 ObeliskV6.Bridges.QuaternionFourClass.om)
        (ObeliskV6.Bridges.NappeChoice.crossAt ObeliskV6.Bridges.NappeChoice.gMinus
          ObeliskV6.Bridges.QuaternionClass.cyc) =
      0
-/
#guard_msgs in
#check ObeliskV6.Bridges.NappeChoice.theories_differ

/--
info: def ObeliskV6.Bridges.NappeChoice.collapse : ObeliskV6.Bridges.QuaternionFourClass.G →
  ObeliskV6.Bridges.QuaternionClass.Q :=
fun (g : ObeliskV6.Bridges.QuaternionFourClass.G) =>
  ObeliskV6.Bridges.QuaternionClass.mul
    (if ObeliskV6.Bridges.QuaternionFourClass.aa g = 1 then ObeliskV6.Bridges.NappeChoice.qMinus else 0)
    (ObeliskV6.Bridges.QuaternionFourClass.pq g)
-/
#guard_msgs in
#print ObeliskV6.Bridges.NappeChoice.collapse

/--
info: 'ObeliskV6.Bridges.NappeChoice.collapse_hom' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.NappeChoice.collapse_hom

/--
info: ObeliskV6.Bridges.NappeChoice.collapse_hom (g h : ObeliskV6.Bridges.QuaternionFourClass.G) :
  ObeliskV6.Bridges.NappeChoice.collapse (ObeliskV6.Bridges.QuaternionFourClass.gmul g h) =
    ObeliskV6.Bridges.QuaternionClass.mul (ObeliskV6.Bridges.NappeChoice.collapse g)
      (ObeliskV6.Bridges.NappeChoice.collapse h)
-/
#guard_msgs in
#check ObeliskV6.Bridges.NappeChoice.collapse_hom

/--
info: 'ObeliskV6.Bridges.NappeChoice.collapse_nappe' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.NappeChoice.collapse_nappe

/--
info: ObeliskV6.Bridges.NappeChoice.collapse_nappe :
  ObeliskV6.Bridges.NappeChoice.collapse ObeliskV6.Bridges.QuaternionFourClass.tt = ObeliskV6.Bridges.NappeChoice.qMinus
-/
#guard_msgs in
#check ObeliskV6.Bridges.NappeChoice.collapse_nappe

/--
info: 'ObeliskV6.Bridges.NappeChoice.collapse_minus' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.NappeChoice.collapse_minus

/--
info: ObeliskV6.Bridges.NappeChoice.collapse_minus :
  ObeliskV6.Bridges.NappeChoice.collapse ObeliskV6.Bridges.NappeChoice.gMinus = ObeliskV6.Bridges.NappeChoice.qMinus
-/
#guard_msgs in
#check ObeliskV6.Bridges.NappeChoice.collapse_minus

/--
info: 'ObeliskV6.Bridges.NappeChoice.collapse_kernel' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.NappeChoice.collapse_kernel

/--
info: ObeliskV6.Bridges.NappeChoice.collapse_kernel :
  ObeliskV6.Bridges.NappeChoice.collapse
        (ObeliskV6.Bridges.QuaternionFourClass.gmul ObeliskV6.Bridges.QuaternionFourClass.tt
          ObeliskV6.Bridges.NappeChoice.gMinus) =
      0 ∧
    ObeliskV6.Bridges.QuaternionFourClass.gmul ObeliskV6.Bridges.QuaternionFourClass.tt
        ObeliskV6.Bridges.NappeChoice.gMinus ≠
      0
-/
#guard_msgs in
#check ObeliskV6.Bridges.NappeChoice.collapse_kernel

/--
info: 'ObeliskV6.Bridges.NappeChoice.collapse_surjective' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.NappeChoice.collapse_surjective

/--
info: ObeliskV6.Bridges.NappeChoice.collapse_surjective (q : ObeliskV6.Bridges.QuaternionClass.Q) :
  ∃ (g : ObeliskV6.Bridges.QuaternionFourClass.G), ObeliskV6.Bridges.NappeChoice.collapse g = q
-/
#guard_msgs in
#check ObeliskV6.Bridges.NappeChoice.collapse_surjective

/--
info: def ObeliskV6.Bridges.NappeChoice.centralInvolutions : List ObeliskV6.Bridges.QuaternionFourClass.G :=
List.filter
  (fun (g : ObeliskV6.Bridges.QuaternionFourClass.G) =>
    ObeliskV6.Bridges.QuaternionFourClass.gmul g g == 0 &&
      (List.finRange 16).all fun (h : Fin 16) =>
        ObeliskV6.Bridges.QuaternionFourClass.gmul g h == ObeliskV6.Bridges.QuaternionFourClass.gmul h g)
  (List.finRange 16)
-/
#guard_msgs in
#print ObeliskV6.Bridges.NappeChoice.centralInvolutions

/--
info: 'ObeliskV6.Bridges.NappeChoice.three_central_involutions' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.NappeChoice.three_central_involutions

/--
info: ObeliskV6.Bridges.NappeChoice.three_central_involutions :
  ObeliskV6.Bridges.NappeChoice.centralInvolutions = [0, 4, 8, 12]
-/
#guard_msgs in
#check ObeliskV6.Bridges.NappeChoice.three_central_involutions
