import ObeliskV6.Forms.PortCrossRatio

/-! # Guard entries for `ObeliskV6.Forms.PortCrossRatio`. See `Guardrails.lean` for the rules. -/

set_option pp.funBinderTypes true
set_option pp.coercions.types true

/-! ## ObeliskV6.Forms.PortCrossRatio — `ObeliskV6/Forms/PortCrossRatio.lean` -/

/--
info: 'ObeliskV6.Forms.PortCrossRatio.mul_ne' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.PortCrossRatio.mul_ne

/--
info: ObeliskV6.Forms.PortCrossRatio.mul_ne {a b : Rat} (ha : a ≠ 0) (hb : b ≠ 0) : a * b ≠ 0
-/
#guard_msgs in
#check ObeliskV6.Forms.PortCrossRatio.mul_ne

/--
info: def ObeliskV6.Forms.PortCrossRatio.portElt : Rat × Rat → Rat × Rat → ObeliskV6.Forms.Traceless.Traceless :=
fun (P Q : Rat × Rat) => { a := (P.fst * Q.snd + P.snd * Q.fst) / 2, b := -(P.fst * Q.fst), c := P.snd * Q.snd }
-/
#guard_msgs in
#print ObeliskV6.Forms.PortCrossRatio.portElt

/--
info: 'ObeliskV6.Forms.PortCrossRatio.fixPoly_portElt' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.PortCrossRatio.fixPoly_portElt

/--
info: ObeliskV6.Forms.PortCrossRatio.fixPoly_portElt (P Q : Rat × Rat) (u w : Rat) :
  (ObeliskV6.Forms.PortCrossRatio.portElt P Q).fixPoly u w =
    ObeliskV6.Forms.HarmonicQuadruple.bracket P (u, w) * ObeliskV6.Forms.HarmonicQuadruple.bracket Q (u, w)
-/
#guard_msgs in
#check ObeliskV6.Forms.PortCrossRatio.fixPoly_portElt

/--
info: 'ObeliskV6.Forms.PortCrossRatio.portElt_symm' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.PortCrossRatio.portElt_symm

/--
info: ObeliskV6.Forms.PortCrossRatio.portElt_symm (P Q : Rat × Rat) :
  ObeliskV6.Forms.PortCrossRatio.portElt P Q = ObeliskV6.Forms.PortCrossRatio.portElt Q P
-/
#guard_msgs in
#check ObeliskV6.Forms.PortCrossRatio.portElt_symm

/--
info: 'ObeliskV6.Forms.PortCrossRatio.sq_portElt' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.PortCrossRatio.sq_portElt

/--
info: ObeliskV6.Forms.PortCrossRatio.sq_portElt (P Q : Rat × Rat) :
  (ObeliskV6.Forms.PortCrossRatio.portElt P Q).sq =
    ObeliskV6.Forms.HarmonicQuadruple.bracket P Q * ObeliskV6.Forms.HarmonicQuadruple.bracket P Q / 4
-/
#guard_msgs in
#check ObeliskV6.Forms.PortCrossRatio.sq_portElt

/--
info: 'ObeliskV6.Forms.PortCrossRatio.ports_portElt' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.PortCrossRatio.ports_portElt

/--
info: ObeliskV6.Forms.PortCrossRatio.ports_portElt (P Q : Rat × Rat) (u w : Rat) :
  (ObeliskV6.Forms.PortCrossRatio.portElt P Q).fixPoly u w = 0 ↔
    ObeliskV6.Forms.HarmonicQuadruple.bracket P (u, w) = 0 ∨ ObeliskV6.Forms.HarmonicQuadruple.bracket Q (u, w) = 0
-/
#guard_msgs in
#check ObeliskV6.Forms.PortCrossRatio.ports_portElt

/--
info: 'ObeliskV6.Forms.PortCrossRatio.portElt_exterior_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.PortCrossRatio.portElt_exterior_iff

/--
info: ObeliskV6.Forms.PortCrossRatio.portElt_exterior_iff (P Q : Rat × Rat) :
  ObeliskV6.Forms.SharedPort.Exterior (ObeliskV6.Forms.PortCrossRatio.portElt P Q) ↔
    ObeliskV6.Forms.HarmonicQuadruple.bracket P Q ≠ 0
-/
#guard_msgs in
#check ObeliskV6.Forms.PortCrossRatio.portElt_exterior_iff

/--
info: 'ObeliskV6.Forms.PortCrossRatio.portElt_boundary' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.PortCrossRatio.portElt_boundary

/--
info: ObeliskV6.Forms.PortCrossRatio.portElt_boundary (P : Rat × Rat) (hP : P.fst ≠ 0 ∨ P.snd ≠ 0) :
  (ObeliskV6.Forms.PortCrossRatio.portElt P P).sq = 0 ∧
    ObeliskV6.Forms.PortCrossRatio.portElt P P ≠ ObeliskV6.Forms.Traceless.Traceless.zero
-/
#guard_msgs in
#check ObeliskV6.Forms.PortCrossRatio.portElt_boundary

/--
info: 'ObeliskV6.Forms.PortCrossRatio.eq_of_fixPoly' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.PortCrossRatio.eq_of_fixPoly

/--
info: ObeliskV6.Forms.PortCrossRatio.eq_of_fixPoly (A B : ObeliskV6.Forms.Traceless.Traceless)
  (h : ∀ (u w : Rat), A.fixPoly u w = B.fixPoly u w) : A = B
-/
#guard_msgs in
#check ObeliskV6.Forms.PortCrossRatio.eq_of_fixPoly

/--
info: 'ObeliskV6.Forms.PortCrossRatio.exterior_is_portElt' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.PortCrossRatio.exterior_is_portElt

/--
info: ObeliskV6.Forms.PortCrossRatio.exterior_is_portElt (A : ObeliskV6.Forms.Traceless.Traceless)
  (hA : ObeliskV6.Forms.SharedPort.Exterior A) (u w : Rat) (hp : ObeliskV6.Forms.SharedPort.Port A u w) :
  ∃ (Q : Rat × Rat),
    A = ObeliskV6.Forms.PortCrossRatio.portElt (u, w) Q ∧ ObeliskV6.Forms.HarmonicQuadruple.bracket (u, w) Q ≠ 0
-/
#guard_msgs in
#check ObeliskV6.Forms.PortCrossRatio.exterior_is_portElt

/--
info: 'ObeliskV6.Forms.PortCrossRatio.same_trans' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.PortCrossRatio.same_trans

/--
info: ObeliskV6.Forms.PortCrossRatio.same_trans (P Q : Rat × Rat) (u w : Rat) (hv : u ≠ 0 ∨ w ≠ 0)
  (h1 : ObeliskV6.Forms.HarmonicQuadruple.bracket P (u, w) = 0)
  (h2 : ObeliskV6.Forms.HarmonicQuadruple.bracket Q (u, w) = 0) : ObeliskV6.Forms.HarmonicQuadruple.bracket P Q = 0
-/
#guard_msgs in
#check ObeliskV6.Forms.PortCrossRatio.same_trans

/--
info: 'ObeliskV6.Forms.PortCrossRatio.bracket_anti' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.PortCrossRatio.bracket_anti

/--
info: ObeliskV6.Forms.PortCrossRatio.bracket_anti (P Q : Rat × Rat) :
  ObeliskV6.Forms.HarmonicQuadruple.bracket Q P = -ObeliskV6.Forms.HarmonicQuadruple.bracket P Q
-/
#guard_msgs in
#check ObeliskV6.Forms.PortCrossRatio.bracket_anti

/--
info: def ObeliskV6.Forms.PortCrossRatio.smul2 : Rat →
  ObeliskV6.Forms.Traceless.Traceless → ObeliskV6.Forms.Traceless.Traceless :=
fun (k : Rat) (A : ObeliskV6.Forms.Traceless.Traceless) => { a := k * A.a, b := k * A.b, c := k * A.c }
-/
#guard_msgs in
#print ObeliskV6.Forms.PortCrossRatio.smul2

/--
info: 'ObeliskV6.Forms.PortCrossRatio.fixPoly_smul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.PortCrossRatio.fixPoly_smul

/--
info: ObeliskV6.Forms.PortCrossRatio.fixPoly_smul (k : Rat) (A : ObeliskV6.Forms.Traceless.Traceless) (u w : Rat) :
  (ObeliskV6.Forms.PortCrossRatio.smul2 k A).fixPoly u w = k * A.fixPoly u w
-/
#guard_msgs in
#check ObeliskV6.Forms.PortCrossRatio.fixPoly_smul

/--
info: 'ObeliskV6.Forms.PortCrossRatio.multiple_of_same' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.PortCrossRatio.multiple_of_same

/--
info: ObeliskV6.Forms.PortCrossRatio.multiple_of_same (P P' : Rat × Rat) (hP : P.fst ≠ 0 ∨ P.snd ≠ 0)
  (h : ObeliskV6.Forms.HarmonicQuadruple.bracket P P' = 0) : ∃ (μ : Rat), P' = (μ * P.fst, μ * P.snd)
-/
#guard_msgs in
#check ObeliskV6.Forms.PortCrossRatio.multiple_of_same

/--
info: 'ObeliskV6.Forms.PortCrossRatio.portElt_scale' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.PortCrossRatio.portElt_scale

/--
info: ObeliskV6.Forms.PortCrossRatio.portElt_scale (μ ν : Rat) (P Q : Rat × Rat) :
  ObeliskV6.Forms.PortCrossRatio.portElt (μ * P.fst, μ * P.snd) (ν * Q.fst, ν * Q.snd) =
    ObeliskV6.Forms.PortCrossRatio.smul2 (μ * ν) (ObeliskV6.Forms.PortCrossRatio.portElt P Q)
-/
#guard_msgs in
#check ObeliskV6.Forms.PortCrossRatio.portElt_scale

/--
info: def ObeliskV6.Forms.PortCrossRatio.SamePair : Rat × Rat → Rat × Rat → Rat × Rat → Rat × Rat → Prop :=
fun (P Q P' Q' : Rat × Rat) =>
  ObeliskV6.Forms.HarmonicQuadruple.bracket P P' = 0 ∧ ObeliskV6.Forms.HarmonicQuadruple.bracket Q Q' = 0 ∨
    ObeliskV6.Forms.HarmonicQuadruple.bracket P Q' = 0 ∧ ObeliskV6.Forms.HarmonicQuadruple.bracket Q P' = 0
-/
#guard_msgs in
#print ObeliskV6.Forms.PortCrossRatio.SamePair

/--
info: 'ObeliskV6.Forms.PortCrossRatio.portElt_proportional_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.PortCrossRatio.portElt_proportional_iff

/--
info: ObeliskV6.Forms.PortCrossRatio.portElt_proportional_iff (P Q P' Q' : Rat × Rat) (hP : P.fst ≠ 0 ∨ P.snd ≠ 0)
  (hQ : Q.fst ≠ 0 ∨ Q.snd ≠ 0) (hP' : P'.fst ≠ 0 ∨ P'.snd ≠ 0) (hQ' : Q'.fst ≠ 0 ∨ Q'.snd ≠ 0)
  (hPQ : ObeliskV6.Forms.HarmonicQuadruple.bracket P Q ≠ 0)
  (hPQ' : ObeliskV6.Forms.HarmonicQuadruple.bracket P' Q' ≠ 0) :
  (∃ (κ : Rat),
      κ ≠ 0 ∧
        ObeliskV6.Forms.PortCrossRatio.portElt P' Q' =
          ObeliskV6.Forms.PortCrossRatio.smul2 κ (ObeliskV6.Forms.PortCrossRatio.portElt P Q)) ↔
    ObeliskV6.Forms.PortCrossRatio.SamePair P Q P' Q'
-/
#guard_msgs in
#check ObeliskV6.Forms.PortCrossRatio.portElt_proportional_iff

/--
info: 'ObeliskV6.Forms.PortCrossRatio.share_iff_member' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.PortCrossRatio.share_iff_member

/--
info: ObeliskV6.Forms.PortCrossRatio.share_iff_member (P Q R S : Rat × Rat) (u w : Rat) :
  (ObeliskV6.Forms.PortCrossRatio.portElt P Q).fixPoly u w = 0 ∧
      (ObeliskV6.Forms.PortCrossRatio.portElt R S).fixPoly u w = 0 ↔
    (ObeliskV6.Forms.HarmonicQuadruple.bracket P (u, w) = 0 ∨ ObeliskV6.Forms.HarmonicQuadruple.bracket Q (u, w) = 0) ∧
      (ObeliskV6.Forms.HarmonicQuadruple.bracket R (u, w) = 0 ∨ ObeliskV6.Forms.HarmonicQuadruple.bracket S (u, w) = 0)
-/
#guard_msgs in
#check ObeliskV6.Forms.PortCrossRatio.share_iff_member

/--
info: def ObeliskV6.Forms.PortCrossRatio.Zt : ObeliskV6.Forms.Traceless.Traceless :=
{ a := 1, b := 0, c := 0 }
-/
#guard_msgs in
#print ObeliskV6.Forms.PortCrossRatio.Zt

/--
info: def ObeliskV6.Forms.PortCrossRatio.Xt : ObeliskV6.Forms.Traceless.Traceless :=
{ a := 0, b := 1, c := 1 }
-/
#guard_msgs in
#print ObeliskV6.Forms.PortCrossRatio.Xt

/--
info: 'ObeliskV6.Forms.PortCrossRatio.Zt_matrix' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.PortCrossRatio.Zt_matrix

/--
info: ObeliskV6.Forms.PortCrossRatio.Zt_matrix :
  ObeliskV6.Forms.PortCrossRatio.Zt.matrix = ObeliskV6.Forms.HarmonicQuadruple.toRat ObeliskV6.Forms.HarmonicQuadruple.Z
-/
#guard_msgs in
#check ObeliskV6.Forms.PortCrossRatio.Zt_matrix

/--
info: 'ObeliskV6.Forms.PortCrossRatio.Xt_matrix' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.PortCrossRatio.Xt_matrix

/--
info: ObeliskV6.Forms.PortCrossRatio.Xt_matrix :
  ObeliskV6.Forms.PortCrossRatio.Xt.matrix = ObeliskV6.Forms.HarmonicQuadruple.toRat ObeliskV6.Forms.HarmonicQuadruple.X
-/
#guard_msgs in
#check ObeliskV6.Forms.PortCrossRatio.Xt_matrix

/--
info: 'ObeliskV6.Forms.PortCrossRatio.X_Z_exterior' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.PortCrossRatio.X_Z_exterior

/--
info: ObeliskV6.Forms.PortCrossRatio.X_Z_exterior :
  ObeliskV6.Forms.PortCrossRatio.Zt.sq = 1 ∧ ObeliskV6.Forms.PortCrossRatio.Xt.sq = 1
-/
#guard_msgs in
#check ObeliskV6.Forms.PortCrossRatio.X_Z_exterior

/--
info: 'ObeliskV6.Forms.PortCrossRatio.ports_Z' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.PortCrossRatio.ports_Z

/--
info: ObeliskV6.Forms.PortCrossRatio.ports_Z (u w : Rat) :
  ObeliskV6.Forms.PortCrossRatio.Zt.fixPoly u w = 0 ↔
    ObeliskV6.Forms.HarmonicQuadruple.bracket ObeliskV6.Forms.HarmonicQuadruple.zero (u, w) = 0 ∨
      ObeliskV6.Forms.HarmonicQuadruple.bracket ObeliskV6.Forms.HarmonicQuadruple.infty (u, w) = 0
-/
#guard_msgs in
#check ObeliskV6.Forms.PortCrossRatio.ports_Z

/--
info: 'ObeliskV6.Forms.PortCrossRatio.ports_X' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.PortCrossRatio.ports_X

/--
info: ObeliskV6.Forms.PortCrossRatio.ports_X (u w : Rat) :
  ObeliskV6.Forms.PortCrossRatio.Xt.fixPoly u w = 0 ↔
    ObeliskV6.Forms.HarmonicQuadruple.bracket ObeliskV6.Forms.HarmonicQuadruple.one (u, w) = 0 ∨
      ObeliskV6.Forms.HarmonicQuadruple.bracket (ObeliskV6.Forms.HarmonicQuadruple.pt (-1)) (u, w) = 0
-/
#guard_msgs in
#check ObeliskV6.Forms.PortCrossRatio.ports_X

/--
info: def ObeliskV6.Forms.PortCrossRatio.crossRatio : Rat × Rat → Rat × Rat → Rat × Rat → Rat × Rat → Rat :=
fun (P Q R S : Rat × Rat) =>
  ObeliskV6.Forms.HarmonicQuadruple.bracket P R * ObeliskV6.Forms.HarmonicQuadruple.bracket Q S /
    (ObeliskV6.Forms.HarmonicQuadruple.bracket P S * ObeliskV6.Forms.HarmonicQuadruple.bracket Q R)
-/
#guard_msgs in
#print ObeliskV6.Forms.PortCrossRatio.crossRatio

/--
info: 'ObeliskV6.Forms.PortCrossRatio.distinctions_cross_ratio' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.PortCrossRatio.distinctions_cross_ratio

/--
info: ObeliskV6.Forms.PortCrossRatio.distinctions_cross_ratio :
  ObeliskV6.Forms.PortCrossRatio.crossRatio ObeliskV6.Forms.HarmonicQuadruple.zero
      ObeliskV6.Forms.HarmonicQuadruple.infty ObeliskV6.Forms.HarmonicQuadruple.one
      (ObeliskV6.Forms.HarmonicQuadruple.pt (-1)) =
    -1
-/
#guard_msgs in
#check ObeliskV6.Forms.PortCrossRatio.distinctions_cross_ratio

/--
info: 'ObeliskV6.Forms.PortCrossRatio.XZ_share_none' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.PortCrossRatio.XZ_share_none

/--
info: ObeliskV6.Forms.PortCrossRatio.XZ_share_none (u w : Rat) (hv : u ≠ 0 ∨ w ≠ 0) :
  ¬(ObeliskV6.Forms.PortCrossRatio.Xt.fixPoly u w = 0 ∧ ObeliskV6.Forms.PortCrossRatio.Zt.fixPoly u w = 0)
-/
#guard_msgs in
#check ObeliskV6.Forms.PortCrossRatio.XZ_share_none

/--
info: 'ObeliskV6.Forms.PortCrossRatio.comm_XZ' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.PortCrossRatio.comm_XZ

/--
info: ObeliskV6.Forms.PortCrossRatio.comm_XZ :
  ObeliskV6.Forms.PortCrossRatio.Xt.comm ObeliskV6.Forms.PortCrossRatio.Zt = { a := 0, b := -2, c := 2 } ∧
    (ObeliskV6.Forms.PortCrossRatio.Xt.comm ObeliskV6.Forms.PortCrossRatio.Zt).sq = -4 ∧
      { a := 0, b := -2, c := 2 }.matrix =
        {
          a :=
            2 *
              (ObeliskV6.Forms.HarmonicQuadruple.toRat
                  (ObeliskV6.Forms.HarmonicQuadruple.X.mul ObeliskV6.Forms.HarmonicQuadruple.Z)).a,
          b :=
            2 *
              (ObeliskV6.Forms.HarmonicQuadruple.toRat
                  (ObeliskV6.Forms.HarmonicQuadruple.X.mul ObeliskV6.Forms.HarmonicQuadruple.Z)).b,
          c :=
            2 *
              (ObeliskV6.Forms.HarmonicQuadruple.toRat
                  (ObeliskV6.Forms.HarmonicQuadruple.X.mul ObeliskV6.Forms.HarmonicQuadruple.Z)).c,
          d :=
            2 *
              (ObeliskV6.Forms.HarmonicQuadruple.toRat
                  (ObeliskV6.Forms.HarmonicQuadruple.X.mul ObeliskV6.Forms.HarmonicQuadruple.Z)).d }
-/
#guard_msgs in
#check ObeliskV6.Forms.PortCrossRatio.comm_XZ

/--
info: 'ObeliskV6.Forms.PortCrossRatio.two_trace' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.PortCrossRatio.two_trace

/--
info: ObeliskV6.Forms.PortCrossRatio.two_trace (P Q R S : Rat × Rat) :
  2 * (ObeliskV6.Forms.PortCrossRatio.portElt P Q).trMul (ObeliskV6.Forms.PortCrossRatio.portElt R S) =
    -(ObeliskV6.Forms.HarmonicQuadruple.bracket P R * ObeliskV6.Forms.HarmonicQuadruple.bracket Q S +
        ObeliskV6.Forms.HarmonicQuadruple.bracket P S * ObeliskV6.Forms.HarmonicQuadruple.bracket Q R)
-/
#guard_msgs in
#check ObeliskV6.Forms.PortCrossRatio.two_trace

/--
info: 'ObeliskV6.Forms.PortCrossRatio.plucker' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.PortCrossRatio.plucker

/--
info: ObeliskV6.Forms.PortCrossRatio.plucker (P Q R S : Rat × Rat) :
  ObeliskV6.Forms.HarmonicQuadruple.bracket P Q * ObeliskV6.Forms.HarmonicQuadruple.bracket R S -
        ObeliskV6.Forms.HarmonicQuadruple.bracket P R * ObeliskV6.Forms.HarmonicQuadruple.bracket Q S +
      ObeliskV6.Forms.HarmonicQuadruple.bracket P S * ObeliskV6.Forms.HarmonicQuadruple.bracket Q R =
    0
-/
#guard_msgs in
#check ObeliskV6.Forms.PortCrossRatio.plucker

/--
info: 'ObeliskV6.Forms.PortCrossRatio.trMul_self' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.PortCrossRatio.trMul_self

/--
info: ObeliskV6.Forms.PortCrossRatio.trMul_self (A : ObeliskV6.Forms.Traceless.Traceless) : A.trMul A = 2 * A.sq
-/
#guard_msgs in
#check ObeliskV6.Forms.PortCrossRatio.trMul_self

/--
info: def ObeliskV6.Forms.PortCrossRatio.crossInv : ObeliskV6.Forms.Traceless.Traceless →
  ObeliskV6.Forms.Traceless.Traceless → Rat :=
fun (A B : ObeliskV6.Forms.Traceless.Traceless) => A.trMul B * A.trMul B / (A.trMul A * B.trMul B)
-/
#guard_msgs in
#print ObeliskV6.Forms.PortCrossRatio.crossInv

/--
info: 'ObeliskV6.Forms.PortCrossRatio.crossInv_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.PortCrossRatio.crossInv_eq

/--
info: ObeliskV6.Forms.PortCrossRatio.crossInv_eq (P Q R S : Rat × Rat)
  (hPQ : ObeliskV6.Forms.HarmonicQuadruple.bracket P Q ≠ 0) (hRS : ObeliskV6.Forms.HarmonicQuadruple.bracket R S ≠ 0)
  (hd : ObeliskV6.Forms.HarmonicQuadruple.bracket P S * ObeliskV6.Forms.HarmonicQuadruple.bracket Q R ≠ 0) :
  ObeliskV6.Forms.PortCrossRatio.crossInv (ObeliskV6.Forms.PortCrossRatio.portElt P Q)
      (ObeliskV6.Forms.PortCrossRatio.portElt R S) =
    (1 + ObeliskV6.Forms.PortCrossRatio.crossRatio P Q R S) / (1 - ObeliskV6.Forms.PortCrossRatio.crossRatio P Q R S) *
      ((1 + ObeliskV6.Forms.PortCrossRatio.crossRatio P Q R S) /
        (1 - ObeliskV6.Forms.PortCrossRatio.crossRatio P Q R S))
-/
#guard_msgs in
#check ObeliskV6.Forms.PortCrossRatio.crossInv_eq

/--
info: 'ObeliskV6.Forms.PortCrossRatio.crossRatio_swap_left' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.PortCrossRatio.crossRatio_swap_left

/--
info: ObeliskV6.Forms.PortCrossRatio.crossRatio_swap_left (P Q R S : Rat × Rat) :
  ObeliskV6.Forms.PortCrossRatio.crossRatio Q P R S = 1 / ObeliskV6.Forms.PortCrossRatio.crossRatio P Q R S
-/
#guard_msgs in
#check ObeliskV6.Forms.PortCrossRatio.crossRatio_swap_left

/--
info: 'ObeliskV6.Forms.PortCrossRatio.crossRatio_swap_right' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.PortCrossRatio.crossRatio_swap_right

/--
info: ObeliskV6.Forms.PortCrossRatio.crossRatio_swap_right (P Q R S : Rat × Rat) :
  ObeliskV6.Forms.PortCrossRatio.crossRatio P Q S R = 1 / ObeliskV6.Forms.PortCrossRatio.crossRatio P Q R S
-/
#guard_msgs in
#check ObeliskV6.Forms.PortCrossRatio.crossRatio_swap_right

/--
info: 'ObeliskV6.Forms.PortCrossRatio.crossRatio_swap_pairs' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.PortCrossRatio.crossRatio_swap_pairs

/--
info: ObeliskV6.Forms.PortCrossRatio.crossRatio_swap_pairs (P Q R S : Rat × Rat) :
  ObeliskV6.Forms.PortCrossRatio.crossRatio R S P Q = ObeliskV6.Forms.PortCrossRatio.crossRatio P Q R S
-/
#guard_msgs in
#check ObeliskV6.Forms.PortCrossRatio.crossRatio_swap_pairs

/--
info: def ObeliskV6.Forms.PortCrossRatio.gapp : ObeliskV6.Forms.HarmonicQuadruple.M2 Rat → Rat × Rat → Rat × Rat :=
fun (g : ObeliskV6.Forms.HarmonicQuadruple.M2 Rat) (P : Rat × Rat) =>
  (g.a * P.fst + g.b * P.snd, g.c * P.fst + g.d * P.snd)
-/
#guard_msgs in
#print ObeliskV6.Forms.PortCrossRatio.gapp

/--
info: 'ObeliskV6.Forms.PortCrossRatio.bracket_map' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.PortCrossRatio.bracket_map

/--
info: ObeliskV6.Forms.PortCrossRatio.bracket_map (g : ObeliskV6.Forms.HarmonicQuadruple.M2 Rat) (P Q : Rat × Rat) :
  ObeliskV6.Forms.HarmonicQuadruple.bracket (ObeliskV6.Forms.PortCrossRatio.gapp g P)
      (ObeliskV6.Forms.PortCrossRatio.gapp g Q) =
    ObeliskV6.Forms.HarmonicQuadruple.det g * ObeliskV6.Forms.HarmonicQuadruple.bracket P Q
-/
#guard_msgs in
#check ObeliskV6.Forms.PortCrossRatio.bracket_map

/--
info: 'ObeliskV6.Forms.PortCrossRatio.crossRatio_map' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.PortCrossRatio.crossRatio_map

/--
info: ObeliskV6.Forms.PortCrossRatio.crossRatio_map (g : ObeliskV6.Forms.HarmonicQuadruple.M2 Rat)
  (hg : ObeliskV6.Forms.HarmonicQuadruple.det g ≠ 0) (P Q R S : Rat × Rat) :
  ObeliskV6.Forms.PortCrossRatio.crossRatio (ObeliskV6.Forms.PortCrossRatio.gapp g P)
      (ObeliskV6.Forms.PortCrossRatio.gapp g Q) (ObeliskV6.Forms.PortCrossRatio.gapp g R)
      (ObeliskV6.Forms.PortCrossRatio.gapp g S) =
    ObeliskV6.Forms.PortCrossRatio.crossRatio P Q R S
-/
#guard_msgs in
#check ObeliskV6.Forms.PortCrossRatio.crossRatio_map

/--
info: 'ObeliskV6.Forms.PortCrossRatio.sq_comm' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.PortCrossRatio.sq_comm

/--
info: ObeliskV6.Forms.PortCrossRatio.sq_comm (A B : ObeliskV6.Forms.Traceless.Traceless) :
  (A.comm B).sq = A.trMul B * A.trMul B - A.trMul A * B.trMul B
-/
#guard_msgs in
#check ObeliskV6.Forms.PortCrossRatio.sq_comm

/--
info: 'ObeliskV6.Forms.PortCrossRatio.crossInv_one_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.PortCrossRatio.crossInv_one_iff

/--
info: ObeliskV6.Forms.PortCrossRatio.crossInv_one_iff (A B : ObeliskV6.Forms.Traceless.Traceless)
  (hA : ObeliskV6.Forms.SharedPort.Exterior A) (hB : ObeliskV6.Forms.SharedPort.Exterior B) (u w : Rat)
  (pA : ObeliskV6.Forms.SharedPort.Port A u w) :
  ObeliskV6.Forms.PortCrossRatio.crossInv A B = 1 ↔
    ∃ (u' : Rat), ∃ (w' : Rat), ObeliskV6.Forms.SharedPort.Port A u' w' ∧ ObeliskV6.Forms.SharedPort.Port B u' w'
-/
#guard_msgs in
#check ObeliskV6.Forms.PortCrossRatio.crossInv_one_iff

/--
info: 'ObeliskV6.Forms.PortCrossRatio.crossRatio_degenerate_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.PortCrossRatio.crossRatio_degenerate_iff

/--
info: ObeliskV6.Forms.PortCrossRatio.crossRatio_degenerate_iff (P Q R S : Rat × Rat) :
  ObeliskV6.Forms.HarmonicQuadruple.bracket P R * ObeliskV6.Forms.HarmonicQuadruple.bracket Q S = 0 ∨
      ObeliskV6.Forms.HarmonicQuadruple.bracket P S * ObeliskV6.Forms.HarmonicQuadruple.bracket Q R = 0 ↔
    ObeliskV6.Forms.HarmonicQuadruple.bracket P R = 0 ∨
      ObeliskV6.Forms.HarmonicQuadruple.bracket Q S = 0 ∨
        ObeliskV6.Forms.HarmonicQuadruple.bracket P S = 0 ∨ ObeliskV6.Forms.HarmonicQuadruple.bracket Q R = 0
-/
#guard_msgs in
#check ObeliskV6.Forms.PortCrossRatio.crossRatio_degenerate_iff
