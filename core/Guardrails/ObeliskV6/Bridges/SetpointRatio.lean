import ObeliskV6.Bridges.SetpointRatio

/-! # Guard entries for `ObeliskV6.Bridges.SetpointRatio`. See `Guardrails.lean` for the rules. -/

set_option pp.funBinderTypes true
set_option pp.coercions.types true

/-! ## ObeliskV6.Bridges.SetpointRatio — `core/ObeliskV6/Bridges/SetpointRatio.lean` -/

/--
info: def ObeliskV6.Bridges.SetpointRatio.op : {Θ : Type} →
  Obelisk.Pt Rat Θ → Rat → Rat → ObeliskV6.Forms.Traceless.Traceless :=
fun {Θ : Type} (p : Obelisk.Pt Rat Θ) (x z : Rat) =>
  ObeliskV6.Forms.Traceless.ofForm (ObeliskV6.Bridges.FormBoundary.remainderAt p x z)
-/
#guard_msgs in
#print ObeliskV6.Bridges.SetpointRatio.op

/--
info: 'ObeliskV6.Bridges.SetpointRatio.op_sq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.SetpointRatio.op_sq

/--
info: ObeliskV6.Bridges.SetpointRatio.op_sq {Θ : Type} (p : Obelisk.Pt Rat Θ) (x z : Rat)
  (hv : ObeliskV6.Bridges.FormBoundary.Reads p x z) :
  (ObeliskV6.Bridges.SetpointRatio.op p x z).sq = (p.r * p.r - (1 - p.h) * (1 - p.h)) / 4
-/
#guard_msgs in
#check ObeliskV6.Bridges.SetpointRatio.op_sq

/--
info: def ObeliskV6.Bridges.SetpointRatio.SameClass : Rat → Rat → Prop :=
fun (a b : Rat) => ∃ (s : Rat), s ≠ 0 ∧ a = b * (s * s)
-/
#guard_msgs in
#print ObeliskV6.Bridges.SetpointRatio.SameClass

/--
info: def ObeliskV6.Bridges.SetpointRatio.setpointRatio : {Θ : Type} → Obelisk.Pt Rat Θ → Rat :=
fun {Θ : Type} (p : Obelisk.Pt Rat Θ) => (p.r + (1 - p.h)) / (p.r - (1 - p.h))
-/
#guard_msgs in
#print ObeliskV6.Bridges.SetpointRatio.setpointRatio

/--
info: 'ObeliskV6.Bridges.SetpointRatio.setpoint_class' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.SetpointRatio.setpoint_class

/--
info: ObeliskV6.Bridges.SetpointRatio.setpoint_class {Θ : Type} (p : Obelisk.Pt Rat Θ) (x z : Rat)
  (hv : ObeliskV6.Bridges.FormBoundary.Reads p x z) (hne : p.r - (1 - p.h) ≠ 0) :
  ObeliskV6.Bridges.SetpointRatio.SameClass (ObeliskV6.Bridges.SetpointRatio.op p x z).sq
    (ObeliskV6.Bridges.SetpointRatio.setpointRatio p)
-/
#guard_msgs in
#check ObeliskV6.Bridges.SetpointRatio.setpoint_class

/--
info: def ObeliskV6.Bridges.SetpointRatio.toMat : ObeliskV6.Forms.Traceless.Traceless → ObeliskV6.Forms.JointPorts.Mat Rat :=
fun (A : ObeliskV6.Forms.Traceless.Traceless) => { p := A.a, q := A.b, r := A.c, s := -A.a }
-/
#guard_msgs in
#print ObeliskV6.Bridges.SetpointRatio.toMat

/--
info: def ObeliskV6.Bridges.SetpointRatio.cell2 : {Θ : Type} → Θ → Obelisk.Pt Rat Θ :=
fun {Θ : Type} (θ : Θ) => { r := 1, θ := θ, h := 2 / 9 }
-/
#guard_msgs in
#print ObeliskV6.Bridges.SetpointRatio.cell2

/--
info: def ObeliskV6.Bridges.SetpointRatio.cell7 : {Θ : Type} → Θ → Obelisk.Pt Rat Θ :=
fun {Θ : Type} (θ : Θ) => { r := 1, θ := θ, h := 2 / 29 }
-/
#guard_msgs in
#print ObeliskV6.Bridges.SetpointRatio.cell7

/--
info: def ObeliskV6.Bridges.SetpointRatio.cell3 : {Θ : Type} → Θ → Obelisk.Pt Rat Θ :=
fun {Θ : Type} (θ : Θ) => { r := 1, θ := θ, h := 1 / 2 }
-/
#guard_msgs in
#print ObeliskV6.Bridges.SetpointRatio.cell3

/--
info: 'ObeliskV6.Bridges.SetpointRatio.native_2_7_anticomm' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.SetpointRatio.native_2_7_anticomm

/--
info: ObeliskV6.Bridges.SetpointRatio.native_2_7_anticomm {Θ : Type} (θ₁ θ₂ : Θ) :
  ObeliskV6.Bridges.FormBoundary.Reads (ObeliskV6.Bridges.SetpointRatio.cell2 θ₁) 0 1 ∧
    Obelisk.IsCell (ObeliskV6.Bridges.SetpointRatio.cell2 θ₁) ∧
      ObeliskV6.Bridges.FormBoundary.Reads (ObeliskV6.Bridges.SetpointRatio.cell7 θ₂) (20 / 29) (21 / 29) ∧
        Obelisk.IsCell (ObeliskV6.Bridges.SetpointRatio.cell7 θ₂) ∧
          (ObeliskV6.Bridges.SetpointRatio.op (ObeliskV6.Bridges.SetpointRatio.cell2 θ₁) 0 1).sq =
              2 * (2 / 9 * (2 / 9)) ∧
            (ObeliskV6.Bridges.SetpointRatio.op (ObeliskV6.Bridges.SetpointRatio.cell7 θ₂) (20 / 29) (21 / 29)).sq =
                7 * (2 / 29 * (2 / 29)) ∧
              (ObeliskV6.Bridges.SetpointRatio.toMat
                      (ObeliskV6.Bridges.SetpointRatio.op (ObeliskV6.Bridges.SetpointRatio.cell2 θ₁) 0 1)).mul
                  (ObeliskV6.Bridges.SetpointRatio.toMat
                    (ObeliskV6.Bridges.SetpointRatio.op (ObeliskV6.Bridges.SetpointRatio.cell7 θ₂) (20 / 29)
                      (21 / 29))) =
                ((ObeliskV6.Bridges.SetpointRatio.toMat
                        (ObeliskV6.Bridges.SetpointRatio.op (ObeliskV6.Bridges.SetpointRatio.cell7 θ₂) (20 / 29)
                          (21 / 29))).mul
                    (ObeliskV6.Bridges.SetpointRatio.toMat
                      (ObeliskV6.Bridges.SetpointRatio.op (ObeliskV6.Bridges.SetpointRatio.cell2 θ₁) 0 1))).neg
-/
#guard_msgs in
#check ObeliskV6.Bridges.SetpointRatio.native_2_7_anticomm

/--
info: 'ObeliskV6.Bridges.SetpointRatio.cell3_class' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.SetpointRatio.cell3_class

/--
info: ObeliskV6.Bridges.SetpointRatio.cell3_class {Θ : Type} (θ : Θ) :
  ObeliskV6.Bridges.FormBoundary.Reads (ObeliskV6.Bridges.SetpointRatio.cell3 θ) 0 1 ∧
    Obelisk.IsCell (ObeliskV6.Bridges.SetpointRatio.cell3 θ) ∧
      (ObeliskV6.Bridges.SetpointRatio.op (ObeliskV6.Bridges.SetpointRatio.cell3 θ) 0 1).sq = 3 * (1 / 4 * (1 / 4)) ∧
        ObeliskV6.Bridges.SetpointRatio.SameClass
          (ObeliskV6.Bridges.SetpointRatio.op (ObeliskV6.Bridges.SetpointRatio.cell3 θ) 0 1).sq 3
-/
#guard_msgs in
#check ObeliskV6.Bridges.SetpointRatio.cell3_class

/--
info: 'ObeliskV6.Bridges.SetpointRatio.native_2_3_impossible' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.SetpointRatio.native_2_3_impossible

/--
info: ObeliskV6.Bridges.SetpointRatio.native_2_3_impossible {Θ : Type} (θ : Θ) (B : ObeliskV6.Forms.JointPorts.Mat Rat)
  (s : Rat) (hs : s ≠ 0)
  (hanti :
    (ObeliskV6.Bridges.SetpointRatio.toMat
            (ObeliskV6.Bridges.SetpointRatio.op (ObeliskV6.Bridges.SetpointRatio.cell2 θ) 0 1)).mul
        B =
      (B.mul
          (ObeliskV6.Bridges.SetpointRatio.toMat
            (ObeliskV6.Bridges.SetpointRatio.op (ObeliskV6.Bridges.SetpointRatio.cell2 θ) 0 1))).neg)
  (hsq : B.mul B = ObeliskV6.Forms.JointPorts.Mat.scal (3 * (s * s))) : False
-/
#guard_msgs in
#check ObeliskV6.Bridges.SetpointRatio.native_2_3_impossible

/--
info: def ObeliskV6.Bridges.SetpointRatio.dirMat : Rat → Rat → ObeliskV6.Forms.HarmonicQuadruple.M2 Rat :=
fun (u v : Rat) => { a := v, b := u, c := u, d := -v }
-/
#guard_msgs in
#print ObeliskV6.Bridges.SetpointRatio.dirMat

/--
info: def ObeliskV6.Bridges.SetpointRatio.remMat : Rat → Rat → Rat → ObeliskV6.Forms.HarmonicQuadruple.M2 Rat :=
fun (u v d : Rat) => { a := (d + v) / 2, b := u / 2, c := u / 2, d := (d - v) / 2 }
-/
#guard_msgs in
#print ObeliskV6.Bridges.SetpointRatio.remMat

/--
info: def ObeliskV6.Bridges.SetpointRatio.fold : Rat →
  Rat → ObeliskV6.Forms.HarmonicQuadruple.M2 Rat → ObeliskV6.Forms.HarmonicQuadruple.M2 Rat :=
fun (u v : Rat) (D : ObeliskV6.Forms.HarmonicQuadruple.M2 Rat) => (ObeliskV6.Bridges.SetpointRatio.dirMat u v).mul D
-/
#guard_msgs in
#print ObeliskV6.Bridges.SetpointRatio.fold

/--
info: def ObeliskV6.Bridges.SetpointRatio.scaleM : Rat →
  ObeliskV6.Forms.HarmonicQuadruple.M2 Rat → ObeliskV6.Forms.HarmonicQuadruple.M2 Rat :=
fun (k : Rat) (M : ObeliskV6.Forms.HarmonicQuadruple.M2 Rat) =>
  { a := k * M.a, b := k * M.b, c := k * M.c, d := k * M.d }
-/
#guard_msgs in
#print ObeliskV6.Bridges.SetpointRatio.scaleM

/--
info: def ObeliskV6.Bridges.SetpointRatio.trM : ObeliskV6.Forms.HarmonicQuadruple.M2 Rat → Rat :=
fun (M : ObeliskV6.Forms.HarmonicQuadruple.M2 Rat) => M.a + M.d
-/
#guard_msgs in
#print ObeliskV6.Bridges.SetpointRatio.trM

/--
info: def ObeliskV6.Bridges.SetpointRatio.unfoldNorm : Rat →
  Rat → ObeliskV6.Forms.HarmonicQuadruple.M2 Rat → ObeliskV6.Forms.HarmonicQuadruple.M2 Rat :=
fun (u v : Rat) (S : ObeliskV6.Forms.HarmonicQuadruple.M2 Rat) =>
  (ObeliskV6.Bridges.SetpointRatio.dirMat u v).mul
    (ObeliskV6.Bridges.SetpointRatio.scaleM (1 / ObeliskV6.Bridges.SetpointRatio.trM S) S)
-/
#guard_msgs in
#print ObeliskV6.Bridges.SetpointRatio.unfoldNorm

/--
info: 'ObeliskV6.Bridges.SetpointRatio.fold_compose' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.SetpointRatio.fold_compose

/--
info: ObeliskV6.Bridges.SetpointRatio.fold_compose (u v x y : Rat) (huv : u * u + v * v = 1) (hxy : 1 + x * y ≠ 0) :
  ObeliskV6.Bridges.SetpointRatio.trM
        ((ObeliskV6.Bridges.SetpointRatio.fold u v (ObeliskV6.Bridges.SetpointRatio.remMat u v x)).mul
          (ObeliskV6.Bridges.SetpointRatio.fold u v (ObeliskV6.Bridges.SetpointRatio.remMat u v y))) =
      (1 + x * y) / 2 ∧
    ObeliskV6.Bridges.SetpointRatio.unfoldNorm u v
        ((ObeliskV6.Bridges.SetpointRatio.fold u v (ObeliskV6.Bridges.SetpointRatio.remMat u v x)).mul
          (ObeliskV6.Bridges.SetpointRatio.fold u v (ObeliskV6.Bridges.SetpointRatio.remMat u v y))) =
      ObeliskV6.Bridges.SetpointRatio.remMat u v ((x + y) / (1 + x * y))
-/
#guard_msgs in
#check ObeliskV6.Bridges.SetpointRatio.fold_compose

/--
info: def ObeliskV6.Bridges.SetpointRatio.cylRatio : Rat → Rat :=
fun (d : Rat) => (1 + d) / (1 - d)
-/
#guard_msgs in
#print ObeliskV6.Bridges.SetpointRatio.cylRatio

/--
info: 'ObeliskV6.Bridges.SetpointRatio.ratio_mul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.SetpointRatio.ratio_mul

/--
info: ObeliskV6.Bridges.SetpointRatio.ratio_mul (x y : Rat) (hx : 1 - x ≠ 0) (hy : 1 - y ≠ 0) (hxy : 1 + x * y ≠ 0) :
  1 - (x + y) / (1 + x * y) ≠ 0 ∧
    ObeliskV6.Bridges.SetpointRatio.cylRatio ((x + y) / (1 + x * y)) =
      ObeliskV6.Bridges.SetpointRatio.cylRatio x * ObeliskV6.Bridges.SetpointRatio.cylRatio y
-/
#guard_msgs in
#check ObeliskV6.Bridges.SetpointRatio.ratio_mul
