import ObeliskV6.Analysis.Memory.CommonFaceGram

/-! # Guard entries for `ObeliskV6.Analysis.Memory.CommonFaceGram`. See `Guardrails.lean` for the rules. -/

set_option pp.funBinderTypes true
set_option pp.coercions.types true

/-! ## ObeliskV6.Analysis.Memory.CommonFaceGram — `ObeliskV6/Analysis/Memory/CommonFaceGram.lean` -/

/--
info: @[reducible] def ObeliskV6.Analysis.Memory.CommonFaceGram.Q2 : Type :=
ℝ × ℝ × ℝ × ℝ
-/
#guard_msgs in
#print ObeliskV6.Analysis.Memory.CommonFaceGram.Q2

/--
info: def ObeliskV6.Analysis.Memory.CommonFaceGram.tr2 : ObeliskV6.Analysis.Memory.CommonFaceGram.Q2 → ℝ :=
fun (L : ObeliskV6.Analysis.Memory.CommonFaceGram.Q2) => L.1 + L.2.2.2
-/
#guard_msgs in
#print ObeliskV6.Analysis.Memory.CommonFaceGram.tr2

/--
info: def ObeliskV6.Analysis.Memory.CommonFaceGram.trMul : ObeliskV6.Analysis.Memory.CommonFaceGram.Q2 →
  ObeliskV6.Analysis.Memory.CommonFaceGram.Q2 → ℝ :=
fun (L M : ObeliskV6.Analysis.Memory.CommonFaceGram.Q2) =>
  L.1 * M.1 + L.2.1 * M.2.2.1 + L.2.2.1 * M.2.1 + L.2.2.2 * M.2.2.2
-/
#guard_msgs in
#print ObeliskV6.Analysis.Memory.CommonFaceGram.trMul

/--
info: def ObeliskV6.Analysis.Memory.CommonFaceGram.qform : ObeliskV6.Analysis.Memory.CommonFaceGram.Q2 →
  ObeliskV6.Analysis.Memory.CommonFaceGram.Q2 → ℝ :=
fun (L M : ObeliskV6.Analysis.Memory.CommonFaceGram.Q2) =>
  (ObeliskV6.Analysis.Memory.CommonFaceGram.trMul L M -
      ObeliskV6.Analysis.Memory.CommonFaceGram.tr2 L * ObeliskV6.Analysis.Memory.CommonFaceGram.tr2 M / 2) /
    2
-/
#guard_msgs in
#print ObeliskV6.Analysis.Memory.CommonFaceGram.qform

/--
info: def ObeliskV6.Analysis.Memory.CommonFaceGram.Xa : ObeliskV6.Analysis.Memory.CommonFaceGram.Q2 :=
(0, 1, 1, 0)
-/
#guard_msgs in
#print ObeliskV6.Analysis.Memory.CommonFaceGram.Xa

/--
info: def ObeliskV6.Analysis.Memory.CommonFaceGram.Xb : ObeliskV6.Analysis.Memory.CommonFaceGram.Q2 :=
(-1, 0, -1, 1)
-/
#guard_msgs in
#print ObeliskV6.Analysis.Memory.CommonFaceGram.Xb

/--
info: def ObeliskV6.Analysis.Memory.CommonFaceGram.Xc : ObeliskV6.Analysis.Memory.CommonFaceGram.Q2 :=
(1, -1, 0, -1)
-/
#guard_msgs in
#print ObeliskV6.Analysis.Memory.CommonFaceGram.Xc

/--
info: def ObeliskV6.Analysis.Memory.CommonFaceGram.Et : ℝ → ObeliskV6.Analysis.Memory.CommonFaceGram.Q2 :=
fun (ρ : ℝ) => (-2 / ρ, 1 / ρ, -1 / ρ, 2 / ρ)
-/
#guard_msgs in
#print ObeliskV6.Analysis.Memory.CommonFaceGram.Et

/--
info: def ObeliskV6.Analysis.Memory.CommonFaceGram.Jq : ℝ → ObeliskV6.Analysis.Memory.CommonFaceGram.Q2 :=
fun (ρ : ℝ) => (1 / ρ, -2 / ρ, 2 / ρ, -1 / ρ)
-/
#guard_msgs in
#print ObeliskV6.Analysis.Memory.CommonFaceGram.Jq

/--
info: def ObeliskV6.Analysis.Memory.CommonFaceGram.x1 : ObeliskV6.Analysis.Memory.CommonFaceGram.Q2 → ℝ :=
fun (L : ObeliskV6.Analysis.Memory.CommonFaceGram.Q2) =>
  ObeliskV6.Analysis.Memory.CommonFaceGram.qform L ObeliskV6.Analysis.Memory.CommonFaceGram.Xa
-/
#guard_msgs in
#print ObeliskV6.Analysis.Memory.CommonFaceGram.x1

/--
info: def ObeliskV6.Analysis.Memory.CommonFaceGram.x2 : ℝ → ObeliskV6.Analysis.Memory.CommonFaceGram.Q2 → ℝ :=
fun (ρ : ℝ) (L : ObeliskV6.Analysis.Memory.CommonFaceGram.Q2) =>
  ObeliskV6.Analysis.Memory.CommonFaceGram.qform L (ObeliskV6.Analysis.Memory.CommonFaceGram.Et ρ)
-/
#guard_msgs in
#print ObeliskV6.Analysis.Memory.CommonFaceGram.x2

/--
info: def ObeliskV6.Analysis.Memory.CommonFaceGram.zc : ℝ → ObeliskV6.Analysis.Memory.CommonFaceGram.Q2 → ℝ :=
fun (ρ : ℝ) (L : ObeliskV6.Analysis.Memory.CommonFaceGram.Q2) =>
  -ObeliskV6.Analysis.Memory.CommonFaceGram.qform L (ObeliskV6.Analysis.Memory.CommonFaceGram.Jq ρ)
-/
#guard_msgs in
#print ObeliskV6.Analysis.Memory.CommonFaceGram.zc

/--
info: def ObeliskV6.Analysis.Memory.CommonFaceGram.swap02 : ObeliskV6.Forms.CommonFace.Coord.M3 ℝ :=
fun (i j : ℕ) => if i = 0 ∧ j = 2 ∨ i = 2 ∧ j = 0 ∨ i = 1 ∧ j = 1 then 1 else 0
-/
#guard_msgs in
#print ObeliskV6.Analysis.Memory.CommonFaceGram.swap02

/--
info: def ObeliskV6.Analysis.Memory.CommonFaceGram.swap12 : ObeliskV6.Forms.CommonFace.Coord.M3 ℝ :=
fun (i j : ℕ) => if i = 1 ∧ j = 2 ∨ i = 2 ∧ j = 1 ∨ i = 0 ∧ j = 0 then 1 else 0
-/
#guard_msgs in
#print ObeliskV6.Analysis.Memory.CommonFaceGram.swap12

/--
info: 'ObeliskV6.Analysis.Memory.CommonFaceGram.quot_Xa' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Memory.CommonFaceGram.quot_Xa

/--
info: ObeliskV6.Analysis.Memory.CommonFaceGram.quot_Xa :
  ObeliskV6.Forms.CommonFace.Coord.quot ObeliskV6.Forms.CommonFace.Coord.swapP =
    ObeliskV6.Analysis.Memory.CommonFaceGram.Xa
-/
#guard_msgs in
#check ObeliskV6.Analysis.Memory.CommonFaceGram.quot_Xa

/--
info: 'ObeliskV6.Analysis.Memory.CommonFaceGram.quot_Xb' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Memory.CommonFaceGram.quot_Xb

/--
info: ObeliskV6.Analysis.Memory.CommonFaceGram.quot_Xb :
  ObeliskV6.Forms.CommonFace.Coord.quot ObeliskV6.Analysis.Memory.CommonFaceGram.swap02 =
    ObeliskV6.Analysis.Memory.CommonFaceGram.Xb
-/
#guard_msgs in
#check ObeliskV6.Analysis.Memory.CommonFaceGram.quot_Xb

/--
info: 'ObeliskV6.Analysis.Memory.CommonFaceGram.quot_Xc' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Memory.CommonFaceGram.quot_Xc

/--
info: ObeliskV6.Analysis.Memory.CommonFaceGram.quot_Xc :
  ObeliskV6.Forms.CommonFace.Coord.quot ObeliskV6.Analysis.Memory.CommonFaceGram.swap12 =
    ObeliskV6.Analysis.Memory.CommonFaceGram.Xc
-/
#guard_msgs in
#check ObeliskV6.Analysis.Memory.CommonFaceGram.quot_Xc

/--
info: 'ObeliskV6.Analysis.Memory.CommonFaceGram.Xs_sum' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Memory.CommonFaceGram.Xs_sum

/--
info: ObeliskV6.Analysis.Memory.CommonFaceGram.Xs_sum :
  (ObeliskV6.Analysis.Memory.CommonFaceGram.Xa.1 + ObeliskV6.Analysis.Memory.CommonFaceGram.Xb.1 +
        ObeliskV6.Analysis.Memory.CommonFaceGram.Xc.1,
      ObeliskV6.Analysis.Memory.CommonFaceGram.Xa.2.1 + ObeliskV6.Analysis.Memory.CommonFaceGram.Xb.2.1 +
        ObeliskV6.Analysis.Memory.CommonFaceGram.Xc.2.1,
      ObeliskV6.Analysis.Memory.CommonFaceGram.Xa.2.2.1 + ObeliskV6.Analysis.Memory.CommonFaceGram.Xb.2.2.1 +
        ObeliskV6.Analysis.Memory.CommonFaceGram.Xc.2.2.1,
      ObeliskV6.Analysis.Memory.CommonFaceGram.Xa.2.2.2 + ObeliskV6.Analysis.Memory.CommonFaceGram.Xb.2.2.2 +
        ObeliskV6.Analysis.Memory.CommonFaceGram.Xc.2.2.2) =
    (0, 0, 0, 0)
-/
#guard_msgs in
#check ObeliskV6.Analysis.Memory.CommonFaceGram.Xs_sum

/--
info: 'ObeliskV6.Analysis.Memory.CommonFaceGram.Xs_unit' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Memory.CommonFaceGram.Xs_unit

/--
info: ObeliskV6.Analysis.Memory.CommonFaceGram.Xs_unit :
  ObeliskV6.Analysis.Memory.CommonFaceGram.qform ObeliskV6.Analysis.Memory.CommonFaceGram.Xa
        ObeliskV6.Analysis.Memory.CommonFaceGram.Xa =
      1 ∧
    ObeliskV6.Analysis.Memory.CommonFaceGram.qform ObeliskV6.Analysis.Memory.CommonFaceGram.Xb
          ObeliskV6.Analysis.Memory.CommonFaceGram.Xb =
        1 ∧
      ObeliskV6.Analysis.Memory.CommonFaceGram.qform ObeliskV6.Analysis.Memory.CommonFaceGram.Xc
          ObeliskV6.Analysis.Memory.CommonFaceGram.Xc =
        1
-/
#guard_msgs in
#check ObeliskV6.Analysis.Memory.CommonFaceGram.Xs_unit

/--
info: 'ObeliskV6.Analysis.Memory.CommonFaceGram.Xs_pair' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Memory.CommonFaceGram.Xs_pair

/--
info: ObeliskV6.Analysis.Memory.CommonFaceGram.Xs_pair :
  ObeliskV6.Analysis.Memory.CommonFaceGram.qform ObeliskV6.Analysis.Memory.CommonFaceGram.Xa
        ObeliskV6.Analysis.Memory.CommonFaceGram.Xb =
      -1 / 2 ∧
    ObeliskV6.Analysis.Memory.CommonFaceGram.qform ObeliskV6.Analysis.Memory.CommonFaceGram.Xa
          ObeliskV6.Analysis.Memory.CommonFaceGram.Xc =
        -1 / 2 ∧
      ObeliskV6.Analysis.Memory.CommonFaceGram.qform ObeliskV6.Analysis.Memory.CommonFaceGram.Xb
          ObeliskV6.Analysis.Memory.CommonFaceGram.Xc =
        -1 / 2
-/
#guard_msgs in
#check ObeliskV6.Analysis.Memory.CommonFaceGram.Xs_pair

/--
info: 'ObeliskV6.Analysis.Memory.CommonFaceGram.Et_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Memory.CommonFaceGram.Et_eq

/--
info: ObeliskV6.Analysis.Memory.CommonFaceGram.Et_eq {ρ : ℝ} (hρ : ρ ≠ 0) :
  ObeliskV6.Analysis.Memory.CommonFaceGram.Et ρ =
    ((ObeliskV6.Analysis.Memory.CommonFaceGram.Xb.1 - ObeliskV6.Analysis.Memory.CommonFaceGram.Xc.1) / ρ,
      (ObeliskV6.Analysis.Memory.CommonFaceGram.Xb.2.1 - ObeliskV6.Analysis.Memory.CommonFaceGram.Xc.2.1) / ρ,
      (ObeliskV6.Analysis.Memory.CommonFaceGram.Xb.2.2.1 - ObeliskV6.Analysis.Memory.CommonFaceGram.Xc.2.2.1) / ρ,
      (ObeliskV6.Analysis.Memory.CommonFaceGram.Xb.2.2.2 - ObeliskV6.Analysis.Memory.CommonFaceGram.Xc.2.2.2) / ρ)
-/
#guard_msgs in
#check ObeliskV6.Analysis.Memory.CommonFaceGram.Et_eq

/--
info: 'ObeliskV6.Analysis.Memory.CommonFaceGram.frame_orthonormal' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Memory.CommonFaceGram.frame_orthonormal

/--
info: ObeliskV6.Analysis.Memory.CommonFaceGram.frame_orthonormal {ρ : ℝ} (hρ : ρ ≠ 0) (hρ3 : ρ * ρ = 3) :
  ObeliskV6.Analysis.Memory.CommonFaceGram.qform ObeliskV6.Analysis.Memory.CommonFaceGram.Xa
        ObeliskV6.Analysis.Memory.CommonFaceGram.Xa =
      1 ∧
    ObeliskV6.Analysis.Memory.CommonFaceGram.qform (ObeliskV6.Analysis.Memory.CommonFaceGram.Et ρ)
          (ObeliskV6.Analysis.Memory.CommonFaceGram.Et ρ) =
        1 ∧
      ObeliskV6.Analysis.Memory.CommonFaceGram.qform (ObeliskV6.Analysis.Memory.CommonFaceGram.Jq ρ)
            (ObeliskV6.Analysis.Memory.CommonFaceGram.Jq ρ) =
          -1 ∧
        ObeliskV6.Analysis.Memory.CommonFaceGram.qform ObeliskV6.Analysis.Memory.CommonFaceGram.Xa
              (ObeliskV6.Analysis.Memory.CommonFaceGram.Et ρ) =
            0 ∧
          ObeliskV6.Analysis.Memory.CommonFaceGram.qform ObeliskV6.Analysis.Memory.CommonFaceGram.Xa
                (ObeliskV6.Analysis.Memory.CommonFaceGram.Jq ρ) =
              0 ∧
            ObeliskV6.Analysis.Memory.CommonFaceGram.qform (ObeliskV6.Analysis.Memory.CommonFaceGram.Et ρ)
                (ObeliskV6.Analysis.Memory.CommonFaceGram.Jq ρ) =
              0
-/
#guard_msgs in
#check ObeliskV6.Analysis.Memory.CommonFaceGram.frame_orthonormal

/--
info: 'ObeliskV6.Analysis.Memory.CommonFaceGram.decompose' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Memory.CommonFaceGram.decompose

/--
info: ObeliskV6.Analysis.Memory.CommonFaceGram.decompose {ρ : ℝ} (hρ : ρ ≠ 0) (hρ3 : ρ * ρ = 3)
  (L : ObeliskV6.Analysis.Memory.CommonFaceGram.Q2) :
  L.1 - ObeliskV6.Analysis.Memory.CommonFaceGram.tr2 L / 2 =
      ObeliskV6.Analysis.Memory.CommonFaceGram.x1 L * ObeliskV6.Analysis.Memory.CommonFaceGram.Xa.1 +
          ObeliskV6.Analysis.Memory.CommonFaceGram.x2 ρ L * (ObeliskV6.Analysis.Memory.CommonFaceGram.Et ρ).1 +
        ObeliskV6.Analysis.Memory.CommonFaceGram.zc ρ L * (ObeliskV6.Analysis.Memory.CommonFaceGram.Jq ρ).1 ∧
    L.2.1 =
        ObeliskV6.Analysis.Memory.CommonFaceGram.x1 L * ObeliskV6.Analysis.Memory.CommonFaceGram.Xa.2.1 +
            ObeliskV6.Analysis.Memory.CommonFaceGram.x2 ρ L * (ObeliskV6.Analysis.Memory.CommonFaceGram.Et ρ).2.1 +
          ObeliskV6.Analysis.Memory.CommonFaceGram.zc ρ L * (ObeliskV6.Analysis.Memory.CommonFaceGram.Jq ρ).2.1 ∧
      L.2.2.1 =
          ObeliskV6.Analysis.Memory.CommonFaceGram.x1 L * ObeliskV6.Analysis.Memory.CommonFaceGram.Xa.2.2.1 +
              ObeliskV6.Analysis.Memory.CommonFaceGram.x2 ρ L * (ObeliskV6.Analysis.Memory.CommonFaceGram.Et ρ).2.2.1 +
            ObeliskV6.Analysis.Memory.CommonFaceGram.zc ρ L * (ObeliskV6.Analysis.Memory.CommonFaceGram.Jq ρ).2.2.1 ∧
        L.2.2.2 - ObeliskV6.Analysis.Memory.CommonFaceGram.tr2 L / 2 =
          ObeliskV6.Analysis.Memory.CommonFaceGram.x1 L * ObeliskV6.Analysis.Memory.CommonFaceGram.Xa.2.2.2 +
              ObeliskV6.Analysis.Memory.CommonFaceGram.x2 ρ L * (ObeliskV6.Analysis.Memory.CommonFaceGram.Et ρ).2.2.2 +
            ObeliskV6.Analysis.Memory.CommonFaceGram.zc ρ L * (ObeliskV6.Analysis.Memory.CommonFaceGram.Jq ρ).2.2.2
-/
#guard_msgs in
#check ObeliskV6.Analysis.Memory.CommonFaceGram.decompose

/--
info: 'ObeliskV6.Analysis.Memory.CommonFaceGram.gram' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Memory.CommonFaceGram.gram

/--
info: ObeliskV6.Analysis.Memory.CommonFaceGram.gram {ρ : ℝ} (hρ : ρ ≠ 0) (hρ3 : ρ * ρ = 3)
  (A B : ObeliskV6.Analysis.Memory.CommonFaceGram.Q2) :
  ObeliskV6.Analysis.Memory.CommonFaceGram.qform A B =
    ObeliskV6.Analysis.Memory.CommonFaceGram.x1 A * ObeliskV6.Analysis.Memory.CommonFaceGram.x1 B +
        ObeliskV6.Analysis.Memory.CommonFaceGram.x2 ρ A * ObeliskV6.Analysis.Memory.CommonFaceGram.x2 ρ B -
      ObeliskV6.Analysis.Memory.CommonFaceGram.zc ρ A * ObeliskV6.Analysis.Memory.CommonFaceGram.zc ρ B
-/
#guard_msgs in
#check ObeliskV6.Analysis.Memory.CommonFaceGram.gram

/--
info: 'ObeliskV6.Analysis.Memory.CommonFaceGram.qform_self' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Memory.CommonFaceGram.qform_self

/--
info: ObeliskV6.Analysis.Memory.CommonFaceGram.qform_self (L : ObeliskV6.Analysis.Memory.CommonFaceGram.Q2) :
  ObeliskV6.Analysis.Memory.CommonFaceGram.qform L L =
    (L.1 - (L.1 + L.2.2.2) / 2) * (L.1 - (L.1 + L.2.2.2) / 2) + L.2.1 * L.2.2.1
-/
#guard_msgs in
#check ObeliskV6.Analysis.Memory.CommonFaceGram.qform_self

/--
info: 'ObeliskV6.Analysis.Memory.CommonFaceGram.normal_Xa' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Memory.CommonFaceGram.normal_Xa

/--
info: ObeliskV6.Analysis.Memory.CommonFaceGram.normal_Xa {ρ : ℝ} (L : ObeliskV6.Analysis.Memory.CommonFaceGram.Q2) :
  ObeliskV6.Analysis.Memory.CommonFaceGram.qform L ObeliskV6.Analysis.Memory.CommonFaceGram.Xa =
    1 * ObeliskV6.Analysis.Memory.CommonFaceGram.x1 L + 0 * ObeliskV6.Analysis.Memory.CommonFaceGram.x2 ρ L
-/
#guard_msgs in
#check ObeliskV6.Analysis.Memory.CommonFaceGram.normal_Xa

/--
info: 'ObeliskV6.Analysis.Memory.CommonFaceGram.normal_Xb' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Memory.CommonFaceGram.normal_Xb

/--
info: ObeliskV6.Analysis.Memory.CommonFaceGram.normal_Xb {ρ : ℝ} (hρ : ρ ≠ 0) (hρ3 : ρ * ρ = 3)
  (L : ObeliskV6.Analysis.Memory.CommonFaceGram.Q2) :
  ObeliskV6.Analysis.Memory.CommonFaceGram.qform L ObeliskV6.Analysis.Memory.CommonFaceGram.Xb =
    -1 / 2 * ObeliskV6.Analysis.Memory.CommonFaceGram.x1 L + ρ / 2 * ObeliskV6.Analysis.Memory.CommonFaceGram.x2 ρ L
-/
#guard_msgs in
#check ObeliskV6.Analysis.Memory.CommonFaceGram.normal_Xb

/--
info: 'ObeliskV6.Analysis.Memory.CommonFaceGram.normal_Xc' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Memory.CommonFaceGram.normal_Xc

/--
info: ObeliskV6.Analysis.Memory.CommonFaceGram.normal_Xc {ρ : ℝ} (hρ : ρ ≠ 0) (hρ3 : ρ * ρ = 3)
  (L : ObeliskV6.Analysis.Memory.CommonFaceGram.Q2) :
  ObeliskV6.Analysis.Memory.CommonFaceGram.qform L ObeliskV6.Analysis.Memory.CommonFaceGram.Xc =
    -1 / 2 * ObeliskV6.Analysis.Memory.CommonFaceGram.x1 L - ρ / 2 * ObeliskV6.Analysis.Memory.CommonFaceGram.x2 ρ L
-/
#guard_msgs in
#check ObeliskV6.Analysis.Memory.CommonFaceGram.normal_Xc

/--
info: 'ObeliskV6.Analysis.Memory.CommonFaceGram.nrm_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Memory.CommonFaceGram.nrm_eq

/--
info: ObeliskV6.Analysis.Memory.CommonFaceGram.nrm_eq (L : ObeliskV6.Analysis.Memory.CommonFaceGram.Q2) :
  ObeliskV6.Forms.CommonFace.Coord.nrm L = ObeliskV6.Analysis.Memory.CommonFaceGram.x1 L
-/
#guard_msgs in
#check ObeliskV6.Analysis.Memory.CommonFaceGram.nrm_eq

/--
info: def ObeliskV6.Analysis.Memory.CommonFaceGram.leakA : ObeliskV6.Forms.CommonFace.Coord.M3 ℝ → ℝ :=
fun (U : ObeliskV6.Forms.CommonFace.Coord.M3 ℝ) => U 0 1 + U 1 0 + U 2 2
-/
#guard_msgs in
#print ObeliskV6.Analysis.Memory.CommonFaceGram.leakA

/--
info: def ObeliskV6.Analysis.Memory.CommonFaceGram.leakB : ObeliskV6.Forms.CommonFace.Coord.M3 ℝ → ℝ :=
fun (U : ObeliskV6.Forms.CommonFace.Coord.M3 ℝ) => U 0 2 + U 2 0 + U 1 1
-/
#guard_msgs in
#print ObeliskV6.Analysis.Memory.CommonFaceGram.leakB

/--
info: def ObeliskV6.Analysis.Memory.CommonFaceGram.leakC : ObeliskV6.Forms.CommonFace.Coord.M3 ℝ → ℝ :=
fun (U : ObeliskV6.Forms.CommonFace.Coord.M3 ℝ) => U 1 2 + U 2 1 + U 0 0
-/
#guard_msgs in
#print ObeliskV6.Analysis.Memory.CommonFaceGram.leakC

/--
info: 'ObeliskV6.Analysis.Memory.CommonFaceGram.leak_Xa' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Memory.CommonFaceGram.leak_Xa

/--
info: ObeliskV6.Analysis.Memory.CommonFaceGram.leak_Xa (U : ObeliskV6.Forms.CommonFace.Coord.M3 ℝ)
  (h : ObeliskV6.Forms.CommonFace.Coord.FixesOne U) :
  ObeliskV6.Analysis.Memory.CommonFaceGram.qform (ObeliskV6.Forms.CommonFace.Coord.quot U)
      ObeliskV6.Analysis.Memory.CommonFaceGram.Xa =
    -1 / 2 + ObeliskV6.Analysis.Memory.CommonFaceGram.leakA U / 2
-/
#guard_msgs in
#check ObeliskV6.Analysis.Memory.CommonFaceGram.leak_Xa

/--
info: 'ObeliskV6.Analysis.Memory.CommonFaceGram.leak_Xb' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Memory.CommonFaceGram.leak_Xb

/--
info: ObeliskV6.Analysis.Memory.CommonFaceGram.leak_Xb (U : ObeliskV6.Forms.CommonFace.Coord.M3 ℝ)
  (h : ObeliskV6.Forms.CommonFace.Coord.FixesOne U) :
  ObeliskV6.Analysis.Memory.CommonFaceGram.qform (ObeliskV6.Forms.CommonFace.Coord.quot U)
      ObeliskV6.Analysis.Memory.CommonFaceGram.Xb =
    -1 / 2 + ObeliskV6.Analysis.Memory.CommonFaceGram.leakB U / 2
-/
#guard_msgs in
#check ObeliskV6.Analysis.Memory.CommonFaceGram.leak_Xb

/--
info: 'ObeliskV6.Analysis.Memory.CommonFaceGram.leak_Xc' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Memory.CommonFaceGram.leak_Xc

/--
info: ObeliskV6.Analysis.Memory.CommonFaceGram.leak_Xc (U : ObeliskV6.Forms.CommonFace.Coord.M3 ℝ)
  (h : ObeliskV6.Forms.CommonFace.Coord.FixesOne U) :
  ObeliskV6.Analysis.Memory.CommonFaceGram.qform (ObeliskV6.Forms.CommonFace.Coord.quot U)
      ObeliskV6.Analysis.Memory.CommonFaceGram.Xc =
    -1 / 2 + ObeliskV6.Analysis.Memory.CommonFaceGram.leakC U / 2
-/
#guard_msgs in
#check ObeliskV6.Analysis.Memory.CommonFaceGram.leak_Xc

/--
info: def ObeliskV6.Analysis.Memory.CommonFaceGram.Stochastic : ObeliskV6.Forms.CommonFace.Coord.M3 ℝ → Prop :=
fun (U : ObeliskV6.Forms.CommonFace.Coord.M3 ℝ) =>
  (∀ (i j : ℕ), i < 3 → j < 3 → 0 ≤ U i j) ∧ ObeliskV6.Forms.CommonFace.Coord.FixesOne U
-/
#guard_msgs in
#print ObeliskV6.Analysis.Memory.CommonFaceGram.Stochastic

/--
info: 'ObeliskV6.Analysis.Memory.CommonFaceGram.weight_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Memory.CommonFaceGram.weight_nonneg

/--
info: ObeliskV6.Analysis.Memory.CommonFaceGram.weight_nonneg {ρ : ℝ} (hρ : ρ ≠ 0) (hρ3 : ρ * ρ = 3)
  (U : ObeliskV6.Forms.CommonFace.Coord.M3 ℝ) (hU : ObeliskV6.Analysis.Memory.CommonFaceGram.Stochastic U) (i : ℕ) :
  i < 3 →
    0 ≤
      1 +
        2 *
          ((if i = 0 then -1 / 2 else if i = 1 then -1 / 2 else 1) *
              ObeliskV6.Analysis.Memory.CommonFaceGram.x1 (ObeliskV6.Forms.CommonFace.Coord.quot U) +
            (if i = 0 then ρ / 2 else if i = 1 then -(ρ / 2) else 0) *
              ObeliskV6.Analysis.Memory.CommonFaceGram.x2 ρ (ObeliskV6.Forms.CommonFace.Coord.quot U))
-/
#guard_msgs in
#check ObeliskV6.Analysis.Memory.CommonFaceGram.weight_nonneg

/--
info: 'ObeliskV6.Analysis.Memory.CommonFaceGram.psd_lift' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Memory.CommonFaceGram.psd_lift

/--
info: ObeliskV6.Analysis.Memory.CommonFaceGram.psd_lift (g p11 p12 p22 z1 z2 : ℝ) (hA : 0 ≤ p11 - z1 * z1 - g)
  (hD : 0 ≤ p22 - z2 * z2 - g)
  (hdet : 0 ≤ (p11 - z1 * z1 - g) * (p22 - z2 * z2 - g) - (p12 - z1 * z2) * (p12 - z1 * z2)) :
  0 ≤ p11 - g ∧ 0 ≤ p22 - g ∧ 0 ≤ (p11 - g) * (p22 - g) - p12 * p12
-/
#guard_msgs in
#check ObeliskV6.Analysis.Memory.CommonFaceGram.psd_lift

/--
info: 'ObeliskV6.Analysis.Memory.CommonFaceGram.common_face_of_gram' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Memory.CommonFaceGram.common_face_of_gram

/--
info: ObeliskV6.Analysis.Memory.CommonFaceGram.common_face_of_gram (ρ g r : ℝ) (hρ : 0 < ρ) (hρ3 : ρ * ρ = 3) (hr : 0 ≤ r)
  (hr2 : r * r = 4 * g - 1) (hthr : (1 - r) * (1 - r) / 2 < g) (UA UB : ObeliskV6.Forms.CommonFace.Coord.M3 ℝ)
  (hA : ObeliskV6.Analysis.Memory.CommonFaceGram.Stochastic UA)
  (hB : ObeliskV6.Analysis.Memory.CommonFaceGram.Stochastic UB)
  (h11 :
    0 ≤
      ObeliskV6.Analysis.Memory.CommonFaceGram.qform (ObeliskV6.Forms.CommonFace.Coord.quot UA)
          (ObeliskV6.Forms.CommonFace.Coord.quot UA) -
        g)
  (h22 :
    0 ≤
      ObeliskV6.Analysis.Memory.CommonFaceGram.qform (ObeliskV6.Forms.CommonFace.Coord.quot UB)
          (ObeliskV6.Forms.CommonFace.Coord.quot UB) -
        g)
  (hdet :
    0 ≤
      (ObeliskV6.Analysis.Memory.CommonFaceGram.qform (ObeliskV6.Forms.CommonFace.Coord.quot UA)
              (ObeliskV6.Forms.CommonFace.Coord.quot UA) -
            g) *
          (ObeliskV6.Analysis.Memory.CommonFaceGram.qform (ObeliskV6.Forms.CommonFace.Coord.quot UB)
              (ObeliskV6.Forms.CommonFace.Coord.quot UB) -
            g) -
        ObeliskV6.Analysis.Memory.CommonFaceGram.qform (ObeliskV6.Forms.CommonFace.Coord.quot UA)
            (ObeliskV6.Forms.CommonFace.Coord.quot UB) *
          ObeliskV6.Analysis.Memory.CommonFaceGram.qform (ObeliskV6.Forms.CommonFace.Coord.quot UA)
            (ObeliskV6.Forms.CommonFace.Coord.quot UB)) :
  ObeliskV6.Analysis.Memory.CommonFaceGram.leakA UA + ObeliskV6.Analysis.Memory.CommonFaceGram.leakA UB ≤ 1 - r ∨
    ObeliskV6.Analysis.Memory.CommonFaceGram.leakB UA + ObeliskV6.Analysis.Memory.CommonFaceGram.leakB UB ≤ 1 - r ∨
      ObeliskV6.Analysis.Memory.CommonFaceGram.leakC UA + ObeliskV6.Analysis.Memory.CommonFaceGram.leakC UB ≤ 1 - r
-/
#guard_msgs in
#check ObeliskV6.Analysis.Memory.CommonFaceGram.common_face_of_gram
