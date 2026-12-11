import ObeliskV6.Forms.JointPorts

/-! # Guard entries for `ObeliskV6.Forms.JointPorts`. See `Guardrails.lean` for the rules. -/

set_option pp.funBinderTypes true
set_option pp.coercions.types true

/-! ## ObeliskV6.Forms.JointPorts — `core/ObeliskV6/Forms/JointPorts.lean` -/

/--
info: structure ObeliskV6.Forms.JointPorts.Mat (F : Type) : Type
number of parameters: 1
fields:
  ObeliskV6.Forms.JointPorts.Mat.p : F
  ObeliskV6.Forms.JointPorts.Mat.q : F
  ObeliskV6.Forms.JointPorts.Mat.r : F
  ObeliskV6.Forms.JointPorts.Mat.s : F
constructor:
  ObeliskV6.Forms.JointPorts.Mat.mk {F : Type} (p q r s : F) : ObeliskV6.Forms.JointPorts.Mat F
-/
#guard_msgs in
#print ObeliskV6.Forms.JointPorts.Mat

/--
info: def ObeliskV6.Forms.JointPorts.Mat.mul : {F : Type} →
  [Lean.Grind.Field F] →
    ObeliskV6.Forms.JointPorts.Mat F → ObeliskV6.Forms.JointPorts.Mat F → ObeliskV6.Forms.JointPorts.Mat F :=
fun {F : Type} [Lean.Grind.Field F] (M N : ObeliskV6.Forms.JointPorts.Mat F) =>
  { p := M.p * N.p + M.q * N.r, q := M.p * N.q + M.q * N.s, r := M.r * N.p + M.s * N.r, s := M.r * N.q + M.s * N.s }
-/
#guard_msgs in
#print ObeliskV6.Forms.JointPorts.Mat.mul

/--
info: def ObeliskV6.Forms.JointPorts.Mat.neg : {F : Type} →
  [Lean.Grind.Field F] → ObeliskV6.Forms.JointPorts.Mat F → ObeliskV6.Forms.JointPorts.Mat F :=
fun {F : Type} [Lean.Grind.Field F] (M : ObeliskV6.Forms.JointPorts.Mat F) =>
  { p := -M.p, q := -M.q, r := -M.r, s := -M.s }
-/
#guard_msgs in
#print ObeliskV6.Forms.JointPorts.Mat.neg

/--
info: def ObeliskV6.Forms.JointPorts.Mat.scal : {F : Type} → [Lean.Grind.Field F] → F → ObeliskV6.Forms.JointPorts.Mat F :=
fun {F : Type} [Lean.Grind.Field F] (x : F) => { p := x, q := 0, r := 0, s := x }
-/
#guard_msgs in
#print ObeliskV6.Forms.JointPorts.Mat.scal

/--
info: def ObeliskV6.Forms.JointPorts.Ad : {F : Type} → [Lean.Grind.Field F] → F → ObeliskV6.Forms.JointPorts.Mat F :=
fun {F : Type} [Lean.Grind.Field F] (d : F) => { p := 0, q := d, r := 1, s := 0 }
-/
#guard_msgs in
#print ObeliskV6.Forms.JointPorts.Ad

/--
info: 'ObeliskV6.Forms.JointPorts.Ad_sq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.JointPorts.Ad_sq

/--
info: ObeliskV6.Forms.JointPorts.Ad_sq {F : Type} [Lean.Grind.Field F] (d : F) :
  (ObeliskV6.Forms.JointPorts.Ad d).mul (ObeliskV6.Forms.JointPorts.Ad d) = ObeliskV6.Forms.JointPorts.Mat.scal d
-/
#guard_msgs in
#check ObeliskV6.Forms.JointPorts.Ad_sq

/--
info: 'ObeliskV6.Forms.JointPorts.anticomm_form' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.JointPorts.anticomm_form

/--
info: ObeliskV6.Forms.JointPorts.anticomm_form {F : Type} [Lean.Grind.Field F] (d : F) (hd : d ≠ 0)
  (B : ObeliskV6.Forms.JointPorts.Mat F) :
  (ObeliskV6.Forms.JointPorts.Ad d).mul B = (B.mul (ObeliskV6.Forms.JointPorts.Ad d)).neg ↔
    B.q = -(d * B.r) ∧ B.s = -B.p
-/
#guard_msgs in
#check ObeliskV6.Forms.JointPorts.anticomm_form

/--
info: 'ObeliskV6.Forms.JointPorts.form_sq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.JointPorts.form_sq

/--
info: ObeliskV6.Forms.JointPorts.form_sq {F : Type} [Lean.Grind.Field F] (d u v : F) :
  { p := u, q := -(d * v), r := v, s := -u }.mul { p := u, q := -(d * v), r := v, s := -u } =
    ObeliskV6.Forms.JointPorts.Mat.scal (u * u - d * (v * v))
-/
#guard_msgs in
#check ObeliskV6.Forms.JointPorts.form_sq

/--
info: 'ObeliskV6.Forms.JointPorts.joint_iff_norm' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.JointPorts.joint_iff_norm

/--
info: ObeliskV6.Forms.JointPorts.joint_iff_norm {F : Type} [Lean.Grind.Field F] (d e : F) (hd : d ≠ 0) :
  (∃ (B : ObeliskV6.Forms.JointPorts.Mat F),
      (ObeliskV6.Forms.JointPorts.Ad d).mul B = (B.mul (ObeliskV6.Forms.JointPorts.Ad d)).neg ∧
        B.mul B = ObeliskV6.Forms.JointPorts.Mat.scal e) ↔
    ∃ (u : F), ∃ (v : F), e = u * u - d * (v * v)
-/
#guard_msgs in
#check ObeliskV6.Forms.JointPorts.joint_iff_norm

/--
info: 'ObeliskV6.Forms.JointPorts.three_dvd_sum_sq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.JointPorts.three_dvd_sum_sq

/--
info: ObeliskV6.Forms.JointPorts.three_dvd_sum_sq (a b : Int) (h : 3 ∣ a * a + b * b) : 3 ∣ a ∧ 3 ∣ b
-/
#guard_msgs in
#check ObeliskV6.Forms.JointPorts.three_dvd_sum_sq

/--
info: 'ObeliskV6.Forms.JointPorts.no_int_2_3' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.JointPorts.no_int_2_3

/--
info: ObeliskV6.Forms.JointPorts.no_int_2_3 (a b m : Int) (h : a * a - 2 * (b * b) = 3 * (m * m)) : m = 0
-/
#guard_msgs in
#check ObeliskV6.Forms.JointPorts.no_int_2_3

/--
info: 'ObeliskV6.Forms.JointPorts.no_norm_2_3' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.JointPorts.no_norm_2_3

/--
info: ObeliskV6.Forms.JointPorts.no_norm_2_3 (u v : Rat) : u * u - 2 * (v * v) ≠ 3
-/
#guard_msgs in
#check ObeliskV6.Forms.JointPorts.no_norm_2_3

/--
info: 'ObeliskV6.Forms.JointPorts.seven_dvd_sq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.JointPorts.seven_dvd_sq

/--
info: ObeliskV6.Forms.JointPorts.seven_dvd_sq (a : Int) (h : 7 ∣ a * a) : 7 ∣ a
-/
#guard_msgs in
#check ObeliskV6.Forms.JointPorts.seven_dvd_sq

/--
info: 'ObeliskV6.Forms.JointPorts.no_sqrt7_int' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.JointPorts.no_sqrt7_int

/--
info: ObeliskV6.Forms.JointPorts.no_sqrt7_int (a b : Int) (h : a * a = 7 * (b * b)) : b = 0
-/
#guard_msgs in
#check ObeliskV6.Forms.JointPorts.no_sqrt7_int

/--
info: 'ObeliskV6.Forms.JointPorts.pair_differs' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.JointPorts.pair_differs

/--
info: ObeliskV6.Forms.JointPorts.pair_differs :
  ¬ObeliskV6.Forms.SquareClass.IsSquare 2 ∧
    ¬ObeliskV6.Forms.SquareClass.IsSquare 3 ∧
      ¬ObeliskV6.Forms.SquareClass.IsSquare 7 ∧
        (∃ (B : ObeliskV6.Forms.JointPorts.Mat Rat),
            (ObeliskV6.Forms.JointPorts.Ad 2).mul B = (B.mul (ObeliskV6.Forms.JointPorts.Ad 2)).neg ∧
              B.mul B = ObeliskV6.Forms.JointPorts.Mat.scal 7) ∧
          ¬∃ (B : ObeliskV6.Forms.JointPorts.Mat Rat),
              (ObeliskV6.Forms.JointPorts.Ad 2).mul B = (B.mul (ObeliskV6.Forms.JointPorts.Ad 2)).neg ∧
                B.mul B = ObeliskV6.Forms.JointPorts.Mat.scal 3
-/
#guard_msgs in
#check ObeliskV6.Forms.JointPorts.pair_differs

/--
info: def ObeliskV6.Forms.JointPorts.Zm : {F : Type} → [Lean.Grind.Field F] → ObeliskV6.Forms.JointPorts.Mat F :=
fun {F : Type} [Lean.Grind.Field F] => { p := 1, q := 0, r := 0, s := -1 }
-/
#guard_msgs in
#print ObeliskV6.Forms.JointPorts.Zm

/--
info: def ObeliskV6.Forms.JointPorts.Jm : {F : Type} → [Lean.Grind.Field F] → ObeliskV6.Forms.JointPorts.Mat F :=
fun {F : Type} [Lean.Grind.Field F] => { p := 0, q := -1, r := 1, s := 0 }
-/
#guard_msgs in
#print ObeliskV6.Forms.JointPorts.Jm

/--
info: def ObeliskV6.Forms.JointPorts.Fm : {F : Type} → [Lean.Grind.Field F] → ObeliskV6.Forms.JointPorts.Mat F :=
fun {F : Type} [Lean.Grind.Field F] => { p := 1, q := 1, r := -1, s := 1 }
-/
#guard_msgs in
#print ObeliskV6.Forms.JointPorts.Fm

/--
info: def ObeliskV6.Forms.JointPorts.Fi : {F : Type} → [Lean.Grind.Field F] → ObeliskV6.Forms.JointPorts.Mat F :=
fun {F : Type} [Lean.Grind.Field F] => { p := 1, q := -1, r := 1, s := 1 }
-/
#guard_msgs in
#print ObeliskV6.Forms.JointPorts.Fi

/--
info: 'ObeliskV6.Forms.JointPorts.harmonic_D8' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.JointPorts.harmonic_D8

/--
info: ObeliskV6.Forms.JointPorts.harmonic_D8 {F : Type} [Lean.Grind.Field F] :
  ObeliskV6.Forms.JointPorts.Fm.mul ObeliskV6.Forms.JointPorts.Fm = { p := 0, q := 2, r := -2, s := 0 } ∧
    (ObeliskV6.Forms.JointPorts.Fm.mul ObeliskV6.Forms.JointPorts.Fm).mul
          (ObeliskV6.Forms.JointPorts.Fm.mul ObeliskV6.Forms.JointPorts.Fm) =
        ObeliskV6.Forms.JointPorts.Mat.scal (-4) ∧
      ObeliskV6.Forms.JointPorts.Zm.mul ObeliskV6.Forms.JointPorts.Zm = ObeliskV6.Forms.JointPorts.Mat.scal 1 ∧
        (ObeliskV6.Forms.JointPorts.Zm.mul ObeliskV6.Forms.JointPorts.Fm).mul ObeliskV6.Forms.JointPorts.Zm =
            ObeliskV6.Forms.JointPorts.Fi ∧
          ObeliskV6.Forms.JointPorts.Fm.mul ObeliskV6.Forms.JointPorts.Fi = ObeliskV6.Forms.JointPorts.Mat.scal 2
-/
#guard_msgs in
#check ObeliskV6.Forms.JointPorts.harmonic_D8

/--
info: 'ObeliskV6.Forms.JointPorts.involution_fixing_infty' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.JointPorts.involution_fixing_infty

/--
info: ObeliskV6.Forms.JointPorts.involution_fixing_infty {F : Type} [Lean.Grind.Field F] (h2 : 2 ≠ 0) (α β : F)
  (hinv : ∀ (x : F), α * (α * x + β) + β = x) (hne : ¬(α = 1 ∧ β = 0)) : α = -1
-/
#guard_msgs in
#check ObeliskV6.Forms.JointPorts.involution_fixing_infty

/--
info: 'ObeliskV6.Forms.JointPorts.add_from_involutions' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.JointPorts.add_from_involutions

/--
info: ObeliskV6.Forms.JointPorts.add_from_involutions {F : Type} [Lean.Grind.Field F] (c x : F) : c - (0 - x) = x + c
-/
#guard_msgs in
#check ObeliskV6.Forms.JointPorts.add_from_involutions

/--
info: 'ObeliskV6.Forms.JointPorts.mul_from_involutions' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.JointPorts.mul_from_involutions

/--
info: ObeliskV6.Forms.JointPorts.mul_from_involutions {F : Type} [Lean.Grind.Field F] (c x : F) (hx : x ≠ 0) :
  c / (1 / x) = c * x
-/
#guard_msgs in
#check ObeliskV6.Forms.JointPorts.mul_from_involutions
