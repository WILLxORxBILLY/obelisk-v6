import ObeliskV6.Analysis.LadderSqOne

/-! # Guard entries for `ObeliskV6.Analysis.LadderSqOne`. See `Guardrails.lean` for the rules. -/

set_option pp.funBinderTypes true
set_option pp.coercions.types true

/-! ## ObeliskV6.Analysis.LadderSqOne — `ObeliskV6/Analysis/LadderSqOne.lean` -/

/--
info: @[reducible] def ObeliskV6.Analysis.LadderSqOne.KZ : ℕ → Type :=
fun (m : ℕ) => (ℕ → ObeliskV6.Analysis.LadderBound.V m) → ℤ
-/
#guard_msgs in
#print ObeliskV6.Analysis.LadderSqOne.KZ

/--
info: def ObeliskV6.Analysis.LadderSqOne.lift : {m : ℕ} →
  ObeliskV6.Analysis.LadderQuillen.K m → ObeliskV6.Analysis.LadderSqOne.KZ m :=
fun {m : ℕ} (F : ObeliskV6.Analysis.LadderQuillen.K m) (g : ℕ → ObeliskV6.Analysis.LadderBound.V m) => (↑(F g).val : ℤ)
-/
#guard_msgs in
#print ObeliskV6.Analysis.LadderSqOne.lift

/--
info: def ObeliskV6.Analysis.LadderSqOne.bockH : {m : ℕ} →
  ℕ → ObeliskV6.Analysis.LadderQuillen.K m → ObeliskV6.Analysis.LadderQuillen.K m :=
fun {m : ℕ} (k : ℕ) (F : ObeliskV6.Analysis.LadderQuillen.K m) (g : ℕ → ObeliskV6.Analysis.LadderBound.V m) =>
  (↑(ObeliskV6.Analysis.LadderExponentTwo.hd k (ObeliskV6.Analysis.LadderSqOne.lift F) g / 2) : ZMod 2)
-/
#guard_msgs in
#print ObeliskV6.Analysis.LadderSqOne.bockH

/--
info: 'ObeliskV6.Analysis.LadderSqOne.cast_lift' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.LadderSqOne.cast_lift

/--
info: ObeliskV6.Analysis.LadderSqOne.cast_lift {m : ℕ} (F : ObeliskV6.Analysis.LadderQuillen.K m)
  (g : ℕ → ObeliskV6.Analysis.LadderBound.V m) : (↑(ObeliskV6.Analysis.LadderSqOne.lift F g) : ZMod 2) = F g
-/
#guard_msgs in
#check ObeliskV6.Analysis.LadderSqOne.cast_lift

/--
info: 'ObeliskV6.Analysis.LadderSqOne.hd_cast' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.LadderSqOne.hd_cast

/--
info: ObeliskV6.Analysis.LadderSqOne.hd_cast {m : ℕ} (k : ℕ) (F : ObeliskV6.Analysis.LadderSqOne.KZ m)
  (g : ℕ → ObeliskV6.Analysis.LadderBound.V m) :
  (↑(ObeliskV6.Analysis.LadderExponentTwo.hd k F g) : ZMod 2) =
    ObeliskV6.Analysis.LadderExponentTwo.hd k (fun (g : ℕ → ObeliskV6.Analysis.LadderBound.V m) => (↑(F g) : ZMod 2)) g
-/
#guard_msgs in
#check ObeliskV6.Analysis.LadderSqOne.hd_cast

/--
info: 'ObeliskV6.Analysis.LadderSqOne.two_dvd_hd_lift' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.LadderSqOne.two_dvd_hd_lift

/--
info: ObeliskV6.Analysis.LadderSqOne.two_dvd_hd_lift {m k : ℕ} {F : ObeliskV6.Analysis.LadderQuillen.K m}
  (hF : ObeliskV6.Analysis.LadderQuillen.Cocycle k F) (g : ℕ → ObeliskV6.Analysis.LadderBound.V m) :
  2 ∣ ObeliskV6.Analysis.LadderExponentTwo.hd k (ObeliskV6.Analysis.LadderSqOne.lift F) g
-/
#guard_msgs in
#check ObeliskV6.Analysis.LadderSqOne.two_dvd_hd_lift

/--
info: 'ObeliskV6.Analysis.LadderSqOne.val_mul_zmod' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.LadderSqOne.val_mul_zmod

/--
info: ObeliskV6.Analysis.LadderSqOne.val_mul_zmod (x y : ZMod 2) : (↑(x * y).val : ℤ) = (↑x.val : ℤ) * (↑y.val : ℤ)
-/
#guard_msgs in
#check ObeliskV6.Analysis.LadderSqOne.val_mul_zmod

/--
info: 'ObeliskV6.Analysis.LadderSqOne.val_add_zmod' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.LadderSqOne.val_add_zmod

/--
info: ObeliskV6.Analysis.LadderSqOne.val_add_zmod (x y : ZMod 2) :
  (↑(x + y).val : ℤ) = (↑x.val : ℤ) + (↑y.val : ℤ) - 2 * ((↑x.val : ℤ) * (↑y.val : ℤ))
-/
#guard_msgs in
#check ObeliskV6.Analysis.LadderSqOne.val_add_zmod

/--
info: def ObeliskV6.Analysis.LadderSqOne.cupZ : {m : ℕ} →
  (ObeliskV6.Analysis.LadderBound.V m → ℤ) →
    ObeliskV6.Analysis.LadderSqOne.KZ m → ObeliskV6.Analysis.LadderSqOne.KZ m :=
fun {m : ℕ} (f : ObeliskV6.Analysis.LadderBound.V m → ℤ) (F : ObeliskV6.Analysis.LadderSqOne.KZ m)
    (g : ℕ → ObeliskV6.Analysis.LadderBound.V m) =>
  f (g 1 - g 0) * F (ObeliskV6.Analysis.LadderQuillen.shift 1 g)
-/
#guard_msgs in
#print ObeliskV6.Analysis.LadderSqOne.cupZ

/--
info: 'ObeliskV6.Analysis.LadderSqOne.cupZ_face_succ_succ' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.LadderSqOne.cupZ_face_succ_succ

/--
info: ObeliskV6.Analysis.LadderSqOne.cupZ_face_succ_succ {m : ℕ} (f : ObeliskV6.Analysis.LadderBound.V m → ℤ)
  (F : ObeliskV6.Analysis.LadderSqOne.KZ m) (i : ℕ) (g : ℕ → ObeliskV6.Analysis.LadderBound.V m) :
  ObeliskV6.Analysis.LadderSqOne.cupZ f F (ObeliskV6.Analysis.LadderExponentTwo.face (i + 1 + 1) g) =
    f (g 1 - g 0) * F (ObeliskV6.Analysis.LadderExponentTwo.face (i + 1) (ObeliskV6.Analysis.LadderQuillen.shift 1 g))
-/
#guard_msgs in
#check ObeliskV6.Analysis.LadderSqOne.cupZ_face_succ_succ

/--
info: 'ObeliskV6.Analysis.LadderSqOne.cupZ_face_one' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.LadderSqOne.cupZ_face_one

/--
info: ObeliskV6.Analysis.LadderSqOne.cupZ_face_one {m : ℕ} (f : ObeliskV6.Analysis.LadderBound.V m → ℤ)
  (F : ObeliskV6.Analysis.LadderSqOne.KZ m) (g : ℕ → ObeliskV6.Analysis.LadderBound.V m) :
  ObeliskV6.Analysis.LadderSqOne.cupZ f F (ObeliskV6.Analysis.LadderExponentTwo.face 1 g) =
    f (g 2 - g 0) * F (ObeliskV6.Analysis.LadderQuillen.shift 2 g)
-/
#guard_msgs in
#check ObeliskV6.Analysis.LadderSqOne.cupZ_face_one

/--
info: 'ObeliskV6.Analysis.LadderSqOne.cupZ_face_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.LadderSqOne.cupZ_face_zero

/--
info: ObeliskV6.Analysis.LadderSqOne.cupZ_face_zero {m : ℕ} (f : ObeliskV6.Analysis.LadderBound.V m → ℤ)
  (F : ObeliskV6.Analysis.LadderSqOne.KZ m) (g : ℕ → ObeliskV6.Analysis.LadderBound.V m) :
  ObeliskV6.Analysis.LadderSqOne.cupZ f F (ObeliskV6.Analysis.LadderExponentTwo.face 0 g) =
    f (g 2 - g 1) * F (ObeliskV6.Analysis.LadderQuillen.shift 2 g)
-/
#guard_msgs in
#check ObeliskV6.Analysis.LadderSqOne.cupZ_face_zero

/--
info: 'ObeliskV6.Analysis.LadderSqOne.hd_cupZ' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.LadderSqOne.hd_cupZ

/--
info: ObeliskV6.Analysis.LadderSqOne.hd_cupZ {m : ℕ} (f : ObeliskV6.Analysis.LadderBound.V m → ℤ)
  (F : ObeliskV6.Analysis.LadderSqOne.KZ m) (k : ℕ) (g : ℕ → ObeliskV6.Analysis.LadderBound.V m) :
  ObeliskV6.Analysis.LadderExponentTwo.hd (k + 1) (ObeliskV6.Analysis.LadderSqOne.cupZ f F) g =
    (f (g 1 - g 0) + f (g 2 - g 1) - f (g 2 - g 0)) * F (ObeliskV6.Analysis.LadderQuillen.shift 2 g) -
      f (g 1 - g 0) * ObeliskV6.Analysis.LadderExponentTwo.hd k F (ObeliskV6.Analysis.LadderQuillen.shift 1 g)
-/
#guard_msgs in
#check ObeliskV6.Analysis.LadderSqOne.hd_cupZ

/--
info: 'ObeliskV6.Analysis.LadderSqOne.lift_cup1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.LadderSqOne.lift_cup1

/--
info: ObeliskV6.Analysis.LadderSqOne.lift_cup1 {m : ℕ} (a : ObeliskV6.Analysis.LadderBound.V m → ZMod 2)
  (F : ObeliskV6.Analysis.LadderQuillen.K m) :
  ObeliskV6.Analysis.LadderSqOne.lift (ObeliskV6.Analysis.LadderQuillen.cup1 a F) =
    ObeliskV6.Analysis.LadderSqOne.cupZ (fun (v : ObeliskV6.Analysis.LadderBound.V m) => (↑(a v).val : ℤ))
      (ObeliskV6.Analysis.LadderSqOne.lift F)
-/
#guard_msgs in
#check ObeliskV6.Analysis.LadderSqOne.lift_cup1

/--
info: 'ObeliskV6.Analysis.LadderSqOne.bit_hom' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.LadderSqOne.bit_hom

/--
info: ObeliskV6.Analysis.LadderSqOne.bit_hom {m : ℕ} (a : ObeliskV6.Analysis.LadderBound.V m →+ ZMod 2)
  (v w : ObeliskV6.Analysis.LadderBound.V m) :
  (↑((a : ObeliskV6.Analysis.LadderBound.V m → ZMod 2) v).val : ℤ) +
        (↑((a : ObeliskV6.Analysis.LadderBound.V m → ZMod 2) w).val : ℤ) -
      (↑((a : ObeliskV6.Analysis.LadderBound.V m → ZMod 2) (v + w)).val : ℤ) =
    2 *
      ((↑((a : ObeliskV6.Analysis.LadderBound.V m → ZMod 2) v).val : ℤ) *
        (↑((a : ObeliskV6.Analysis.LadderBound.V m → ZMod 2) w).val : ℤ))
-/
#guard_msgs in
#check ObeliskV6.Analysis.LadderSqOne.bit_hom

/--
info: 'ObeliskV6.Analysis.LadderSqOne.bockH_cup1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.LadderSqOne.bockH_cup1

/--
info: ObeliskV6.Analysis.LadderSqOne.bockH_cup1 {m : ℕ} (a : ObeliskV6.Analysis.LadderBound.V m →+ ZMod 2) {k : ℕ}
  {F : ObeliskV6.Analysis.LadderQuillen.K m} (hF : ObeliskV6.Analysis.LadderQuillen.Cocycle k F)
  (g : ℕ → ObeliskV6.Analysis.LadderBound.V m) :
  ObeliskV6.Analysis.LadderSqOne.bockH (k + 1)
      (ObeliskV6.Analysis.LadderQuillen.cup1 (⇑a : ObeliskV6.Analysis.LadderBound.V m → ZMod 2) F) g =
    ObeliskV6.Analysis.LadderQuillen.cup1 (⇑a : ObeliskV6.Analysis.LadderBound.V m → ZMod 2)
        (ObeliskV6.Analysis.LadderQuillen.cup1 (⇑a : ObeliskV6.Analysis.LadderBound.V m → ZMod 2) F) g +
      ObeliskV6.Analysis.LadderQuillen.cup1 (⇑a : ObeliskV6.Analysis.LadderBound.V m → ZMod 2)
        (ObeliskV6.Analysis.LadderSqOne.bockH k F) g
-/
#guard_msgs in
#check ObeliskV6.Analysis.LadderSqOne.bockH_cup1

/--
info: 'ObeliskV6.Analysis.LadderSqOne.hd_lin' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.LadderSqOne.hd_lin

/--
info: ObeliskV6.Analysis.LadderSqOne.hd_lin {m : ℕ} (k : ℕ) (A B C : ObeliskV6.Analysis.LadderSqOne.KZ m)
  (g : ℕ → ObeliskV6.Analysis.LadderBound.V m) :
  ObeliskV6.Analysis.LadderExponentTwo.hd k (fun (g : ℕ → ObeliskV6.Analysis.LadderBound.V m) => A g + B g - 2 * C g)
      g =
    ObeliskV6.Analysis.LadderExponentTwo.hd k A g + ObeliskV6.Analysis.LadderExponentTwo.hd k B g -
      2 * ObeliskV6.Analysis.LadderExponentTwo.hd k C g
-/
#guard_msgs in
#check ObeliskV6.Analysis.LadderSqOne.hd_lin

/--
info: 'ObeliskV6.Analysis.LadderSqOne.local_mul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.LadderSqOne.local_mul

/--
info: ObeliskV6.Analysis.LadderSqOne.local_mul {m k : ℕ} {F F' : ObeliskV6.Analysis.LadderQuillen.K m}
  (h : ObeliskV6.Analysis.LadderExponentTwo.Local k F) (h' : ObeliskV6.Analysis.LadderExponentTwo.Local k F') :
  ObeliskV6.Analysis.LadderExponentTwo.Local k fun (g : ℕ → ObeliskV6.Analysis.LadderBound.V m) => F g * F' g
-/
#guard_msgs in
#check ObeliskV6.Analysis.LadderSqOne.local_mul

/--
info: 'ObeliskV6.Analysis.LadderSqOne.invariant_mul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.LadderSqOne.invariant_mul

/--
info: ObeliskV6.Analysis.LadderSqOne.invariant_mul {m : ℕ} {F F' : ObeliskV6.Analysis.LadderQuillen.K m}
  (h : ObeliskV6.Analysis.LadderExponentTwo.Invariant F) (h' : ObeliskV6.Analysis.LadderExponentTwo.Invariant F') :
  ObeliskV6.Analysis.LadderExponentTwo.Invariant fun (g : ℕ → ObeliskV6.Analysis.LadderBound.V m) => F g * F' g
-/
#guard_msgs in
#check ObeliskV6.Analysis.LadderSqOne.invariant_mul

/--
info: 'ObeliskV6.Analysis.LadderSqOne.bockH_add' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.LadderSqOne.bockH_add

/--
info: ObeliskV6.Analysis.LadderSqOne.bockH_add {m k : ℕ} {F F' : ObeliskV6.Analysis.LadderQuillen.K m}
  (hl : ObeliskV6.Analysis.LadderExponentTwo.Local k F) (hi : ObeliskV6.Analysis.LadderExponentTwo.Invariant F)
  (hc : ObeliskV6.Analysis.LadderQuillen.Cocycle k F) (hl' : ObeliskV6.Analysis.LadderExponentTwo.Local k F')
  (hi' : ObeliskV6.Analysis.LadderExponentTwo.Invariant F') (hc' : ObeliskV6.Analysis.LadderQuillen.Cocycle k F') :
  ObeliskV6.Analysis.LadderQuillen.Exact (k + 1)
    (ObeliskV6.Analysis.LadderSqOne.bockH k (F + F') + ObeliskV6.Analysis.LadderSqOne.bockH k F +
      ObeliskV6.Analysis.LadderSqOne.bockH k F')
-/
#guard_msgs in
#check ObeliskV6.Analysis.LadderSqOne.bockH_add

/--
info: 'ObeliskV6.Analysis.LadderSqOne.local_hd' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.LadderSqOne.local_hd

/--
info: ObeliskV6.Analysis.LadderSqOne.local_hd.{u_1} {m k : ℕ} {A : Type u_1} [CommRing A]
  {E : (ℕ → ObeliskV6.Analysis.LadderBound.V m) → A} (h : ObeliskV6.Analysis.LadderExponentTwo.Local k E) :
  ObeliskV6.Analysis.LadderExponentTwo.Local (k + 1) (ObeliskV6.Analysis.LadderExponentTwo.hd k E)
-/
#guard_msgs in
#check ObeliskV6.Analysis.LadderSqOne.local_hd

/--
info: 'ObeliskV6.Analysis.LadderSqOne.invariant_hd' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.LadderSqOne.invariant_hd

/--
info: ObeliskV6.Analysis.LadderSqOne.invariant_hd.{u_1} {m k : ℕ} {A : Type u_1} [CommRing A]
  {E : (ℕ → ObeliskV6.Analysis.LadderBound.V m) → A} (h : ObeliskV6.Analysis.LadderExponentTwo.Invariant E) :
  ObeliskV6.Analysis.LadderExponentTwo.Invariant (ObeliskV6.Analysis.LadderExponentTwo.hd k E)
-/
#guard_msgs in
#check ObeliskV6.Analysis.LadderSqOne.invariant_hd

/--
info: 'ObeliskV6.Analysis.LadderSqOne.hd_hd' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.LadderSqOne.hd_hd

/--
info: ObeliskV6.Analysis.LadderSqOne.hd_hd {m k : ℕ} {E : ObeliskV6.Analysis.LadderSqOne.KZ m}
  (hl : ObeliskV6.Analysis.LadderExponentTwo.Local k E) (hi : ObeliskV6.Analysis.LadderExponentTwo.Invariant E)
  (g : ℕ → ObeliskV6.Analysis.LadderBound.V m) :
  ObeliskV6.Analysis.LadderExponentTwo.hd (k + 1) (ObeliskV6.Analysis.LadderExponentTwo.hd k E) g = 0
-/
#guard_msgs in
#check ObeliskV6.Analysis.LadderSqOne.hd_hd

/--
info: 'ObeliskV6.Analysis.LadderSqOne.bockH_exact' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.LadderSqOne.bockH_exact

/--
info: ObeliskV6.Analysis.LadderSqOne.bockH_exact {m k : ℕ} {F : ObeliskV6.Analysis.LadderQuillen.K m}
  (h : ObeliskV6.Analysis.LadderQuillen.Exact (k + 1) F) :
  ObeliskV6.Analysis.LadderQuillen.Exact (k + 2) (ObeliskV6.Analysis.LadderSqOne.bockH (k + 1) F)
-/
#guard_msgs in
#check ObeliskV6.Analysis.LadderSqOne.bockH_exact

/--
info: 'ObeliskV6.Analysis.LadderSqOne.bockH_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.LadderSqOne.bockH_zero

/--
info: ObeliskV6.Analysis.LadderSqOne.bockH_zero {m : ℕ} (k : ℕ) : ObeliskV6.Analysis.LadderSqOne.bockH k 0 = 0
-/
#guard_msgs in
#check ObeliskV6.Analysis.LadderSqOne.bockH_zero

/--
info: 'ObeliskV6.Analysis.LadderSqOne.bockH_congr' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.LadderSqOne.bockH_congr

/--
info: ObeliskV6.Analysis.LadderSqOne.bockH_congr {m k : ℕ} {F F' : ObeliskV6.Analysis.LadderQuillen.K m}
  (h : ∀ (g : ℕ → ObeliskV6.Analysis.LadderBound.V m), F g = F' g) :
  ObeliskV6.Analysis.LadderSqOne.bockH k F = ObeliskV6.Analysis.LadderSqOne.bockH k F'
-/
#guard_msgs in
#check ObeliskV6.Analysis.LadderSqOne.bockH_congr

/--
info: 'ObeliskV6.Analysis.LadderSqOne.bockH_resp' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.LadderSqOne.bockH_resp

/--
info: ObeliskV6.Analysis.LadderSqOne.bockH_resp {m k : ℕ} {F G : ObeliskV6.Analysis.LadderQuillen.K m}
  (hl : ObeliskV6.Analysis.LadderExponentTwo.Local (k + 1) F) (hi : ObeliskV6.Analysis.LadderExponentTwo.Invariant F)
  (hc : ObeliskV6.Analysis.LadderQuillen.Cocycle (k + 1) F) (hl' : ObeliskV6.Analysis.LadderExponentTwo.Local (k + 1) G)
  (hi' : ObeliskV6.Analysis.LadderExponentTwo.Invariant G) (hc' : ObeliskV6.Analysis.LadderQuillen.Cocycle (k + 1) G)
  (h : ObeliskV6.Analysis.LadderQuillen.Exact (k + 1) (F + G)) :
  ObeliskV6.Analysis.LadderQuillen.Exact (k + 2)
    (ObeliskV6.Analysis.LadderSqOne.bockH (k + 1) F + ObeliskV6.Analysis.LadderSqOne.bockH (k + 1) G)
-/
#guard_msgs in
#check ObeliskV6.Analysis.LadderSqOne.bockH_resp

/--
info: 'ObeliskV6.Analysis.LadderSqOne.constantCoeff_Sq1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.LadderSqOne.constantCoeff_Sq1

/--
info: ObeliskV6.Analysis.LadderSqOne.constantCoeff_Sq1 {m : ℕ} (p : ObeliskV6.Analysis.LadderBound.R m) :
  (MvPolynomial.constantCoeff : MvPolynomial (Fin m) (ZMod 2) → ZMod 2)
      ((ObeliskV6.Analysis.LadderBound.Sq1 m : ObeliskV6.Analysis.LadderBound.R m → ObeliskV6.Analysis.LadderBound.R m)
        p) =
    0
-/
#guard_msgs in
#check ObeliskV6.Analysis.LadderSqOne.constantCoeff_Sq1

/--
info: 'ObeliskV6.Analysis.LadderSqOne.bockH_const' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.LadderSqOne.bockH_const

/--
info: ObeliskV6.Analysis.LadderSqOne.bockH_const {m : ℕ} (k : ℕ) {F : ObeliskV6.Analysis.LadderQuillen.K m}
  (h : ∀ (g : ℕ → ObeliskV6.Analysis.LadderBound.V m), F g = if k = 0 then F fun (x : ℕ) => 0 else 0)
  (g : ℕ → ObeliskV6.Analysis.LadderBound.V m) : ObeliskV6.Analysis.LadderSqOne.bockH k F g = 0
-/
#guard_msgs in
#check ObeliskV6.Analysis.LadderSqOne.bockH_const

/--
info: 'ObeliskV6.Analysis.LadderSqOne.bockH_phi' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.LadderSqOne.bockH_phi

/--
info: ObeliskV6.Analysis.LadderSqOne.bockH_phi {m : ℕ} (P : ObeliskV6.Analysis.LadderBound.R m) (k : ℕ) :
  ObeliskV6.Analysis.LadderQuillen.Exact (k + 1)
    (ObeliskV6.Analysis.LadderSqOne.bockH k (ObeliskV6.Analysis.LadderQuillen.phi m k P) +
      ObeliskV6.Analysis.LadderQuillen.phi m (k + 1)
        ((ObeliskV6.Analysis.LadderBound.Sq1 m :
            ObeliskV6.Analysis.LadderBound.R m → ObeliskV6.Analysis.LadderBound.R m)
          P))
-/
#guard_msgs in
#check ObeliskV6.Analysis.LadderSqOne.bockH_phi

/--
info: 'ObeliskV6.Analysis.LadderSqOne.homog_inhom_phi' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.LadderSqOne.homog_inhom_phi

/--
info: ObeliskV6.Analysis.LadderSqOne.homog_inhom_phi {m k : ℕ} (P : ObeliskV6.Analysis.LadderBound.R m) :
  ObeliskV6.Analysis.LadderExponentTwo.homog
      (ObeliskV6.Analysis.LadderExponentTwo.inhom k (ObeliskV6.Analysis.LadderQuillen.phi m k P)) =
    ObeliskV6.Analysis.LadderQuillen.phi m k P
-/
#guard_msgs in
#check ObeliskV6.Analysis.LadderSqOne.homog_inhom_phi

/--
info: 'ObeliskV6.Analysis.LadderSqOne.cocycleB_inhom' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.LadderSqOne.cocycleB_inhom

/--
info: ObeliskV6.Analysis.LadderSqOne.cocycleB_inhom {m k : ℕ} (P : ObeliskV6.Analysis.LadderBound.R m) :
  ObeliskV6.Analysis.LadderBound.CocycleB
    (ObeliskV6.Analysis.LadderExponentTwo.inhom k (ObeliskV6.Analysis.LadderQuillen.phi m k P))
-/
#guard_msgs in
#check ObeliskV6.Analysis.LadderSqOne.cocycleB_inhom

/--
info: 'ObeliskV6.Analysis.LadderSqOne.theta_inhom' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.LadderSqOne.theta_inhom

/--
info: ObeliskV6.Analysis.LadderSqOne.theta_inhom {m k : ℕ} {P : ObeliskV6.Analysis.LadderBound.R m}
  (hP : MvPolynomial.IsHomogeneous P k) :
  ObeliskV6.Analysis.LadderQuillen.theta m k
      (ObeliskV6.Analysis.LadderExponentTwo.inhom k (ObeliskV6.Analysis.LadderQuillen.phi m k P)) =
    P
-/
#guard_msgs in
#check ObeliskV6.Analysis.LadderSqOne.theta_inhom

/--
info: 'ObeliskV6.Analysis.LadderSqOne.sqOneImage' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.LadderSqOne.sqOneImage

/--
info: ObeliskV6.Analysis.LadderSqOne.sqOneImage :
  ObeliskV6.Analysis.LadderBound.SqOneImage ObeliskV6.Analysis.LadderQuillen.theta
-/
#guard_msgs in
#check ObeliskV6.Analysis.LadderSqOne.sqOneImage

/--
info: 'ObeliskV6.Analysis.LadderSqOne.ladder_exists_proved' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.LadderSqOne.ladder_exists_proved

/--
info: ObeliskV6.Analysis.LadderSqOne.ladder_exists_proved {n d : ℕ} (hn : 2 ≤ n) (hd : d + 1 = 2 ^ n - 2) :
  ∃ (f : ObeliskV6.Analysis.LadderBound.QCochain n (d + 1)),
    ObeliskV6.Analysis.LadderBound.CocycleQ f ∧
      ObeliskV6.Analysis.LadderBound.VanishesOnProper f ∧
        ¬ObeliskV6.Analysis.LadderBound.CoboundaryQ f ∧
          ObeliskV6.Analysis.LadderQuillen.theta n (d + 2) (ObeliskV6.Analysis.LadderBound.bock f) =
            ObeliskV6.Analysis.LadderBound.L n
-/
#guard_msgs in
#check ObeliskV6.Analysis.LadderSqOne.ladder_exists_proved
