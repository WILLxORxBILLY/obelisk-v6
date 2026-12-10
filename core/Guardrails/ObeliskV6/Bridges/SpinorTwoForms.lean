import ObeliskV6.Bridges.SpinorTwoForms

/-! # Guard entries for `ObeliskV6.Bridges.SpinorTwoForms`. See `Guardrails.lean` for the rules. -/

set_option pp.funBinderTypes true
set_option pp.coercions.types true

/-! ## ObeliskV6.Bridges.SpinorTwoForms — `core/ObeliskV6/Bridges/SpinorTwoForms.lean` -/

/--
info: def ObeliskV6.Bridges.SpinorTwoForms.adjM : ObeliskV6.Forms.Hermitian.MC → ObeliskV6.Forms.Hermitian.MC :=
fun (M : ObeliskV6.Forms.Hermitian.MC) => { a := M.d, b := -M.b, c := -M.c, d := M.a }
-/
#guard_msgs in
#print ObeliskV6.Bridges.SpinorTwoForms.adjM

/--
info: def ObeliskV6.Bridges.SpinorTwoForms.subM : ObeliskV6.Forms.Hermitian.MC →
  ObeliskV6.Forms.Hermitian.MC → ObeliskV6.Forms.Hermitian.MC :=
fun (A B : ObeliskV6.Forms.Hermitian.MC) => { a := A.a - B.a, b := A.b - B.b, c := A.c - B.c, d := A.d - B.d }
-/
#guard_msgs in
#print ObeliskV6.Bridges.SpinorTwoForms.subM

/--
info: def ObeliskV6.Bridges.SpinorTwoForms.addM : ObeliskV6.Forms.Hermitian.MC →
  ObeliskV6.Forms.Hermitian.MC → ObeliskV6.Forms.Hermitian.MC :=
fun (A B : ObeliskV6.Forms.Hermitian.MC) => { a := A.a + B.a, b := A.b + B.b, c := A.c + B.c, d := A.d + B.d }
-/
#guard_msgs in
#print ObeliskV6.Bridges.SpinorTwoForms.addM

/--
info: def ObeliskV6.Bridges.SpinorTwoForms.pairM : ObeliskV6.Forms.Hermitian.MC →
  ObeliskV6.Forms.Hermitian.MC → ObeliskV6.Forms.Hermitian.MC :=
fun (P Q : ObeliskV6.Forms.Hermitian.MC) =>
  ObeliskV6.Bridges.SpinorTwoForms.subM
    (ObeliskV6.Forms.HarmonicQuadruple.M2.mul P (ObeliskV6.Bridges.SpinorTwoForms.adjM Q))
    (ObeliskV6.Forms.HarmonicQuadruple.M2.mul Q (ObeliskV6.Bridges.SpinorTwoForms.adjM P))
-/
#guard_msgs in
#print ObeliskV6.Bridges.SpinorTwoForms.pairM

/--
info: def ObeliskV6.Bridges.SpinorTwoForms.dualPair : ObeliskV6.Forms.Hermitian.MC →
  ObeliskV6.Forms.Hermitian.MC → ObeliskV6.Forms.Hermitian.MC :=
fun (P Q : ObeliskV6.Forms.Hermitian.MC) =>
  ObeliskV6.Bridges.SpinorTwoForms.subM
    (ObeliskV6.Forms.HarmonicQuadruple.M2.mul (ObeliskV6.Bridges.SpinorTwoForms.adjM P) Q)
    (ObeliskV6.Forms.HarmonicQuadruple.M2.mul (ObeliskV6.Bridges.SpinorTwoForms.adjM Q) P)
-/
#guard_msgs in
#print ObeliskV6.Bridges.SpinorTwoForms.dualPair

/--
info: def ObeliskV6.Bridges.SpinorTwoForms.sigmaM : ObeliskV6.Forms.Gauss.GQ →
  ObeliskV6.Forms.Gauss.GQ → ObeliskV6.Forms.Gauss.GQ → ObeliskV6.Forms.Hermitian.MC :=
fun (z1 z2 z3 : ObeliskV6.Forms.Gauss.GQ) =>
  { a := z3, b := z1 - ObeliskV6.Forms.Gauss.GQ.I * z2, c := z1 + ObeliskV6.Forms.Gauss.GQ.I * z2, d := -z3 }
-/
#guard_msgs in
#print ObeliskV6.Bridges.SpinorTwoForms.sigmaM

/--
info: def ObeliskV6.Bridges.SpinorTwoForms.twoForm : Rat →
  Rat → Rat → Rat → Rat → Rat → Rat → Rat → ObeliskV6.Bridges.LorentzCone.F2 :=
fun (t x y z t' x' y' z' : Rat) (k : Nat) =>
  ObeliskV6.Forms.Hermitian.rq
    (if k = 0 then t * x' - x * t'
    else
      if k = 1 then t * y' - y * t'
      else
        if k = 2 then t * z' - z * t'
        else if k = 3 then y * z' - z * y' else if k = 4 then z * x' - x * z' else if k = 5 then x * y' - y * x' else 0)
-/
#guard_msgs in
#print ObeliskV6.Bridges.SpinorTwoForms.twoForm

/--
info: def ObeliskV6.Bridges.SpinorTwoForms.phiMinus : ObeliskV6.Bridges.LorentzCone.F2 → ObeliskV6.Forms.Hermitian.MC :=
fun (F : ObeliskV6.Bridges.LorentzCone.F2) =>
  ObeliskV6.Bridges.SpinorTwoForms.sigmaM (F 0 + ObeliskV6.Forms.Gauss.GQ.I * F 3)
    (F 1 + ObeliskV6.Forms.Gauss.GQ.I * F 4) (F 2 + ObeliskV6.Forms.Gauss.GQ.I * F 5)
-/
#guard_msgs in
#print ObeliskV6.Bridges.SpinorTwoForms.phiMinus

/--
info: def ObeliskV6.Bridges.SpinorTwoForms.phiPlus : ObeliskV6.Bridges.LorentzCone.F2 → ObeliskV6.Forms.Hermitian.MC :=
fun (F : ObeliskV6.Bridges.LorentzCone.F2) =>
  ObeliskV6.Bridges.SpinorTwoForms.sigmaM (F 0 - ObeliskV6.Forms.Gauss.GQ.I * F 3)
    (F 1 - ObeliskV6.Forms.Gauss.GQ.I * F 4) (F 2 - ObeliskV6.Forms.Gauss.GQ.I * F 5)
-/
#guard_msgs in
#print ObeliskV6.Bridges.SpinorTwoForms.phiPlus

/--
info: 'ObeliskV6.Bridges.SpinorTwoForms.hI' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.SpinorTwoForms.hI

/--
info: ObeliskV6.Bridges.SpinorTwoForms.hI : ObeliskV6.Forms.Gauss.GQ.I * ObeliskV6.Forms.Gauss.GQ.I = -1
-/
#guard_msgs in
#check ObeliskV6.Bridges.SpinorTwoForms.hI

/--
info: 'ObeliskV6.Bridges.SpinorTwoForms.mul_adj' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.SpinorTwoForms.mul_adj

/--
info: ObeliskV6.Bridges.SpinorTwoForms.mul_adj (A : ObeliskV6.Forms.Hermitian.MC) :
  ObeliskV6.Forms.HarmonicQuadruple.M2.mul A (ObeliskV6.Bridges.SpinorTwoForms.adjM A) =
    ObeliskV6.Forms.Hermitian.smulM (ObeliskV6.Forms.Hermitian.detM A) ObeliskV6.Forms.Hermitian.Ic
-/
#guard_msgs in
#check ObeliskV6.Bridges.SpinorTwoForms.mul_adj

/--
info: 'ObeliskV6.Bridges.SpinorTwoForms.adj_mul_self' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.SpinorTwoForms.adj_mul_self

/--
info: ObeliskV6.Bridges.SpinorTwoForms.adj_mul_self (A : ObeliskV6.Forms.Hermitian.MC) :
  ObeliskV6.Forms.HarmonicQuadruple.M2.mul (ObeliskV6.Bridges.SpinorTwoForms.adjM A) A =
    ObeliskV6.Forms.Hermitian.smulM (ObeliskV6.Forms.Hermitian.detM A) ObeliskV6.Forms.Hermitian.Ic
-/
#guard_msgs in
#check ObeliskV6.Bridges.SpinorTwoForms.adj_mul_self

/--
info: 'ObeliskV6.Bridges.SpinorTwoForms.adj_inv' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.SpinorTwoForms.adj_inv

/--
info: ObeliskV6.Bridges.SpinorTwoForms.adj_inv (g : ObeliskV6.Forms.Hermitian.MC)
  (hg : ObeliskV6.Forms.Hermitian.detM g = 1) :
  ObeliskV6.Forms.HarmonicQuadruple.M2.mul g (ObeliskV6.Bridges.SpinorTwoForms.adjM g) = ObeliskV6.Forms.Hermitian.Ic ∧
    ObeliskV6.Forms.HarmonicQuadruple.M2.mul (ObeliskV6.Bridges.SpinorTwoForms.adjM g) g = ObeliskV6.Forms.Hermitian.Ic
-/
#guard_msgs in
#check ObeliskV6.Bridges.SpinorTwoForms.adj_inv

/--
info: 'ObeliskV6.Bridges.SpinorTwoForms.pair_antisymm' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.SpinorTwoForms.pair_antisymm

/--
info: ObeliskV6.Bridges.SpinorTwoForms.pair_antisymm (P Q : ObeliskV6.Forms.Hermitian.MC) :
  ObeliskV6.Bridges.SpinorTwoForms.pairM Q P =
    ObeliskV6.Forms.HarmonicQuadruple.M2.neg (ObeliskV6.Bridges.SpinorTwoForms.pairM P Q)
-/
#guard_msgs in
#check ObeliskV6.Bridges.SpinorTwoForms.pair_antisymm

/--
info: 'ObeliskV6.Bridges.SpinorTwoForms.pair_coords' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.SpinorTwoForms.pair_coords

/--
info: ObeliskV6.Bridges.SpinorTwoForms.pair_coords (t x y z t' x' y' z' : Rat) :
  ObeliskV6.Bridges.SpinorTwoForms.pairM (ObeliskV6.Forms.Hermitian.herm t x y z)
      (ObeliskV6.Forms.Hermitian.herm t' x' y' z') =
    ObeliskV6.Forms.Hermitian.smulM (-2)
      (ObeliskV6.Bridges.SpinorTwoForms.phiMinus (ObeliskV6.Bridges.SpinorTwoForms.twoForm t x y z t' x' y' z'))
-/
#guard_msgs in
#check ObeliskV6.Bridges.SpinorTwoForms.pair_coords

/--
info: 'ObeliskV6.Bridges.SpinorTwoForms.dual_coords' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.SpinorTwoForms.dual_coords

/--
info: ObeliskV6.Bridges.SpinorTwoForms.dual_coords (t x y z t' x' y' z' : Rat) :
  ObeliskV6.Bridges.SpinorTwoForms.dualPair (ObeliskV6.Forms.Hermitian.herm t x y z)
      (ObeliskV6.Forms.Hermitian.herm t' x' y' z') =
    ObeliskV6.Forms.Hermitian.smulM 2
      (ObeliskV6.Bridges.SpinorTwoForms.phiPlus (ObeliskV6.Bridges.SpinorTwoForms.twoForm t x y z t' x' y' z'))
-/
#guard_msgs in
#check ObeliskV6.Bridges.SpinorTwoForms.dual_coords

/--
info: 'ObeliskV6.Bridges.SpinorTwoForms.pair_lorentz' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.SpinorTwoForms.pair_lorentz

/--
info: ObeliskV6.Bridges.SpinorTwoForms.pair_lorentz (g P Q : ObeliskV6.Forms.Hermitian.MC) :
  ObeliskV6.Bridges.SpinorTwoForms.pairM (ObeliskV6.Bridges.LorentzCone.lorentz g P)
      (ObeliskV6.Bridges.LorentzCone.lorentz g Q) =
    ObeliskV6.Forms.Hermitian.smulM (ObeliskV6.Forms.Hermitian.detM g).conj
      ((ObeliskV6.Forms.HarmonicQuadruple.M2.mul g (ObeliskV6.Bridges.SpinorTwoForms.pairM P Q)).mul
        (ObeliskV6.Bridges.SpinorTwoForms.adjM g))
-/
#guard_msgs in
#check ObeliskV6.Bridges.SpinorTwoForms.pair_lorentz

/--
info: 'ObeliskV6.Bridges.SpinorTwoForms.dual_lorentz' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.SpinorTwoForms.dual_lorentz

/--
info: ObeliskV6.Bridges.SpinorTwoForms.dual_lorentz (g P Q : ObeliskV6.Forms.Hermitian.MC) :
  ObeliskV6.Bridges.SpinorTwoForms.dualPair (ObeliskV6.Bridges.LorentzCone.lorentz g P)
      (ObeliskV6.Bridges.LorentzCone.lorentz g Q) =
    ObeliskV6.Forms.Hermitian.smulM (ObeliskV6.Forms.Hermitian.detM g)
      ((ObeliskV6.Forms.HarmonicQuadruple.M2.mul
            (ObeliskV6.Bridges.SpinorTwoForms.adjM (ObeliskV6.Bridges.LorentzCone.dagger g))
            (ObeliskV6.Bridges.SpinorTwoForms.dualPair P Q)).mul
        (ObeliskV6.Bridges.LorentzCone.dagger g))
-/
#guard_msgs in
#check ObeliskV6.Bridges.SpinorTwoForms.dual_lorentz

/--
info: 'ObeliskV6.Bridges.SpinorTwoForms.conj_one' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.SpinorTwoForms.conj_one

/--
info: ObeliskV6.Bridges.SpinorTwoForms.conj_one : ObeliskV6.Forms.Gauss.GQ.conj 1 = 1
-/
#guard_msgs in
#check ObeliskV6.Bridges.SpinorTwoForms.conj_one

/--
info: 'ObeliskV6.Bridges.SpinorTwoForms.smul_one' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.SpinorTwoForms.smul_one

/--
info: ObeliskV6.Bridges.SpinorTwoForms.smul_one (M : ObeliskV6.Forms.Hermitian.MC) : ObeliskV6.Forms.Hermitian.smulM 1 M = M
-/
#guard_msgs in
#check ObeliskV6.Bridges.SpinorTwoForms.smul_one

/--
info: 'ObeliskV6.Bridges.SpinorTwoForms.smul_cancel' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.SpinorTwoForms.smul_cancel

/--
info: ObeliskV6.Bridges.SpinorTwoForms.smul_cancel (k : ObeliskV6.Forms.Gauss.GQ) (hk : k ≠ 0)
  (A B : ObeliskV6.Forms.Hermitian.MC) (h : ObeliskV6.Forms.Hermitian.smulM k A = ObeliskV6.Forms.Hermitian.smulM k B) :
  A = B
-/
#guard_msgs in
#check ObeliskV6.Bridges.SpinorTwoForms.smul_cancel

/--
info: 'ObeliskV6.Bridges.SpinorTwoForms.two_ne' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.SpinorTwoForms.two_ne

/--
info: ObeliskV6.Bridges.SpinorTwoForms.two_ne : 2 ≠ 0
-/
#guard_msgs in
#check ObeliskV6.Bridges.SpinorTwoForms.two_ne

/--
info: 'ObeliskV6.Bridges.SpinorTwoForms.neg_two_ne' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.SpinorTwoForms.neg_two_ne

/--
info: ObeliskV6.Bridges.SpinorTwoForms.neg_two_ne : -2 ≠ 0
-/
#guard_msgs in
#check ObeliskV6.Bridges.SpinorTwoForms.neg_two_ne

/--
info: 'ObeliskV6.Bridges.SpinorTwoForms.penrose_rindler_minus' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.SpinorTwoForms.penrose_rindler_minus

/--
info: ObeliskV6.Bridges.SpinorTwoForms.penrose_rindler_minus (g : ObeliskV6.Forms.Hermitian.MC)
  (hg : ObeliskV6.Forms.Hermitian.detM g = 1) (t x y z t' x' y' z' T X Y Z T' X' Y' Z' : Rat)
  (h1 :
    ObeliskV6.Bridges.LorentzCone.lorentz g (ObeliskV6.Forms.Hermitian.herm t x y z) =
      ObeliskV6.Forms.Hermitian.herm T X Y Z)
  (h2 :
    ObeliskV6.Bridges.LorentzCone.lorentz g (ObeliskV6.Forms.Hermitian.herm t' x' y' z') =
      ObeliskV6.Forms.Hermitian.herm T' X' Y' Z') :
  ObeliskV6.Bridges.SpinorTwoForms.phiMinus (ObeliskV6.Bridges.SpinorTwoForms.twoForm T X Y Z T' X' Y' Z') =
    (ObeliskV6.Forms.HarmonicQuadruple.M2.mul g
          (ObeliskV6.Bridges.SpinorTwoForms.phiMinus
            (ObeliskV6.Bridges.SpinorTwoForms.twoForm t x y z t' x' y' z'))).mul
      (ObeliskV6.Bridges.SpinorTwoForms.adjM g)
-/
#guard_msgs in
#check ObeliskV6.Bridges.SpinorTwoForms.penrose_rindler_minus

/--
info: 'ObeliskV6.Bridges.SpinorTwoForms.penrose_rindler_plus' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.SpinorTwoForms.penrose_rindler_plus

/--
info: ObeliskV6.Bridges.SpinorTwoForms.penrose_rindler_plus (g : ObeliskV6.Forms.Hermitian.MC)
  (hg : ObeliskV6.Forms.Hermitian.detM g = 1) (t x y z t' x' y' z' T X Y Z T' X' Y' Z' : Rat)
  (h1 :
    ObeliskV6.Bridges.LorentzCone.lorentz g (ObeliskV6.Forms.Hermitian.herm t x y z) =
      ObeliskV6.Forms.Hermitian.herm T X Y Z)
  (h2 :
    ObeliskV6.Bridges.LorentzCone.lorentz g (ObeliskV6.Forms.Hermitian.herm t' x' y' z') =
      ObeliskV6.Forms.Hermitian.herm T' X' Y' Z') :
  ObeliskV6.Bridges.SpinorTwoForms.phiPlus (ObeliskV6.Bridges.SpinorTwoForms.twoForm T X Y Z T' X' Y' Z') =
    (ObeliskV6.Forms.HarmonicQuadruple.M2.mul
          (ObeliskV6.Bridges.SpinorTwoForms.adjM (ObeliskV6.Bridges.LorentzCone.dagger g))
          (ObeliskV6.Bridges.SpinorTwoForms.phiPlus (ObeliskV6.Bridges.SpinorTwoForms.twoForm t x y z t' x' y' z'))).mul
      (ObeliskV6.Bridges.LorentzCone.dagger g)
-/
#guard_msgs in
#check ObeliskV6.Bridges.SpinorTwoForms.penrose_rindler_plus

/--
info: 'ObeliskV6.Bridges.SpinorTwoForms.adj_dagger_inv' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.SpinorTwoForms.adj_dagger_inv

/--
info: ObeliskV6.Bridges.SpinorTwoForms.adj_dagger_inv (g : ObeliskV6.Forms.Hermitian.MC)
  (hg : ObeliskV6.Forms.Hermitian.detM g = 1) :
  ObeliskV6.Forms.HarmonicQuadruple.M2.mul (ObeliskV6.Bridges.LorentzCone.dagger g)
        (ObeliskV6.Bridges.SpinorTwoForms.adjM (ObeliskV6.Bridges.LorentzCone.dagger g)) =
      ObeliskV6.Forms.Hermitian.Ic ∧
    ObeliskV6.Forms.HarmonicQuadruple.M2.mul
        (ObeliskV6.Bridges.SpinorTwoForms.adjM (ObeliskV6.Bridges.LorentzCone.dagger g))
        (ObeliskV6.Bridges.LorentzCone.dagger g) =
      ObeliskV6.Forms.Hermitian.Ic
-/
#guard_msgs in
#check ObeliskV6.Bridges.SpinorTwoForms.adj_dagger_inv

/--
info: 'ObeliskV6.Bridges.SpinorTwoForms.applyJ_vals' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.SpinorTwoForms.applyJ_vals

/--
info: ObeliskV6.Bridges.SpinorTwoForms.applyJ_vals (G : ObeliskV6.Bridges.LorentzCone.F2) :
  ObeliskV6.Bridges.LorentzCone.applyJ G 0 = G 3 ∧
    ObeliskV6.Bridges.LorentzCone.applyJ G 1 = G 4 ∧
      ObeliskV6.Bridges.LorentzCone.applyJ G 2 = G 5 ∧
        ObeliskV6.Bridges.LorentzCone.applyJ G 3 = -G 0 ∧
          ObeliskV6.Bridges.LorentzCone.applyJ G 4 = -G 1 ∧ ObeliskV6.Bridges.LorentzCone.applyJ G 5 = -G 2
-/
#guard_msgs in
#check ObeliskV6.Bridges.SpinorTwoForms.applyJ_vals

/--
info: 'ObeliskV6.Bridges.SpinorTwoForms.phiPlus_J' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.SpinorTwoForms.phiPlus_J

/--
info: ObeliskV6.Bridges.SpinorTwoForms.phiPlus_J (F : ObeliskV6.Bridges.LorentzCone.F2) :
  ObeliskV6.Bridges.SpinorTwoForms.phiPlus (ObeliskV6.Bridges.LorentzCone.applyJ F) =
    ObeliskV6.Forms.Hermitian.smulM ObeliskV6.Forms.Gauss.GQ.I (ObeliskV6.Bridges.SpinorTwoForms.phiPlus F)
-/
#guard_msgs in
#check ObeliskV6.Bridges.SpinorTwoForms.phiPlus_J

/--
info: 'ObeliskV6.Bridges.SpinorTwoForms.phiMinus_J' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.SpinorTwoForms.phiMinus_J

/--
info: ObeliskV6.Bridges.SpinorTwoForms.phiMinus_J (F : ObeliskV6.Bridges.LorentzCone.F2) :
  ObeliskV6.Bridges.SpinorTwoForms.phiMinus (ObeliskV6.Bridges.LorentzCone.applyJ F) =
    ObeliskV6.Forms.Hermitian.smulM (-ObeliskV6.Forms.Gauss.GQ.I) (ObeliskV6.Bridges.SpinorTwoForms.phiMinus F)
-/
#guard_msgs in
#check ObeliskV6.Bridges.SpinorTwoForms.phiMinus_J

/--
info: 'ObeliskV6.Bridges.SpinorTwoForms.phiPlus_anticomm' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.SpinorTwoForms.phiPlus_anticomm

/--
info: ObeliskV6.Bridges.SpinorTwoForms.phiPlus_anticomm (F G : ObeliskV6.Bridges.LorentzCone.F2) :
  ObeliskV6.Bridges.SpinorTwoForms.addM
      (ObeliskV6.Forms.HarmonicQuadruple.M2.mul (ObeliskV6.Bridges.SpinorTwoForms.phiPlus F)
        (ObeliskV6.Bridges.SpinorTwoForms.phiPlus G))
      (ObeliskV6.Forms.HarmonicQuadruple.M2.mul (ObeliskV6.Bridges.SpinorTwoForms.phiPlus G)
        (ObeliskV6.Bridges.SpinorTwoForms.phiPlus F)) =
    ObeliskV6.Forms.Hermitian.smulM
      (2 *
        (-ObeliskV6.Bridges.LorentzCone.wedgeC F (ObeliskV6.Bridges.LorentzCone.applyJ G) -
          ObeliskV6.Forms.Gauss.GQ.I * ObeliskV6.Bridges.LorentzCone.wedgeC F G))
      ObeliskV6.Forms.Hermitian.Ic
-/
#guard_msgs in
#check ObeliskV6.Bridges.SpinorTwoForms.phiPlus_anticomm

/--
info: 'ObeliskV6.Bridges.SpinorTwoForms.nilpotent_null' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.SpinorTwoForms.nilpotent_null

/--
info: ObeliskV6.Bridges.SpinorTwoForms.nilpotent_null (a b c : ObeliskV6.Forms.Gauss.GQ) (h : a * a + b * c = 0) :
  have A := { a := a, b := b, c := c, d := -a };
  ObeliskV6.Forms.Hermitian.IsHerm
      (ObeliskV6.Forms.HarmonicQuadruple.M2.mul A (ObeliskV6.Bridges.LorentzCone.dagger A)) ∧
    ObeliskV6.Forms.Hermitian.detM
          (ObeliskV6.Forms.HarmonicQuadruple.M2.mul A (ObeliskV6.Bridges.LorentzCone.dagger A)) =
        0 ∧
      ((ObeliskV6.Forms.HarmonicQuadruple.M2.mul A (ObeliskV6.Bridges.LorentzCone.dagger A)).a +
            (ObeliskV6.Forms.HarmonicQuadruple.M2.mul A (ObeliskV6.Bridges.LorentzCone.dagger A)).d).re =
        a.normSq + b.normSq + c.normSq + a.normSq
-/
#guard_msgs in
#check ObeliskV6.Bridges.SpinorTwoForms.nilpotent_null

/--
info: def ObeliskV6.Bridges.SpinorTwoForms.wedgeCol : (Nat → Nat → Rat) → Nat → Nat → Nat → Nat → Rat :=
fun (L : Nat → Nat → Rat) (a b r s : Nat) => L r a * L s b - L s a * L r b
-/
#guard_msgs in
#print ObeliskV6.Bridges.SpinorTwoForms.wedgeCol

/--
info: def ObeliskV6.Bridges.SpinorTwoForms.eWedge : Nat → Nat → Nat → Nat → Rat :=
fun (a b r s : Nat) => if r = a ∧ s = b then 1 else if r = b ∧ s = a then -1 else 0
-/
#guard_msgs in
#print ObeliskV6.Bridges.SpinorTwoForms.eWedge

/--
info: 'ObeliskV6.Bridges.SpinorTwoForms.off_diag' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.SpinorTwoForms.off_diag

/--
info: ObeliskV6.Bridges.SpinorTwoForms.off_diag (u w : Nat → Rat) (a b r : Nat) (h1 : u a * w b - u b * w a = 1)
  (h2 : u a * w r - u r * w a = 0) (h3 : u b * w r - u r * w b = 0) : u r = 0
-/
#guard_msgs in
#check ObeliskV6.Bridges.SpinorTwoForms.off_diag

/--
info: 'ObeliskV6.Bridges.SpinorTwoForms.lambda_two_id' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.SpinorTwoForms.lambda_two_id

/--
info: ObeliskV6.Bridges.SpinorTwoForms.lambda_two_id (L : Nat → Nat → Rat)
  (h :
    ∀ (a b r s : Nat),
      a < 4 →
        b < 4 →
          r < 4 →
            s < 4 →
              a ≠ b →
                ObeliskV6.Bridges.SpinorTwoForms.wedgeCol L a b r s = ObeliskV6.Bridges.SpinorTwoForms.eWedge a b r s) :
  (∀ (r a : Nat), r < 4 → a < 4 → r ≠ a → L r a = 0) ∧
    ((∀ (a : Nat), a < 4 → L a a = 1) ∨ ∀ (a : Nat), a < 4 → L a a = -1)
-/
#guard_msgs in
#check ObeliskV6.Bridges.SpinorTwoForms.lambda_two_id

/--
info: 'ObeliskV6.Bridges.SpinorTwoForms.center' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.SpinorTwoForms.center

/--
info: ObeliskV6.Bridges.SpinorTwoForms.center (g : ObeliskV6.Forms.Hermitian.MC)
  (hx :
    ObeliskV6.Forms.HarmonicQuadruple.M2.mul g ObeliskV6.Forms.Hermitian.Xc =
      ObeliskV6.Forms.HarmonicQuadruple.M2.mul ObeliskV6.Forms.Hermitian.Xc g)
  (hz :
    ObeliskV6.Forms.HarmonicQuadruple.M2.mul g ObeliskV6.Forms.Hermitian.Zc =
      ObeliskV6.Forms.HarmonicQuadruple.M2.mul ObeliskV6.Forms.Hermitian.Zc g) :
  g = { a := g.a, b := 0, c := 0, d := g.a }
-/
#guard_msgs in
#check ObeliskV6.Bridges.SpinorTwoForms.center

/--
info: 'ObeliskV6.Bridges.SpinorTwoForms.lorentz_scalar' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.SpinorTwoForms.lorentz_scalar

/--
info: ObeliskV6.Bridges.SpinorTwoForms.lorentz_scalar (l : ObeliskV6.Forms.Gauss.GQ) (Q : ObeliskV6.Forms.Hermitian.MC) :
  ObeliskV6.Bridges.LorentzCone.lorentz { a := l, b := 0, c := 0, d := l } Q =
    ObeliskV6.Forms.Hermitian.smulM (l * l.conj) Q
-/
#guard_msgs in
#check ObeliskV6.Bridges.SpinorTwoForms.lorentz_scalar

/--
info: 'ObeliskV6.Bridges.SpinorTwoForms.parity_herm' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.SpinorTwoForms.parity_herm

/--
info: ObeliskV6.Bridges.SpinorTwoForms.parity_herm (t x y z : Rat) :
  ObeliskV6.Bridges.SpinorTwoForms.adjM (ObeliskV6.Forms.Hermitian.herm t x y z) =
    ObeliskV6.Forms.Hermitian.herm t (-x) (-y) (-z)
-/
#guard_msgs in
#check ObeliskV6.Bridges.SpinorTwoForms.parity_herm

/--
info: 'ObeliskV6.Bridges.SpinorTwoForms.parity_swaps' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.SpinorTwoForms.parity_swaps

/--
info: ObeliskV6.Bridges.SpinorTwoForms.parity_swaps (P Q : ObeliskV6.Forms.Hermitian.MC) :
  ObeliskV6.Bridges.SpinorTwoForms.pairM (ObeliskV6.Bridges.SpinorTwoForms.adjM P)
      (ObeliskV6.Bridges.SpinorTwoForms.adjM Q) =
    ObeliskV6.Bridges.SpinorTwoForms.dualPair P Q
-/
#guard_msgs in
#check ObeliskV6.Bridges.SpinorTwoForms.parity_swaps
