import ObeliskV6.Bridges.LorentzCone

/-! # Guard entries for `ObeliskV6.Bridges.LorentzCone`. See `Guardrails.lean` for the rules. -/

set_option pp.funBinderTypes true
set_option pp.coercions.types true

/-! ## ObeliskV6.Bridges.LorentzCone — `core/ObeliskV6/Bridges/LorentzCone.lean` -/

/--
info: def ObeliskV6.Bridges.LorentzCone.dagger : ObeliskV6.Forms.Hermitian.MC → ObeliskV6.Forms.Hermitian.MC :=
fun (M : ObeliskV6.Forms.Hermitian.MC) => { a := M.a.conj, b := M.c.conj, c := M.b.conj, d := M.d.conj }
-/
#guard_msgs in
#print ObeliskV6.Bridges.LorentzCone.dagger

/--
info: def ObeliskV6.Bridges.LorentzCone.lorentz : ObeliskV6.Forms.Hermitian.MC →
  ObeliskV6.Forms.Hermitian.MC → ObeliskV6.Forms.Hermitian.MC :=
fun (g Q : ObeliskV6.Forms.Hermitian.MC) =>
  (ObeliskV6.Forms.HarmonicQuadruple.M2.mul g Q).mul (ObeliskV6.Bridges.LorentzCone.dagger g)
-/
#guard_msgs in
#print ObeliskV6.Bridges.LorentzCone.lorentz

/--
info: 'ObeliskV6.Bridges.LorentzCone.conj_conj'' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.LorentzCone.conj_conj'

/--
info: ObeliskV6.Bridges.LorentzCone.conj_conj' (a : ObeliskV6.Forms.Gauss.GQ) : a.conj.conj = a
-/
#guard_msgs in
#check ObeliskV6.Bridges.LorentzCone.conj_conj'

/--
info: 'ObeliskV6.Bridges.LorentzCone.dagger_mul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.LorentzCone.dagger_mul

/--
info: ObeliskV6.Bridges.LorentzCone.dagger_mul (A B : ObeliskV6.Forms.Hermitian.MC) :
  ObeliskV6.Bridges.LorentzCone.dagger (ObeliskV6.Forms.HarmonicQuadruple.M2.mul A B) =
    ObeliskV6.Forms.HarmonicQuadruple.M2.mul (ObeliskV6.Bridges.LorentzCone.dagger B)
      (ObeliskV6.Bridges.LorentzCone.dagger A)
-/
#guard_msgs in
#check ObeliskV6.Bridges.LorentzCone.dagger_mul

/--
info: 'ObeliskV6.Bridges.LorentzCone.isHerm_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.LorentzCone.isHerm_iff

/--
info: ObeliskV6.Bridges.LorentzCone.isHerm_iff (M : ObeliskV6.Forms.Hermitian.MC) :
  ObeliskV6.Forms.Hermitian.IsHerm M ↔ ObeliskV6.Bridges.LorentzCone.dagger M = M
-/
#guard_msgs in
#check ObeliskV6.Bridges.LorentzCone.isHerm_iff

/--
info: 'ObeliskV6.Bridges.LorentzCone.mul_assoc'' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.LorentzCone.mul_assoc'

/--
info: ObeliskV6.Bridges.LorentzCone.mul_assoc' (A B C : ObeliskV6.Forms.Hermitian.MC) :
  (ObeliskV6.Forms.HarmonicQuadruple.M2.mul A B).mul C =
    ObeliskV6.Forms.HarmonicQuadruple.M2.mul A (ObeliskV6.Forms.HarmonicQuadruple.M2.mul B C)
-/
#guard_msgs in
#check ObeliskV6.Bridges.LorentzCone.mul_assoc'

/--
info: 'ObeliskV6.Bridges.LorentzCone.zero_of_mul_conj' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.LorentzCone.zero_of_mul_conj

/--
info: ObeliskV6.Bridges.LorentzCone.zero_of_mul_conj (c : ObeliskV6.Forms.Gauss.GQ) (h : c * c.conj = 0) : c = 0
-/
#guard_msgs in
#check ObeliskV6.Bridges.LorentzCone.zero_of_mul_conj

/--
info: 'ObeliskV6.Bridges.LorentzCone.gq_mul_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.LorentzCone.gq_mul_eq_zero

/--
info: ObeliskV6.Bridges.LorentzCone.gq_mul_eq_zero {a b : ObeliskV6.Forms.Gauss.GQ} (h : a * b = 0) : a = 0 ∨ b = 0
-/
#guard_msgs in
#check ObeliskV6.Bridges.LorentzCone.gq_mul_eq_zero

/--
info: 'ObeliskV6.Bridges.LorentzCone.sqz' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.LorentzCone.sqz

/--
info: ObeliskV6.Bridges.LorentzCone.sqz (a : Rat) (h : a * a = 0) : a = 0
-/
#guard_msgs in
#check ObeliskV6.Bridges.LorentzCone.sqz

/--
info: 'ObeliskV6.Bridges.LorentzCone.lorentz_herm' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.LorentzCone.lorentz_herm

/--
info: ObeliskV6.Bridges.LorentzCone.lorentz_herm (g Q : ObeliskV6.Forms.Hermitian.MC)
  (hQ : ObeliskV6.Forms.Hermitian.IsHerm Q) :
  ObeliskV6.Forms.Hermitian.IsHerm (ObeliskV6.Bridges.LorentzCone.lorentz g Q)
-/
#guard_msgs in
#check ObeliskV6.Bridges.LorentzCone.lorentz_herm

/--
info: 'ObeliskV6.Bridges.LorentzCone.det_mul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.LorentzCone.det_mul

/--
info: ObeliskV6.Bridges.LorentzCone.det_mul (A B : ObeliskV6.Forms.Hermitian.MC) :
  ObeliskV6.Forms.Hermitian.detM (ObeliskV6.Forms.HarmonicQuadruple.M2.mul A B) =
    ObeliskV6.Forms.Hermitian.detM A * ObeliskV6.Forms.Hermitian.detM B
-/
#guard_msgs in
#check ObeliskV6.Bridges.LorentzCone.det_mul

/--
info: 'ObeliskV6.Bridges.LorentzCone.det_dagger' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.LorentzCone.det_dagger

/--
info: ObeliskV6.Bridges.LorentzCone.det_dagger (A : ObeliskV6.Forms.Hermitian.MC) :
  ObeliskV6.Forms.Hermitian.detM (ObeliskV6.Bridges.LorentzCone.dagger A) = (ObeliskV6.Forms.Hermitian.detM A).conj
-/
#guard_msgs in
#check ObeliskV6.Bridges.LorentzCone.det_dagger

/--
info: 'ObeliskV6.Bridges.LorentzCone.lorentz_det' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.LorentzCone.lorentz_det

/--
info: ObeliskV6.Bridges.LorentzCone.lorentz_det (g Q : ObeliskV6.Forms.Hermitian.MC) :
  ObeliskV6.Forms.Hermitian.detM (ObeliskV6.Bridges.LorentzCone.lorentz g Q) =
    ObeliskV6.Forms.Hermitian.detM Q * (ObeliskV6.Forms.Hermitian.detM g * (ObeliskV6.Forms.Hermitian.detM g).conj)
-/
#guard_msgs in
#check ObeliskV6.Bridges.LorentzCone.lorentz_det

/--
info: 'ObeliskV6.Bridges.LorentzCone.lorentz_det_one' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.LorentzCone.lorentz_det_one

/--
info: ObeliskV6.Bridges.LorentzCone.lorentz_det_one (g Q : ObeliskV6.Forms.Hermitian.MC)
  (hg : ObeliskV6.Forms.Hermitian.detM g = 1) :
  ObeliskV6.Forms.Hermitian.detM (ObeliskV6.Bridges.LorentzCone.lorentz g Q) = ObeliskV6.Forms.Hermitian.detM Q
-/
#guard_msgs in
#check ObeliskV6.Bridges.LorentzCone.lorentz_det_one

/--
info: def ObeliskV6.Bridges.LorentzCone.negM : ObeliskV6.Forms.Hermitian.MC → ObeliskV6.Forms.Hermitian.MC :=
fun (g : ObeliskV6.Forms.Hermitian.MC) => { a := -g.a, b := -g.b, c := -g.c, d := -g.d }
-/
#guard_msgs in
#print ObeliskV6.Bridges.LorentzCone.negM

/--
info: 'ObeliskV6.Bridges.LorentzCone.lorentz_neg' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.LorentzCone.lorentz_neg

/--
info: ObeliskV6.Bridges.LorentzCone.lorentz_neg (g Q : ObeliskV6.Forms.Hermitian.MC) :
  ObeliskV6.Bridges.LorentzCone.lorentz (ObeliskV6.Bridges.LorentzCone.negM g) Q =
    ObeliskV6.Bridges.LorentzCone.lorentz g Q
-/
#guard_msgs in
#check ObeliskV6.Bridges.LorentzCone.lorentz_neg

/--
info: 'ObeliskV6.Bridges.LorentzCone.lorentz_kernel' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.LorentzCone.lorentz_kernel

/--
info: ObeliskV6.Bridges.LorentzCone.lorentz_kernel (g : ObeliskV6.Forms.Hermitian.MC)
  (hg : ObeliskV6.Forms.Hermitian.detM g = 1)
  (h1 : ObeliskV6.Bridges.LorentzCone.lorentz g ObeliskV6.Forms.Hermitian.Ic = ObeliskV6.Forms.Hermitian.Ic)
  (hz : ObeliskV6.Bridges.LorentzCone.lorentz g ObeliskV6.Forms.Hermitian.Zc = ObeliskV6.Forms.Hermitian.Zc)
  (hx : ObeliskV6.Bridges.LorentzCone.lorentz g ObeliskV6.Forms.Hermitian.Xc = ObeliskV6.Forms.Hermitian.Xc) :
  g = ObeliskV6.Forms.Hermitian.Ic ∨ g = ObeliskV6.Bridges.LorentzCone.negM ObeliskV6.Forms.Hermitian.Ic
-/
#guard_msgs in
#check ObeliskV6.Bridges.LorentzCone.lorentz_kernel

/--
info: 'ObeliskV6.Bridges.LorentzCone.real_slice' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.LorentzCone.real_slice

/--
info: ObeliskV6.Bridges.LorentzCone.real_slice (a b c d t x z : Rat) :
  have g :=
    { a := ObeliskV6.Forms.Hermitian.rq a, b := ObeliskV6.Forms.Hermitian.rq b, c := ObeliskV6.Forms.Hermitian.rq c,
      d := ObeliskV6.Forms.Hermitian.rq d };
  (ObeliskV6.Bridges.LorentzCone.lorentz g (ObeliskV6.Forms.Hermitian.herm t x 0 z)).b.im = 0 ∧
    (ObeliskV6.Bridges.LorentzCone.lorentz g (ObeliskV6.Forms.Hermitian.herm t x 0 z)).c.im = 0 ∧
      (ObeliskV6.Bridges.LorentzCone.lorentz g (ObeliskV6.Forms.Hermitian.herm t x 0 z)).a.im = 0 ∧
        (ObeliskV6.Bridges.LorentzCone.lorentz g (ObeliskV6.Forms.Hermitian.herm t x 0 z)).d.im = 0
-/
#guard_msgs in
#check ObeliskV6.Bridges.LorentzCone.real_slice

/--
info: 'ObeliskV6.Bridges.LorentzCone.future_causal_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.LorentzCone.future_causal_iff

/--
info: ObeliskV6.Bridges.LorentzCone.future_causal_iff (t x y z : Rat) :
  ObeliskV6.Forms.Hermitian.PSD t x y z ↔ 0 ≤ t ∧ 0 ≤ t * t - x * x - y * y - z * z
-/
#guard_msgs in
#check ObeliskV6.Bridges.LorentzCone.future_causal_iff

/--
info: def ObeliskV6.Bridges.LorentzCone.PosDef : Rat → Rat → Rat → Rat → Prop :=
fun (t x y z : Rat) =>
  ∀ (p q r s : Rat), p ≠ 0 ∨ q ≠ 0 ∨ r ≠ 0 ∨ s ≠ 0 → 0 < ObeliskV6.Forms.Hermitian.hval t x y z p q r s
-/
#guard_msgs in
#print ObeliskV6.Bridges.LorentzCone.PosDef

/--
info: 'ObeliskV6.Bridges.LorentzCone.timelike_iff_posDef' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.LorentzCone.timelike_iff_posDef

/--
info: ObeliskV6.Bridges.LorentzCone.timelike_iff_posDef (t x y z : Rat) :
  ObeliskV6.Bridges.LorentzCone.PosDef t x y z ↔ 0 < t ∧ 0 < t * t - x * x - y * y - z * z
-/
#guard_msgs in
#check ObeliskV6.Bridges.LorentzCone.timelike_iff_posDef

/--
info: 'ObeliskV6.Bridges.LorentzCone.spacelike_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.LorentzCone.spacelike_iff

/--
info: ObeliskV6.Bridges.LorentzCone.spacelike_iff (t x y z : Rat) :
  ((∃ (p : Rat), ∃ (q : Rat), ∃ (r : Rat), ∃ (s : Rat), 0 < ObeliskV6.Forms.Hermitian.hval t x y z p q r s) ∧
      ∃ (p : Rat), ∃ (q : Rat), ∃ (r : Rat), ∃ (s : Rat), ObeliskV6.Forms.Hermitian.hval t x y z p q r s < 0) ↔
    t * t - x * x - y * y - z * z < 0
-/
#guard_msgs in
#check ObeliskV6.Bridges.LorentzCone.spacelike_iff

/--
info: 'ObeliskV6.Bridges.LorentzCone.null_is_square' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.LorentzCone.null_is_square

/--
info: ObeliskV6.Bridges.LorentzCone.null_is_square (t x y z : Rat) (hd : t * t - x * x - y * y - z * z = 0) (hp : t + z ≠ 0) :
  ObeliskV6.Forms.Hermitian.herm t x y z =
    ObeliskV6.Forms.Hermitian.smulM (ObeliskV6.Forms.Hermitian.rq (1 / (t + z)))
      (ObeliskV6.Forms.Hermitian.outer (ObeliskV6.Forms.Hermitian.rq (t + z)) { re := x, im := y })
-/
#guard_msgs in
#check ObeliskV6.Bridges.LorentzCone.null_is_square

/--
info: 'ObeliskV6.Bridges.LorentzCone.spinor_unique' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.LorentzCone.spinor_unique

/--
info: ObeliskV6.Bridges.LorentzCone.spinor_unique (w1 w2 v1 v2 : ObeliskV6.Forms.Gauss.GQ) (hw : w1 ≠ 0)
  (h : ObeliskV6.Forms.Hermitian.outer w1 w2 = ObeliskV6.Forms.Hermitian.outer v1 v2) :
  ∃ (l : ObeliskV6.Forms.Gauss.GQ), l * l.conj = 1 ∧ v1 = l * w1 ∧ v2 = l * w2
-/
#guard_msgs in
#check ObeliskV6.Bridges.LorentzCone.spinor_unique

/--
info: @[reducible] def ObeliskV6.Bridges.LorentzCone.F2 : Type :=
Nat → ObeliskV6.Forms.Gauss.GQ
-/
#guard_msgs in
#print ObeliskV6.Bridges.LorentzCone.F2

/--
info: def ObeliskV6.Bridges.LorentzCone.applyJ : ObeliskV6.Bridges.LorentzCone.F2 → ObeliskV6.Bridges.LorentzCone.F2 :=
fun (F : ObeliskV6.Bridges.LorentzCone.F2) (r : Nat) =>
  List.foldl
    (fun (s : ObeliskV6.Forms.Gauss.GQ) (c : Nat) =>
      s + (↑(ObeliskV6.Bridges.DualityResponse.jMinus r c) : ObeliskV6.Forms.Gauss.GQ) * F c)
    0 ObeliskV6.Bridges.DualityResponse.six
-/
#guard_msgs in
#print ObeliskV6.Bridges.LorentzCone.applyJ

/--
info: def ObeliskV6.Bridges.LorentzCone.S : Nat → ObeliskV6.Bridges.LorentzCone.F2 :=
fun (i j : Nat) => if j = i then 1 else if j = i + 3 then ObeliskV6.Forms.Gauss.GQ.I else 0
-/
#guard_msgs in
#print ObeliskV6.Bridges.LorentzCone.S

/--
info: 'ObeliskV6.Bridges.LorentzCone.selfdual_basis' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.LorentzCone.selfdual_basis

/--
info: ObeliskV6.Bridges.LorentzCone.selfdual_basis (i : Nat) (hi : i < 3) (j : Nat) (hj : j < 6) :
  ObeliskV6.Bridges.LorentzCone.applyJ (ObeliskV6.Bridges.LorentzCone.S i) j =
    ObeliskV6.Forms.Gauss.GQ.I * ObeliskV6.Bridges.LorentzCone.S i j
-/
#guard_msgs in
#check ObeliskV6.Bridges.LorentzCone.selfdual_basis

/--
info: def ObeliskV6.Bridges.LorentzCone.wedgeC : ObeliskV6.Bridges.LorentzCone.F2 →
  ObeliskV6.Bridges.LorentzCone.F2 → ObeliskV6.Forms.Gauss.GQ :=
fun (F G : ObeliskV6.Bridges.LorentzCone.F2) => F 0 * G 3 + F 1 * G 4 + F 2 * G 5 + F 3 * G 0 + F 4 * G 1 + F 5 * G 2
-/
#guard_msgs in
#print ObeliskV6.Bridges.LorentzCone.wedgeC

/--
info: 'ObeliskV6.Bridges.LorentzCone.selfdual_wedge' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.LorentzCone.selfdual_wedge

/--
info: ObeliskV6.Bridges.LorentzCone.selfdual_wedge (i j : Nat) (hi : i < 3) (hj : j < 3) :
  ObeliskV6.Bridges.LorentzCone.wedgeC (ObeliskV6.Bridges.LorentzCone.S i) (ObeliskV6.Bridges.LorentzCone.S j) =
    if i = j then 2 * ObeliskV6.Forms.Gauss.GQ.I else 0
-/
#guard_msgs in
#check ObeliskV6.Bridges.LorentzCone.selfdual_wedge

/--
info: 'ObeliskV6.Bridges.LorentzCone.sigma_sq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.LorentzCone.sigma_sq

/--
info: ObeliskV6.Bridges.LorentzCone.sigma_sq (z1 z2 z3 : ObeliskV6.Forms.Gauss.GQ) :
  { a := z3, b := z1 - ObeliskV6.Forms.Gauss.GQ.I * z2, c := z1 + ObeliskV6.Forms.Gauss.GQ.I * z2 }.sq =
    z1 * z1 + z2 * z2 + z3 * z3
-/
#guard_msgs in
#check ObeliskV6.Bridges.LorentzCone.sigma_sq

/--
info: 'ObeliskV6.Bridges.LorentzCone.conj_keeps_sq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.LorentzCone.conj_keeps_sq

/--
info: ObeliskV6.Bridges.LorentzCone.conj_keeps_sq (g A : ObeliskV6.Forms.Hermitian.MC)
  (hg : ObeliskV6.Forms.Hermitian.detM g = 1) :
  ObeliskV6.Forms.Hermitian.detM
      ((ObeliskV6.Forms.HarmonicQuadruple.M2.mul g A).mul { a := g.d, b := -g.b, c := -g.c, d := g.a }) =
    ObeliskV6.Forms.Hermitian.detM A
-/
#guard_msgs in
#check ObeliskV6.Bridges.LorentzCone.conj_keeps_sq

/--
info: def ObeliskV6.Bridges.LorentzCone.hodge : (Nat → Int) → Nat → Nat → Int :=
fun (η : Nat → Int) (r c : Nat) =>
  if c < 3 ∧ r = c + 3 then η 0 * η (c + 1)
  else if r < 3 ∧ c = r + 3 then η ((r + 1) % 3 + 1) * η ((r + 2) % 3 + 1) else 0
-/
#guard_msgs in
#print ObeliskV6.Bridges.LorentzCone.hodge

/--
info: def ObeliskV6.Bridges.LorentzCone.etaMinkowski : Nat → Int :=
fun (i : Nat) => if i = 0 then -1 else 1
-/
#guard_msgs in
#print ObeliskV6.Bridges.LorentzCone.etaMinkowski

/--
info: def ObeliskV6.Bridges.LorentzCone.etaDet : Nat → Int :=
fun (i : Nat) => if i = 0 then 1 else -1
-/
#guard_msgs in
#print ObeliskV6.Bridges.LorentzCone.etaDet

/--
info: def ObeliskV6.Bridges.LorentzCone.etaEuclid : Nat → Int :=
fun (x : Nat) => 1
-/
#guard_msgs in
#print ObeliskV6.Bridges.LorentzCone.etaEuclid

/--
info: 'ObeliskV6.Bridges.LorentzCone.hodge_of_det' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.LorentzCone.hodge_of_det

/--
info: ObeliskV6.Bridges.LorentzCone.hodge_of_det :
  ((List.range 6).all fun (r : Nat) =>
      (List.range 6).all fun (c : Nat) =>
        ObeliskV6.Bridges.LorentzCone.hodge ObeliskV6.Bridges.LorentzCone.etaMinkowski r c ==
            ObeliskV6.Bridges.DualityResponse.jMinus r c &&
          ObeliskV6.Bridges.LorentzCone.hodge ObeliskV6.Bridges.LorentzCone.etaDet r c ==
            ObeliskV6.Bridges.DualityResponse.jMinus r c) =
    true
-/
#guard_msgs in
#check ObeliskV6.Bridges.LorentzCone.hodge_of_det

/--
info: 'ObeliskV6.Bridges.LorentzCone.hodge_euclid' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.LorentzCone.hodge_euclid

/--
info: ObeliskV6.Bridges.LorentzCone.hodge_euclid :
  ((List.range 6).all fun (r : Nat) =>
      (List.range 6).all fun (c : Nat) =>
        ObeliskV6.Bridges.LorentzCone.hodge ObeliskV6.Bridges.LorentzCone.etaEuclid r c ==
          ObeliskV6.Bridges.DualityResponse.jPlus r c) =
    true
-/
#guard_msgs in
#check ObeliskV6.Bridges.LorentzCone.hodge_euclid

/--
info: 'ObeliskV6.Bridges.LorentzCone.det_is_eta' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.LorentzCone.det_is_eta

/--
info: ObeliskV6.Bridges.LorentzCone.det_is_eta (t x y z : Rat) :
  ObeliskV6.Forms.Hermitian.detM (ObeliskV6.Forms.Hermitian.herm t x y z) =
    ObeliskV6.Forms.Hermitian.rq
      ((↑(ObeliskV6.Bridges.LorentzCone.etaDet 0) : Rat) * t * t +
            (↑(ObeliskV6.Bridges.LorentzCone.etaDet 1) : Rat) * x * x +
          (↑(ObeliskV6.Bridges.LorentzCone.etaDet 2) : Rat) * y * y +
        (↑(ObeliskV6.Bridges.LorentzCone.etaDet 3) : Rat) * z * z)
-/
#guard_msgs in
#check ObeliskV6.Bridges.LorentzCone.det_is_eta
