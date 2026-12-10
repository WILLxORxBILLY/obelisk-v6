import ObeliskV6.Forms.Hermitian

/-! # Guard entries for `ObeliskV6.Forms.Hermitian`. See `Guardrails.lean` for the rules. -/

set_option pp.funBinderTypes true
set_option pp.coercions.types true

/-! ## ObeliskV6.Forms.Hermitian — `core/ObeliskV6/Forms/Hermitian.lean` -/

/--
info: @[reducible] def ObeliskV6.Forms.Hermitian.MC : Type :=
ObeliskV6.Forms.HarmonicQuadruple.M2 ObeliskV6.Forms.Gauss.GQ
-/
#guard_msgs in
#print ObeliskV6.Forms.Hermitian.MC

/--
info: def ObeliskV6.Forms.Hermitian.rq : Rat → ObeliskV6.Forms.Gauss.GQ :=
fun (q : Rat) => { re := q, im := 0 }
-/
#guard_msgs in
#print ObeliskV6.Forms.Hermitian.rq

/--
info: def ObeliskV6.Forms.Hermitian.Ic : ObeliskV6.Forms.Hermitian.MC :=
{ a := 1, b := 0, c := 0, d := 1 }
-/
#guard_msgs in
#print ObeliskV6.Forms.Hermitian.Ic

/--
info: def ObeliskV6.Forms.Hermitian.Xc : ObeliskV6.Forms.Hermitian.MC :=
{ a := 0, b := 1, c := 1, d := 0 }
-/
#guard_msgs in
#print ObeliskV6.Forms.Hermitian.Xc

/--
info: def ObeliskV6.Forms.Hermitian.Yc : ObeliskV6.Forms.Hermitian.MC :=
{ a := 0, b := -ObeliskV6.Forms.Gauss.GQ.I, c := ObeliskV6.Forms.Gauss.GQ.I, d := 0 }
-/
#guard_msgs in
#print ObeliskV6.Forms.Hermitian.Yc

/--
info: def ObeliskV6.Forms.Hermitian.Zc : ObeliskV6.Forms.Hermitian.MC :=
{ a := 1, b := 0, c := 0, d := -1 }
-/
#guard_msgs in
#print ObeliskV6.Forms.Hermitian.Zc

/--
info: def ObeliskV6.Forms.Hermitian.smulM : ObeliskV6.Forms.Gauss.GQ →
  ObeliskV6.Forms.Hermitian.MC → ObeliskV6.Forms.Hermitian.MC :=
fun (k : ObeliskV6.Forms.Gauss.GQ) (M : ObeliskV6.Forms.Hermitian.MC) =>
  { a := k * M.a, b := k * M.b, c := k * M.c, d := k * M.d }
-/
#guard_msgs in
#print ObeliskV6.Forms.Hermitian.smulM

/--
info: 'ObeliskV6.Forms.Hermitian.hI' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.Hermitian.hI

/--
info: ObeliskV6.Forms.Hermitian.hI : ObeliskV6.Forms.Gauss.GQ.I * ObeliskV6.Forms.Gauss.GQ.I = -1
-/
#guard_msgs in
#check ObeliskV6.Forms.Hermitian.hI

/--
info: 'ObeliskV6.Forms.Hermitian.pauli_relations' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.Hermitian.pauli_relations

/--
info: ObeliskV6.Forms.Hermitian.pauli_relations :
  ObeliskV6.Forms.HarmonicQuadruple.M2.mul ObeliskV6.Forms.Hermitian.Xc ObeliskV6.Forms.Hermitian.Xc =
      ObeliskV6.Forms.Hermitian.Ic ∧
    ObeliskV6.Forms.HarmonicQuadruple.M2.mul ObeliskV6.Forms.Hermitian.Yc ObeliskV6.Forms.Hermitian.Yc =
        ObeliskV6.Forms.Hermitian.Ic ∧
      ObeliskV6.Forms.HarmonicQuadruple.M2.mul ObeliskV6.Forms.Hermitian.Zc ObeliskV6.Forms.Hermitian.Zc =
          ObeliskV6.Forms.Hermitian.Ic ∧
        ObeliskV6.Forms.HarmonicQuadruple.M2.mul ObeliskV6.Forms.Hermitian.Xc ObeliskV6.Forms.Hermitian.Yc =
            (ObeliskV6.Forms.HarmonicQuadruple.M2.mul ObeliskV6.Forms.Hermitian.Yc ObeliskV6.Forms.Hermitian.Xc).neg ∧
          ObeliskV6.Forms.HarmonicQuadruple.M2.mul ObeliskV6.Forms.Hermitian.Yc ObeliskV6.Forms.Hermitian.Zc =
              (ObeliskV6.Forms.HarmonicQuadruple.M2.mul ObeliskV6.Forms.Hermitian.Zc ObeliskV6.Forms.Hermitian.Yc).neg ∧
            ObeliskV6.Forms.HarmonicQuadruple.M2.mul ObeliskV6.Forms.Hermitian.Xc ObeliskV6.Forms.Hermitian.Zc =
                (ObeliskV6.Forms.HarmonicQuadruple.M2.mul ObeliskV6.Forms.Hermitian.Zc
                    ObeliskV6.Forms.Hermitian.Xc).neg ∧
              (ObeliskV6.Forms.HarmonicQuadruple.M2.mul ObeliskV6.Forms.Hermitian.Xc ObeliskV6.Forms.Hermitian.Yc).mul
                    ObeliskV6.Forms.Hermitian.Zc =
                  ObeliskV6.Forms.Hermitian.smulM ObeliskV6.Forms.Gauss.GQ.I ObeliskV6.Forms.Hermitian.Ic ∧
                ObeliskV6.Forms.Hermitian.Yc =
                  ObeliskV6.Forms.Hermitian.smulM ObeliskV6.Forms.Gauss.GQ.I
                    (ObeliskV6.Forms.HarmonicQuadruple.M2.mul ObeliskV6.Forms.Hermitian.Xc ObeliskV6.Forms.Hermitian.Zc)
-/
#guard_msgs in
#check ObeliskV6.Forms.Hermitian.pauli_relations

/--
info: def ObeliskV6.Forms.Hermitian.pauliWord : ObeliskV6.Forms.Gauss.GQ → Bool → Bool → ObeliskV6.Forms.Hermitian.MC :=
fun (p : ObeliskV6.Forms.Gauss.GQ) (i j : Bool) =>
  ObeliskV6.Forms.Hermitian.smulM p
    (ObeliskV6.Forms.HarmonicQuadruple.M2.mul
      (if i = true then ObeliskV6.Forms.Hermitian.Xc else ObeliskV6.Forms.Hermitian.Ic)
      (if j = true then ObeliskV6.Forms.Hermitian.Zc else ObeliskV6.Forms.Hermitian.Ic))
-/
#guard_msgs in
#print ObeliskV6.Forms.Hermitian.pauliWord

/--
info: def ObeliskV6.Forms.Hermitian.sgn : Bool → ObeliskV6.Forms.Gauss.GQ :=
fun (b : Bool) => if b = true then -1 else 1
-/
#guard_msgs in
#print ObeliskV6.Forms.Hermitian.sgn

/--
info: 'ObeliskV6.Forms.Hermitian.pauliWord_mul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.Hermitian.pauliWord_mul

/--
info: ObeliskV6.Forms.Hermitian.pauliWord_mul (p p' : ObeliskV6.Forms.Gauss.GQ) (i j i' j' : Bool) :
  ObeliskV6.Forms.HarmonicQuadruple.M2.mul (ObeliskV6.Forms.Hermitian.pauliWord p i j)
      (ObeliskV6.Forms.Hermitian.pauliWord p' i' j') =
    ObeliskV6.Forms.Hermitian.pauliWord (p * p' * ObeliskV6.Forms.Hermitian.sgn (j && i')) (i ^^ i') (j ^^ j')
-/
#guard_msgs in
#check ObeliskV6.Forms.Hermitian.pauliWord_mul

/--
info: 'ObeliskV6.Forms.Hermitian.phases_close' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.Hermitian.phases_close

/--
info: ObeliskV6.Forms.Hermitian.phases_close (p p' : ObeliskV6.Forms.Gauss.GQ)
  (hp : p = 1 ∨ p = ObeliskV6.Forms.Gauss.GQ.I ∨ p = -1 ∨ p = -ObeliskV6.Forms.Gauss.GQ.I)
  (hp' : p' = 1 ∨ p' = ObeliskV6.Forms.Gauss.GQ.I ∨ p' = -1 ∨ p' = -ObeliskV6.Forms.Gauss.GQ.I) (b : Bool) :
  have q := p * p' * ObeliskV6.Forms.Hermitian.sgn b;
  q = 1 ∨ q = ObeliskV6.Forms.Gauss.GQ.I ∨ q = -1 ∨ q = -ObeliskV6.Forms.Gauss.GQ.I
-/
#guard_msgs in
#check ObeliskV6.Forms.Hermitian.phases_close

/--
info: 'ObeliskV6.Forms.Hermitian.pauli_center' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.Hermitian.pauli_center

/--
info: ObeliskV6.Forms.Hermitian.pauli_center (i j : Bool)
  (hX :
    ObeliskV6.Forms.HarmonicQuadruple.M2.mul (ObeliskV6.Forms.Hermitian.pauliWord 1 i j) ObeliskV6.Forms.Hermitian.Xc =
      ObeliskV6.Forms.HarmonicQuadruple.M2.mul ObeliskV6.Forms.Hermitian.Xc (ObeliskV6.Forms.Hermitian.pauliWord 1 i j))
  (hZ :
    ObeliskV6.Forms.HarmonicQuadruple.M2.mul (ObeliskV6.Forms.Hermitian.pauliWord 1 i j) ObeliskV6.Forms.Hermitian.Zc =
      ObeliskV6.Forms.HarmonicQuadruple.M2.mul ObeliskV6.Forms.Hermitian.Zc
        (ObeliskV6.Forms.Hermitian.pauliWord 1 i j)) :
  i = false ∧ j = false
-/
#guard_msgs in
#check ObeliskV6.Forms.Hermitian.pauli_center

/--
info: def ObeliskV6.Forms.Hermitian.herm : Rat → Rat → Rat → Rat → ObeliskV6.Forms.Hermitian.MC :=
fun (t x y z : Rat) =>
  { a := ObeliskV6.Forms.Hermitian.rq (t + z), b := { re := x, im := -y }, c := { re := x, im := y },
    d := ObeliskV6.Forms.Hermitian.rq (t - z) }
-/
#guard_msgs in
#print ObeliskV6.Forms.Hermitian.herm

/--
info: 'ObeliskV6.Forms.Hermitian.herm_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.Hermitian.herm_eq

/--
info: ObeliskV6.Forms.Hermitian.herm_eq (t x y z : Rat) :
  ObeliskV6.Forms.Hermitian.herm t x y z =
    {
      a :=
        ObeliskV6.Forms.Hermitian.rq t * ObeliskV6.Forms.Hermitian.Ic.a +
              ObeliskV6.Forms.Hermitian.rq x * ObeliskV6.Forms.Hermitian.Xc.a +
            ObeliskV6.Forms.Hermitian.rq y * ObeliskV6.Forms.Hermitian.Yc.a +
          ObeliskV6.Forms.Hermitian.rq z * ObeliskV6.Forms.Hermitian.Zc.a,
      b :=
        ObeliskV6.Forms.Hermitian.rq t * ObeliskV6.Forms.Hermitian.Ic.b +
              ObeliskV6.Forms.Hermitian.rq x * ObeliskV6.Forms.Hermitian.Xc.b +
            ObeliskV6.Forms.Hermitian.rq y * ObeliskV6.Forms.Hermitian.Yc.b +
          ObeliskV6.Forms.Hermitian.rq z * ObeliskV6.Forms.Hermitian.Zc.b,
      c :=
        ObeliskV6.Forms.Hermitian.rq t * ObeliskV6.Forms.Hermitian.Ic.c +
              ObeliskV6.Forms.Hermitian.rq x * ObeliskV6.Forms.Hermitian.Xc.c +
            ObeliskV6.Forms.Hermitian.rq y * ObeliskV6.Forms.Hermitian.Yc.c +
          ObeliskV6.Forms.Hermitian.rq z * ObeliskV6.Forms.Hermitian.Zc.c,
      d :=
        ObeliskV6.Forms.Hermitian.rq t * ObeliskV6.Forms.Hermitian.Ic.d +
              ObeliskV6.Forms.Hermitian.rq x * ObeliskV6.Forms.Hermitian.Xc.d +
            ObeliskV6.Forms.Hermitian.rq y * ObeliskV6.Forms.Hermitian.Yc.d +
          ObeliskV6.Forms.Hermitian.rq z * ObeliskV6.Forms.Hermitian.Zc.d }
-/
#guard_msgs in
#check ObeliskV6.Forms.Hermitian.herm_eq

/--
info: def ObeliskV6.Forms.Hermitian.IsHerm : ObeliskV6.Forms.Hermitian.MC → Prop :=
fun (M : ObeliskV6.Forms.Hermitian.MC) => M.a.im = 0 ∧ M.d.im = 0 ∧ M.b = M.c.conj
-/
#guard_msgs in
#print ObeliskV6.Forms.Hermitian.IsHerm

/--
info: 'ObeliskV6.Forms.Hermitian.herm_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.Hermitian.herm_iff

/--
info: ObeliskV6.Forms.Hermitian.herm_iff (M : ObeliskV6.Forms.Hermitian.MC) :
  ObeliskV6.Forms.Hermitian.IsHerm M ↔
    ∃ (t : Rat), ∃ (x : Rat), ∃ (y : Rat), ∃ (z : Rat), M = ObeliskV6.Forms.Hermitian.herm t x y z
-/
#guard_msgs in
#check ObeliskV6.Forms.Hermitian.herm_iff

/--
info: def ObeliskV6.Forms.Hermitian.detM : ObeliskV6.Forms.Hermitian.MC → ObeliskV6.Forms.Gauss.GQ :=
fun (M : ObeliskV6.Forms.Hermitian.MC) => M.a * M.d - M.b * M.c
-/
#guard_msgs in
#print ObeliskV6.Forms.Hermitian.detM

/--
info: 'ObeliskV6.Forms.Hermitian.det_herm' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.Hermitian.det_herm

/--
info: ObeliskV6.Forms.Hermitian.det_herm (t x y z : Rat) :
  ObeliskV6.Forms.Hermitian.detM (ObeliskV6.Forms.Hermitian.herm t x y z) =
    ObeliskV6.Forms.Hermitian.rq (t * t - x * x - y * y - z * z)
-/
#guard_msgs in
#check ObeliskV6.Forms.Hermitian.det_herm

/--
info: 'ObeliskV6.Forms.Hermitian.herm_slice' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.Hermitian.herm_slice

/--
info: ObeliskV6.Forms.Hermitian.herm_slice (t x z : Rat) :
  ObeliskV6.Forms.Hermitian.herm t x 0 z =
    { a := ObeliskV6.Forms.Hermitian.rq { t := t, x := x, z := z }.matrix.a,
      b := ObeliskV6.Forms.Hermitian.rq { t := t, x := x, z := z }.matrix.b,
      c := ObeliskV6.Forms.Hermitian.rq { t := t, x := x, z := z }.matrix.c,
      d := ObeliskV6.Forms.Hermitian.rq { t := t, x := x, z := z }.matrix.d }
-/
#guard_msgs in
#check ObeliskV6.Forms.Hermitian.herm_slice

/--
info: def ObeliskV6.Forms.Hermitian.conjM : ObeliskV6.Forms.Hermitian.MC → ObeliskV6.Forms.Hermitian.MC :=
fun (M : ObeliskV6.Forms.Hermitian.MC) => { a := M.a.conj, b := M.b.conj, c := M.c.conj, d := M.d.conj }
-/
#guard_msgs in
#print ObeliskV6.Forms.Hermitian.conjM

/--
info: 'ObeliskV6.Forms.Hermitian.conj_herm' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.Hermitian.conj_herm

/--
info: ObeliskV6.Forms.Hermitian.conj_herm (t x y z : Rat) :
  ObeliskV6.Forms.Hermitian.conjM (ObeliskV6.Forms.Hermitian.herm t x y z) = ObeliskV6.Forms.Hermitian.herm t x (-y) z
-/
#guard_msgs in
#check ObeliskV6.Forms.Hermitian.conj_herm

/--
info: 'ObeliskV6.Forms.Hermitian.conj_fixed_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.Hermitian.conj_fixed_iff

/--
info: ObeliskV6.Forms.Hermitian.conj_fixed_iff (t x y z : Rat) :
  ObeliskV6.Forms.Hermitian.conjM (ObeliskV6.Forms.Hermitian.herm t x y z) = ObeliskV6.Forms.Hermitian.herm t x y z ↔
    y = 0
-/
#guard_msgs in
#check ObeliskV6.Forms.Hermitian.conj_fixed_iff

/--
info: def ObeliskV6.Forms.Hermitian.hval : Rat → Rat → Rat → Rat → Rat → Rat → Rat → Rat → Rat :=
fun (t x y z p q r s : Rat) =>
  (t + z) * (p * p + q * q) + (t - z) * (r * r + s * s) + 2 * x * (p * r + q * s) + 2 * y * (p * s - q * r)
-/
#guard_msgs in
#print ObeliskV6.Forms.Hermitian.hval

/--
info: 'ObeliskV6.Forms.Hermitian.hval_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.Hermitian.hval_eq

/--
info: ObeliskV6.Forms.Hermitian.hval_eq (t x y z p q r s : Rat) :
  have v1 := { re := p, im := q };
  have v2 := { re := r, im := s };
  have Q := ObeliskV6.Forms.Hermitian.herm t x y z;
  v1.conj * (Q.a * v1 + Q.b * v2) + v2.conj * (Q.c * v1 + Q.d * v2) =
    ObeliskV6.Forms.Hermitian.rq (ObeliskV6.Forms.Hermitian.hval t x y z p q r s)
-/
#guard_msgs in
#check ObeliskV6.Forms.Hermitian.hval_eq

/--
info: 'ObeliskV6.Forms.Hermitian.sqnn' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.Hermitian.sqnn

/--
info: ObeliskV6.Forms.Hermitian.sqnn (a : Rat) : 0 ≤ a * a
-/
#guard_msgs in
#check ObeliskV6.Forms.Hermitian.sqnn

/--
info: 'ObeliskV6.Forms.Hermitian.complete' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.Hermitian.complete

/--
info: ObeliskV6.Forms.Hermitian.complete (t x y z p q r s : Rat) :
  (t + z) * ObeliskV6.Forms.Hermitian.hval t x y z p q r s =
    ((t + z) * p + x * r + y * s) * ((t + z) * p + x * r + y * s) +
        ((t + z) * q + x * s - y * r) * ((t + z) * q + x * s - y * r) +
      (t * t - x * x - y * y - z * z) * (r * r + s * s)
-/
#guard_msgs in
#check ObeliskV6.Forms.Hermitian.complete

/--
info: 'ObeliskV6.Forms.Hermitian.complete'' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.Hermitian.complete'

/--
info: ObeliskV6.Forms.Hermitian.complete' (t x y z p q r s : Rat) :
  (t - z) * ObeliskV6.Forms.Hermitian.hval t x y z p q r s =
    ((t - z) * r + x * p - y * q) * ((t - z) * r + x * p - y * q) +
        ((t - z) * s + x * q + y * p) * ((t - z) * s + x * q + y * p) +
      (t * t - x * x - y * y - z * z) * (p * p + q * q)
-/
#guard_msgs in
#check ObeliskV6.Forms.Hermitian.complete'

/--
info: def ObeliskV6.Forms.Hermitian.PSD : Rat → Rat → Rat → Rat → Prop :=
fun (t x y z : Rat) => ∀ (p q r s : Rat), 0 ≤ ObeliskV6.Forms.Hermitian.hval t x y z p q r s
-/
#guard_msgs in
#print ObeliskV6.Forms.Hermitian.PSD

/--
info: 'ObeliskV6.Forms.Hermitian.psd_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.Hermitian.psd_iff

/--
info: ObeliskV6.Forms.Hermitian.psd_iff (t x y z : Rat) :
  ObeliskV6.Forms.Hermitian.PSD t x y z ↔ 0 ≤ t ∧ 0 ≤ t * t - x * x - y * y - z * z
-/
#guard_msgs in
#check ObeliskV6.Forms.Hermitian.psd_iff

/--
info: 'ObeliskV6.Forms.Hermitian.indefinite_of_det_neg' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.Hermitian.indefinite_of_det_neg

/--
info: ObeliskV6.Forms.Hermitian.indefinite_of_det_neg (t x y z : Rat) (hd : t * t - x * x - y * y - z * z < 0) :
  (∃ (p : Rat), ∃ (q : Rat), ∃ (r : Rat), ∃ (s : Rat), 0 < ObeliskV6.Forms.Hermitian.hval t x y z p q r s) ∧
    ∃ (p : Rat), ∃ (q : Rat), ∃ (r : Rat), ∃ (s : Rat), ObeliskV6.Forms.Hermitian.hval t x y z p q r s < 0
-/
#guard_msgs in
#check ObeliskV6.Forms.Hermitian.indefinite_of_det_neg

/--
info: def ObeliskV6.Forms.Hermitian.outer : ObeliskV6.Forms.Gauss.GQ →
  ObeliskV6.Forms.Gauss.GQ → ObeliskV6.Forms.Hermitian.MC :=
fun (w1 w2 : ObeliskV6.Forms.Gauss.GQ) => { a := w1 * w1.conj, b := w1 * w2.conj, c := w2 * w1.conj, d := w2 * w2.conj }
-/
#guard_msgs in
#print ObeliskV6.Forms.Hermitian.outer

/--
info: 'ObeliskV6.Forms.Hermitian.outer_rank_one' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.Hermitian.outer_rank_one

/--
info: ObeliskV6.Forms.Hermitian.outer_rank_one (w1 w2 : ObeliskV6.Forms.Gauss.GQ) :
  ObeliskV6.Forms.Hermitian.IsHerm (ObeliskV6.Forms.Hermitian.outer w1 w2) ∧
    ObeliskV6.Forms.Hermitian.detM (ObeliskV6.Forms.Hermitian.outer w1 w2) = 0 ∧
      (ObeliskV6.Forms.Hermitian.outer w1 w2).a + (ObeliskV6.Forms.Hermitian.outer w1 w2).d =
        ObeliskV6.Forms.Hermitian.rq (w1.normSq + w2.normSq)
-/
#guard_msgs in
#check ObeliskV6.Forms.Hermitian.outer_rank_one

/--
info: 'ObeliskV6.Forms.Hermitian.rank_one_outer' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.Hermitian.rank_one_outer

/--
info: ObeliskV6.Forms.Hermitian.rank_one_outer (t x y z : Rat) (hd : t * t - x * x - y * y - z * z = 0) (hp : t + z ≠ 0) :
  ObeliskV6.Forms.Hermitian.herm t x y z =
    ObeliskV6.Forms.Hermitian.smulM (ObeliskV6.Forms.Hermitian.rq (1 / (t + z)))
      (ObeliskV6.Forms.Hermitian.outer (ObeliskV6.Forms.Hermitian.rq (t + z)) { re := x, im := y })
-/
#guard_msgs in
#check ObeliskV6.Forms.Hermitian.rank_one_outer

/--
info: 'ObeliskV6.Forms.Hermitian.boundary_angle_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.Hermitian.boundary_angle_iff

/--
info: ObeliskV6.Forms.Hermitian.boundary_angle_iff (t x y z : Rat) :
  2 * (t * t) = (t * t + x * x + y * y + z * z) * 1 ↔ t * t - x * x - y * y - z * z = 0
-/
#guard_msgs in
#check ObeliskV6.Forms.Hermitian.boundary_angle_iff

/--
info: 'ObeliskV6.Forms.Hermitian.Z_isotropic_circle' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.Hermitian.Z_isotropic_circle

/--
info: ObeliskV6.Forms.Hermitian.Z_isotropic_circle (a b : Rat) :
  ObeliskV6.Forms.Hermitian.hval 0 0 0 1 1 0 a b = 0 ↔ a * a + b * b = 1
-/
#guard_msgs in
#check ObeliskV6.Forms.Hermitian.Z_isotropic_circle

/--
info: 'ObeliskV6.Forms.Hermitian.Z_real_isotropic' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.Hermitian.Z_real_isotropic

/--
info: ObeliskV6.Forms.Hermitian.Z_real_isotropic (a : Rat) :
  ObeliskV6.Forms.Hermitian.hval 0 0 0 1 1 0 a 0 = 0 ↔ a = 1 ∨ a = -1
-/
#guard_msgs in
#check ObeliskV6.Forms.Hermitian.Z_real_isotropic
