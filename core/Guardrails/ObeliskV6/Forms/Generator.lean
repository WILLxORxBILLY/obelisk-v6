import ObeliskV6.Forms.Generator

/-! # Guard entries for `ObeliskV6.Forms.Generator`. See `Guardrails.lean` for the rules. -/

set_option pp.funBinderTypes true
set_option pp.coercions.types true

/-! ## ObeliskV6.Forms.Generator — `core/ObeliskV6/Forms/Generator.lean` -/

/--
info: def ObeliskV6.Forms.Generator.gen : Rat → Rat → Rat → ObeliskV6.Forms.Traceless.Traceless :=
fun (a b j : Rat) => { a := b, b := a - j, c := a + j }
-/
#guard_msgs in
#print ObeliskV6.Forms.Generator.gen

/--
info: def ObeliskV6.Forms.Generator.addM : ObeliskV6.Forms.HarmonicQuadruple.M2 Rat →
  ObeliskV6.Forms.HarmonicQuadruple.M2 Rat → ObeliskV6.Forms.HarmonicQuadruple.M2 Rat :=
fun (M N : ObeliskV6.Forms.HarmonicQuadruple.M2 Rat) =>
  { a := M.a + N.a, b := M.b + N.b, c := M.c + N.c, d := M.d + N.d }
-/
#guard_msgs in
#print ObeliskV6.Forms.Generator.addM

/--
info: def ObeliskV6.Forms.Generator.smulR : Rat →
  ObeliskV6.Forms.HarmonicQuadruple.M2 Rat → ObeliskV6.Forms.HarmonicQuadruple.M2 Rat :=
fun (k : Rat) (M : ObeliskV6.Forms.HarmonicQuadruple.M2 Rat) =>
  { a := k * M.a, b := k * M.b, c := k * M.c, d := k * M.d }
-/
#guard_msgs in
#print ObeliskV6.Forms.Generator.smulR

/--
info: def ObeliskV6.Forms.Generator.symPart : ObeliskV6.Forms.HarmonicQuadruple.M2 Rat →
  ObeliskV6.Forms.HarmonicQuadruple.M2 Rat :=
fun (M : ObeliskV6.Forms.HarmonicQuadruple.M2 Rat) => { a := M.a, b := (M.b + M.c) / 2, c := (M.b + M.c) / 2, d := M.d }
-/
#guard_msgs in
#print ObeliskV6.Forms.Generator.symPart

/--
info: def ObeliskV6.Forms.Generator.antiPart : ObeliskV6.Forms.HarmonicQuadruple.M2 Rat →
  ObeliskV6.Forms.HarmonicQuadruple.M2 Rat :=
fun (M : ObeliskV6.Forms.HarmonicQuadruple.M2 Rat) => { a := 0, b := (M.b - M.c) / 2, c := (M.c - M.b) / 2, d := 0 }
-/
#guard_msgs in
#print ObeliskV6.Forms.Generator.antiPart

/--
info: 'ObeliskV6.Forms.Generator.gen_matrix' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.Generator.gen_matrix

/--
info: ObeliskV6.Forms.Generator.gen_matrix (a b j : Rat) :
  (ObeliskV6.Forms.Generator.gen a b j).matrix =
    ObeliskV6.Forms.Generator.addM
      (ObeliskV6.Forms.Generator.addM
        (ObeliskV6.Forms.Generator.smulR a
          (ObeliskV6.Forms.HarmonicQuadruple.toRat ObeliskV6.Forms.HarmonicQuadruple.X))
        (ObeliskV6.Forms.Generator.smulR b
          (ObeliskV6.Forms.HarmonicQuadruple.toRat ObeliskV6.Forms.HarmonicQuadruple.Z)))
      (ObeliskV6.Forms.Generator.smulR j
        (ObeliskV6.Forms.HarmonicQuadruple.toRat
          (ObeliskV6.Forms.HarmonicQuadruple.X.mul ObeliskV6.Forms.HarmonicQuadruple.Z)))
-/
#guard_msgs in
#check ObeliskV6.Forms.Generator.gen_matrix

/--
info: 'ObeliskV6.Forms.Generator.gen_onto' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.Generator.gen_onto

/--
info: ObeliskV6.Forms.Generator.gen_onto (A : ObeliskV6.Forms.Traceless.Traceless) :
  ObeliskV6.Forms.Generator.gen ((A.b + A.c) / 2) A.a ((A.c - A.b) / 2) = A
-/
#guard_msgs in
#check ObeliskV6.Forms.Generator.gen_onto

/--
info: 'ObeliskV6.Forms.Generator.gen_sq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.Generator.gen_sq

/--
info: ObeliskV6.Forms.Generator.gen_sq (a b j : Rat) : (ObeliskV6.Forms.Generator.gen a b j).sq = a * a + b * b - j * j
-/
#guard_msgs in
#check ObeliskV6.Forms.Generator.gen_sq

/--
info: 'ObeliskV6.Forms.Generator.helmholtz_cartan' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.Generator.helmholtz_cartan

/--
info: ObeliskV6.Forms.Generator.helmholtz_cartan (a b j : Rat) :
  ObeliskV6.Forms.Generator.symPart (ObeliskV6.Forms.Generator.gen a b j).matrix =
      ObeliskV6.Forms.Generator.addM
        (ObeliskV6.Forms.Generator.smulR a
          (ObeliskV6.Forms.HarmonicQuadruple.toRat ObeliskV6.Forms.HarmonicQuadruple.X))
        (ObeliskV6.Forms.Generator.smulR b
          (ObeliskV6.Forms.HarmonicQuadruple.toRat ObeliskV6.Forms.HarmonicQuadruple.Z)) ∧
    ObeliskV6.Forms.Generator.antiPart (ObeliskV6.Forms.Generator.gen a b j).matrix =
        ObeliskV6.Forms.Generator.smulR j
          (ObeliskV6.Forms.HarmonicQuadruple.toRat
            (ObeliskV6.Forms.HarmonicQuadruple.X.mul ObeliskV6.Forms.HarmonicQuadruple.Z)) ∧
      (ObeliskV6.Forms.Generator.gen a b j).matrix.mul (ObeliskV6.Forms.Generator.gen a b j).matrix =
        ObeliskV6.Forms.Generator.smulR (a * a + b * b - j * j) ObeliskV6.Forms.HarmonicQuadruple.M2.one
-/
#guard_msgs in
#check ObeliskV6.Forms.Generator.helmholtz_cartan

/--
info: 'ObeliskV6.Forms.Generator.gen_exterior' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.Generator.gen_exterior

/--
info: ObeliskV6.Forms.Generator.gen_exterior (a b j s : Rat) (hs : s ≠ 0) (h : a * a + b * b - j * j = s * s)
  (hc : a + j ≠ 0) :
  ∃ (u₁ : Rat),
    ∃ (w₁ : Rat),
      ∃ (u₂ : Rat),
        ∃ (w₂ : Rat),
          (ObeliskV6.Forms.Generator.gen a b j).fixPoly u₁ w₁ = 0 ∧
            (ObeliskV6.Forms.Generator.gen a b j).fixPoly u₂ w₂ = 0 ∧
              (u₁ ≠ 0 ∨ w₁ ≠ 0) ∧ (u₂ ≠ 0 ∨ w₂ ≠ 0) ∧ ¬ObeliskV6.Forms.BinaryForm.Same u₁ w₁ u₂ w₂
-/
#guard_msgs in
#check ObeliskV6.Forms.Generator.gen_exterior

/--
info: 'ObeliskV6.Forms.Generator.gen_interior' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.Generator.gen_interior

/--
info: ObeliskV6.Forms.Generator.gen_interior (a b j : Rat) (h : a * a + b * b - j * j < 0) (u w : Rat)
  (hz : (ObeliskV6.Forms.Generator.gen a b j).fixPoly u w = 0) : u = 0 ∧ w = 0
-/
#guard_msgs in
#check ObeliskV6.Forms.Generator.gen_interior

/--
info: 'ObeliskV6.Forms.Generator.gen_boundary' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.Generator.gen_boundary

/--
info: ObeliskV6.Forms.Generator.gen_boundary (a b j : Rat)
  (hA : ObeliskV6.Forms.Generator.gen a b j ≠ ObeliskV6.Forms.Traceless.Traceless.zero) (h : a * a + b * b = j * j) :
  (ObeliskV6.Forms.Generator.gen a b j).matrix.mul (ObeliskV6.Forms.Generator.gen a b j).matrix =
      { a := 0, b := 0, c := 0, d := 0 } ∧
    ∃ (lam : Rat),
      ∃ (p : Rat),
        ∃ (q : Rat),
          lam ≠ 0 ∧
            (p ≠ 0 ∨ q ≠ 0) ∧
              ∀ (u w : Rat),
                (ObeliskV6.Forms.Generator.gen a b j).fixPoly u w = lam * ((p * u + q * w) * (p * u + q * w))
-/
#guard_msgs in
#check ObeliskV6.Forms.Generator.gen_boundary

/--
info: def ObeliskV6.Forms.Generator.flow : ObeliskV6.Forms.Traceless.Traceless →
  Rat → ObeliskV6.Forms.HarmonicQuadruple.M2 Rat :=
fun (A : ObeliskV6.Forms.Traceless.Traceless) (t : Rat) =>
  { a := 1 + t * A.a, b := t * A.b, c := t * A.c, d := 1 - t * A.a }
-/
#guard_msgs in
#print ObeliskV6.Forms.Generator.flow

/--
info: 'ObeliskV6.Forms.Generator.gen_boundary_flow' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.Generator.gen_boundary_flow

/--
info: ObeliskV6.Forms.Generator.gen_boundary_flow (A : ObeliskV6.Forms.Traceless.Traceless) (h : A.sq = 0) (s t : Rat) :
  (ObeliskV6.Forms.Generator.flow A s).mul (ObeliskV6.Forms.Generator.flow A t) =
    ObeliskV6.Forms.Generator.flow A (s + t)
-/
#guard_msgs in
#check ObeliskV6.Forms.Generator.gen_boundary_flow

/--
info: 'ObeliskV6.Forms.Generator.gen_zero_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.Generator.gen_zero_iff

/--
info: ObeliskV6.Forms.Generator.gen_zero_iff (a b j : Rat) :
  ObeliskV6.Forms.Generator.gen a b j = ObeliskV6.Forms.Traceless.Traceless.zero ↔ a = 0 ∧ b = 0 ∧ j = 0
-/
#guard_msgs in
#check ObeliskV6.Forms.Generator.gen_zero_iff

/--
info: def ObeliskV6.Forms.Generator.smulCT : ObeliskV6.Forms.Gauss.GQ →
  ObeliskV6.Forms.ComplexChange.CT → ObeliskV6.Forms.ComplexChange.CT :=
fun (k : ObeliskV6.Forms.Gauss.GQ) (A : ObeliskV6.Forms.ComplexChange.CT) =>
  { a := k * A.a, b := k * A.b, c := k * A.c }
-/
#guard_msgs in
#print ObeliskV6.Forms.Generator.smulCT

/--
info: 'ObeliskV6.Forms.Generator.wick_flips' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.Generator.wick_flips

/--
info: ObeliskV6.Forms.Generator.wick_flips (A : ObeliskV6.Forms.Traceless.Traceless) :
  (ObeliskV6.Forms.Generator.smulCT ObeliskV6.Forms.Gauss.GQ.I (ObeliskV6.Forms.ComplexChange.ofReal A)).sq =
    -ObeliskV6.Forms.ComplexChange.rq A.sq
-/
#guard_msgs in
#check ObeliskV6.Forms.Generator.wick_flips

/--
info: def ObeliskV6.Forms.Generator.iZ : ObeliskV6.Forms.Hermitian.MC :=
ObeliskV6.Forms.Hermitian.smulM ObeliskV6.Forms.Gauss.GQ.I ObeliskV6.Forms.Hermitian.Zc
-/
#guard_msgs in
#print ObeliskV6.Forms.Generator.iZ

/--
info: 'ObeliskV6.Forms.Generator.boost_ipi_square' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.Generator.boost_ipi_square

/--
info: ObeliskV6.Forms.Generator.boost_ipi_square :
  ObeliskV6.Forms.HarmonicQuadruple.M2.mul ObeliskV6.Forms.Generator.iZ ObeliskV6.Forms.Generator.iZ =
    ObeliskV6.Forms.HarmonicQuadruple.M2.neg ObeliskV6.Forms.Hermitian.Ic
-/
#guard_msgs in
#check ObeliskV6.Forms.Generator.boost_ipi_square

/--
info: 'ObeliskV6.Forms.Generator.boost_ipi_inverse' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.Generator.boost_ipi_inverse

/--
info: ObeliskV6.Forms.Generator.boost_ipi_inverse :
  ObeliskV6.Forms.HarmonicQuadruple.M2.mul
      (ObeliskV6.Forms.Hermitian.smulM (-ObeliskV6.Forms.Gauss.GQ.I) ObeliskV6.Forms.Hermitian.Zc)
      ObeliskV6.Forms.Generator.iZ =
    ObeliskV6.Forms.Hermitian.Ic
-/
#guard_msgs in
#check ObeliskV6.Forms.Generator.boost_ipi_inverse

/--
info: 'ObeliskV6.Forms.Generator.boost_ipi_reflection' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.Generator.boost_ipi_reflection

/--
info: ObeliskV6.Forms.Generator.boost_ipi_reflection (t x y z : Rat) :
  (ObeliskV6.Forms.HarmonicQuadruple.M2.mul ObeliskV6.Forms.Generator.iZ (ObeliskV6.Forms.Hermitian.herm t x y z)).mul
      ObeliskV6.Forms.Generator.iZ =
    ObeliskV6.Forms.Hermitian.herm (-t) x y (-z)
-/
#guard_msgs in
#check ObeliskV6.Forms.Generator.boost_ipi_reflection

/--
info: 'ObeliskV6.Forms.Generator.real_slice_rotation' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.Generator.real_slice_rotation

/--
info: ObeliskV6.Forms.Generator.real_slice_rotation (t x y z : Rat) :
  (ObeliskV6.Forms.HarmonicQuadruple.M2.mul ObeliskV6.Forms.Generator.iZ (ObeliskV6.Forms.Hermitian.herm t x y z)).mul
      (ObeliskV6.Forms.Hermitian.smulM (-ObeliskV6.Forms.Gauss.GQ.I) ObeliskV6.Forms.Hermitian.Zc) =
    ObeliskV6.Forms.Hermitian.herm t (-x) (-y) z
-/
#guard_msgs in
#check ObeliskV6.Forms.Generator.real_slice_rotation

/--
info: def ObeliskV6.Forms.Generator.portAct : ObeliskV6.Forms.Hermitian.MC →
  ObeliskV6.Forms.Gauss.GQ × ObeliskV6.Forms.Gauss.GQ → ObeliskV6.Forms.Gauss.GQ × ObeliskV6.Forms.Gauss.GQ :=
fun (M : ObeliskV6.Forms.Hermitian.MC) (p : ObeliskV6.Forms.Gauss.GQ × ObeliskV6.Forms.Gauss.GQ) =>
  (M.a * p.fst + M.b * p.snd, M.c * p.fst + M.d * p.snd)
-/
#guard_msgs in
#print ObeliskV6.Forms.Generator.portAct

/--
info: 'ObeliskV6.Forms.Generator.boost_ipi_harmonic' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.Generator.boost_ipi_harmonic

/--
info: ObeliskV6.Forms.Generator.boost_ipi_harmonic (u w : ObeliskV6.Forms.Gauss.GQ) :
  ObeliskV6.Forms.Generator.portAct ObeliskV6.Forms.Generator.iZ (u, w) =
    (ObeliskV6.Forms.Gauss.GQ.I * u, ObeliskV6.Forms.Gauss.GQ.I * -w)
-/
#guard_msgs in
#check ObeliskV6.Forms.Generator.boost_ipi_harmonic

/--
info: def ObeliskV6.Forms.Generator.XZc : ObeliskV6.Forms.Hermitian.MC :=
ObeliskV6.Forms.HarmonicQuadruple.M2.mul ObeliskV6.Forms.Hermitian.Xc ObeliskV6.Forms.Hermitian.Zc
-/
#guard_msgs in
#print ObeliskV6.Forms.Generator.XZc

/--
info: def ObeliskV6.Forms.Generator.gConj : ObeliskV6.Forms.Hermitian.MC :=
{ a := 1, b := ObeliskV6.Forms.Gauss.GQ.I, c := ObeliskV6.Forms.Gauss.GQ.I * { re := 1 / 2, im := 0 },
  d := { re := 1 / 2, im := 0 } }
-/
#guard_msgs in
#print ObeliskV6.Forms.Generator.gConj

/--
info: def ObeliskV6.Forms.Generator.gConjInv : ObeliskV6.Forms.Hermitian.MC :=
{ a := { re := 1 / 2, im := 0 }, b := -ObeliskV6.Forms.Gauss.GQ.I,
  c := -(ObeliskV6.Forms.Gauss.GQ.I * { re := 1 / 2, im := 0 }), d := 1 }
-/
#guard_msgs in
#print ObeliskV6.Forms.Generator.gConjInv

/--
info: 'ObeliskV6.Forms.Generator.ipi_conj_XZ' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.Generator.ipi_conj_XZ

/--
info: ObeliskV6.Forms.Generator.ipi_conj_XZ :
  ObeliskV6.Forms.HarmonicQuadruple.M2.mul ObeliskV6.Forms.Generator.gConj ObeliskV6.Forms.Generator.XZc =
      ObeliskV6.Forms.HarmonicQuadruple.M2.mul ObeliskV6.Forms.Generator.iZ ObeliskV6.Forms.Generator.gConj ∧
    ObeliskV6.Forms.Hermitian.detM ObeliskV6.Forms.Generator.gConj = 1 ∧
      ObeliskV6.Forms.HarmonicQuadruple.M2.mul ObeliskV6.Forms.Generator.gConj ObeliskV6.Forms.Generator.gConjInv =
          ObeliskV6.Forms.Hermitian.Ic ∧
        ObeliskV6.Forms.HarmonicQuadruple.M2.mul ObeliskV6.Forms.Generator.gConjInv ObeliskV6.Forms.Generator.gConj =
          ObeliskV6.Forms.Hermitian.Ic
-/
#guard_msgs in
#check ObeliskV6.Forms.Generator.ipi_conj_XZ
