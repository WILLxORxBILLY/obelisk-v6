import ObeliskV6.Analysis.TunnellingComplex

/-! # Guard entries for `ObeliskV6.Analysis.TunnellingComplex`. See `Guardrails.lean` for the rules. -/

set_option pp.funBinderTypes true
set_option pp.coercions.types true

/-! ## ObeliskV6.Analysis.TunnellingComplex — `ObeliskV6/Analysis/TunnellingComplex.lean` -/

/--
info: 'ObeliskV6.Analysis.TunnellingComplex.lossless_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.TunnellingComplex.lossless_iff

/--
info: ObeliskV6.Analysis.TunnellingComplex.lossless_iff {a b c d : ℂ} (hdet : a * d - b * c = 1) :
  (starRingEnd ℂ : ℂ → ℂ) a * a - (starRingEnd ℂ : ℂ → ℂ) c * c = 1 ∧
      (starRingEnd ℂ : ℂ → ℂ) a * b - (starRingEnd ℂ : ℂ → ℂ) c * d = 0 ∧
        (starRingEnd ℂ : ℂ → ℂ) b * a - (starRingEnd ℂ : ℂ → ℂ) d * c = 0 ∧
          (starRingEnd ℂ : ℂ → ℂ) b * b - (starRingEnd ℂ : ℂ → ℂ) d * d = -1 ↔
    d = (starRingEnd ℂ : ℂ → ℂ) a ∧
      b = (starRingEnd ℂ : ℂ → ℂ) c ∧ (starRingEnd ℂ : ℂ → ℂ) a * a - (starRingEnd ℂ : ℂ → ℂ) c * c = 1
-/
#guard_msgs in
#check ObeliskV6.Analysis.TunnellingComplex.lossless_iff

/--
info: def ObeliskV6.Analysis.TunnellingComplex.J : Matrix (Fin 2) (Fin 2) ℂ :=
!![1, 0; 0, -1]
-/
#guard_msgs in
#print ObeliskV6.Analysis.TunnellingComplex.J

/--
info: 'ObeliskV6.Analysis.TunnellingComplex.J_det' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.TunnellingComplex.J_det

/--
info: ObeliskV6.Analysis.TunnellingComplex.J_det : ObeliskV6.Analysis.TunnellingComplex.J.det = -1
-/
#guard_msgs in
#check ObeliskV6.Analysis.TunnellingComplex.J_det

/--
info: 'ObeliskV6.Analysis.TunnellingComplex.lossless_matrix_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.TunnellingComplex.lossless_matrix_iff

/--
info: ObeliskV6.Analysis.TunnellingComplex.lossless_matrix_iff (W : Matrix (Fin 2) (Fin 2) ℂ) (hdet : W.det = 1) :
  W.conjTranspose * ObeliskV6.Analysis.TunnellingComplex.J * W = ObeliskV6.Analysis.TunnellingComplex.J ↔
    W 1 1 = (starRingEnd ℂ : ℂ → ℂ) (W 0 0) ∧
      W 0 1 = (starRingEnd ℂ : ℂ → ℂ) (W 1 0) ∧
        (starRingEnd ℂ : ℂ → ℂ) (W 0 0) * W 0 0 - (starRingEnd ℂ : ℂ → ℂ) (W 1 0) * W 1 0 = 1
-/
#guard_msgs in
#check ObeliskV6.Analysis.TunnellingComplex.lossless_matrix_iff

/--
info: 'ObeliskV6.Analysis.TunnellingComplex.transmission' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.TunnellingComplex.transmission

/--
info: ObeliskV6.Analysis.TunnellingComplex.transmission {a c t r : ℂ}
  (h11 : (Complex.normSq : ℂ → ℝ) a - (Complex.normSq : ℂ → ℝ) c = 1) (ht : 1 = a * t) (hr : r = c * t) :
  (Complex.normSq : ℂ → ℝ) t * (Complex.normSq : ℂ → ℝ) a = 1 ∧
    (Complex.normSq : ℂ → ℝ) r + (Complex.normSq : ℂ → ℝ) t = 1
-/
#guard_msgs in
#check ObeliskV6.Analysis.TunnellingComplex.transmission

/--
info: 'ObeliskV6.Analysis.TunnellingComplex.inv_trans_cosh' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.TunnellingComplex.inv_trans_cosh

/--
info: ObeliskV6.Analysis.TunnellingComplex.inv_trans_cosh {a c : ℂ}
  (h11 : (Complex.normSq : ℂ → ℝ) a - (Complex.normSq : ℂ → ℝ) c = 1) :
  (Complex.normSq : ℂ → ℝ) a =
    (1 +
        ((Complex.normSq : ℂ → ℝ) a + (Complex.normSq : ℂ → ℝ) ((starRingEnd ℂ : ℂ → ℂ) c) +
              (Complex.normSq : ℂ → ℝ) c +
            (Complex.normSq : ℂ → ℝ) ((starRingEnd ℂ : ℂ → ℂ) a)) /
          2) /
      2
-/
#guard_msgs in
#check ObeliskV6.Analysis.TunnellingComplex.inv_trans_cosh

/--
info: 'ObeliskV6.Analysis.TunnellingComplex.inv_trans_cosh_matrix' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.TunnellingComplex.inv_trans_cosh_matrix

/--
info: ObeliskV6.Analysis.TunnellingComplex.inv_trans_cosh_matrix {a c : ℂ}
  (h11 : (Complex.normSq : ℂ → ℝ) a - (Complex.normSq : ℂ → ℝ) c = 1) :
  have W := !![a, (starRingEnd ℂ : ℂ → ℂ) c; c, (starRingEnd ℂ : ℂ → ℂ) a];
  (↑((Complex.normSq : ℂ → ℝ) a) : ℂ) = (1 + (W * W.conjTranspose).trace / 2) / 2
-/
#guard_msgs in
#check ObeliskV6.Analysis.TunnellingComplex.inv_trans_cosh_matrix

/--
info: 'ObeliskV6.Analysis.TunnellingComplex.trace_real' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.TunnellingComplex.trace_real

/--
info: ObeliskV6.Analysis.TunnellingComplex.trace_real (W K : Matrix (Fin 2) (Fin 2) ℂ) (hdet : W.det = 1) (hK : IsUnit K.det)
  (hkeep : W.conjTranspose * K * W = K) : (starRingEnd ℂ : ℂ → ℂ) W.trace = W.trace
-/
#guard_msgs in
#check ObeliskV6.Analysis.TunnellingComplex.trace_real

/--
info: 'ObeliskV6.Analysis.TunnellingComplex.lossless_trace_real' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.TunnellingComplex.lossless_trace_real

/--
info: ObeliskV6.Analysis.TunnellingComplex.lossless_trace_real (W : Matrix (Fin 2) (Fin 2) ℂ) (hdet : W.det = 1)
  (hkeep : W.conjTranspose * ObeliskV6.Analysis.TunnellingComplex.J * W = ObeliskV6.Analysis.TunnellingComplex.J) :
  (starRingEnd ℂ : ℂ → ℂ) W.trace = W.trace
-/
#guard_msgs in
#check ObeliskV6.Analysis.TunnellingComplex.lossless_trace_real

/--
info: 'ObeliskV6.Analysis.TunnellingComplex.square_trace_real_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.TunnellingComplex.square_trace_real_iff

/--
info: ObeliskV6.Analysis.TunnellingComplex.square_trace_real_iff {x : ℂ} (hx : x ≠ 0) :
  (x + x⁻¹).im = 0 ↔ x.im = 0 ∨ (Complex.normSq : ℂ → ℝ) x = 1
-/
#guard_msgs in
#check ObeliskV6.Analysis.TunnellingComplex.square_trace_real_iff

/--
info: 'ObeliskV6.Analysis.TunnellingComplex.square_unit' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.TunnellingComplex.square_unit

/--
info: ObeliskV6.Analysis.TunnellingComplex.square_unit {x : ℂ} (h : (Complex.normSq : ℂ → ℝ) x = 1) :
  x + x⁻¹ = 2 * (↑x.re : ℂ) ∧ 0 ≤ 1 - x.re ^ 2
-/
#guard_msgs in
#check ObeliskV6.Analysis.TunnellingComplex.square_unit

/--
info: def ObeliskV6.Analysis.TunnellingComplex.portMat : (Obelisk.ExteriorField.Port ℂ → Obelisk.ExteriorField.Port ℂ) →
  Matrix (Fin 2) (Fin 2) ℂ :=
fun (f : Obelisk.ExteriorField.Port ℂ → Obelisk.ExteriorField.Port ℂ) =>
  !![(f { u := 1, v := 0 }).u, (f { u := 0, v := 1 }).u; (f { u := 1, v := 0 }).v, (f { u := 0, v := 1 }).v]
-/
#guard_msgs in
#print ObeliskV6.Analysis.TunnellingComplex.portMat

/--
info: def ObeliskV6.Analysis.TunnellingComplex.PortLin : (Obelisk.ExteriorField.Port ℂ → Obelisk.ExteriorField.Port ℂ) →
  Prop :=
fun (f : Obelisk.ExteriorField.Port ℂ → Obelisk.ExteriorField.Port ℂ) =>
  ∀ (v : Obelisk.ExteriorField.Port ℂ),
    f v =
      {
        u :=
          ObeliskV6.Analysis.TunnellingComplex.portMat f 0 0 * v.u +
            ObeliskV6.Analysis.TunnellingComplex.portMat f 0 1 * v.v,
        v :=
          ObeliskV6.Analysis.TunnellingComplex.portMat f 1 0 * v.u +
            ObeliskV6.Analysis.TunnellingComplex.portMat f 1 1 * v.v }
-/
#guard_msgs in
#print ObeliskV6.Analysis.TunnellingComplex.PortLin

/--
info: 'ObeliskV6.Analysis.TunnellingComplex.portMat_trace' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.TunnellingComplex.portMat_trace

/--
info: ObeliskV6.Analysis.TunnellingComplex.portMat_trace (f : Obelisk.ExteriorField.Port ℂ → Obelisk.ExteriorField.Port ℂ) :
  (ObeliskV6.Analysis.TunnellingComplex.portMat f).trace = ObeliskV6.Bridges.PortTransport.trace2 f
-/
#guard_msgs in
#check ObeliskV6.Analysis.TunnellingComplex.portMat_trace

/--
info: 'ObeliskV6.Analysis.TunnellingComplex.transport_portLin' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.TunnellingComplex.transport_portLin

/--
info: ObeliskV6.Analysis.TunnellingComplex.transport_portLin (x s y : Obelisk.ExteriorField.Port ℂ) :
  ObeliskV6.Analysis.TunnellingComplex.PortLin (ObeliskV6.Bridges.PortTransport.transport x s y)
-/
#guard_msgs in
#check ObeliskV6.Analysis.TunnellingComplex.transport_portLin

/--
info: 'ObeliskV6.Analysis.TunnellingComplex.portMat_comp' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.TunnellingComplex.portMat_comp

/--
info: ObeliskV6.Analysis.TunnellingComplex.portMat_comp {f g : Obelisk.ExteriorField.Port ℂ → Obelisk.ExteriorField.Port ℂ}
  (hf : ObeliskV6.Analysis.TunnellingComplex.PortLin f) (hg : ObeliskV6.Analysis.TunnellingComplex.PortLin g) :
  (ObeliskV6.Analysis.TunnellingComplex.portMat fun (v : Obelisk.ExteriorField.Port ℂ) => f (g v)) =
      ObeliskV6.Analysis.TunnellingComplex.portMat f * ObeliskV6.Analysis.TunnellingComplex.portMat g ∧
    ObeliskV6.Analysis.TunnellingComplex.PortLin fun (v : Obelisk.ExteriorField.Port ℂ) => f (g v)
-/
#guard_msgs in
#check ObeliskV6.Analysis.TunnellingComplex.portMat_comp

/--
info: 'ObeliskV6.Analysis.TunnellingComplex.portMat_transport_det' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.TunnellingComplex.portMat_transport_det

/--
info: ObeliskV6.Analysis.TunnellingComplex.portMat_transport_det (x s y : Obelisk.ExteriorField.Port ℂ)
  (hx : Obelisk.ExteriorField.bracket x s ≠ 0) (hy : Obelisk.ExteriorField.bracket y s ≠ 0) :
  (ObeliskV6.Analysis.TunnellingComplex.portMat (ObeliskV6.Bridges.PortTransport.transport x s y)).det = 1
-/
#guard_msgs in
#check ObeliskV6.Analysis.TunnellingComplex.portMat_transport_det

/--
info: 'ObeliskV6.Analysis.TunnellingComplex.portMat_square_det' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.TunnellingComplex.portMat_square_det

/--
info: ObeliskV6.Analysis.TunnellingComplex.portMat_square_det (a b c d : Obelisk.ExteriorField.Port ℂ)
  (hab : Obelisk.ExteriorField.bracket a b ≠ 0) (hbc : Obelisk.ExteriorField.bracket b c ≠ 0)
  (hcd : Obelisk.ExteriorField.bracket c d ≠ 0) (hda : Obelisk.ExteriorField.bracket d a ≠ 0) :
  (ObeliskV6.Analysis.TunnellingComplex.portMat (ObeliskV6.Bridges.PortTransport.squareHol a b c d)).det = 1
-/
#guard_msgs in
#check ObeliskV6.Analysis.TunnellingComplex.portMat_square_det

/--
info: 'ObeliskV6.Analysis.TunnellingComplex.square_lossless_real' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.TunnellingComplex.square_lossless_real

/--
info: ObeliskV6.Analysis.TunnellingComplex.square_lossless_real (a b c d : Obelisk.ExteriorField.Port ℂ)
  (hab : Obelisk.ExteriorField.bracket a b ≠ 0) (hbc : Obelisk.ExteriorField.bracket b c ≠ 0)
  (hcd : Obelisk.ExteriorField.bracket c d ≠ 0) (hda : Obelisk.ExteriorField.bracket d a ≠ 0)
  (K : Matrix (Fin 2) (Fin 2) ℂ) (hK : IsUnit K.det)
  (hkeep :
    (ObeliskV6.Analysis.TunnellingComplex.portMat (ObeliskV6.Bridges.PortTransport.squareHol a b c d)).conjTranspose *
          K *
        ObeliskV6.Analysis.TunnellingComplex.portMat (ObeliskV6.Bridges.PortTransport.squareHol a b c d) =
      K) :
  have x :=
    Obelisk.ExteriorField.bracket a b * Obelisk.ExteriorField.bracket c d /
      (Obelisk.ExteriorField.bracket a d * Obelisk.ExteriorField.bracket b c);
  x.im = 0 ∨ (Complex.normSq : ℂ → ℝ) x = 1
-/
#guard_msgs in
#check ObeliskV6.Analysis.TunnellingComplex.square_lossless_real

/--
info: 'ObeliskV6.Analysis.TunnellingComplex.triangle_complex' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.TunnellingComplex.triangle_complex

/--
info: ObeliskV6.Analysis.TunnellingComplex.triangle_complex (a b c : Obelisk.ExteriorField.Port ℂ)
  (hab : Obelisk.ExteriorField.bracket a b ≠ 0) (hbc : Obelisk.ExteriorField.bracket b c ≠ 0)
  (hca : Obelisk.ExteriorField.bracket c a ≠ 0) :
  ObeliskV6.Bridges.PortTransport.trace2 (ObeliskV6.Bridges.PortTransport.triangleHol a b c) = 0 ∧
    (ObeliskV6.Analysis.TunnellingComplex.portMat (ObeliskV6.Bridges.PortTransport.triangleHol a b c)).trace = 0 ∧
      ObeliskV6.Analysis.TunnellingComplex.portMat (ObeliskV6.Bridges.PortTransport.triangleHol a b c) ^ 2 = -1
-/
#guard_msgs in
#check ObeliskV6.Analysis.TunnellingComplex.triangle_complex

/--
info: def ObeliskV6.Analysis.TunnellingComplex.gqToC : ObeliskV6.Forms.Gauss.GQ → ℂ :=
fun (z : ObeliskV6.Forms.Gauss.GQ) => { re := (↑z.re : ℝ), im := (↑z.im : ℝ) }
-/
#guard_msgs in
#print ObeliskV6.Analysis.TunnellingComplex.gqToC

/--
info: def ObeliskV6.Analysis.TunnellingComplex.mcToC : ObeliskV6.Forms.Hermitian.MC → Matrix (Fin 2) (Fin 2) ℂ :=
fun (M : ObeliskV6.Forms.Hermitian.MC) =>
  !![ObeliskV6.Analysis.TunnellingComplex.gqToC M.a, ObeliskV6.Analysis.TunnellingComplex.gqToC M.b;
    ObeliskV6.Analysis.TunnellingComplex.gqToC M.c, ObeliskV6.Analysis.TunnellingComplex.gqToC M.d]
-/
#guard_msgs in
#print ObeliskV6.Analysis.TunnellingComplex.mcToC

/--
info: 'ObeliskV6.Analysis.TunnellingComplex.gqToC_add' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.TunnellingComplex.gqToC_add

/--
info: ObeliskV6.Analysis.TunnellingComplex.gqToC_add (a b : ObeliskV6.Forms.Gauss.GQ) :
  ObeliskV6.Analysis.TunnellingComplex.gqToC (a + b) =
    ObeliskV6.Analysis.TunnellingComplex.gqToC a + ObeliskV6.Analysis.TunnellingComplex.gqToC b
-/
#guard_msgs in
#check ObeliskV6.Analysis.TunnellingComplex.gqToC_add

/--
info: 'ObeliskV6.Analysis.TunnellingComplex.gqToC_sub' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.TunnellingComplex.gqToC_sub

/--
info: ObeliskV6.Analysis.TunnellingComplex.gqToC_sub (a b : ObeliskV6.Forms.Gauss.GQ) :
  ObeliskV6.Analysis.TunnellingComplex.gqToC (a - b) =
    ObeliskV6.Analysis.TunnellingComplex.gqToC a - ObeliskV6.Analysis.TunnellingComplex.gqToC b
-/
#guard_msgs in
#check ObeliskV6.Analysis.TunnellingComplex.gqToC_sub

/--
info: 'ObeliskV6.Analysis.TunnellingComplex.gqToC_neg' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.TunnellingComplex.gqToC_neg

/--
info: ObeliskV6.Analysis.TunnellingComplex.gqToC_neg (a : ObeliskV6.Forms.Gauss.GQ) :
  ObeliskV6.Analysis.TunnellingComplex.gqToC (-a) = -ObeliskV6.Analysis.TunnellingComplex.gqToC a
-/
#guard_msgs in
#check ObeliskV6.Analysis.TunnellingComplex.gqToC_neg

/--
info: 'ObeliskV6.Analysis.TunnellingComplex.gqToC_mul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.TunnellingComplex.gqToC_mul

/--
info: ObeliskV6.Analysis.TunnellingComplex.gqToC_mul (a b : ObeliskV6.Forms.Gauss.GQ) :
  ObeliskV6.Analysis.TunnellingComplex.gqToC (a * b) =
    ObeliskV6.Analysis.TunnellingComplex.gqToC a * ObeliskV6.Analysis.TunnellingComplex.gqToC b
-/
#guard_msgs in
#check ObeliskV6.Analysis.TunnellingComplex.gqToC_mul

/--
info: 'ObeliskV6.Analysis.TunnellingComplex.gqToC_one' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.TunnellingComplex.gqToC_one

/--
info: ObeliskV6.Analysis.TunnellingComplex.gqToC_one : ObeliskV6.Analysis.TunnellingComplex.gqToC 1 = 1
-/
#guard_msgs in
#check ObeliskV6.Analysis.TunnellingComplex.gqToC_one

/--
info: 'ObeliskV6.Analysis.TunnellingComplex.gqToC_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.TunnellingComplex.gqToC_zero

/--
info: ObeliskV6.Analysis.TunnellingComplex.gqToC_zero : ObeliskV6.Analysis.TunnellingComplex.gqToC 0 = 0
-/
#guard_msgs in
#check ObeliskV6.Analysis.TunnellingComplex.gqToC_zero

/--
info: 'ObeliskV6.Analysis.TunnellingComplex.gqToC_conj' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.TunnellingComplex.gqToC_conj

/--
info: ObeliskV6.Analysis.TunnellingComplex.gqToC_conj (a : ObeliskV6.Forms.Gauss.GQ) :
  ObeliskV6.Analysis.TunnellingComplex.gqToC a.conj =
    (starRingEnd ℂ : ℂ → ℂ) (ObeliskV6.Analysis.TunnellingComplex.gqToC a)
-/
#guard_msgs in
#check ObeliskV6.Analysis.TunnellingComplex.gqToC_conj

/--
info: 'ObeliskV6.Analysis.TunnellingComplex.gqToC_normSq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.TunnellingComplex.gqToC_normSq

/--
info: ObeliskV6.Analysis.TunnellingComplex.gqToC_normSq (a : ObeliskV6.Forms.Gauss.GQ) :
  (Complex.normSq : ℂ → ℝ) (ObeliskV6.Analysis.TunnellingComplex.gqToC a) = (↑a.normSq : ℝ)
-/
#guard_msgs in
#check ObeliskV6.Analysis.TunnellingComplex.gqToC_normSq

/--
info: 'ObeliskV6.Analysis.TunnellingComplex.mcToC_mul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.TunnellingComplex.mcToC_mul

/--
info: ObeliskV6.Analysis.TunnellingComplex.mcToC_mul (A B : ObeliskV6.Forms.Hermitian.MC) :
  ObeliskV6.Analysis.TunnellingComplex.mcToC (ObeliskV6.Forms.HarmonicQuadruple.M2.mul A B) =
    ObeliskV6.Analysis.TunnellingComplex.mcToC A * ObeliskV6.Analysis.TunnellingComplex.mcToC B
-/
#guard_msgs in
#check ObeliskV6.Analysis.TunnellingComplex.mcToC_mul

/--
info: 'ObeliskV6.Analysis.TunnellingComplex.mcToC_dagger' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.TunnellingComplex.mcToC_dagger

/--
info: ObeliskV6.Analysis.TunnellingComplex.mcToC_dagger (A : ObeliskV6.Forms.Hermitian.MC) :
  ObeliskV6.Analysis.TunnellingComplex.mcToC (ObeliskV6.Bridges.LorentzCone.dagger A) =
    (ObeliskV6.Analysis.TunnellingComplex.mcToC A).conjTranspose
-/
#guard_msgs in
#check ObeliskV6.Analysis.TunnellingComplex.mcToC_dagger

/--
info: 'ObeliskV6.Analysis.TunnellingComplex.mcToC_det' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.TunnellingComplex.mcToC_det

/--
info: ObeliskV6.Analysis.TunnellingComplex.mcToC_det (A : ObeliskV6.Forms.Hermitian.MC) :
  (ObeliskV6.Analysis.TunnellingComplex.mcToC A).det =
    ObeliskV6.Analysis.TunnellingComplex.gqToC (ObeliskV6.Forms.Hermitian.detM A)
-/
#guard_msgs in
#check ObeliskV6.Analysis.TunnellingComplex.mcToC_det

/--
info: 'ObeliskV6.Analysis.TunnellingComplex.mcToC_trace' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.TunnellingComplex.mcToC_trace

/--
info: ObeliskV6.Analysis.TunnellingComplex.mcToC_trace (A : ObeliskV6.Forms.Hermitian.MC) :
  (ObeliskV6.Analysis.TunnellingComplex.mcToC A).trace =
    ObeliskV6.Analysis.TunnellingComplex.gqToC (ObeliskV6.Bridges.LosslessHolonomy.trM A)
-/
#guard_msgs in
#check ObeliskV6.Analysis.TunnellingComplex.mcToC_trace

/--
info: 'ObeliskV6.Analysis.TunnellingComplex.mcToC_lorentz' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.TunnellingComplex.mcToC_lorentz

/--
info: ObeliskV6.Analysis.TunnellingComplex.mcToC_lorentz (g Q : ObeliskV6.Forms.Hermitian.MC) :
  ObeliskV6.Analysis.TunnellingComplex.mcToC (ObeliskV6.Bridges.LorentzCone.lorentz g Q) =
    ObeliskV6.Analysis.TunnellingComplex.mcToC g * ObeliskV6.Analysis.TunnellingComplex.mcToC Q *
      (ObeliskV6.Analysis.TunnellingComplex.mcToC g).conjTranspose
-/
#guard_msgs in
#check ObeliskV6.Analysis.TunnellingComplex.mcToC_lorentz

/--
info: 'ObeliskV6.Analysis.TunnellingComplex.mcToC_Zc' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.TunnellingComplex.mcToC_Zc

/--
info: ObeliskV6.Analysis.TunnellingComplex.mcToC_Zc :
  ObeliskV6.Analysis.TunnellingComplex.mcToC ObeliskV6.Forms.Hermitian.Zc = ObeliskV6.Analysis.TunnellingComplex.J
-/
#guard_msgs in
#check ObeliskV6.Analysis.TunnellingComplex.mcToC_Zc

/--
info: 'ObeliskV6.Analysis.TunnellingComplex.selfDual_transport_det' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.TunnellingComplex.selfDual_transport_det

/--
info: ObeliskV6.Analysis.TunnellingComplex.selfDual_transport_det (x s y : ObeliskV6.Bridges.SelfDualHolonomy.P)
  (hx : Obelisk.ExteriorField.bracket x s ≠ 0) (hy : Obelisk.ExteriorField.bracket y s ≠ 0) :
  (ObeliskV6.Analysis.TunnellingComplex.mcToC
        (ObeliskV6.Bridges.SelfDualHolonomy.mat (ObeliskV6.Bridges.PortTransport.transport x s y))).det =
    1
-/
#guard_msgs in
#check ObeliskV6.Analysis.TunnellingComplex.selfDual_transport_det

/--
info: 'ObeliskV6.Analysis.TunnellingComplex.selfDual_keeps_Zc_lossless' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.TunnellingComplex.selfDual_keeps_Zc_lossless

/--
info: ObeliskV6.Analysis.TunnellingComplex.selfDual_keeps_Zc_lossless (W : ObeliskV6.Forms.Hermitian.MC)
  (hdet : ObeliskV6.Forms.Hermitian.detM W = 1)
  (hkeep : ObeliskV6.Bridges.LosslessHolonomy.Keeps W ObeliskV6.Forms.Hermitian.Zc) :
  (ObeliskV6.Analysis.TunnellingComplex.mcToC W).det = 1 ∧
    (ObeliskV6.Analysis.TunnellingComplex.mcToC W).conjTranspose * ObeliskV6.Analysis.TunnellingComplex.J *
          ObeliskV6.Analysis.TunnellingComplex.mcToC W =
        ObeliskV6.Analysis.TunnellingComplex.J ∧
      (starRingEnd ℂ : ℂ → ℂ) (ObeliskV6.Analysis.TunnellingComplex.mcToC W).trace =
        (ObeliskV6.Analysis.TunnellingComplex.mcToC W).trace
-/
#guard_msgs in
#check ObeliskV6.Analysis.TunnellingComplex.selfDual_keeps_Zc_lossless
