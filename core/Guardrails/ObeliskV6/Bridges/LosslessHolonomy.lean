import ObeliskV6.Bridges.LosslessHolonomy

/-! # Guard entries for `ObeliskV6.Bridges.LosslessHolonomy`. See `Guardrails.lean` for the rules. -/

set_option pp.funBinderTypes true
set_option pp.coercions.types true

/-! ## ObeliskV6.Bridges.LosslessHolonomy — `core/ObeliskV6/Bridges/LosslessHolonomy.lean` -/

/--
info: def ObeliskV6.Bridges.LosslessHolonomy.Keeps : ObeliskV6.Forms.Hermitian.MC → ObeliskV6.Forms.Hermitian.MC → Prop :=
fun (W K : ObeliskV6.Forms.Hermitian.MC) =>
  ObeliskV6.Forms.HarmonicQuadruple.M2.mul (ObeliskV6.Bridges.LorentzCone.dagger W)
      (ObeliskV6.Forms.HarmonicQuadruple.M2.mul K W) =
    K
-/
#guard_msgs in
#print ObeliskV6.Bridges.LosslessHolonomy.Keeps

/--
info: def ObeliskV6.Bridges.LosslessHolonomy.trM : ObeliskV6.Forms.Hermitian.MC → ObeliskV6.Forms.Gauss.GQ :=
fun (M : ObeliskV6.Forms.Hermitian.MC) => M.a + M.d
-/
#guard_msgs in
#print ObeliskV6.Bridges.LosslessHolonomy.trM

/--
info: def ObeliskV6.Bridges.LosslessHolonomy.adjM : ObeliskV6.Forms.Hermitian.MC → ObeliskV6.Forms.Hermitian.MC :=
fun (M : ObeliskV6.Forms.Hermitian.MC) => { a := M.d, b := -M.b, c := -M.c, d := M.a }
-/
#guard_msgs in
#print ObeliskV6.Bridges.LosslessHolonomy.adjM

/--
info: 'ObeliskV6.Bridges.LosslessHolonomy.conj_sub' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.LosslessHolonomy.conj_sub

/--
info: ObeliskV6.Bridges.LosslessHolonomy.conj_sub (a b : ObeliskV6.Forms.Gauss.GQ) : (a - b).conj = a.conj - b.conj
-/
#guard_msgs in
#check ObeliskV6.Bridges.LosslessHolonomy.conj_sub

/--
info: 'ObeliskV6.Bridges.LosslessHolonomy.conj_one' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.LosslessHolonomy.conj_one

/--
info: ObeliskV6.Bridges.LosslessHolonomy.conj_one : ObeliskV6.Forms.Gauss.GQ.conj 1 = 1
-/
#guard_msgs in
#check ObeliskV6.Bridges.LosslessHolonomy.conj_one

/--
info: 'ObeliskV6.Bridges.LosslessHolonomy.conj_zero' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.LosslessHolonomy.conj_zero

/--
info: ObeliskV6.Bridges.LosslessHolonomy.conj_zero : ObeliskV6.Forms.Gauss.GQ.conj 0 = 0
-/
#guard_msgs in
#check ObeliskV6.Bridges.LosslessHolonomy.conj_zero

/--
info: 'ObeliskV6.Bridges.LosslessHolonomy.Zc_exterior' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.LosslessHolonomy.Zc_exterior

/--
info: ObeliskV6.Bridges.LosslessHolonomy.Zc_exterior : ObeliskV6.Forms.Hermitian.detM ObeliskV6.Forms.Hermitian.Zc = -1
-/
#guard_msgs in
#check ObeliskV6.Bridges.LosslessHolonomy.Zc_exterior

/--
info: 'ObeliskV6.Bridges.LosslessHolonomy.lossless_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.LosslessHolonomy.lossless_iff

/--
info: ObeliskV6.Bridges.LosslessHolonomy.lossless_iff (W : ObeliskV6.Forms.Hermitian.MC)
  (hdet : ObeliskV6.Forms.Hermitian.detM W = 1) :
  ObeliskV6.Bridges.LosslessHolonomy.Keeps W ObeliskV6.Forms.Hermitian.Zc ↔
    W.d = W.a.conj ∧ W.b = W.c.conj ∧ W.a.conj * W.a - W.c.conj * W.c = 1
-/
#guard_msgs in
#check ObeliskV6.Bridges.LosslessHolonomy.lossless_iff

/--
info: 'ObeliskV6.Bridges.LosslessHolonomy.transmission' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.LosslessHolonomy.transmission

/--
info: ObeliskV6.Bridges.LosslessHolonomy.transmission {a c t r : ObeliskV6.Forms.Gauss.GQ} (h11 : a.conj * a - c.conj * c = 1)
  (ht : 1 = a * t) (hr : r = c * t) : t.conj * t * (a.conj * a) = 1 ∧ r.conj * r + t.conj * t = 1
-/
#guard_msgs in
#check ObeliskV6.Bridges.LosslessHolonomy.transmission

/--
info: 'ObeliskV6.Bridges.LosslessHolonomy.inv_trans_cosh' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.LosslessHolonomy.inv_trans_cosh

/--
info: ObeliskV6.Bridges.LosslessHolonomy.inv_trans_cosh (a c : ObeliskV6.Forms.Gauss.GQ) (h11 : a.conj * a - c.conj * c = 1) :
  4 * (a.conj * a) =
    2 +
      ObeliskV6.Bridges.LosslessHolonomy.trM
        (ObeliskV6.Bridges.LorentzCone.lorentz { a := a, b := c.conj, c := c, d := a.conj }
          ObeliskV6.Bridges.ConeField.idM)
-/
#guard_msgs in
#check ObeliskV6.Bridges.LosslessHolonomy.inv_trans_cosh

/--
info: 'ObeliskV6.Bridges.LosslessHolonomy.resonance_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.LosslessHolonomy.resonance_iff

/--
info: ObeliskV6.Bridges.LosslessHolonomy.resonance_iff (a c : ObeliskV6.Forms.Gauss.GQ) (h11 : a.conj * a - c.conj * c = 1) :
  c = 0 ↔
    ObeliskV6.Bridges.LorentzCone.lorentz { a := a, b := c.conj, c := c, d := a.conj } ObeliskV6.Bridges.ConeField.idM =
      ObeliskV6.Bridges.ConeField.idM
-/
#guard_msgs in
#check ObeliskV6.Bridges.LosslessHolonomy.resonance_iff

/--
info: 'ObeliskV6.Bridges.LosslessHolonomy.mul_adj' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.LosslessHolonomy.mul_adj

/--
info: ObeliskV6.Bridges.LosslessHolonomy.mul_adj (W : ObeliskV6.Forms.Hermitian.MC)
  (hdet : ObeliskV6.Forms.Hermitian.detM W = 1) :
  ObeliskV6.Forms.HarmonicQuadruple.M2.mul W (ObeliskV6.Bridges.LosslessHolonomy.adjM W) =
    ObeliskV6.Bridges.ConeField.idM
-/
#guard_msgs in
#check ObeliskV6.Bridges.LosslessHolonomy.mul_adj

/--
info: 'ObeliskV6.Bridges.LosslessHolonomy.mul_id' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.LosslessHolonomy.mul_id

/--
info: ObeliskV6.Bridges.LosslessHolonomy.mul_id (A : ObeliskV6.Forms.Hermitian.MC) :
  ObeliskV6.Forms.HarmonicQuadruple.M2.mul A ObeliskV6.Bridges.ConeField.idM = A
-/
#guard_msgs in
#check ObeliskV6.Bridges.LosslessHolonomy.mul_id

/--
info: 'ObeliskV6.Bridges.LosslessHolonomy.trace_real' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.LosslessHolonomy.trace_real

/--
info: ObeliskV6.Bridges.LosslessHolonomy.trace_real (W K : ObeliskV6.Forms.Hermitian.MC)
  (hdet : ObeliskV6.Forms.Hermitian.detM W = 1)
  (hkeep :
    ObeliskV6.Forms.HarmonicQuadruple.M2.mul (ObeliskV6.Bridges.LorentzCone.dagger W)
        (ObeliskV6.Forms.HarmonicQuadruple.M2.mul K W) =
      K) :
  (ObeliskV6.Bridges.LosslessHolonomy.trM W).conj * ObeliskV6.Forms.Hermitian.detM K =
    ObeliskV6.Bridges.LosslessHolonomy.trM W * ObeliskV6.Forms.Hermitian.detM K
-/
#guard_msgs in
#check ObeliskV6.Bridges.LosslessHolonomy.trace_real

/--
info: 'ObeliskV6.Bridges.LosslessHolonomy.real_add_inv_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.LosslessHolonomy.real_add_inv_iff

/--
info: ObeliskV6.Bridges.LosslessHolonomy.real_add_inv_iff (x : ObeliskV6.Forms.Gauss.GQ) (hx : x ≠ 0) :
  (x + x⁻¹).conj = x + x⁻¹ ↔ x.im = 0 ∨ x.normSq = 1
-/
#guard_msgs in
#check ObeliskV6.Bridges.LosslessHolonomy.real_add_inv_iff

/--
info: 'ObeliskV6.Bridges.LosslessHolonomy.square_unit' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.LosslessHolonomy.square_unit

/--
info: ObeliskV6.Bridges.LosslessHolonomy.square_unit (x : ObeliskV6.Forms.Gauss.GQ) (h : x.normSq = 1) :
  x + x⁻¹ = { re := 2 * x.re, im := 0 } ∧ x.re * x.re ≤ 1
-/
#guard_msgs in
#check ObeliskV6.Bridges.LosslessHolonomy.square_unit

/--
info: 'ObeliskV6.Bridges.LosslessHolonomy.trM_mat' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.LosslessHolonomy.trM_mat

/--
info: ObeliskV6.Bridges.LosslessHolonomy.trM_mat
  (f : ObeliskV6.Bridges.SelfDualHolonomy.P → ObeliskV6.Bridges.SelfDualHolonomy.P) :
  ObeliskV6.Bridges.LosslessHolonomy.trM (ObeliskV6.Bridges.SelfDualHolonomy.mat f) =
    ObeliskV6.Bridges.PortTransport.trace2 f
-/
#guard_msgs in
#check ObeliskV6.Bridges.LosslessHolonomy.trM_mat

/--
info: 'ObeliskV6.Bridges.LosslessHolonomy.square_lossless_real' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.LosslessHolonomy.square_lossless_real

/--
info: ObeliskV6.Bridges.LosslessHolonomy.square_lossless_real (a b c d : ObeliskV6.Bridges.SelfDualHolonomy.P)
  (hab : Obelisk.ExteriorField.bracket a b ≠ 0) (hbc : Obelisk.ExteriorField.bracket b c ≠ 0)
  (hcd : Obelisk.ExteriorField.bracket c d ≠ 0) (hda : Obelisk.ExteriorField.bracket d a ≠ 0)
  (K : ObeliskV6.Forms.Hermitian.MC) (hK : ObeliskV6.Forms.Hermitian.detM K ≠ 0)
  (hdet :
    ObeliskV6.Forms.Hermitian.detM
        (ObeliskV6.Bridges.SelfDualHolonomy.mat (ObeliskV6.Bridges.PortTransport.squareHol a b c d)) =
      1)
  (hkeep :
    ObeliskV6.Forms.HarmonicQuadruple.M2.mul
        (ObeliskV6.Bridges.LorentzCone.dagger
          (ObeliskV6.Bridges.SelfDualHolonomy.mat (ObeliskV6.Bridges.PortTransport.squareHol a b c d)))
        (ObeliskV6.Forms.HarmonicQuadruple.M2.mul K
          (ObeliskV6.Bridges.SelfDualHolonomy.mat (ObeliskV6.Bridges.PortTransport.squareHol a b c d))) =
      K) :
  have x :=
    Obelisk.ExteriorField.bracket a b * Obelisk.ExteriorField.bracket c d /
      (Obelisk.ExteriorField.bracket a d * Obelisk.ExteriorField.bracket b c);
  x.im = 0 ∨ x.normSq = 1
-/
#guard_msgs in
#check ObeliskV6.Bridges.LosslessHolonomy.square_lossless_real
