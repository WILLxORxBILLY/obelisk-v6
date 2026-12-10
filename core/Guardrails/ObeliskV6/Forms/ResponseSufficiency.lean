import ObeliskV6.Forms.ResponseSufficiency

/-! # Guard entries for `ObeliskV6.Forms.ResponseSufficiency`. See `Guardrails.lean` for the rules. -/

set_option pp.funBinderTypes true
set_option pp.coercions.types true

/-! ## ObeliskV6.Forms.ResponseSufficiency — `core/ObeliskV6/Forms/ResponseSufficiency.lean` -/

/--
info: 'ObeliskV6.Forms.ResponseSufficiency.ext_right' does not depend on any axioms
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.ResponseSufficiency.ext_right

/--
info: ObeliskV6.Forms.ResponseSufficiency.ext_right {R : Type} [Lean.Grind.Ring R] {a b : R} (h : a = b) (x : R) :
  a * x = b * x
-/
#guard_msgs in
#check ObeliskV6.Forms.ResponseSufficiency.ext_right

/--
info: 'ObeliskV6.Forms.ResponseSufficiency.ext_left' does not depend on any axioms
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.ResponseSufficiency.ext_left

/--
info: ObeliskV6.Forms.ResponseSufficiency.ext_left {R : Type} [Lean.Grind.Ring R] {a b : R} (h : a = b) (x : R) :
  x * a = x * b
-/
#guard_msgs in
#check ObeliskV6.Forms.ResponseSufficiency.ext_left

/--
info: 'ObeliskV6.Forms.ResponseSufficiency.off_block' does not depend on any axioms
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.ResponseSufficiency.off_block

/--
info: ObeliskV6.Forms.ResponseSufficiency.off_block {R : Type} [Lean.Grind.Ring R] (P Q V kp kq : R) (h : P + Q = 1)
  (hPQ : P * Q = 0) (hV : V * V = 1) (hkq : ∀ (x : R), kq * x = x * kq) (sP : P * V * P = kp * P)
  (sQ : Q * V * Q = kq * Q) : (kp + kq) * (P * V * Q) = 0
-/
#guard_msgs in
#check ObeliskV6.Forms.ResponseSufficiency.off_block

/--
info: 'ObeliskV6.Forms.ResponseSufficiency.rowP' does not depend on any axioms
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.ResponseSufficiency.rowP

/--
info: ObeliskV6.Forms.ResponseSufficiency.rowP {R : Type} [Lean.Grind.Ring R] (P Q V : R) (h : P + Q = 1) :
  P * V = P * V * P + P * V * Q
-/
#guard_msgs in
#check ObeliskV6.Forms.ResponseSufficiency.rowP

/--
info: 'ObeliskV6.Forms.ResponseSufficiency.rowQ' does not depend on any axioms
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.ResponseSufficiency.rowQ

/--
info: ObeliskV6.Forms.ResponseSufficiency.rowQ {R : Type} [Lean.Grind.Ring R] (P Q V : R) (h : P + Q = 1) :
  Q * V = Q * V * P + Q * V * Q
-/
#guard_msgs in
#check ObeliskV6.Forms.ResponseSufficiency.rowQ

/--
info: 'ObeliskV6.Forms.ResponseSufficiency.colP' does not depend on any axioms
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.ResponseSufficiency.colP

/--
info: ObeliskV6.Forms.ResponseSufficiency.colP {R : Type} [Lean.Grind.Ring R] (P Q V : R) (h : P + Q = 1) :
  V * P = P * V * P + Q * V * P
-/
#guard_msgs in
#check ObeliskV6.Forms.ResponseSufficiency.colP

/--
info: 'ObeliskV6.Forms.ResponseSufficiency.colQ' does not depend on any axioms
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.ResponseSufficiency.colQ

/--
info: ObeliskV6.Forms.ResponseSufficiency.colQ {R : Type} [Lean.Grind.Ring R] (P Q V : R) (h : P + Q = 1) :
  V * Q = P * V * Q + Q * V * Q
-/
#guard_msgs in
#check ObeliskV6.Forms.ResponseSufficiency.colQ

/--
info: 'ObeliskV6.Forms.ResponseSufficiency.anticomm_blocks' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.ResponseSufficiency.anticomm_blocks

/--
info: ObeliskV6.Forms.ResponseSufficiency.anticomm_blocks {R : Type} [Lean.Grind.Ring R] (P Q V : R) (h : P + Q = 1) :
  (P - Q) * V + V * (P - Q) = P * V * P + P * V * P - (Q * V * Q + Q * V * Q)
-/
#guard_msgs in
#check ObeliskV6.Forms.ResponseSufficiency.anticomm_blocks

/--
info: 'ObeliskV6.Forms.ResponseSufficiency.sufficiency_forces' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.ResponseSufficiency.sufficiency_forces

/--
info: ObeliskV6.Forms.ResponseSufficiency.sufficiency_forces {R : Type} [Lean.Grind.Ring R] (P Q V kp kq : R) (h : P + Q = 1)
  (hPQ : P * Q = 0) (hV : V * V = 1) (hkq : ∀ (x : R), kq * x = x * kq) (sP : P * V * P = kp * P)
  (sQ : Q * V * Q = kq * Q) (nontriv : P * V * Q ≠ 0) (torsion : ∀ (x : R), (kp + kq) * x = 0 → kp + kq = 0 ∨ x = 0) :
  kq = -kp ∧ (P - Q) * V + V * (P - Q) = kp + kp
-/
#guard_msgs in
#check ObeliskV6.Forms.ResponseSufficiency.sufficiency_forces

/--
info: 'ObeliskV6.Forms.ResponseSufficiency.scalar_forces_sufficiency' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.ResponseSufficiency.scalar_forces_sufficiency

/--
info: ObeliskV6.Forms.ResponseSufficiency.scalar_forces_sufficiency {R : Type} [Lean.Grind.Ring R] (P Q V k : R)
  (h : P + Q = 1) (hPP : P * P = P) (hQQ : Q * Q = Q) (hPQ : P * Q = 0) (hQP : Q * P = 0)
  (hk : ∀ (x : R), k * x = x * k) (two : ∀ (x y : R), x + x = y + y → x = y) (hs : (P - Q) * V + V * (P - Q) = k + k) :
  P * V * P = k * P ∧ Q * V * Q = -(k * Q)
-/
#guard_msgs in
#check ObeliskV6.Forms.ResponseSufficiency.scalar_forces_sufficiency

/--
info: 'ObeliskV6.Forms.ResponseSufficiency.compressed_effects' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.ResponseSufficiency.compressed_effects

/--
info: ObeliskV6.Forms.ResponseSufficiency.compressed_effects {R : Type} [Lean.Grind.Ring R] (P Q V k : R) (hPP : P * P = P)
  (hQQ : Q * Q = Q) (sP : P * V * P = k * P) (sQ : Q * V * Q = -(k * Q)) :
  P * (1 + V) * P = (1 + k) * P ∧ Q * (1 + V) * Q = (1 - k) * Q
-/
#guard_msgs in
#check ObeliskV6.Forms.ResponseSufficiency.compressed_effects

/--
info: 'ObeliskV6.Forms.ResponseSufficiency.quadratic_law' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.ResponseSufficiency.quadratic_law

/--
info: ObeliskV6.Forms.ResponseSufficiency.quadratic_law {R : Type} [Lean.Grind.Ring R] (U V x z : R) (hU : U * U = 1)
  (hV : V * V = 1) (hx : ∀ (y : R), x * y = y * x) (hz : ∀ (y : R), z * y = y * z) :
  (x * U + z * V) * (x * U + z * V) = x * x + z * z + x * z * (U * V + V * U)
-/
#guard_msgs in
#check ObeliskV6.Forms.ResponseSufficiency.quadratic_law

/--
info: def ObeliskV6.Forms.ResponseSufficiency.gramQ : Rat → Rat → Rat → Rat → Rat → Rat → Rat :=
fun (a b c x y z : Rat) => x * x + y * y + z * z + 2 * a * x * y + 2 * b * y * z + 2 * c * x * z
-/
#guard_msgs in
#print ObeliskV6.Forms.ResponseSufficiency.gramQ

/--
info: def ObeliskV6.Forms.ResponseSufficiency.gramDet : Rat → Rat → Rat → Rat :=
fun (a b c : Rat) => 1 + 2 * a * b * c - a * a - b * b - c * c
-/
#guard_msgs in
#print ObeliskV6.Forms.ResponseSufficiency.gramDet

/--
info: 'ObeliskV6.Forms.ResponseSufficiency.gram_identity' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.ResponseSufficiency.gram_identity

/--
info: ObeliskV6.Forms.ResponseSufficiency.gram_identity (a b c : Rat) :
  ObeliskV6.Forms.ResponseSufficiency.gramQ a b c (a * b - c) (a * c - b) (1 - a * a) =
    (1 - a * a) * ObeliskV6.Forms.ResponseSufficiency.gramDet a b c
-/
#guard_msgs in
#check ObeliskV6.Forms.ResponseSufficiency.gram_identity

/--
info: 'ObeliskV6.Forms.ResponseSufficiency.three_port_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.ResponseSufficiency.three_port_bound

/--
info: ObeliskV6.Forms.ResponseSufficiency.three_port_bound (a b c : Rat)
  (hpos : ∀ (x y z : Rat), 0 ≤ ObeliskV6.Forms.ResponseSufficiency.gramQ a b c x y z) (ha : a * a < 1) :
  0 ≤ ObeliskV6.Forms.ResponseSufficiency.gramDet a b c
-/
#guard_msgs in
#check ObeliskV6.Forms.ResponseSufficiency.three_port_bound

/--
info: 'ObeliskV6.Forms.ResponseSufficiency.three_kernels_witness' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.ResponseSufficiency.three_kernels_witness

/--
info: ObeliskV6.Forms.ResponseSufficiency.three_kernels_witness :
  -9 / 10 * (-9 / 10) < 1 ∧
    ObeliskV6.Forms.ResponseSufficiency.gramDet (-9 / 10) (-9 / 10) (-9 / 10) < 0 ∧
      ObeliskV6.Forms.ResponseSufficiency.gramQ (-9 / 10) (-9 / 10) (-9 / 10) 1 1 1 < 0
-/
#guard_msgs in
#check ObeliskV6.Forms.ResponseSufficiency.three_kernels_witness

/--
info: structure ObeliskV6.Forms.ResponseSufficiency.Scalars (R : Type) [Lean.Grind.Ring R] : Type
number of parameters: 2
fields:
  ObeliskV6.Forms.ResponseSufficiency.Scalars.sc : Rat → R
  ObeliskV6.Forms.ResponseSufficiency.Scalars.add : ∀ (p q : Rat), self.sc (p + q) = self.sc p + self.sc q
  ObeliskV6.Forms.ResponseSufficiency.Scalars.neg : ∀ (p : Rat), self.sc (-p) = -self.sc p
  ObeliskV6.Forms.ResponseSufficiency.Scalars.mul : ∀ (p q : Rat), self.sc (p * q) = self.sc p * self.sc q
  ObeliskV6.Forms.ResponseSufficiency.Scalars.central : ∀ (p : Rat) (x : R), self.sc p * x = x * self.sc p
constructor:
  ObeliskV6.Forms.ResponseSufficiency.Scalars.mk {R : Type} [Lean.Grind.Ring R] (sc : Rat → R)
    (add : ∀ (p q : Rat), sc (p + q) = sc p + sc q) (neg : ∀ (p : Rat), sc (-p) = -sc p)
    (mul : ∀ (p q : Rat), sc (p * q) = sc p * sc q) (central : ∀ (p : Rat) (x : R), sc p * x = x * sc p) :
    ObeliskV6.Forms.ResponseSufficiency.Scalars R
-/
#guard_msgs in
#print ObeliskV6.Forms.ResponseSufficiency.Scalars

/--
info: 'ObeliskV6.Forms.ResponseSufficiency.Scalars.sub' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.ResponseSufficiency.Scalars.sub

/--
info: ObeliskV6.Forms.ResponseSufficiency.Scalars.sub {R : Type} [Lean.Grind.Ring R]
  (S : ObeliskV6.Forms.ResponseSufficiency.Scalars R) (p q : Rat) : S.sc (p - q) = S.sc p - S.sc q
-/
#guard_msgs in
#check ObeliskV6.Forms.ResponseSufficiency.Scalars.sub

/--
info: 'ObeliskV6.Forms.ResponseSufficiency.certificate' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.ResponseSufficiency.certificate

/--
info: ObeliskV6.Forms.ResponseSufficiency.certificate {R : Type} [Lean.Grind.Ring R]
  (S : ObeliskV6.Forms.ResponseSufficiency.Scalars R) (A B : R) (a1 b1 a2 b2 ap bp am bm : Rat)
  (hA : A * A = S.sc a1 * A + S.sc b1) (hB : B * B = S.sc a2 * B + S.sc b2)
  (hp : (A + B) * (A + B) = S.sc ap * (A + B) + S.sc bp) (hm : (A - B) * (A - B) = S.sc am * (A - B) + S.sc bm)
  (indep : ∀ (p q r : Rat), S.sc p + S.sc q * A + S.sc r * B = 0 → p = 0 ∧ q = 0 ∧ r = 0) :
  ap = a1 + a2 ∧ am = a1 - a2 ∧ A * B + B * A = S.sc a2 * A + S.sc a1 * B + S.sc (bp - b1 - b2)
-/
#guard_msgs in
#check ObeliskV6.Forms.ResponseSufficiency.certificate

/--
info: 'ObeliskV6.Forms.ResponseSufficiency.centred_anticomm' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.ResponseSufficiency.centred_anticomm

/--
info: ObeliskV6.Forms.ResponseSufficiency.centred_anticomm {R : Type} [Lean.Grind.Ring R]
  (S : ObeliskV6.Forms.ResponseSufficiency.Scalars R) (A B : R) (a1 a2 c : Rat)
  (h : A * B + B * A = S.sc a2 * A + S.sc a1 * B + S.sc c) :
  (A - S.sc (a1 / 2)) * (B - S.sc (a2 / 2)) + (B - S.sc (a2 / 2)) * (A - S.sc (a1 / 2)) = S.sc (c + a1 * a2 / 2)
-/
#guard_msgs in
#check ObeliskV6.Forms.ResponseSufficiency.centred_anticomm

/--
info: 'ObeliskV6.Forms.ResponseSufficiency.differences_needed' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.ResponseSufficiency.differences_needed

/--
info: ObeliskV6.Forms.ResponseSufficiency.differences_needed : ¬∃ (p : Rat), ∃ (q : Rat), 1 = p + q ∧ 1 = p - q ∧ 0 = p
-/
#guard_msgs in
#check ObeliskV6.Forms.ResponseSufficiency.differences_needed

/--
info: def ObeliskV6.Forms.ResponseSufficiency.nsq : Rat → Rat → Rat → Rat → Rat :=
fun (m M x y : Rat) => x * x + y * y + 2 * x * y * if 0 ≤ x * y then M else m
-/
#guard_msgs in
#print ObeliskV6.Forms.ResponseSufficiency.nsq

/--
info: 'ObeliskV6.Forms.ResponseSufficiency.nsq_closed' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.ResponseSufficiency.nsq_closed

/--
info: ObeliskV6.Forms.ResponseSufficiency.nsq_closed (m M x y : Rat) :
  ObeliskV6.Forms.ResponseSufficiency.nsq m M x y =
    x * x + y * y + 2 * ((m + M) / 2) * x * y + 2 * ((M - m) / 2) * if 0 ≤ x * y then x * y else -(x * y)
-/
#guard_msgs in
#check ObeliskV6.Forms.ResponseSufficiency.nsq_closed

/--
info: 'ObeliskV6.Forms.ResponseSufficiency.parallelogram_defect' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.ResponseSufficiency.parallelogram_defect

/--
info: ObeliskV6.Forms.ResponseSufficiency.parallelogram_defect (m M : Rat) :
  ObeliskV6.Forms.ResponseSufficiency.nsq m M 1 1 + ObeliskV6.Forms.ResponseSufficiency.nsq m M 1 (-1) - 4 =
    4 * ((M - m) / 2)
-/
#guard_msgs in
#check ObeliskV6.Forms.ResponseSufficiency.parallelogram_defect

/--
info: 'ObeliskV6.Forms.ResponseSufficiency.defect_zero_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.ResponseSufficiency.defect_zero_iff

/--
info: ObeliskV6.Forms.ResponseSufficiency.defect_zero_iff (m M : Rat) :
  ObeliskV6.Forms.ResponseSufficiency.nsq m M 1 1 + ObeliskV6.Forms.ResponseSufficiency.nsq m M 1 (-1) - 4 = 0 ↔ m = M
-/
#guard_msgs in
#check ObeliskV6.Forms.ResponseSufficiency.defect_zero_iff
