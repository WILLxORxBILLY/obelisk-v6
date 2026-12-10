import ObeliskV6.Forms.BinaryForm

/-! # Guard entries for `ObeliskV6.Forms.BinaryForm`. See `Guardrails.lean` for the rules. -/

set_option pp.funBinderTypes true
set_option pp.coercions.types true

/-! ## ObeliskV6.Forms.BinaryForm — `ObeliskV6/Forms/BinaryForm.lean` -/

/--
info: structure ObeliskV6.Forms.BinaryForm.Form : Type
number of parameters: 0
fields:
  ObeliskV6.Forms.BinaryForm.Form.t : Rat
  ObeliskV6.Forms.BinaryForm.Form.x : Rat
  ObeliskV6.Forms.BinaryForm.Form.z : Rat
constructor:
  ObeliskV6.Forms.BinaryForm.Form.mk (t x z : Rat) : ObeliskV6.Forms.BinaryForm.Form
-/
#guard_msgs in
#print ObeliskV6.Forms.BinaryForm.Form

/--
info: def ObeliskV6.Forms.BinaryForm.Form.matrix : ObeliskV6.Forms.BinaryForm.Form →
  ObeliskV6.Forms.HarmonicQuadruple.M2 Rat :=
fun (Q : ObeliskV6.Forms.BinaryForm.Form) => { a := Q.t + Q.z, b := Q.x, c := Q.x, d := Q.t - Q.z }
-/
#guard_msgs in
#print ObeliskV6.Forms.BinaryForm.Form.matrix

/--
info: def ObeliskV6.Forms.BinaryForm.Form.val : ObeliskV6.Forms.BinaryForm.Form → Rat → Rat → Rat :=
fun (Q : ObeliskV6.Forms.BinaryForm.Form) (u v : Rat) =>
  (Q.t + Q.z) * (u * u) + 2 * Q.x * (u * v) + (Q.t - Q.z) * (v * v)
-/
#guard_msgs in
#print ObeliskV6.Forms.BinaryForm.Form.val

/--
info: def ObeliskV6.Forms.BinaryForm.Form.det : ObeliskV6.Forms.BinaryForm.Form → Rat :=
fun (Q : ObeliskV6.Forms.BinaryForm.Form) => Q.t * Q.t - Q.x * Q.x - Q.z * Q.z
-/
#guard_msgs in
#print ObeliskV6.Forms.BinaryForm.Form.det

/--
info: def ObeliskV6.Forms.BinaryForm.Form.PSD : ObeliskV6.Forms.BinaryForm.Form → Prop :=
fun (Q : ObeliskV6.Forms.BinaryForm.Form) => ∀ (u v : Rat), 0 ≤ Q.val u v
-/
#guard_msgs in
#print ObeliskV6.Forms.BinaryForm.Form.PSD

/--
info: def ObeliskV6.Forms.BinaryForm.Form.PosDef : ObeliskV6.Forms.BinaryForm.Form → Prop :=
fun (Q : ObeliskV6.Forms.BinaryForm.Form) => ∀ (u v : Rat), u ≠ 0 ∨ v ≠ 0 → 0 < Q.val u v
-/
#guard_msgs in
#print ObeliskV6.Forms.BinaryForm.Form.PosDef

/--
info: def ObeliskV6.Forms.BinaryForm.Form.Indefinite : ObeliskV6.Forms.BinaryForm.Form → Prop :=
fun (Q : ObeliskV6.Forms.BinaryForm.Form) =>
  (∃ (u : Rat), ∃ (v : Rat), 0 < Q.val u v) ∧ ∃ (u : Rat), ∃ (v : Rat), Q.val u v < 0
-/
#guard_msgs in
#print ObeliskV6.Forms.BinaryForm.Form.Indefinite

/--
info: def ObeliskV6.Forms.BinaryForm.Form.IsZero : ObeliskV6.Forms.BinaryForm.Form → Prop :=
fun (Q : ObeliskV6.Forms.BinaryForm.Form) => Q.t = 0 ∧ Q.x = 0 ∧ Q.z = 0
-/
#guard_msgs in
#print ObeliskV6.Forms.BinaryForm.Form.IsZero

/--
info: def ObeliskV6.Forms.BinaryForm.Form.pair : ObeliskV6.Forms.BinaryForm.Form → ObeliskV6.Forms.BinaryForm.Form → Rat :=
fun (Q Q' : ObeliskV6.Forms.BinaryForm.Form) => Q.t * Q'.t + Q.x * Q'.x + Q.z * Q'.z
-/
#guard_msgs in
#print ObeliskV6.Forms.BinaryForm.Form.pair

/--
info: 'ObeliskV6.Forms.BinaryForm.mdc' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.BinaryForm.mdc

/--
info: ObeliskV6.Forms.BinaryForm.mdc (a b : Rat) (h : a ≠ 0) : a * (b / a) = b
-/
#guard_msgs in
#check ObeliskV6.Forms.BinaryForm.mdc

/--
info: 'ObeliskV6.Forms.BinaryForm.mlc' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.BinaryForm.mlc

/--
info: ObeliskV6.Forms.BinaryForm.mlc (a b c : Rat) (h : a ≠ 0) (e : a * b = a * c) : b = c
-/
#guard_msgs in
#check ObeliskV6.Forms.BinaryForm.mlc

/--
info: 'ObeliskV6.Forms.BinaryForm.ddi' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.BinaryForm.ddi

/--
info: ObeliskV6.Forms.BinaryForm.ddi (a b c d : Rat) (hb : b ≠ 0) (hd : d ≠ 0) : a / b = c / d ↔ a * d = c * b
-/
#guard_msgs in
#check ObeliskV6.Forms.BinaryForm.ddi

/--
info: 'ObeliskV6.Forms.BinaryForm.sq_nn' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.BinaryForm.sq_nn

/--
info: ObeliskV6.Forms.BinaryForm.sq_nn (a : Rat) : 0 ≤ a * a
-/
#guard_msgs in
#check ObeliskV6.Forms.BinaryForm.sq_nn

/--
info: 'ObeliskV6.Forms.BinaryForm.sq_pos' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.BinaryForm.sq_pos

/--
info: ObeliskV6.Forms.BinaryForm.sq_pos (a : Rat) (h : a ≠ 0) : 0 < a * a
-/
#guard_msgs in
#check ObeliskV6.Forms.BinaryForm.sq_pos

/--
info: 'ObeliskV6.Forms.BinaryForm.mul_pos'' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.BinaryForm.mul_pos'

/--
info: ObeliskV6.Forms.BinaryForm.mul_pos' (a b : Rat) (ha : 0 < a) (hb : 0 < b) : 0 < a * b
-/
#guard_msgs in
#check ObeliskV6.Forms.BinaryForm.mul_pos'

/--
info: 'ObeliskV6.Forms.BinaryForm.mul_nn_of_nonpos' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.BinaryForm.mul_nn_of_nonpos

/--
info: ObeliskV6.Forms.BinaryForm.mul_nn_of_nonpos (a b : Rat) (ha : a ≤ 0) (hb : b ≤ 0) : 0 ≤ a * b
-/
#guard_msgs in
#check ObeliskV6.Forms.BinaryForm.mul_nn_of_nonpos

/--
info: 'ObeliskV6.Forms.BinaryForm.complete_left' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.BinaryForm.complete_left

/--
info: ObeliskV6.Forms.BinaryForm.complete_left (Q : ObeliskV6.Forms.BinaryForm.Form) (u v : Rat) :
  (Q.t + Q.z) * Q.val u v = ((Q.t + Q.z) * u + Q.x * v) * ((Q.t + Q.z) * u + Q.x * v) + Q.det * (v * v)
-/
#guard_msgs in
#check ObeliskV6.Forms.BinaryForm.complete_left

/--
info: 'ObeliskV6.Forms.BinaryForm.complete_right' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.BinaryForm.complete_right

/--
info: ObeliskV6.Forms.BinaryForm.complete_right (Q : ObeliskV6.Forms.BinaryForm.Form) (u v : Rat) :
  (Q.t - Q.z) * Q.val u v = ((Q.t - Q.z) * v + Q.x * u) * ((Q.t - Q.z) * v + Q.x * u) + Q.det * (u * u)
-/
#guard_msgs in
#check ObeliskV6.Forms.BinaryForm.complete_right

/--
info: 'ObeliskV6.Forms.BinaryForm.det_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.BinaryForm.det_eq

/--
info: ObeliskV6.Forms.BinaryForm.det_eq (Q : ObeliskV6.Forms.BinaryForm.Form) :
  ObeliskV6.Forms.HarmonicQuadruple.det Q.matrix = Q.det
-/
#guard_msgs in
#check ObeliskV6.Forms.BinaryForm.det_eq

/--
info: def ObeliskV6.Forms.BinaryForm.remainder : Rat → Rat → Rat → ObeliskV6.Forms.BinaryForm.Form :=
fun (x z h : Rat) => { t := (1 - h) / 2, x := x / 2, z := z / 2 }
-/
#guard_msgs in
#print ObeliskV6.Forms.BinaryForm.remainder

/--
info: 'ObeliskV6.Forms.BinaryForm.remainder_matrix' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.BinaryForm.remainder_matrix

/--
info: ObeliskV6.Forms.BinaryForm.remainder_matrix (x z h : Rat) :
  (ObeliskV6.Forms.BinaryForm.remainder x z h).matrix =
    { a := (ObeliskV6.Forms.HarmonicQuadruple.rho x z).a - h / 2, b := (ObeliskV6.Forms.HarmonicQuadruple.rho x z).b,
      c := (ObeliskV6.Forms.HarmonicQuadruple.rho x z).c, d := (ObeliskV6.Forms.HarmonicQuadruple.rho x z).d - h / 2 }
-/
#guard_msgs in
#check ObeliskV6.Forms.BinaryForm.remainder_matrix

/--
info: 'ObeliskV6.Forms.BinaryForm.four_det_remainder' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.BinaryForm.four_det_remainder

/--
info: ObeliskV6.Forms.BinaryForm.four_det_remainder (x z h : Rat) :
  4 * (ObeliskV6.Forms.BinaryForm.remainder x z h).det = (1 - h) * (1 - h) - x * x - z * z
-/
#guard_msgs in
#check ObeliskV6.Forms.BinaryForm.four_det_remainder

/--
info: 'ObeliskV6.Forms.BinaryForm.val_one_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.BinaryForm.val_one_zero

/--
info: ObeliskV6.Forms.BinaryForm.val_one_zero (Q : ObeliskV6.Forms.BinaryForm.Form) : Q.val 1 0 = Q.t + Q.z
-/
#guard_msgs in
#check ObeliskV6.Forms.BinaryForm.val_one_zero

/--
info: 'ObeliskV6.Forms.BinaryForm.val_zero_one' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.BinaryForm.val_zero_one

/--
info: ObeliskV6.Forms.BinaryForm.val_zero_one (Q : ObeliskV6.Forms.BinaryForm.Form) : Q.val 0 1 = Q.t - Q.z
-/
#guard_msgs in
#check ObeliskV6.Forms.BinaryForm.val_zero_one

/--
info: 'ObeliskV6.Forms.BinaryForm.val_left' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.BinaryForm.val_left

/--
info: ObeliskV6.Forms.BinaryForm.val_left (Q : ObeliskV6.Forms.BinaryForm.Form) :
  Q.val Q.x (-(Q.t + Q.z)) = (Q.t + Q.z) * Q.det
-/
#guard_msgs in
#check ObeliskV6.Forms.BinaryForm.val_left

/--
info: 'ObeliskV6.Forms.BinaryForm.val_right' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.BinaryForm.val_right

/--
info: ObeliskV6.Forms.BinaryForm.val_right (Q : ObeliskV6.Forms.BinaryForm.Form) :
  Q.val (-(Q.t - Q.z)) Q.x = (Q.t - Q.z) * Q.det
-/
#guard_msgs in
#check ObeliskV6.Forms.BinaryForm.val_right

/--
info: 'ObeliskV6.Forms.BinaryForm.psd_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.BinaryForm.psd_iff

/--
info: ObeliskV6.Forms.BinaryForm.psd_iff (Q : ObeliskV6.Forms.BinaryForm.Form) : Q.PSD ↔ 0 ≤ Q.t ∧ 0 ≤ Q.det
-/
#guard_msgs in
#check ObeliskV6.Forms.BinaryForm.psd_iff

/--
info: 'ObeliskV6.Forms.BinaryForm.posDef_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.BinaryForm.posDef_iff

/--
info: ObeliskV6.Forms.BinaryForm.posDef_iff (Q : ObeliskV6.Forms.BinaryForm.Form) : Q.PosDef ↔ 0 < Q.t ∧ 0 < Q.det
-/
#guard_msgs in
#check ObeliskV6.Forms.BinaryForm.posDef_iff

/--
info: def ObeliskV6.Forms.BinaryForm.Form.neg : ObeliskV6.Forms.BinaryForm.Form → ObeliskV6.Forms.BinaryForm.Form :=
fun (Q : ObeliskV6.Forms.BinaryForm.Form) => { t := -Q.t, x := -Q.x, z := -Q.z }
-/
#guard_msgs in
#print ObeliskV6.Forms.BinaryForm.Form.neg

/--
info: 'ObeliskV6.Forms.BinaryForm.val_neg' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.BinaryForm.val_neg

/--
info: ObeliskV6.Forms.BinaryForm.val_neg (Q : ObeliskV6.Forms.BinaryForm.Form) (u v : Rat) : Q.neg.val u v = -Q.val u v
-/
#guard_msgs in
#check ObeliskV6.Forms.BinaryForm.val_neg

/--
info: 'ObeliskV6.Forms.BinaryForm.det_neg' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.BinaryForm.det_neg

/--
info: ObeliskV6.Forms.BinaryForm.det_neg (Q : ObeliskV6.Forms.BinaryForm.Form) : Q.neg.det = Q.det
-/
#guard_msgs in
#check ObeliskV6.Forms.BinaryForm.det_neg

/--
info: 'ObeliskV6.Forms.BinaryForm.indefinite_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.BinaryForm.indefinite_iff

/--
info: ObeliskV6.Forms.BinaryForm.indefinite_iff (Q : ObeliskV6.Forms.BinaryForm.Form) : Q.Indefinite ↔ Q.det < 0
-/
#guard_msgs in
#check ObeliskV6.Forms.BinaryForm.indefinite_iff

/--
info: 'ObeliskV6.Forms.BinaryForm.zero_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.BinaryForm.zero_iff

/--
info: ObeliskV6.Forms.BinaryForm.zero_iff (Q : ObeliskV6.Forms.BinaryForm.Form) : (∀ (u v : Rat), Q.val u v = 0) ↔ Q.IsZero
-/
#guard_msgs in
#check ObeliskV6.Forms.BinaryForm.zero_iff

/--
info: 'ObeliskV6.Forms.BinaryForm.posDef_no_root' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.BinaryForm.posDef_no_root

/--
info: ObeliskV6.Forms.BinaryForm.posDef_no_root (Q : ObeliskV6.Forms.BinaryForm.Form) (ht : 0 < Q.t) (hd : 0 < Q.det)
  (u v : Rat) (h : Q.val u v = 0) : u = 0 ∧ v = 0
-/
#guard_msgs in
#check ObeliskV6.Forms.BinaryForm.posDef_no_root

/--
info: def ObeliskV6.Forms.BinaryForm.square : Rat → Rat → Rat → ObeliskV6.Forms.BinaryForm.Form :=
fun (lam p q : Rat) => { t := lam * (p * p + q * q) / 2, x := lam * p * q, z := lam * (p * p - q * q) / 2 }
-/
#guard_msgs in
#print ObeliskV6.Forms.BinaryForm.square

/--
info: 'ObeliskV6.Forms.BinaryForm.square_val' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.BinaryForm.square_val

/--
info: ObeliskV6.Forms.BinaryForm.square_val (lam p q u v : Rat) :
  (ObeliskV6.Forms.BinaryForm.square lam p q).val u v = lam * ((p * u + q * v) * (p * u + q * v))
-/
#guard_msgs in
#check ObeliskV6.Forms.BinaryForm.square_val

/--
info: 'ObeliskV6.Forms.BinaryForm.square_is_rank_one' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.BinaryForm.square_is_rank_one

/--
info: ObeliskV6.Forms.BinaryForm.square_is_rank_one (lam p q : Rat) : (ObeliskV6.Forms.BinaryForm.square lam p q).det = 0
-/
#guard_msgs in
#check ObeliskV6.Forms.BinaryForm.square_is_rank_one

/--
info: 'ObeliskV6.Forms.BinaryForm.rank_one_is_square' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.BinaryForm.rank_one_is_square

/--
info: ObeliskV6.Forms.BinaryForm.rank_one_is_square (Q : ObeliskV6.Forms.BinaryForm.Form) (hd : Q.det = 0) (hz : ¬Q.IsZero) :
  ∃ (lam : Rat),
    ∃ (p : Rat),
      ∃ (q : Rat), lam ≠ 0 ∧ (p ≠ 0 ∨ q ≠ 0) ∧ ∀ (u v : Rat), Q.val u v = lam * ((p * u + q * v) * (p * u + q * v))
-/
#guard_msgs in
#check ObeliskV6.Forms.BinaryForm.rank_one_is_square

/--
info: def ObeliskV6.Forms.BinaryForm.Same : Rat → Rat → Rat → Rat → Prop :=
fun (u v u' v' : Rat) => u * v' - v * u' = 0
-/
#guard_msgs in
#print ObeliskV6.Forms.BinaryForm.Same

/--
info: 'ObeliskV6.Forms.BinaryForm.rank_one_one_root' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.BinaryForm.rank_one_one_root

/--
info: ObeliskV6.Forms.BinaryForm.rank_one_one_root (Q : ObeliskV6.Forms.BinaryForm.Form) (hd : Q.det = 0) (hz : ¬Q.IsZero)
  (u v u' v' : Rat) (h : Q.val u v = 0) (h' : Q.val u' v' = 0) : ObeliskV6.Forms.BinaryForm.Same u v u' v'
-/
#guard_msgs in
#check ObeliskV6.Forms.BinaryForm.rank_one_one_root

/--
info: 'ObeliskV6.Forms.BinaryForm.indefinite_two_roots' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.BinaryForm.indefinite_two_roots

/--
info: ObeliskV6.Forms.BinaryForm.indefinite_two_roots (Q : ObeliskV6.Forms.BinaryForm.Form) (s : Rat) (hs : s ≠ 0)
  (hd : Q.det = -(s * s)) (hp : Q.t + Q.z ≠ 0) :
  (∀ (u v : Rat), (Q.t + Q.z) * Q.val u v = ((Q.t + Q.z) * u + (Q.x + s) * v) * ((Q.t + Q.z) * u + (Q.x - s) * v)) ∧
    ¬ObeliskV6.Forms.BinaryForm.Same (Q.t + Q.z) (Q.x + s) (Q.t + Q.z) (Q.x - s) ∧
      Q.val (-(Q.x + s)) (Q.t + Q.z) = 0 ∧
        Q.val (-(Q.x - s)) (Q.t + Q.z) = 0 ∧
          ¬ObeliskV6.Forms.BinaryForm.Same (-(Q.x + s)) (Q.t + Q.z) (-(Q.x - s)) (Q.t + Q.z)
-/
#guard_msgs in
#check ObeliskV6.Forms.BinaryForm.indefinite_two_roots

/--
info: 'ObeliskV6.Forms.BinaryForm.factor_of_root' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.BinaryForm.factor_of_root

/--
info: ObeliskV6.Forms.BinaryForm.factor_of_root (Q : ObeliskV6.Forms.BinaryForm.Form) (e1 e2 : Rat) (he : e1 ≠ 0 ∨ e2 ≠ 0)
  (h : Q.val e1 e2 = 0) : ∃ (α : Rat), ∃ (β : Rat), ∀ (u v : Rat), Q.val u v = (e1 * v - e2 * u) * (α * u + β * v)
-/
#guard_msgs in
#check ObeliskV6.Forms.BinaryForm.factor_of_root

/--
info: 'ObeliskV6.Forms.BinaryForm.three_roots_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.BinaryForm.three_roots_zero

/--
info: ObeliskV6.Forms.BinaryForm.three_roots_zero (Q : ObeliskV6.Forms.BinaryForm.Form) (u1 v1 u2 v2 u3 v3 : Rat)
  (h1 : Q.val u1 v1 = 0) (h2 : Q.val u2 v2 = 0) (h3 : Q.val u3 v3 = 0)
  (d12 : ¬ObeliskV6.Forms.BinaryForm.Same u1 v1 u2 v2) (d13 : ¬ObeliskV6.Forms.BinaryForm.Same u1 v1 u3 v3)
  (d23 : ¬ObeliskV6.Forms.BinaryForm.Same u2 v2 u3 v3) : Q.IsZero
-/
#guard_msgs in
#check ObeliskV6.Forms.BinaryForm.three_roots_zero

/--
info: 'ObeliskV6.Forms.BinaryForm.share_root_iff_share_factor' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.BinaryForm.share_root_iff_share_factor

/--
info: ObeliskV6.Forms.BinaryForm.share_root_iff_share_factor (Q₁ Q₂ : ObeliskV6.Forms.BinaryForm.Form) :
  (∃ (e1 : Rat), ∃ (e2 : Rat), (e1 ≠ 0 ∨ e2 ≠ 0) ∧ Q₁.val e1 e2 = 0 ∧ Q₂.val e1 e2 = 0) ↔
    ∃ (p : Rat),
      ∃ (q : Rat),
        (p ≠ 0 ∨ q ≠ 0) ∧
          ∃ (α₁ : Rat),
            ∃ (β₁ : Rat),
              ∃ (α₂ : Rat),
                ∃ (β₂ : Rat),
                  ∀ (u v : Rat),
                    Q₁.val u v = (p * u + q * v) * (α₁ * u + β₁ * v) ∧ Q₂.val u v = (p * u + q * v) * (α₂ * u + β₂ * v)
-/
#guard_msgs in
#check ObeliskV6.Forms.BinaryForm.share_root_iff_share_factor

/--
info: def ObeliskV6.Forms.BinaryForm.contact : ObeliskV6.Forms.BinaryForm.Form →
  Rat → Rat → ObeliskV6.Forms.BinaryForm.Form :=
fun (Q : ObeliskV6.Forms.BinaryForm.Form) (u v : Rat) =>
  { t := Q.t, x := -Q.t * (2 * u * v) / (u * u + v * v), z := -Q.t * (u * u - v * v) / (u * u + v * v) }
-/
#guard_msgs in
#print ObeliskV6.Forms.BinaryForm.contact

/--
info: 'ObeliskV6.Forms.BinaryForm.norm_ne' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.BinaryForm.norm_ne

/--
info: ObeliskV6.Forms.BinaryForm.norm_ne (u v : Rat) (h : u ≠ 0 ∨ v ≠ 0) : u * u + v * v ≠ 0
-/
#guard_msgs in
#check ObeliskV6.Forms.BinaryForm.norm_ne

/--
info: 'ObeliskV6.Forms.BinaryForm.doubling' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.BinaryForm.doubling

/--
info: ObeliskV6.Forms.BinaryForm.doubling (u v : Rat) :
  2 * u * v * (2 * u * v) + (u * u - v * v) * (u * u - v * v) = (u * u + v * v) * (u * u + v * v)
-/
#guard_msgs in
#check ObeliskV6.Forms.BinaryForm.doubling

/--
info: 'ObeliskV6.Forms.BinaryForm.contact_rank_one' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.BinaryForm.contact_rank_one

/--
info: ObeliskV6.Forms.BinaryForm.contact_rank_one (Q : ObeliskV6.Forms.BinaryForm.Form) (u v : Rat) (h : u ≠ 0 ∨ v ≠ 0) :
  (ObeliskV6.Forms.BinaryForm.contact Q u v).det = 0
-/
#guard_msgs in
#check ObeliskV6.Forms.BinaryForm.contact_rank_one

/--
info: 'ObeliskV6.Forms.BinaryForm.val_bloch' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.BinaryForm.val_bloch

/--
info: ObeliskV6.Forms.BinaryForm.val_bloch (Q : ObeliskV6.Forms.BinaryForm.Form) (u v : Rat) :
  Q.val u v = Q.t * (u * u + v * v) + Q.x * (2 * u * v) + Q.z * (u * u - v * v)
-/
#guard_msgs in
#check ObeliskV6.Forms.BinaryForm.val_bloch

/--
info: 'ObeliskV6.Forms.BinaryForm.contact_root' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.BinaryForm.contact_root

/--
info: ObeliskV6.Forms.BinaryForm.contact_root (Q : ObeliskV6.Forms.BinaryForm.Form) (u v : Rat) (h : u ≠ 0 ∨ v ≠ 0) :
  (ObeliskV6.Forms.BinaryForm.contact Q u v).val u v = 0
-/
#guard_msgs in
#check ObeliskV6.Forms.BinaryForm.contact_root

/--
info: 'ObeliskV6.Forms.BinaryForm.contact_scaled' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.BinaryForm.contact_scaled

/--
info: ObeliskV6.Forms.BinaryForm.contact_scaled (Q : ObeliskV6.Forms.BinaryForm.Form) (u v : Rat) (h : u ≠ 0 ∨ v ≠ 0) :
  (u * u + v * v) * (ObeliskV6.Forms.BinaryForm.contact Q u v).x = -Q.t * (2 * u * v) ∧
    (u * u + v * v) * (ObeliskV6.Forms.BinaryForm.contact Q u v).z = -Q.t * (u * u - v * v)
-/
#guard_msgs in
#check ObeliskV6.Forms.BinaryForm.contact_scaled

/--
info: 'ObeliskV6.Forms.BinaryForm.root_contact' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.BinaryForm.root_contact

/--
info: ObeliskV6.Forms.BinaryForm.root_contact (Q : ObeliskV6.Forms.BinaryForm.Form) (u v : Rat) (h : u ≠ 0 ∨ v ≠ 0)
  (hr : Q.val u v = 0) :
  Q.x * (ObeliskV6.Forms.BinaryForm.contact Q u v).x + Q.z * (ObeliskV6.Forms.BinaryForm.contact Q u v).z = Q.t * Q.t
-/
#guard_msgs in
#check ObeliskV6.Forms.BinaryForm.root_contact

/--
info: 'ObeliskV6.Forms.BinaryForm.root_iff_contact' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.BinaryForm.root_iff_contact

/--
info: ObeliskV6.Forms.BinaryForm.root_iff_contact (Q : ObeliskV6.Forms.BinaryForm.Form) (ht : Q.t ≠ 0) (u v : Rat)
  (h : u ≠ 0 ∨ v ≠ 0) :
  Q.val u v = 0 ↔
    Q.x * (ObeliskV6.Forms.BinaryForm.contact Q u v).x + Q.z * (ObeliskV6.Forms.BinaryForm.contact Q u v).z = Q.t * Q.t
-/
#guard_msgs in
#check ObeliskV6.Forms.BinaryForm.root_iff_contact

/--
info: 'ObeliskV6.Forms.BinaryForm.contact_circle' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.BinaryForm.contact_circle

/--
info: ObeliskV6.Forms.BinaryForm.contact_circle (Q : ObeliskV6.Forms.BinaryForm.Form) (u v : Rat) (h : u ≠ 0 ∨ v ≠ 0) :
  (ObeliskV6.Forms.BinaryForm.contact Q u v).t = Q.t ∧
    (ObeliskV6.Forms.BinaryForm.contact Q u v).x * (ObeliskV6.Forms.BinaryForm.contact Q u v).x +
        (ObeliskV6.Forms.BinaryForm.contact Q u v).z * (ObeliskV6.Forms.BinaryForm.contact Q u v).z =
      Q.t * Q.t
-/
#guard_msgs in
#check ObeliskV6.Forms.BinaryForm.contact_circle

/--
info: 'ObeliskV6.Forms.BinaryForm.tangency' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.BinaryForm.tangency

/--
info: ObeliskV6.Forms.BinaryForm.tangency (Q : ObeliskV6.Forms.BinaryForm.Form) (u v : Rat) (h : u ≠ 0 ∨ v ≠ 0)
  (hr : Q.val u v = 0) :
  (Q.x - (ObeliskV6.Forms.BinaryForm.contact Q u v).x) * (ObeliskV6.Forms.BinaryForm.contact Q u v).x +
      (Q.z - (ObeliskV6.Forms.BinaryForm.contact Q u v).z) * (ObeliskV6.Forms.BinaryForm.contact Q u v).z =
    0
-/
#guard_msgs in
#check ObeliskV6.Forms.BinaryForm.tangency

/--
info: 'ObeliskV6.Forms.BinaryForm.tangency_trace' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.BinaryForm.tangency_trace

/--
info: ObeliskV6.Forms.BinaryForm.tangency_trace (Q : ObeliskV6.Forms.BinaryForm.Form) (u v : Rat) (h : u ≠ 0 ∨ v ≠ 0)
  (hr : Q.val u v = 0) :
  { t := Q.t - (ObeliskV6.Forms.BinaryForm.contact Q u v).t, x := Q.x - (ObeliskV6.Forms.BinaryForm.contact Q u v).x,
          z := Q.z - (ObeliskV6.Forms.BinaryForm.contact Q u v).z }.pair
      (ObeliskV6.Forms.BinaryForm.contact Q u v) =
    0
-/
#guard_msgs in
#check ObeliskV6.Forms.BinaryForm.tangency_trace

/--
info: 'ObeliskV6.Forms.BinaryForm.shared_root_shared_contact' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.BinaryForm.shared_root_shared_contact

/--
info: ObeliskV6.Forms.BinaryForm.shared_root_shared_contact (Q₁ Q₂ : ObeliskV6.Forms.BinaryForm.Form) (ht : Q₁.t = Q₂.t)
  (u v : Rat) : ObeliskV6.Forms.BinaryForm.contact Q₁ u v = ObeliskV6.Forms.BinaryForm.contact Q₂ u v
-/
#guard_msgs in
#check ObeliskV6.Forms.BinaryForm.shared_root_shared_contact

/--
info: 'ObeliskV6.Forms.BinaryForm.contact_eq_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.BinaryForm.contact_eq_iff

/--
info: ObeliskV6.Forms.BinaryForm.contact_eq_iff (Q : ObeliskV6.Forms.BinaryForm.Form) (ht : Q.t ≠ 0) (u v u' v' : Rat)
  (h : u ≠ 0 ∨ v ≠ 0) (h' : u' ≠ 0 ∨ v' ≠ 0) :
  ObeliskV6.Forms.BinaryForm.contact Q u v = ObeliskV6.Forms.BinaryForm.contact Q u' v' ↔
    ObeliskV6.Forms.BinaryForm.Same u v u' v'
-/
#guard_msgs in
#check ObeliskV6.Forms.BinaryForm.contact_eq_iff

/--
info: 'ObeliskV6.Forms.BinaryForm.parallel_of_perp' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.BinaryForm.parallel_of_perp

/--
info: ObeliskV6.Forms.BinaryForm.parallel_of_perp (d1 d2 a1 a2 b1 b2 : Rat) (hd : d1 ≠ 0 ∨ d2 ≠ 0)
  (ha : d1 * a1 + d2 * a2 = 0) (hb : d1 * b1 + d2 * b2 = 0) : a1 * b2 - a2 * b1 = 0
-/
#guard_msgs in
#check ObeliskV6.Forms.BinaryForm.parallel_of_perp

/--
info: 'ObeliskV6.Forms.BinaryForm.contacts_sum' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.BinaryForm.contacts_sum

/--
info: ObeliskV6.Forms.BinaryForm.contacts_sum (x z t p1 p2 q1 q2 : Rat) (c1 : p1 * p1 + p2 * p2 = t * t)
  (c2 : q1 * q1 + q2 * q2 = t * t) (d1 : x * p1 + z * p2 = t * t) (d2 : x * q1 + z * q2 = t * t)
  (hne : p1 ≠ q1 ∨ p2 ≠ q2) :
  (x * x + z * z) * (p1 + q1) = 2 * (t * t) * x ∧ (x * x + z * z) * (p2 + q2) = 2 * (t * t) * z
-/
#guard_msgs in
#check ObeliskV6.Forms.BinaryForm.contacts_sum

/--
info: 'ObeliskV6.Forms.BinaryForm.contacts_gap' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.BinaryForm.contacts_gap

/--
info: ObeliskV6.Forms.BinaryForm.contacts_gap (x z t p1 p2 q1 q2 : Rat) (c1 : p1 * p1 + p2 * p2 = t * t)
  (c2 : q1 * q1 + q2 * q2 = t * t) (d1 : x * p1 + z * p2 = t * t) (d2 : x * q1 + z * q2 = t * t)
  (hne : p1 ≠ q1 ∨ p2 ≠ q2) :
  (x * x + z * z) * ((p1 - q1) * (p1 - q1) + (p2 - q2) * (p2 - q2)) = 4 * (t * t) * (x * x + z * z - t * t)
-/
#guard_msgs in
#check ObeliskV6.Forms.BinaryForm.contacts_gap

/--
info: 'ObeliskV6.Forms.BinaryForm.remainder_psd_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.BinaryForm.remainder_psd_iff

/--
info: ObeliskV6.Forms.BinaryForm.remainder_psd_iff (x z h r : Rat) (hr : 0 ≤ r) (hrr : r * r = x * x + z * z) :
  (ObeliskV6.Forms.BinaryForm.remainder x z h).PSD ↔ h ≤ 1 - r
-/
#guard_msgs in
#check ObeliskV6.Forms.BinaryForm.remainder_psd_iff

/--
info: 'ObeliskV6.Forms.BinaryForm.remainder_at_max' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.BinaryForm.remainder_at_max

/--
info: ObeliskV6.Forms.BinaryForm.remainder_at_max (x z r : Rat) (hrr : r * r = x * x + z * z) :
  (ObeliskV6.Forms.BinaryForm.remainder x z (1 - r)).det = 0
-/
#guard_msgs in
#check ObeliskV6.Forms.BinaryForm.remainder_at_max

/--
info: 'ObeliskV6.Forms.BinaryForm.decomposition' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.BinaryForm.decomposition

/--
info: ObeliskV6.Forms.BinaryForm.decomposition (x z h : Rat) (hh : h < 1) :
  have σ := { t := 1 / 2, x := x / 2 / (1 - h), z := z / 2 / (1 - h) };
  (∀ (u v : Rat), (ObeliskV6.Forms.BinaryForm.remainder x z h).val u v = (1 - h) * σ.val u v) ∧
    (σ.PSD ↔ (ObeliskV6.Forms.BinaryForm.remainder x z h).PSD)
-/
#guard_msgs in
#check ObeliskV6.Forms.BinaryForm.decomposition
