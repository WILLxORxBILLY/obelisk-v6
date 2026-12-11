import ObeliskV6.Forms.QuaternionSplit

/-! # Guard entries for `ObeliskV6.Forms.QuaternionSplit`. See `Guardrails.lean` for the rules. -/

set_option pp.funBinderTypes true
set_option pp.coercions.types true

/-! ## ObeliskV6.Forms.QuaternionSplit — `core/ObeliskV6/Forms/QuaternionSplit.lean` -/

/--
info: def ObeliskV6.Forms.QuaternionSplit.one : {F : Type} → [Lean.Grind.Field F] → ObeliskV6.Forms.JointPorts.Mat F :=
fun {F : Type} [Lean.Grind.Field F] => { p := 1, q := 0, r := 0, s := 1 }
-/
#guard_msgs in
#print ObeliskV6.Forms.QuaternionSplit.one

/--
info: 'ObeliskV6.Forms.QuaternionSplit.mat_eq' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.QuaternionSplit.mat_eq

/--
info: ObeliskV6.Forms.QuaternionSplit.mat_eq {F : Type} {M N : ObeliskV6.Forms.JointPorts.Mat F} (h1 : M.p = N.p)
  (h2 : M.q = N.q) (h3 : M.r = N.r) (h4 : M.s = N.s) : M = N
-/
#guard_msgs in
#check ObeliskV6.Forms.QuaternionSplit.mat_eq

/--
info: 'ObeliskV6.Forms.QuaternionSplit.mul_assoc'' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.QuaternionSplit.mul_assoc'

/--
info: ObeliskV6.Forms.QuaternionSplit.mul_assoc' {F : Type} [Lean.Grind.Field F] (X Y Z : ObeliskV6.Forms.JointPorts.Mat F) :
  (X.mul Y).mul Z = X.mul (Y.mul Z)
-/
#guard_msgs in
#check ObeliskV6.Forms.QuaternionSplit.mul_assoc'

/--
info: 'ObeliskV6.Forms.QuaternionSplit.one_mul'' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.QuaternionSplit.one_mul'

/--
info: ObeliskV6.Forms.QuaternionSplit.one_mul' {F : Type} [Lean.Grind.Field F] (X : ObeliskV6.Forms.JointPorts.Mat F) :
  ObeliskV6.Forms.QuaternionSplit.one.mul X = X
-/
#guard_msgs in
#check ObeliskV6.Forms.QuaternionSplit.one_mul'

/--
info: 'ObeliskV6.Forms.QuaternionSplit.mul_one'' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.QuaternionSplit.mul_one'

/--
info: ObeliskV6.Forms.QuaternionSplit.mul_one' {F : Type} [Lean.Grind.Field F] (X : ObeliskV6.Forms.JointPorts.Mat F) :
  X.mul ObeliskV6.Forms.QuaternionSplit.one = X
-/
#guard_msgs in
#check ObeliskV6.Forms.QuaternionSplit.mul_one'

/--
info: 'ObeliskV6.Forms.QuaternionSplit.mul_neg'' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.QuaternionSplit.mul_neg'

/--
info: ObeliskV6.Forms.QuaternionSplit.mul_neg' {F : Type} [Lean.Grind.Field F] (X Y : ObeliskV6.Forms.JointPorts.Mat F) :
  X.mul Y.neg = (X.mul Y).neg
-/
#guard_msgs in
#check ObeliskV6.Forms.QuaternionSplit.mul_neg'

/--
info: 'ObeliskV6.Forms.QuaternionSplit.neg_mul'' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.QuaternionSplit.neg_mul'

/--
info: ObeliskV6.Forms.QuaternionSplit.neg_mul' {F : Type} [Lean.Grind.Field F] (X Y : ObeliskV6.Forms.JointPorts.Mat F) :
  X.neg.mul Y = (X.mul Y).neg
-/
#guard_msgs in
#check ObeliskV6.Forms.QuaternionSplit.neg_mul'

/--
info: 'ObeliskV6.Forms.QuaternionSplit.conj_scal' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.QuaternionSplit.conj_scal

/--
info: ObeliskV6.Forms.QuaternionSplit.conj_scal {F : Type} [Lean.Grind.Field F] (P Q : ObeliskV6.Forms.JointPorts.Mat F)
  (hQP : Q.mul P = ObeliskV6.Forms.QuaternionSplit.one) (e : F) :
  (Q.mul (ObeliskV6.Forms.JointPorts.Mat.scal e)).mul P = ObeliskV6.Forms.JointPorts.Mat.scal e
-/
#guard_msgs in
#check ObeliskV6.Forms.QuaternionSplit.conj_scal

/--
info: 'ObeliskV6.Forms.QuaternionSplit.conj_mul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.QuaternionSplit.conj_mul

/--
info: ObeliskV6.Forms.QuaternionSplit.conj_mul {F : Type} [Lean.Grind.Field F] (P Q : ObeliskV6.Forms.JointPorts.Mat F)
  (hPQ : P.mul Q = ObeliskV6.Forms.QuaternionSplit.one) (X Y : ObeliskV6.Forms.JointPorts.Mat F) :
  ((Q.mul X).mul P).mul ((Q.mul Y).mul P) = (Q.mul (X.mul Y)).mul P
-/
#guard_msgs in
#check ObeliskV6.Forms.QuaternionSplit.conj_mul

/--
info: def ObeliskV6.Forms.QuaternionSplit.Joint : {F : Type} →
  [Lean.Grind.Field F] → ObeliskV6.Forms.JointPorts.Mat F → F → Prop :=
fun {F : Type} [Lean.Grind.Field F] (A : ObeliskV6.Forms.JointPorts.Mat F) (e : F) =>
  ∃ (B : ObeliskV6.Forms.JointPorts.Mat F), A.mul B = (B.mul A).neg ∧ B.mul B = ObeliskV6.Forms.JointPorts.Mat.scal e
-/
#guard_msgs in
#print ObeliskV6.Forms.QuaternionSplit.Joint

/--
info: 'ObeliskV6.Forms.QuaternionSplit.transfer' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.QuaternionSplit.transfer

/--
info: ObeliskV6.Forms.QuaternionSplit.transfer {F : Type} [Lean.Grind.Field F] (A P Q : ObeliskV6.Forms.JointPorts.Mat F)
  (hPQ : P.mul Q = ObeliskV6.Forms.QuaternionSplit.one) (hQP : Q.mul P = ObeliskV6.Forms.QuaternionSplit.one) (e : F)
  (h : ObeliskV6.Forms.QuaternionSplit.Joint A e) : ObeliskV6.Forms.QuaternionSplit.Joint ((Q.mul A).mul P) e
-/
#guard_msgs in
#check ObeliskV6.Forms.QuaternionSplit.transfer

/--
info: 'ObeliskV6.Forms.QuaternionSplit.joint_conj_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.QuaternionSplit.joint_conj_iff

/--
info: ObeliskV6.Forms.QuaternionSplit.joint_conj_iff {F : Type} [Lean.Grind.Field F]
  (A P Q : ObeliskV6.Forms.JointPorts.Mat F) (hPQ : P.mul Q = ObeliskV6.Forms.QuaternionSplit.one)
  (hQP : Q.mul P = ObeliskV6.Forms.QuaternionSplit.one) (e : F) :
  ObeliskV6.Forms.QuaternionSplit.Joint A e ↔ ObeliskV6.Forms.QuaternionSplit.Joint ((Q.mul A).mul P) e
-/
#guard_msgs in
#check ObeliskV6.Forms.QuaternionSplit.joint_conj_iff

/--
info: 'ObeliskV6.Forms.QuaternionSplit.conj_normal' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.QuaternionSplit.conj_normal

/--
info: ObeliskV6.Forms.QuaternionSplit.conj_normal {F : Type} [Lean.Grind.Field F] (h2 : 2 ≠ 0)
  (A : ObeliskV6.Forms.JointPorts.Mat F) (htr : A.s = -A.p) (d : F)
  (hsq : A.mul A = ObeliskV6.Forms.JointPorts.Mat.scal d) (hd : d ≠ 0) :
  ∃ (P : ObeliskV6.Forms.JointPorts.Mat F),
    ∃ (Q : ObeliskV6.Forms.JointPorts.Mat F),
      P.mul Q = ObeliskV6.Forms.QuaternionSplit.one ∧
        Q.mul P = ObeliskV6.Forms.QuaternionSplit.one ∧ (Q.mul A).mul P = ObeliskV6.Forms.JointPorts.Ad d
-/
#guard_msgs in
#check ObeliskV6.Forms.QuaternionSplit.conj_normal

/--
info: 'ObeliskV6.Forms.QuaternionSplit.split_iff_norm' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.QuaternionSplit.split_iff_norm

/--
info: ObeliskV6.Forms.QuaternionSplit.split_iff_norm {F : Type} [Lean.Grind.Field F] (h2 : 2 ≠ 0)
  (A : ObeliskV6.Forms.JointPorts.Mat F) (htr : A.s = -A.p) (d : F)
  (hsq : A.mul A = ObeliskV6.Forms.JointPorts.Mat.scal d) (hd : d ≠ 0) (e : F) :
  ObeliskV6.Forms.QuaternionSplit.Joint A e ↔ ∃ (u : F), ∃ (v : F), e = u * u - d * (v * v)
-/
#guard_msgs in
#check ObeliskV6.Forms.QuaternionSplit.split_iff_norm
