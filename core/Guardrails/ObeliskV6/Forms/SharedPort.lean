import ObeliskV6.Forms.SharedPort

/-! # Guard entries for `ObeliskV6.Forms.SharedPort`. See `Guardrails.lean` for the rules. -/

set_option pp.funBinderTypes true
set_option pp.coercions.types true

/-! ## ObeliskV6.Forms.SharedPort — `ObeliskV6/Forms/SharedPort.lean` -/

/--
info: def ObeliskV6.Forms.SharedPort.Port : ObeliskV6.Forms.Traceless.Traceless → Rat → Rat → Prop :=
fun (A : ObeliskV6.Forms.Traceless.Traceless) (u w : Rat) => (u ≠ 0 ∨ w ≠ 0) ∧ A.fixPoly u w = 0
-/
#guard_msgs in
#print ObeliskV6.Forms.SharedPort.Port

/--
info: def ObeliskV6.Forms.SharedPort.Exterior : ObeliskV6.Forms.Traceless.Traceless → Prop :=
fun (A : ObeliskV6.Forms.Traceless.Traceless) => 0 < A.sq
-/
#guard_msgs in
#print ObeliskV6.Forms.SharedPort.Exterior

/--
info: def ObeliskV6.Forms.SharedPort.SharesOne : ObeliskV6.Forms.Traceless.Traceless →
  ObeliskV6.Forms.Traceless.Traceless → Prop :=
fun (A B : ObeliskV6.Forms.Traceless.Traceless) =>
  (∃ (u : Rat), ∃ (w : Rat), ObeliskV6.Forms.SharedPort.Port A u w ∧ ObeliskV6.Forms.SharedPort.Port B u w) ∧
    ∃ (u : Rat), ∃ (w : Rat), ObeliskV6.Forms.SharedPort.Port A u w ∧ ¬B.fixPoly u w = 0
-/
#guard_msgs in
#print ObeliskV6.Forms.SharedPort.SharesOne

/--
info: 'ObeliskV6.Forms.SharedPort.comm_app' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.SharedPort.comm_app

/--
info: ObeliskV6.Forms.SharedPort.comm_app (A B : ObeliskV6.Forms.Traceless.Traceless) (u w : Rat) :
  (A.comm B).app u w =
    ((A.app (B.app u w).fst (B.app u w).snd).fst - (B.app (A.app u w).fst (A.app u w).snd).fst,
      (A.app (B.app u w).fst (B.app u w).snd).snd - (B.app (A.app u w).fst (A.app u w).snd).snd)
-/
#guard_msgs in
#check ObeliskV6.Forms.SharedPort.comm_app

/--
info: 'ObeliskV6.Forms.SharedPort.app_smul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.SharedPort.app_smul

/--
info: ObeliskV6.Forms.SharedPort.app_smul (A : ObeliskV6.Forms.Traceless.Traceless) (l u w : Rat) :
  A.app (l * u) (l * w) = (l * (A.app u w).fst, l * (A.app u w).snd)
-/
#guard_msgs in
#check ObeliskV6.Forms.SharedPort.app_smul

/--
info: 'ObeliskV6.Forms.SharedPort.eigen_of_port' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.SharedPort.eigen_of_port

/--
info: ObeliskV6.Forms.SharedPort.eigen_of_port (A : ObeliskV6.Forms.Traceless.Traceless) (u w : Rat)
  (h : ObeliskV6.Forms.SharedPort.Port A u w) : ∃ (l : Rat), A.app u w = (l * u, l * w)
-/
#guard_msgs in
#check ObeliskV6.Forms.SharedPort.eigen_of_port

/--
info: 'ObeliskV6.Forms.SharedPort.port_of_eigen' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.SharedPort.port_of_eigen

/--
info: ObeliskV6.Forms.SharedPort.port_of_eigen (A : ObeliskV6.Forms.Traceless.Traceless) (u w l : Rat) (hv : u ≠ 0 ∨ w ≠ 0)
  (h : A.app u w = (l * u, l * w)) : ObeliskV6.Forms.SharedPort.Port A u w
-/
#guard_msgs in
#check ObeliskV6.Forms.SharedPort.port_of_eigen

/--
info: 'ObeliskV6.Forms.SharedPort.comm_kills_common' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.SharedPort.comm_kills_common

/--
info: ObeliskV6.Forms.SharedPort.comm_kills_common (A B : ObeliskV6.Forms.Traceless.Traceless) (u w : Rat)
  (hA : ObeliskV6.Forms.SharedPort.Port A u w) (hB : ObeliskV6.Forms.SharedPort.Port B u w) :
  (A.comm B).app u w = (0, 0)
-/
#guard_msgs in
#check ObeliskV6.Forms.SharedPort.comm_kills_common

/--
info: 'ObeliskV6.Forms.SharedPort.kernel_sq_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.SharedPort.kernel_sq_zero

/--
info: ObeliskV6.Forms.SharedPort.kernel_sq_zero (N : ObeliskV6.Forms.Traceless.Traceless) (u w : Rat) (hv : u ≠ 0 ∨ w ≠ 0)
  (h : N.app u w = (0, 0)) : N.sq = 0
-/
#guard_msgs in
#check ObeliskV6.Forms.SharedPort.kernel_sq_zero

/--
info: 'ObeliskV6.Forms.SharedPort.same_eigen_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.SharedPort.same_eigen_zero

/--
info: ObeliskV6.Forms.SharedPort.same_eigen_zero (A : ObeliskV6.Forms.Traceless.Traceless) (l u w u' w' : Rat)
  (h1 : A.app u w = (l * u, l * w)) (h2 : A.app u' w' = (l * u', l * w'))
  (hd : ¬ObeliskV6.Forms.BinaryForm.Same u w u' w') : A = ObeliskV6.Forms.Traceless.Traceless.zero
-/
#guard_msgs in
#check ObeliskV6.Forms.SharedPort.same_eigen_zero

/--
info: 'ObeliskV6.Forms.SharedPort.exterior_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.SharedPort.exterior_ne_zero

/--
info: ObeliskV6.Forms.SharedPort.exterior_ne_zero (A : ObeliskV6.Forms.Traceless.Traceless)
  (h : ObeliskV6.Forms.SharedPort.Exterior A) : A ≠ ObeliskV6.Forms.Traceless.Traceless.zero
-/
#guard_msgs in
#check ObeliskV6.Forms.SharedPort.exterior_ne_zero

/--
info: 'ObeliskV6.Forms.SharedPort.tr_comm' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.SharedPort.tr_comm

/--
info: ObeliskV6.Forms.SharedPort.tr_comm (A B : ObeliskV6.Forms.Traceless.Traceless) : A.trMul (A.comm B) = 0
-/
#guard_msgs in
#check ObeliskV6.Forms.SharedPort.tr_comm

/--
info: 'ObeliskV6.Forms.SharedPort.anticomm_app' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.SharedPort.anticomm_app

/--
info: ObeliskV6.Forms.SharedPort.anticomm_app (A N : ObeliskV6.Forms.Traceless.Traceless) (h : A.trMul N = 0) (u w : Rat) :
  A.app (N.app u w).fst (N.app u w).snd =
    (-(N.app (A.app u w).fst (A.app u w).snd).fst, -(N.app (A.app u w).fst (A.app u w).snd).snd)
-/
#guard_msgs in
#check ObeliskV6.Forms.SharedPort.anticomm_app

/--
info: 'ObeliskV6.Forms.SharedPort.same_app_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.SharedPort.same_app_iff

/--
info: ObeliskV6.Forms.SharedPort.same_app_iff (A : ObeliskV6.Forms.Traceless.Traceless) (u w : Rat) :
  ObeliskV6.Forms.BinaryForm.Same u w (A.app u w).fst (A.app u w).snd ↔ A.fixPoly u w = 0
-/
#guard_msgs in
#check ObeliskV6.Forms.SharedPort.same_app_iff

/--
info: 'ObeliskV6.Forms.SharedPort.second_port' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.SharedPort.second_port

/--
info: ObeliskV6.Forms.SharedPort.second_port (A : ObeliskV6.Forms.Traceless.Traceless)
  (hA : ObeliskV6.Forms.SharedPort.Exterior A) (u w : Rat) (hp : ObeliskV6.Forms.SharedPort.Port A u w) :
  ∃ (u' : Rat), ∃ (w' : Rat), ObeliskV6.Forms.SharedPort.Port A u' w' ∧ ¬ObeliskV6.Forms.BinaryForm.Same u w u' w'
-/
#guard_msgs in
#check ObeliskV6.Forms.SharedPort.second_port

/--
info: 'ObeliskV6.Forms.SharedPort.commute_app' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.SharedPort.commute_app

/--
info: ObeliskV6.Forms.SharedPort.commute_app (A B : ObeliskV6.Forms.Traceless.Traceless)
  (h : A.comm B = ObeliskV6.Forms.Traceless.Traceless.zero) (u w : Rat) :
  A.app (B.app u w).fst (B.app u w).snd = B.app (A.app u w).fst (A.app u w).snd
-/
#guard_msgs in
#check ObeliskV6.Forms.SharedPort.commute_app

/--
info: 'ObeliskV6.Forms.SharedPort.shares_one_forward' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.SharedPort.shares_one_forward

/--
info: ObeliskV6.Forms.SharedPort.shares_one_forward (A B : ObeliskV6.Forms.Traceless.Traceless)
  (hA : ObeliskV6.Forms.SharedPort.Exterior A) (hs : ObeliskV6.Forms.SharedPort.SharesOne A B) :
  A.comm B ≠ ObeliskV6.Forms.Traceless.Traceless.zero ∧ (A.comm B).sq = 0
-/
#guard_msgs in
#check ObeliskV6.Forms.SharedPort.shares_one_forward

/--
info: 'ObeliskV6.Forms.SharedPort.shares_one_backward' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.SharedPort.shares_one_backward

/--
info: ObeliskV6.Forms.SharedPort.shares_one_backward (A B : ObeliskV6.Forms.Traceless.Traceless)
  (hA : ObeliskV6.Forms.SharedPort.Exterior A) (hc : A.comm B ≠ ObeliskV6.Forms.Traceless.Traceless.zero)
  (hsq : (A.comm B).sq = 0) : ObeliskV6.Forms.SharedPort.SharesOne A B
-/
#guard_msgs in
#check ObeliskV6.Forms.SharedPort.shares_one_backward

/--
info: 'ObeliskV6.Forms.SharedPort.shares_one_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.SharedPort.shares_one_iff

/--
info: ObeliskV6.Forms.SharedPort.shares_one_iff (A B : ObeliskV6.Forms.Traceless.Traceless)
  (hA : ObeliskV6.Forms.SharedPort.Exterior A) :
  ObeliskV6.Forms.SharedPort.SharesOne A B ↔ A.comm B ≠ ObeliskV6.Forms.Traceless.Traceless.zero ∧ (A.comm B).sq = 0
-/
#guard_msgs in
#check ObeliskV6.Forms.SharedPort.shares_one_iff

/--
info: 'ObeliskV6.Forms.SharedPort.shared_port_is_kernel' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.SharedPort.shared_port_is_kernel

/--
info: ObeliskV6.Forms.SharedPort.shared_port_is_kernel (A B : ObeliskV6.Forms.Traceless.Traceless)
  (hA : ObeliskV6.Forms.SharedPort.Exterior A) (hs : ObeliskV6.Forms.SharedPort.SharesOne A B) (u w : Rat)
  (pA : ObeliskV6.Forms.SharedPort.Port A u w) (pB : ObeliskV6.Forms.SharedPort.Port B u w) :
  (A.comm B).app u w = (0, 0) ∧
    ObeliskV6.Forms.BinaryForm.Same u w (ObeliskV6.Forms.Traceless.kerVec (A.comm B)).fst
      (ObeliskV6.Forms.Traceless.kerVec (A.comm B)).snd
-/
#guard_msgs in
#check ObeliskV6.Forms.SharedPort.shared_port_is_kernel

/--
info: 'ObeliskV6.Forms.SharedPort.nil_param' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.SharedPort.nil_param

/--
info: ObeliskV6.Forms.SharedPort.nil_param (N : ObeliskV6.Forms.Traceless.Traceless)
  (hN : N ≠ ObeliskV6.Forms.Traceless.Traceless.zero) (h : N.sq = 0) :
  ∃ (s : Rat),
    ∃ (k1 : Rat), ∃ (k2 : Rat), (k1 ≠ 0 ∨ k2 ≠ 0) ∧ N = { a := s * -(k1 * k2), b := s * (k1 * k1), c := s * -(k2 * k2) }
-/
#guard_msgs in
#check ObeliskV6.Forms.SharedPort.nil_param

/--
info: def ObeliskV6.Forms.SharedPort.reflect : Rat → Rat → ObeliskV6.Forms.Traceless.Traceless :=
fun (k1 k2 : Rat) =>
  { a := (k1 * k1 - k2 * k2) / (k1 * k1 + k2 * k2), b := 2 * k1 * k2 / (k1 * k1 + k2 * k2),
    c := 2 * k1 * k2 / (k1 * k1 + k2 * k2) }
-/
#guard_msgs in
#print ObeliskV6.Forms.SharedPort.reflect

/--
info: 'ObeliskV6.Forms.SharedPort.boundary_is_commutator' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.SharedPort.boundary_is_commutator

/--
info: ObeliskV6.Forms.SharedPort.boundary_is_commutator (N : ObeliskV6.Forms.Traceless.Traceless)
  (hN : N ≠ ObeliskV6.Forms.Traceless.Traceless.zero) (h : N.sq = 0) :
  ∃ (A : ObeliskV6.Forms.Traceless.Traceless),
    ∃ (B : ObeliskV6.Forms.Traceless.Traceless),
      A.sq = 1 ∧ B.sq = 1 ∧ A.comm B = N ∧ ObeliskV6.Forms.SharedPort.SharesOne A B
-/
#guard_msgs in
#check ObeliskV6.Forms.SharedPort.boundary_is_commutator

/--
info: 'ObeliskV6.Forms.SharedPort.boundary_iff_commutator' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.SharedPort.boundary_iff_commutator

/--
info: ObeliskV6.Forms.SharedPort.boundary_iff_commutator (N : ObeliskV6.Forms.Traceless.Traceless) :
  N ≠ ObeliskV6.Forms.Traceless.Traceless.zero ∧ N.sq = 0 ↔
    ∃ (A : ObeliskV6.Forms.Traceless.Traceless),
      ∃ (B : ObeliskV6.Forms.Traceless.Traceless),
        ObeliskV6.Forms.SharedPort.Exterior A ∧
          ObeliskV6.Forms.SharedPort.Exterior B ∧ ObeliskV6.Forms.SharedPort.SharesOne A B ∧ A.comm B = N
-/
#guard_msgs in
#check ObeliskV6.Forms.SharedPort.boundary_iff_commutator
