import ObeliskV6.Analysis.Information.FoldChannel

/-! # Guard entries for `ObeliskV6.Analysis.Information.FoldChannel`. See `Guardrails.lean` for the rules. -/

set_option pp.funBinderTypes true
set_option pp.coercions.types true

/-! ## ObeliskV6.Analysis.Information.FoldChannel — `ObeliskV6/Analysis/Information/FoldChannel.lean` -/

/--
info: def ObeliskV6.Analysis.Information.FoldChannel.fold.{u_1} : {A : Type u_1} →
  [inst : Ring A] → [Algebra ℝ A] → A → A → A :=
fun {A : Type u_1} [Ring A] [Algebra ℝ A] (η x : A) => (1 / 2) • (x + η * x * η)
-/
#guard_msgs in
#print ObeliskV6.Analysis.Information.FoldChannel.fold

/--
info: 'ObeliskV6.Analysis.Information.FoldChannel.cond_sq' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Information.FoldChannel.cond_sq

/--
info: ObeliskV6.Analysis.Information.FoldChannel.cond_sq.{u_1} {A : Type u_1} [Ring A] (η : A) (h : η * η = 1) :
  (1 + η) * (1 + η) = 2 * (1 + η)
-/
#guard_msgs in
#check ObeliskV6.Analysis.Information.FoldChannel.cond_sq

/--
info: 'ObeliskV6.Analysis.Information.FoldChannel.fold_comm' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Information.FoldChannel.fold_comm

/--
info: ObeliskV6.Analysis.Information.FoldChannel.fold_comm.{u_1} {A : Type u_1} [Ring A] [Algebra ℝ A] (η : A) (h : η * η = 1)
  (x : A) :
  η * ObeliskV6.Analysis.Information.FoldChannel.fold η x = ObeliskV6.Analysis.Information.FoldChannel.fold η x * η
-/
#guard_msgs in
#check ObeliskV6.Analysis.Information.FoldChannel.fold_comm

/--
info: 'ObeliskV6.Analysis.Information.FoldChannel.fold_idem' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Information.FoldChannel.fold_idem

/--
info: ObeliskV6.Analysis.Information.FoldChannel.fold_idem.{u_1} {A : Type u_1} [Ring A] [Algebra ℝ A] (η : A) (h : η * η = 1)
  (x : A) :
  ObeliskV6.Analysis.Information.FoldChannel.fold η (ObeliskV6.Analysis.Information.FoldChannel.fold η x) =
    ObeliskV6.Analysis.Information.FoldChannel.fold η x
-/
#guard_msgs in
#check ObeliskV6.Analysis.Information.FoldChannel.fold_idem

/--
info: 'ObeliskV6.Analysis.Information.FoldChannel.fold_eq_self_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Information.FoldChannel.fold_eq_self_iff

/--
info: ObeliskV6.Analysis.Information.FoldChannel.fold_eq_self_iff.{u_1} {A : Type u_1} [Ring A] [Algebra ℝ A] (η : A)
  (h : η * η = 1) (x : A) : ObeliskV6.Analysis.Information.FoldChannel.fold η x = x ↔ η * x = x * η
-/
#guard_msgs in
#check ObeliskV6.Analysis.Information.FoldChannel.fold_eq_self_iff

/--
info: 'ObeliskV6.Analysis.Information.FoldChannel.fold_mul_left' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Information.FoldChannel.fold_mul_left

/--
info: ObeliskV6.Analysis.Information.FoldChannel.fold_mul_left.{u_1} {A : Type u_1} [Ring A] [Algebra ℝ A] (η : A)
  (_h : η * η = 1) (a x : A) (ha : η * a = a * η) :
  ObeliskV6.Analysis.Information.FoldChannel.fold η (a * x) = a * ObeliskV6.Analysis.Information.FoldChannel.fold η x
-/
#guard_msgs in
#check ObeliskV6.Analysis.Information.FoldChannel.fold_mul_left

/--
info: 'ObeliskV6.Analysis.Information.FoldChannel.fold_mul_right' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Information.FoldChannel.fold_mul_right

/--
info: ObeliskV6.Analysis.Information.FoldChannel.fold_mul_right.{u_1} {A : Type u_1} [Ring A] [Algebra ℝ A] (η : A)
  (_h : η * η = 1) (a x : A) (ha : η * a = a * η) :
  ObeliskV6.Analysis.Information.FoldChannel.fold η (x * a) = ObeliskV6.Analysis.Information.FoldChannel.fold η x * a
-/
#guard_msgs in
#check ObeliskV6.Analysis.Information.FoldChannel.fold_mul_right

/--
info: 'ObeliskV6.Analysis.Information.FoldChannel.defect_factors_through_fold' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Information.FoldChannel.defect_factors_through_fold

/--
info: ObeliskV6.Analysis.Information.FoldChannel.defect_factors_through_fold.{u_1} {A : Type u_1} [Ring A] [Algebra ℝ A]
  (η d d' x : A) (hd : d * η = d) (hd' : η * d' = d') :
  d * ObeliskV6.Analysis.Information.FoldChannel.fold η x * d' = d * x * d'
-/
#guard_msgs in
#check ObeliskV6.Analysis.Information.FoldChannel.defect_factors_through_fold

/--
info: 'ObeliskV6.Analysis.Information.FoldChannel.foldBit_is_fold' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Information.FoldChannel.foldBit_is_fold

/--
info: ObeliskV6.Analysis.Information.FoldChannel.foldBit_is_fold (ρ : Matrix (Fin 2) (Fin 2) ℝ) :
  ObeliskV6.Analysis.FoldBit.fold ρ = ObeliskV6.Analysis.Information.FoldChannel.fold ObeliskV6.Analysis.FoldBit.Z ρ
-/
#guard_msgs in
#check ObeliskV6.Analysis.Information.FoldChannel.foldBit_is_fold
