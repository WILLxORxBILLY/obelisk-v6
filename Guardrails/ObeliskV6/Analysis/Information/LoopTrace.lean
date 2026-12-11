import ObeliskV6.Analysis.Information.LoopTrace

/-! # Guard entries for `ObeliskV6.Analysis.Information.LoopTrace`. See `Guardrails.lean` for the rules. -/

set_option pp.funBinderTypes true
set_option pp.coercions.types true

/-! ## ObeliskV6.Analysis.Information.LoopTrace — `ObeliskV6/Analysis/Information/LoopTrace.lean` -/

/--
info: def ObeliskV6.Analysis.Information.LoopTrace.ret.{u_1} : {r : Type u_1} →
  [DecidableEq r] → Matrix r r ℂ → Matrix r r ℂ :=
fun {r : Type u_1} [DecidableEq r] (A : Matrix r r ℂ) => 1 - Complex.I • A
-/
#guard_msgs in
#print ObeliskV6.Analysis.Information.LoopTrace.ret

/--
info: def ObeliskV6.Analysis.Information.LoopTrace.F.{u_1} : {r : Type u_1} →
  [Fintype r] → [DecidableEq r] → Matrix r r ℂ → Matrix r r ℂ → Matrix r r ℂ :=
fun {r : Type u_1} [Fintype r] [DecidableEq r] (A B : Matrix r r ℂ) =>
  (1 / 2) • (ObeliskV6.Analysis.Information.LoopTrace.ret A * ObeliskV6.Analysis.Information.LoopTrace.ret B)
-/
#guard_msgs in
#print ObeliskV6.Analysis.Information.LoopTrace.F

/--
info: def ObeliskV6.Analysis.Information.LoopTrace.C.{u_1} : {r : Type u_1} →
  [Fintype r] → Matrix r r ℂ → Matrix r r ℂ → Matrix r r ℂ :=
fun {r : Type u_1} [Fintype r] (A B : Matrix r r ℂ) => (1 / 2) • (A * B + B * A)
-/
#guard_msgs in
#print ObeliskV6.Analysis.Information.LoopTrace.C

/--
info: 'ObeliskV6.Analysis.Information.LoopTrace.F_expand' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Information.LoopTrace.F_expand

/--
info: ObeliskV6.Analysis.Information.LoopTrace.F_expand.{u_1} {r : Type u_1} [Fintype r] [DecidableEq r]
  (A B : Matrix r r ℂ) : ObeliskV6.Analysis.Information.LoopTrace.F A B = (1 / 2) • (1 - Complex.I • (A + B) - A * B)
-/
#guard_msgs in
#check ObeliskV6.Analysis.Information.LoopTrace.F_expand

/--
info: 'ObeliskV6.Analysis.Information.LoopTrace.F_star' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Information.LoopTrace.F_star

/--
info: ObeliskV6.Analysis.Information.LoopTrace.F_star.{u_1} {r : Type u_1} [Fintype r] [DecidableEq r] (A B : Matrix r r ℂ)
  (hA : A.conjTranspose = A) (hB : B.conjTranspose = B) :
  (ObeliskV6.Analysis.Information.LoopTrace.F A B).conjTranspose = (1 / 2) • (1 + Complex.I • (A + B) - B * A)
-/
#guard_msgs in
#check ObeliskV6.Analysis.Information.LoopTrace.F_star

/--
info: 'ObeliskV6.Analysis.Information.LoopTrace.re_F' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Information.LoopTrace.re_F

/--
info: ObeliskV6.Analysis.Information.LoopTrace.re_F.{u_1} {r : Type u_1} [Fintype r] [DecidableEq r] (A B : Matrix r r ℂ)
  (hA : A.conjTranspose = A) (hB : B.conjTranspose = B) :
  ObeliskV6.Analysis.Information.LoopTrace.F A B + (ObeliskV6.Analysis.Information.LoopTrace.F A B).conjTranspose =
    1 - ObeliskV6.Analysis.Information.LoopTrace.C A B
-/
#guard_msgs in
#check ObeliskV6.Analysis.Information.LoopTrace.re_F

/--
info: 'ObeliskV6.Analysis.Information.LoopTrace.trace_F_sq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Information.LoopTrace.trace_F_sq

/--
info: ObeliskV6.Analysis.Information.LoopTrace.trace_F_sq.{u_1} {r : Type u_1} [Fintype r] [DecidableEq r]
  (A B : Matrix r r ℂ) (hA : A.conjTranspose = A) (hB : B.conjTranspose = B) (hA2 : A * A = 1) (hB2 : B * B = 1) :
  (ObeliskV6.Analysis.Information.LoopTrace.F A B * ObeliskV6.Analysis.Information.LoopTrace.F A B +
        (ObeliskV6.Analysis.Information.LoopTrace.F A B *
            ObeliskV6.Analysis.Information.LoopTrace.F A B).conjTranspose).trace =
    (ObeliskV6.Analysis.Information.LoopTrace.C A B * ObeliskV6.Analysis.Information.LoopTrace.C A B -
          2 • ObeliskV6.Analysis.Information.LoopTrace.C A B -
        1).trace
-/
#guard_msgs in
#check ObeliskV6.Analysis.Information.LoopTrace.trace_F_sq

/--
info: def ObeliskV6.Analysis.Information.LoopTrace.tau.{u_1} : {r : Type u_1} → [Fintype r] → Matrix r r ℂ → ℂ :=
fun {r : Type u_1} [Fintype r] (X : Matrix r r ℂ) => X.trace / (↑(Fintype.card r) : ℂ)
-/
#guard_msgs in
#print ObeliskV6.Analysis.Information.LoopTrace.tau

/--
info: def ObeliskV6.Analysis.Information.LoopTrace.reTau.{u_1} : {r : Type u_1} → [Fintype r] → Matrix r r ℂ → ℂ :=
fun {r : Type u_1} [Fintype r] (X : Matrix r r ℂ) =>
  ObeliskV6.Analysis.Information.LoopTrace.tau (X + X.conjTranspose) / 2
-/
#guard_msgs in
#print ObeliskV6.Analysis.Information.LoopTrace.reTau

/--
info: def ObeliskV6.Analysis.Information.LoopTrace.nu.{u_1} : {r : Type u_1} →
  [Fintype r] → [DecidableEq r] → Matrix r r ℂ → Matrix r r ℂ → ℂ :=
fun {r : Type u_1} [Fintype r] [DecidableEq r] (A B : Matrix r r ℂ) =>
  (1 +
        ObeliskV6.Analysis.Information.LoopTrace.reTau
          (ObeliskV6.Analysis.Information.LoopTrace.F A B * ObeliskV6.Analysis.Information.LoopTrace.F A B)) /
      2 -
    ObeliskV6.Analysis.Information.LoopTrace.reTau (ObeliskV6.Analysis.Information.LoopTrace.F A B) ^ 2
-/
#guard_msgs in
#print ObeliskV6.Analysis.Information.LoopTrace.nu

/--
info: 'ObeliskV6.Analysis.Information.LoopTrace.tau_one' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Information.LoopTrace.tau_one

/--
info: ObeliskV6.Analysis.Information.LoopTrace.tau_one.{u_1} {r : Type u_1} [Fintype r] [DecidableEq r] [Nonempty r] :
  ObeliskV6.Analysis.Information.LoopTrace.tau 1 = 1
-/
#guard_msgs in
#check ObeliskV6.Analysis.Information.LoopTrace.tau_one

/--
info: 'ObeliskV6.Analysis.Information.LoopTrace.tau_sub' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Information.LoopTrace.tau_sub

/--
info: ObeliskV6.Analysis.Information.LoopTrace.tau_sub.{u_1} {r : Type u_1} [Fintype r] (X Y : Matrix r r ℂ) :
  ObeliskV6.Analysis.Information.LoopTrace.tau (X - Y) =
    ObeliskV6.Analysis.Information.LoopTrace.tau X - ObeliskV6.Analysis.Information.LoopTrace.tau Y
-/
#guard_msgs in
#check ObeliskV6.Analysis.Information.LoopTrace.tau_sub

/--
info: 'ObeliskV6.Analysis.Information.LoopTrace.tau_smul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Information.LoopTrace.tau_smul

/--
info: ObeliskV6.Analysis.Information.LoopTrace.tau_smul.{u_1} {r : Type u_1} [Fintype r] (c : ℂ) (X : Matrix r r ℂ) :
  ObeliskV6.Analysis.Information.LoopTrace.tau (c • X) = c * ObeliskV6.Analysis.Information.LoopTrace.tau X
-/
#guard_msgs in
#check ObeliskV6.Analysis.Information.LoopTrace.tau_smul

/--
info: 'ObeliskV6.Analysis.Information.LoopTrace.nu_eq_var' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Information.LoopTrace.nu_eq_var

/--
info: ObeliskV6.Analysis.Information.LoopTrace.nu_eq_var.{u_1} {r : Type u_1} [Fintype r] [DecidableEq r] (A B : Matrix r r ℂ)
  [Nonempty r] (hA : A.conjTranspose = A) (hB : B.conjTranspose = B) (hA2 : A * A = 1) (hB2 : B * B = 1) :
  ObeliskV6.Analysis.Information.LoopTrace.nu A B =
    (ObeliskV6.Analysis.Information.LoopTrace.tau
          (ObeliskV6.Analysis.Information.LoopTrace.C A B * ObeliskV6.Analysis.Information.LoopTrace.C A B) -
        ObeliskV6.Analysis.Information.LoopTrace.tau (ObeliskV6.Analysis.Information.LoopTrace.C A B) ^ 2) /
      4
-/
#guard_msgs in
#check ObeliskV6.Analysis.Information.LoopTrace.nu_eq_var

/--
info: 'ObeliskV6.Analysis.Information.LoopTrace.C_herm' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Information.LoopTrace.C_herm

/--
info: ObeliskV6.Analysis.Information.LoopTrace.C_herm.{u_1} {r : Type u_1} [Fintype r] (A B : Matrix r r ℂ)
  (hA : A.conjTranspose = A) (hB : B.conjTranspose = B) :
  (ObeliskV6.Analysis.Information.LoopTrace.C A B).conjTranspose = ObeliskV6.Analysis.Information.LoopTrace.C A B
-/
#guard_msgs in
#check ObeliskV6.Analysis.Information.LoopTrace.C_herm

/--
info: 'ObeliskV6.Analysis.Information.LoopTrace.nu_zero_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Information.LoopTrace.nu_zero_iff

/--
info: ObeliskV6.Analysis.Information.LoopTrace.nu_zero_iff.{u_1} {r : Type u_1} [Fintype r] [DecidableEq r]
  (A B : Matrix r r ℂ) [Nonempty r] (hA : A.conjTranspose = A) (hB : B.conjTranspose = B) (hA2 : A * A = 1)
  (hB2 : B * B = 1) :
  ObeliskV6.Analysis.Information.LoopTrace.nu A B = 0 ↔
    ObeliskV6.Analysis.Information.LoopTrace.C A B =
      ObeliskV6.Analysis.Information.LoopTrace.tau (ObeliskV6.Analysis.Information.LoopTrace.C A B) • 1
-/
#guard_msgs in
#check ObeliskV6.Analysis.Information.LoopTrace.nu_zero_iff

/--
info: 'ObeliskV6.Analysis.Information.LoopTrace.commutator_blind' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Information.LoopTrace.commutator_blind

/--
info: ObeliskV6.Analysis.Information.LoopTrace.commutator_blind.{u_1} {r : Type u_1} [Fintype r] (A B : Matrix r r ℂ) :
  ObeliskV6.Analysis.Information.LoopTrace.C A (-B) = -ObeliskV6.Analysis.Information.LoopTrace.C A B ∧
    A * -B * (A * -B) = A * B * (A * B)
-/
#guard_msgs in
#check ObeliskV6.Analysis.Information.LoopTrace.commutator_blind
