import ObeliskV6.Analysis.BetheN

/-! # Guard entries for `ObeliskV6.Analysis.BetheN`. See `Guardrails.lean` for the rules. -/

set_option pp.funBinderTypes true
set_option pp.coercions.types true

/-! ## The Bethe permanent of an n × n matrix: existence, support, relabelling — `ObeliskV6/Analysis/BetheN.lean` -/

/--
info: def ObeliskV6.Analysis.Bethe.betaN.{u_1} : {ι : Type u_1} → [Fintype ι] → Matrix ι ι ℝ → Matrix ι ι ℝ → ℝ :=
fun {ι : Type u_1} [Fintype ι] (A X : Matrix ι ι ℝ) => ∑ i : ι, ∑ j : ι, ObeliskV6.Analysis.Bethe.term (A i j) (X i j)
-/
#guard_msgs in
#print ObeliskV6.Analysis.Bethe.betaN

/--
info: def ObeliskV6.Analysis.Bethe.Feasible.{u_1} : {ι : Type u_1} →
  [Fintype ι] → [DecidableEq ι] → Matrix ι ι ℝ → Matrix ι ι ℝ → Prop :=
fun {ι : Type u_1} [Fintype ι] [DecidableEq ι] (A X : Matrix ι ι ℝ) =>
  X ∈ doublyStochastic ℝ ι ∧ ∀ (i j : ι), A i j = 0 → X i j = 0
-/
#guard_msgs in
#print ObeliskV6.Analysis.Bethe.Feasible

/--
info: def ObeliskV6.Analysis.Bethe.betheSet.{u_1} : {ι : Type u_1} → [Fintype ι] → [DecidableEq ι] → Matrix ι ι ℝ → Set ℝ :=
fun {ι : Type u_1} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℝ) =>
  {y : ℝ |
    ∃ (X : Matrix ι ι ℝ), ObeliskV6.Analysis.Bethe.Feasible A X ∧ y = Real.exp (ObeliskV6.Analysis.Bethe.betaN A X)}
-/
#guard_msgs in
#print ObeliskV6.Analysis.Bethe.betheSet

/--
info: def ObeliskV6.Analysis.Bethe.bethe.{u_1} : {ι : Type u_1} → [Fintype ι] → [DecidableEq ι] → Matrix ι ι ℝ → ℝ :=
fun {ι : Type u_1} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℝ) => sSup (ObeliskV6.Analysis.Bethe.betheSet A)
-/
#guard_msgs in
#print ObeliskV6.Analysis.Bethe.bethe

/--
info: 'ObeliskV6.Analysis.Bethe.term_zero_right' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Bethe.term_zero_right

/--
info: ObeliskV6.Analysis.Bethe.term_zero_right (a : ℝ) : ObeliskV6.Analysis.Bethe.term a 0 = 0
-/
#guard_msgs in
#check ObeliskV6.Analysis.Bethe.term_zero_right

/--
info: 'ObeliskV6.Analysis.Bethe.continuous_term' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Bethe.continuous_term

/--
info: ObeliskV6.Analysis.Bethe.continuous_term (a : ℝ) : Continuous (ObeliskV6.Analysis.Bethe.term a)
-/
#guard_msgs in
#check ObeliskV6.Analysis.Bethe.continuous_term

/--
info: 'ObeliskV6.Analysis.Bethe.continuous_betaN' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Bethe.continuous_betaN

/--
info: ObeliskV6.Analysis.Bethe.continuous_betaN.{u_1} {ι : Type u_1} [Fintype ι] (A : Matrix ι ι ℝ) :
  Continuous (ObeliskV6.Analysis.Bethe.betaN A)
-/
#guard_msgs in
#check ObeliskV6.Analysis.Bethe.continuous_betaN

/--
info: 'ObeliskV6.Analysis.Bethe.isCompact_doublyStochastic' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Bethe.isCompact_doublyStochastic

/--
info: ObeliskV6.Analysis.Bethe.isCompact_doublyStochastic.{u_1} {ι : Type u_1} [Fintype ι] [DecidableEq ι] :
  IsCompact (↑(doublyStochastic ℝ ι) : Set (Matrix ι ι ℝ))
-/
#guard_msgs in
#check ObeliskV6.Analysis.Bethe.isCompact_doublyStochastic

/--
info: 'ObeliskV6.Analysis.Bethe.isCompact_feasible' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Bethe.isCompact_feasible

/--
info: ObeliskV6.Analysis.Bethe.isCompact_feasible.{u_1} {ι : Type u_1} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℝ) :
  IsCompact {X : Matrix ι ι ℝ | ObeliskV6.Analysis.Bethe.Feasible A X}
-/
#guard_msgs in
#check ObeliskV6.Analysis.Bethe.isCompact_feasible

/--
info: 'ObeliskV6.Analysis.Bethe.bethe_isGreatest' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Bethe.bethe_isGreatest

/--
info: ObeliskV6.Analysis.Bethe.bethe_isGreatest.{u_1} {ι : Type u_1} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℝ)
  (h : ∃ (X : Matrix ι ι ℝ), ObeliskV6.Analysis.Bethe.Feasible A X) :
  IsGreatest (ObeliskV6.Analysis.Bethe.betheSet A) (ObeliskV6.Analysis.Bethe.bethe A)
-/
#guard_msgs in
#check ObeliskV6.Analysis.Bethe.bethe_isGreatest

/--
info: def ObeliskV6.Analysis.Bethe.InM.{u_1} : {ι : Type u_1} → Matrix ι ι ℝ → ι → ι → Prop :=
fun {ι : Type u_1} (A : Matrix ι ι ℝ) (i j : ι) =>
  ∃ (σ : Equiv.Perm ι), (σ : ι → ι) i = j ∧ ∀ (k : ι), A k ((σ : ι → ι) k) ≠ 0
-/
#guard_msgs in
#print ObeliskV6.Analysis.Bethe.InM

/--
info: 'ObeliskV6.Analysis.Bethe.InM.ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Bethe.InM.ne_zero

/--
info: ObeliskV6.Analysis.Bethe.InM.ne_zero.{u_1} {ι : Type u_1} {A : Matrix ι ι ℝ} {i j : ι}
  (h : ObeliskV6.Analysis.Bethe.InM A i j) : A i j ≠ 0
-/
#guard_msgs in
#check ObeliskV6.Analysis.Bethe.InM.ne_zero

/--
info: 'ObeliskV6.Analysis.Bethe.entry_eq_sum_of_ds' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Bethe.entry_eq_sum_of_ds

/--
info: ObeliskV6.Analysis.Bethe.entry_eq_sum_of_ds.{u_1} {ι : Type u_1} [Fintype ι] [DecidableEq ι] {X : Matrix ι ι ℝ}
  (hX : X ∈ doublyStochastic ℝ ι) :
  ∃ (w : Equiv.Perm ι → ℝ),
    (∀ (σ : Equiv.Perm ι), 0 ≤ w σ) ∧ ∀ (a b : ι), X a b = ∑ σ : Equiv.Perm ι, w σ * if (σ : ι → ι) a = b then 1 else 0
-/
#guard_msgs in
#check ObeliskV6.Analysis.Bethe.entry_eq_sum_of_ds

/--
info: 'ObeliskV6.Analysis.Bethe.support_lemma' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Bethe.support_lemma

/--
info: ObeliskV6.Analysis.Bethe.support_lemma.{u_1} {ι : Type u_1} [Fintype ι] [DecidableEq ι] {A X : Matrix ι ι ℝ}
  (hX : ObeliskV6.Analysis.Bethe.Feasible A X) {i j : ι} (hij : X i j ≠ 0) : ObeliskV6.Analysis.Bethe.InM A i j
-/
#guard_msgs in
#check ObeliskV6.Analysis.Bethe.support_lemma

/--
info: def ObeliskV6.Analysis.Bethe.del.{u_1} : {ι : Type u_1} → Matrix ι ι ℝ → Matrix ι ι ℝ :=
fun {ι : Type u_1} (A : Matrix ι ι ℝ) (i j : ι) => if ObeliskV6.Analysis.Bethe.InM A i j then A i j else 0
-/
#guard_msgs in
#print ObeliskV6.Analysis.Bethe.del

/--
info: 'ObeliskV6.Analysis.Bethe.del_apply_of_InM' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Bethe.del_apply_of_InM

/--
info: ObeliskV6.Analysis.Bethe.del_apply_of_InM.{u_1} {ι : Type u_1} {A : Matrix ι ι ℝ} {i j : ι}
  (h : ObeliskV6.Analysis.Bethe.InM A i j) : ObeliskV6.Analysis.Bethe.del A i j = A i j
-/
#guard_msgs in
#check ObeliskV6.Analysis.Bethe.del_apply_of_InM

/--
info: 'ObeliskV6.Analysis.Bethe.del_apply_of_not_InM' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Bethe.del_apply_of_not_InM

/--
info: ObeliskV6.Analysis.Bethe.del_apply_of_not_InM.{u_1} {ι : Type u_1} {A : Matrix ι ι ℝ} {i j : ι}
  (h : ¬ObeliskV6.Analysis.Bethe.InM A i j) : ObeliskV6.Analysis.Bethe.del A i j = 0
-/
#guard_msgs in
#check ObeliskV6.Analysis.Bethe.del_apply_of_not_InM

/--
info: 'ObeliskV6.Analysis.Bethe.del_eq_zero_of_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Bethe.del_eq_zero_of_eq_zero

/--
info: ObeliskV6.Analysis.Bethe.del_eq_zero_of_eq_zero.{u_1} {ι : Type u_1} {A : Matrix ι ι ℝ} {i j : ι} (h : A i j = 0) :
  ObeliskV6.Analysis.Bethe.del A i j = 0
-/
#guard_msgs in
#check ObeliskV6.Analysis.Bethe.del_eq_zero_of_eq_zero

/--
info: 'ObeliskV6.Analysis.Bethe.permanent_del' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Bethe.permanent_del

/--
info: ObeliskV6.Analysis.Bethe.permanent_del.{u_1} {ι : Type u_1} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℝ) :
  (ObeliskV6.Analysis.Bethe.del A).permanent = A.permanent
-/
#guard_msgs in
#check ObeliskV6.Analysis.Bethe.permanent_del

/--
info: 'ObeliskV6.Analysis.Bethe.feasible_del_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Bethe.feasible_del_iff

/--
info: ObeliskV6.Analysis.Bethe.feasible_del_iff.{u_1} {ι : Type u_1} [Fintype ι] [DecidableEq ι] {A X : Matrix ι ι ℝ} :
  ObeliskV6.Analysis.Bethe.Feasible (ObeliskV6.Analysis.Bethe.del A) X ↔ ObeliskV6.Analysis.Bethe.Feasible A X
-/
#guard_msgs in
#check ObeliskV6.Analysis.Bethe.feasible_del_iff

/--
info: 'ObeliskV6.Analysis.Bethe.betaN_del' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Bethe.betaN_del

/--
info: ObeliskV6.Analysis.Bethe.betaN_del.{u_1} {ι : Type u_1} [Fintype ι] [DecidableEq ι] {A X : Matrix ι ι ℝ}
  (hX : ObeliskV6.Analysis.Bethe.Feasible A X) :
  ObeliskV6.Analysis.Bethe.betaN (ObeliskV6.Analysis.Bethe.del A) X = ObeliskV6.Analysis.Bethe.betaN A X
-/
#guard_msgs in
#check ObeliskV6.Analysis.Bethe.betaN_del

/--
info: 'ObeliskV6.Analysis.Bethe.betheSet_del' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Bethe.betheSet_del

/--
info: ObeliskV6.Analysis.Bethe.betheSet_del.{u_1} {ι : Type u_1} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℝ) :
  ObeliskV6.Analysis.Bethe.betheSet (ObeliskV6.Analysis.Bethe.del A) = ObeliskV6.Analysis.Bethe.betheSet A
-/
#guard_msgs in
#check ObeliskV6.Analysis.Bethe.betheSet_del

/--
info: 'ObeliskV6.Analysis.Bethe.bethe_del' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Bethe.bethe_del

/--
info: ObeliskV6.Analysis.Bethe.bethe_del.{u_1} {ι : Type u_1} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℝ) :
  ObeliskV6.Analysis.Bethe.bethe (ObeliskV6.Analysis.Bethe.del A) = ObeliskV6.Analysis.Bethe.bethe A
-/
#guard_msgs in
#check ObeliskV6.Analysis.Bethe.bethe_del

/--
info: 'ObeliskV6.Analysis.Bethe.permanent_submatrix_equiv' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Bethe.permanent_submatrix_equiv

/--
info: ObeliskV6.Analysis.Bethe.permanent_submatrix_equiv.{u_1, u_2} {ι : Type u_1} [Fintype ι] [DecidableEq ι] {κ : Type u_2}
  [Fintype κ] [DecidableEq κ] (A : Matrix ι ι ℝ) (e₁ e₂ : κ ≃ ι) :
  (A.submatrix (⇑e₁ : κ → ι) (⇑e₂ : κ → ι)).permanent = A.permanent
-/
#guard_msgs in
#check ObeliskV6.Analysis.Bethe.permanent_submatrix_equiv

/--
info: 'ObeliskV6.Analysis.Bethe.ds_submatrix' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Bethe.ds_submatrix

/--
info: ObeliskV6.Analysis.Bethe.ds_submatrix.{u_1, u_2} {ι : Type u_1} [Fintype ι] [DecidableEq ι] {κ : Type u_2} [Fintype κ]
  [DecidableEq κ] {X : Matrix ι ι ℝ} (hX : X ∈ doublyStochastic ℝ ι) (e₁ e₂ : κ ≃ ι) :
  X.submatrix (⇑e₁ : κ → ι) (⇑e₂ : κ → ι) ∈ doublyStochastic ℝ κ
-/
#guard_msgs in
#check ObeliskV6.Analysis.Bethe.ds_submatrix

/--
info: 'ObeliskV6.Analysis.Bethe.feasible_submatrix' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Bethe.feasible_submatrix

/--
info: ObeliskV6.Analysis.Bethe.feasible_submatrix.{u_1, u_2} {ι : Type u_1} [Fintype ι] [DecidableEq ι] {κ : Type u_2}
  [Fintype κ] [DecidableEq κ] {A X : Matrix ι ι ℝ} (hX : ObeliskV6.Analysis.Bethe.Feasible A X) (e₁ e₂ : κ ≃ ι) :
  ObeliskV6.Analysis.Bethe.Feasible (A.submatrix (⇑e₁ : κ → ι) (⇑e₂ : κ → ι)) (X.submatrix (⇑e₁ : κ → ι) (⇑e₂ : κ → ι))
-/
#guard_msgs in
#check ObeliskV6.Analysis.Bethe.feasible_submatrix

/--
info: 'ObeliskV6.Analysis.Bethe.betaN_submatrix' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Bethe.betaN_submatrix

/--
info: ObeliskV6.Analysis.Bethe.betaN_submatrix.{u_1, u_2} {ι : Type u_1} [Fintype ι] {κ : Type u_2} [Fintype κ]
  (A X : Matrix ι ι ℝ) (e₁ e₂ : κ ≃ ι) :
  ObeliskV6.Analysis.Bethe.betaN (A.submatrix (⇑e₁ : κ → ι) (⇑e₂ : κ → ι)) (X.submatrix (⇑e₁ : κ → ι) (⇑e₂ : κ → ι)) =
    ObeliskV6.Analysis.Bethe.betaN A X
-/
#guard_msgs in
#check ObeliskV6.Analysis.Bethe.betaN_submatrix

/--
info: 'ObeliskV6.Analysis.Bethe.betheSet_submatrix_equiv' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Bethe.betheSet_submatrix_equiv

/--
info: ObeliskV6.Analysis.Bethe.betheSet_submatrix_equiv.{u_1, u_2} {ι : Type u_1} [Fintype ι] [DecidableEq ι] {κ : Type u_2}
  [Fintype κ] [DecidableEq κ] (A : Matrix ι ι ℝ) (e₁ e₂ : κ ≃ ι) :
  ObeliskV6.Analysis.Bethe.betheSet (A.submatrix (⇑e₁ : κ → ι) (⇑e₂ : κ → ι)) = ObeliskV6.Analysis.Bethe.betheSet A
-/
#guard_msgs in
#check ObeliskV6.Analysis.Bethe.betheSet_submatrix_equiv

/--
info: 'ObeliskV6.Analysis.Bethe.bethe_submatrix_equiv' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Bethe.bethe_submatrix_equiv

/--
info: ObeliskV6.Analysis.Bethe.bethe_submatrix_equiv.{u_1, u_2} {ι : Type u_1} [Fintype ι] [DecidableEq ι] {κ : Type u_2}
  [Fintype κ] [DecidableEq κ] (A : Matrix ι ι ℝ) (e₁ e₂ : κ ≃ ι) :
  ObeliskV6.Analysis.Bethe.bethe (A.submatrix (⇑e₁ : κ → ι) (⇑e₂ : κ → ι)) = ObeliskV6.Analysis.Bethe.bethe A
-/
#guard_msgs in
#check ObeliskV6.Analysis.Bethe.bethe_submatrix_equiv
