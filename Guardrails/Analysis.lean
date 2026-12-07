import ObeliskV6.Analysis.Bethe
import ObeliskV6.Analysis.BetheN
import ObeliskV6.Analysis.BetheBlock
import ObeliskV6.Analysis.BetheCycle

/-! # Guardrails for the layer `Analysis`. See `Guardrails.lean` for the rules. -/

set_option pp.funBinderTypes true
set_option pp.coercions.types true

/-! ## Bethe permanent of 2×2 blocks, and the block angle — `ObeliskV6/Analysis/Bethe.lean` -/

/--
info: def ObeliskV6.Analysis.Bethe.term : ℝ → ℝ → ℝ :=
fun (a x : ℝ) => x * Real.log (a / x) + (1 - x) * Real.log (1 - x)
-/
#guard_msgs in
#print ObeliskV6.Analysis.Bethe.term

/--
info: def ObeliskV6.Analysis.Bethe.beta : Matrix (Fin 2) (Fin 2) ℝ → Matrix (Fin 2) (Fin 2) ℝ → ℝ :=
fun (A X : Matrix (Fin 2) (Fin 2) ℝ) => ∑ i : Fin 2, ∑ j : Fin 2, ObeliskV6.Analysis.Bethe.term (A i j) (X i j)
-/
#guard_msgs in
#print ObeliskV6.Analysis.Bethe.beta

/--
info: def ObeliskV6.Analysis.Bethe.DS2 : Matrix (Fin 2) (Fin 2) ℝ → Prop :=
fun (X : Matrix (Fin 2) (Fin 2) ℝ) =>
  (∀ (i j : Fin 2), 0 ≤ X i j) ∧ (∀ (i : Fin 2), ∑ j : Fin 2, X i j = 1) ∧ ∀ (j : Fin 2), ∑ i : Fin 2, X i j = 1
-/
#guard_msgs in
#print ObeliskV6.Analysis.Bethe.DS2

/--
info: 'ObeliskV6.Analysis.Bethe.mul_log_div' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Bethe.mul_log_div

/--
info: ObeliskV6.Analysis.Bethe.mul_log_div (a x : ℝ) (ha : a ≠ 0) : x * Real.log (a / x) = x * Real.log a - x * Real.log x
-/
#guard_msgs in
#check ObeliskV6.Analysis.Bethe.mul_log_div

/--
info: 'ObeliskV6.Analysis.Bethe.ds2_form' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Bethe.ds2_form

/--
info: ObeliskV6.Analysis.Bethe.ds2_form {X : Matrix (Fin 2) (Fin 2) ℝ} (h : ObeliskV6.Analysis.Bethe.DS2 X) :
  X 0 1 = 1 - X 0 0 ∧ X 1 0 = 1 - X 0 0 ∧ X 1 1 = X 0 0
-/
#guard_msgs in
#check ObeliskV6.Analysis.Bethe.ds2_form

/--
info: 'ObeliskV6.Analysis.Bethe.beta_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Bethe.beta_eq

/--
info: ObeliskV6.Analysis.Bethe.beta_eq (A X : Matrix (Fin 2) (Fin 2) ℝ) (hA : ∀ (i j : Fin 2), 0 < A i j)
  (hX : ObeliskV6.Analysis.Bethe.DS2 X) :
  ObeliskV6.Analysis.Bethe.beta A X = X 0 0 * Real.log (A 0 0 * A 1 1) + (1 - X 0 0) * Real.log (A 0 1 * A 1 0)
-/
#guard_msgs in
#check ObeliskV6.Analysis.Bethe.beta_eq

/--
info: 'ObeliskV6.Analysis.Bethe.ds2_one' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Bethe.ds2_one

/--
info: ObeliskV6.Analysis.Bethe.ds2_one : ObeliskV6.Analysis.Bethe.DS2 1
-/
#guard_msgs in
#check ObeliskV6.Analysis.Bethe.ds2_one

/--
info: def ObeliskV6.Analysis.Bethe.swapM : Matrix (Fin 2) (Fin 2) ℝ :=
!![0, 1; 1, 0]
-/
#guard_msgs in
#print ObeliskV6.Analysis.Bethe.swapM

/--
info: 'ObeliskV6.Analysis.Bethe.ds2_swap' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Bethe.ds2_swap

/--
info: ObeliskV6.Analysis.Bethe.ds2_swap : ObeliskV6.Analysis.Bethe.DS2 ObeliskV6.Analysis.Bethe.swapM
-/
#guard_msgs in
#check ObeliskV6.Analysis.Bethe.ds2_swap

/--
info: 'ObeliskV6.Analysis.Bethe.bethe_two' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Bethe.bethe_two

/--
info: ObeliskV6.Analysis.Bethe.bethe_two (A : Matrix (Fin 2) (Fin 2) ℝ) (hA : ∀ (i j : Fin 2), 0 < A i j) :
  IsGreatest
    {y : ℝ |
      ∃ (X : Matrix (Fin 2) (Fin 2) ℝ),
        ObeliskV6.Analysis.Bethe.DS2 X ∧ y = Real.exp (ObeliskV6.Analysis.Bethe.beta A X)}
    (max (A 0 0 * A 1 1) (A 0 1 * A 1 0))
-/
#guard_msgs in
#check ObeliskV6.Analysis.Bethe.bethe_two

/--
info: 'ObeliskV6.Analysis.Bethe.ratio_le_two' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Bethe.ratio_le_two

/--
info: ObeliskV6.Analysis.Bethe.ratio_le_two (U V : ℝ) (hU : 0 < U) (_hV : 0 < V) : (U + V) / max U V ≤ 2
-/
#guard_msgs in
#check ObeliskV6.Analysis.Bethe.ratio_le_two

/--
info: 'ObeliskV6.Analysis.Bethe.ratio_eq_two_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Bethe.ratio_eq_two_iff

/--
info: ObeliskV6.Analysis.Bethe.ratio_eq_two_iff (U V : ℝ) (hU : 0 < U) (hV : 0 < V) : (U + V) / max U V = 2 ↔ U = V
-/
#guard_msgs in
#check ObeliskV6.Analysis.Bethe.ratio_eq_two_iff

/--
info: 'ObeliskV6.Analysis.Bethe.sym_block_gap' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Bethe.sym_block_gap

/--
info: ObeliskV6.Analysis.Bethe.sym_block_gap (D r θ : ℝ) :
  (D + r * Real.cos θ) * (D - r * Real.cos θ) - r * Real.sin θ * (r * Real.sin θ) = D ^ 2 - r ^ 2
-/
#guard_msgs in
#check ObeliskV6.Analysis.Bethe.sym_block_gap

/--
info: def ObeliskV6.Analysis.Bethe.wt : {n : ℕ} → Matrix (Fin n) (Fin n) ℝ → Equiv.Perm (Fin n) → ℝ :=
fun {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (σ : Equiv.Perm (Fin n)) => ∏ r : Fin n, A r ((σ : Fin n → Fin n) r)
-/
#guard_msgs in
#print ObeliskV6.Analysis.Bethe.wt

/--
info: 'ObeliskV6.Analysis.Bethe.prod_split' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Bethe.prod_split

/--
info: ObeliskV6.Analysis.Bethe.prod_split {n : ℕ} (f : Fin n → ℝ) {i i' : Fin n} (h : i ≠ i') :
  ∏ r : Fin n, f r = f i * (f i' * ∏ r ∈ (Finset.univ.erase i).erase i', f r)
-/
#guard_msgs in
#check ObeliskV6.Analysis.Bethe.prod_split

/--
info: 'ObeliskV6.Analysis.Bethe.wt_swap' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Bethe.wt_swap

/--
info: ObeliskV6.Analysis.Bethe.wt_swap {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) {i i' j j' : Fin n} (h : i ≠ i')
  (σ : Equiv.Perm (Fin n)) (hi : (σ : Fin n → Fin n) i = j) (hi' : (σ : Fin n → Fin n) i' = j') :
  ObeliskV6.Analysis.Bethe.wt A (σ * Equiv.swap i i') * (A i j * A i' j') =
    ObeliskV6.Analysis.Bethe.wt A σ * (A i j' * A i' j)
-/
#guard_msgs in
#check ObeliskV6.Analysis.Bethe.wt_swap

/--
info: 'ObeliskV6.Analysis.Bethe.mass_swap' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Bethe.mass_swap

/--
info: ObeliskV6.Analysis.Bethe.mass_swap {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) {i i' j j' : Fin n} (h : i ≠ i') :
  (∑ σ : Equiv.Perm (Fin n) with (σ : Fin n → Fin n) i = j' ∧ (σ : Fin n → Fin n) i' = j,
        ObeliskV6.Analysis.Bethe.wt A σ) *
      (A i j * A i' j') =
    (∑ σ : Equiv.Perm (Fin n) with (σ : Fin n → Fin n) i = j ∧ (σ : Fin n → Fin n) i' = j',
        ObeliskV6.Analysis.Bethe.wt A σ) *
      (A i j' * A i' j)
-/
#guard_msgs in
#check ObeliskV6.Analysis.Bethe.mass_swap

/--
info: 'ObeliskV6.Analysis.Bethe.marginal_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Bethe.marginal_bound

/--
info: ObeliskV6.Analysis.Bethe.marginal_bound {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (hA : ∀ (a b : Fin n), 0 ≤ A a b)
  {i i' j j' : Fin n} (h : i ≠ i') :
  ∑ σ : Equiv.Perm (Fin n) with (σ : Fin n → Fin n) i = j, ObeliskV6.Analysis.Bethe.wt A σ ≤
    ∑ σ : Equiv.Perm (Fin n) with (σ : Fin n → Fin n) i = j ∧ (σ : Fin n → Fin n) i' = j',
        ObeliskV6.Analysis.Bethe.wt A σ +
      ∑ σ : Equiv.Perm (Fin n) with (σ : Fin n → Fin n) i' ≠ j ∧ (σ : Fin n → Fin n) i' ≠ j',
        ObeliskV6.Analysis.Bethe.wt A σ
-/
#guard_msgs in
#check ObeliskV6.Analysis.Bethe.marginal_bound

/--
info: 'ObeliskV6.Analysis.Bethe.angle_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Bethe.angle_bound

/--
info: ObeliskV6.Analysis.Bethe.angle_bound {U V mI mII ρ : ℝ} (hU : 0 < U) (hV : 0 < V) (hρ : ρ < 1 / 6)
  (hI : 1 / 2 - 3 * ρ ≤ mI) (hI' : mI ≤ 1 / 2 + ρ) (hII : 1 / 2 - 3 * ρ ≤ mII) (hII' : mII ≤ 1 / 2 + ρ)
  (hrel : mII * U = mI * V) : (1 - 6 * ρ) / (1 + 2 * ρ) ≤ min U V / max U V
-/
#guard_msgs in
#check ObeliskV6.Analysis.Bethe.angle_bound

/--
info: 'ObeliskV6.Analysis.Bethe.cycle_beta' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Bethe.cycle_beta

/--
info: ObeliskV6.Analysis.Bethe.cycle_beta (k : ℕ) (a b : Fin k → ℝ) (ha : ∀ (i : Fin k), 0 < a i)
  (hb : ∀ (i : Fin k), 0 < b i) (x : ℝ) :
  ∑ i : Fin k, (ObeliskV6.Analysis.Bethe.term (a i) x + ObeliskV6.Analysis.Bethe.term (b i) (1 - x)) =
    x * ∑ i : Fin k, Real.log (a i) + (1 - x) * ∑ i : Fin k, Real.log (b i)
-/
#guard_msgs in
#check ObeliskV6.Analysis.Bethe.cycle_beta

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

/-! ## Block-diagonal sums, and Theorem A (if) — `ObeliskV6/Analysis/BetheBlock.lean` -/

/--
info: 'ObeliskV6.Analysis.Bethe.permanent_blockDiagonal' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Bethe.permanent_blockDiagonal

/--
info: ObeliskV6.Analysis.Bethe.permanent_blockDiagonal.{u_1, u_2} {m : Type u_1} {o : Type u_2} [Fintype m] [DecidableEq m]
  [Fintype o] [DecidableEq o] (M : o → Matrix m m ℝ) : (Matrix.blockDiagonal M).permanent = ∏ k : o, (M k).permanent
-/
#guard_msgs in
#check ObeliskV6.Analysis.Bethe.permanent_blockDiagonal

/--
info: def ObeliskV6.Analysis.Bethe.blockOf.{u_1, u_2} : {m : Type u_1} →
  {o : Type u_2} → Matrix (m × o) (m × o) ℝ → o → Matrix m m ℝ :=
fun {m : Type u_1} {o : Type u_2} (X : Matrix (m × o) (m × o) ℝ) (k : o) (a b : m) => X (a, k) (b, k)
-/
#guard_msgs in
#print ObeliskV6.Analysis.Bethe.blockOf

/--
info: 'ObeliskV6.Analysis.Bethe.betaN_blockDiagonal' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Bethe.betaN_blockDiagonal

/--
info: ObeliskV6.Analysis.Bethe.betaN_blockDiagonal.{u_1, u_2} {m : Type u_1} {o : Type u_2} [Fintype m] [Fintype o]
  [DecidableEq o] (M : o → Matrix m m ℝ) (X : Matrix (m × o) (m × o) ℝ)
  (hX : ∀ (a b : m) (k k' : o), k ≠ k' → X (a, k) (b, k') = 0) :
  ObeliskV6.Analysis.Bethe.betaN (Matrix.blockDiagonal M) X =
    ∑ k : o, ObeliskV6.Analysis.Bethe.betaN (M k) (ObeliskV6.Analysis.Bethe.blockOf X k)
-/
#guard_msgs in
#check ObeliskV6.Analysis.Bethe.betaN_blockDiagonal

/--
info: 'ObeliskV6.Analysis.Bethe.sum_row_block' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Bethe.sum_row_block

/--
info: ObeliskV6.Analysis.Bethe.sum_row_block.{u_1, u_2} {m : Type u_1} {o : Type u_2} [Fintype m] [Fintype o]
  (X : Matrix (m × o) (m × o) ℝ) (hX : ∀ (a b : m) (k k' : o), k ≠ k' → X (a, k) (b, k') = 0) (a : m) (k : o) :
  ∑ y : m × o, X (a, k) y = ∑ b : m, X (a, k) (b, k)
-/
#guard_msgs in
#check ObeliskV6.Analysis.Bethe.sum_row_block

/--
info: 'ObeliskV6.Analysis.Bethe.sum_col_block' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Bethe.sum_col_block

/--
info: ObeliskV6.Analysis.Bethe.sum_col_block.{u_1, u_2} {m : Type u_1} {o : Type u_2} [Fintype m] [Fintype o]
  (X : Matrix (m × o) (m × o) ℝ) (hX : ∀ (a b : m) (k k' : o), k ≠ k' → X (a, k) (b, k') = 0) (b : m) (k : o) :
  ∑ x : m × o, X x (b, k) = ∑ a : m, X (a, k) (b, k)
-/
#guard_msgs in
#check ObeliskV6.Analysis.Bethe.sum_col_block

/--
info: 'ObeliskV6.Analysis.Bethe.feasible_block' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Bethe.feasible_block

/--
info: ObeliskV6.Analysis.Bethe.feasible_block.{u_1, u_2} {m : Type u_1} {o : Type u_2} [Fintype m] [DecidableEq m] [Fintype o]
  [DecidableEq o] {M : o → Matrix m m ℝ} {X : Matrix (m × o) (m × o) ℝ}
  (hX : ObeliskV6.Analysis.Bethe.Feasible (Matrix.blockDiagonal M) X) :
  (∀ (a b : m) (k k' : o), k ≠ k' → X (a, k) (b, k') = 0) ∧
    ∀ (k : o), ObeliskV6.Analysis.Bethe.Feasible (M k) (ObeliskV6.Analysis.Bethe.blockOf X k)
-/
#guard_msgs in
#check ObeliskV6.Analysis.Bethe.feasible_block

/--
info: 'ObeliskV6.Analysis.Bethe.feasible_blockDiagonal' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Bethe.feasible_blockDiagonal

/--
info: ObeliskV6.Analysis.Bethe.feasible_blockDiagonal.{u_1, u_2} {m : Type u_1} {o : Type u_2} [Fintype m] [DecidableEq m]
  [Fintype o] [DecidableEq o] {M Y : o → Matrix m m ℝ} (hY : ∀ (k : o), ObeliskV6.Analysis.Bethe.Feasible (M k) (Y k)) :
  ObeliskV6.Analysis.Bethe.Feasible (Matrix.blockDiagonal M) (Matrix.blockDiagonal Y)
-/
#guard_msgs in
#check ObeliskV6.Analysis.Bethe.feasible_blockDiagonal

/--
info: 'ObeliskV6.Analysis.Bethe.isGreatest_blockDiagonal' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Bethe.isGreatest_blockDiagonal

/--
info: ObeliskV6.Analysis.Bethe.isGreatest_blockDiagonal.{u_1, u_2} {m : Type u_1} {o : Type u_2} [Fintype m] [DecidableEq m]
  [Fintype o] [DecidableEq o] (M : o → Matrix m m ℝ) (v : o → ℝ)
  (hv : ∀ (k : o), IsGreatest (ObeliskV6.Analysis.Bethe.betheSet (M k)) (v k)) :
  IsGreatest (ObeliskV6.Analysis.Bethe.betheSet (Matrix.blockDiagonal M)) (∏ k : o, v k)
-/
#guard_msgs in
#check ObeliskV6.Analysis.Bethe.isGreatest_blockDiagonal

/--
info: 'ObeliskV6.Analysis.Bethe.bethe_blockDiagonal' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Bethe.bethe_blockDiagonal

/--
info: ObeliskV6.Analysis.Bethe.bethe_blockDiagonal.{u_1, u_2} {m : Type u_1} {o : Type u_2} [Fintype m] [DecidableEq m]
  [Fintype o] [DecidableEq o] (M : o → Matrix m m ℝ)
  (h : ∀ (k : o), ∃ (X : Matrix m m ℝ), ObeliskV6.Analysis.Bethe.Feasible (M k) X) :
  ObeliskV6.Analysis.Bethe.bethe (Matrix.blockDiagonal M) = ∏ k : o, ObeliskV6.Analysis.Bethe.bethe (M k)
-/
#guard_msgs in
#check ObeliskV6.Analysis.Bethe.bethe_blockDiagonal

/--
info: 'ObeliskV6.Analysis.Bethe.permanent_fin_two' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Bethe.permanent_fin_two

/--
info: ObeliskV6.Analysis.Bethe.permanent_fin_two (B : Matrix (Fin 2) (Fin 2) ℝ) : B.permanent = B 0 0 * B 1 1 + B 0 1 * B 1 0
-/
#guard_msgs in
#check ObeliskV6.Analysis.Bethe.permanent_fin_two

/--
info: 'ObeliskV6.Analysis.Bethe.feasible_two_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Bethe.feasible_two_iff

/--
info: ObeliskV6.Analysis.Bethe.feasible_two_iff {B X : Matrix (Fin 2) (Fin 2) ℝ} (hB : ∀ (i j : Fin 2), 0 < B i j) :
  ObeliskV6.Analysis.Bethe.Feasible B X ↔ ObeliskV6.Analysis.Bethe.DS2 X
-/
#guard_msgs in
#check ObeliskV6.Analysis.Bethe.feasible_two_iff

/--
info: 'ObeliskV6.Analysis.Bethe.isGreatest_two' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Bethe.isGreatest_two

/--
info: ObeliskV6.Analysis.Bethe.isGreatest_two (B : Matrix (Fin 2) (Fin 2) ℝ) (hB : ∀ (i j : Fin 2), 0 < B i j) :
  IsGreatest (ObeliskV6.Analysis.Bethe.betheSet B) (max (B 0 0 * B 1 1) (B 0 1 * B 1 0))
-/
#guard_msgs in
#check ObeliskV6.Analysis.Bethe.isGreatest_two

/--
info: def ObeliskV6.Analysis.Bethe.blocks.{u_1} : {ι : Type u_1} →
  {k : ℕ} → Matrix ι ι ℝ → ι ≃ Fin 2 × Fin k → ι ≃ Fin 2 × Fin k → Fin k → Matrix (Fin 2) (Fin 2) ℝ :=
fun {ι : Type u_1} {k : ℕ} (A : Matrix ι ι ℝ) (e₁ e₂ : ι ≃ Fin 2 × Fin k) (t : Fin k) (a b : Fin 2) =>
  A ((e₁.symm : Fin 2 × Fin k → ι) (a, t)) ((e₂.symm : Fin 2 × Fin k → ι) (b, t))
-/
#guard_msgs in
#print ObeliskV6.Analysis.Bethe.blocks

/--
info: 'ObeliskV6.Analysis.Bethe.perm_eq_two_pow_mul_bethe' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Bethe.perm_eq_two_pow_mul_bethe

/--
info: ObeliskV6.Analysis.Bethe.perm_eq_two_pow_mul_bethe.{u_1} {ι : Type u_1} [Fintype ι] [DecidableEq ι] {k : ℕ}
  (A : Matrix ι ι ℝ) (hA : ∀ (i j : ι), 0 ≤ A i j) (e₁ e₂ : ι ≃ Fin 2 × Fin k)
  (hM :
    ∀ (i j : ι), ObeliskV6.Analysis.Bethe.InM A i j ↔ ((e₁ : ι → Fin 2 × Fin k) i).2 = ((e₂ : ι → Fin 2 × Fin k) j).2)
  (hdet :
    ∀ (t : Fin k),
      ObeliskV6.Analysis.Bethe.blocks A e₁ e₂ t 0 0 * ObeliskV6.Analysis.Bethe.blocks A e₁ e₂ t 1 1 =
        ObeliskV6.Analysis.Bethe.blocks A e₁ e₂ t 0 1 * ObeliskV6.Analysis.Bethe.blocks A e₁ e₂ t 1 0) :
  A.permanent = 2 ^ k * ObeliskV6.Analysis.Bethe.bethe A
-/
#guard_msgs in
#check ObeliskV6.Analysis.Bethe.perm_eq_two_pow_mul_bethe

/-! ## The Bethe permanent on a single cycle — `ObeliskV6/Analysis/BetheCycle.lean` -/

/--
info: 'ObeliskV6.Analysis.Bethe.fin_ne_add_one' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Bethe.fin_ne_add_one

/--
info: ObeliskV6.Analysis.Bethe.fin_ne_add_one {m : ℕ} (i : Fin (m + 2)) : i ≠ i + 1
-/
#guard_msgs in
#check ObeliskV6.Analysis.Bethe.fin_ne_add_one

/--
info: 'ObeliskV6.Analysis.Bethe.fin_ne_sub_one' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Bethe.fin_ne_sub_one

/--
info: ObeliskV6.Analysis.Bethe.fin_ne_sub_one {m : ℕ} (j : Fin (m + 2)) : j ≠ j - 1
-/
#guard_msgs in
#check ObeliskV6.Analysis.Bethe.fin_ne_sub_one

/--
info: 'ObeliskV6.Analysis.Bethe.cycle_row' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Bethe.cycle_row

/--
info: ObeliskV6.Analysis.Bethe.cycle_row {m : ℕ} {A X : Matrix (Fin (m + 2)) (Fin (m + 2)) ℝ}
  (hA : ∀ (i j : Fin (m + 2)), A i j ≠ 0 → j = i ∨ j = i + 1) (hX : ObeliskV6.Analysis.Bethe.Feasible A X)
  (f : Fin (m + 2) → ℝ → ℝ) (hf : ∀ (i : Fin (m + 2)), f i 0 = 0) (i : Fin (m + 2)) :
  ∑ j : Fin (m + 2), f j (X i j) = f i (X i i) + f (i + 1) (X i (i + 1))
-/
#guard_msgs in
#check ObeliskV6.Analysis.Bethe.cycle_row

/--
info: 'ObeliskV6.Analysis.Bethe.cycle_col' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Bethe.cycle_col

/--
info: ObeliskV6.Analysis.Bethe.cycle_col {m : ℕ} {A X : Matrix (Fin (m + 2)) (Fin (m + 2)) ℝ}
  (hA : ∀ (i j : Fin (m + 2)), A i j ≠ 0 → j = i ∨ j = i + 1) (hX : ObeliskV6.Analysis.Bethe.Feasible A X)
  (j : Fin (m + 2)) : ∑ i : Fin (m + 2), X i j = X j j + X (j - 1) j
-/
#guard_msgs in
#check ObeliskV6.Analysis.Bethe.cycle_col

/--
info: 'ObeliskV6.Analysis.Bethe.cycle_alternates' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Bethe.cycle_alternates

/--
info: ObeliskV6.Analysis.Bethe.cycle_alternates {m : ℕ} {A X : Matrix (Fin (m + 2)) (Fin (m + 2)) ℝ}
  (hA : ∀ (i j : Fin (m + 2)), A i j ≠ 0 → j = i ∨ j = i + 1) (hX : ObeliskV6.Analysis.Bethe.Feasible A X) :
  0 ≤ X 0 0 ∧ X 0 0 ≤ 1 ∧ ∀ (i : Fin (m + 2)), X i i = X 0 0 ∧ X i (i + 1) = 1 - X 0 0
-/
#guard_msgs in
#check ObeliskV6.Analysis.Bethe.cycle_alternates

/--
info: 'ObeliskV6.Analysis.Bethe.betaN_cycle' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Bethe.betaN_cycle

/--
info: ObeliskV6.Analysis.Bethe.betaN_cycle {m : ℕ} {A X : Matrix (Fin (m + 2)) (Fin (m + 2)) ℝ}
  (hA : ∀ (i j : Fin (m + 2)), A i j ≠ 0 → j = i ∨ j = i + 1) (hX : ObeliskV6.Analysis.Bethe.Feasible A X) :
  ObeliskV6.Analysis.Bethe.betaN A X =
    ∑ i : Fin (m + 2),
      (ObeliskV6.Analysis.Bethe.term (A i i) (X i i) + ObeliskV6.Analysis.Bethe.term (A i (i + 1)) (X i (i + 1)))
-/
#guard_msgs in
#check ObeliskV6.Analysis.Bethe.betaN_cycle

/--
info: 'ObeliskV6.Analysis.Bethe.betaN_cycle_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Bethe.betaN_cycle_eq

/--
info: ObeliskV6.Analysis.Bethe.betaN_cycle_eq {m : ℕ} {A X : Matrix (Fin (m + 2)) (Fin (m + 2)) ℝ}
  (hA : ∀ (i j : Fin (m + 2)), A i j ≠ 0 → j = i ∨ j = i + 1) (ha : ∀ (i : Fin (m + 2)), 0 < A i i)
  (hb : ∀ (i : Fin (m + 2)), 0 < A i (i + 1)) (hX : ObeliskV6.Analysis.Bethe.Feasible A X) :
  ObeliskV6.Analysis.Bethe.betaN A X =
    X 0 0 * Real.log (∏ i : Fin (m + 2), A i i) + (1 - X 0 0) * Real.log (∏ i : Fin (m + 2), A i (i + 1))
-/
#guard_msgs in
#check ObeliskV6.Analysis.Bethe.betaN_cycle_eq

/--
info: 'ObeliskV6.Analysis.Bethe.bethe_cycle' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Bethe.bethe_cycle

/--
info: ObeliskV6.Analysis.Bethe.bethe_cycle {m : ℕ} {A : Matrix (Fin (m + 2)) (Fin (m + 2)) ℝ}
  (hA : ∀ (i j : Fin (m + 2)), A i j ≠ 0 → j = i ∨ j = i + 1) (ha : ∀ (i : Fin (m + 2)), 0 < A i i)
  (hb : ∀ (i : Fin (m + 2)), 0 < A i (i + 1)) :
  IsGreatest (ObeliskV6.Analysis.Bethe.betheSet A) (max (∏ i : Fin (m + 2), A i i) (∏ i : Fin (m + 2), A i (i + 1)))
-/
#guard_msgs in
#check ObeliskV6.Analysis.Bethe.bethe_cycle
