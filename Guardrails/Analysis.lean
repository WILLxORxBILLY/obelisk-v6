import ObeliskV6.Analysis.Bethe
import ObeliskV6.Analysis.BetheN
import ObeliskV6.Analysis.BetheBlock
import ObeliskV6.Analysis.BetheCycle
import ObeliskV6.Analysis.BetheCited
import ObeliskV6.Analysis.FoldBit
import ObeliskV6.Analysis.LogBarrier
import ObeliskV6.Analysis.Substrate.Quadratic
import ObeliskV6.Analysis.Substrate.Form
import ObeliskV6.Analysis.Substrate.FormalReality
import ObeliskV6.Analysis.Substrate.SpinFactor
import ObeliskV6.Analysis.Substrate.Metric
import ObeliskV6.Analysis.Substrate.Spectral
import ObeliskV6.Analysis.Substrate.Setpoints
import ObeliskV6.Analysis.Substrate.Polarity
import ObeliskV6.Analysis.Substrate.Dual
import ObeliskV6.Analysis.Substrate.Circular
import ObeliskV6.Analysis.Substrate.Volumes
import ObeliskV6.Analysis.Substrate.AutDimension
import ObeliskV6.Analysis.Substrate.PrimitivesBridge
import ObeliskV6.Analysis.KrylovPBH
import ObeliskV6.Analysis.Substrate.Necessity
import ObeliskV6.Analysis.Substrate.BoundarySymmetry
import ObeliskV6.Analysis.Substrate.PairingSpace
import ObeliskV6.Analysis.Substrate.PairingMirrors
import ObeliskV6.Analysis.Substrate.PairingOrder
import ObeliskV6.Analysis.Substrate.PairingHalfTurn
import ObeliskV6.Analysis.Substrate.RevolutionVolumes
import ObeliskV6.Analysis.Substrate.PairingInfinite
import ObeliskV6.Analysis.Games.Replicator
import ObeliskV6.Analysis.Information.Shannon
import ObeliskV6.Analysis.Substrate.PairingInvariants
import ObeliskV6.Analysis.Substrate.BoundarySymmetryAverage
import ObeliskV6.Analysis.KrylovPBHSmall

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

/-! ## Cited lemmas as hypotheses, Theorem A (only if) and Theorem B — `ObeliskV6/Analysis/BetheCited.lean` -/

/--
info: def ObeliskV6.Analysis.Bethe.marg : {n : ℕ} → Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ :=
fun {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n) =>
  (∑ σ : Equiv.Perm (Fin n) with (σ : Fin n → Fin n) i = j, ObeliskV6.Analysis.Bethe.wt A σ) /
    ∑ σ : Equiv.Perm (Fin n), ObeliskV6.Analysis.Bethe.wt A σ
-/
#guard_msgs in
#print ObeliskV6.Analysis.Bethe.marg

/--
info: def ObeliskV6.Analysis.Bethe.thr : {n : ℕ} → Matrix (Fin n) (Fin n) ℝ → ℝ → Fin n → Fin n → Prop :=
fun {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (δ : ℝ) (i j : Fin n) =>
  A i j ≠ 0 ∧ |ObeliskV6.Analysis.Bethe.marg A i j - 1 / 2| ≤ δ
-/
#guard_msgs in
#print ObeliskV6.Analysis.Bethe.thr

/--
info: def ObeliskV6.Analysis.Bethe.C4At : {n : ℕ} → (Fin n → Fin n → Prop) → Fin n → Fin n → Fin n → Fin n → Prop :=
fun {n : ℕ} (G : Fin n → Fin n → Prop) (i i' j j' : Fin n) =>
  i ≠ i' ∧
    j ≠ j' ∧
      G i j ∧
        G i j' ∧
          G i' j ∧
            G i' j' ∧ (∀ (b : Fin n), G i b ∨ G i' b → b = j ∨ b = j') ∧ ∀ (a : Fin n), G a j ∨ G a j' → a = i ∨ a = i'
-/
#guard_msgs in
#print ObeliskV6.Analysis.Bethe.C4At

/--
info: def ObeliskV6.Analysis.Bethe.Covered : {n : ℕ} → (Fin n → Fin n → Prop) → Fin n → Prop :=
fun {n : ℕ} (G : Fin n → Fin n → Prop) (i : Fin n) =>
  ∃ (i' : Fin n) (j : Fin n) (j' : Fin n), ObeliskV6.Analysis.Bethe.C4At G i i' j j'
-/
#guard_msgs in
#print ObeliskV6.Analysis.Bethe.Covered

/--
info: def ObeliskV6.Analysis.Bethe.coveredCount : {n : ℕ} → (Fin n → Fin n → Prop) → ℕ :=
fun {n : ℕ} (G : Fin n → Fin n → Prop) => (Finset.filter (ObeliskV6.Analysis.Bethe.Covered G) Finset.univ).card
-/
#guard_msgs in
#print ObeliskV6.Analysis.Bethe.coveredCount

/--
info: def ObeliskV6.Analysis.Bethe.NarangPerkins45 : Prop :=
∀ (α : ℝ),
  0 < α →
    α < 1 →
      ∃ (δ₀ : ℝ),
        0 < δ₀ ∧
          ∀ (δ : ℝ),
            0 < δ →
              δ ≤ δ₀ →
                ∃ (c : ℝ),
                  0 < c ∧
                    c < √2 ∧
                      ∀ (m : ℕ) (A : Matrix (Fin m) (Fin m) ℝ),
                        (∀ (i j : Fin m), 0 ≤ A i j) →
                          0 < A.permanent →
                            (√2 - c) ^ m < A.permanent / ObeliskV6.Analysis.Bethe.bethe A →
                              (1 - α) * (↑m : ℝ) ≤
                                (↑(ObeliskV6.Analysis.Bethe.coveredCount (ObeliskV6.Analysis.Bethe.thr A δ)) : ℝ)
-/
#guard_msgs in
#print ObeliskV6.Analysis.Bethe.NarangPerkins45

/--
info: 'ObeliskV6.Analysis.Bethe.sum_wt_eq_permanent' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Bethe.sum_wt_eq_permanent

/--
info: ObeliskV6.Analysis.Bethe.sum_wt_eq_permanent {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
  ∑ σ : Equiv.Perm (Fin n), ObeliskV6.Analysis.Bethe.wt A σ = A.permanent
-/
#guard_msgs in
#check ObeliskV6.Analysis.Bethe.sum_wt_eq_permanent

/--
info: 'ObeliskV6.Analysis.Bethe.wt_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Bethe.wt_nonneg

/--
info: ObeliskV6.Analysis.Bethe.wt_nonneg {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : ∀ (i j : Fin n), 0 ≤ A i j)
  (σ : Equiv.Perm (Fin n)) : 0 ≤ ObeliskV6.Analysis.Bethe.wt A σ
-/
#guard_msgs in
#check ObeliskV6.Analysis.Bethe.wt_nonneg

/--
info: 'ObeliskV6.Analysis.Bethe.wt_pos_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Bethe.wt_pos_iff

/--
info: ObeliskV6.Analysis.Bethe.wt_pos_iff {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : ∀ (i j : Fin n), 0 ≤ A i j)
  (σ : Equiv.Perm (Fin n)) : 0 < ObeliskV6.Analysis.Bethe.wt A σ ↔ ∀ (k : Fin n), A k ((σ : Fin n → Fin n) k) ≠ 0
-/
#guard_msgs in
#check ObeliskV6.Analysis.Bethe.wt_pos_iff

/--
info: 'ObeliskV6.Analysis.Bethe.marg_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Bethe.marg_nonneg

/--
info: ObeliskV6.Analysis.Bethe.marg_nonneg {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : ∀ (i j : Fin n), 0 ≤ A i j)
  (i j : Fin n) : 0 ≤ ObeliskV6.Analysis.Bethe.marg A i j
-/
#guard_msgs in
#check ObeliskV6.Analysis.Bethe.marg_nonneg

/--
info: 'ObeliskV6.Analysis.Bethe.marg_mul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Bethe.marg_mul

/--
info: ObeliskV6.Analysis.Bethe.marg_mul {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
  (hT : ∑ σ : Equiv.Perm (Fin n), ObeliskV6.Analysis.Bethe.wt A σ ≠ 0) (i j : Fin n) :
  ObeliskV6.Analysis.Bethe.marg A i j * ∑ σ : Equiv.Perm (Fin n), ObeliskV6.Analysis.Bethe.wt A σ =
    ∑ σ : Equiv.Perm (Fin n) with (σ : Fin n → Fin n) i = j, ObeliskV6.Analysis.Bethe.wt A σ
-/
#guard_msgs in
#check ObeliskV6.Analysis.Bethe.marg_mul

/--
info: 'ObeliskV6.Analysis.Bethe.marg_row_sum' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Bethe.marg_row_sum

/--
info: ObeliskV6.Analysis.Bethe.marg_row_sum {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
  (hT : ∑ σ : Equiv.Perm (Fin n), ObeliskV6.Analysis.Bethe.wt A σ ≠ 0) (i : Fin n) :
  ∑ j : Fin n, ObeliskV6.Analysis.Bethe.marg A i j = 1
-/
#guard_msgs in
#check ObeliskV6.Analysis.Bethe.marg_row_sum

/--
info: 'ObeliskV6.Analysis.Bethe.marg_col_sum' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Bethe.marg_col_sum

/--
info: ObeliskV6.Analysis.Bethe.marg_col_sum {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
  (hT : ∑ σ : Equiv.Perm (Fin n), ObeliskV6.Analysis.Bethe.wt A σ ≠ 0) (j : Fin n) :
  ∑ i : Fin n, ObeliskV6.Analysis.Bethe.marg A i j = 1
-/
#guard_msgs in
#check ObeliskV6.Analysis.Bethe.marg_col_sum

/--
info: 'ObeliskV6.Analysis.Bethe.marg_pos_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Bethe.marg_pos_iff

/--
info: ObeliskV6.Analysis.Bethe.marg_pos_iff {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : ∀ (i j : Fin n), 0 ≤ A i j)
  (hT : 0 < ∑ σ : Equiv.Perm (Fin n), ObeliskV6.Analysis.Bethe.wt A σ) {i j : Fin n} :
  0 < ObeliskV6.Analysis.Bethe.marg A i j ↔ ObeliskV6.Analysis.Bethe.InM A i j
-/
#guard_msgs in
#check ObeliskV6.Analysis.Bethe.marg_pos_iff

/--
info: 'ObeliskV6.Analysis.Bethe.eq_zero_of_two_half' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Bethe.eq_zero_of_two_half

/--
info: ObeliskV6.Analysis.Bethe.eq_zero_of_two_half {n : ℕ} {f : Fin n → ℝ} (hf : ∀ (b : Fin n), 0 ≤ f b)
  (hs : ∑ b : Fin n, f b = 1) {j j' : Fin n} (hjj : j ≠ j') (h1 : f j = 1 / 2) (h2 : f j' = 1 / 2) {b : Fin n}
  (hb : b ≠ j ∧ b ≠ j') : f b = 0
-/
#guard_msgs in
#check ObeliskV6.Analysis.Bethe.eq_zero_of_two_half

/--
info: 'ObeliskV6.Analysis.Bethe.sum_outside' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Bethe.sum_outside

/--
info: ObeliskV6.Analysis.Bethe.sum_outside {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (i' : Fin n) {j j' : Fin n} (hjj : j ≠ j') :
  ∑ σ : Equiv.Perm (Fin n) with (σ : Fin n → Fin n) i' ≠ j ∧ (σ : Fin n → Fin n) i' ≠ j',
      ObeliskV6.Analysis.Bethe.wt A σ =
    ∑ σ : Equiv.Perm (Fin n), ObeliskV6.Analysis.Bethe.wt A σ -
        ∑ σ : Equiv.Perm (Fin n) with (σ : Fin n → Fin n) i' = j, ObeliskV6.Analysis.Bethe.wt A σ -
      ∑ σ : Equiv.Perm (Fin n) with (σ : Fin n → Fin n) i' = j', ObeliskV6.Analysis.Bethe.wt A σ
-/
#guard_msgs in
#check ObeliskV6.Analysis.Bethe.sum_outside

/--
info: 'ObeliskV6.Analysis.Bethe.angle_of_C4' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Bethe.angle_of_C4

/--
info: ObeliskV6.Analysis.Bethe.angle_of_C4 {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : ∀ (i j : Fin n), 0 ≤ A i j)
  (hper : 0 < A.permanent) {δ : ℝ} (hδ : δ < 1 / 6) {i i' j j' : Fin n}
  (h : ObeliskV6.Analysis.Bethe.C4At (ObeliskV6.Analysis.Bethe.thr A δ) i i' j j') :
  (1 - 6 * δ) / (1 + 2 * δ) ≤ min (A i j * A i' j') (A i j' * A i' j) / max (A i j * A i' j') (A i j' * A i' j)
-/
#guard_msgs in
#check ObeliskV6.Analysis.Bethe.angle_of_C4

/--
info: 'ObeliskV6.Analysis.Bethe.block_angle_stability' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Bethe.block_angle_stability

/--
info: ObeliskV6.Analysis.Bethe.block_angle_stability (hNP : ObeliskV6.Analysis.Bethe.NarangPerkins45) {α : ℝ} (hα0 : 0 < α)
  (hα1 : α < 1) :
  ∃ (δ₀ : ℝ),
    0 < δ₀ ∧
      ∀ (δ : ℝ),
        0 < δ →
          δ ≤ δ₀ →
            δ < 1 / 6 →
              ∃ (c : ℝ),
                0 < c ∧
                  c < √2 ∧
                    ∀ (m : ℕ) (A : Matrix (Fin m) (Fin m) ℝ),
                      (∀ (i j : Fin m), 0 ≤ A i j) →
                        0 < A.permanent →
                          (√2 - c) ^ m < A.permanent / ObeliskV6.Analysis.Bethe.bethe A →
                            (1 - α) * (↑m : ℝ) ≤
                                (↑(ObeliskV6.Analysis.Bethe.coveredCount (ObeliskV6.Analysis.Bethe.thr A δ)) : ℝ) ∧
                              ∀ (i i' j j' : Fin m),
                                ObeliskV6.Analysis.Bethe.C4At (ObeliskV6.Analysis.Bethe.thr A δ) i i' j j' →
                                  (1 - 6 * δ) / (1 + 2 * δ) ≤
                                    min (A i j * A i' j') (A i j' * A i' j) / max (A i j * A i' j') (A i j' * A i' j)
-/
#guard_msgs in
#check ObeliskV6.Analysis.Bethe.block_angle_stability

/--
info: 'ObeliskV6.Analysis.Bethe.exists_gap' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Bethe.exists_gap

/--
info: ObeliskV6.Analysis.Bethe.exists_gap {n : ℕ} (f : Fin n → Fin n → ℝ) (x : ℝ) :
  ∃ ε > 0, ∀ (i j : Fin n), f i j ≠ x → ε ≤ |f i j - x|
-/
#guard_msgs in
#check ObeliskV6.Analysis.Bethe.exists_gap

/--
info: 'ObeliskV6.Analysis.Bethe.all_covered' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Bethe.all_covered

/--
info: ObeliskV6.Analysis.Bethe.all_covered {n : ℕ} {G : Fin n → Fin n → Prop} (hn : 0 < n)
  (h : (1 - 1 / (2 * (↑n : ℝ))) * (↑n : ℝ) ≤ (↑(ObeliskV6.Analysis.Bethe.coveredCount G) : ℝ)) (i : Fin n) :
  ObeliskV6.Analysis.Bethe.Covered G i
-/
#guard_msgs in
#check ObeliskV6.Analysis.Bethe.all_covered

/--
info: 'ObeliskV6.Analysis.Bethe.one_le_of_forall_angle' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Bethe.one_le_of_forall_angle

/--
info: ObeliskV6.Analysis.Bethe.one_le_of_forall_angle {x δ : ℝ} (hδ : 0 < δ)
  (h : ∀ (δ' : ℝ), 0 < δ' → δ' ≤ δ → (1 - 6 * δ') / (1 + 2 * δ') ≤ x) : 1 ≤ x
-/
#guard_msgs in
#check ObeliskV6.Analysis.Bethe.one_le_of_forall_angle

/--
info: 'ObeliskV6.Analysis.Bethe.perm_eq_two_pow_mul_bethe_only_if' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Bethe.perm_eq_two_pow_mul_bethe_only_if

/--
info: ObeliskV6.Analysis.Bethe.perm_eq_two_pow_mul_bethe_only_if {n : ℕ} (hNP : ObeliskV6.Analysis.Bethe.NarangPerkins45)
  (A : Matrix (Fin n) (Fin n) ℝ) (hA : ∀ (i j : Fin n), 0 ≤ A i j) (hper : 0 < A.permanent)
  (heq : A.permanent = √2 ^ n * ObeliskV6.Analysis.Bethe.bethe A) :
  Even n ∧
    ∀ (i : Fin n),
      ∃ (i' : Fin n) (j : Fin n) (j' : Fin n),
        i ≠ i' ∧
          j ≠ j' ∧
            ObeliskV6.Analysis.Bethe.InM A i j ∧
              ObeliskV6.Analysis.Bethe.InM A i j' ∧
                ObeliskV6.Analysis.Bethe.InM A i' j ∧
                  ObeliskV6.Analysis.Bethe.InM A i' j' ∧
                    (∀ (a b : Fin n), ObeliskV6.Analysis.Bethe.InM A a b → (a = i ∨ a = i' ↔ b = j ∨ b = j')) ∧
                      A i j * A i' j' = A i j' * A i' j
-/
#guard_msgs in
#check ObeliskV6.Analysis.Bethe.perm_eq_two_pow_mul_bethe_only_if
/-! ## Analysis: the fold bit in the qubit chart (a reading) — `ObeliskV6/Analysis/FoldBit.lean` -/

/--
info: def ObeliskV6.Analysis.FoldBit.loss : ℝ → ℝ → ℝ :=
fun (x y : ℝ) => Real.binEntropy ((1 + x) / 2) - Real.binEntropy ((1 + y) / 2)
-/
#guard_msgs in
#print ObeliskV6.Analysis.FoldBit.loss

/--
info: def ObeliskV6.Analysis.FoldBit.Z : Matrix (Fin 2) (Fin 2) ℝ :=
!![1, 0; 0, -1]
-/
#guard_msgs in
#print ObeliskV6.Analysis.FoldBit.Z

/--
info: def ObeliskV6.Analysis.FoldBit.X : Matrix (Fin 2) (Fin 2) ℝ :=
!![0, 1; 1, 0]
-/
#guard_msgs in
#print ObeliskV6.Analysis.FoldBit.X

/--
info: def ObeliskV6.Analysis.FoldBit.fold : Matrix (Fin 2) (Fin 2) ℝ → Matrix (Fin 2) (Fin 2) ℝ :=
fun (ρ : Matrix (Fin 2) (Fin 2) ℝ) => (1 / 2) • (ρ + ObeliskV6.Analysis.FoldBit.Z * ρ * ObeliskV6.Analysis.FoldBit.Z)
-/
#guard_msgs in
#print ObeliskV6.Analysis.FoldBit.fold

/--
info: def ObeliskV6.Analysis.FoldBit.site : ℝ → ℝ → Matrix (Fin 2) (Fin 2) ℝ :=
fun (x y : ℝ) => (1 / 2) • (1 + x • ObeliskV6.Analysis.FoldBit.Z + √(y ^ 2 - x ^ 2) • ObeliskV6.Analysis.FoldBit.X)
-/
#guard_msgs in
#print ObeliskV6.Analysis.FoldBit.site

/--
info: 'ObeliskV6.Analysis.FoldBit.loss_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.FoldBit.loss_nonneg

/--
info: ObeliskV6.Analysis.FoldBit.loss_nonneg {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y ≤ 1) :
  0 ≤ ObeliskV6.Analysis.FoldBit.loss x y
-/
#guard_msgs in
#check ObeliskV6.Analysis.FoldBit.loss_nonneg

/--
info: 'ObeliskV6.Analysis.FoldBit.loss_pos' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.FoldBit.loss_pos

/--
info: ObeliskV6.Analysis.FoldBit.loss_pos {x y : ℝ} (hx : 0 ≤ x) (hxy : x < y) (hy : y ≤ 1) :
  0 < ObeliskV6.Analysis.FoldBit.loss x y
-/
#guard_msgs in
#check ObeliskV6.Analysis.FoldBit.loss_pos

/--
info: 'ObeliskV6.Analysis.FoldBit.loss_eq_zero_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.FoldBit.loss_eq_zero_iff

/--
info: ObeliskV6.Analysis.FoldBit.loss_eq_zero_iff {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y ≤ 1) :
  ObeliskV6.Analysis.FoldBit.loss x y = 0 ↔ x = y
-/
#guard_msgs in
#check ObeliskV6.Analysis.FoldBit.loss_eq_zero_iff

/--
info: 'ObeliskV6.Analysis.FoldBit.loss_lt_log_two' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.FoldBit.loss_lt_log_two

/--
info: ObeliskV6.Analysis.FoldBit.loss_lt_log_two {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) (hy : y ≤ 1) :
  ObeliskV6.Analysis.FoldBit.loss x y < Real.log 2
-/
#guard_msgs in
#check ObeliskV6.Analysis.FoldBit.loss_lt_log_two

/--
info: 'ObeliskV6.Analysis.FoldBit.loss_zero_one' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.FoldBit.loss_zero_one

/--
info: ObeliskV6.Analysis.FoldBit.loss_zero_one : ObeliskV6.Analysis.FoldBit.loss 0 1 = Real.log 2
-/
#guard_msgs in
#check ObeliskV6.Analysis.FoldBit.loss_zero_one

/--
info: 'ObeliskV6.Analysis.FoldBit.loss_separates' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.FoldBit.loss_separates

/--
info: ObeliskV6.Analysis.FoldBit.loss_separates : ∃ (f : ℝ → ℝ), ∀ (x y : ℝ), ObeliskV6.Analysis.FoldBit.loss x y = f x - f y
-/
#guard_msgs in
#check ObeliskV6.Analysis.FoldBit.loss_separates

/--
info: 'ObeliskV6.Analysis.FoldBit.loss_cell_mass' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.FoldBit.loss_cell_mass

/--
info: ObeliskV6.Analysis.FoldBit.loss_cell_mass (x₁ x₂ y₁ y₂ : ℝ) :
  ObeliskV6.Analysis.FoldBit.loss x₂ y₂ - ObeliskV6.Analysis.FoldBit.loss x₁ y₂ -
        ObeliskV6.Analysis.FoldBit.loss x₂ y₁ +
      ObeliskV6.Analysis.FoldBit.loss x₁ y₁ =
    0
-/
#guard_msgs in
#check ObeliskV6.Analysis.FoldBit.loss_cell_mass

/--
info: 'ObeliskV6.Analysis.FoldBit.fold_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.FoldBit.fold_eq

/--
info: ObeliskV6.Analysis.FoldBit.fold_eq (ρ : Matrix (Fin 2) (Fin 2) ℝ) :
  ObeliskV6.Analysis.FoldBit.fold ρ = !![ρ 0 0, 0; 0, ρ 1 1]
-/
#guard_msgs in
#check ObeliskV6.Analysis.FoldBit.fold_eq

/--
info: 'ObeliskV6.Analysis.FoldBit.fold_offdiag' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.FoldBit.fold_offdiag

/--
info: ObeliskV6.Analysis.FoldBit.fold_offdiag (ρ : Matrix (Fin 2) (Fin 2) ℝ) :
  ObeliskV6.Analysis.FoldBit.fold ρ 0 1 = 0 ∧ ObeliskV6.Analysis.FoldBit.fold ρ 1 0 = 0
-/
#guard_msgs in
#check ObeliskV6.Analysis.FoldBit.fold_offdiag

/--
info: 'ObeliskV6.Analysis.FoldBit.fold_diag' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.FoldBit.fold_diag

/--
info: ObeliskV6.Analysis.FoldBit.fold_diag (ρ : Matrix (Fin 2) (Fin 2) ℝ) (i : Fin 2) :
  ObeliskV6.Analysis.FoldBit.fold ρ i i = ρ i i
-/
#guard_msgs in
#check ObeliskV6.Analysis.FoldBit.fold_diag

/--
info: 'ObeliskV6.Analysis.FoldBit.fold_idem' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.FoldBit.fold_idem

/--
info: ObeliskV6.Analysis.FoldBit.fold_idem (ρ : Matrix (Fin 2) (Fin 2) ℝ) :
  ObeliskV6.Analysis.FoldBit.fold (ObeliskV6.Analysis.FoldBit.fold ρ) = ObeliskV6.Analysis.FoldBit.fold ρ
-/
#guard_msgs in
#check ObeliskV6.Analysis.FoldBit.fold_idem

/--
info: 'ObeliskV6.Analysis.FoldBit.site_trace' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.FoldBit.site_trace

/--
info: ObeliskV6.Analysis.FoldBit.site_trace (x y : ℝ) : (ObeliskV6.Analysis.FoldBit.site x y).trace = 1
-/
#guard_msgs in
#check ObeliskV6.Analysis.FoldBit.site_trace

/--
info: 'ObeliskV6.Analysis.FoldBit.site_charpoly' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.FoldBit.site_charpoly

/--
info: ObeliskV6.Analysis.FoldBit.site_charpoly {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) (t : ℝ) :
  (t • 1 - ObeliskV6.Analysis.FoldBit.site x y).det = (t - (1 + y) / 2) * (t - (1 - y) / 2)
-/
#guard_msgs in
#check ObeliskV6.Analysis.FoldBit.site_charpoly

/--
info: 'ObeliskV6.Analysis.FoldBit.fold_site' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.FoldBit.fold_site

/--
info: ObeliskV6.Analysis.FoldBit.fold_site (x y : ℝ) :
  ObeliskV6.Analysis.FoldBit.fold (ObeliskV6.Analysis.FoldBit.site x y) = ObeliskV6.Analysis.FoldBit.site x x
-/
#guard_msgs in
#check ObeliskV6.Analysis.FoldBit.fold_site

/-! ## Analysis: the Hessian of the unit-slope log-barrier at (1, 0) — `ObeliskV6/Analysis/LogBarrier.lean` -/

/--
info: def ObeliskV6.Analysis.LogBarrier.barrier : ℝ → ℝ → ℝ :=
fun (D r : ℝ) => -Real.log (D ^ 2 - r ^ 2)
-/
#guard_msgs in
#print ObeliskV6.Analysis.LogBarrier.barrier

/--
info: 'ObeliskV6.Analysis.LogBarrier.hasDerivAt_barrier_D' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.LogBarrier.hasDerivAt_barrier_D

/--
info: ObeliskV6.Analysis.LogBarrier.hasDerivAt_barrier_D (r D : ℝ) (h : D ^ 2 - r ^ 2 ≠ 0) :
  HasDerivAt (fun (D : ℝ) => ObeliskV6.Analysis.LogBarrier.barrier D r) (-(2 * D) / (D ^ 2 - r ^ 2)) D
-/
#guard_msgs in
#check ObeliskV6.Analysis.LogBarrier.hasDerivAt_barrier_D

/--
info: 'ObeliskV6.Analysis.LogBarrier.hasDerivAt_barrier_r' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.LogBarrier.hasDerivAt_barrier_r

/--
info: ObeliskV6.Analysis.LogBarrier.hasDerivAt_barrier_r (D r : ℝ) (h : D ^ 2 - r ^ 2 ≠ 0) :
  HasDerivAt (fun (r : ℝ) => ObeliskV6.Analysis.LogBarrier.barrier D r) (2 * r / (D ^ 2 - r ^ 2)) r
-/
#guard_msgs in
#check ObeliskV6.Analysis.LogBarrier.hasDerivAt_barrier_r

/--
info: 'ObeliskV6.Analysis.LogBarrier.hess_DD' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.LogBarrier.hess_DD

/--
info: ObeliskV6.Analysis.LogBarrier.hess_DD :
  deriv (fun (D : ℝ) => deriv (fun (D' : ℝ) => ObeliskV6.Analysis.LogBarrier.barrier D' 0) D) 1 = 2
-/
#guard_msgs in
#check ObeliskV6.Analysis.LogBarrier.hess_DD

/--
info: 'ObeliskV6.Analysis.LogBarrier.hess_rr' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.LogBarrier.hess_rr

/--
info: ObeliskV6.Analysis.LogBarrier.hess_rr :
  deriv (fun (r : ℝ) => deriv (fun (r' : ℝ) => ObeliskV6.Analysis.LogBarrier.barrier 1 r') r) 0 = 2
-/
#guard_msgs in
#check ObeliskV6.Analysis.LogBarrier.hess_rr

/--
info: 'ObeliskV6.Analysis.LogBarrier.hess_Dr' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.LogBarrier.hess_Dr

/--
info: ObeliskV6.Analysis.LogBarrier.hess_Dr :
  deriv (fun (r : ℝ) => deriv (fun (D : ℝ) => ObeliskV6.Analysis.LogBarrier.barrier D r) 1) 0 = 0
-/
#guard_msgs in
#check ObeliskV6.Analysis.LogBarrier.hess_Dr

/--
info: 'ObeliskV6.Analysis.LogBarrier.hess_rD' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.LogBarrier.hess_rD

/--
info: ObeliskV6.Analysis.LogBarrier.hess_rD :
  deriv (fun (D : ℝ) => deriv (fun (r : ℝ) => ObeliskV6.Analysis.LogBarrier.barrier D r) 0) 1 = 0
-/
#guard_msgs in
#check ObeliskV6.Analysis.LogBarrier.hess_rD

/--
info: 'ObeliskV6.Analysis.LogBarrier.barrier_hessian' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.LogBarrier.barrier_hessian

/--
info: ObeliskV6.Analysis.LogBarrier.barrier_hessian :
  !![deriv (fun (D : ℝ) => deriv (fun (D' : ℝ) => ObeliskV6.Analysis.LogBarrier.barrier D' 0) D) 1,
        deriv (fun (r : ℝ) => deriv (fun (D : ℝ) => ObeliskV6.Analysis.LogBarrier.barrier D r) 1) 0;
      deriv (fun (D : ℝ) => deriv (fun (r : ℝ) => ObeliskV6.Analysis.LogBarrier.barrier D r) 0) 1,
        deriv (fun (r : ℝ) => deriv (fun (r' : ℝ) => ObeliskV6.Analysis.LogBarrier.barrier 1 r') r) 0] =
    2 • 1
-/
#guard_msgs in
#check ObeliskV6.Analysis.LogBarrier.barrier_hessian

/-! ## ObeliskV6.Analysis.Substrate.Quadratic — `ObeliskV6/Analysis/Substrate/Quadratic.lean` -/

/--
info: 'Obelisk.Substrate.mul_add_right' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.mul_add_right

/--
info: Obelisk.Substrate.mul_add_right.{u_1} {E : Type u_1} [AddCommGroup E] [Module ℝ E]
  (J : Obelisk.Substrate.QuadraticLaw E) (x y z : E) : J.mul x (y + z) = J.mul x y + J.mul x z
-/
#guard_msgs in
#check Obelisk.Substrate.mul_add_right

/--
info: 'Obelisk.Substrate.mul_smul_right' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.mul_smul_right

/--
info: Obelisk.Substrate.mul_smul_right.{u_1} {E : Type u_1} [AddCommGroup E] [Module ℝ E]
  (J : Obelisk.Substrate.QuadraticLaw E) (c : ℝ) (x y : E) : J.mul x (c • y) = c • J.mul x y
-/
#guard_msgs in
#check Obelisk.Substrate.mul_smul_right

/--
info: 'Obelisk.Substrate.mul_zero_left' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.mul_zero_left

/--
info: Obelisk.Substrate.mul_zero_left.{u_1} {E : Type u_1} [AddCommGroup E] [Module ℝ E]
  (J : Obelisk.Substrate.QuadraticLaw E) (x : E) : J.mul 0 x = 0
-/
#guard_msgs in
#check Obelisk.Substrate.mul_zero_left

/--
info: 'Obelisk.Substrate.mul_zero_right' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.mul_zero_right

/--
info: Obelisk.Substrate.mul_zero_right.{u_1} {E : Type u_1} [AddCommGroup E] [Module ℝ E]
  (J : Obelisk.Substrate.QuadraticLaw E) (x : E) : J.mul x 0 = 0
-/
#guard_msgs in
#check Obelisk.Substrate.mul_zero_right

/--
info: 'Obelisk.Substrate.mul_neg_right' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.mul_neg_right

/--
info: Obelisk.Substrate.mul_neg_right.{u_1} {E : Type u_1} [AddCommGroup E] [Module ℝ E]
  (J : Obelisk.Substrate.QuadraticLaw E) (x y : E) : J.mul x (-y) = -J.mul x y
-/
#guard_msgs in
#check Obelisk.Substrate.mul_neg_right

/--
info: 'Obelisk.Substrate.mul_neg_left' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.mul_neg_left

/--
info: Obelisk.Substrate.mul_neg_left.{u_1} {E : Type u_1} [AddCommGroup E] [Module ℝ E] (J : Obelisk.Substrate.QuadraticLaw E)
  (x y : E) : J.mul (-x) y = -J.mul x y
-/
#guard_msgs in
#check Obelisk.Substrate.mul_neg_left

/--
info: 'Obelisk.Substrate.mul_sub_right' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.mul_sub_right

/--
info: Obelisk.Substrate.mul_sub_right.{u_1} {E : Type u_1} [AddCommGroup E] [Module ℝ E]
  (J : Obelisk.Substrate.QuadraticLaw E) (x y z : E) : J.mul x (y - z) = J.mul x y - J.mul x z
-/
#guard_msgs in
#check Obelisk.Substrate.mul_sub_right

/--
info: 'Obelisk.Substrate.mul_sub_left' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.mul_sub_left

/--
info: Obelisk.Substrate.mul_sub_left.{u_1} {E : Type u_1} [AddCommGroup E] [Module ℝ E] (J : Obelisk.Substrate.QuadraticLaw E)
  (x y z : E) : J.mul (x - y) z = J.mul x z - J.mul y z
-/
#guard_msgs in
#check Obelisk.Substrate.mul_sub_left

/--
info: 'Obelisk.Substrate.unit_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.unit_ne_zero

/--
info: Obelisk.Substrate.unit_ne_zero.{u_1} {E : Type u_1} [AddCommGroup E] [Module ℝ E]
  (J : Obelisk.Substrate.QuadraticLaw E) : J.e ≠ 0
-/
#guard_msgs in
#check Obelisk.Substrate.unit_ne_zero

/--
info: 'Obelisk.Substrate.norm_smul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.norm_smul

/--
info: Obelisk.Substrate.norm_smul.{u_1} {E : Type u_1} [AddCommGroup E] [Module ℝ E] (J : Obelisk.Substrate.QuadraticLaw E)
  (c : ℝ) (x : E) : J.norm (c • x) = c ^ 2 * J.norm x
-/
#guard_msgs in
#check Obelisk.Substrate.norm_smul

/--
info: 'Obelisk.Substrate.norm_unit' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.norm_unit

/--
info: Obelisk.Substrate.norm_unit.{u_1} {E : Type u_1} [AddCommGroup E] [Module ℝ E] (J : Obelisk.Substrate.QuadraticLaw E) :
  J.norm J.e = 1
-/
#guard_msgs in
#check Obelisk.Substrate.norm_unit

/--
info: 'Obelisk.Substrate.square_of_trace_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.square_of_trace_zero

/--
info: Obelisk.Substrate.square_of_trace_zero.{u_1} {E : Type u_1} [AddCommGroup E] [Module ℝ E]
  (J : Obelisk.Substrate.QuadraticLaw E) (u : E) (hu : (J.trace : E → ℝ) u = 0) : J.mul u u = -J.norm u • J.e
-/
#guard_msgs in
#check Obelisk.Substrate.square_of_trace_zero

/--
info: 'Obelisk.Substrate.mul_of_trace_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.mul_of_trace_zero

/--
info: Obelisk.Substrate.mul_of_trace_zero.{u_1} {E : Type u_1} [AddCommGroup E] [Module ℝ E]
  (J : Obelisk.Substrate.QuadraticLaw E) (u v : E) (hu : (J.trace : E → ℝ) u = 0) (hv : (J.trace : E → ℝ) v = 0) :
  J.mul u v = ((J.norm u + J.norm v - J.norm (u + v)) / 2) • J.e
-/
#guard_msgs in
#check Obelisk.Substrate.mul_of_trace_zero

/--
info: def Obelisk.Substrate.beta.{u_1} : {E : Type u_1} →
  [inst : AddCommGroup E] → [inst_1 : Module ℝ E] → Obelisk.Substrate.QuadraticLaw E → E → E → ℝ :=
fun {E : Type u_1} [AddCommGroup E] [Module ℝ E] (J : Obelisk.Substrate.QuadraticLaw E) (u v : E) =>
  (J.norm u + J.norm v - J.norm (u + v)) / 2
-/
#guard_msgs in
#print Obelisk.Substrate.beta

/--
info: 'Obelisk.Substrate.beta_self' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.beta_self

/--
info: Obelisk.Substrate.beta_self.{u_1} {E : Type u_1} [AddCommGroup E] [Module ℝ E] (J : Obelisk.Substrate.QuadraticLaw E)
  (u : E) : Obelisk.Substrate.beta J u u = -J.norm u
-/
#guard_msgs in
#check Obelisk.Substrate.beta_self

/--
info: 'Obelisk.Substrate.mul_eq_beta_of_trace_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.mul_eq_beta_of_trace_zero

/--
info: Obelisk.Substrate.mul_eq_beta_of_trace_zero.{u_1} {E : Type u_1} [AddCommGroup E] [Module ℝ E]
  (J : Obelisk.Substrate.QuadraticLaw E) (u v : E) (hu : (J.trace : E → ℝ) u = 0) (hv : (J.trace : E → ℝ) v = 0) :
  J.mul u v = Obelisk.Substrate.beta J u v • J.e
-/
#guard_msgs in
#check Obelisk.Substrate.mul_eq_beta_of_trace_zero

/-! ## ObeliskV6.Analysis.Substrate.Form — `ObeliskV6/Analysis/Substrate/Form.lean` -/

/--
info: def Obelisk.Substrate.companion.{u_1} : {E : Type u_1} →
  [inst : AddCommGroup E] → [inst_1 : Module ℝ E] → Obelisk.Substrate.QuadraticLaw E → E →ₗ[ℝ] E →ₗ[ℝ] ℝ :=
fun {E : Type u_1} [AddCommGroup E] [Module ℝ E] (J : Obelisk.Substrate.QuadraticLaw E) =>
  LinearMap.mk₂ ℝ (fun (x y : E) => 4 * (J.trace : E → ℝ) x * (J.trace : E → ℝ) y - 2 * (J.trace : E → ℝ) (J.mul x y)) ⋯
    ⋯ ⋯ ⋯
-/
#guard_msgs in
#print Obelisk.Substrate.companion

/--
info: def Obelisk.Substrate.normMap.{u_1} : {E : Type u_1} →
  [inst : AddCommGroup E] → [inst_1 : Module ℝ E] → Obelisk.Substrate.QuadraticLaw E → QuadraticForm ℝ E :=
fun {E : Type u_1} [AddCommGroup E] [Module ℝ E] (J : Obelisk.Substrate.QuadraticLaw E) =>
  { toFun := J.norm, toFun_smul := ⋯, exists_companion' := ⋯ }
-/
#guard_msgs in
#print Obelisk.Substrate.normMap

/--
info: 'Obelisk.Substrate.normMap_apply' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.normMap_apply

/--
info: Obelisk.Substrate.normMap_apply.{u_1} {E : Type u_1} [AddCommGroup E] [Module ℝ E]
  (J : Obelisk.Substrate.QuadraticLaw E) (x : E) : (Obelisk.Substrate.normMap J : E → ℝ) x = J.norm x
-/
#guard_msgs in
#check Obelisk.Substrate.normMap_apply

/--
info: 'Obelisk.Substrate.normMap_polar' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.normMap_polar

/--
info: Obelisk.Substrate.normMap_polar.{u_1} {E : Type u_1} [AddCommGroup E] [Module ℝ E]
  (J : Obelisk.Substrate.QuadraticLaw E) (x y : E) :
  QuadraticMap.polar (⇑(Obelisk.Substrate.normMap J) : E → ℝ) x y = J.norm (x + y) - J.norm x - J.norm y
-/
#guard_msgs in
#check Obelisk.Substrate.normMap_polar

/--
info: def Obelisk.Substrate.form.{u_1} : {E : Type u_1} →
  [inst : AddCommGroup E] → [inst_1 : Module ℝ E] → Obelisk.Substrate.QuadraticLaw E → E → E → ℝ :=
fun {E : Type u_1} [AddCommGroup E] [Module ℝ E] (J : Obelisk.Substrate.QuadraticLaw E) (x y : E) =>
  -QuadraticMap.polar (⇑(Obelisk.Substrate.normMap J) : E → ℝ) x y / 2
-/
#guard_msgs in
#print Obelisk.Substrate.form

/--
info: 'Obelisk.Substrate.form_eq_beta' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.form_eq_beta

/--
info: Obelisk.Substrate.form_eq_beta.{u_1} {E : Type u_1} [AddCommGroup E] [Module ℝ E] (J : Obelisk.Substrate.QuadraticLaw E)
  (x y : E) : Obelisk.Substrate.form J x y = Obelisk.Substrate.beta J x y
-/
#guard_msgs in
#check Obelisk.Substrate.form_eq_beta

/--
info: 'Obelisk.Substrate.form_self' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.form_self

/--
info: Obelisk.Substrate.form_self.{u_1} {E : Type u_1} [AddCommGroup E] [Module ℝ E] (J : Obelisk.Substrate.QuadraticLaw E)
  (x : E) : Obelisk.Substrate.form J x x = -J.norm x
-/
#guard_msgs in
#check Obelisk.Substrate.form_self

/--
info: 'Obelisk.Substrate.form_comm' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.form_comm

/--
info: Obelisk.Substrate.form_comm.{u_1} {E : Type u_1} [AddCommGroup E] [Module ℝ E] (J : Obelisk.Substrate.QuadraticLaw E)
  (x y : E) : Obelisk.Substrate.form J x y = Obelisk.Substrate.form J y x
-/
#guard_msgs in
#check Obelisk.Substrate.form_comm

/--
info: 'Obelisk.Substrate.form_add_left' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.form_add_left

/--
info: Obelisk.Substrate.form_add_left.{u_1} {E : Type u_1} [AddCommGroup E] [Module ℝ E]
  (J : Obelisk.Substrate.QuadraticLaw E) (x y z : E) :
  Obelisk.Substrate.form J (x + y) z = Obelisk.Substrate.form J x z + Obelisk.Substrate.form J y z
-/
#guard_msgs in
#check Obelisk.Substrate.form_add_left

/--
info: 'Obelisk.Substrate.form_add_right' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.form_add_right

/--
info: Obelisk.Substrate.form_add_right.{u_1} {E : Type u_1} [AddCommGroup E] [Module ℝ E]
  (J : Obelisk.Substrate.QuadraticLaw E) (x y z : E) :
  Obelisk.Substrate.form J x (y + z) = Obelisk.Substrate.form J x y + Obelisk.Substrate.form J x z
-/
#guard_msgs in
#check Obelisk.Substrate.form_add_right

/--
info: 'Obelisk.Substrate.form_smul_left' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.form_smul_left

/--
info: Obelisk.Substrate.form_smul_left.{u_1} {E : Type u_1} [AddCommGroup E] [Module ℝ E]
  (J : Obelisk.Substrate.QuadraticLaw E) (c : ℝ) (x y : E) :
  Obelisk.Substrate.form J (c • x) y = c * Obelisk.Substrate.form J x y
-/
#guard_msgs in
#check Obelisk.Substrate.form_smul_left

/--
info: 'Obelisk.Substrate.form_smul_right' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.form_smul_right

/--
info: Obelisk.Substrate.form_smul_right.{u_1} {E : Type u_1} [AddCommGroup E] [Module ℝ E]
  (J : Obelisk.Substrate.QuadraticLaw E) (c : ℝ) (x y : E) :
  Obelisk.Substrate.form J x (c • y) = c * Obelisk.Substrate.form J x y
-/
#guard_msgs in
#check Obelisk.Substrate.form_smul_right

/--
info: 'Obelisk.Substrate.form_zero_left' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.form_zero_left

/--
info: Obelisk.Substrate.form_zero_left.{u_1} {E : Type u_1} [AddCommGroup E] [Module ℝ E]
  (J : Obelisk.Substrate.QuadraticLaw E) (x : E) : Obelisk.Substrate.form J 0 x = 0
-/
#guard_msgs in
#check Obelisk.Substrate.form_zero_left

/--
info: 'Obelisk.Substrate.form_zero_right' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.form_zero_right

/--
info: Obelisk.Substrate.form_zero_right.{u_1} {E : Type u_1} [AddCommGroup E] [Module ℝ E]
  (J : Obelisk.Substrate.QuadraticLaw E) (x : E) : Obelisk.Substrate.form J x 0 = 0
-/
#guard_msgs in
#check Obelisk.Substrate.form_zero_right

/-! ## ObeliskV6.Analysis.Substrate.FormalReality — `ObeliskV6/Analysis/Substrate/FormalReality.lean` -/

/--
info: def Obelisk.Substrate.FormallyReal.{u_1} : {E : Type u_1} →
  [inst : AddCommGroup E] → [inst_1 : Module ℝ E] → Obelisk.Substrate.QuadraticLaw E → Prop :=
fun {E : Type u_1} [AddCommGroup E] [Module ℝ E] (J : Obelisk.Substrate.QuadraticLaw E) =>
  ∀ {ι : Type} (s : Finset ι) (a : ι → E), ∑ i ∈ s, J.mul (a i) (a i) = 0 → ∀ i ∈ s, a i = 0
-/
#guard_msgs in
#print Obelisk.Substrate.FormallyReal

/--
info: 'Obelisk.Substrate.FormallyReal.eq_zero_of_two_squares' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.FormallyReal.eq_zero_of_two_squares

/--
info: Obelisk.Substrate.FormallyReal.eq_zero_of_two_squares.{u_1} {E : Type u_1} [AddCommGroup E] [Module ℝ E]
  (J : Obelisk.Substrate.QuadraticLaw E) (h : Obelisk.Substrate.FormallyReal J) (x y : E)
  (hxy : J.mul x x + J.mul y y = 0) : x = 0 ∧ y = 0
-/
#guard_msgs in
#check Obelisk.Substrate.FormallyReal.eq_zero_of_two_squares

/--
info: 'Obelisk.Substrate.unit_square_smul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.unit_square_smul

/--
info: Obelisk.Substrate.unit_square_smul.{u_1} {E : Type u_1} [AddCommGroup E] [Module ℝ E]
  (J : Obelisk.Substrate.QuadraticLaw E) (c : ℝ) : J.mul (c • J.e) (c • J.e) = c ^ 2 • J.e
-/
#guard_msgs in
#check Obelisk.Substrate.unit_square_smul

/--
info: 'Obelisk.Substrate.form_eq_zero_iff_of_trace_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.form_eq_zero_iff_of_trace_zero

/--
info: Obelisk.Substrate.form_eq_zero_iff_of_trace_zero.{u_1} {E : Type u_1} [AddCommGroup E] [Module ℝ E]
  (J : Obelisk.Substrate.QuadraticLaw E) (h : Obelisk.Substrate.FormallyReal J) {u : E} (hu : (J.trace : E → ℝ) u = 0) :
  Obelisk.Substrate.form J u u = 0 ↔ u = 0
-/
#guard_msgs in
#check Obelisk.Substrate.form_eq_zero_iff_of_trace_zero

/--
info: 'Obelisk.Substrate.form_nonneg_of_trace_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.form_nonneg_of_trace_zero

/--
info: Obelisk.Substrate.form_nonneg_of_trace_zero.{u_1} {E : Type u_1} [AddCommGroup E] [Module ℝ E]
  (J : Obelisk.Substrate.QuadraticLaw E) (h : Obelisk.Substrate.FormallyReal J) {u : E} (hu : (J.trace : E → ℝ) u = 0) :
  0 ≤ Obelisk.Substrate.form J u u
-/
#guard_msgs in
#check Obelisk.Substrate.form_nonneg_of_trace_zero

/--
info: 'Obelisk.Substrate.form_pos_of_trace_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.form_pos_of_trace_zero

/--
info: Obelisk.Substrate.form_pos_of_trace_zero.{u_1} {E : Type u_1} [AddCommGroup E] [Module ℝ E]
  (J : Obelisk.Substrate.QuadraticLaw E) (h : Obelisk.Substrate.FormallyReal J) {u : E} (hu : (J.trace : E → ℝ) u = 0)
  (hu0 : u ≠ 0) : 0 < Obelisk.Substrate.form J u u
-/
#guard_msgs in
#check Obelisk.Substrate.form_pos_of_trace_zero

/-! ## ObeliskV6.Analysis.Substrate.SpinFactor — `ObeliskV6/Analysis/Substrate/SpinFactor.lean` -/

/--
info: def Obelisk.Substrate.pairLaw : Obelisk.Substrate.QuadraticLaw (ℝ × ℝ) :=
{ mul := fun (x y : ℝ × ℝ) => (x.1 * y.1, x.2 * y.2), e := (1, 1), mul_e := Obelisk.Substrate.pairLaw._proof_1,
  mul_comm := Obelisk.Substrate.pairLaw._proof_2, mul_add := Obelisk.Substrate.pairLaw._proof_3,
  mul_smul := Obelisk.Substrate.pairLaw._proof_4, trace := (1 / 2) • (LinearMap.fst ℝ ℝ ℝ + LinearMap.snd ℝ ℝ ℝ),
  trace_e := Obelisk.Substrate.pairLaw._proof_7, norm := fun (x : ℝ × ℝ) => x.1 * x.2,
  square := Obelisk.Substrate.pairLaw._proof_8 }
-/
#guard_msgs in
#print Obelisk.Substrate.pairLaw

/--
info: 'Obelisk.Substrate.pairLaw_formallyReal' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.pairLaw_formallyReal

/--
info: Obelisk.Substrate.pairLaw_formallyReal : Obelisk.Substrate.FormallyReal Obelisk.Substrate.pairLaw
-/
#guard_msgs in
#check Obelisk.Substrate.pairLaw_formallyReal

/--
info: @[reducible] def Obelisk.Substrate.Spin3 : Type :=
ℝ × ℝ × ℝ
-/
#guard_msgs in
#print Obelisk.Substrate.Spin3

/--
info: def Obelisk.Substrate.spin3Law : Obelisk.Substrate.QuadraticLaw Obelisk.Substrate.Spin3 :=
{
  mul := fun (x y : Obelisk.Substrate.Spin3) =>
    (x.1 * y.1 + x.2.1 * y.2.1 + x.2.2 * y.2.2, x.1 * y.2.1 + y.1 * x.2.1, x.1 * y.2.2 + y.1 * x.2.2),
  e := (1, 0, 0), mul_e := Obelisk.Substrate.spin3Law._proof_1, mul_comm := Obelisk.Substrate.spin3Law._proof_2,
  mul_add := Obelisk.Substrate.spin3Law._proof_3, mul_smul := Obelisk.Substrate.spin3Law._proof_4,
  trace := LinearMap.fst ℝ ℝ (ℝ × ℝ), trace_e := Obelisk.Substrate.spin3Law._proof_5,
  norm := fun (x : Obelisk.Substrate.Spin3) => x.1 ^ 2 - (x.2.1 ^ 2 + x.2.2 ^ 2),
  square := Obelisk.Substrate.spin3Law._proof_6 }
-/
#guard_msgs in
#print Obelisk.Substrate.spin3Law

/--
info: 'Obelisk.Substrate.spin3Law_formallyReal' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.spin3Law_formallyReal

/--
info: Obelisk.Substrate.spin3Law_formallyReal : Obelisk.Substrate.FormallyReal Obelisk.Substrate.spin3Law
-/
#guard_msgs in
#check Obelisk.Substrate.spin3Law_formallyReal

/-! ## ObeliskV6.Analysis.Substrate.Metric — `ObeliskV6/Analysis/Substrate/Metric.lean` -/

/--
info: def Obelisk.Substrate.horizontal.{u_1} : {E : Type u_1} →
  [inst : AddCommGroup E] → [inst_1 : Module ℝ E] → Obelisk.Substrate.QuadraticLaw E → E → E :=
fun {E : Type u_1} [AddCommGroup E] [Module ℝ E] (J : Obelisk.Substrate.QuadraticLaw E) (x : E) =>
  x - (J.trace : E → ℝ) x • J.e
-/
#guard_msgs in
#print Obelisk.Substrate.horizontal

/--
info: 'Obelisk.Substrate.trace_horizontal' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.trace_horizontal

/--
info: Obelisk.Substrate.trace_horizontal.{u_1} {E : Type u_1} [AddCommGroup E] [Module ℝ E]
  (J : Obelisk.Substrate.QuadraticLaw E) (x : E) : (J.trace : E → ℝ) (Obelisk.Substrate.horizontal J x) = 0
-/
#guard_msgs in
#check Obelisk.Substrate.trace_horizontal

/--
info: 'Obelisk.Substrate.horizontal_add' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.horizontal_add

/--
info: Obelisk.Substrate.horizontal_add.{u_1} {E : Type u_1} [AddCommGroup E] [Module ℝ E]
  (J : Obelisk.Substrate.QuadraticLaw E) (x y : E) :
  Obelisk.Substrate.horizontal J (x + y) = Obelisk.Substrate.horizontal J x + Obelisk.Substrate.horizontal J y
-/
#guard_msgs in
#check Obelisk.Substrate.horizontal_add

/--
info: 'Obelisk.Substrate.horizontal_sub' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.horizontal_sub

/--
info: Obelisk.Substrate.horizontal_sub.{u_1} {E : Type u_1} [AddCommGroup E] [Module ℝ E]
  (J : Obelisk.Substrate.QuadraticLaw E) (x y : E) :
  Obelisk.Substrate.horizontal J (x - y) = Obelisk.Substrate.horizontal J x - Obelisk.Substrate.horizontal J y
-/
#guard_msgs in
#check Obelisk.Substrate.horizontal_sub

/--
info: 'Obelisk.Substrate.horizontal_smul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.horizontal_smul

/--
info: Obelisk.Substrate.horizontal_smul.{u_1} {E : Type u_1} [AddCommGroup E] [Module ℝ E]
  (J : Obelisk.Substrate.QuadraticLaw E) (c : ℝ) (x : E) :
  Obelisk.Substrate.horizontal J (c • x) = c • Obelisk.Substrate.horizontal J x
-/
#guard_msgs in
#check Obelisk.Substrate.horizontal_smul

/--
info: 'Obelisk.Substrate.horizontal_e' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.horizontal_e

/--
info: Obelisk.Substrate.horizontal_e.{u_1} {E : Type u_1} [AddCommGroup E] [Module ℝ E]
  (J : Obelisk.Substrate.QuadraticLaw E) : Obelisk.Substrate.horizontal J J.e = 0
-/
#guard_msgs in
#check Obelisk.Substrate.horizontal_e

/--
info: 'Obelisk.Substrate.horizontal_of_trace_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.horizontal_of_trace_zero

/--
info: Obelisk.Substrate.horizontal_of_trace_zero.{u_1} {E : Type u_1} [AddCommGroup E] [Module ℝ E]
  (J : Obelisk.Substrate.QuadraticLaw E) {u : E} (hu : (J.trace : E → ℝ) u = 0) : Obelisk.Substrate.horizontal J u = u
-/
#guard_msgs in
#check Obelisk.Substrate.horizontal_of_trace_zero

/--
info: 'Obelisk.Substrate.horizontal_horizontal' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.horizontal_horizontal

/--
info: Obelisk.Substrate.horizontal_horizontal.{u_1} {E : Type u_1} [AddCommGroup E] [Module ℝ E]
  (J : Obelisk.Substrate.QuadraticLaw E) (x : E) :
  Obelisk.Substrate.horizontal J (Obelisk.Substrate.horizontal J x) = Obelisk.Substrate.horizontal J x
-/
#guard_msgs in
#check Obelisk.Substrate.horizontal_horizontal

/--
info: def Obelisk.Substrate.metric.{u_1} : {E : Type u_1} →
  [inst : AddCommGroup E] → [inst_1 : Module ℝ E] → Obelisk.Substrate.QuadraticLaw E → E → E → ℝ :=
fun {E : Type u_1} [AddCommGroup E] [Module ℝ E] (J : Obelisk.Substrate.QuadraticLaw E) (x y : E) =>
  (J.trace : E → ℝ) x * (J.trace : E → ℝ) y +
    Obelisk.Substrate.form J (Obelisk.Substrate.horizontal J x) (Obelisk.Substrate.horizontal J y)
-/
#guard_msgs in
#print Obelisk.Substrate.metric

/--
info: 'Obelisk.Substrate.metric_comm' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.metric_comm

/--
info: Obelisk.Substrate.metric_comm.{u_1} {E : Type u_1} [AddCommGroup E] [Module ℝ E] (J : Obelisk.Substrate.QuadraticLaw E)
  (x y : E) : Obelisk.Substrate.metric J x y = Obelisk.Substrate.metric J y x
-/
#guard_msgs in
#check Obelisk.Substrate.metric_comm

/--
info: 'Obelisk.Substrate.metric_add_left' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.metric_add_left

/--
info: Obelisk.Substrate.metric_add_left.{u_1} {E : Type u_1} [AddCommGroup E] [Module ℝ E]
  (J : Obelisk.Substrate.QuadraticLaw E) (x y z : E) :
  Obelisk.Substrate.metric J (x + y) z = Obelisk.Substrate.metric J x z + Obelisk.Substrate.metric J y z
-/
#guard_msgs in
#check Obelisk.Substrate.metric_add_left

/--
info: 'Obelisk.Substrate.metric_smul_left' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.metric_smul_left

/--
info: Obelisk.Substrate.metric_smul_left.{u_1} {E : Type u_1} [AddCommGroup E] [Module ℝ E]
  (J : Obelisk.Substrate.QuadraticLaw E) (c : ℝ) (x y : E) :
  Obelisk.Substrate.metric J (c • x) y = c * Obelisk.Substrate.metric J x y
-/
#guard_msgs in
#check Obelisk.Substrate.metric_smul_left

/--
info: 'Obelisk.Substrate.metric_add_right' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.metric_add_right

/--
info: Obelisk.Substrate.metric_add_right.{u_1} {E : Type u_1} [AddCommGroup E] [Module ℝ E]
  (J : Obelisk.Substrate.QuadraticLaw E) (x y z : E) :
  Obelisk.Substrate.metric J x (y + z) = Obelisk.Substrate.metric J x y + Obelisk.Substrate.metric J x z
-/
#guard_msgs in
#check Obelisk.Substrate.metric_add_right

/--
info: 'Obelisk.Substrate.metric_smul_right' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.metric_smul_right

/--
info: Obelisk.Substrate.metric_smul_right.{u_1} {E : Type u_1} [AddCommGroup E] [Module ℝ E]
  (J : Obelisk.Substrate.QuadraticLaw E) (c : ℝ) (x y : E) :
  Obelisk.Substrate.metric J x (c • y) = c * Obelisk.Substrate.metric J x y
-/
#guard_msgs in
#check Obelisk.Substrate.metric_smul_right

/--
info: 'Obelisk.Substrate.metric_self' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.metric_self

/--
info: Obelisk.Substrate.metric_self.{u_1} {E : Type u_1} [AddCommGroup E] [Module ℝ E] (J : Obelisk.Substrate.QuadraticLaw E)
  (x : E) :
  Obelisk.Substrate.metric J x x =
    (J.trace : E → ℝ) x ^ 2 +
      Obelisk.Substrate.form J (Obelisk.Substrate.horizontal J x) (Obelisk.Substrate.horizontal J x)
-/
#guard_msgs in
#check Obelisk.Substrate.metric_self

/--
info: 'Obelisk.Substrate.metric_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.metric_nonneg

/--
info: Obelisk.Substrate.metric_nonneg.{u_1} {E : Type u_1} [AddCommGroup E] [Module ℝ E]
  (J : Obelisk.Substrate.QuadraticLaw E) (h : Obelisk.Substrate.FormallyReal J) (x : E) :
  0 ≤ Obelisk.Substrate.metric J x x
-/
#guard_msgs in
#check Obelisk.Substrate.metric_nonneg

/--
info: 'Obelisk.Substrate.metric_eq_zero_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.metric_eq_zero_iff

/--
info: Obelisk.Substrate.metric_eq_zero_iff.{u_1} {E : Type u_1} [AddCommGroup E] [Module ℝ E]
  (J : Obelisk.Substrate.QuadraticLaw E) (h : Obelisk.Substrate.FormallyReal J) (x : E) :
  Obelisk.Substrate.metric J x x = 0 ↔ x = 0
-/
#guard_msgs in
#check Obelisk.Substrate.metric_eq_zero_iff

/--
info: @[instance_reducible] def Obelisk.Substrate.metricCore.{u_1} : {E : Type u_1} →
  [inst : AddCommGroup E] →
    [inst_1 : Module ℝ E] →
      (J : Obelisk.Substrate.QuadraticLaw E) → Obelisk.Substrate.FormallyReal J → InnerProductSpace.Core ℝ E :=
fun {E : Type u_1} [AddCommGroup E] [Module ℝ E] (J : Obelisk.Substrate.QuadraticLaw E)
    (h : Obelisk.Substrate.FormallyReal J) =>
  { inner := fun (x y : E) => Obelisk.Substrate.metric J x y, conj_inner_symm := ⋯, re_inner_nonneg := ⋯, add_left := ⋯,
    smul_left := ⋯, definite := ⋯ }
-/
#guard_msgs in
#print Obelisk.Substrate.metricCore

/--
info: 'Obelisk.Substrate.metricCore_inner' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.metricCore_inner

/--
info: Obelisk.Substrate.metricCore_inner.{u_1} {E : Type u_1} [AddCommGroup E] [Module ℝ E]
  (J : Obelisk.Substrate.QuadraticLaw E) (h : Obelisk.Substrate.FormallyReal J) (x y : E) :
  inner ℝ x y = Obelisk.Substrate.metric J x y
-/
#guard_msgs in
#check Obelisk.Substrate.metricCore_inner

/--
info: def Obelisk.Substrate.leftTraceForm.{u_1} : {E : Type u_1} →
  [inst : AddCommGroup E] → [inst_1 : Module ℝ E] → Obelisk.Substrate.QuadraticLaw E → E → E → ℝ :=
fun {E : Type u_1} [AddCommGroup E] [Module ℝ E] (J : Obelisk.Substrate.QuadraticLaw E) (x y : E) =>
  3 *
    ((J.trace : E → ℝ) x * (J.trace : E → ℝ) y +
      Obelisk.Substrate.form J (Obelisk.Substrate.horizontal J x) (Obelisk.Substrate.horizontal J y))
-/
#guard_msgs in
#print Obelisk.Substrate.leftTraceForm

/--
info: 'Obelisk.Substrate.leftTraceForm_self' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.leftTraceForm_self

/--
info: Obelisk.Substrate.leftTraceForm_self.{u_1} {E : Type u_1} [AddCommGroup E] [Module ℝ E]
  (J : Obelisk.Substrate.QuadraticLaw E) (x : E) :
  Obelisk.Substrate.leftTraceForm J x x =
    3 *
      ((J.trace : E → ℝ) x ^ 2 +
        Obelisk.Substrate.form J (Obelisk.Substrate.horizontal J x) (Obelisk.Substrate.horizontal J x))
-/
#guard_msgs in
#check Obelisk.Substrate.leftTraceForm_self

/-! ## ObeliskV6.Analysis.Substrate.Spectral — `ObeliskV6/Analysis/Substrate/Spectral.lean` -/

/--
info: def Obelisk.Substrate.spectralIdempotent.{u_1} : {E : Type u_1} →
  [inst : AddCommGroup E] → [inst_1 : Module ℝ E] → Obelisk.Substrate.QuadraticLaw E → E → ℝ → E :=
fun {E : Type u_1} [AddCommGroup E] [Module ℝ E] (J : Obelisk.Substrate.QuadraticLaw E) (u : E) (s : ℝ) =>
  (1 / 2) • (J.e + s • u)
-/
#guard_msgs in
#print Obelisk.Substrate.spectralIdempotent

/--
info: 'Obelisk.Substrate.horizontal_mul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.horizontal_mul

/--
info: Obelisk.Substrate.horizontal_mul.{u_1} {E : Type u_1} [AddCommGroup E] [Module ℝ E]
  (J : Obelisk.Substrate.QuadraticLaw E) (u v : E) (hu : (J.trace : E → ℝ) u = 0) (hv : (J.trace : E → ℝ) v = 0) :
  J.mul u v = Obelisk.Substrate.form J u v • J.e
-/
#guard_msgs in
#check Obelisk.Substrate.horizontal_mul

/--
info: 'Obelisk.Substrate.spectral_square' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.spectral_square

/--
info: Obelisk.Substrate.spectral_square.{u_1} {E : Type u_1} [AddCommGroup E] [Module ℝ E]
  (J : Obelisk.Substrate.QuadraticLaw E) (u : E) (hu : (J.trace : E → ℝ) u = 0)
  (hn : Obelisk.Substrate.form J u u = 1) : J.mul u u = J.e
-/
#guard_msgs in
#check Obelisk.Substrate.spectral_square

/--
info: 'Obelisk.Substrate.spectral_idempotent' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.spectral_idempotent

/--
info: Obelisk.Substrate.spectral_idempotent.{u_1} {E : Type u_1} [AddCommGroup E] [Module ℝ E]
  (J : Obelisk.Substrate.QuadraticLaw E) (u : E) (hu : (J.trace : E → ℝ) u = 0) (hn : Obelisk.Substrate.form J u u = 1)
  (s : ℝ) (hs : s = 1 ∨ s = -1) :
  J.mul (Obelisk.Substrate.spectralIdempotent J u s) (Obelisk.Substrate.spectralIdempotent J u s) =
    Obelisk.Substrate.spectralIdempotent J u s
-/
#guard_msgs in
#check Obelisk.Substrate.spectral_idempotent

/--
info: 'Obelisk.Substrate.spectral_sum' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.spectral_sum

/--
info: Obelisk.Substrate.spectral_sum.{u_1} {E : Type u_1} [AddCommGroup E] [Module ℝ E] (J : Obelisk.Substrate.QuadraticLaw E)
  (u : E) : Obelisk.Substrate.spectralIdempotent J u 1 + Obelisk.Substrate.spectralIdempotent J u (-1) = J.e
-/
#guard_msgs in
#check Obelisk.Substrate.spectral_sum

/--
info: 'Obelisk.Substrate.spectral_orthogonal' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.spectral_orthogonal

/--
info: Obelisk.Substrate.spectral_orthogonal.{u_1} {E : Type u_1} [AddCommGroup E] [Module ℝ E]
  (J : Obelisk.Substrate.QuadraticLaw E) (u : E) (hu : (J.trace : E → ℝ) u = 0)
  (hn : Obelisk.Substrate.form J u u = 1) :
  J.mul (Obelisk.Substrate.spectralIdempotent J u 1) (Obelisk.Substrate.spectralIdempotent J u (-1)) = 0
-/
#guard_msgs in
#check Obelisk.Substrate.spectral_orthogonal

/--
info: 'Obelisk.Substrate.spectral_trace' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.spectral_trace

/--
info: Obelisk.Substrate.spectral_trace.{u_1} {E : Type u_1} [AddCommGroup E] [Module ℝ E]
  (J : Obelisk.Substrate.QuadraticLaw E) (u : E) (hu : (J.trace : E → ℝ) u = 0) (s : ℝ) :
  (J.trace : E → ℝ) (Obelisk.Substrate.spectralIdempotent J u s) = 1 / 2
-/
#guard_msgs in
#check Obelisk.Substrate.spectral_trace

/--
info: 'Obelisk.Substrate.spectral_horizontal' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.spectral_horizontal

/--
info: Obelisk.Substrate.spectral_horizontal.{u_1} {E : Type u_1} [AddCommGroup E] [Module ℝ E]
  (J : Obelisk.Substrate.QuadraticLaw E) (u : E) (hu : (J.trace : E → ℝ) u = 0) (s : ℝ) :
  Obelisk.Substrate.horizontal J (Obelisk.Substrate.spectralIdempotent J u s) = (s / 2) • u
-/
#guard_msgs in
#check Obelisk.Substrate.spectral_horizontal

/--
info: 'Obelisk.Substrate.spectral_leftTraceForm' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.spectral_leftTraceForm

/--
info: Obelisk.Substrate.spectral_leftTraceForm.{u_1} {E : Type u_1} [AddCommGroup E] [Module ℝ E]
  (J : Obelisk.Substrate.QuadraticLaw E) (u : E) (hu : (J.trace : E → ℝ) u = 0) (hn : Obelisk.Substrate.form J u u = 1)
  (s t : ℝ) :
  Obelisk.Substrate.leftTraceForm J (Obelisk.Substrate.spectralIdempotent J u s)
      (Obelisk.Substrate.spectralIdempotent J u t) =
    3 * (1 + s * t) / 4
-/
#guard_msgs in
#check Obelisk.Substrate.spectral_leftTraceForm

/--
info: 'Obelisk.Substrate.spectral_leftTraceForm_cross' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.spectral_leftTraceForm_cross

/--
info: Obelisk.Substrate.spectral_leftTraceForm_cross.{u_1} {E : Type u_1} [AddCommGroup E] [Module ℝ E]
  (J : Obelisk.Substrate.QuadraticLaw E) (u : E) (hu : (J.trace : E → ℝ) u = 0)
  (hn : Obelisk.Substrate.form J u u = 1) :
  Obelisk.Substrate.leftTraceForm J (Obelisk.Substrate.spectralIdempotent J u 1)
      (Obelisk.Substrate.spectralIdempotent J u (-1)) =
    0
-/
#guard_msgs in
#check Obelisk.Substrate.spectral_leftTraceForm_cross

/--
info: 'Obelisk.Substrate.unit_idempotent_cos_sq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.unit_idempotent_cos_sq

/--
info: Obelisk.Substrate.unit_idempotent_cos_sq.{u_1} {E : Type u_1} [AddCommGroup E] [Module ℝ E]
  (J : Obelisk.Substrate.QuadraticLaw E) (u : E) (hu : (J.trace : E → ℝ) u = 0)
  (hn : Obelisk.Substrate.form J u u = 1) :
  Obelisk.Substrate.leftTraceForm J J.e (Obelisk.Substrate.spectralIdempotent J u 1) ^ 2 /
      (Obelisk.Substrate.leftTraceForm J J.e J.e *
        Obelisk.Substrate.leftTraceForm J (Obelisk.Substrate.spectralIdempotent J u 1)
          (Obelisk.Substrate.spectralIdempotent J u 1)) =
    1 / 2
-/
#guard_msgs in
#check Obelisk.Substrate.unit_idempotent_cos_sq

/-! ## ObeliskV6.Analysis.Substrate.Setpoints — `ObeliskV6/Analysis/Substrate/Setpoints.lean` -/

/--
info: def Obelisk.Substrate.Exterior.{u_1} : {E : Type u_1} →
  [inst : AddCommGroup E] → [inst_1 : Module ℝ E] → Obelisk.Substrate.QuadraticLaw E → E → Prop :=
fun {E : Type u_1} [AddCommGroup E] [Module ℝ E] (J : Obelisk.Substrate.QuadraticLaw E) (x : E) =>
  ∃ (u : E) (lp : ℝ) (lm : ℝ),
    (J.trace : E → ℝ) u = 0 ∧
      Obelisk.Substrate.form J u u = 1 ∧
        0 < lp ∧
          lm < 0 ∧
            x = lp • Obelisk.Substrate.spectralIdempotent J u 1 + lm • Obelisk.Substrate.spectralIdempotent J u (-1)
-/
#guard_msgs in
#print Obelisk.Substrate.Exterior

/--
info: def Obelisk.Substrate.traceSetpoint.{u_1} : {E : Type u_1} →
  [inst : AddCommGroup E] → [inst_1 : Module ℝ E] → Obelisk.Substrate.QuadraticLaw E → E → ℝ → ℝ → E :=
fun {E : Type u_1} [AddCommGroup E] [Module ℝ E] (J : Obelisk.Substrate.QuadraticLaw E) (u : E) (lp lm : ℝ) =>
  (lp + lm) • Obelisk.Substrate.spectralIdempotent J u 1
-/
#guard_msgs in
#print Obelisk.Substrate.traceSetpoint

/--
info: def Obelisk.Substrate.splitSetpoint.{u_1} : {E : Type u_1} →
  [inst : AddCommGroup E] → [inst_1 : Module ℝ E] → Obelisk.Substrate.QuadraticLaw E → E → ℝ → ℝ → E :=
fun {E : Type u_1} [AddCommGroup E] [Module ℝ E] (J : Obelisk.Substrate.QuadraticLaw E) (u : E) (lp lm : ℝ) =>
  (lp - lm) • Obelisk.Substrate.spectralIdempotent J u 1
-/
#guard_msgs in
#print Obelisk.Substrate.splitSetpoint

/--
info: def Obelisk.Substrate.traceArm.{u_1} : {E : Type u_1} →
  [inst : AddCommGroup E] → [inst_1 : Module ℝ E] → Obelisk.Substrate.QuadraticLaw E → E → ℝ → ℝ → E :=
fun {E : Type u_1} [AddCommGroup E] [Module ℝ E] (J : Obelisk.Substrate.QuadraticLaw E) (u : E) (lp lm : ℝ) =>
  lm • (Obelisk.Substrate.spectralIdempotent J u (-1) - Obelisk.Substrate.spectralIdempotent J u 1)
-/
#guard_msgs in
#print Obelisk.Substrate.traceArm

/--
info: def Obelisk.Substrate.splitArm.{u_1} : {E : Type u_1} →
  [inst : AddCommGroup E] → [inst_1 : Module ℝ E] → Obelisk.Substrate.QuadraticLaw E → E → ℝ → E :=
fun {E : Type u_1} [AddCommGroup E] [Module ℝ E] (J : Obelisk.Substrate.QuadraticLaw E) (u : E) (lm : ℝ) => lm • J.e
-/
#guard_msgs in
#print Obelisk.Substrate.splitArm

/--
info: 'Obelisk.Substrate.trace_arm_decomposition' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.trace_arm_decomposition

/--
info: Obelisk.Substrate.trace_arm_decomposition.{u_1} {E : Type u_1} [AddCommGroup E] [Module ℝ E]
  (J : Obelisk.Substrate.QuadraticLaw E) (u : E) (lp lm : ℝ) :
  lp • Obelisk.Substrate.spectralIdempotent J u 1 + lm • Obelisk.Substrate.spectralIdempotent J u (-1) =
    Obelisk.Substrate.traceSetpoint J u lp lm + Obelisk.Substrate.traceArm J u lp lm
-/
#guard_msgs in
#check Obelisk.Substrate.trace_arm_decomposition

/--
info: 'Obelisk.Substrate.split_arm_decomposition' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.split_arm_decomposition

/--
info: Obelisk.Substrate.split_arm_decomposition.{u_1} {E : Type u_1} [AddCommGroup E] [Module ℝ E]
  (J : Obelisk.Substrate.QuadraticLaw E) (u : E) (lp lm : ℝ) :
  lp • Obelisk.Substrate.spectralIdempotent J u 1 + lm • Obelisk.Substrate.spectralIdempotent J u (-1) =
    Obelisk.Substrate.splitSetpoint J u lp lm + Obelisk.Substrate.splitArm J u lm
-/
#guard_msgs in
#check Obelisk.Substrate.split_arm_decomposition

/--
info: 'Obelisk.Substrate.traceArm_horizontal' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.traceArm_horizontal

/--
info: Obelisk.Substrate.traceArm_horizontal.{u_1} {E : Type u_1} [AddCommGroup E] [Module ℝ E]
  (J : Obelisk.Substrate.QuadraticLaw E) (u : E) (hu : (J.trace : E → ℝ) u = 0) (lp lm : ℝ) :
  Obelisk.Substrate.horizontal J (Obelisk.Substrate.traceArm J u lp lm) = -lm • u
-/
#guard_msgs in
#check Obelisk.Substrate.traceArm_horizontal

/--
info: 'Obelisk.Substrate.spectral_difference_horizontal' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.spectral_difference_horizontal

/--
info: Obelisk.Substrate.spectral_difference_horizontal.{u_1} {E : Type u_1} [AddCommGroup E] [Module ℝ E]
  (J : Obelisk.Substrate.QuadraticLaw E) (u : E) (hu : (J.trace : E → ℝ) u = 0) :
  Obelisk.Substrate.horizontal J
      (Obelisk.Substrate.spectralIdempotent J u (-1) - Obelisk.Substrate.spectralIdempotent J u 1) =
    -u
-/
#guard_msgs in
#check Obelisk.Substrate.spectral_difference_horizontal

/--
info: 'Obelisk.Substrate.traceArm_trace' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.traceArm_trace

/--
info: Obelisk.Substrate.traceArm_trace.{u_1} {E : Type u_1} [AddCommGroup E] [Module ℝ E]
  (J : Obelisk.Substrate.QuadraticLaw E) (u : E) (hu : (J.trace : E → ℝ) u = 0) (lp lm : ℝ) :
  (J.trace : E → ℝ) (Obelisk.Substrate.traceArm J u lp lm) = 0
-/
#guard_msgs in
#check Obelisk.Substrate.traceArm_trace

/--
info: 'Obelisk.Substrate.traceArm_form' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.traceArm_form

/--
info: Obelisk.Substrate.traceArm_form.{u_1} {E : Type u_1} [AddCommGroup E] [Module ℝ E]
  (J : Obelisk.Substrate.QuadraticLaw E) (u : E) (hu : (J.trace : E → ℝ) u = 0) (hn : Obelisk.Substrate.form J u u = 1)
  (lp lm : ℝ) :
  Obelisk.Substrate.form J (Obelisk.Substrate.horizontal J (Obelisk.Substrate.traceArm J u lp lm))
      (Obelisk.Substrate.horizontal J (Obelisk.Substrate.traceArm J u lp lm)) =
    lm ^ 2
-/
#guard_msgs in
#check Obelisk.Substrate.traceArm_form

/--
info: 'Obelisk.Substrate.setpoint_arm_norm_sq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.setpoint_arm_norm_sq

/--
info: Obelisk.Substrate.setpoint_arm_norm_sq.{u_1} {E : Type u_1} [AddCommGroup E] [Module ℝ E]
  (J : Obelisk.Substrate.QuadraticLaw E) (u : E) (hu : (J.trace : E → ℝ) u = 0) (hn : Obelisk.Substrate.form J u u = 1)
  (lp lm : ℝ) :
  Obelisk.Substrate.leftTraceForm J (Obelisk.Substrate.traceArm J u lp lm) (Obelisk.Substrate.traceArm J u lp lm) =
    Obelisk.Substrate.leftTraceForm J (Obelisk.Substrate.splitArm J u lm) (Obelisk.Substrate.splitArm J u lm)
-/
#guard_msgs in
#check Obelisk.Substrate.setpoint_arm_norm_sq

/--
info: 'Obelisk.Substrate.setpoint_arm_orthogonal' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.setpoint_arm_orthogonal

/--
info: Obelisk.Substrate.setpoint_arm_orthogonal.{u_1} {E : Type u_1} [AddCommGroup E] [Module ℝ E]
  (J : Obelisk.Substrate.QuadraticLaw E) (u : E) (hu : (J.trace : E → ℝ) u = 0) (hn : Obelisk.Substrate.form J u u = 1)
  (lp lm : ℝ) :
  Obelisk.Substrate.leftTraceForm J (Obelisk.Substrate.traceArm J u lp lm) (Obelisk.Substrate.splitArm J u lm) = 0
-/
#guard_msgs in
#check Obelisk.Substrate.setpoint_arm_orthogonal

/-! ## ObeliskV6.Analysis.Substrate.Polarity — `ObeliskV6/Analysis/Substrate/Polarity.lean` -/

/--
info: def Obelisk.Substrate.radius.{u_1} : {E : Type u_1} →
  [inst : AddCommGroup E] → [inst_1 : Module ℝ E] → Obelisk.Substrate.QuadraticLaw E → E → ℝ :=
fun {E : Type u_1} [AddCommGroup E] [Module ℝ E] (J : Obelisk.Substrate.QuadraticLaw E) (x : E) =>
  √(Obelisk.Substrate.form J (Obelisk.Substrate.horizontal J x) (Obelisk.Substrate.horizontal J x))
-/
#guard_msgs in
#print Obelisk.Substrate.radius

/--
info: 'Obelisk.Substrate.radius_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.radius_nonneg

/--
info: Obelisk.Substrate.radius_nonneg.{u_1} {E : Type u_1} [AddCommGroup E] [Module ℝ E]
  (J : Obelisk.Substrate.QuadraticLaw E) (x : E) : 0 ≤ Obelisk.Substrate.radius J x
-/
#guard_msgs in
#check Obelisk.Substrate.radius_nonneg

/--
info: 'Obelisk.Substrate.radius_sq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.radius_sq

/--
info: Obelisk.Substrate.radius_sq.{u_1} {E : Type u_1} [AddCommGroup E] [Module ℝ E] (J : Obelisk.Substrate.QuadraticLaw E)
  (h : Obelisk.Substrate.FormallyReal J) (x : E) :
  Obelisk.Substrate.radius J x ^ 2 =
    Obelisk.Substrate.form J (Obelisk.Substrate.horizontal J x) (Obelisk.Substrate.horizontal J x)
-/
#guard_msgs in
#check Obelisk.Substrate.radius_sq

/--
info: def Obelisk.Substrate.ConeBall.{u_1} : {E : Type u_1} →
  [inst : AddCommGroup E] → [inst_1 : Module ℝ E] → Obelisk.Substrate.QuadraticLaw E → Set E :=
fun {E : Type u_1} [AddCommGroup E] [Module ℝ E] (J : Obelisk.Substrate.QuadraticLaw E) =>
  {x : E | |(J.trace : E → ℝ) x| + Obelisk.Substrate.radius J x ≤ 1}
-/
#guard_msgs in
#print Obelisk.Substrate.ConeBall

/--
info: def Obelisk.Substrate.CylinderBall.{u_1} : {E : Type u_1} →
  [inst : AddCommGroup E] → [inst_1 : Module ℝ E] → Obelisk.Substrate.QuadraticLaw E → Set E :=
fun {E : Type u_1} [AddCommGroup E] [Module ℝ E] (J : Obelisk.Substrate.QuadraticLaw E) =>
  {x : E | max |(J.trace : E → ℝ) x| (Obelisk.Substrate.radius J x) ≤ 1}
-/
#guard_msgs in
#print Obelisk.Substrate.CylinderBall

/--
info: def Obelisk.Substrate.Rim.{u_1} : {E : Type u_1} →
  [inst : AddCommGroup E] → [inst_1 : Module ℝ E] → Obelisk.Substrate.QuadraticLaw E → Set E :=
fun {E : Type u_1} [AddCommGroup E] [Module ℝ E] (J : Obelisk.Substrate.QuadraticLaw E) =>
  {x : E | (J.trace : E → ℝ) x = 0 ∧ Obelisk.Substrate.radius J x = 1}
-/
#guard_msgs in
#print Obelisk.Substrate.Rim

/--
info: 'Obelisk.Substrate.mem_cone_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.mem_cone_iff

/--
info: Obelisk.Substrate.mem_cone_iff.{u_1} {E : Type u_1} [AddCommGroup E] [Module ℝ E] (J : Obelisk.Substrate.QuadraticLaw E)
  (x : E) : x ∈ Obelisk.Substrate.ConeBall J ↔ |(J.trace : E → ℝ) x| + Obelisk.Substrate.radius J x ≤ 1
-/
#guard_msgs in
#check Obelisk.Substrate.mem_cone_iff

/--
info: 'Obelisk.Substrate.mem_cylinder_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.mem_cylinder_iff

/--
info: Obelisk.Substrate.mem_cylinder_iff.{u_1} {E : Type u_1} [AddCommGroup E] [Module ℝ E]
  (J : Obelisk.Substrate.QuadraticLaw E) (x : E) :
  x ∈ Obelisk.Substrate.CylinderBall J ↔ max |(J.trace : E → ℝ) x| (Obelisk.Substrate.radius J x) ≤ 1
-/
#guard_msgs in
#check Obelisk.Substrate.mem_cylinder_iff

/--
info: 'Obelisk.Substrate.mem_rim_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.mem_rim_iff

/--
info: Obelisk.Substrate.mem_rim_iff.{u_1} {E : Type u_1} [AddCommGroup E] [Module ℝ E] (J : Obelisk.Substrate.QuadraticLaw E)
  (x : E) : x ∈ Obelisk.Substrate.Rim J ↔ (J.trace : E → ℝ) x = 0 ∧ Obelisk.Substrate.radius J x = 1
-/
#guard_msgs in
#check Obelisk.Substrate.mem_rim_iff

/--
info: 'Obelisk.Substrate.cone_subset_cylinder' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.cone_subset_cylinder

/--
info: Obelisk.Substrate.cone_subset_cylinder.{u_1} {E : Type u_1} [AddCommGroup E] [Module ℝ E]
  (J : Obelisk.Substrate.QuadraticLaw E) (x : E) :
  x ∈ Obelisk.Substrate.ConeBall J → x ∈ Obelisk.Substrate.CylinderBall J
-/
#guard_msgs in
#check Obelisk.Substrate.cone_subset_cylinder

/--
info: 'Obelisk.Substrate.rim_subset_cone' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.rim_subset_cone

/--
info: Obelisk.Substrate.rim_subset_cone.{u_1} {E : Type u_1} [AddCommGroup E] [Module ℝ E]
  (J : Obelisk.Substrate.QuadraticLaw E) (x : E) : x ∈ Obelisk.Substrate.Rim J → x ∈ Obelisk.Substrate.ConeBall J
-/
#guard_msgs in
#check Obelisk.Substrate.rim_subset_cone

/--
info: 'Obelisk.Substrate.rim_subset_cylinder' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.rim_subset_cylinder

/--
info: Obelisk.Substrate.rim_subset_cylinder.{u_1} {E : Type u_1} [AddCommGroup E] [Module ℝ E]
  (J : Obelisk.Substrate.QuadraticLaw E) (x : E) : x ∈ Obelisk.Substrate.Rim J → x ∈ Obelisk.Substrate.CylinderBall J
-/
#guard_msgs in
#check Obelisk.Substrate.rim_subset_cylinder

/--
info: 'Obelisk.Substrate.cone_boundary_subset_cylinder_boundary' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.cone_boundary_subset_cylinder_boundary

/--
info: Obelisk.Substrate.cone_boundary_subset_cylinder_boundary.{u_1} {E : Type u_1} [AddCommGroup E] [Module ℝ E]
  (J : Obelisk.Substrate.QuadraticLaw E) (x : E) (hx : |(J.trace : E → ℝ) x| + Obelisk.Substrate.radius J x = 1) :
  max |(J.trace : E → ℝ) x| (Obelisk.Substrate.radius J x) ≤ 1
-/
#guard_msgs in
#check Obelisk.Substrate.cone_boundary_subset_cylinder_boundary

/--
info: 'Obelisk.Substrate.cylinder_boundary_subset_cone_boundary_of_rim' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.cylinder_boundary_subset_cone_boundary_of_rim

/--
info: Obelisk.Substrate.cylinder_boundary_subset_cone_boundary_of_rim.{u_1} {E : Type u_1} [AddCommGroup E] [Module ℝ E]
  (J : Obelisk.Substrate.QuadraticLaw E) (x : E) (hx : x ∈ Obelisk.Substrate.Rim J) :
  |(J.trace : E → ℝ) x| + Obelisk.Substrate.radius J x = 1
-/
#guard_msgs in
#check Obelisk.Substrate.cylinder_boundary_subset_cone_boundary_of_rim

/--
info: 'Obelisk.Substrate.common_rim' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.common_rim

/--
info: Obelisk.Substrate.common_rim.{u_1} {E : Type u_1} [AddCommGroup E] [Module ℝ E] (J : Obelisk.Substrate.QuadraticLaw E)
  (x : E) (hr : Obelisk.Substrate.radius J x ≠ 0) (hcone : |(J.trace : E → ℝ) x| + Obelisk.Substrate.radius J x = 1)
  (hcyl : max |(J.trace : E → ℝ) x| (Obelisk.Substrate.radius J x) = 1) : x ∈ Obelisk.Substrate.Rim J
-/
#guard_msgs in
#check Obelisk.Substrate.common_rim

/--
info: 'Obelisk.Substrate.cone_radius_eq_one_of_rim' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.cone_radius_eq_one_of_rim

/--
info: Obelisk.Substrate.cone_radius_eq_one_of_rim.{u_1} {E : Type u_1} [AddCommGroup E] [Module ℝ E]
  (J : Obelisk.Substrate.QuadraticLaw E) (h : Obelisk.Substrate.FormallyReal J) (x : E)
  (hx : x ∈ Obelisk.Substrate.Rim J) :
  Obelisk.Substrate.form J (Obelisk.Substrate.horizontal J x) (Obelisk.Substrate.horizontal J x) = 1
-/
#guard_msgs in
#check Obelisk.Substrate.cone_radius_eq_one_of_rim

/--
info: def Obelisk.Substrate.lateralRadialSetpoint.{u_1} : {E : Type u_1} →
  [inst : AddCommGroup E] → [inst_1 : Module ℝ E] → Obelisk.Substrate.QuadraticLaw E → ℝ → E → E :=
fun {E : Type u_1} [AddCommGroup E] [Module ℝ E] (J : Obelisk.Substrate.QuadraticLaw E) (α : ℝ) (u : E) =>
  α • J.e + (1 - α) • u
-/
#guard_msgs in
#print Obelisk.Substrate.lateralRadialSetpoint

/--
info: def Obelisk.Substrate.lateralAxialSetpoint.{u_1} : {E : Type u_1} →
  [inst : AddCommGroup E] → [inst_1 : Module ℝ E] → Obelisk.Substrate.QuadraticLaw E → ℝ → E → E :=
fun {E : Type u_1} [AddCommGroup E] [Module ℝ E] (J : Obelisk.Substrate.QuadraticLaw E) (ρ : ℝ) (u : E) =>
  (1 - ρ) • J.e + ρ • u
-/
#guard_msgs in
#print Obelisk.Substrate.lateralAxialSetpoint

/--
info: 'Obelisk.Substrate.lateralRadialSetpoint_on_cone_boundary' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.lateralRadialSetpoint_on_cone_boundary

/--
info: Obelisk.Substrate.lateralRadialSetpoint_on_cone_boundary.{u_1} {E : Type u_1} [AddCommGroup E] [Module ℝ E]
  (J : Obelisk.Substrate.QuadraticLaw E) {α : ℝ} {u : E} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hu : (J.trace : E → ℝ) u = 0)
  (hn : Obelisk.Substrate.form J u u = 1) :
  |(J.trace : E → ℝ) (Obelisk.Substrate.lateralRadialSetpoint J α u)| +
      Obelisk.Substrate.radius J (Obelisk.Substrate.lateralRadialSetpoint J α u) =
    1
-/
#guard_msgs in
#check Obelisk.Substrate.lateralRadialSetpoint_on_cone_boundary

/--
info: 'Obelisk.Substrate.lateralAxialSetpoint_on_cone_boundary' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.lateralAxialSetpoint_on_cone_boundary

/--
info: Obelisk.Substrate.lateralAxialSetpoint_on_cone_boundary.{u_1} {E : Type u_1} [AddCommGroup E] [Module ℝ E]
  (J : Obelisk.Substrate.QuadraticLaw E) {ρ : ℝ} {u : E} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (hu : (J.trace : E → ℝ) u = 0)
  (hn : Obelisk.Substrate.form J u u = 1) :
  |(J.trace : E → ℝ) (Obelisk.Substrate.lateralAxialSetpoint J ρ u)| +
      Obelisk.Substrate.radius J (Obelisk.Substrate.lateralAxialSetpoint J ρ u) =
    1
-/
#guard_msgs in
#check Obelisk.Substrate.lateralAxialSetpoint_on_cone_boundary

/--
info: 'Obelisk.Substrate.lateral_setpoint_arms_equal_and_orthogonal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.lateral_setpoint_arms_equal_and_orthogonal

/--
info: Obelisk.Substrate.lateral_setpoint_arms_equal_and_orthogonal.{u_1} {E : Type u_1} [AddCommGroup E] [Module ℝ E]
  (J : Obelisk.Substrate.QuadraticLaw E) (α ρ : ℝ) {u : E} (hu : (J.trace : E → ℝ) u = 0)
  (hn : Obelisk.Substrate.form J u u = 1) :
  have x := α • J.e + ρ • u;
  have armR := x - Obelisk.Substrate.lateralRadialSetpoint J α u;
  have armV := x - Obelisk.Substrate.lateralAxialSetpoint J ρ u;
  Obelisk.Substrate.leftTraceForm J armR armR = 3 * (α + ρ - 1) ^ 2 ∧
    Obelisk.Substrate.leftTraceForm J armV armV = 3 * (α + ρ - 1) ^ 2 ∧ Obelisk.Substrate.leftTraceForm J armR armV = 0
-/
#guard_msgs in
#check Obelisk.Substrate.lateral_setpoint_arms_equal_and_orthogonal

/-! ## ObeliskV6.Analysis.Substrate.Dual — `ObeliskV6/Analysis/Substrate/Dual.lean` -/

/--
info: 'Obelisk.Substrate.form_add_both' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.form_add_both

/--
info: Obelisk.Substrate.form_add_both.{u_1} {E : Type u_1} [AddCommGroup E] [Module ℝ E]
  (J : Obelisk.Substrate.QuadraticLaw E) (x y z w : E) :
  Obelisk.Substrate.form J (x + y) (z + w) =
    Obelisk.Substrate.form J x z + Obelisk.Substrate.form J x w + Obelisk.Substrate.form J y z +
      Obelisk.Substrate.form J y w
-/
#guard_msgs in
#check Obelisk.Substrate.form_add_both

/--
info: 'Obelisk.Substrate.form_sub_both' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.form_sub_both

/--
info: Obelisk.Substrate.form_sub_both.{u_1} {E : Type u_1} [AddCommGroup E] [Module ℝ E]
  (J : Obelisk.Substrate.QuadraticLaw E) (x y z w : E) :
  Obelisk.Substrate.form J (x - y) (z - w) =
    Obelisk.Substrate.form J x z - Obelisk.Substrate.form J x w - Obelisk.Substrate.form J y z +
      Obelisk.Substrate.form J y w
-/
#guard_msgs in
#check Obelisk.Substrate.form_sub_both

/--
info: 'Obelisk.Substrate.form_neg_left' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.form_neg_left

/--
info: Obelisk.Substrate.form_neg_left.{u_1} {E : Type u_1} [AddCommGroup E] [Module ℝ E]
  (J : Obelisk.Substrate.QuadraticLaw E) (x y : E) : Obelisk.Substrate.form J (-x) y = -Obelisk.Substrate.form J x y
-/
#guard_msgs in
#check Obelisk.Substrate.form_neg_left

/--
info: 'Obelisk.Substrate.form_neg_right' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.form_neg_right

/--
info: Obelisk.Substrate.form_neg_right.{u_1} {E : Type u_1} [AddCommGroup E] [Module ℝ E]
  (J : Obelisk.Substrate.QuadraticLaw E) (x y : E) : Obelisk.Substrate.form J x (-y) = -Obelisk.Substrate.form J x y
-/
#guard_msgs in
#check Obelisk.Substrate.form_neg_right

/--
info: 'Obelisk.Substrate.metric_cauchy_schwarz' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.metric_cauchy_schwarz

/--
info: Obelisk.Substrate.metric_cauchy_schwarz.{u_1} {E : Type u_1} [AddCommGroup E] [Module ℝ E]
  (J : Obelisk.Substrate.QuadraticLaw E) (h : Obelisk.Substrate.FormallyReal J) (x y : E) :
  Obelisk.Substrate.metric J x y * Obelisk.Substrate.metric J x y ≤
    Obelisk.Substrate.metric J x x * Obelisk.Substrate.metric J y y
-/
#guard_msgs in
#check Obelisk.Substrate.metric_cauchy_schwarz

/--
info: 'Obelisk.Substrate.form_mul_le_mul_sqrt' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.form_mul_le_mul_sqrt

/--
info: Obelisk.Substrate.form_mul_le_mul_sqrt.{u_1} {E : Type u_1} [AddCommGroup E] [Module ℝ E]
  (J : Obelisk.Substrate.QuadraticLaw E) (h : Obelisk.Substrate.FormallyReal J) {u v : E} (hu : (J.trace : E → ℝ) u = 0)
  (hv : (J.trace : E → ℝ) v = 0) :
  Obelisk.Substrate.form J u v * Obelisk.Substrate.form J u v ≤
    Obelisk.Substrate.form J u u * Obelisk.Substrate.form J v v
-/
#guard_msgs in
#check Obelisk.Substrate.form_mul_le_mul_sqrt

/--
info: 'Obelisk.Substrate.form_le_radius_mul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.form_le_radius_mul

/--
info: Obelisk.Substrate.form_le_radius_mul.{u_1} {E : Type u_1} [AddCommGroup E] [Module ℝ E]
  (J : Obelisk.Substrate.QuadraticLaw E) (h : Obelisk.Substrate.FormallyReal J) (x y : E) :
  Obelisk.Substrate.form J (Obelisk.Substrate.horizontal J x) (Obelisk.Substrate.horizontal J y) ≤
    Obelisk.Substrate.radius J x * Obelisk.Substrate.radius J y
-/
#guard_msgs in
#check Obelisk.Substrate.form_le_radius_mul

/--
info: 'Obelisk.Substrate.metric_le_of_cone' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.metric_le_of_cone

/--
info: Obelisk.Substrate.metric_le_of_cone.{u_1} {E : Type u_1} [AddCommGroup E] [Module ℝ E]
  (J : Obelisk.Substrate.QuadraticLaw E) (h : Obelisk.Substrate.FormallyReal J) {x y : E}
  (hx : |(J.trace : E → ℝ) x| + Obelisk.Substrate.radius J x ≤ 1) (hy : y ∈ Obelisk.Substrate.CylinderBall J) :
  Obelisk.Substrate.metric J x y ≤ 1
-/
#guard_msgs in
#check Obelisk.Substrate.metric_le_of_cone

/--
info: 'Obelisk.Substrate.cylinder_iff_polar' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.cylinder_iff_polar

/--
info: Obelisk.Substrate.cylinder_iff_polar.{u_1} {E : Type u_1} [AddCommGroup E] [Module ℝ E]
  (J : Obelisk.Substrate.QuadraticLaw E) (h : Obelisk.Substrate.FormallyReal J) (y : E) :
  y ∈ Obelisk.Substrate.CylinderBall J ↔ ∀ x ∈ Obelisk.Substrate.ConeBall J, Obelisk.Substrate.metric J x y ≤ 1
-/
#guard_msgs in
#check Obelisk.Substrate.cylinder_iff_polar

/-! ## ObeliskV6.Analysis.Substrate.Circular — `ObeliskV6/Analysis/Substrate/Circular.lean` -/

/--
info: 'Obelisk.Substrate.spin3_horizontal_form' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.spin3_horizontal_form

/--
info: Obelisk.Substrate.spin3_horizontal_form (x y : Obelisk.Substrate.Spin3) :
  Obelisk.Substrate.form Obelisk.Substrate.spin3Law (Obelisk.Substrate.horizontal Obelisk.Substrate.spin3Law x)
      (Obelisk.Substrate.horizontal Obelisk.Substrate.spin3Law y) =
    x.2.1 * y.2.1 + x.2.2 * y.2.2
-/
#guard_msgs in
#check Obelisk.Substrate.spin3_horizontal_form

/--
info: 'Obelisk.Substrate.spin3_leftTraceForm' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.spin3_leftTraceForm

/--
info: Obelisk.Substrate.spin3_leftTraceForm (x y : Obelisk.Substrate.Spin3) :
  Obelisk.Substrate.leftTraceForm Obelisk.Substrate.spin3Law x y = 3 * (x.1 * y.1 + x.2.1 * y.2.1 + x.2.2 * y.2.2)
-/
#guard_msgs in
#check Obelisk.Substrate.spin3_leftTraceForm

/--
info: def Obelisk.Substrate.tangent : ℝ → ℝ → ℝ → Obelisk.Substrate.Spin3 :=
fun (a b c : ℝ) => (a, b, c)
-/
#guard_msgs in
#print Obelisk.Substrate.tangent

/--
info: 'Obelisk.Substrate.tangent_inner' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.tangent_inner

/--
info: Obelisk.Substrate.tangent_inner (a b c a' b' c' : ℝ) :
  Obelisk.Substrate.leftTraceForm Obelisk.Substrate.spin3Law (Obelisk.Substrate.tangent a b c)
      (Obelisk.Substrate.tangent a' b' c') =
    3 * (a * a' + b * b' + c * c')
-/
#guard_msgs in
#check Obelisk.Substrate.tangent_inner

/--
info: 'Obelisk.Substrate.cone_s_form' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.cone_s_form

/--
info: Obelisk.Substrate.cone_s_form (s θ : ℝ) :
  Obelisk.Substrate.leftTraceForm Obelisk.Substrate.spin3Law (Obelisk.Substrate.tangent 1 (Real.cos θ) (Real.sin θ))
      (Obelisk.Substrate.tangent 1 (Real.cos θ) (Real.sin θ)) =
    6
-/
#guard_msgs in
#check Obelisk.Substrate.cone_s_form

/--
info: 'Obelisk.Substrate.cone_s_cross' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.cone_s_cross

/--
info: Obelisk.Substrate.cone_s_cross (s θ : ℝ) :
  Obelisk.Substrate.leftTraceForm Obelisk.Substrate.spin3Law (Obelisk.Substrate.tangent 1 (Real.cos θ) (Real.sin θ))
      (Obelisk.Substrate.tangent 0 (-s * Real.sin θ) (s * Real.cos θ)) =
    0
-/
#guard_msgs in
#check Obelisk.Substrate.cone_s_cross

/--
info: 'Obelisk.Substrate.cone_theta_form' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.cone_theta_form

/--
info: Obelisk.Substrate.cone_theta_form (s θ : ℝ) :
  Obelisk.Substrate.leftTraceForm Obelisk.Substrate.spin3Law
      (Obelisk.Substrate.tangent 0 (-s * Real.sin θ) (s * Real.cos θ))
      (Obelisk.Substrate.tangent 0 (-s * Real.sin θ) (s * Real.cos θ)) =
    3 * s ^ 2
-/
#guard_msgs in
#check Obelisk.Substrate.cone_theta_form

/--
info: 'Obelisk.Substrate.cylinder_t_form' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.cylinder_t_form

/--
info: Obelisk.Substrate.cylinder_t_form (t θ : ℝ) :
  Obelisk.Substrate.leftTraceForm Obelisk.Substrate.spin3Law (Obelisk.Substrate.tangent 1 0 0)
      (Obelisk.Substrate.tangent 1 0 0) =
    3
-/
#guard_msgs in
#check Obelisk.Substrate.cylinder_t_form

/--
info: 'Obelisk.Substrate.cylinder_cross' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.cylinder_cross

/--
info: Obelisk.Substrate.cylinder_cross (t θ : ℝ) :
  Obelisk.Substrate.leftTraceForm Obelisk.Substrate.spin3Law (Obelisk.Substrate.tangent 1 0 0)
      (Obelisk.Substrate.tangent 0 (-Real.sin θ) (Real.cos θ)) =
    0
-/
#guard_msgs in
#check Obelisk.Substrate.cylinder_cross

/--
info: 'Obelisk.Substrate.cylinder_theta_form' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.cylinder_theta_form

/--
info: Obelisk.Substrate.cylinder_theta_form (t θ : ℝ) :
  Obelisk.Substrate.leftTraceForm Obelisk.Substrate.spin3Law (Obelisk.Substrate.tangent 0 (-Real.sin θ) (Real.cos θ))
      (Obelisk.Substrate.tangent 0 (-Real.sin θ) (Real.cos θ)) =
    3
-/
#guard_msgs in
#check Obelisk.Substrate.cylinder_theta_form

/--
info: def Obelisk.Substrate.coneForm : ℝ → ℝ × ℝ × ℝ :=
fun (s : ℝ) => (6, 0, 3 * s ^ 2)
-/
#guard_msgs in
#print Obelisk.Substrate.coneForm

/--
info: def Obelisk.Substrate.cylinderForm : ℝ × ℝ × ℝ :=
(3, 0, 3)
-/
#guard_msgs in
#print Obelisk.Substrate.cylinderForm

/--
info: 'Obelisk.Substrate.coneForm_det' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.coneForm_det

/--
info: Obelisk.Substrate.coneForm_det (s : ℝ) (hs : s ≠ 0) :
  (Obelisk.Substrate.coneForm s).1 * (Obelisk.Substrate.coneForm s).2.2 - (Obelisk.Substrate.coneForm s).2.1 ^ 2 ≠ 0
-/
#guard_msgs in
#check Obelisk.Substrate.coneForm_det

/--
info: 'Obelisk.Substrate.cylinderForm_det' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.cylinderForm_det

/--
info: Obelisk.Substrate.cylinderForm_det :
  Obelisk.Substrate.cylinderForm.1 * Obelisk.Substrate.cylinderForm.2.2 - Obelisk.Substrate.cylinderForm.2.1 ^ 2 ≠ 0
-/
#guard_msgs in
#check Obelisk.Substrate.cylinderForm_det

/--
info: def Obelisk.Substrate.coneChart : ℝ → ℝ → ℝ × ℝ :=
fun (s θ : ℝ) => (√6 * s, θ / √2)
-/
#guard_msgs in
#print Obelisk.Substrate.coneChart

/--
info: 'Obelisk.Substrate.coneChart_flat' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.coneChart_flat

/--
info: Obelisk.Substrate.coneChart_flat (s θ : ℝ) (hs : 0 < s) :
  (Obelisk.Substrate.coneForm s).1 / √6 ^ 2 = 1 ∧ (Obelisk.Substrate.coneForm s).2.2 * √2 ^ 2 / s ^ 2 = 6
-/
#guard_msgs in
#check Obelisk.Substrate.coneChart_flat

/--
info: 'Obelisk.Substrate.cylinderChart_flat' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.cylinderChart_flat

/--
info: Obelisk.Substrate.cylinderChart_flat : Obelisk.Substrate.cylinderForm = (3, 0, 3)
-/
#guard_msgs in
#check Obelisk.Substrate.cylinderChart_flat

/-! ## ObeliskV6.Analysis.Substrate.Volumes — `ObeliskV6/Analysis/Substrate/Volumes.lean` -/

/--
info: def Obelisk.Substrate.fromRevolution : Obelisk.Substrate.Revolution.Point ≃ₗ[ℝ] Obelisk.Substrate.Spin3 :=
{ toFun := fun (p : Obelisk.Substrate.Revolution.Point) => (p.2, p.1.ofLp 0, p.1.ofLp 1),
  map_add' := Obelisk.Substrate.fromRevolution._proof_2, map_smul' := Obelisk.Substrate.fromRevolution._proof_3,
  invFun := fun (p : Obelisk.Substrate.Spin3) =>
    (((WithLp.equiv 2 (Fin 2 → ℝ)).symm : (Fin 2 → ℝ) → WithLp 2 (Fin 2 → ℝ)) ![p.2.1, p.2.2], p.1),
  left_inv := Obelisk.Substrate.fromRevolution._proof_5, right_inv := Obelisk.Substrate.fromRevolution._proof_6 }
-/
#guard_msgs in
#print Obelisk.Substrate.fromRevolution

/--
info: 'Obelisk.Substrate.horizontal_norm_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.horizontal_norm_eq

/--
info: Obelisk.Substrate.horizontal_norm_eq (p : Obelisk.Substrate.Revolution.Point) :
  ‖p.1‖ =
    √(((Obelisk.Substrate.fromRevolution : Obelisk.Substrate.Revolution.Point → Obelisk.Substrate.Spin3) p).2.1 ^ 2 +
        ((Obelisk.Substrate.fromRevolution : Obelisk.Substrate.Revolution.Point → Obelisk.Substrate.Spin3) p).2.2 ^ 2)
-/
#guard_msgs in
#check Obelisk.Substrate.horizontal_norm_eq

/--
info: 'Obelisk.Substrate.fromRevolution_continuous' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.fromRevolution_continuous

/--
info: Obelisk.Substrate.fromRevolution_continuous :
  Continuous (⇑Obelisk.Substrate.fromRevolution : Obelisk.Substrate.Revolution.Point → Obelisk.Substrate.Spin3)
-/
#guard_msgs in
#check Obelisk.Substrate.fromRevolution_continuous

/--
info: 'Obelisk.Substrate.fromRevolution_symm_continuous' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.fromRevolution_symm_continuous

/--
info: Obelisk.Substrate.fromRevolution_symm_continuous :
  Continuous (⇑Obelisk.Substrate.fromRevolution.symm : Obelisk.Substrate.Spin3 → Obelisk.Substrate.Revolution.Point)
-/
#guard_msgs in
#check Obelisk.Substrate.fromRevolution_symm_continuous

/--
info: def Obelisk.Substrate.spinCone : Set Obelisk.Substrate.Spin3 :=
{p : Obelisk.Substrate.Spin3 | 0 ≤ p.1 ∧ p.1 ≤ 1 ∧ p.2.1 ^ 2 + p.2.2 ^ 2 ≤ (1 - p.1) ^ 2}
-/
#guard_msgs in
#print Obelisk.Substrate.spinCone

/--
info: def Obelisk.Substrate.spinCylinder : Set Obelisk.Substrate.Spin3 :=
{p : Obelisk.Substrate.Spin3 | 0 ≤ p.1 ∧ p.1 ≤ 1 ∧ p.2.1 ^ 2 + p.2.2 ^ 2 ≤ 1}
-/
#guard_msgs in
#print Obelisk.Substrate.spinCylinder

/--
info: def Obelisk.Substrate.spinHalfBall : Set Obelisk.Substrate.Spin3 :=
{p : Obelisk.Substrate.Spin3 | 0 ≤ p.1 ∧ p.1 ≤ 1 ∧ p.2.1 ^ 2 + p.2.2 ^ 2 ≤ 1 - p.1 ^ 2}
-/
#guard_msgs in
#print Obelisk.Substrate.spinHalfBall

/--
info: def Obelisk.Substrate.halfBall : Set Obelisk.Substrate.Revolution.Point :=
{p : Obelisk.Substrate.Revolution.Point | 0 ≤ p.2 ∧ p.2 ≤ 1 ∧ ‖p.1‖ ^ 2 ≤ 1 - p.2 ^ 2}
-/
#guard_msgs in
#print Obelisk.Substrate.halfBall

/--
info: 'Obelisk.Substrate.spinCone_preimage' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.spinCone_preimage

/--
info: Obelisk.Substrate.spinCone_preimage :
  Obelisk.Substrate.spinCone =
    (⇑Obelisk.Substrate.fromRevolution.symm : Obelisk.Substrate.Spin3 → Obelisk.Substrate.Revolution.Point) ⁻¹'
      Obelisk.Substrate.Revolution.cone
-/
#guard_msgs in
#check Obelisk.Substrate.spinCone_preimage

/--
info: 'Obelisk.Substrate.spinCylinder_preimage' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.spinCylinder_preimage

/--
info: Obelisk.Substrate.spinCylinder_preimage :
  Obelisk.Substrate.spinCylinder =
    (⇑Obelisk.Substrate.fromRevolution.symm : Obelisk.Substrate.Spin3 → Obelisk.Substrate.Revolution.Point) ⁻¹'
      Obelisk.Substrate.Revolution.cylinder
-/
#guard_msgs in
#check Obelisk.Substrate.spinCylinder_preimage

/--
info: 'Obelisk.Substrate.spinHalfBall_preimage' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.spinHalfBall_preimage

/--
info: Obelisk.Substrate.spinHalfBall_preimage :
  Obelisk.Substrate.spinHalfBall =
    (⇑Obelisk.Substrate.fromRevolution.symm : Obelisk.Substrate.Spin3 → Obelisk.Substrate.Revolution.Point) ⁻¹'
      Obelisk.Substrate.halfBall
-/
#guard_msgs in
#check Obelisk.Substrate.spinHalfBall_preimage

/--
info: def Obelisk.Substrate.spinVolume : MeasureTheory.Measure Obelisk.Substrate.Spin3 :=
MeasureTheory.Measure.map
  (⇑Obelisk.Substrate.fromRevolution : Obelisk.Substrate.Revolution.Point → Obelisk.Substrate.Spin3)
  MeasureTheory.volume
-/
#guard_msgs in
#print Obelisk.Substrate.spinVolume

/--
info: 'Obelisk.Substrate.spinCone_volume' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.spinCone_volume

/--
info: Obelisk.Substrate.spinCone_volume :
  (Obelisk.Substrate.spinVolume : Set Obelisk.Substrate.Spin3 → ENNReal) Obelisk.Substrate.spinCone =
    ENNReal.ofReal (Real.pi / 3)
-/
#guard_msgs in
#check Obelisk.Substrate.spinCone_volume

/--
info: 'Obelisk.Substrate.spinCylinder_volume' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.spinCylinder_volume

/--
info: Obelisk.Substrate.spinCylinder_volume :
  (Obelisk.Substrate.spinVolume : Set Obelisk.Substrate.Spin3 → ENNReal) Obelisk.Substrate.spinCylinder =
    ENNReal.ofReal Real.pi
-/
#guard_msgs in
#check Obelisk.Substrate.spinCylinder_volume

/--
info: 'Obelisk.Substrate.halfBall_volume' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.halfBall_volume

/--
info: Obelisk.Substrate.halfBall_volume :
  (MeasureTheory.volume : Set Obelisk.Substrate.Revolution.Point → ENNReal) Obelisk.Substrate.halfBall =
    ENNReal.ofReal (2 * Real.pi / 3)
-/
#guard_msgs in
#check Obelisk.Substrate.halfBall_volume

/--
info: 'Obelisk.Substrate.spinHalfBall_volume' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.spinHalfBall_volume

/--
info: Obelisk.Substrate.spinHalfBall_volume :
  (Obelisk.Substrate.spinVolume : Set Obelisk.Substrate.Spin3 → ENNReal) Obelisk.Substrate.spinHalfBall =
    ENNReal.ofReal (2 * Real.pi / 3)
-/
#guard_msgs in
#check Obelisk.Substrate.spinHalfBall_volume

/--
info: 'Obelisk.Substrate.spin_volume_ratio_1_2_3' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.spin_volume_ratio_1_2_3

/--
info: Obelisk.Substrate.spin_volume_ratio_1_2_3 :
  (Obelisk.Substrate.spinVolume : Set Obelisk.Substrate.Spin3 → ENNReal) Obelisk.Substrate.spinCone =
      ENNReal.ofReal (Real.pi / 3) ∧
    (Obelisk.Substrate.spinVolume : Set Obelisk.Substrate.Spin3 → ENNReal) Obelisk.Substrate.spinHalfBall =
        ENNReal.ofReal (2 * Real.pi / 3) ∧
      (Obelisk.Substrate.spinVolume : Set Obelisk.Substrate.Spin3 → ENNReal) Obelisk.Substrate.spinCylinder =
        ENNReal.ofReal Real.pi
-/
#guard_msgs in
#check Obelisk.Substrate.spin_volume_ratio_1_2_3

/--
info: 'Obelisk.Substrate.spin3_radius_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.spin3_radius_eq

/--
info: Obelisk.Substrate.spin3_radius_eq (p : Obelisk.Substrate.Spin3) :
  Obelisk.Substrate.radius Obelisk.Substrate.spin3Law p = √(p.2.1 ^ 2 + p.2.2 ^ 2)
-/
#guard_msgs in
#check Obelisk.Substrate.spin3_radius_eq

/--
info: 'Obelisk.Substrate.spin3_metric_self_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.spin3_metric_self_eq

/--
info: Obelisk.Substrate.spin3_metric_self_eq (p : Obelisk.Substrate.Spin3) :
  Obelisk.Substrate.metric Obelisk.Substrate.spin3Law p p = p.1 ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2
-/
#guard_msgs in
#check Obelisk.Substrate.spin3_metric_self_eq

/--
info: 'Obelisk.Substrate.spinCone_eq_coneBall' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.spinCone_eq_coneBall

/--
info: Obelisk.Substrate.spinCone_eq_coneBall :
  Obelisk.Substrate.spinCone =
    {p : Obelisk.Substrate.Spin3 |
      p ∈ Obelisk.Substrate.ConeBall Obelisk.Substrate.spin3Law ∧
        0 ≤ (Obelisk.Substrate.spin3Law.trace : Obelisk.Substrate.Spin3 → ℝ) p}
-/
#guard_msgs in
#check Obelisk.Substrate.spinCone_eq_coneBall

/--
info: 'Obelisk.Substrate.spinHalfBall_eq_metricBall' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.spinHalfBall_eq_metricBall

/--
info: Obelisk.Substrate.spinHalfBall_eq_metricBall :
  Obelisk.Substrate.spinHalfBall =
    {p : Obelisk.Substrate.Spin3 |
      0 ≤ (Obelisk.Substrate.spin3Law.trace : Obelisk.Substrate.Spin3 → ℝ) p ∧
        Obelisk.Substrate.metric Obelisk.Substrate.spin3Law p p ≤ 1}
-/
#guard_msgs in
#check Obelisk.Substrate.spinHalfBall_eq_metricBall

/--
info: 'Obelisk.Substrate.spinCylinder_eq_cylinderBall' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.spinCylinder_eq_cylinderBall

/--
info: Obelisk.Substrate.spinCylinder_eq_cylinderBall :
  Obelisk.Substrate.spinCylinder =
    {p : Obelisk.Substrate.Spin3 |
      p ∈ Obelisk.Substrate.CylinderBall Obelisk.Substrate.spin3Law ∧
        0 ≤ (Obelisk.Substrate.spin3Law.trace : Obelisk.Substrate.Spin3 → ℝ) p}
-/
#guard_msgs in
#check Obelisk.Substrate.spinCylinder_eq_cylinderBall

/--
info: 'Obelisk.Substrate.derived_volume_1_2_3' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.derived_volume_1_2_3

/--
info: Obelisk.Substrate.derived_volume_1_2_3 :
  (Obelisk.Substrate.spinVolume : Set Obelisk.Substrate.Spin3 → ENNReal)
        {p : Obelisk.Substrate.Spin3 |
          p ∈ Obelisk.Substrate.ConeBall Obelisk.Substrate.spin3Law ∧
            0 ≤ (Obelisk.Substrate.spin3Law.trace : Obelisk.Substrate.Spin3 → ℝ) p} =
      ENNReal.ofReal (Real.pi / 3) ∧
    (Obelisk.Substrate.spinVolume : Set Obelisk.Substrate.Spin3 → ENNReal)
          {p : Obelisk.Substrate.Spin3 |
            0 ≤ (Obelisk.Substrate.spin3Law.trace : Obelisk.Substrate.Spin3 → ℝ) p ∧
              Obelisk.Substrate.metric Obelisk.Substrate.spin3Law p p ≤ 1} =
        ENNReal.ofReal (2 * Real.pi / 3) ∧
      (Obelisk.Substrate.spinVolume : Set Obelisk.Substrate.Spin3 → ENNReal)
          {p : Obelisk.Substrate.Spin3 |
            p ∈ Obelisk.Substrate.CylinderBall Obelisk.Substrate.spin3Law ∧
              0 ≤ (Obelisk.Substrate.spin3Law.trace : Obelisk.Substrate.Spin3 → ℝ) p} =
        ENNReal.ofReal Real.pi
-/
#guard_msgs in
#check Obelisk.Substrate.derived_volume_1_2_3

/-! ## ObeliskV6.Analysis.Substrate.AutDimension — `ObeliskV6/Analysis/Substrate/AutDimension.lean` -/

/--
info: @[reducible] def Obelisk.Substrate.traceKer.{u_1} : {E : Type u_1} →
  [inst : AddCommGroup E] → [inst_1 : Module ℝ E] → Obelisk.Substrate.QuadraticLaw E → Submodule ℝ E :=
fun {E : Type u_1} [AddCommGroup E] [Module ℝ E] (J : Obelisk.Substrate.QuadraticLaw E) => J.trace.ker
-/
#guard_msgs in
#print Obelisk.Substrate.traceKer

/--
info: 'Obelisk.Substrate.mul_unit_smul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.mul_unit_smul

/--
info: Obelisk.Substrate.mul_unit_smul.{u_1} {E : Type u_1} [AddCommGroup E] [Module ℝ E]
  (J : Obelisk.Substrate.QuadraticLaw E) (c : ℝ) (x : E) : J.mul (c • J.e) x = c • x
-/
#guard_msgs in
#check Obelisk.Substrate.mul_unit_smul

/--
info: 'Obelisk.Substrate.mul_expand' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.mul_expand

/--
info: Obelisk.Substrate.mul_expand.{u_1} {E : Type u_1} [AddCommGroup E] [Module ℝ E] (J : Obelisk.Substrate.QuadraticLaw E)
  (x y : E) :
  J.mul x y =
    ((J.trace : E → ℝ) x * (J.trace : E → ℝ) y +
            Obelisk.Substrate.form J (Obelisk.Substrate.horizontal J x) (Obelisk.Substrate.horizontal J y)) •
          J.e +
        (J.trace : E → ℝ) x • Obelisk.Substrate.horizontal J y +
      (J.trace : E → ℝ) y • Obelisk.Substrate.horizontal J x
-/
#guard_msgs in
#check Obelisk.Substrate.mul_expand

/--
info: 'Obelisk.Substrate.trace_mul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.trace_mul

/--
info: Obelisk.Substrate.trace_mul.{u_1} {E : Type u_1} [AddCommGroup E] [Module ℝ E] (J : Obelisk.Substrate.QuadraticLaw E)
  (x y : E) :
  (J.trace : E → ℝ) (J.mul x y) =
    (J.trace : E → ℝ) x * (J.trace : E → ℝ) y +
      Obelisk.Substrate.form J (Obelisk.Substrate.horizontal J x) (Obelisk.Substrate.horizontal J y)
-/
#guard_msgs in
#check Obelisk.Substrate.trace_mul

/--
info: def Obelisk.Substrate.IsAut.{u_1} : {E : Type u_1} →
  [inst : AddCommGroup E] → [inst_1 : Module ℝ E] → Obelisk.Substrate.QuadraticLaw E → (E ≃ₗ[ℝ] E) → Prop :=
fun {E : Type u_1} [AddCommGroup E] [Module ℝ E] (J : Obelisk.Substrate.QuadraticLaw E) (f : E ≃ₗ[ℝ] E) =>
  (∀ (x y : E), (f : E → E) (J.mul x y) = J.mul ((f : E → E) x) ((f : E → E) y)) ∧ (f : E → E) J.e = J.e
-/
#guard_msgs in
#print Obelisk.Substrate.IsAut

/--
info: def Obelisk.Substrate.IsAutOne.{u_1} : {E : Type u_1} →
  [inst : AddCommGroup E] → [inst_1 : Module ℝ E] → Obelisk.Substrate.QuadraticLaw E → (E ≃ₗ[ℝ] E) → Prop :=
fun {E : Type u_1} [AddCommGroup E] [Module ℝ E] (J : Obelisk.Substrate.QuadraticLaw E) (f : E ≃ₗ[ℝ] E) =>
  Obelisk.Substrate.IsAut J f ∧ (LinearMap.det : (E →ₗ[ℝ] E) → ℝ) (↑f : E →ₗ[ℝ] E) = 1
-/
#guard_msgs in
#print Obelisk.Substrate.IsAutOne

/--
info: 'Obelisk.Substrate.IsAut.symm' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.IsAut.symm

/--
info: Obelisk.Substrate.IsAut.symm.{u_1} {E : Type u_1} [AddCommGroup E] [Module ℝ E] (J : Obelisk.Substrate.QuadraticLaw E)
  {f : E ≃ₗ[ℝ] E} (hf : Obelisk.Substrate.IsAut J f) : Obelisk.Substrate.IsAut J f.symm
-/
#guard_msgs in
#check Obelisk.Substrate.IsAut.symm

/--
info: 'Obelisk.Substrate.IsAutOne.isAut' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.IsAutOne.isAut

/--
info: Obelisk.Substrate.IsAutOne.isAut.{u_1} {E : Type u_1} [AddCommGroup E] [Module ℝ E]
  (J : Obelisk.Substrate.QuadraticLaw E) {f : E ≃ₗ[ℝ] E} (hf : Obelisk.Substrate.IsAutOne J f) :
  Obelisk.Substrate.IsAut J f
-/
#guard_msgs in
#check Obelisk.Substrate.IsAutOne.isAut

/--
info: 'Obelisk.Substrate.det_symm_of_det_one' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.det_symm_of_det_one

/--
info: Obelisk.Substrate.det_symm_of_det_one.{u_2} {M : Type u_2} [AddCommGroup M] [Module ℝ M] (f : M ≃ₗ[ℝ] M)
  (hf : (LinearMap.det : (M →ₗ[ℝ] M) → ℝ) (↑f : M →ₗ[ℝ] M) = 1) :
  (LinearMap.det : (M →ₗ[ℝ] M) → ℝ) (↑f.symm : M →ₗ[ℝ] M) = 1
-/
#guard_msgs in
#check Obelisk.Substrate.det_symm_of_det_one

/--
info: def Obelisk.Substrate.autSubgroup.{u_1} : {E : Type u_1} →
  [inst : AddCommGroup E] → [inst_1 : Module ℝ E] → Obelisk.Substrate.QuadraticLaw E → Subgroup (E ≃ₗ[ℝ] E) :=
fun {E : Type u_1} [AddCommGroup E] [Module ℝ E] (J : Obelisk.Substrate.QuadraticLaw E) =>
  { carrier := {f : E ≃ₗ[ℝ] E | Obelisk.Substrate.IsAut J f}, mul_mem' := ⋯, one_mem' := ⋯, inv_mem' := ⋯ }
-/
#guard_msgs in
#print Obelisk.Substrate.autSubgroup

/--
info: def Obelisk.Substrate.autOneSubgroup.{u_1} : {E : Type u_1} →
  [inst : AddCommGroup E] → [inst_1 : Module ℝ E] → Obelisk.Substrate.QuadraticLaw E → Subgroup (E ≃ₗ[ℝ] E) :=
fun {E : Type u_1} [AddCommGroup E] [Module ℝ E] (J : Obelisk.Substrate.QuadraticLaw E) =>
  { carrier := {f : E ≃ₗ[ℝ] E | Obelisk.Substrate.IsAutOne J f}, mul_mem' := ⋯, one_mem' := ⋯, inv_mem' := ⋯ }
-/
#guard_msgs in
#print Obelisk.Substrate.autOneSubgroup

/--
info: 'Obelisk.Substrate.aut_trace_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.aut_trace_eq

/--
info: Obelisk.Substrate.aut_trace_eq.{u_1} {E : Type u_1} [AddCommGroup E] [Module ℝ E] (J : Obelisk.Substrate.QuadraticLaw E)
  {f : E ≃ₗ[ℝ] E} (hf : Obelisk.Substrate.IsAut J f) (x : E) : (J.trace : E → ℝ) ((f : E → E) x) = (J.trace : E → ℝ) x
-/
#guard_msgs in
#check Obelisk.Substrate.aut_trace_eq

/--
info: 'Obelisk.Substrate.aut_horizontal' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.aut_horizontal

/--
info: Obelisk.Substrate.aut_horizontal.{u_1} {E : Type u_1} [AddCommGroup E] [Module ℝ E]
  (J : Obelisk.Substrate.QuadraticLaw E) {f : E ≃ₗ[ℝ] E} (hf : Obelisk.Substrate.IsAut J f) (x : E) :
  Obelisk.Substrate.horizontal J ((f : E → E) x) = (f : E → E) (Obelisk.Substrate.horizontal J x)
-/
#guard_msgs in
#check Obelisk.Substrate.aut_horizontal

/--
info: 'Obelisk.Substrate.aut_preserves_ker' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.aut_preserves_ker

/--
info: Obelisk.Substrate.aut_preserves_ker.{u_1} {E : Type u_1} [AddCommGroup E] [Module ℝ E]
  (J : Obelisk.Substrate.QuadraticLaw E) {f : E ≃ₗ[ℝ] E} (hf : Obelisk.Substrate.IsAut J f) {u : E}
  (hu : (J.trace : E → ℝ) u = 0) : (J.trace : E → ℝ) ((f : E → E) u) = 0
-/
#guard_msgs in
#check Obelisk.Substrate.aut_preserves_ker

/--
info: 'Obelisk.Substrate.aut_form' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.aut_form

/--
info: Obelisk.Substrate.aut_form.{u_1} {E : Type u_1} [AddCommGroup E] [Module ℝ E] (J : Obelisk.Substrate.QuadraticLaw E)
  {f : E ≃ₗ[ℝ] E} (hf : Obelisk.Substrate.IsAut J f) {u v : E} (hu : (J.trace : E → ℝ) u = 0)
  (hv : (J.trace : E → ℝ) v = 0) :
  Obelisk.Substrate.form J ((f : E → E) u) ((f : E → E) v) = Obelisk.Substrate.form J u v
-/
#guard_msgs in
#check Obelisk.Substrate.aut_form

/--
info: def Obelisk.Substrate.traceSplit.{u_1} : {E : Type u_1} →
  [inst : AddCommGroup E] →
    [inst_1 : Module ℝ E] → (J : Obelisk.Substrate.QuadraticLaw E) → E ≃ₗ[ℝ] ℝ × ↥(Obelisk.Substrate.traceKer J) :=
fun {E : Type u_1} [AddCommGroup E] [Module ℝ E] (J : Obelisk.Substrate.QuadraticLaw E) =>
  { toFun := fun (x : E) => ((J.trace : E → ℝ) x, ⟨Obelisk.Substrate.horizontal J x, ⋯⟩), map_add' := ⋯, map_smul' := ⋯,
    invFun := fun (p : ℝ × ↥(Obelisk.Substrate.traceKer J)) => p.1 • J.e + (↑p.2 : E), left_inv := ⋯, right_inv := ⋯ }
-/
#guard_msgs in
#print Obelisk.Substrate.traceSplit

/--
info: 'Obelisk.Substrate.traceSplit_apply' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.traceSplit_apply

/--
info: Obelisk.Substrate.traceSplit_apply.{u_1} {E : Type u_1} [AddCommGroup E] [Module ℝ E]
  (J : Obelisk.Substrate.QuadraticLaw E) (x : E) :
  (Obelisk.Substrate.traceSplit J : E → ℝ × ↥(Obelisk.Substrate.traceKer J)) x =
    ((J.trace : E → ℝ) x, ⟨Obelisk.Substrate.horizontal J x, ⋯⟩)
-/
#guard_msgs in
#check Obelisk.Substrate.traceSplit_apply

/--
info: 'Obelisk.Substrate.traceSplit_symm_apply' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.traceSplit_symm_apply

/--
info: Obelisk.Substrate.traceSplit_symm_apply.{u_1} {E : Type u_1} [AddCommGroup E] [Module ℝ E]
  (J : Obelisk.Substrate.QuadraticLaw E) (p : ℝ × ↥(Obelisk.Substrate.traceKer J)) :
  ((Obelisk.Substrate.traceSplit J).symm : ℝ × ↥(Obelisk.Substrate.traceKer J) → E) p = p.1 • J.e + (↑p.2 : E)
-/
#guard_msgs in
#check Obelisk.Substrate.traceSplit_symm_apply

/--
info: 'Obelisk.Substrate.finrank_eq_traceKer_add_one' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.finrank_eq_traceKer_add_one

/--
info: Obelisk.Substrate.finrank_eq_traceKer_add_one.{u_1} {E : Type u_1} [AddCommGroup E] [Module ℝ E]
  (J : Obelisk.Substrate.QuadraticLaw E) [FiniteDimensional ℝ E] :
  Module.finrank ℝ E = Module.finrank ℝ ↥(Obelisk.Substrate.traceKer J) + 1
-/
#guard_msgs in
#check Obelisk.Substrate.finrank_eq_traceKer_add_one

/--
info: def Obelisk.Substrate.extendKerEquiv.{u_1} : {E : Type u_1} →
  [inst : AddCommGroup E] →
    [inst_1 : Module ℝ E] →
      (J : Obelisk.Substrate.QuadraticLaw E) →
        (↥(Obelisk.Substrate.traceKer J) ≃ₗ[ℝ] ↥(Obelisk.Substrate.traceKer J)) → E ≃ₗ[ℝ] E :=
fun {E : Type u_1} [AddCommGroup E] [Module ℝ E] (J : Obelisk.Substrate.QuadraticLaw E)
    (g : ↥(Obelisk.Substrate.traceKer J) ≃ₗ[ℝ] ↥(Obelisk.Substrate.traceKer J)) =>
  Obelisk.Substrate.traceSplit J ≪≫ₗ (LinearEquiv.refl ℝ ℝ).prodCongr g ≪≫ₗ (Obelisk.Substrate.traceSplit J).symm
-/
#guard_msgs in
#print Obelisk.Substrate.extendKerEquiv

/--
info: 'Obelisk.Substrate.extendKerEquiv_apply' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.extendKerEquiv_apply

/--
info: Obelisk.Substrate.extendKerEquiv_apply.{u_1} {E : Type u_1} [AddCommGroup E] [Module ℝ E]
  (J : Obelisk.Substrate.QuadraticLaw E) (g : ↥(Obelisk.Substrate.traceKer J) ≃ₗ[ℝ] ↥(Obelisk.Substrate.traceKer J))
  (x : E) :
  (Obelisk.Substrate.extendKerEquiv J g : E → E) x =
    (J.trace : E → ℝ) x • J.e +
      (↑((g : ↥(Obelisk.Substrate.traceKer J) → ↥(Obelisk.Substrate.traceKer J))
            ⟨Obelisk.Substrate.horizontal J x, ⋯⟩) :
        E)
-/
#guard_msgs in
#check Obelisk.Substrate.extendKerEquiv_apply

/--
info: 'Obelisk.Substrate.extendKerEquiv_unit' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.extendKerEquiv_unit

/--
info: Obelisk.Substrate.extendKerEquiv_unit.{u_1} {E : Type u_1} [AddCommGroup E] [Module ℝ E]
  (J : Obelisk.Substrate.QuadraticLaw E) (g : ↥(Obelisk.Substrate.traceKer J) ≃ₗ[ℝ] ↥(Obelisk.Substrate.traceKer J)) :
  (Obelisk.Substrate.extendKerEquiv J g : E → E) J.e = J.e
-/
#guard_msgs in
#check Obelisk.Substrate.extendKerEquiv_unit

/--
info: 'Obelisk.Substrate.extendKerEquiv_on_ker' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.extendKerEquiv_on_ker

/--
info: Obelisk.Substrate.extendKerEquiv_on_ker.{u_1} {E : Type u_1} [AddCommGroup E] [Module ℝ E]
  (J : Obelisk.Substrate.QuadraticLaw E) (g : ↥(Obelisk.Substrate.traceKer J) ≃ₗ[ℝ] ↥(Obelisk.Substrate.traceKer J))
  (u : ↥(Obelisk.Substrate.traceKer J)) :
  (Obelisk.Substrate.extendKerEquiv J g : E → E) (↑u : E) =
    (↑((g : ↥(Obelisk.Substrate.traceKer J) → ↥(Obelisk.Substrate.traceKer J)) u) : E)
-/
#guard_msgs in
#check Obelisk.Substrate.extendKerEquiv_on_ker

/--
info: 'Obelisk.Substrate.extendKerEquiv_mul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.extendKerEquiv_mul

/--
info: Obelisk.Substrate.extendKerEquiv_mul.{u_1} {E : Type u_1} [AddCommGroup E] [Module ℝ E]
  (J : Obelisk.Substrate.QuadraticLaw E) (g h : ↥(Obelisk.Substrate.traceKer J) ≃ₗ[ℝ] ↥(Obelisk.Substrate.traceKer J)) :
  Obelisk.Substrate.extendKerEquiv J (g * h) =
    Obelisk.Substrate.extendKerEquiv J g * Obelisk.Substrate.extendKerEquiv J h
-/
#guard_msgs in
#check Obelisk.Substrate.extendKerEquiv_mul

/--
info: 'Obelisk.Substrate.extendKerEquiv_injective' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.extendKerEquiv_injective

/--
info: Obelisk.Substrate.extendKerEquiv_injective.{u_1} {E : Type u_1} [AddCommGroup E] [Module ℝ E]
  (J : Obelisk.Substrate.QuadraticLaw E) : Function.Injective (Obelisk.Substrate.extendKerEquiv J)
-/
#guard_msgs in
#check Obelisk.Substrate.extendKerEquiv_injective

/--
info: 'Obelisk.Substrate.extendKerEquiv_det' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.extendKerEquiv_det

/--
info: Obelisk.Substrate.extendKerEquiv_det.{u_1} {E : Type u_1} [AddCommGroup E] [Module ℝ E]
  (J : Obelisk.Substrate.QuadraticLaw E) [FiniteDimensional ℝ E]
  (g : ↥(Obelisk.Substrate.traceKer J) ≃ₗ[ℝ] ↥(Obelisk.Substrate.traceKer J)) :
  (LinearMap.det : (E →ₗ[ℝ] E) → ℝ) (↑(Obelisk.Substrate.extendKerEquiv J g) : E →ₗ[ℝ] E) =
    (LinearMap.det : (↥(Obelisk.Substrate.traceKer J) →ₗ[ℝ] ↥(Obelisk.Substrate.traceKer J)) → ℝ)
      (↑g : ↥(Obelisk.Substrate.traceKer J) →ₗ[ℝ] ↥(Obelisk.Substrate.traceKer J))
-/
#guard_msgs in
#check Obelisk.Substrate.extendKerEquiv_det

/--
info: def Obelisk.Substrate.IsOrth.{u_1} : {E : Type u_1} →
  [inst : AddCommGroup E] →
    [inst_1 : Module ℝ E] →
      (J : Obelisk.Substrate.QuadraticLaw E) →
        (↥(Obelisk.Substrate.traceKer J) ≃ₗ[ℝ] ↥(Obelisk.Substrate.traceKer J)) → Prop :=
fun {E : Type u_1} [AddCommGroup E] [Module ℝ E] (J : Obelisk.Substrate.QuadraticLaw E)
    (g : ↥(Obelisk.Substrate.traceKer J) ≃ₗ[ℝ] ↥(Obelisk.Substrate.traceKer J)) =>
  ∀ (u v : ↥(Obelisk.Substrate.traceKer J)),
    Obelisk.Substrate.form J (↑((g : ↥(Obelisk.Substrate.traceKer J) → ↥(Obelisk.Substrate.traceKer J)) u) : E)
        (↑((g : ↥(Obelisk.Substrate.traceKer J) → ↥(Obelisk.Substrate.traceKer J)) v) : E) =
      Obelisk.Substrate.form J (↑u : E) (↑v : E)
-/
#guard_msgs in
#print Obelisk.Substrate.IsOrth

/--
info: def Obelisk.Substrate.IsSpecialOrth.{u_1} : {E : Type u_1} →
  [inst : AddCommGroup E] →
    [inst_1 : Module ℝ E] →
      (J : Obelisk.Substrate.QuadraticLaw E) →
        (↥(Obelisk.Substrate.traceKer J) ≃ₗ[ℝ] ↥(Obelisk.Substrate.traceKer J)) → Prop :=
fun {E : Type u_1} [AddCommGroup E] [Module ℝ E] (J : Obelisk.Substrate.QuadraticLaw E)
    (g : ↥(Obelisk.Substrate.traceKer J) ≃ₗ[ℝ] ↥(Obelisk.Substrate.traceKer J)) =>
  Obelisk.Substrate.IsOrth J g ∧
    (LinearMap.det : (↥(Obelisk.Substrate.traceKer J) →ₗ[ℝ] ↥(Obelisk.Substrate.traceKer J)) → ℝ)
        (↑g : ↥(Obelisk.Substrate.traceKer J) →ₗ[ℝ] ↥(Obelisk.Substrate.traceKer J)) =
      1
-/
#guard_msgs in
#print Obelisk.Substrate.IsSpecialOrth

/--
info: def Obelisk.Substrate.specialOrthSubgroup.{u_1} : {E : Type u_1} →
  [inst : AddCommGroup E] →
    [inst_1 : Module ℝ E] →
      (J : Obelisk.Substrate.QuadraticLaw E) →
        [FiniteDimensional ℝ E] → Subgroup (↥(Obelisk.Substrate.traceKer J) ≃ₗ[ℝ] ↥(Obelisk.Substrate.traceKer J)) :=
fun {E : Type u_1} [AddCommGroup E] [Module ℝ E] (J : Obelisk.Substrate.QuadraticLaw E) [FiniteDimensional ℝ E] =>
  {
    carrier :=
      {g : ↥(Obelisk.Substrate.traceKer J) ≃ₗ[ℝ] ↥(Obelisk.Substrate.traceKer J) | Obelisk.Substrate.IsSpecialOrth J g},
    mul_mem' := ⋯, one_mem' := ⋯, inv_mem' := ⋯ }
-/
#guard_msgs in
#print Obelisk.Substrate.specialOrthSubgroup

/--
info: 'Obelisk.Substrate.extend_isAut' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.extend_isAut

/--
info: Obelisk.Substrate.extend_isAut.{u_1} {E : Type u_1} [AddCommGroup E] [Module ℝ E] (J : Obelisk.Substrate.QuadraticLaw E)
  {g : ↥(Obelisk.Substrate.traceKer J) ≃ₗ[ℝ] ↥(Obelisk.Substrate.traceKer J)} (hg : Obelisk.Substrate.IsOrth J g) :
  Obelisk.Substrate.IsAut J (Obelisk.Substrate.extendKerEquiv J g)
-/
#guard_msgs in
#check Obelisk.Substrate.extend_isAut

/--
info: 'Obelisk.Substrate.extend_isAutOne' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.extend_isAutOne

/--
info: Obelisk.Substrate.extend_isAutOne.{u_1} {E : Type u_1} [AddCommGroup E] [Module ℝ E]
  (J : Obelisk.Substrate.QuadraticLaw E) [FiniteDimensional ℝ E]
  {g : ↥(Obelisk.Substrate.traceKer J) ≃ₗ[ℝ] ↥(Obelisk.Substrate.traceKer J)}
  (hg : Obelisk.Substrate.IsSpecialOrth J g) : Obelisk.Substrate.IsAutOne J (Obelisk.Substrate.extendKerEquiv J g)
-/
#guard_msgs in
#check Obelisk.Substrate.extend_isAutOne

/--
info: def Obelisk.Substrate.restrictKer.{u_1} : {E : Type u_1} →
  [inst : AddCommGroup E] →
    [inst_1 : Module ℝ E] →
      (J : Obelisk.Substrate.QuadraticLaw E) →
        {f : E ≃ₗ[ℝ] E} →
          Obelisk.Substrate.IsAut J f → ↥(Obelisk.Substrate.traceKer J) ≃ₗ[ℝ] ↥(Obelisk.Substrate.traceKer J) :=
fun {E : Type u_1} [AddCommGroup E] [Module ℝ E] (J : Obelisk.Substrate.QuadraticLaw E) {f : E ≃ₗ[ℝ] E}
    (hf : Obelisk.Substrate.IsAut J f) =>
  LinearEquiv.ofLinearMap
    (LinearMap.codRestrict (Obelisk.Substrate.traceKer J) ((↑f : E →ₗ[ℝ] E) ∘ₗ (Obelisk.Substrate.traceKer J).subtype)
      ⋯)
    (LinearMap.codRestrict (Obelisk.Substrate.traceKer J)
      ((↑f.symm : E →ₗ[ℝ] E) ∘ₗ (Obelisk.Substrate.traceKer J).subtype) ⋯)
    ⋯ ⋯
-/
#guard_msgs in
#print Obelisk.Substrate.restrictKer

/--
info: 'Obelisk.Substrate.restrictKer_coe' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.restrictKer_coe

/--
info: Obelisk.Substrate.restrictKer_coe.{u_1} {E : Type u_1} [AddCommGroup E] [Module ℝ E]
  (J : Obelisk.Substrate.QuadraticLaw E) {f : E ≃ₗ[ℝ] E} (hf : Obelisk.Substrate.IsAut J f)
  (u : ↥(Obelisk.Substrate.traceKer J)) :
  (↑((Obelisk.Substrate.restrictKer J hf : ↥(Obelisk.Substrate.traceKer J) → ↥(Obelisk.Substrate.traceKer J)) u) : E) =
    (f : E → E) (↑u : E)
-/
#guard_msgs in
#check Obelisk.Substrate.restrictKer_coe

/--
info: 'Obelisk.Substrate.restrict_isOrth' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.restrict_isOrth

/--
info: Obelisk.Substrate.restrict_isOrth.{u_1} {E : Type u_1} [AddCommGroup E] [Module ℝ E]
  (J : Obelisk.Substrate.QuadraticLaw E) {f : E ≃ₗ[ℝ] E} (hf : Obelisk.Substrate.IsAut J f) :
  Obelisk.Substrate.IsOrth J (Obelisk.Substrate.restrictKer J hf)
-/
#guard_msgs in
#check Obelisk.Substrate.restrict_isOrth

/--
info: 'Obelisk.Substrate.extend_restrict' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.extend_restrict

/--
info: Obelisk.Substrate.extend_restrict.{u_1} {E : Type u_1} [AddCommGroup E] [Module ℝ E]
  (J : Obelisk.Substrate.QuadraticLaw E) {f : E ≃ₗ[ℝ] E} (hf : Obelisk.Substrate.IsAut J f) (x : E) :
  (Obelisk.Substrate.extendKerEquiv J (Obelisk.Substrate.restrictKer J hf) : E → E) x = (f : E → E) x
-/
#guard_msgs in
#check Obelisk.Substrate.extend_restrict

/--
info: 'Obelisk.Substrate.restrict_extend' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.restrict_extend

/--
info: Obelisk.Substrate.restrict_extend.{u_1} {E : Type u_1} [AddCommGroup E] [Module ℝ E]
  (J : Obelisk.Substrate.QuadraticLaw E) {g : ↥(Obelisk.Substrate.traceKer J) ≃ₗ[ℝ] ↥(Obelisk.Substrate.traceKer J)}
  (hg : Obelisk.Substrate.IsOrth J g) (u : ↥(Obelisk.Substrate.traceKer J)) :
  (Obelisk.Substrate.restrictKer J ⋯ : ↥(Obelisk.Substrate.traceKer J) → ↥(Obelisk.Substrate.traceKer J)) u =
    (g : ↥(Obelisk.Substrate.traceKer J) → ↥(Obelisk.Substrate.traceKer J)) u
-/
#guard_msgs in
#check Obelisk.Substrate.restrict_extend

/--
info: 'Obelisk.Substrate.restrict_det' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.restrict_det

/--
info: Obelisk.Substrate.restrict_det.{u_1} {E : Type u_1} [AddCommGroup E] [Module ℝ E] (J : Obelisk.Substrate.QuadraticLaw E)
  [FiniteDimensional ℝ E] {f : E ≃ₗ[ℝ] E} (hf : Obelisk.Substrate.IsAut J f) :
  (LinearMap.det : (↥(Obelisk.Substrate.traceKer J) →ₗ[ℝ] ↥(Obelisk.Substrate.traceKer J)) → ℝ)
      (↑(Obelisk.Substrate.restrictKer J hf) : ↥(Obelisk.Substrate.traceKer J) →ₗ[ℝ] ↥(Obelisk.Substrate.traceKer J)) =
    (LinearMap.det : (E →ₗ[ℝ] E) → ℝ) (↑f : E →ₗ[ℝ] E)
-/
#guard_msgs in
#check Obelisk.Substrate.restrict_det

/--
info: 'Obelisk.Substrate.restrict_isSpecialOrth' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.restrict_isSpecialOrth

/--
info: Obelisk.Substrate.restrict_isSpecialOrth.{u_1} {E : Type u_1} [AddCommGroup E] [Module ℝ E]
  (J : Obelisk.Substrate.QuadraticLaw E) [FiniteDimensional ℝ E] {f : E ≃ₗ[ℝ] E} (hf : Obelisk.Substrate.IsAutOne J f) :
  Obelisk.Substrate.IsSpecialOrth J (Obelisk.Substrate.restrictKer J ⋯)
-/
#guard_msgs in
#check Obelisk.Substrate.restrict_isSpecialOrth

/--
info: def Obelisk.Substrate.autOneEquivSpecialOrth.{u_1} : {E : Type u_1} →
  [inst : AddCommGroup E] →
    [inst_1 : Module ℝ E] →
      (J : Obelisk.Substrate.QuadraticLaw E) →
        [inst_2 : FiniteDimensional ℝ E] →
          ↥(Obelisk.Substrate.autOneSubgroup J) ≃* ↥(Obelisk.Substrate.specialOrthSubgroup J) :=
fun {E : Type u_1} [AddCommGroup E] [Module ℝ E] (J : Obelisk.Substrate.QuadraticLaw E) [FiniteDimensional ℝ E] =>
  { toFun := fun (f : ↥(Obelisk.Substrate.autOneSubgroup J)) => ⟨Obelisk.Substrate.restrictKer J ⋯, ⋯⟩,
    invFun := fun (g : ↥(Obelisk.Substrate.specialOrthSubgroup J)) =>
      ⟨Obelisk.Substrate.extendKerEquiv J (↑g : ↥(Obelisk.Substrate.traceKer J) ≃ₗ[ℝ] ↥(Obelisk.Substrate.traceKer J)),
        ⋯⟩,
    left_inv := ⋯, right_inv := ⋯, map_mul' := ⋯ }
-/
#guard_msgs in
#print Obelisk.Substrate.autOneEquivSpecialOrth

/--
info: def Obelisk.Substrate.leftMul.{u_1} : {E : Type u_1} →
  [inst : AddCommGroup E] → [inst_1 : Module ℝ E] → Obelisk.Substrate.QuadraticLaw E → E → E →ₗ[ℝ] E :=
fun {E : Type u_1} [AddCommGroup E] [Module ℝ E] (J : Obelisk.Substrate.QuadraticLaw E) (x : E) =>
  { toFun := fun (y : E) => J.mul x y, map_add' := ⋯, map_smul' := ⋯ }
-/
#guard_msgs in
#print Obelisk.Substrate.leftMul

/--
info: 'Obelisk.Substrate.mul_on_split' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.mul_on_split

/--
info: Obelisk.Substrate.mul_on_split.{u_1} {E : Type u_1} [AddCommGroup E] [Module ℝ E] (J : Obelisk.Substrate.QuadraticLaw E)
  (x : E) (c : ℝ) (u : ↥(Obelisk.Substrate.traceKer J)) :
  J.mul x (c • J.e + (↑u : E)) =
    ((J.trace : E → ℝ) x * c + Obelisk.Substrate.form J (Obelisk.Substrate.horizontal J x) (↑u : E)) • J.e +
        c • Obelisk.Substrate.horizontal J x +
      (J.trace : E → ℝ) x • (↑u : E)
-/
#guard_msgs in
#check Obelisk.Substrate.mul_on_split

/--
info: 'Obelisk.Substrate.leftMul_conj_apply' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.leftMul_conj_apply

/--
info: Obelisk.Substrate.leftMul_conj_apply.{u_1} {E : Type u_1} [AddCommGroup E] [Module ℝ E]
  (J : Obelisk.Substrate.QuadraticLaw E) (x : E) (p : ℝ × ↥(Obelisk.Substrate.traceKer J)) :
  (((Obelisk.Substrate.traceSplit J).conj : Module.End ℝ E → Module.End ℝ (ℝ × ↥(Obelisk.Substrate.traceKer J)))
          (Obelisk.Substrate.leftMul J x) :
        ℝ × ↥(Obelisk.Substrate.traceKer J) → ℝ × ↥(Obelisk.Substrate.traceKer J))
      p =
    ((J.trace : E → ℝ) x * p.1 + Obelisk.Substrate.form J (Obelisk.Substrate.horizontal J x) (↑p.2 : E),
      ⟨p.1 • Obelisk.Substrate.horizontal J x + (J.trace : E → ℝ) x • (↑p.2 : E), ⋯⟩)
-/
#guard_msgs in
#check Obelisk.Substrate.leftMul_conj_apply

/--
info: 'Obelisk.Substrate.trace_leftMul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.trace_leftMul

/--
info: Obelisk.Substrate.trace_leftMul.{u_1} {E : Type u_1} [AddCommGroup E] [Module ℝ E]
  (J : Obelisk.Substrate.QuadraticLaw E) [FiniteDimensional ℝ E] (x : E) :
  (LinearMap.trace ℝ E : (E →ₗ[ℝ] E) → ℝ) (Obelisk.Substrate.leftMul J x) =
    (↑(Module.finrank ℝ E) : ℝ) * (J.trace : E → ℝ) x
-/
#guard_msgs in
#check Obelisk.Substrate.trace_leftMul

/--
info: 'Obelisk.Substrate.autOne_eq_refl_of_finrank_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.autOne_eq_refl_of_finrank_eq_zero

/--
info: Obelisk.Substrate.autOne_eq_refl_of_finrank_eq_zero.{u_1} {E : Type u_1} [AddCommGroup E] [Module ℝ E]
  (J : Obelisk.Substrate.QuadraticLaw E) [FiniteDimensional ℝ E]
  (h0 : Module.finrank ℝ ↥(Obelisk.Substrate.traceKer J) = 0) {f : E ≃ₗ[ℝ] E} (hf : Obelisk.Substrate.IsAutOne J f) :
  f = 1
-/
#guard_msgs in
#check Obelisk.Substrate.autOne_eq_refl_of_finrank_eq_zero

/--
info: 'Obelisk.Substrate.autOne_eq_refl_of_finrank_eq_one' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.autOne_eq_refl_of_finrank_eq_one

/--
info: Obelisk.Substrate.autOne_eq_refl_of_finrank_eq_one.{u_1} {E : Type u_1} [AddCommGroup E] [Module ℝ E]
  (J : Obelisk.Substrate.QuadraticLaw E) [FiniteDimensional ℝ E]
  (h1 : Module.finrank ℝ ↥(Obelisk.Substrate.traceKer J) = 1) {f : E ≃ₗ[ℝ] E} (hf : Obelisk.Substrate.IsAutOne J f) :
  f = 1
-/
#guard_msgs in
#check Obelisk.Substrate.autOne_eq_refl_of_finrank_eq_one

/--
info: def Obelisk.Substrate.headTail : (m : ℕ) → (Fin (m + 1) → ℝ) ≃ₗ[ℝ] ℝ × (Fin m → ℝ) :=
fun (m : ℕ) => (Fin.consLinearEquiv ℝ fun (x : Fin (m + 1)) => ℝ).symm
-/
#guard_msgs in
#print Obelisk.Substrate.headTail

/--
info: 'Obelisk.Substrate.headTail_apply' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.headTail_apply

/--
info: Obelisk.Substrate.headTail_apply (m : ℕ) (f : Fin (m + 1) → ℝ) :
  (Obelisk.Substrate.headTail m : (Fin (m + 1) → ℝ) → ℝ × (Fin m → ℝ)) f = (f 0, Fin.tail f)
-/
#guard_msgs in
#check Obelisk.Substrate.headTail_apply

/--
info: def Obelisk.Substrate.splitTwo : (k : ℕ) → (Fin (k + 2) → ℝ) ≃ₗ[ℝ] ℝ × ℝ × (Fin k → ℝ) :=
fun (k : ℕ) => Obelisk.Substrate.headTail (k + 1) ≪≫ₗ (LinearEquiv.refl ℝ ℝ).prodCongr (Obelisk.Substrate.headTail k)
-/
#guard_msgs in
#print Obelisk.Substrate.splitTwo

/--
info: 'Obelisk.Substrate.splitTwo_apply' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.splitTwo_apply

/--
info: Obelisk.Substrate.splitTwo_apply (k : ℕ) (f : Fin (k + 2) → ℝ) :
  (Obelisk.Substrate.splitTwo k : (Fin (k + 2) → ℝ) → ℝ × ℝ × (Fin k → ℝ)) f =
    (f 0, f 1, fun (i : Fin k) => f i.succ.succ)
-/
#guard_msgs in
#check Obelisk.Substrate.splitTwo_apply

/--
info: def Obelisk.Substrate.planeRot : (ℝ × ℝ) ≃ₗ[ℝ] ℝ × ℝ :=
LinearEquiv.prodComm ℝ ℝ ℝ ≪≫ₗ (LinearEquiv.neg ℝ).prodCongr (LinearEquiv.refl ℝ ℝ)
-/
#guard_msgs in
#print Obelisk.Substrate.planeRot

/--
info: 'Obelisk.Substrate.planeRot_apply' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.planeRot_apply

/--
info: Obelisk.Substrate.planeRot_apply (p : ℝ × ℝ) : (Obelisk.Substrate.planeRot : ℝ × ℝ → ℝ × ℝ) p = (-p.2, p.1)
-/
#guard_msgs in
#check Obelisk.Substrate.planeRot_apply

/--
info: 'Obelisk.Substrate.planeRot_det' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.planeRot_det

/--
info: Obelisk.Substrate.planeRot_det :
  (LinearMap.det : (ℝ × ℝ →ₗ[ℝ] ℝ × ℝ) → ℝ) (↑Obelisk.Substrate.planeRot : ℝ × ℝ →ₗ[ℝ] ℝ × ℝ) = 1
-/
#guard_msgs in
#check Obelisk.Substrate.planeRot_det

/--
info: def Obelisk.Substrate.coordRot : (k : ℕ) → (ℝ × ℝ × (Fin k → ℝ)) ≃ₗ[ℝ] ℝ × ℝ × (Fin k → ℝ) :=
fun (k : ℕ) =>
  (LinearEquiv.prodAssoc ℝ ℝ ℝ (Fin k → ℝ)).symm ≪≫ₗ
    (Obelisk.Substrate.planeRot.prodCongr (LinearEquiv.refl ℝ (Fin k → ℝ)) ≪≫ₗ LinearEquiv.prodAssoc ℝ ℝ ℝ (Fin k → ℝ))
-/
#guard_msgs in
#print Obelisk.Substrate.coordRot

/--
info: 'Obelisk.Substrate.coordRot_apply' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.coordRot_apply

/--
info: Obelisk.Substrate.coordRot_apply (k : ℕ) (p : ℝ × ℝ × (Fin k → ℝ)) :
  (Obelisk.Substrate.coordRot k : ℝ × ℝ × (Fin k → ℝ) → ℝ × ℝ × (Fin k → ℝ)) p = (-p.2.1, p.1, p.2.2)
-/
#guard_msgs in
#check Obelisk.Substrate.coordRot_apply

/--
info: 'Obelisk.Substrate.coordRot_det' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.coordRot_det

/--
info: Obelisk.Substrate.coordRot_det (k : ℕ) :
  (LinearMap.det : (ℝ × ℝ × (Fin k → ℝ) →ₗ[ℝ] ℝ × ℝ × (Fin k → ℝ)) → ℝ)
      (↑(Obelisk.Substrate.coordRot k) : ℝ × ℝ × (Fin k → ℝ) →ₗ[ℝ] ℝ × ℝ × (Fin k → ℝ)) =
    1
-/
#guard_msgs in
#check Obelisk.Substrate.coordRot_det

/--
info: def Obelisk.Substrate.coordOf.{u_1} : {E : Type u_1} →
  [inst : AddCommGroup E] →
    [inst_1 : Module ℝ E] →
      (J : Obelisk.Substrate.QuadraticLaw E) →
        {k : ℕ} →
          Module.Basis (Fin (k + 2)) ℝ ↥(Obelisk.Substrate.traceKer J) →
            ↥(Obelisk.Substrate.traceKer J) ≃ₗ[ℝ] ℝ × ℝ × (Fin k → ℝ) :=
fun {E : Type u_1} [AddCommGroup E] [Module ℝ E] (J : Obelisk.Substrate.QuadraticLaw E) {k : ℕ}
    (b : Module.Basis (Fin (k + 2)) ℝ ↥(Obelisk.Substrate.traceKer J)) =>
  b.equivFun ≪≫ₗ Obelisk.Substrate.splitTwo k
-/
#guard_msgs in
#print Obelisk.Substrate.coordOf

/--
info: def Obelisk.Substrate.basisRot.{u_1} : {E : Type u_1} →
  [inst : AddCommGroup E] →
    [inst_1 : Module ℝ E] →
      (J : Obelisk.Substrate.QuadraticLaw E) →
        {k : ℕ} →
          Module.Basis (Fin (k + 2)) ℝ ↥(Obelisk.Substrate.traceKer J) →
            ↥(Obelisk.Substrate.traceKer J) ≃ₗ[ℝ] ↥(Obelisk.Substrate.traceKer J) :=
fun {E : Type u_1} [AddCommGroup E] [Module ℝ E] (J : Obelisk.Substrate.QuadraticLaw E) {k : ℕ}
    (b : Module.Basis (Fin (k + 2)) ℝ ↥(Obelisk.Substrate.traceKer J)) =>
  Obelisk.Substrate.coordOf J b ≪≫ₗ (Obelisk.Substrate.coordRot k ≪≫ₗ (Obelisk.Substrate.coordOf J b).symm)
-/
#guard_msgs in
#print Obelisk.Substrate.basisRot

/--
info: 'Obelisk.Substrate.coord_basisRot' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.coord_basisRot

/--
info: Obelisk.Substrate.coord_basisRot.{u_1} {E : Type u_1} [AddCommGroup E] [Module ℝ E]
  (J : Obelisk.Substrate.QuadraticLaw E) {k : ℕ} (b : Module.Basis (Fin (k + 2)) ℝ ↥(Obelisk.Substrate.traceKer J))
  (x : ↥(Obelisk.Substrate.traceKer J)) :
  (Obelisk.Substrate.coordOf J b : ↥(Obelisk.Substrate.traceKer J) → ℝ × ℝ × (Fin k → ℝ))
      ((Obelisk.Substrate.basisRot J b : ↥(Obelisk.Substrate.traceKer J) → ↥(Obelisk.Substrate.traceKer J)) x) =
    (Obelisk.Substrate.coordRot k : ℝ × ℝ × (Fin k → ℝ) → ℝ × ℝ × (Fin k → ℝ))
      ((Obelisk.Substrate.coordOf J b : ↥(Obelisk.Substrate.traceKer J) → ℝ × ℝ × (Fin k → ℝ)) x)
-/
#guard_msgs in
#check Obelisk.Substrate.coord_basisRot

/--
info: 'Obelisk.Substrate.coordOf_single' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.coordOf_single

/--
info: Obelisk.Substrate.coordOf_single.{u_1} {E : Type u_1} [AddCommGroup E] [Module ℝ E]
  (J : Obelisk.Substrate.QuadraticLaw E) {k : ℕ} (b : Module.Basis (Fin (k + 2)) ℝ ↥(Obelisk.Substrate.traceKer J))
  (i : Fin (k + 2)) :
  (Obelisk.Substrate.coordOf J b : ↥(Obelisk.Substrate.traceKer J) → ℝ × ℝ × (Fin k → ℝ))
      ((b : Fin (k + 2) → ↥(Obelisk.Substrate.traceKer J)) i) =
    (if i = 0 then 1 else 0, if i = 1 then 1 else 0, fun (j : Fin k) => if i = j.succ.succ then 1 else 0)
-/
#guard_msgs in
#check Obelisk.Substrate.coordOf_single

/--
info: 'Obelisk.Substrate.fin_succ_succ_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.fin_succ_succ_ne_zero

/--
info: Obelisk.Substrate.fin_succ_succ_ne_zero {k : ℕ} (j : Fin k) : 0 ≠ j.succ.succ
-/
#guard_msgs in
#check Obelisk.Substrate.fin_succ_succ_ne_zero

/--
info: 'Obelisk.Substrate.fin_succ_succ_ne_one' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.fin_succ_succ_ne_one

/--
info: Obelisk.Substrate.fin_succ_succ_ne_one {k : ℕ} (j : Fin k) : 1 ≠ j.succ.succ
-/
#guard_msgs in
#check Obelisk.Substrate.fin_succ_succ_ne_one

/--
info: 'Obelisk.Substrate.basisRot_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.basisRot_zero

/--
info: Obelisk.Substrate.basisRot_zero.{u_1} {E : Type u_1} [AddCommGroup E] [Module ℝ E]
  (J : Obelisk.Substrate.QuadraticLaw E) {k : ℕ} (b : Module.Basis (Fin (k + 2)) ℝ ↥(Obelisk.Substrate.traceKer J)) :
  (Obelisk.Substrate.basisRot J b : ↥(Obelisk.Substrate.traceKer J) → ↥(Obelisk.Substrate.traceKer J))
      ((b : Fin (k + 2) → ↥(Obelisk.Substrate.traceKer J)) 0) =
    (b : Fin (k + 2) → ↥(Obelisk.Substrate.traceKer J)) 1
-/
#guard_msgs in
#check Obelisk.Substrate.basisRot_zero

/--
info: 'Obelisk.Substrate.basisRot_one' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.basisRot_one

/--
info: Obelisk.Substrate.basisRot_one.{u_1} {E : Type u_1} [AddCommGroup E] [Module ℝ E] (J : Obelisk.Substrate.QuadraticLaw E)
  {k : ℕ} (b : Module.Basis (Fin (k + 2)) ℝ ↥(Obelisk.Substrate.traceKer J)) :
  (Obelisk.Substrate.basisRot J b : ↥(Obelisk.Substrate.traceKer J) → ↥(Obelisk.Substrate.traceKer J))
      ((b : Fin (k + 2) → ↥(Obelisk.Substrate.traceKer J)) 1) =
    -(b : Fin (k + 2) → ↥(Obelisk.Substrate.traceKer J)) 0
-/
#guard_msgs in
#check Obelisk.Substrate.basisRot_one

/--
info: 'Obelisk.Substrate.basisRot_two' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.basisRot_two

/--
info: Obelisk.Substrate.basisRot_two.{u_1} {E : Type u_1} [AddCommGroup E] [Module ℝ E] (J : Obelisk.Substrate.QuadraticLaw E)
  {k : ℕ} (hk : 1 ≤ k) (b : Module.Basis (Fin (k + 2)) ℝ ↥(Obelisk.Substrate.traceKer J)) :
  (Obelisk.Substrate.basisRot J b : ↥(Obelisk.Substrate.traceKer J) → ↥(Obelisk.Substrate.traceKer J))
      ((b : Fin (k + 2) → ↥(Obelisk.Substrate.traceKer J)) ⟨2, ⋯⟩) =
    (b : Fin (k + 2) → ↥(Obelisk.Substrate.traceKer J)) ⟨2, ⋯⟩
-/
#guard_msgs in
#check Obelisk.Substrate.basisRot_two

/--
info: def Obelisk.Substrate.axisSwap.{u_1} : {E : Type u_1} →
  [inst : AddCommGroup E] →
    [inst_1 : Module ℝ E] →
      (J : Obelisk.Substrate.QuadraticLaw E) →
        {k : ℕ} →
          1 ≤ k →
            Module.Basis (Fin (k + 2)) ℝ ↥(Obelisk.Substrate.traceKer J) →
              ↥(Obelisk.Substrate.traceKer J) ≃ₗ[ℝ] ↥(Obelisk.Substrate.traceKer J) :=
fun {E : Type u_1} [AddCommGroup E] [Module ℝ E] (J : Obelisk.Substrate.QuadraticLaw E) {k : ℕ} (hk : 1 ≤ k)
    (b : Module.Basis (Fin (k + 2)) ℝ ↥(Obelisk.Substrate.traceKer J)) =>
  b.equiv b (Equiv.swap ⟨1, ⋯⟩ ⟨2, ⋯⟩)
-/
#guard_msgs in
#print Obelisk.Substrate.axisSwap

/--
info: 'Obelisk.Substrate.axisSwap_basis' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.axisSwap_basis

/--
info: Obelisk.Substrate.axisSwap_basis.{u_1} {E : Type u_1} [AddCommGroup E] [Module ℝ E]
  (J : Obelisk.Substrate.QuadraticLaw E) {k : ℕ} (hk : 1 ≤ k)
  (b : Module.Basis (Fin (k + 2)) ℝ ↥(Obelisk.Substrate.traceKer J)) (i : Fin (k + 2)) :
  (Obelisk.Substrate.axisSwap J hk b : ↥(Obelisk.Substrate.traceKer J) → ↥(Obelisk.Substrate.traceKer J))
      ((b : Fin (k + 2) → ↥(Obelisk.Substrate.traceKer J)) i) =
    (b : Fin (k + 2) → ↥(Obelisk.Substrate.traceKer J)) ((Equiv.swap ⟨1, ⋯⟩ ⟨2, ⋯⟩ : Fin (k + 2) → Fin (k + 2)) i)
-/
#guard_msgs in
#check Obelisk.Substrate.axisSwap_basis

/--
info: 'Obelisk.Substrate.axisSwap_sq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.axisSwap_sq

/--
info: Obelisk.Substrate.axisSwap_sq.{u_1} {E : Type u_1} [AddCommGroup E] [Module ℝ E] (J : Obelisk.Substrate.QuadraticLaw E)
  {k : ℕ} (hk : 1 ≤ k) (b : Module.Basis (Fin (k + 2)) ℝ ↥(Obelisk.Substrate.traceKer J)) :
  Obelisk.Substrate.axisSwap J hk b * Obelisk.Substrate.axisSwap J hk b = 1
-/
#guard_msgs in
#check Obelisk.Substrate.axisSwap_sq

/--
info: def Obelisk.Substrate.transverseRot.{u_1} : {E : Type u_1} →
  [inst : AddCommGroup E] →
    [inst_1 : Module ℝ E] →
      (J : Obelisk.Substrate.QuadraticLaw E) →
        {k : ℕ} →
          1 ≤ k →
            Module.Basis (Fin (k + 2)) ℝ ↥(Obelisk.Substrate.traceKer J) →
              ↥(Obelisk.Substrate.traceKer J) ≃ₗ[ℝ] ↥(Obelisk.Substrate.traceKer J) :=
fun {E : Type u_1} [AddCommGroup E] [Module ℝ E] (J : Obelisk.Substrate.QuadraticLaw E) {k : ℕ} (hk : 1 ≤ k)
    (b : Module.Basis (Fin (k + 2)) ℝ ↥(Obelisk.Substrate.traceKer J)) =>
  Obelisk.Substrate.axisSwap J hk b * Obelisk.Substrate.basisRot J b * Obelisk.Substrate.axisSwap J hk b
-/
#guard_msgs in
#print Obelisk.Substrate.transverseRot

/--
info: 'Obelisk.Substrate.basisRot_det' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.basisRot_det

/--
info: Obelisk.Substrate.basisRot_det.{u_1} {E : Type u_1} [AddCommGroup E] [Module ℝ E] (J : Obelisk.Substrate.QuadraticLaw E)
  {k : ℕ} (b : Module.Basis (Fin (k + 2)) ℝ ↥(Obelisk.Substrate.traceKer J)) :
  (LinearMap.det : (↥(Obelisk.Substrate.traceKer J) →ₗ[ℝ] ↥(Obelisk.Substrate.traceKer J)) → ℝ)
      (↑(Obelisk.Substrate.basisRot J b) : ↥(Obelisk.Substrate.traceKer J) →ₗ[ℝ] ↥(Obelisk.Substrate.traceKer J)) =
    1
-/
#guard_msgs in
#check Obelisk.Substrate.basisRot_det

/--
info: 'Obelisk.Substrate.transverseRot_det' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.transverseRot_det

/--
info: Obelisk.Substrate.transverseRot_det.{u_1} {E : Type u_1} [AddCommGroup E] [Module ℝ E]
  (J : Obelisk.Substrate.QuadraticLaw E) {k : ℕ} (hk : 1 ≤ k)
  (b : Module.Basis (Fin (k + 2)) ℝ ↥(Obelisk.Substrate.traceKer J)) :
  (LinearMap.det : (↥(Obelisk.Substrate.traceKer J) →ₗ[ℝ] ↥(Obelisk.Substrate.traceKer J)) → ℝ)
      (↑(Obelisk.Substrate.transverseRot J hk b) :
        ↥(Obelisk.Substrate.traceKer J) →ₗ[ℝ] ↥(Obelisk.Substrate.traceKer J)) =
    1
-/
#guard_msgs in
#check Obelisk.Substrate.transverseRot_det

/--
info: 'Obelisk.Substrate.form_sum_left' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.form_sum_left

/--
info: Obelisk.Substrate.form_sum_left.{u_1, u_2} {E : Type u_1} [AddCommGroup E] [Module ℝ E]
  (J : Obelisk.Substrate.QuadraticLaw E) {ι : Type u_2} (s : Finset ι) (u : ι → E) (v : E) :
  Obelisk.Substrate.form J (∑ i ∈ s, u i) v = ∑ i ∈ s, Obelisk.Substrate.form J (u i) v
-/
#guard_msgs in
#check Obelisk.Substrate.form_sum_left

/--
info: 'Obelisk.Substrate.form_sum_right' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.form_sum_right

/--
info: Obelisk.Substrate.form_sum_right.{u_1, u_2} {E : Type u_1} [AddCommGroup E] [Module ℝ E]
  (J : Obelisk.Substrate.QuadraticLaw E) {ι : Type u_2} (s : Finset ι) (u : E) (v : ι → E) :
  Obelisk.Substrate.form J u (∑ i ∈ s, v i) = ∑ i ∈ s, Obelisk.Substrate.form J u (v i)
-/
#guard_msgs in
#check Obelisk.Substrate.form_sum_right

/--
info: 'Obelisk.Substrate.form_eq_dot' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.form_eq_dot

/--
info: Obelisk.Substrate.form_eq_dot.{u_1, u_2} {E : Type u_1} [AddCommGroup E] [Module ℝ E]
  (J : Obelisk.Substrate.QuadraticLaw E) {ι : Type u_2} [Fintype ι] [DecidableEq ι]
  (b : Module.Basis ι ℝ ↥(Obelisk.Substrate.traceKer J))
  (hb :
    ∀ (i j : ι),
      Obelisk.Substrate.form J (↑((b : ι → ↥(Obelisk.Substrate.traceKer J)) i) : E)
          (↑((b : ι → ↥(Obelisk.Substrate.traceKer J)) j) : E) =
        if i = j then 1 else 0)
  (u v : ↥(Obelisk.Substrate.traceKer J)) :
  Obelisk.Substrate.form J (↑u : E) (↑v : E) =
    ∑ i : ι,
      (b.equivFun : ↥(Obelisk.Substrate.traceKer J) → ι → ℝ) u i *
        (b.equivFun : ↥(Obelisk.Substrate.traceKer J) → ι → ℝ) v i
-/
#guard_msgs in
#check Obelisk.Substrate.form_eq_dot

/--
info: 'Obelisk.Substrate.sum_eq_split' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.sum_eq_split

/--
info: Obelisk.Substrate.sum_eq_split (k : ℕ) (f g : Fin (k + 2) → ℝ) :
  ∑ i : Fin (k + 2), f i * g i = f 0 * g 0 + f 1 * g 1 + ∑ i : Fin k, f i.succ.succ * g i.succ.succ
-/
#guard_msgs in
#check Obelisk.Substrate.sum_eq_split

/--
info: 'Obelisk.Substrate.split_dot' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.split_dot

/--
info: Obelisk.Substrate.split_dot (k : ℕ) (f g : Fin (k + 2) → ℝ) :
  ∑ i : Fin (k + 2), f i * g i =
    ((Obelisk.Substrate.splitTwo k : (Fin (k + 2) → ℝ) → ℝ × ℝ × (Fin k → ℝ)) f).1 *
          ((Obelisk.Substrate.splitTwo k : (Fin (k + 2) → ℝ) → ℝ × ℝ × (Fin k → ℝ)) g).1 +
        ((Obelisk.Substrate.splitTwo k : (Fin (k + 2) → ℝ) → ℝ × ℝ × (Fin k → ℝ)) f).2.1 *
          ((Obelisk.Substrate.splitTwo k : (Fin (k + 2) → ℝ) → ℝ × ℝ × (Fin k → ℝ)) g).2.1 +
      ∑ j : Fin k,
        ((Obelisk.Substrate.splitTwo k : (Fin (k + 2) → ℝ) → ℝ × ℝ × (Fin k → ℝ)) f).2.2 j *
          ((Obelisk.Substrate.splitTwo k : (Fin (k + 2) → ℝ) → ℝ × ℝ × (Fin k → ℝ)) g).2.2 j
-/
#guard_msgs in
#check Obelisk.Substrate.split_dot

/--
info: 'Obelisk.Substrate.coordRot_preserves_dot' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.coordRot_preserves_dot

/--
info: Obelisk.Substrate.coordRot_preserves_dot (k : ℕ) (p q : ℝ × ℝ × (Fin k → ℝ)) :
  ((Obelisk.Substrate.coordRot k : ℝ × ℝ × (Fin k → ℝ) → ℝ × ℝ × (Fin k → ℝ)) p).1 *
          ((Obelisk.Substrate.coordRot k : ℝ × ℝ × (Fin k → ℝ) → ℝ × ℝ × (Fin k → ℝ)) q).1 +
        ((Obelisk.Substrate.coordRot k : ℝ × ℝ × (Fin k → ℝ) → ℝ × ℝ × (Fin k → ℝ)) p).2.1 *
          ((Obelisk.Substrate.coordRot k : ℝ × ℝ × (Fin k → ℝ) → ℝ × ℝ × (Fin k → ℝ)) q).2.1 +
      ∑ j : Fin k,
        ((Obelisk.Substrate.coordRot k : ℝ × ℝ × (Fin k → ℝ) → ℝ × ℝ × (Fin k → ℝ)) p).2.2 j *
          ((Obelisk.Substrate.coordRot k : ℝ × ℝ × (Fin k → ℝ) → ℝ × ℝ × (Fin k → ℝ)) q).2.2 j =
    p.1 * q.1 + p.2.1 * q.2.1 + ∑ j : Fin k, p.2.2 j * q.2.2 j
-/
#guard_msgs in
#check Obelisk.Substrate.coordRot_preserves_dot

/--
info: 'Obelisk.Substrate.basisRot_form' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.basisRot_form

/--
info: Obelisk.Substrate.basisRot_form.{u_1} {E : Type u_1} [AddCommGroup E] [Module ℝ E]
  (J : Obelisk.Substrate.QuadraticLaw E) {k : ℕ} (b : Module.Basis (Fin (k + 2)) ℝ ↥(Obelisk.Substrate.traceKer J))
  (hb :
    ∀ (i j : Fin (k + 2)),
      Obelisk.Substrate.form J (↑((b : Fin (k + 2) → ↥(Obelisk.Substrate.traceKer J)) i) : E)
          (↑((b : Fin (k + 2) → ↥(Obelisk.Substrate.traceKer J)) j) : E) =
        if i = j then 1 else 0)
  (u v : ↥(Obelisk.Substrate.traceKer J)) :
  Obelisk.Substrate.form J
      (↑((Obelisk.Substrate.basisRot J b : ↥(Obelisk.Substrate.traceKer J) → ↥(Obelisk.Substrate.traceKer J)) u) : E)
      (↑((Obelisk.Substrate.basisRot J b : ↥(Obelisk.Substrate.traceKer J) → ↥(Obelisk.Substrate.traceKer J)) v) : E) =
    Obelisk.Substrate.form J (↑u : E) (↑v : E)
-/
#guard_msgs in
#check Obelisk.Substrate.basisRot_form

/--
info: 'Obelisk.Substrate.equivFun_axisSwap' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.equivFun_axisSwap

/--
info: Obelisk.Substrate.equivFun_axisSwap.{u_1} {E : Type u_1} [AddCommGroup E] [Module ℝ E]
  (J : Obelisk.Substrate.QuadraticLaw E) {k : ℕ} (hk : 1 ≤ k)
  (b : Module.Basis (Fin (k + 2)) ℝ ↥(Obelisk.Substrate.traceKer J)) (u : ↥(Obelisk.Substrate.traceKer J))
  (i : Fin (k + 2)) :
  (b.equivFun : ↥(Obelisk.Substrate.traceKer J) → Fin (k + 2) → ℝ)
      ((Obelisk.Substrate.axisSwap J hk b : ↥(Obelisk.Substrate.traceKer J) → ↥(Obelisk.Substrate.traceKer J)) u) i =
    (b.equivFun : ↥(Obelisk.Substrate.traceKer J) → Fin (k + 2) → ℝ) u
      ((Equiv.swap ⟨1, ⋯⟩ ⟨2, ⋯⟩ : Fin (k + 2) → Fin (k + 2)) i)
-/
#guard_msgs in
#check Obelisk.Substrate.equivFun_axisSwap

/--
info: 'Obelisk.Substrate.axisSwap_form' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.axisSwap_form

/--
info: Obelisk.Substrate.axisSwap_form.{u_1} {E : Type u_1} [AddCommGroup E] [Module ℝ E]
  (J : Obelisk.Substrate.QuadraticLaw E) {k : ℕ} (hk : 1 ≤ k)
  (b : Module.Basis (Fin (k + 2)) ℝ ↥(Obelisk.Substrate.traceKer J))
  (hb :
    ∀ (i j : Fin (k + 2)),
      Obelisk.Substrate.form J (↑((b : Fin (k + 2) → ↥(Obelisk.Substrate.traceKer J)) i) : E)
          (↑((b : Fin (k + 2) → ↥(Obelisk.Substrate.traceKer J)) j) : E) =
        if i = j then 1 else 0)
  (u v : ↥(Obelisk.Substrate.traceKer J)) :
  Obelisk.Substrate.form J
      (↑((Obelisk.Substrate.axisSwap J hk b : ↥(Obelisk.Substrate.traceKer J) → ↥(Obelisk.Substrate.traceKer J)) u) : E)
      (↑((Obelisk.Substrate.axisSwap J hk b : ↥(Obelisk.Substrate.traceKer J) → ↥(Obelisk.Substrate.traceKer J)) v) :
        E) =
    Obelisk.Substrate.form J (↑u : E) (↑v : E)
-/
#guard_msgs in
#check Obelisk.Substrate.axisSwap_form

/--
info: 'Obelisk.Substrate.transverseRot_form' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.transverseRot_form

/--
info: Obelisk.Substrate.transverseRot_form.{u_1} {E : Type u_1} [AddCommGroup E] [Module ℝ E]
  (J : Obelisk.Substrate.QuadraticLaw E) {k : ℕ} (hk : 1 ≤ k)
  (b : Module.Basis (Fin (k + 2)) ℝ ↥(Obelisk.Substrate.traceKer J))
  (hb :
    ∀ (i j : Fin (k + 2)),
      Obelisk.Substrate.form J (↑((b : Fin (k + 2) → ↥(Obelisk.Substrate.traceKer J)) i) : E)
          (↑((b : Fin (k + 2) → ↥(Obelisk.Substrate.traceKer J)) j) : E) =
        if i = j then 1 else 0)
  (u v : ↥(Obelisk.Substrate.traceKer J)) :
  Obelisk.Substrate.form J
      (↑((Obelisk.Substrate.transverseRot J hk b : ↥(Obelisk.Substrate.traceKer J) → ↥(Obelisk.Substrate.traceKer J))
            u) :
        E)
      (↑((Obelisk.Substrate.transverseRot J hk b : ↥(Obelisk.Substrate.traceKer J) → ↥(Obelisk.Substrate.traceKer J))
            v) :
        E) =
    Obelisk.Substrate.form J (↑u : E) (↑v : E)
-/
#guard_msgs in
#check Obelisk.Substrate.transverseRot_form

/--
info: 'Obelisk.Substrate.basisRot_isSpecialOrth' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.basisRot_isSpecialOrth

/--
info: Obelisk.Substrate.basisRot_isSpecialOrth.{u_1} {E : Type u_1} [AddCommGroup E] [Module ℝ E]
  (J : Obelisk.Substrate.QuadraticLaw E) {k : ℕ} (b : Module.Basis (Fin (k + 2)) ℝ ↥(Obelisk.Substrate.traceKer J))
  (hb :
    ∀ (i j : Fin (k + 2)),
      Obelisk.Substrate.form J (↑((b : Fin (k + 2) → ↥(Obelisk.Substrate.traceKer J)) i) : E)
          (↑((b : Fin (k + 2) → ↥(Obelisk.Substrate.traceKer J)) j) : E) =
        if i = j then 1 else 0) :
  Obelisk.Substrate.IsSpecialOrth J (Obelisk.Substrate.basisRot J b)
-/
#guard_msgs in
#check Obelisk.Substrate.basisRot_isSpecialOrth

/--
info: 'Obelisk.Substrate.transverseRot_isSpecialOrth' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.transverseRot_isSpecialOrth

/--
info: Obelisk.Substrate.transverseRot_isSpecialOrth.{u_1} {E : Type u_1} [AddCommGroup E] [Module ℝ E]
  (J : Obelisk.Substrate.QuadraticLaw E) {k : ℕ} (hk : 1 ≤ k)
  (b : Module.Basis (Fin (k + 2)) ℝ ↥(Obelisk.Substrate.traceKer J))
  (hb :
    ∀ (i j : Fin (k + 2)),
      Obelisk.Substrate.form J (↑((b : Fin (k + 2) → ↥(Obelisk.Substrate.traceKer J)) i) : E)
          (↑((b : Fin (k + 2) → ↥(Obelisk.Substrate.traceKer J)) j) : E) =
        if i = j then 1 else 0) :
  Obelisk.Substrate.IsSpecialOrth J (Obelisk.Substrate.transverseRot J hk b)
-/
#guard_msgs in
#check Obelisk.Substrate.transverseRot_isSpecialOrth

/--
info: 'Obelisk.Substrate.basisRot_transverse_ne' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.basisRot_transverse_ne

/--
info: Obelisk.Substrate.basisRot_transverse_ne.{u_1} {E : Type u_1} [AddCommGroup E] [Module ℝ E]
  (J : Obelisk.Substrate.QuadraticLaw E) {k : ℕ} (hk : 1 ≤ k)
  (b : Module.Basis (Fin (k + 2)) ℝ ↥(Obelisk.Substrate.traceKer J)) :
  Obelisk.Substrate.basisRot J b * Obelisk.Substrate.transverseRot J hk b ≠
    Obelisk.Substrate.transverseRot J hk b * Obelisk.Substrate.basisRot J b
-/
#guard_msgs in
#check Obelisk.Substrate.basisRot_transverse_ne

/--
info: 'Obelisk.Substrate.exists_form_orthonormal_basis' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.exists_form_orthonormal_basis

/--
info: Obelisk.Substrate.exists_form_orthonormal_basis.{u_1} {E : Type u_1} [AddCommGroup E] [Module ℝ E]
  (J : Obelisk.Substrate.QuadraticLaw E) [FiniteDimensional ℝ E] (hfr : Obelisk.Substrate.FormallyReal J) :
  ∃ (b : Module.Basis (Fin (Module.finrank ℝ ↥(Obelisk.Substrate.traceKer J))) ℝ ↥(Obelisk.Substrate.traceKer J)),
    ∀ (i j : Fin (Module.finrank ℝ ↥(Obelisk.Substrate.traceKer J))),
      Obelisk.Substrate.form J
          (↑((b : Fin (Module.finrank ℝ ↥(Obelisk.Substrate.traceKer J)) → ↥(Obelisk.Substrate.traceKer J)) i) : E)
          (↑((b : Fin (Module.finrank ℝ ↥(Obelisk.Substrate.traceKer J)) → ↥(Obelisk.Substrate.traceKer J)) j) : E) =
        if i = j then 1 else 0
-/
#guard_msgs in
#check Obelisk.Substrate.exists_form_orthonormal_basis

/--
info: 'Obelisk.Substrate.exists_noncommuting_autOne' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.exists_noncommuting_autOne

/--
info: Obelisk.Substrate.exists_noncommuting_autOne.{u_1} {E : Type u_1} [AddCommGroup E] [Module ℝ E]
  (J : Obelisk.Substrate.QuadraticLaw E) [FiniteDimensional ℝ E] (hfr : Obelisk.Substrate.FormallyReal J)
  (h3 : 3 ≤ Module.finrank ℝ ↥(Obelisk.Substrate.traceKer J)) :
  ∃ (f : E ≃ₗ[ℝ] E) (g : E ≃ₗ[ℝ] E), Obelisk.Substrate.IsAutOne J f ∧ Obelisk.Substrate.IsAutOne J g ∧ f * g ≠ g * f
-/
#guard_msgs in
#check Obelisk.Substrate.exists_noncommuting_autOne

/--
info: 'Obelisk.Substrate.finrank_traceKer_eq_two_of_autOne_nontrivial_abelian' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.finrank_traceKer_eq_two_of_autOne_nontrivial_abelian

/--
info: Obelisk.Substrate.finrank_traceKer_eq_two_of_autOne_nontrivial_abelian.{u_1} {E : Type u_1} [AddCommGroup E]
  [Module ℝ E] (J : Obelisk.Substrate.QuadraticLaw E) [FiniteDimensional ℝ E] (hfr : Obelisk.Substrate.FormallyReal J)
  (hnon : ∃ (f : E ≃ₗ[ℝ] E), Obelisk.Substrate.IsAutOne J f ∧ f ≠ 1)
  (hab : ∀ (f g : E ≃ₗ[ℝ] E), Obelisk.Substrate.IsAutOne J f → Obelisk.Substrate.IsAutOne J g → f * g = g * f) :
  Module.finrank ℝ ↥(Obelisk.Substrate.traceKer J) = 2
-/
#guard_msgs in
#check Obelisk.Substrate.finrank_traceKer_eq_two_of_autOne_nontrivial_abelian

/--
info: 'Obelisk.Substrate.finrank_eq_three_of_autOne_nontrivial_abelian' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.finrank_eq_three_of_autOne_nontrivial_abelian

/--
info: Obelisk.Substrate.finrank_eq_three_of_autOne_nontrivial_abelian.{u_1} {E : Type u_1} [AddCommGroup E] [Module ℝ E]
  (J : Obelisk.Substrate.QuadraticLaw E) [FiniteDimensional ℝ E] (hfr : Obelisk.Substrate.FormallyReal J)
  (hnon : ∃ (f : E ≃ₗ[ℝ] E), Obelisk.Substrate.IsAutOne J f ∧ f ≠ 1)
  (hab : ∀ (f g : E ≃ₗ[ℝ] E), Obelisk.Substrate.IsAutOne J f → Obelisk.Substrate.IsAutOne J g → f * g = g * f) :
  Module.finrank ℝ E = 3
-/
#guard_msgs in
#check Obelisk.Substrate.finrank_eq_three_of_autOne_nontrivial_abelian

/--
info: 'Obelisk.Substrate.SubspaceQuadraticLaw.mul_add_right' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.SubspaceQuadraticLaw.mul_add_right

/--
info: Obelisk.Substrate.SubspaceQuadraticLaw.mul_add_right.{u_1} {E : Type u_1} [AddCommGroup E] [Module ℝ E]
  (S : Obelisk.Substrate.SubspaceQuadraticLaw E) (x y z : E) : S.mul x (y + z) = S.mul x y + S.mul x z
-/
#guard_msgs in
#check Obelisk.Substrate.SubspaceQuadraticLaw.mul_add_right

/--
info: 'Obelisk.Substrate.SubspaceQuadraticLaw.mul_smul_right' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.SubspaceQuadraticLaw.mul_smul_right

/--
info: Obelisk.Substrate.SubspaceQuadraticLaw.mul_smul_right.{u_1} {E : Type u_1} [AddCommGroup E] [Module ℝ E]
  (S : Obelisk.Substrate.SubspaceQuadraticLaw E) (c : ℝ) (x y : E) : S.mul x (c • y) = c • S.mul x y
-/
#guard_msgs in
#check Obelisk.Substrate.SubspaceQuadraticLaw.mul_smul_right

/--
info: 'Obelisk.Substrate.SubspaceQuadraticLaw.mul_e_right' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.SubspaceQuadraticLaw.mul_e_right

/--
info: Obelisk.Substrate.SubspaceQuadraticLaw.mul_e_right.{u_1} {E : Type u_1} [AddCommGroup E] [Module ℝ E]
  (S : Obelisk.Substrate.SubspaceQuadraticLaw E) (x : E) : S.mul x S.e = x
-/
#guard_msgs in
#check Obelisk.Substrate.SubspaceQuadraticLaw.mul_e_right

/--
info: 'Obelisk.Substrate.SubspaceQuadraticLaw.smul_e_inj' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.SubspaceQuadraticLaw.smul_e_inj

/--
info: Obelisk.Substrate.SubspaceQuadraticLaw.smul_e_inj.{u_1} {E : Type u_1} [AddCommGroup E] [Module ℝ E]
  (S : Obelisk.Substrate.SubspaceQuadraticLaw E) {c₁ c₂ : ℝ} (h : c₁ • S.e = c₂ • S.e) : c₁ = c₂
-/
#guard_msgs in
#check Obelisk.Substrate.SubspaceQuadraticLaw.smul_e_inj

/--
info: 'Obelisk.Substrate.SubspaceQuadraticLaw.square_coeff_unique' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.SubspaceQuadraticLaw.square_coeff_unique

/--
info: Obelisk.Substrate.SubspaceQuadraticLaw.square_coeff_unique.{u_1} {E : Type u_1} [AddCommGroup E] [Module ℝ E]
  (S : Obelisk.Substrate.SubspaceQuadraticLaw E) {x : E} (hx : ¬∃ (c : ℝ), x = c • S.e) {a₁ b₁ a₂ b₂ : ℝ}
  (h : a₁ • x + b₁ • S.e = a₂ • x + b₂ • S.e) : a₁ = a₂ ∧ b₁ = b₂
-/
#guard_msgs in
#check Obelisk.Substrate.SubspaceQuadraticLaw.square_coeff_unique

/--
info: def Obelisk.Substrate.SubspaceQuadraticLaw.coeffA.{u_1} : {E : Type u_1} →
  [inst : AddCommGroup E] → [inst_1 : Module ℝ E] → Obelisk.Substrate.SubspaceQuadraticLaw E → E → ℝ :=
fun {E : Type u_1} [AddCommGroup E] [Module ℝ E] (S : Obelisk.Substrate.SubspaceQuadraticLaw E) (x : E) =>
  if h : ∃ (c : ℝ), x = c • S.e then 2 * Classical.choose h else Classical.choose ⋯
-/
#guard_msgs in
#print Obelisk.Substrate.SubspaceQuadraticLaw.coeffA

/--
info: def Obelisk.Substrate.SubspaceQuadraticLaw.coeffB.{u_1} : {E : Type u_1} →
  [inst : AddCommGroup E] → [inst_1 : Module ℝ E] → Obelisk.Substrate.SubspaceQuadraticLaw E → E → ℝ :=
fun {E : Type u_1} [AddCommGroup E] [Module ℝ E] (S : Obelisk.Substrate.SubspaceQuadraticLaw E) (x : E) =>
  if h : ∃ (c : ℝ), x = c • S.e then -Classical.choose h ^ 2 else Classical.choose ⋯
-/
#guard_msgs in
#print Obelisk.Substrate.SubspaceQuadraticLaw.coeffB

/--
info: 'Obelisk.Substrate.SubspaceQuadraticLaw.coeffA_smul_e' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.SubspaceQuadraticLaw.coeffA_smul_e

/--
info: Obelisk.Substrate.SubspaceQuadraticLaw.coeffA_smul_e.{u_1} {E : Type u_1} [AddCommGroup E] [Module ℝ E]
  (S : Obelisk.Substrate.SubspaceQuadraticLaw E) (c : ℝ) : S.coeffA (c • S.e) = 2 * c
-/
#guard_msgs in
#check Obelisk.Substrate.SubspaceQuadraticLaw.coeffA_smul_e

/--
info: 'Obelisk.Substrate.SubspaceQuadraticLaw.coeffB_smul_e' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.SubspaceQuadraticLaw.coeffB_smul_e

/--
info: Obelisk.Substrate.SubspaceQuadraticLaw.coeffB_smul_e.{u_1} {E : Type u_1} [AddCommGroup E] [Module ℝ E]
  (S : Obelisk.Substrate.SubspaceQuadraticLaw E) (c : ℝ) : S.coeffB (c • S.e) = -c ^ 2
-/
#guard_msgs in
#check Obelisk.Substrate.SubspaceQuadraticLaw.coeffB_smul_e

/--
info: 'Obelisk.Substrate.SubspaceQuadraticLaw.mul_self_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.SubspaceQuadraticLaw.mul_self_eq

/--
info: Obelisk.Substrate.SubspaceQuadraticLaw.mul_self_eq.{u_1} {E : Type u_1} [AddCommGroup E] [Module ℝ E]
  (S : Obelisk.Substrate.SubspaceQuadraticLaw E) (x : E) : S.mul x x = S.coeffA x • x + S.coeffB x • S.e
-/
#guard_msgs in
#check Obelisk.Substrate.SubspaceQuadraticLaw.mul_self_eq

/--
info: 'Obelisk.Substrate.SubspaceQuadraticLaw.coeffA_unique' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.SubspaceQuadraticLaw.coeffA_unique

/--
info: Obelisk.Substrate.SubspaceQuadraticLaw.coeffA_unique.{u_1} {E : Type u_1} [AddCommGroup E] [Module ℝ E]
  (S : Obelisk.Substrate.SubspaceQuadraticLaw E) {x : E} (hx : ¬∃ (c : ℝ), x = c • S.e) {a b : ℝ}
  (h : S.mul x x = a • x + b • S.e) : a = S.coeffA x
-/
#guard_msgs in
#check Obelisk.Substrate.SubspaceQuadraticLaw.coeffA_unique

/--
info: 'Obelisk.Substrate.SubspaceQuadraticLaw.coeffA_smul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.SubspaceQuadraticLaw.coeffA_smul

/--
info: Obelisk.Substrate.SubspaceQuadraticLaw.coeffA_smul.{u_1} {E : Type u_1} [AddCommGroup E] [Module ℝ E]
  (S : Obelisk.Substrate.SubspaceQuadraticLaw E) (r : ℝ) (x : E) : S.coeffA (r • x) = r * S.coeffA x
-/
#guard_msgs in
#check Obelisk.Substrate.SubspaceQuadraticLaw.coeffA_smul

/--
info: 'Obelisk.Substrate.SubspaceQuadraticLaw.coeffA_add_smul_e' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.SubspaceQuadraticLaw.coeffA_add_smul_e

/--
info: Obelisk.Substrate.SubspaceQuadraticLaw.coeffA_add_smul_e.{u_1} {E : Type u_1} [AddCommGroup E] [Module ℝ E]
  (S : Obelisk.Substrate.SubspaceQuadraticLaw E) (x : E) (c : ℝ) : S.coeffA (x + c • S.e) = S.coeffA x + 2 * c
-/
#guard_msgs in
#check Obelisk.Substrate.SubspaceQuadraticLaw.coeffA_add_smul_e

/--
info: 'Obelisk.Substrate.SubspaceQuadraticLaw.two_mul_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.SubspaceQuadraticLaw.two_mul_eq

/--
info: Obelisk.Substrate.SubspaceQuadraticLaw.two_mul_eq.{u_1} {E : Type u_1} [AddCommGroup E] [Module ℝ E]
  (S : Obelisk.Substrate.SubspaceQuadraticLaw E) (x y : E) :
  2 • S.mul x y =
    (S.coeffA (x + y) - S.coeffA x) • x + (S.coeffA (x + y) - S.coeffA y) • y +
      (S.coeffB (x + y) - S.coeffB x - S.coeffB y) • S.e
-/
#guard_msgs in
#check Obelisk.Substrate.SubspaceQuadraticLaw.two_mul_eq

/--
info: 'Obelisk.Substrate.SubspaceQuadraticLaw.coeffA_add' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.SubspaceQuadraticLaw.coeffA_add

/--
info: Obelisk.Substrate.SubspaceQuadraticLaw.coeffA_add.{u_1} {E : Type u_1} [AddCommGroup E] [Module ℝ E]
  (S : Obelisk.Substrate.SubspaceQuadraticLaw E) (x y : E) : S.coeffA (x + y) = S.coeffA x + S.coeffA y
-/
#guard_msgs in
#check Obelisk.Substrate.SubspaceQuadraticLaw.coeffA_add

/--
info: def Obelisk.Substrate.SubspaceQuadraticLaw.toQuadraticLaw.{u_1} : {E : Type u_1} →
  [inst : AddCommGroup E] →
    [inst_1 : Module ℝ E] → Obelisk.Substrate.SubspaceQuadraticLaw E → Obelisk.Substrate.QuadraticLaw E :=
fun {E : Type u_1} [AddCommGroup E] [Module ℝ E] (S : Obelisk.Substrate.SubspaceQuadraticLaw E) =>
  { mul := S.mul, e := S.e, mul_e := ⋯, mul_comm := ⋯, mul_add := ⋯, mul_smul := ⋯,
    trace := { toFun := fun (x : E) => S.coeffA x / 2, map_add' := ⋯, map_smul' := ⋯ }, trace_e := ⋯,
    norm := fun (x : E) => -S.coeffB x, square := ⋯ }
-/
#guard_msgs in
#print Obelisk.Substrate.SubspaceQuadraticLaw.toQuadraticLaw

/--
info: 'Obelisk.Substrate.SubspaceQuadraticLaw.trace_eq_normalized_leftMul_trace' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.SubspaceQuadraticLaw.trace_eq_normalized_leftMul_trace

/--
info: Obelisk.Substrate.SubspaceQuadraticLaw.trace_eq_normalized_leftMul_trace.{u_1} {E : Type u_1} [AddCommGroup E]
  [Module ℝ E] (S : Obelisk.Substrate.SubspaceQuadraticLaw E) [FiniteDimensional ℝ E] (x : E) :
  (S.toQuadraticLaw.trace : E → ℝ) x =
    (LinearMap.trace ℝ E : (E →ₗ[ℝ] E) → ℝ) (Obelisk.Substrate.leftMul S.toQuadraticLaw x) / (↑(Module.finrank ℝ E) : ℝ)
-/
#guard_msgs in
#check Obelisk.Substrate.SubspaceQuadraticLaw.trace_eq_normalized_leftMul_trace

/-! ## ObeliskV6.Analysis.Substrate.PrimitivesBridge — `ObeliskV6/Analysis/Substrate/PrimitivesBridge.lean` -/

/--
info: 'Obelisk.Substrate.eq_trace_smul_add_horizontal' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.eq_trace_smul_add_horizontal

/--
info: Obelisk.Substrate.eq_trace_smul_add_horizontal.{u_1} {E : Type u_1} [AddCommGroup E] [Module ℝ E]
  (J : Obelisk.Substrate.QuadraticLaw E) (x : E) : (J.trace : E → ℝ) x • J.e + Obelisk.Substrate.horizontal J x = x
-/
#guard_msgs in
#check Obelisk.Substrate.eq_trace_smul_add_horizontal

/--
info: 'Obelisk.Substrate.mul_decomp' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.mul_decomp

/--
info: Obelisk.Substrate.mul_decomp.{u_1} {E : Type u_1} [AddCommGroup E] [Module ℝ E] (J : Obelisk.Substrate.QuadraticLaw E)
  (x y : E) :
  J.mul x y =
    ((J.trace : E → ℝ) x * (J.trace : E → ℝ) y +
            Obelisk.Substrate.form J (Obelisk.Substrate.horizontal J x) (Obelisk.Substrate.horizontal J y)) •
          J.e +
        (J.trace : E → ℝ) x • Obelisk.Substrate.horizontal J y +
      (J.trace : E → ℝ) y • Obelisk.Substrate.horizontal J x
-/
#guard_msgs in
#check Obelisk.Substrate.mul_decomp

/--
info: 'Obelisk.Substrate.trace_mul_eq_metric' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.trace_mul_eq_metric

/--
info: Obelisk.Substrate.trace_mul_eq_metric.{u_1} {E : Type u_1} [AddCommGroup E] [Module ℝ E]
  (J : Obelisk.Substrate.QuadraticLaw E) (x y : E) : (J.trace : E → ℝ) (J.mul x y) = Obelisk.Substrate.metric J x y
-/
#guard_msgs in
#check Obelisk.Substrate.trace_mul_eq_metric

/--
info: 'Obelisk.Substrate.trace_leftMul_mul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.trace_leftMul_mul

/--
info: Obelisk.Substrate.trace_leftMul_mul.{u_1} {E : Type u_1} [AddCommGroup E] [Module ℝ E]
  (J : Obelisk.Substrate.QuadraticLaw E) [FiniteDimensional ℝ E] (x y : E) :
  (LinearMap.trace ℝ E : (E →ₗ[ℝ] E) → ℝ) (Obelisk.Substrate.leftMul J (J.mul x y)) =
    (↑(Module.finrank ℝ E) : ℝ) * Obelisk.Substrate.metric J x y
-/
#guard_msgs in
#check Obelisk.Substrate.trace_leftMul_mul

/--
info: 'Obelisk.Substrate.leftTraceForm_eq_trace_leftMul_mul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.leftTraceForm_eq_trace_leftMul_mul

/--
info: Obelisk.Substrate.leftTraceForm_eq_trace_leftMul_mul.{u_1} {E : Type u_1} [AddCommGroup E] [Module ℝ E]
  (J : Obelisk.Substrate.QuadraticLaw E) [FiniteDimensional ℝ E] (hdim : Module.finrank ℝ E = 3) (x y : E) :
  Obelisk.Substrate.leftTraceForm J x y =
    (LinearMap.trace ℝ E : (E →ₗ[ℝ] E) → ℝ) (Obelisk.Substrate.leftMul J (J.mul x y))
-/
#guard_msgs in
#check Obelisk.Substrate.leftTraceForm_eq_trace_leftMul_mul

/--
info: 'Obelisk.Substrate.spin3_leftTraceForm_eq_trace_leftMul_mul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.spin3_leftTraceForm_eq_trace_leftMul_mul

/--
info: Obelisk.Substrate.spin3_leftTraceForm_eq_trace_leftMul_mul (x y : Obelisk.Substrate.Spin3) :
  Obelisk.Substrate.leftTraceForm Obelisk.Substrate.spin3Law x y =
    (LinearMap.trace ℝ Obelisk.Substrate.Spin3 : (Obelisk.Substrate.Spin3 →ₗ[ℝ] Obelisk.Substrate.Spin3) → ℝ)
      (Obelisk.Substrate.leftMul Obelisk.Substrate.spin3Law (Obelisk.Substrate.spin3Law.mul x y))
-/
#guard_msgs in
#check Obelisk.Substrate.spin3_leftTraceForm_eq_trace_leftMul_mul

/--
info: def Obelisk.Substrate.meridianField.{u_1} : {E : Type u_1} →
  [inst : AddCommGroup E] →
    [inst_1 : Module ℝ E] →
      (J : Obelisk.Substrate.QuadraticLaw E) →
        {Θ : Type} → Obelisk.Substrate.MeridianDirections J Θ → Obelisk.Pt ℝ Θ → E :=
fun {E : Type u_1} [AddCommGroup E] [Module ℝ E] (J : Obelisk.Substrate.QuadraticLaw E) {Θ : Type}
    (μ : Obelisk.Substrate.MeridianDirections J Θ) (p : Obelisk.Pt ℝ Θ) =>
  (1 - p.h) • J.e + p.r • μ.dir p.θ
-/
#guard_msgs in
#print Obelisk.Substrate.meridianField

/--
info: 'Obelisk.Substrate.meridianField_apex' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.meridianField_apex

/--
info: Obelisk.Substrate.meridianField_apex.{u_1} {E : Type u_1} [AddCommGroup E] [Module ℝ E]
  (J : Obelisk.Substrate.QuadraticLaw E) {Θ : Type} (μ : Obelisk.Substrate.MeridianDirections J Θ) (θ : Θ) :
  Obelisk.Substrate.meridianField J μ (Obelisk.apex θ) = 0
-/
#guard_msgs in
#check Obelisk.Substrate.meridianField_apex

/--
info: 'Obelisk.Substrate.trace_meridianField' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.trace_meridianField

/--
info: Obelisk.Substrate.trace_meridianField.{u_1} {E : Type u_1} [AddCommGroup E] [Module ℝ E]
  (J : Obelisk.Substrate.QuadraticLaw E) {Θ : Type} (μ : Obelisk.Substrate.MeridianDirections J Θ)
  (p : Obelisk.Pt ℝ Θ) : (J.trace : E → ℝ) (Obelisk.Substrate.meridianField J μ p) = Obelisk.ThreeOrders.x p
-/
#guard_msgs in
#check Obelisk.Substrate.trace_meridianField

/--
info: 'Obelisk.Substrate.horizontal_meridianField' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.horizontal_meridianField

/--
info: Obelisk.Substrate.horizontal_meridianField.{u_1} {E : Type u_1} [AddCommGroup E] [Module ℝ E]
  (J : Obelisk.Substrate.QuadraticLaw E) {Θ : Type} (μ : Obelisk.Substrate.MeridianDirections J Θ)
  (p : Obelisk.Pt ℝ Θ) :
  Obelisk.Substrate.horizontal J (Obelisk.Substrate.meridianField J μ p) = Obelisk.ThreeOrders.y p • μ.dir p.θ
-/
#guard_msgs in
#check Obelisk.Substrate.horizontal_meridianField

/--
info: 'Obelisk.Substrate.meridianField_eq_spectral' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.meridianField_eq_spectral

/--
info: Obelisk.Substrate.meridianField_eq_spectral.{u_1} {E : Type u_1} [AddCommGroup E] [Module ℝ E]
  (J : Obelisk.Substrate.QuadraticLaw E) {Θ : Type} (μ : Obelisk.Substrate.MeridianDirections J Θ)
  (p : Obelisk.Pt ℝ Θ) :
  Obelisk.Substrate.meridianField J μ p =
    (1 - p.h + p.r) • Obelisk.Substrate.spectralIdempotent J (μ.dir p.θ) 1 +
      (1 - p.h - p.r) • Obelisk.Substrate.spectralIdempotent J (μ.dir p.θ) (-1)
-/
#guard_msgs in
#check Obelisk.Substrate.meridianField_eq_spectral

/--
info: 'Obelisk.Substrate.norm_meridianField' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.norm_meridianField

/--
info: Obelisk.Substrate.norm_meridianField.{u_1} {E : Type u_1} [AddCommGroup E] [Module ℝ E]
  (J : Obelisk.Substrate.QuadraticLaw E) {Θ : Type} (μ : Obelisk.Substrate.MeridianDirections J Θ)
  (p : Obelisk.Pt ℝ Θ) : J.norm (Obelisk.Substrate.meridianField J μ p) = (1 - p.h) ^ 2 - p.r ^ 2
-/
#guard_msgs in
#check Obelisk.Substrate.norm_meridianField

/--
info: 'Obelisk.Substrate.meridianField_swap_eq_mul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.meridianField_swap_eq_mul

/--
info: Obelisk.Substrate.meridianField_swap_eq_mul.{u_1} {E : Type u_1} [AddCommGroup E] [Module ℝ E]
  (J : Obelisk.Substrate.QuadraticLaw E) {Θ : Type} (μ : Obelisk.Substrate.MeridianDirections J Θ)
  (p : Obelisk.Pt ℝ Θ) :
  Obelisk.Substrate.meridianField J μ (Obelisk.swap p) = J.mul (μ.dir p.θ) (Obelisk.Substrate.meridianField J μ p)
-/
#guard_msgs in
#check Obelisk.Substrate.meridianField_swap_eq_mul

/--
info: 'Obelisk.Substrate.onLateralInterface_spectral' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.onLateralInterface_spectral

/--
info: Obelisk.Substrate.onLateralInterface_spectral.{u_1} {E : Type u_1} [AddCommGroup E] [Module ℝ E]
  (J : Obelisk.Substrate.QuadraticLaw E) {Θ : Type} (μ : Obelisk.Substrate.MeridianDirections J Θ) (p : Obelisk.Pt ℝ Θ)
  (hp : Obelisk.OnLateralInterface p) :
  Obelisk.Substrate.meridianField J μ p = (2 * (1 - p.h)) • Obelisk.Substrate.spectralIdempotent J (μ.dir p.θ) 1 ∧
    J.norm (Obelisk.Substrate.meridianField J μ p) = 0
-/
#guard_msgs in
#check Obelisk.Substrate.onLateralInterface_spectral

/--
info: 'Obelisk.Substrate.inInterior_norm_pos' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.inInterior_norm_pos

/--
info: Obelisk.Substrate.inInterior_norm_pos.{u_1} {E : Type u_1} [AddCommGroup E] [Module ℝ E]
  (J : Obelisk.Substrate.QuadraticLaw E) {Θ : Type} (μ : Obelisk.Substrate.MeridianDirections J Θ) (p : Obelisk.Pt ℝ Θ)
  (hp : Obelisk.InInterior p) : 0 < J.norm (Obelisk.Substrate.meridianField J μ p)
-/
#guard_msgs in
#check Obelisk.Substrate.inInterior_norm_pos

/--
info: 'Obelisk.Substrate.isCell_norm_nonpos' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.isCell_norm_nonpos

/--
info: Obelisk.Substrate.isCell_norm_nonpos.{u_1} {E : Type u_1} [AddCommGroup E] [Module ℝ E]
  (J : Obelisk.Substrate.QuadraticLaw E) {Θ : Type} (μ : Obelisk.Substrate.MeridianDirections J Θ) (p : Obelisk.Pt ℝ Θ)
  (hp : Obelisk.IsCell p) : J.norm (Obelisk.Substrate.meridianField J μ p) ≤ 0
-/
#guard_msgs in
#check Obelisk.Substrate.isCell_norm_nonpos

/--
info: 'Obelisk.Substrate.inStrictExterior_to_substrate_exterior' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.inStrictExterior_to_substrate_exterior

/--
info: Obelisk.Substrate.inStrictExterior_to_substrate_exterior.{u_1} {E : Type u_1} [AddCommGroup E] [Module ℝ E]
  (J : Obelisk.Substrate.QuadraticLaw E) {Θ : Type} (μ : Obelisk.Substrate.MeridianDirections J Θ) (p : Obelisk.Pt ℝ Θ)
  (hp : Obelisk.InStrictExterior p) : Obelisk.Substrate.Exterior J (Obelisk.Substrate.meridianField J μ p)
-/
#guard_msgs in
#check Obelisk.Substrate.inStrictExterior_to_substrate_exterior

/--
info: def Obelisk.Substrate.spin3CircleDir : Obelisk.Substrate.MeridianDirections Obelisk.Substrate.spin3Law ℝ :=
{ dir := fun (θ : ℝ) => (0, Real.cos θ, Real.sin θ), trace_zero := Obelisk.Substrate.spin3CircleDir._proof_1,
  unit_form := Obelisk.Substrate.spin3CircleDir._proof_2 }
-/
#guard_msgs in
#print Obelisk.Substrate.spin3CircleDir

/--
info: 'Obelisk.Substrate.spin3_swap_eq_mul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.spin3_swap_eq_mul

/--
info: Obelisk.Substrate.spin3_swap_eq_mul (p : Obelisk.Pt ℝ ℝ) :
  Obelisk.Substrate.meridianField Obelisk.Substrate.spin3Law Obelisk.Substrate.spin3CircleDir (Obelisk.swap p) =
    Obelisk.Substrate.spin3Law.mul (0, Real.cos p.θ, Real.sin p.θ)
      (Obelisk.Substrate.meridianField Obelisk.Substrate.spin3Law Obelisk.Substrate.spin3CircleDir p)
-/
#guard_msgs in
#check Obelisk.Substrate.spin3_swap_eq_mul

/--
info: def Obelisk.Substrate.l1PlanewiseSquare : Obelisk.Substrate.Spin3 → Obelisk.Substrate.Spin3 :=
fun (x : Obelisk.Substrate.Spin3) => (x.1 ^ 2 + (|x.2.1| + |x.2.2|) ^ 2, 2 * x.1 * x.2.1, 2 * x.1 * x.2.2)
-/
#guard_msgs in
#print Obelisk.Substrate.l1PlanewiseSquare

/--
info: 'Obelisk.Substrate.l1PlanewiseSquare_in_span' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.l1PlanewiseSquare_in_span

/--
info: Obelisk.Substrate.l1PlanewiseSquare_in_span (x : Obelisk.Substrate.Spin3) :
  Obelisk.Substrate.l1PlanewiseSquare x =
    (2 * x.1) • x + ((|x.2.1| + |x.2.2|) ^ 2 - x.1 ^ 2) • Obelisk.Substrate.spin3Law.e
-/
#guard_msgs in
#check Obelisk.Substrate.l1PlanewiseSquare_in_span

/--
info: 'Obelisk.Substrate.l1PlanewiseSquare_agrees_on_axes' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.l1PlanewiseSquare_agrees_on_axes

/--
info: Obelisk.Substrate.l1PlanewiseSquare_agrees_on_axes (α r : ℝ) :
  Obelisk.Substrate.l1PlanewiseSquare (α, r, 0) = Obelisk.Substrate.spin3Law.mul (α, r, 0) (α, r, 0) ∧
    Obelisk.Substrate.l1PlanewiseSquare (α, 0, r) = Obelisk.Substrate.spin3Law.mul (α, 0, r) (α, 0, r)
-/
#guard_msgs in
#check Obelisk.Substrate.l1PlanewiseSquare_agrees_on_axes

/--
info: 'Obelisk.Substrate.l1PlanewiseSquare_not_parallelogram' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.l1PlanewiseSquare_not_parallelogram

/--
info: Obelisk.Substrate.l1PlanewiseSquare_not_parallelogram :
  Obelisk.Substrate.l1PlanewiseSquare ((0, 1, 0) + (0, 0, 1)) +
      Obelisk.Substrate.l1PlanewiseSquare ((0, 1, 0) - (0, 0, 1)) ≠
    2 • Obelisk.Substrate.l1PlanewiseSquare (0, 1, 0) + 2 • Obelisk.Substrate.l1PlanewiseSquare (0, 0, 1)
-/
#guard_msgs in
#check Obelisk.Substrate.l1PlanewiseSquare_not_parallelogram

/--
info: 'Obelisk.Substrate.no_bilinear_mul_for_l1PlanewiseSquare' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.no_bilinear_mul_for_l1PlanewiseSquare

/--
info: Obelisk.Substrate.no_bilinear_mul_for_l1PlanewiseSquare
  (mul : Obelisk.Substrate.Spin3 → Obelisk.Substrate.Spin3 → Obelisk.Substrate.Spin3)
  (hadd_l : ∀ (x y z : Obelisk.Substrate.Spin3), mul (x + y) z = mul x z + mul y z)
  (hadd_r : ∀ (x y z : Obelisk.Substrate.Spin3), mul x (y + z) = mul x y + mul x z)
  (hsmul_l : ∀ (c : ℝ) (x y : Obelisk.Substrate.Spin3), mul (c • x) y = c • mul x y)
  (hsmul_r : ∀ (c : ℝ) (x y : Obelisk.Substrate.Spin3), mul x (c • y) = c • mul x y) :
  (fun (x : Obelisk.Substrate.Spin3) => mul x x) ≠ Obelisk.Substrate.l1PlanewiseSquare
-/
#guard_msgs in
#check Obelisk.Substrate.no_bilinear_mul_for_l1PlanewiseSquare

/-! ## ObeliskV6.Analysis.FoldBit — `ObeliskV6/Analysis/FoldBit.lean` -/

/--
info: 'ObeliskV6.Analysis.FoldBit.half_mem' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.FoldBit.half_mem

/--
info: ObeliskV6.Analysis.FoldBit.half_mem {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) : (1 + x) / 2 ∈ Set.Icc 2⁻¹ 1
-/
#guard_msgs in
#check ObeliskV6.Analysis.FoldBit.half_mem

/--
info: 'ObeliskV6.Analysis.FoldBit.site_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.FoldBit.site_eq

/--
info: ObeliskV6.Analysis.FoldBit.site_eq (x y : ℝ) :
  ObeliskV6.Analysis.FoldBit.site x y = !![(1 + x) / 2, √(y ^ 2 - x ^ 2) / 2; √(y ^ 2 - x ^ 2) / 2, (1 - x) / 2]
-/
#guard_msgs in
#check ObeliskV6.Analysis.FoldBit.site_eq

/-! ## ObeliskV6.Analysis.Substrate.AutDimension — `ObeliskV6/Analysis/Substrate/AutDimension.lean` -/

/--
info: structure Obelisk.Substrate.SubspaceQuadraticLaw.{u_2} (E : Type u_2) [AddCommGroup E] [Module ℝ E] : Type u_2
number of parameters: 3
fields:
  Obelisk.Substrate.SubspaceQuadraticLaw.mul : E → E → E
  Obelisk.Substrate.SubspaceQuadraticLaw.e : E
  Obelisk.Substrate.SubspaceQuadraticLaw.e_ne_zero : self.e ≠ 0
  Obelisk.Substrate.SubspaceQuadraticLaw.mul_e : ∀ (x : E), self.mul self.e x = x
  Obelisk.Substrate.SubspaceQuadraticLaw.mul_comm : ∀ (x y : E), self.mul x y = self.mul y x
  Obelisk.Substrate.SubspaceQuadraticLaw.mul_add : ∀ (x y z : E), self.mul (x + y) z = self.mul x z + self.mul y z
  Obelisk.Substrate.SubspaceQuadraticLaw.mul_smul : ∀ (c : ℝ) (x y : E), self.mul (c • x) y = c • self.mul x y
  Obelisk.Substrate.SubspaceQuadraticLaw.square_mem : ∀ (x : E), ∃ (a : ℝ) (b : ℝ), self.mul x x = a • x + b • self.e
constructor:
  Obelisk.Substrate.SubspaceQuadraticLaw.mk.{u_2} {E : Type u_2} [AddCommGroup E] [Module ℝ E] (mul : E → E → E) (e : E)
    (e_ne_zero : e ≠ 0) (mul_e : ∀ (x : E), mul e x = x) (mul_comm : ∀ (x y : E), mul x y = mul y x)
    (mul_add : ∀ (x y z : E), mul (x + y) z = mul x z + mul y z)
    (mul_smul : ∀ (c : ℝ) (x y : E), mul (c • x) y = c • mul x y)
    (square_mem : ∀ (x : E), ∃ (a : ℝ) (b : ℝ), mul x x = a • x + b • e) : Obelisk.Substrate.SubspaceQuadraticLaw E
-/
#guard_msgs in
#print Obelisk.Substrate.SubspaceQuadraticLaw

/-! ## ObeliskV6.Analysis.Substrate.PrimitivesBridge — `ObeliskV6/Analysis/Substrate/PrimitivesBridge.lean` -/

/--
info: structure Obelisk.Substrate.MeridianDirections.{u_1} {E : Type u_1} [AddCommGroup E] [Module ℝ E]
  (J : Obelisk.Substrate.QuadraticLaw E) (Θ : Type) : Type u_1
number of parameters: 5
fields:
  Obelisk.Substrate.MeridianDirections.dir : Θ → E
  Obelisk.Substrate.MeridianDirections.trace_zero : ∀ (θ : Θ), (J.trace : E → ℝ) (self.dir θ) = 0
  Obelisk.Substrate.MeridianDirections.unit_form : ∀ (θ : Θ), Obelisk.Substrate.form J (self.dir θ) (self.dir θ) = 1
constructor:
  Obelisk.Substrate.MeridianDirections.mk.{u_1} {E : Type u_1} [AddCommGroup E] [Module ℝ E]
    {J : Obelisk.Substrate.QuadraticLaw E} {Θ : Type} (dir : Θ → E)
    (trace_zero : ∀ (θ : Θ), (J.trace : E → ℝ) (dir θ) = 0)
    (unit_form : ∀ (θ : Θ), Obelisk.Substrate.form J (dir θ) (dir θ) = 1) : Obelisk.Substrate.MeridianDirections J Θ
-/
#guard_msgs in
#print Obelisk.Substrate.MeridianDirections

/-! ## ObeliskV6.Analysis.Substrate.Quadratic — `ObeliskV6/Analysis/Substrate/Quadratic.lean` -/

/--
info: structure Obelisk.Substrate.QuadraticLaw.{u_1} (E : Type u_1) [AddCommGroup E] [Module ℝ E] : Type u_1
number of parameters: 3
fields:
  Obelisk.Substrate.QuadraticLaw.mul : E → E → E
  Obelisk.Substrate.QuadraticLaw.e : E
  Obelisk.Substrate.QuadraticLaw.mul_e : ∀ (x : E), self.mul self.e x = x
  Obelisk.Substrate.QuadraticLaw.mul_comm : ∀ (x y : E), self.mul x y = self.mul y x
  Obelisk.Substrate.QuadraticLaw.mul_add : ∀ (x y z : E), self.mul (x + y) z = self.mul x z + self.mul y z
  Obelisk.Substrate.QuadraticLaw.mul_smul : ∀ (c : ℝ) (x y : E), self.mul (c • x) y = c • self.mul x y
  Obelisk.Substrate.QuadraticLaw.trace : E →ₗ[ℝ] ℝ
  Obelisk.Substrate.QuadraticLaw.trace_e : (self.trace : E → ℝ) self.e = 1
  Obelisk.Substrate.QuadraticLaw.norm : E → ℝ
  Obelisk.Substrate.QuadraticLaw.square : ∀ (x : E),
      self.mul x x = 2 • (self.trace : E → ℝ) x • x - self.norm x • self.e
constructor:
  Obelisk.Substrate.QuadraticLaw.mk.{u_1} {E : Type u_1} [AddCommGroup E] [Module ℝ E] (mul : E → E → E) (e : E)
    (mul_e : ∀ (x : E), mul e x = x) (mul_comm : ∀ (x y : E), mul x y = mul y x)
    (mul_add : ∀ (x y z : E), mul (x + y) z = mul x z + mul y z)
    (mul_smul : ∀ (c : ℝ) (x y : E), mul (c • x) y = c • mul x y) (trace : E →ₗ[ℝ] ℝ) (trace_e : (trace : E → ℝ) e = 1)
    (norm : E → ℝ) (square : ∀ (x : E), mul x x = 2 • (trace : E → ℝ) x • x - norm x • e) :
    Obelisk.Substrate.QuadraticLaw E
-/
#guard_msgs in
#print Obelisk.Substrate.QuadraticLaw

/-! ## ObeliskV6.Analysis.KrylovPBH — `ObeliskV6/Analysis/KrylovPBH.lean` -/

/--
info: 'ObeliskV6.Analysis.KrylovPBH.eq_zero_of_forall_pow_mem_ker' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.KrylovPBH.eq_zero_of_forall_pow_mem_ker

/--
info: ObeliskV6.Analysis.KrylovPBH.eq_zero_of_forall_pow_mem_ker.{u_1, u_2, u_3} {K : Type u_1} {V : Type u_2} {U : Type u_3}
  [Field K] [IsAlgClosed K] [AddCommGroup V] [Module K V] [FiniteDimensional K V] [AddCommGroup U] [Module K U]
  (L : Module.End K V) (R : V →ₗ[K] U) (hpbh : ∀ (μ : K) (w : V), (L : V → V) w = μ • w → (R : V → U) w = 0 → w = 0)
  (v : V) (hv : ∀ (k : ℕ), (R : V → U) ((L ^ k : V → V) v) = 0) : v = 0
-/
#guard_msgs in
#check ObeliskV6.Analysis.KrylovPBH.eq_zero_of_forall_pow_mem_ker

/--
info: 'ObeliskV6.Analysis.KrylovPBH.complex_ker_trivial_of_rational' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.KrylovPBH.complex_ker_trivial_of_rational

/--
info: ObeliskV6.Analysis.KrylovPBH.complex_ker_trivial_of_rational.{u_1, u_2} {ι : Type u_1} {κ : Type u_2} [Fintype ι]
  [DecidableEq ι] [Fintype κ] [DecidableEq κ] (f : (ι → ℚ) →ₗ[ℚ] ι → ℚ) (r : (ι → ℚ) →ₗ[ℚ] κ → ℚ)
  (F : (ι → ℂ) →ₗ[ℂ] ι → ℂ) (Rr : (ι → ℂ) →ₗ[ℂ] κ → ℂ)
  (hF :
    ∀ (v : ι → ℚ),
      ((F : (ι → ℂ) → ι → ℂ) fun (i : ι) => (↑(v i) : ℂ)) = fun (i : ι) => (↑((f : (ι → ℚ) → ι → ℚ) v i) : ℂ))
  (hR :
    ∀ (v : ι → ℚ),
      ((Rr : (ι → ℂ) → κ → ℂ) fun (i : ι) => (↑(v i) : ℂ)) = fun (j : κ) => (↑((r : (ι → ℚ) → κ → ℚ) v j) : ℂ))
  (hker : ∀ (v : ι → ℚ), (f : (ι → ℚ) → ι → ℚ) v = 0 → (r : (ι → ℚ) → κ → ℚ) v = 0 → v = 0) (w : ι → ℂ)
  (h1 : (F : (ι → ℂ) → ι → ℂ) w = 0) (h2 : (Rr : (ι → ℂ) → κ → ℂ) w = 0) : w = 0
-/
#guard_msgs in
#check ObeliskV6.Analysis.KrylovPBH.complex_ker_trivial_of_rational

/--
info: 'ObeliskV6.Analysis.KrylovPBH.rational_blind_eq_zero_of_complex_pbh' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.KrylovPBH.rational_blind_eq_zero_of_complex_pbh

/--
info: ObeliskV6.Analysis.KrylovPBH.rational_blind_eq_zero_of_complex_pbh.{u_1, u_2} {ι : Type u_1} {κ : Type u_2} [Fintype ι]
  [DecidableEq ι] [Fintype κ] [DecidableEq κ] (f : (ι → ℚ) →ₗ[ℚ] ι → ℚ) (r : (ι → ℚ) →ₗ[ℚ] κ → ℚ)
  (F : (ι → ℂ) →ₗ[ℂ] ι → ℂ) (Rr : (ι → ℂ) →ₗ[ℂ] κ → ℂ)
  (hF :
    ∀ (v : ι → ℚ),
      ((F : (ι → ℂ) → ι → ℂ) fun (i : ι) => (↑(v i) : ℂ)) = fun (i : ι) => (↑((f : (ι → ℚ) → ι → ℚ) v i) : ℂ))
  (hR :
    ∀ (v : ι → ℚ),
      ((Rr : (ι → ℂ) → κ → ℂ) fun (i : ι) => (↑(v i) : ℂ)) = fun (j : κ) => (↑((r : (ι → ℚ) → κ → ℚ) v j) : ℂ))
  (hker : ∀ (v : ι → ℚ), (f : (ι → ℚ) → ι → ℚ) v = 0 → (r : (ι → ℚ) → κ → ℚ) v = 0 → v = 0)
  (hpbh : ∀ (μ : ℂ), μ ≠ 0 → ∀ (w : ι → ℂ), (F : (ι → ℂ) → ι → ℂ) w = μ • w → (Rr : (ι → ℂ) → κ → ℂ) w = 0 → w = 0)
  (v : ι → ℚ) (hv : ∀ (k : ℕ), (r : (ι → ℚ) → κ → ℚ) ((f ^ k : (ι → ℚ) → ι → ℚ) v) = 0) : v = 0
-/
#guard_msgs in
#check ObeliskV6.Analysis.KrylovPBH.rational_blind_eq_zero_of_complex_pbh

/--
info: @[reducible] def ObeliskV6.Analysis.KrylovPBH.Tri : ℕ → Type :=
fun (n : ℕ) => { x : Fin n × Fin n // x.2 ≤ x.1 }
-/
#guard_msgs in
#print ObeliskV6.Analysis.KrylovPBH.Tri

/--
info: def ObeliskV6.Analysis.KrylovPBH.extTri : {α : Type} →
  [Lean.Grind.CommRing α] → {n : ℕ} → (ObeliskV6.Analysis.KrylovPBH.Tri n → α) → ℕ → ℕ → α :=
fun {α : Type} [Lean.Grind.CommRing α] {n : ℕ} (u : ObeliskV6.Analysis.KrylovPBH.Tri n → α) (p q : ℕ) =>
  if h : q ≤ p ∧ p < n then u ⟨(⟨p, ⋯⟩, ⟨q, ⋯⟩), ⋯⟩ else 0
-/
#guard_msgs in
#print ObeliskV6.Analysis.KrylovPBH.extTri

/--
info: 'ObeliskV6.Analysis.KrylovPBH.extTri_cell' does not depend on any axioms
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.KrylovPBH.extTri_cell

/--
info: ObeliskV6.Analysis.KrylovPBH.extTri_cell {α : Type} [Lean.Grind.CommRing α] {n : ℕ}
  (u : ObeliskV6.Analysis.KrylovPBH.Tri n → α) (x : ObeliskV6.Analysis.KrylovPBH.Tri n) :
  ObeliskV6.Analysis.KrylovPBH.extTri u (↑(↑x : Fin n × Fin n).1 : ℕ) (↑(↑x : Fin n × Fin n).2 : ℕ) = u x
-/
#guard_msgs in
#check ObeliskV6.Analysis.KrylovPBH.extTri_cell

/--
info: 'ObeliskV6.Analysis.KrylovPBH.extTri_of_inTri' does not depend on any axioms
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.KrylovPBH.extTri_of_inTri

/--
info: ObeliskV6.Analysis.KrylovPBH.extTri_of_inTri {α : Type} [Lean.Grind.CommRing α] {n : ℕ}
  (u : ObeliskV6.Analysis.KrylovPBH.Tri n → α) (p q : ℕ) (h : Obelisk.Readings.ConeReductions.inTri n p q) :
  ObeliskV6.Analysis.KrylovPBH.extTri u p q = u ⟨(⟨p, ⋯⟩, ⟨q, ⋯⟩), ⋯⟩
-/
#guard_msgs in
#check ObeliskV6.Analysis.KrylovPBH.extTri_of_inTri

/--
info: 'ObeliskV6.Analysis.KrylovPBH.extTri_add' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.KrylovPBH.extTri_add

/--
info: ObeliskV6.Analysis.KrylovPBH.extTri_add {α : Type} [Lean.Grind.CommRing α] {n : ℕ}
  (u v : ObeliskV6.Analysis.KrylovPBH.Tri n → α) (p q : ℕ) :
  ObeliskV6.Analysis.KrylovPBH.extTri (fun (y : ObeliskV6.Analysis.KrylovPBH.Tri n) => u y + v y) p q =
    ObeliskV6.Analysis.KrylovPBH.extTri u p q + ObeliskV6.Analysis.KrylovPBH.extTri v p q
-/
#guard_msgs in
#check ObeliskV6.Analysis.KrylovPBH.extTri_add

/--
info: 'ObeliskV6.Analysis.KrylovPBH.extTri_mul_left' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.KrylovPBH.extTri_mul_left

/--
info: ObeliskV6.Analysis.KrylovPBH.extTri_mul_left {α : Type} [Lean.Grind.CommRing α] {n : ℕ} (c : α)
  (u : ObeliskV6.Analysis.KrylovPBH.Tri n → α) (p q : ℕ) :
  ObeliskV6.Analysis.KrylovPBH.extTri (fun (y : ObeliskV6.Analysis.KrylovPBH.Tri n) => c * u y) p q =
    c * ObeliskV6.Analysis.KrylovPBH.extTri u p q
-/
#guard_msgs in
#check ObeliskV6.Analysis.KrylovPBH.extTri_mul_left

/--
info: 'ObeliskV6.Analysis.KrylovPBH.extTri_map' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.KrylovPBH.extTri_map

/--
info: ObeliskV6.Analysis.KrylovPBH.extTri_map {α : Type} [Lean.Grind.CommRing α] {n : ℕ}
  (φ : Obelisk.Readings.ConeSpectralPBH.RatHom α) (u : ObeliskV6.Analysis.KrylovPBH.Tri n → ℚ) (p q : ℕ) :
  ObeliskV6.Analysis.KrylovPBH.extTri (fun (y : ObeliskV6.Analysis.KrylovPBH.Tri n) => φ.toFun (u y)) p q =
    φ.toFun (ObeliskV6.Analysis.KrylovPBH.extTri u p q)
-/
#guard_msgs in
#check ObeliskV6.Analysis.KrylovPBH.extTri_map

/--
info: 'ObeliskV6.Analysis.KrylovPBH.triOp_add' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.KrylovPBH.triOp_add

/--
info: ObeliskV6.Analysis.KrylovPBH.triOp_add {α : Type} [Lean.Grind.CommRing α] (n : ℕ) (C : ℕ → ℕ → ℕ → ℕ → α)
  (u v : ℕ → ℕ → α) (p q : ℕ) :
  Obelisk.Readings.ConeReductions.triOp n C (fun (a b : ℕ) => u a b + v a b) p q =
    Obelisk.Readings.ConeReductions.triOp n C u p q + Obelisk.Readings.ConeReductions.triOp n C v p q
-/
#guard_msgs in
#check ObeliskV6.Analysis.KrylovPBH.triOp_add

/--
info: 'ObeliskV6.Analysis.KrylovPBH.triOp_mul_left' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.KrylovPBH.triOp_mul_left

/--
info: ObeliskV6.Analysis.KrylovPBH.triOp_mul_left {α : Type} [Lean.Grind.CommRing α] (n : ℕ) (C : ℕ → ℕ → ℕ → ℕ → α) (c : α)
  (u : ℕ → ℕ → α) (p q : ℕ) :
  Obelisk.Readings.ConeReductions.triOp n C (fun (a b : ℕ) => c * u a b) p q =
    c * Obelisk.Readings.ConeReductions.triOp n C u p q
-/
#guard_msgs in
#check ObeliskV6.Analysis.KrylovPBH.triOp_mul_left

/--
info: 'ObeliskV6.Analysis.KrylovPBH.triP_add' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.KrylovPBH.triP_add

/--
info: ObeliskV6.Analysis.KrylovPBH.triP_add {α : Type} [Lean.Grind.CommRing α] (half : α) (n : ℕ) (u v : ℕ → ℕ → α) (k : ℕ) :
  Obelisk.Readings.ConeReductions.triP half n (fun (a b : ℕ) => u a b + v a b) k =
    Obelisk.Readings.ConeReductions.triP half n u k + Obelisk.Readings.ConeReductions.triP half n v k
-/
#guard_msgs in
#check ObeliskV6.Analysis.KrylovPBH.triP_add

/--
info: 'ObeliskV6.Analysis.KrylovPBH.triP_mul_left' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.KrylovPBH.triP_mul_left

/--
info: ObeliskV6.Analysis.KrylovPBH.triP_mul_left {α : Type} [Lean.Grind.CommRing α] (half : α) (n : ℕ) (c : α) (u : ℕ → ℕ → α)
  (k : ℕ) :
  Obelisk.Readings.ConeReductions.triP half n (fun (a b : ℕ) => c * u a b) k =
    c * Obelisk.Readings.ConeReductions.triP half n u k
-/
#guard_msgs in
#check ObeliskV6.Analysis.KrylovPBH.triP_mul_left

/--
info: 'ObeliskV6.Analysis.KrylovPBH.ratHom_map_triOp' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.KrylovPBH.ratHom_map_triOp

/--
info: ObeliskV6.Analysis.KrylovPBH.ratHom_map_triOp {α : Type} [Lean.Grind.CommRing α]
  (φ : Obelisk.Readings.ConeSpectralPBH.RatHom α) (n : ℕ) (K : ℕ → ℕ → ℕ → ℕ → ℚ) (u : ℕ → ℕ → ℚ) (p q : ℕ) :
  φ.toFun (Obelisk.Readings.ConeReductions.triOp n K u p q) =
    Obelisk.Readings.ConeReductions.triOp n (Obelisk.Readings.ConeReductions.liftKernel φ.toFun K)
      (fun (a b : ℕ) => φ.toFun (u a b)) p q
-/
#guard_msgs in
#check ObeliskV6.Analysis.KrylovPBH.ratHom_map_triOp

/--
info: 'ObeliskV6.Analysis.KrylovPBH.ratHom_map_triP' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.KrylovPBH.ratHom_map_triP

/--
info: ObeliskV6.Analysis.KrylovPBH.ratHom_map_triP {α : Type} [Lean.Grind.CommRing α]
  (φ : Obelisk.Readings.ConeSpectralPBH.RatHom α) (n : ℕ) (u : ℕ → ℕ → ℚ) (k : ℕ) :
  φ.toFun (Obelisk.Readings.ConeReductions.triP (1 / 2) n u k) =
    Obelisk.Readings.ConeReductions.triP (φ.toFun (1 / 2)) n (fun (a b : ℕ) => φ.toFun (u a b)) k
-/
#guard_msgs in
#check ObeliskV6.Analysis.KrylovPBH.ratHom_map_triP

/--
info: def ObeliskV6.Analysis.KrylovPBH.sheetPair : {α : Type} →
  [inst : Lean.Grind.CommRing α] →
    Obelisk.Readings.ConeSpectralPBH.RatHom α →
      (n : ℕ) →
        (ObeliskV6.Analysis.KrylovPBH.Tri n ⊕ ObeliskV6.Analysis.KrylovPBH.Tri n → α) →
          ObeliskV6.Analysis.KrylovPBH.Tri n ⊕ ObeliskV6.Analysis.KrylovPBH.Tri n → α :=
fun {α : Type} [Lean.Grind.CommRing α] (φ : Obelisk.Readings.ConeSpectralPBH.RatHom α) (n : ℕ)
    (w : ObeliskV6.Analysis.KrylovPBH.Tri n ⊕ ObeliskV6.Analysis.KrylovPBH.Tri n → α)
    (x : ObeliskV6.Analysis.KrylovPBH.Tri n ⊕ ObeliskV6.Analysis.KrylovPBH.Tri n) =>
  match x with
  | Sum.inl x =>
    Obelisk.Readings.ConeReductions.triOp n
      (Obelisk.Readings.ConeReductions.liftKernel φ.toFun (Obelisk.Readings.ConeReductions.sheetLEKernel n))
      (ObeliskV6.Analysis.KrylovPBH.extTri fun (y : ObeliskV6.Analysis.KrylovPBH.Tri n) => w (Sum.inl y))
      (↑(↑x : Fin n × Fin n).1 : ℕ) (↑(↑x : Fin n × Fin n).2 : ℕ)
  | Sum.inr x =>
    Obelisk.Readings.ConeReductions.triOp n
      (Obelisk.Readings.ConeReductions.liftKernel φ.toFun (Obelisk.Readings.ConeReductions.sheetLITKernel n))
      (ObeliskV6.Analysis.KrylovPBH.extTri fun (y : ObeliskV6.Analysis.KrylovPBH.Tri n) => w (Sum.inr y))
      (↑(↑x : Fin n × Fin n).1 : ℕ) (↑(↑x : Fin n × Fin n).2 : ℕ)
-/
#guard_msgs in
#print ObeliskV6.Analysis.KrylovPBH.sheetPair

/--
info: def ObeliskV6.Analysis.KrylovPBH.pooledPair : {α : Type} →
  [inst : Lean.Grind.CommRing α] →
    Obelisk.Readings.ConeSpectralPBH.RatHom α →
      (n : ℕ) → (ObeliskV6.Analysis.KrylovPBH.Tri n ⊕ ObeliskV6.Analysis.KrylovPBH.Tri n → α) → Fin n → α :=
fun {α : Type} [Lean.Grind.CommRing α] (φ : Obelisk.Readings.ConeSpectralPBH.RatHom α) (n : ℕ)
    (w : ObeliskV6.Analysis.KrylovPBH.Tri n ⊕ ObeliskV6.Analysis.KrylovPBH.Tri n → α) (k : Fin n) =>
  Obelisk.Readings.ConeReductions.triP (φ.toFun (1 / 2)) n
      (ObeliskV6.Analysis.KrylovPBH.extTri fun (y : ObeliskV6.Analysis.KrylovPBH.Tri n) => w (Sum.inl y)) (↑k : ℕ) +
    Obelisk.Readings.ConeReductions.triP (φ.toFun (1 / 2)) n
      (ObeliskV6.Analysis.KrylovPBH.extTri fun (y : ObeliskV6.Analysis.KrylovPBH.Tri n) => w (Sum.inr y)) (↑k : ℕ)
-/
#guard_msgs in
#print ObeliskV6.Analysis.KrylovPBH.pooledPair

/--
info: 'ObeliskV6.Analysis.KrylovPBH.sheetPair_add' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.KrylovPBH.sheetPair_add

/--
info: ObeliskV6.Analysis.KrylovPBH.sheetPair_add {α : Type} [Lean.Grind.CommRing α]
  (φ : Obelisk.Readings.ConeSpectralPBH.RatHom α) (n : ℕ)
  (w w' : ObeliskV6.Analysis.KrylovPBH.Tri n ⊕ ObeliskV6.Analysis.KrylovPBH.Tri n → α) :
  (ObeliskV6.Analysis.KrylovPBH.sheetPair φ n
      fun (i : ObeliskV6.Analysis.KrylovPBH.Tri n ⊕ ObeliskV6.Analysis.KrylovPBH.Tri n) => w i + w' i) =
    fun (i : ObeliskV6.Analysis.KrylovPBH.Tri n ⊕ ObeliskV6.Analysis.KrylovPBH.Tri n) =>
    ObeliskV6.Analysis.KrylovPBH.sheetPair φ n w i + ObeliskV6.Analysis.KrylovPBH.sheetPair φ n w' i
-/
#guard_msgs in
#check ObeliskV6.Analysis.KrylovPBH.sheetPair_add

/--
info: 'ObeliskV6.Analysis.KrylovPBH.sheetPair_mul_left' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.KrylovPBH.sheetPair_mul_left

/--
info: ObeliskV6.Analysis.KrylovPBH.sheetPair_mul_left {α : Type} [Lean.Grind.CommRing α]
  (φ : Obelisk.Readings.ConeSpectralPBH.RatHom α) (n : ℕ) (c : α)
  (w : ObeliskV6.Analysis.KrylovPBH.Tri n ⊕ ObeliskV6.Analysis.KrylovPBH.Tri n → α) :
  (ObeliskV6.Analysis.KrylovPBH.sheetPair φ n
      fun (i : ObeliskV6.Analysis.KrylovPBH.Tri n ⊕ ObeliskV6.Analysis.KrylovPBH.Tri n) => c * w i) =
    fun (i : ObeliskV6.Analysis.KrylovPBH.Tri n ⊕ ObeliskV6.Analysis.KrylovPBH.Tri n) =>
    c * ObeliskV6.Analysis.KrylovPBH.sheetPair φ n w i
-/
#guard_msgs in
#check ObeliskV6.Analysis.KrylovPBH.sheetPair_mul_left

/--
info: 'ObeliskV6.Analysis.KrylovPBH.pooledPair_add' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.KrylovPBH.pooledPair_add

/--
info: ObeliskV6.Analysis.KrylovPBH.pooledPair_add {α : Type} [Lean.Grind.CommRing α]
  (φ : Obelisk.Readings.ConeSpectralPBH.RatHom α) (n : ℕ)
  (w w' : ObeliskV6.Analysis.KrylovPBH.Tri n ⊕ ObeliskV6.Analysis.KrylovPBH.Tri n → α) :
  (ObeliskV6.Analysis.KrylovPBH.pooledPair φ n
      fun (i : ObeliskV6.Analysis.KrylovPBH.Tri n ⊕ ObeliskV6.Analysis.KrylovPBH.Tri n) => w i + w' i) =
    fun (k : Fin n) =>
    ObeliskV6.Analysis.KrylovPBH.pooledPair φ n w k + ObeliskV6.Analysis.KrylovPBH.pooledPair φ n w' k
-/
#guard_msgs in
#check ObeliskV6.Analysis.KrylovPBH.pooledPair_add

/--
info: 'ObeliskV6.Analysis.KrylovPBH.pooledPair_mul_left' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.KrylovPBH.pooledPair_mul_left

/--
info: ObeliskV6.Analysis.KrylovPBH.pooledPair_mul_left {α : Type} [Lean.Grind.CommRing α]
  (φ : Obelisk.Readings.ConeSpectralPBH.RatHom α) (n : ℕ) (c : α)
  (w : ObeliskV6.Analysis.KrylovPBH.Tri n ⊕ ObeliskV6.Analysis.KrylovPBH.Tri n → α) :
  (ObeliskV6.Analysis.KrylovPBH.pooledPair φ n
      fun (i : ObeliskV6.Analysis.KrylovPBH.Tri n ⊕ ObeliskV6.Analysis.KrylovPBH.Tri n) => c * w i) =
    fun (k : Fin n) => c * ObeliskV6.Analysis.KrylovPBH.pooledPair φ n w k
-/
#guard_msgs in
#check ObeliskV6.Analysis.KrylovPBH.pooledPair_mul_left

/--
info: 'ObeliskV6.Analysis.KrylovPBH.sheetPair_map' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.KrylovPBH.sheetPair_map

/--
info: ObeliskV6.Analysis.KrylovPBH.sheetPair_map {α : Type} [Lean.Grind.CommRing α]
  (φ : Obelisk.Readings.ConeSpectralPBH.RatHom α) (n : ℕ)
  (v : ObeliskV6.Analysis.KrylovPBH.Tri n ⊕ ObeliskV6.Analysis.KrylovPBH.Tri n → ℚ) :
  (ObeliskV6.Analysis.KrylovPBH.sheetPair φ n
      fun (i : ObeliskV6.Analysis.KrylovPBH.Tri n ⊕ ObeliskV6.Analysis.KrylovPBH.Tri n) => φ.toFun (v i)) =
    fun (i : ObeliskV6.Analysis.KrylovPBH.Tri n ⊕ ObeliskV6.Analysis.KrylovPBH.Tri n) =>
    φ.toFun (ObeliskV6.Analysis.KrylovPBH.sheetPair Obelisk.Readings.ConeSpectralPBH.RatHom.id n v i)
-/
#guard_msgs in
#check ObeliskV6.Analysis.KrylovPBH.sheetPair_map

/--
info: 'ObeliskV6.Analysis.KrylovPBH.pooledPair_map' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.KrylovPBH.pooledPair_map

/--
info: ObeliskV6.Analysis.KrylovPBH.pooledPair_map {α : Type} [Lean.Grind.CommRing α]
  (φ : Obelisk.Readings.ConeSpectralPBH.RatHom α) (n : ℕ)
  (v : ObeliskV6.Analysis.KrylovPBH.Tri n ⊕ ObeliskV6.Analysis.KrylovPBH.Tri n → ℚ) :
  (ObeliskV6.Analysis.KrylovPBH.pooledPair φ n
      fun (i : ObeliskV6.Analysis.KrylovPBH.Tri n ⊕ ObeliskV6.Analysis.KrylovPBH.Tri n) => φ.toFun (v i)) =
    fun (k : Fin n) =>
    φ.toFun (ObeliskV6.Analysis.KrylovPBH.pooledPair Obelisk.Readings.ConeSpectralPBH.RatHom.id n v k)
-/
#guard_msgs in
#check ObeliskV6.Analysis.KrylovPBH.pooledPair_map

/--
info: def ObeliskV6.Analysis.KrylovPBH.ratHomComplex : Obelisk.Readings.ConeSpectralPBH.RatHom ℂ :=
{ toFun := fun (q : ℚ) => (↑q : ℂ), map_zero := ObeliskV6.Analysis.KrylovPBH.ratHomComplex._proof_1,
  map_one := ObeliskV6.Analysis.KrylovPBH.ratHomComplex._proof_2,
  map_add := ObeliskV6.Analysis.KrylovPBH.ratHomComplex._proof_3,
  map_mul := ObeliskV6.Analysis.KrylovPBH.ratHomComplex._proof_4 }
-/
#guard_msgs in
#print ObeliskV6.Analysis.KrylovPBH.ratHomComplex

/--
info: def ObeliskV6.Analysis.KrylovPBH.SheetsDisjoint : ℕ → Prop :=
fun (n : ℕ) =>
  ∀ (lam : ℂ),
    lam ≠ 0 →
      ¬(Obelisk.Readings.ConeJointPBH.HasSheetEig ObeliskV6.Analysis.KrylovPBH.ratHomComplex n lam
            (Obelisk.Readings.ConeReductions.sheetLEKernel n) ∧
          Obelisk.Readings.ConeJointPBH.HasSheetEig ObeliskV6.Analysis.KrylovPBH.ratHomComplex n lam
            (Obelisk.Readings.ConeReductions.sheetLITKernel n))
-/
#guard_msgs in
#print ObeliskV6.Analysis.KrylovPBH.SheetsDisjoint

/--
info: def ObeliskV6.Analysis.KrylovPBH.sheetPairQ : (n : ℕ) →
  (ObeliskV6.Analysis.KrylovPBH.Tri n ⊕ ObeliskV6.Analysis.KrylovPBH.Tri n → ℚ) →ₗ[ℚ]
    ObeliskV6.Analysis.KrylovPBH.Tri n ⊕ ObeliskV6.Analysis.KrylovPBH.Tri n → ℚ :=
fun (n : ℕ) =>
  { toFun := ObeliskV6.Analysis.KrylovPBH.sheetPair Obelisk.Readings.ConeSpectralPBH.RatHom.id n, map_add' := ⋯,
    map_smul' := ⋯ }
-/
#guard_msgs in
#print ObeliskV6.Analysis.KrylovPBH.sheetPairQ

/--
info: def ObeliskV6.Analysis.KrylovPBH.pooledPairQ : (n : ℕ) →
  (ObeliskV6.Analysis.KrylovPBH.Tri n ⊕ ObeliskV6.Analysis.KrylovPBH.Tri n → ℚ) →ₗ[ℚ] Fin n → ℚ :=
fun (n : ℕ) =>
  { toFun := ObeliskV6.Analysis.KrylovPBH.pooledPair Obelisk.Readings.ConeSpectralPBH.RatHom.id n, map_add' := ⋯,
    map_smul' := ⋯ }
-/
#guard_msgs in
#print ObeliskV6.Analysis.KrylovPBH.pooledPairQ

/--
info: def ObeliskV6.Analysis.KrylovPBH.sheetPairC : (n : ℕ) →
  (ObeliskV6.Analysis.KrylovPBH.Tri n ⊕ ObeliskV6.Analysis.KrylovPBH.Tri n → ℂ) →ₗ[ℂ]
    ObeliskV6.Analysis.KrylovPBH.Tri n ⊕ ObeliskV6.Analysis.KrylovPBH.Tri n → ℂ :=
fun (n : ℕ) =>
  { toFun := ObeliskV6.Analysis.KrylovPBH.sheetPair ObeliskV6.Analysis.KrylovPBH.ratHomComplex n, map_add' := ⋯,
    map_smul' := ⋯ }
-/
#guard_msgs in
#print ObeliskV6.Analysis.KrylovPBH.sheetPairC

/--
info: def ObeliskV6.Analysis.KrylovPBH.pooledPairC : (n : ℕ) →
  (ObeliskV6.Analysis.KrylovPBH.Tri n ⊕ ObeliskV6.Analysis.KrylovPBH.Tri n → ℂ) →ₗ[ℂ] Fin n → ℂ :=
fun (n : ℕ) =>
  { toFun := ObeliskV6.Analysis.KrylovPBH.pooledPair ObeliskV6.Analysis.KrylovPBH.ratHomComplex n, map_add' := ⋯,
    map_smul' := ⋯ }
-/
#guard_msgs in
#print ObeliskV6.Analysis.KrylovPBH.pooledPairC

/--
info: def ObeliskV6.Analysis.KrylovPBH.res : (n : ℕ) →
  Obelisk.Readings.ProductChannel.Vec → ObeliskV6.Analysis.KrylovPBH.Tri n ⊕ ObeliskV6.Analysis.KrylovPBH.Tri n → ℚ :=
fun (n : ℕ) (v : Obelisk.Readings.ProductChannel.Vec)
    (x : ObeliskV6.Analysis.KrylovPBH.Tri n ⊕ ObeliskV6.Analysis.KrylovPBH.Tri n) =>
  match x with
  | Sum.inl x => v Obelisk.Readings.ProductChannel.Side.E (↑(↑x : Fin n × Fin n).1 : ℕ) (↑(↑x : Fin n × Fin n).2 : ℕ)
  | Sum.inr x => v Obelisk.Readings.ProductChannel.Side.I (↑(↑x : Fin n × Fin n).2 : ℕ) (↑(↑x : Fin n × Fin n).1 : ℕ)
-/
#guard_msgs in
#print ObeliskV6.Analysis.KrylovPBH.res

/--
info: def ObeliskV6.Analysis.KrylovPBH.unres : (n : ℕ) →
  (ObeliskV6.Analysis.KrylovPBH.Tri n ⊕ ObeliskV6.Analysis.KrylovPBH.Tri n → ℚ) → Obelisk.Readings.ProductChannel.Vec :=
fun (n : ℕ) (u : ObeliskV6.Analysis.KrylovPBH.Tri n ⊕ ObeliskV6.Analysis.KrylovPBH.Tri n → ℚ)
    (s : Obelisk.Readings.ProductChannel.Side) (i j : ℕ) =>
  match s with
  | Obelisk.Readings.ProductChannel.Side.E =>
    ObeliskV6.Analysis.KrylovPBH.extTri (fun (y : ObeliskV6.Analysis.KrylovPBH.Tri n) => u (Sum.inl y)) i j
  | Obelisk.Readings.ProductChannel.Side.I =>
    ObeliskV6.Analysis.KrylovPBH.extTri (fun (y : ObeliskV6.Analysis.KrylovPBH.Tri n) => u (Sum.inr y)) j i
-/
#guard_msgs in
#print ObeliskV6.Analysis.KrylovPBH.unres

/--
info: 'ObeliskV6.Analysis.KrylovPBH.res_unres' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.KrylovPBH.res_unres

/--
info: ObeliskV6.Analysis.KrylovPBH.res_unres (n : ℕ)
  (u : ObeliskV6.Analysis.KrylovPBH.Tri n ⊕ ObeliskV6.Analysis.KrylovPBH.Tri n → ℚ) :
  ObeliskV6.Analysis.KrylovPBH.res n (ObeliskV6.Analysis.KrylovPBH.unres n u) = u
-/
#guard_msgs in
#check ObeliskV6.Analysis.KrylovPBH.res_unres

/--
info: 'ObeliskV6.Analysis.KrylovPBH.res_L0' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.KrylovPBH.res_L0

/--
info: ObeliskV6.Analysis.KrylovPBH.res_L0 (n : ℕ) (hn : 1 ≤ n) (v : Obelisk.Readings.ProductChannel.Vec) :
  ObeliskV6.Analysis.KrylovPBH.res n (Obelisk.Readings.ProductChannel.L0 true n v) =
    (ObeliskV6.Analysis.KrylovPBH.sheetPairQ n :
        (ObeliskV6.Analysis.KrylovPBH.Tri n ⊕ ObeliskV6.Analysis.KrylovPBH.Tri n → ℚ) →
          ObeliskV6.Analysis.KrylovPBH.Tri n ⊕ ObeliskV6.Analysis.KrylovPBH.Tri n → ℚ)
      (ObeliskV6.Analysis.KrylovPBH.res n v)
-/
#guard_msgs in
#check ObeliskV6.Analysis.KrylovPBH.res_L0

/--
info: 'ObeliskV6.Analysis.KrylovPBH.pooledPairQ_res' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.KrylovPBH.pooledPairQ_res

/--
info: ObeliskV6.Analysis.KrylovPBH.pooledPairQ_res (n : ℕ) (v : Obelisk.Readings.ProductChannel.Vec) (k : Fin n) :
  (ObeliskV6.Analysis.KrylovPBH.pooledPairQ n :
        (ObeliskV6.Analysis.KrylovPBH.Tri n ⊕ ObeliskV6.Analysis.KrylovPBH.Tri n → ℚ) → Fin n → ℚ)
      (ObeliskV6.Analysis.KrylovPBH.res n v) k =
    Obelisk.Readings.ProductChannel.finePooled n v (↑k : ℕ)
-/
#guard_msgs in
#check ObeliskV6.Analysis.KrylovPBH.pooledPairQ_res

/--
info: 'ObeliskV6.Analysis.KrylovPBH.res_iterOp' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.KrylovPBH.res_iterOp

/--
info: ObeliskV6.Analysis.KrylovPBH.res_iterOp (n : ℕ) (hn : 1 ≤ n) (v : Obelisk.Readings.ProductChannel.Vec) (k : ℕ) :
  ObeliskV6.Analysis.KrylovPBH.res n
      (Obelisk.Readings.ProductChannel.iterOp (Obelisk.Readings.ProductChannel.L0 true n) k v) =
    (ObeliskV6.Analysis.KrylovPBH.sheetPairQ n ^ k :
        (ObeliskV6.Analysis.KrylovPBH.Tri n ⊕ ObeliskV6.Analysis.KrylovPBH.Tri n → ℚ) →
          ObeliskV6.Analysis.KrylovPBH.Tri n ⊕ ObeliskV6.Analysis.KrylovPBH.Tri n → ℚ)
      (ObeliskV6.Analysis.KrylovPBH.res n v)
-/
#guard_msgs in
#check ObeliskV6.Analysis.KrylovPBH.res_iterOp

/--
info: 'ObeliskV6.Analysis.KrylovPBH.sheetPairQ_ker' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.KrylovPBH.sheetPairQ_ker

/--
info: ObeliskV6.Analysis.KrylovPBH.sheetPairQ_ker (n : ℕ) (hn : 2 ≤ n)
  (u : ObeliskV6.Analysis.KrylovPBH.Tri n ⊕ ObeliskV6.Analysis.KrylovPBH.Tri n → ℚ)
  (h1 :
    (ObeliskV6.Analysis.KrylovPBH.sheetPairQ n :
          (ObeliskV6.Analysis.KrylovPBH.Tri n ⊕ ObeliskV6.Analysis.KrylovPBH.Tri n → ℚ) →
            ObeliskV6.Analysis.KrylovPBH.Tri n ⊕ ObeliskV6.Analysis.KrylovPBH.Tri n → ℚ)
        u =
      0)
  (h2 :
    (ObeliskV6.Analysis.KrylovPBH.pooledPairQ n :
          (ObeliskV6.Analysis.KrylovPBH.Tri n ⊕ ObeliskV6.Analysis.KrylovPBH.Tri n → ℚ) → Fin n → ℚ)
        u =
      0) :
  u = 0
-/
#guard_msgs in
#check ObeliskV6.Analysis.KrylovPBH.sheetPairQ_ker

/--
info: 'ObeliskV6.Analysis.KrylovPBH.sheetPairC_cast' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.KrylovPBH.sheetPairC_cast

/--
info: ObeliskV6.Analysis.KrylovPBH.sheetPairC_cast (n : ℕ)
  (v : ObeliskV6.Analysis.KrylovPBH.Tri n ⊕ ObeliskV6.Analysis.KrylovPBH.Tri n → ℚ) :
  ((ObeliskV6.Analysis.KrylovPBH.sheetPairC n :
        (ObeliskV6.Analysis.KrylovPBH.Tri n ⊕ ObeliskV6.Analysis.KrylovPBH.Tri n → ℂ) →
          ObeliskV6.Analysis.KrylovPBH.Tri n ⊕ ObeliskV6.Analysis.KrylovPBH.Tri n → ℂ)
      fun (i : ObeliskV6.Analysis.KrylovPBH.Tri n ⊕ ObeliskV6.Analysis.KrylovPBH.Tri n) => (↑(v i) : ℂ)) =
    fun (i : ObeliskV6.Analysis.KrylovPBH.Tri n ⊕ ObeliskV6.Analysis.KrylovPBH.Tri n) =>
    (↑((ObeliskV6.Analysis.KrylovPBH.sheetPairQ n :
            (ObeliskV6.Analysis.KrylovPBH.Tri n ⊕ ObeliskV6.Analysis.KrylovPBH.Tri n → ℚ) →
              ObeliskV6.Analysis.KrylovPBH.Tri n ⊕ ObeliskV6.Analysis.KrylovPBH.Tri n → ℚ)
          v i) :
      ℂ)
-/
#guard_msgs in
#check ObeliskV6.Analysis.KrylovPBH.sheetPairC_cast

/--
info: 'ObeliskV6.Analysis.KrylovPBH.pooledPairC_cast' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.KrylovPBH.pooledPairC_cast

/--
info: ObeliskV6.Analysis.KrylovPBH.pooledPairC_cast (n : ℕ)
  (v : ObeliskV6.Analysis.KrylovPBH.Tri n ⊕ ObeliskV6.Analysis.KrylovPBH.Tri n → ℚ) :
  ((ObeliskV6.Analysis.KrylovPBH.pooledPairC n :
        (ObeliskV6.Analysis.KrylovPBH.Tri n ⊕ ObeliskV6.Analysis.KrylovPBH.Tri n → ℂ) → Fin n → ℂ)
      fun (i : ObeliskV6.Analysis.KrylovPBH.Tri n ⊕ ObeliskV6.Analysis.KrylovPBH.Tri n) => (↑(v i) : ℂ)) =
    fun (k : Fin n) =>
    (↑((ObeliskV6.Analysis.KrylovPBH.pooledPairQ n :
            (ObeliskV6.Analysis.KrylovPBH.Tri n ⊕ ObeliskV6.Analysis.KrylovPBH.Tri n → ℚ) → Fin n → ℚ)
          v k) :
      ℂ)
-/
#guard_msgs in
#check ObeliskV6.Analysis.KrylovPBH.pooledPairC_cast

/--
info: 'ObeliskV6.Analysis.KrylovPBH.sheetPairC_pbh' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.KrylovPBH.sheetPairC_pbh

/--
info: ObeliskV6.Analysis.KrylovPBH.sheetPairC_pbh (n : ℕ) (hn : 2 ≤ n) (hS2 : ObeliskV6.Analysis.KrylovPBH.SheetsDisjoint n)
  (μ : ℂ) (hμ : μ ≠ 0) (w : ObeliskV6.Analysis.KrylovPBH.Tri n ⊕ ObeliskV6.Analysis.KrylovPBH.Tri n → ℂ)
  (h1 :
    (ObeliskV6.Analysis.KrylovPBH.sheetPairC n :
          (ObeliskV6.Analysis.KrylovPBH.Tri n ⊕ ObeliskV6.Analysis.KrylovPBH.Tri n → ℂ) →
            ObeliskV6.Analysis.KrylovPBH.Tri n ⊕ ObeliskV6.Analysis.KrylovPBH.Tri n → ℂ)
        w =
      μ • w)
  (h2 :
    (ObeliskV6.Analysis.KrylovPBH.pooledPairC n :
          (ObeliskV6.Analysis.KrylovPBH.Tri n ⊕ ObeliskV6.Analysis.KrylovPBH.Tri n → ℂ) → Fin n → ℂ)
        w =
      0) :
  w = 0
-/
#guard_msgs in
#check ObeliskV6.Analysis.KrylovPBH.sheetPairC_pbh

/--
info: 'ObeliskV6.Analysis.KrylovPBH.cone_blind_over_time_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.KrylovPBH.cone_blind_over_time_eq_zero

/--
info: ObeliskV6.Analysis.KrylovPBH.cone_blind_over_time_eq_zero (n : ℕ) (hn : 2 ≤ n)
  (hS2 : ObeliskV6.Analysis.KrylovPBH.SheetsDisjoint n) (v : Obelisk.Readings.ProductChannel.Vec)
  (hblind :
    ∀ (k m : ℕ),
      m < n →
        Obelisk.Readings.ProductChannel.finePooled n
            (Obelisk.Readings.ProductChannel.iterOp (Obelisk.Readings.ProductChannel.L0 true n) k v) m =
          0)
  (s : Obelisk.Readings.ProductChannel.Side) (i j : ℕ) : Obelisk.Readings.ProductChannel.validSite n s i j → v s i j = 0
-/
#guard_msgs in
#check ObeliskV6.Analysis.KrylovPBH.cone_blind_over_time_eq_zero

/--
info: 'ObeliskV6.Analysis.KrylovPBH.cone_blindFlag_all_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.KrylovPBH.cone_blindFlag_all_eq_zero

/--
info: ObeliskV6.Analysis.KrylovPBH.cone_blindFlag_all_eq_zero (n : ℕ) (hn : 2 ≤ n)
  (hS2 : ObeliskV6.Analysis.KrylovPBH.SheetsDisjoint n) (v : Obelisk.Readings.ProductChannel.Vec)
  (hv : ∀ (k : ℕ), Obelisk.Readings.ConeReductions.ConeBlindFlag n k v) (s : Obelisk.Readings.ProductChannel.Side)
  (i j : ℕ) : Obelisk.Readings.ProductChannel.validSite n s i j → v s i j = 0
-/
#guard_msgs in
#check ObeliskV6.Analysis.KrylovPBH.cone_blindFlag_all_eq_zero

/--
info: 'ObeliskV6.Analysis.KrylovPBH.sheetLE_two_eigenvalue' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.KrylovPBH.sheetLE_two_eigenvalue

/--
info: ObeliskV6.Analysis.KrylovPBH.sheetLE_two_eigenvalue (lam : ℂ) (hlam : lam ≠ 0)
  (h :
    Obelisk.Readings.ConeJointPBH.HasSheetEig ObeliskV6.Analysis.KrylovPBH.ratHomComplex 2 lam
      (Obelisk.Readings.ConeReductions.sheetLEKernel 2)) :
  3 * lam ^ 2 + 23 * lam + 40 = 0
-/
#guard_msgs in
#check ObeliskV6.Analysis.KrylovPBH.sheetLE_two_eigenvalue

/--
info: 'ObeliskV6.Analysis.KrylovPBH.sheetLIT_two_eigenvalue' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.KrylovPBH.sheetLIT_two_eigenvalue

/--
info: ObeliskV6.Analysis.KrylovPBH.sheetLIT_two_eigenvalue (lam : ℂ) (hlam : lam ≠ 0)
  (h :
    Obelisk.Readings.ConeJointPBH.HasSheetEig ObeliskV6.Analysis.KrylovPBH.ratHomComplex 2 lam
      (Obelisk.Readings.ConeReductions.sheetLITKernel 2)) :
  3 * lam ^ 2 + 19 * lam + 24 = 0
-/
#guard_msgs in
#check ObeliskV6.Analysis.KrylovPBH.sheetLIT_two_eigenvalue

/--
info: 'ObeliskV6.Analysis.KrylovPBH.sheetsDisjoint_two' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.KrylovPBH.sheetsDisjoint_two

/--
info: ObeliskV6.Analysis.KrylovPBH.sheetsDisjoint_two : ObeliskV6.Analysis.KrylovPBH.SheetsDisjoint 2
-/
#guard_msgs in
#check ObeliskV6.Analysis.KrylovPBH.sheetsDisjoint_two

/--
info: 'ObeliskV6.Analysis.KrylovPBH.cone_blind_over_time_eq_zero_two' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.KrylovPBH.cone_blind_over_time_eq_zero_two

/--
info: ObeliskV6.Analysis.KrylovPBH.cone_blind_over_time_eq_zero_two (v : Obelisk.Readings.ProductChannel.Vec)
  (hblind :
    ∀ (k m : ℕ),
      m < 2 →
        Obelisk.Readings.ProductChannel.finePooled 2
            (Obelisk.Readings.ProductChannel.iterOp (Obelisk.Readings.ProductChannel.L0 true 2) k v) m =
          0)
  (s : Obelisk.Readings.ProductChannel.Side) (i j : ℕ) : Obelisk.Readings.ProductChannel.validSite 2 s i j → v s i j = 0
-/
#guard_msgs in
#check ObeliskV6.Analysis.KrylovPBH.cone_blind_over_time_eq_zero_two

/-! ## ObeliskV6.Analysis.Substrate.Necessity — `ObeliskV6/Analysis/Substrate/Necessity.lean` -/

/--
info: def Obelisk.Substrate.diagLaw : (m : ℕ) → (Fin m → ℝ) → Obelisk.Substrate.QuadraticLaw (ℝ × (Fin m → ℝ)) :=
fun (m : ℕ) (ε : Fin m → ℝ) =>
  { mul := fun (x y : ℝ × (Fin m → ℝ)) => (x.1 * y.1 + ∑ i : Fin m, ε i * x.2 i * y.2 i, x.1 • y.2 + y.1 • x.2),
    e := (1, 0), mul_e := ⋯, mul_comm := ⋯, mul_add := ⋯, mul_smul := ⋯, trace := LinearMap.fst ℝ ℝ (Fin m → ℝ),
    trace_e := ⋯, norm := fun (x : ℝ × (Fin m → ℝ)) => x.1 ^ 2 - ∑ i : Fin m, ε i * x.2 i * x.2 i, square := ⋯ }
-/
#guard_msgs in
#print Obelisk.Substrate.diagLaw

/--
info: 'Obelisk.Substrate.diagLaw_mul_fst' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.diagLaw_mul_fst

/--
info: Obelisk.Substrate.diagLaw_mul_fst (m : ℕ) (ε : Fin m → ℝ) (x y : ℝ × (Fin m → ℝ)) :
  ((Obelisk.Substrate.diagLaw m ε).mul x y).1 = x.1 * y.1 + ∑ i : Fin m, ε i * x.2 i * y.2 i
-/
#guard_msgs in
#check Obelisk.Substrate.diagLaw_mul_fst

/--
info: 'Obelisk.Substrate.diagLaw_mul_snd' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.diagLaw_mul_snd

/--
info: Obelisk.Substrate.diagLaw_mul_snd (m : ℕ) (ε : Fin m → ℝ) (x y : ℝ × (Fin m → ℝ)) :
  ((Obelisk.Substrate.diagLaw m ε).mul x y).2 = x.1 • y.2 + y.1 • x.2
-/
#guard_msgs in
#check Obelisk.Substrate.diagLaw_mul_snd

/--
info: 'Obelisk.Substrate.diagLaw_e' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.diagLaw_e

/--
info: Obelisk.Substrate.diagLaw_e (m : ℕ) (ε : Fin m → ℝ) : (Obelisk.Substrate.diagLaw m ε).e = (1, 0)
-/
#guard_msgs in
#check Obelisk.Substrate.diagLaw_e

/--
info: 'Obelisk.Substrate.diagLaw_trace' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.diagLaw_trace

/--
info: Obelisk.Substrate.diagLaw_trace (m : ℕ) (ε : Fin m → ℝ) (x : ℝ × (Fin m → ℝ)) :
  ((Obelisk.Substrate.diagLaw m ε).trace : ℝ × (Fin m → ℝ) → ℝ) x = x.1
-/
#guard_msgs in
#check Obelisk.Substrate.diagLaw_trace

/--
info: 'Obelisk.Substrate.finrank_diagSpace' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.finrank_diagSpace

/--
info: Obelisk.Substrate.finrank_diagSpace (m : ℕ) : Module.finrank ℝ (ℝ × (Fin m → ℝ)) = m + 1
-/
#guard_msgs in
#check Obelisk.Substrate.finrank_diagSpace

/--
info: 'Obelisk.Substrate.finrank_traceKer_diagLaw' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.finrank_traceKer_diagLaw

/--
info: Obelisk.Substrate.finrank_traceKer_diagLaw (m : ℕ) (ε : Fin m → ℝ) :
  Module.finrank ℝ ↥(Obelisk.Substrate.traceKer (Obelisk.Substrate.diagLaw m ε)) = m
-/
#guard_msgs in
#check Obelisk.Substrate.finrank_traceKer_diagLaw

/--
info: 'Obelisk.Substrate.diagLaw_formallyReal' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.diagLaw_formallyReal

/--
info: Obelisk.Substrate.diagLaw_formallyReal (m : ℕ) (ε : Fin m → ℝ) (hε : ∀ (i : Fin m), 0 < ε i) :
  Obelisk.Substrate.FormallyReal (Obelisk.Substrate.diagLaw m ε)
-/
#guard_msgs in
#check Obelisk.Substrate.diagLaw_formallyReal

/--
info: 'Obelisk.Substrate.diagLaw_not_formallyReal' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.diagLaw_not_formallyReal

/--
info: Obelisk.Substrate.diagLaw_not_formallyReal (m : ℕ) (ε : Fin m → ℝ) (i : Fin m) (hε : ε i ≤ 0) :
  ¬Obelisk.Substrate.FormallyReal (Obelisk.Substrate.diagLaw m ε)
-/
#guard_msgs in
#check Obelisk.Substrate.diagLaw_not_formallyReal

/--
info: def Obelisk.Substrate.negKer : (m : ℕ) → (ℝ × (Fin m → ℝ)) ≃ₗ[ℝ] ℝ × (Fin m → ℝ) :=
fun (m : ℕ) => (LinearEquiv.refl ℝ ℝ).prodCongr (LinearEquiv.neg ℝ)
-/
#guard_msgs in
#print Obelisk.Substrate.negKer

/--
info: 'Obelisk.Substrate.negKer_apply' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.negKer_apply

/--
info: Obelisk.Substrate.negKer_apply (m : ℕ) (x : ℝ × (Fin m → ℝ)) :
  (Obelisk.Substrate.negKer m : ℝ × (Fin m → ℝ) → ℝ × (Fin m → ℝ)) x = (x.1, -x.2)
-/
#guard_msgs in
#check Obelisk.Substrate.negKer_apply

/--
info: 'Obelisk.Substrate.negKer_isAut' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.negKer_isAut

/--
info: Obelisk.Substrate.negKer_isAut (m : ℕ) (ε : Fin m → ℝ) :
  Obelisk.Substrate.IsAut (Obelisk.Substrate.diagLaw m ε) (Obelisk.Substrate.negKer m)
-/
#guard_msgs in
#check Obelisk.Substrate.negKer_isAut

/--
info: 'Obelisk.Substrate.negKer_det' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.negKer_det

/--
info: Obelisk.Substrate.negKer_det (m : ℕ) :
  (LinearMap.det : (ℝ × (Fin m → ℝ) →ₗ[ℝ] ℝ × (Fin m → ℝ)) → ℝ)
      (↑(Obelisk.Substrate.negKer m) : ℝ × (Fin m → ℝ) →ₗ[ℝ] ℝ × (Fin m → ℝ)) =
    (-1) ^ m
-/
#guard_msgs in
#check Obelisk.Substrate.negKer_det

/--
info: 'Obelisk.Substrate.negKer_ne_one' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.negKer_ne_one

/--
info: Obelisk.Substrate.negKer_ne_one (m : ℕ) (hm : 1 ≤ m) : Obelisk.Substrate.negKer m ≠ 1
-/
#guard_msgs in
#check Obelisk.Substrate.negKer_ne_one

/--
info: def Obelisk.Substrate.kerEquiv : (ε : Fin 2 → ℝ) →
  ↥(Obelisk.Substrate.traceKer (Obelisk.Substrate.diagLaw 2 ε)) ≃ₗ[ℝ] Fin 2 → ℝ :=
fun (ε : Fin 2 → ℝ) =>
  { toFun := fun (u : ↥(Obelisk.Substrate.traceKer (Obelisk.Substrate.diagLaw 2 ε))) => (↑u : ℝ × (Fin 2 → ℝ)).2,
    map_add' := ⋯, map_smul' := ⋯, invFun := fun (v : Fin 2 → ℝ) => ⟨(0, v), ⋯⟩, left_inv := ⋯, right_inv := ⋯ }
-/
#guard_msgs in
#print Obelisk.Substrate.kerEquiv

/--
info: 'Obelisk.Substrate.aut_fst' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.aut_fst

/--
info: Obelisk.Substrate.aut_fst (ε : Fin 2 → ℝ) {f : (ℝ × (Fin 2 → ℝ)) ≃ₗ[ℝ] ℝ × (Fin 2 → ℝ)}
  (hf : Obelisk.Substrate.IsAut (Obelisk.Substrate.diagLaw 2 ε) f) (y : ℝ × (Fin 2 → ℝ)) :
  ((f : ℝ × (Fin 2 → ℝ) → ℝ × (Fin 2 → ℝ)) y).1 = y.1
-/
#guard_msgs in
#check Obelisk.Substrate.aut_fst

/--
info: 'Obelisk.Substrate.aut_gram' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.aut_gram

/--
info: Obelisk.Substrate.aut_gram (ε : Fin 2 → ℝ) {f : (ℝ × (Fin 2 → ℝ)) ≃ₗ[ℝ] ℝ × (Fin 2 → ℝ)}
  (hf : Obelisk.Substrate.IsAut (Obelisk.Substrate.diagLaw 2 ε) f) (i j : Fin 2) :
  ε 0 * ((f : ℝ × (Fin 2 → ℝ) → ℝ × (Fin 2 → ℝ)) (0, Pi.single i 1)).2 0 *
        ((f : ℝ × (Fin 2 → ℝ) → ℝ × (Fin 2 → ℝ)) (0, Pi.single j 1)).2 0 +
      ε 1 * ((f : ℝ × (Fin 2 → ℝ) → ℝ × (Fin 2 → ℝ)) (0, Pi.single i 1)).2 1 *
        ((f : ℝ × (Fin 2 → ℝ) → ℝ × (Fin 2 → ℝ)) (0, Pi.single j 1)).2 1 =
    if i = j then ε i else 0
-/
#guard_msgs in
#check Obelisk.Substrate.aut_gram

/--
info: 'Obelisk.Substrate.aut_apply_snd' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.aut_apply_snd

/--
info: Obelisk.Substrate.aut_apply_snd (ε : Fin 2 → ℝ) {f : (ℝ × (Fin 2 → ℝ)) ≃ₗ[ℝ] ℝ × (Fin 2 → ℝ)}
  (hf : Obelisk.Substrate.IsAut (Obelisk.Substrate.diagLaw 2 ε) f) (y : ℝ × (Fin 2 → ℝ)) (i : Fin 2) :
  ((f : ℝ × (Fin 2 → ℝ) → ℝ × (Fin 2 → ℝ)) y).2 i =
    y.2 0 * ((f : ℝ × (Fin 2 → ℝ) → ℝ × (Fin 2 → ℝ)) (0, Pi.single 0 1)).2 i +
      y.2 1 * ((f : ℝ × (Fin 2 → ℝ) → ℝ × (Fin 2 → ℝ)) (0, Pi.single 1 1)).2 i
-/
#guard_msgs in
#check Obelisk.Substrate.aut_apply_snd

/--
info: 'Obelisk.Substrate.autOne_coord_det' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.autOne_coord_det

/--
info: Obelisk.Substrate.autOne_coord_det (ε : Fin 2 → ℝ) {f : (ℝ × (Fin 2 → ℝ)) ≃ₗ[ℝ] ℝ × (Fin 2 → ℝ)}
  (hf : Obelisk.Substrate.IsAutOne (Obelisk.Substrate.diagLaw 2 ε) f) :
  ((f : ℝ × (Fin 2 → ℝ) → ℝ × (Fin 2 → ℝ)) (0, Pi.single 0 1)).2 0 *
        ((f : ℝ × (Fin 2 → ℝ) → ℝ × (Fin 2 → ℝ)) (0, Pi.single 1 1)).2 1 -
      ((f : ℝ × (Fin 2 → ℝ) → ℝ × (Fin 2 → ℝ)) (0, Pi.single 1 1)).2 0 *
        ((f : ℝ × (Fin 2 → ℝ) → ℝ × (Fin 2 → ℝ)) (0, Pi.single 0 1)).2 1 =
    1
-/
#guard_msgs in
#check Obelisk.Substrate.autOne_coord_det

/--
info: 'Obelisk.Substrate.autOne_coords' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.autOne_coords

/--
info: Obelisk.Substrate.autOne_coords (ε : Fin 2 → ℝ) (hε : ε 0 ≠ 0) {f : (ℝ × (Fin 2 → ℝ)) ≃ₗ[ℝ] ℝ × (Fin 2 → ℝ)}
  (hf : Obelisk.Substrate.IsAutOne (Obelisk.Substrate.diagLaw 2 ε) f) :
  ((f : ℝ × (Fin 2 → ℝ) → ℝ × (Fin 2 → ℝ)) (0, Pi.single 1 1)).2 1 =
      ((f : ℝ × (Fin 2 → ℝ) → ℝ × (Fin 2 → ℝ)) (0, Pi.single 0 1)).2 0 ∧
    ((f : ℝ × (Fin 2 → ℝ) → ℝ × (Fin 2 → ℝ)) (0, Pi.single 1 1)).2 0 =
      -(ε 1 / ε 0) * ((f : ℝ × (Fin 2 → ℝ) → ℝ × (Fin 2 → ℝ)) (0, Pi.single 0 1)).2 1
-/
#guard_msgs in
#check Obelisk.Substrate.autOne_coords

/--
info: 'Obelisk.Substrate.diagLaw_two_autOne_comm' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.diagLaw_two_autOne_comm

/--
info: Obelisk.Substrate.diagLaw_two_autOne_comm (ε : Fin 2 → ℝ) (hε : ε 0 ≠ 0) {f g : (ℝ × (Fin 2 → ℝ)) ≃ₗ[ℝ] ℝ × (Fin 2 → ℝ)}
  (hf : Obelisk.Substrate.IsAutOne (Obelisk.Substrate.diagLaw 2 ε) f)
  (hg : Obelisk.Substrate.IsAutOne (Obelisk.Substrate.diagLaw 2 ε) g) : f * g = g * f
-/
#guard_msgs in
#check Obelisk.Substrate.diagLaw_two_autOne_comm

/--
info: 'Obelisk.Substrate.negKer_isAutOne_two' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.negKer_isAutOne_two

/--
info: Obelisk.Substrate.negKer_isAutOne_two (ε : Fin 2 → ℝ) :
  Obelisk.Substrate.IsAutOne (Obelisk.Substrate.diagLaw 2 ε) (Obelisk.Substrate.negKer 2)
-/
#guard_msgs in
#check Obelisk.Substrate.negKer_isAutOne_two

/--
info: 'Obelisk.Substrate.hypotheses_hold_together' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.hypotheses_hold_together

/--
info: Obelisk.Substrate.hypotheses_hold_together :
  Obelisk.Substrate.FormallyReal (Obelisk.Substrate.diagLaw 2 fun (x : Fin 2) => 1) ∧
    (∃ (f : (ℝ × (Fin 2 → ℝ)) ≃ₗ[ℝ] ℝ × (Fin 2 → ℝ)),
        Obelisk.Substrate.IsAutOne (Obelisk.Substrate.diagLaw 2 fun (x : Fin 2) => 1) f ∧ f ≠ 1) ∧
      (∀ (f g : (ℝ × (Fin 2 → ℝ)) ≃ₗ[ℝ] ℝ × (Fin 2 → ℝ)),
          Obelisk.Substrate.IsAutOne (Obelisk.Substrate.diagLaw 2 fun (x : Fin 2) => 1) f →
            Obelisk.Substrate.IsAutOne (Obelisk.Substrate.diagLaw 2 fun (x : Fin 2) => 1) g → f * g = g * f) ∧
        Module.finrank ℝ (ℝ × (Fin 2 → ℝ)) = 3
-/
#guard_msgs in
#check Obelisk.Substrate.hypotheses_hold_together

/--
info: 'Obelisk.Substrate.nontrivial_needed' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.nontrivial_needed

/--
info: Obelisk.Substrate.nontrivial_needed :
  Obelisk.Substrate.FormallyReal Obelisk.Substrate.pairLaw ∧
    (∀ (f : (ℝ × ℝ) ≃ₗ[ℝ] ℝ × ℝ), Obelisk.Substrate.IsAutOne Obelisk.Substrate.pairLaw f → f = 1) ∧
      (∀ (f g : (ℝ × ℝ) ≃ₗ[ℝ] ℝ × ℝ),
          Obelisk.Substrate.IsAutOne Obelisk.Substrate.pairLaw f →
            Obelisk.Substrate.IsAutOne Obelisk.Substrate.pairLaw g → f * g = g * f) ∧
        Module.finrank ℝ (ℝ × ℝ) = 2
-/
#guard_msgs in
#check Obelisk.Substrate.nontrivial_needed

/--
info: 'Obelisk.Substrate.abelian_needed' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.abelian_needed

/--
info: Obelisk.Substrate.abelian_needed :
  Obelisk.Substrate.FormallyReal (Obelisk.Substrate.diagLaw 3 fun (x : Fin 3) => 1) ∧
    (∃ (f : (ℝ × (Fin 3 → ℝ)) ≃ₗ[ℝ] ℝ × (Fin 3 → ℝ)),
        Obelisk.Substrate.IsAutOne (Obelisk.Substrate.diagLaw 3 fun (x : Fin 3) => 1) f ∧ f ≠ 1) ∧
      (∃ (f : (ℝ × (Fin 3 → ℝ)) ≃ₗ[ℝ] ℝ × (Fin 3 → ℝ)) (g : (ℝ × (Fin 3 → ℝ)) ≃ₗ[ℝ] ℝ × (Fin 3 → ℝ)),
          Obelisk.Substrate.IsAutOne (Obelisk.Substrate.diagLaw 3 fun (x : Fin 3) => 1) f ∧
            Obelisk.Substrate.IsAutOne (Obelisk.Substrate.diagLaw 3 fun (x : Fin 3) => 1) g ∧ f * g ≠ g * f) ∧
        Module.finrank ℝ (ℝ × (Fin 3 → ℝ)) = 4
-/
#guard_msgs in
#check Obelisk.Substrate.abelian_needed

/--
info: 'Obelisk.Substrate.formallyReal_not_forced' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.formallyReal_not_forced

/--
info: Obelisk.Substrate.formallyReal_not_forced :
  ¬Obelisk.Substrate.FormallyReal (Obelisk.Substrate.diagLaw 2 ![1, -1]) ∧
    (∃ (f : (ℝ × (Fin 2 → ℝ)) ≃ₗ[ℝ] ℝ × (Fin 2 → ℝ)),
        Obelisk.Substrate.IsAutOne (Obelisk.Substrate.diagLaw 2 ![1, -1]) f ∧ f ≠ 1) ∧
      (∀ (f g : (ℝ × (Fin 2 → ℝ)) ≃ₗ[ℝ] ℝ × (Fin 2 → ℝ)),
          Obelisk.Substrate.IsAutOne (Obelisk.Substrate.diagLaw 2 ![1, -1]) f →
            Obelisk.Substrate.IsAutOne (Obelisk.Substrate.diagLaw 2 ![1, -1]) g → f * g = g * f) ∧
        Module.finrank ℝ (ℝ × (Fin 2 → ℝ)) = 3
-/
#guard_msgs in
#check Obelisk.Substrate.formallyReal_not_forced

/-! ## ObeliskV6.Analysis.Substrate.BoundarySymmetry — `ObeliskV6/Analysis/Substrate/BoundarySymmetry.lean` -/

/--
info: def Obelisk.Substrate.gaugeSquare.{u_1} : {V : Type u_1} →
  [inst : NormedAddCommGroup V] → [InnerProductSpace ℝ V] → (V → ℝ) → ℝ × V → ℝ × V :=
fun {V : Type u_1} [NormedAddCommGroup V] [InnerProductSpace ℝ V] (N : V → ℝ) (x : ℝ × V) =>
  (x.1 ^ 2 + N x.2 ^ 2, (2 * x.1) • x.2)
-/
#guard_msgs in
#print Obelisk.Substrate.gaugeSquare

/--
info: def Obelisk.Substrate.innerLaw.{u_1} : {V : Type u_1} →
  [inst : NormedAddCommGroup V] → [inst_1 : InnerProductSpace ℝ V] → ℝ → Obelisk.Substrate.QuadraticLaw (ℝ × V) :=
fun {V : Type u_1} [NormedAddCommGroup V] [InnerProductSpace ℝ V] (c : ℝ) =>
  { mul := fun (x y : ℝ × V) => (x.1 * y.1 + c ^ 2 * inner ℝ x.2 y.2, x.1 • y.2 + y.1 • x.2), e := (1, 0), mul_e := ⋯,
    mul_comm := ⋯, mul_add := ⋯, mul_smul := ⋯, trace := LinearMap.fst ℝ ℝ V, trace_e := ⋯,
    norm := fun (x : ℝ × V) => x.1 ^ 2 - c ^ 2 * inner ℝ x.2 x.2, square := ⋯ }
-/
#guard_msgs in
#print Obelisk.Substrate.innerLaw

/--
info: 'Obelisk.Substrate.gauge_eq_const_mul_norm' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.gauge_eq_const_mul_norm

/--
info: Obelisk.Substrate.gauge_eq_const_mul_norm.{u_1} {V : Type u_1} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  (N : V → ℝ) (hhom : ∀ (t : ℝ) (u : V), 0 ≤ t → N (t • u) = t * N u) (hpos : ∀ (u : V), u ≠ 0 → 0 < N u)
  (G : Set (V →ₗ[ℝ] V)) (hiso : ∀ g ∈ G, ∀ (u : V), ‖(g : V → V) u‖ = ‖u‖)
  (htrans : ∀ (u v : V), N u = 1 → N v = 1 → ∃ g ∈ G, (g : V → V) u = v) : ∃ (c : ℝ), 0 < c ∧ ∀ (u : V), N u = c * ‖u‖
-/
#guard_msgs in
#check Obelisk.Substrate.gauge_eq_const_mul_norm

/--
info: 'Obelisk.Substrate.exists_quadraticLaw_of_transitive_isometries' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.exists_quadraticLaw_of_transitive_isometries

/--
info: Obelisk.Substrate.exists_quadraticLaw_of_transitive_isometries.{u_1} {V : Type u_1} [NormedAddCommGroup V]
  [InnerProductSpace ℝ V] (N : V → ℝ) (hhom : ∀ (t : ℝ) (u : V), 0 ≤ t → N (t • u) = t * N u)
  (hpos : ∀ (u : V), u ≠ 0 → 0 < N u) (G : Set (V →ₗ[ℝ] V)) (hiso : ∀ g ∈ G, ∀ (u : V), ‖(g : V → V) u‖ = ‖u‖)
  (htrans : ∀ (u v : V), N u = 1 → N v = 1 → ∃ g ∈ G, (g : V → V) u = v) :
  ∃ (J : Obelisk.Substrate.QuadraticLaw (ℝ × V)),
    J.e = (1, 0) ∧ ∀ (x : ℝ × V), J.mul x x = Obelisk.Substrate.gaugeSquare N x
-/
#guard_msgs in
#check Obelisk.Substrate.exists_quadraticLaw_of_transitive_isometries

/-! ## ObeliskV6.Analysis.Substrate.PairingSpace — `ObeliskV6/Analysis/Substrate/PairingSpace.lean` -/

/--
info: def Obelisk.Substrate.pairingOp : Obelisk.Substrate.Spin3 → Matrix (Fin 2) (Fin 2) ℝ :=
fun (x : Obelisk.Substrate.Spin3) => !![x.1 + x.2.1, x.2.2; x.2.2, x.1 - x.2.1]
-/
#guard_msgs in
#print Obelisk.Substrate.pairingOp

/--
info: 'Obelisk.Substrate.pairingOp_transpose' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.pairingOp_transpose

/--
info: Obelisk.Substrate.pairingOp_transpose (x : Obelisk.Substrate.Spin3) :
  (Obelisk.Substrate.pairingOp x).transpose = Obelisk.Substrate.pairingOp x
-/
#guard_msgs in
#check Obelisk.Substrate.pairingOp_transpose

/--
info: 'Obelisk.Substrate.pairingOp_surjective' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.pairingOp_surjective

/--
info: Obelisk.Substrate.pairingOp_surjective (M : Matrix (Fin 2) (Fin 2) ℝ) (hM : M.transpose = M) :
  ∃ (x : Obelisk.Substrate.Spin3), Obelisk.Substrate.pairingOp x = M
-/
#guard_msgs in
#check Obelisk.Substrate.pairingOp_surjective

/--
info: 'Obelisk.Substrate.pairingOp_injective' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.pairingOp_injective

/--
info: Obelisk.Substrate.pairingOp_injective : Function.Injective Obelisk.Substrate.pairingOp
-/
#guard_msgs in
#check Obelisk.Substrate.pairingOp_injective

/--
info: 'Obelisk.Substrate.pairingOp_mul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.pairingOp_mul

/--
info: Obelisk.Substrate.pairingOp_mul (x y : Obelisk.Substrate.Spin3) :
  Obelisk.Substrate.pairingOp (Obelisk.Substrate.spin3Law.mul x y) =
    (1 / 2) •
      (Obelisk.Substrate.pairingOp x * Obelisk.Substrate.pairingOp y +
        Obelisk.Substrate.pairingOp y * Obelisk.Substrate.pairingOp x)
-/
#guard_msgs in
#check Obelisk.Substrate.pairingOp_mul

/--
info: 'Obelisk.Substrate.pairingOp_unit' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.pairingOp_unit

/--
info: Obelisk.Substrate.pairingOp_unit : Obelisk.Substrate.pairingOp Obelisk.Substrate.spin3Law.e = 1
-/
#guard_msgs in
#check Obelisk.Substrate.pairingOp_unit

/--
info: 'Obelisk.Substrate.pairingOp_trace' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.pairingOp_trace

/--
info: Obelisk.Substrate.pairingOp_trace (x : Obelisk.Substrate.Spin3) :
  (Obelisk.Substrate.spin3Law.trace : Obelisk.Substrate.Spin3 → ℝ) x = (Obelisk.Substrate.pairingOp x).trace / 2
-/
#guard_msgs in
#check Obelisk.Substrate.pairingOp_trace

/--
info: 'Obelisk.Substrate.pairingOp_det' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.pairingOp_det

/--
info: Obelisk.Substrate.pairingOp_det (x : Obelisk.Substrate.Spin3) :
  Obelisk.Substrate.spin3Law.norm x = (Obelisk.Substrate.pairingOp x).det
-/
#guard_msgs in
#check Obelisk.Substrate.pairingOp_det

/--
info: def Obelisk.Substrate.chanOne : Obelisk.Substrate.Spin3 :=
(1 / 2, 1 / 2, 0)
-/
#guard_msgs in
#print Obelisk.Substrate.chanOne

/--
info: def Obelisk.Substrate.chanPsi : Obelisk.Substrate.Spin3 :=
(1 / 2, -1 / 2, 0)
-/
#guard_msgs in
#print Obelisk.Substrate.chanPsi

/--
info: 'Obelisk.Substrate.pairingOp_chanOne' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.pairingOp_chanOne

/--
info: Obelisk.Substrate.pairingOp_chanOne : Obelisk.Substrate.pairingOp Obelisk.Substrate.chanOne = !![1, 0; 0, 0]
-/
#guard_msgs in
#check Obelisk.Substrate.pairingOp_chanOne

/--
info: 'Obelisk.Substrate.pairingOp_chanPsi' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.pairingOp_chanPsi

/--
info: Obelisk.Substrate.pairingOp_chanPsi : Obelisk.Substrate.pairingOp Obelisk.Substrate.chanPsi = !![0, 0; 0, 1]
-/
#guard_msgs in
#check Obelisk.Substrate.pairingOp_chanPsi

/--
info: 'Obelisk.Substrate.channels_frame' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.channels_frame

/--
info: Obelisk.Substrate.channels_frame :
  Obelisk.Substrate.spin3Law.mul Obelisk.Substrate.chanOne Obelisk.Substrate.chanOne = Obelisk.Substrate.chanOne ∧
    Obelisk.Substrate.spin3Law.mul Obelisk.Substrate.chanPsi Obelisk.Substrate.chanPsi = Obelisk.Substrate.chanPsi ∧
      Obelisk.Substrate.spin3Law.mul Obelisk.Substrate.chanOne Obelisk.Substrate.chanPsi = 0 ∧
        Obelisk.Substrate.chanOne + Obelisk.Substrate.chanPsi = Obelisk.Substrate.spin3Law.e ∧
          Obelisk.Substrate.spin3Law.norm Obelisk.Substrate.chanOne = 0 ∧
            Obelisk.Substrate.spin3Law.norm Obelisk.Substrate.chanPsi = 0
-/
#guard_msgs in
#check Obelisk.Substrate.channels_frame

/--
info: def Obelisk.Substrate.rootHalf : ℝ :=
√(1 / 2)
-/
#guard_msgs in
#print Obelisk.Substrate.rootHalf

/--
info: 'Obelisk.Substrate.rootHalf_mul_self' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.rootHalf_mul_self

/--
info: Obelisk.Substrate.rootHalf_mul_self : Obelisk.Substrate.rootHalf * Obelisk.Substrate.rootHalf = 1 / 2
-/
#guard_msgs in
#check Obelisk.Substrate.rootHalf_mul_self

/--
info: def Obelisk.Substrate.recoupling : Matrix (Fin 2) (Fin 2) ℝ :=
!![Obelisk.Substrate.rootHalf, Obelisk.Substrate.rootHalf; Obelisk.Substrate.rootHalf, -Obelisk.Substrate.rootHalf]
-/
#guard_msgs in
#print Obelisk.Substrate.recoupling

/--
info: 'Obelisk.Substrate.recoupling_mul_self' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.recoupling_mul_self

/--
info: Obelisk.Substrate.recoupling_mul_self : Obelisk.Substrate.recoupling * Obelisk.Substrate.recoupling = 1
-/
#guard_msgs in
#check Obelisk.Substrate.recoupling_mul_self

/--
info: def Obelisk.Substrate.repair : Obelisk.Substrate.Spin3 ≃ₗ[ℝ] Obelisk.Substrate.Spin3 :=
(LinearEquiv.refl ℝ ℝ).prodCongr (LinearEquiv.prodComm ℝ ℝ ℝ)
-/
#guard_msgs in
#print Obelisk.Substrate.repair

/--
info: 'Obelisk.Substrate.repair_apply' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.repair_apply

/--
info: Obelisk.Substrate.repair_apply (x : Obelisk.Substrate.Spin3) :
  (Obelisk.Substrate.repair : Obelisk.Substrate.Spin3 → Obelisk.Substrate.Spin3) x = (x.1, x.2.2, x.2.1)
-/
#guard_msgs in
#check Obelisk.Substrate.repair_apply

/--
info: 'Obelisk.Substrate.pairingOp_repair' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.pairingOp_repair

/--
info: Obelisk.Substrate.pairingOp_repair (x : Obelisk.Substrate.Spin3) :
  Obelisk.Substrate.pairingOp ((Obelisk.Substrate.repair : Obelisk.Substrate.Spin3 → Obelisk.Substrate.Spin3) x) =
    Obelisk.Substrate.recoupling * Obelisk.Substrate.pairingOp x * Obelisk.Substrate.recoupling
-/
#guard_msgs in
#check Obelisk.Substrate.pairingOp_repair

/--
info: 'Obelisk.Substrate.repair_isAut' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.repair_isAut

/--
info: Obelisk.Substrate.repair_isAut : Obelisk.Substrate.IsAut Obelisk.Substrate.spin3Law Obelisk.Substrate.repair
-/
#guard_msgs in
#check Obelisk.Substrate.repair_isAut

/--
info: 'Obelisk.Substrate.repair_channels' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.repair_channels

/--
info: Obelisk.Substrate.repair_channels :
  (Obelisk.Substrate.repair : Obelisk.Substrate.Spin3 → Obelisk.Substrate.Spin3) Obelisk.Substrate.chanOne =
      (1 / 2, 0, 1 / 2) ∧
    (Obelisk.Substrate.repair : Obelisk.Substrate.Spin3 → Obelisk.Substrate.Spin3) Obelisk.Substrate.chanPsi =
      (1 / 2, 0, -1 / 2)
-/
#guard_msgs in
#check Obelisk.Substrate.repair_channels

/--
info: def Obelisk.Substrate.isingElt : ObeliskV6.Fusion.Ising.L → Obelisk.Substrate.Spin3 :=
fun (x : ObeliskV6.Fusion.Ising.L) =>
  match x with
  | ObeliskV6.Fusion.Ising.L.one => (1, 0, 0)
  | ObeliskV6.Fusion.Ising.L.eta => (0, 1, 0)
  | ObeliskV6.Fusion.Ising.L.N => (Obelisk.Substrate.rootHalf, Obelisk.Substrate.rootHalf, 0)
-/
#guard_msgs in
#print Obelisk.Substrate.isingElt

/--
info: 'Obelisk.Substrate.ising_fusion_in_law' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.ising_fusion_in_law

/--
info: Obelisk.Substrate.ising_fusion_in_law (x y : ObeliskV6.Fusion.Ising.L) :
  Obelisk.Substrate.spin3Law.mul (Obelisk.Substrate.isingElt x) (Obelisk.Substrate.isingElt y) =
    (↑(ObeliskV6.Fusion.Ising.fus x y ObeliskV6.Fusion.Ising.L.one) : ℝ) •
          Obelisk.Substrate.isingElt ObeliskV6.Fusion.Ising.L.one +
        (↑(ObeliskV6.Fusion.Ising.fus x y ObeliskV6.Fusion.Ising.L.eta) : ℝ) •
          Obelisk.Substrate.isingElt ObeliskV6.Fusion.Ising.L.eta +
      (↑(ObeliskV6.Fusion.Ising.fus x y ObeliskV6.Fusion.Ising.L.N) : ℝ) •
        Obelisk.Substrate.isingElt ObeliskV6.Fusion.Ising.L.N
-/
#guard_msgs in
#check Obelisk.Substrate.ising_fusion_in_law

/--
info: 'Obelisk.Substrate.isingElt_norm' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.isingElt_norm

/--
info: Obelisk.Substrate.isingElt_norm :
  Obelisk.Substrate.spin3Law.norm (Obelisk.Substrate.isingElt ObeliskV6.Fusion.Ising.L.N) = 0 ∧
    Obelisk.Substrate.spin3Law.norm (Obelisk.Substrate.isingElt ObeliskV6.Fusion.Ising.L.one) = 1 ∧
      Obelisk.Substrate.spin3Law.norm (Obelisk.Substrate.isingElt ObeliskV6.Fusion.Ising.L.eta) = -1
-/
#guard_msgs in
#check Obelisk.Substrate.isingElt_norm

/--
info: 'Obelisk.Substrate.isingElt_N' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.isingElt_N

/--
info: Obelisk.Substrate.isingElt_N :
  Obelisk.Substrate.isingElt ObeliskV6.Fusion.Ising.L.N = (2 * Obelisk.Substrate.rootHalf) • Obelisk.Substrate.chanOne
-/
#guard_msgs in
#check Obelisk.Substrate.isingElt_N

/--
info: 'Obelisk.Substrate.pairingSpace_card' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.pairingSpace_card

/--
info: Obelisk.Substrate.pairingSpace_card : Fintype.card (Fin 2) = Obelisk.Sandwich.ising.pairingDim 1
-/
#guard_msgs in
#check Obelisk.Substrate.pairingSpace_card

/-! ## ObeliskV6.Analysis.Substrate.PairingMirrors — `ObeliskV6/Analysis/Substrate/PairingMirrors.lean` -/

/--
info: def Obelisk.Substrate.recouplingOf : ℝ → ℝ → Matrix (Fin 2) (Fin 2) ℝ :=
fun (d s : ℝ) => !![1 / d, s / d; s / d, -(1 / d)]
-/
#guard_msgs in
#print Obelisk.Substrate.recouplingOf

/--
info: def Obelisk.Substrate.axisOp : ℝ → ℝ → Matrix (Fin 2) (Fin 2) ℝ :=
fun (u v : ℝ) => !![u, v; v, -u]
-/
#guard_msgs in
#print Obelisk.Substrate.axisOp

/--
info: 'Obelisk.Substrate.recouplingOf_mul_self' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.recouplingOf_mul_self

/--
info: Obelisk.Substrate.recouplingOf_mul_self (d s : ℝ) (hd : d ≠ 0) (hs : s ^ 2 = d ^ 2 - 1) :
  Obelisk.Substrate.recouplingOf d s * Obelisk.Substrate.recouplingOf d s = 1
-/
#guard_msgs in
#check Obelisk.Substrate.recouplingOf_mul_self

/--
info: 'Obelisk.Substrate.recouplingOf_conj' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.recouplingOf_conj

/--
info: Obelisk.Substrate.recouplingOf_conj (d s : ℝ) (hd : d ≠ 0) (hs : s ^ 2 = d ^ 2 - 1) :
  Obelisk.Substrate.recouplingOf d s * Obelisk.Substrate.axisOp 1 0 * Obelisk.Substrate.recouplingOf d s =
    Obelisk.Substrate.axisOp (2 / d ^ 2 - 1) (2 * s / d ^ 2)
-/
#guard_msgs in
#check Obelisk.Substrate.recouplingOf_conj

/--
info: def Obelisk.Substrate.mirrorOne : Obelisk.Substrate.Spin3 → Obelisk.Substrate.Spin3 :=
fun (x : Obelisk.Substrate.Spin3) => (x.1, x.2.1, -x.2.2)
-/
#guard_msgs in
#print Obelisk.Substrate.mirrorOne

/--
info: def Obelisk.Substrate.mirrorAxis : ℝ → ℝ → Obelisk.Substrate.Spin3 → Obelisk.Substrate.Spin3 :=
fun (u v : ℝ) (x : Obelisk.Substrate.Spin3) =>
  (x.1, (2 * u ^ 2 - 1) * x.2.1 + 2 * u * v * x.2.2, 2 * u * v * x.2.1 + (1 - 2 * u ^ 2) * x.2.2)
-/
#guard_msgs in
#print Obelisk.Substrate.mirrorAxis

/--
info: 'Obelisk.Substrate.pairingOp_mirrorOne' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.pairingOp_mirrorOne

/--
info: Obelisk.Substrate.pairingOp_mirrorOne (x : Obelisk.Substrate.Spin3) :
  Obelisk.Substrate.pairingOp (Obelisk.Substrate.mirrorOne x) =
    Obelisk.Substrate.axisOp 1 0 * Obelisk.Substrate.pairingOp x * Obelisk.Substrate.axisOp 1 0
-/
#guard_msgs in
#check Obelisk.Substrate.pairingOp_mirrorOne

/--
info: 'Obelisk.Substrate.pairingOp_mirrorAxis' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.pairingOp_mirrorAxis

/--
info: Obelisk.Substrate.pairingOp_mirrorAxis (u v : ℝ) (h : u ^ 2 + v ^ 2 = 1) (x : Obelisk.Substrate.Spin3) :
  Obelisk.Substrate.pairingOp (Obelisk.Substrate.mirrorAxis u v x) =
    Obelisk.Substrate.axisOp u v * Obelisk.Substrate.pairingOp x * Obelisk.Substrate.axisOp u v
-/
#guard_msgs in
#check Obelisk.Substrate.pairingOp_mirrorAxis

/--
info: def Obelisk.Substrate.pairRotation : ℝ → ℝ → Obelisk.Substrate.Spin3 → Obelisk.Substrate.Spin3 :=
fun (u v : ℝ) (x : Obelisk.Substrate.Spin3) => Obelisk.Substrate.mirrorAxis u v (Obelisk.Substrate.mirrorOne x)
-/
#guard_msgs in
#print Obelisk.Substrate.pairRotation

/--
info: 'Obelisk.Substrate.pairRotation_apply' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.pairRotation_apply

/--
info: Obelisk.Substrate.pairRotation_apply (u v : ℝ) (x : Obelisk.Substrate.Spin3) :
  Obelisk.Substrate.pairRotation u v x =
    (x.1, (2 * u ^ 2 - 1) * x.2.1 - 2 * u * v * x.2.2, 2 * u * v * x.2.1 + (2 * u ^ 2 - 1) * x.2.2)
-/
#guard_msgs in
#check Obelisk.Substrate.pairRotation_apply

/--
info: 'Obelisk.Substrate.pairRotation_ising' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.pairRotation_ising

/--
info: Obelisk.Substrate.pairRotation_ising (x : Obelisk.Substrate.Spin3) :
  Obelisk.Substrate.pairRotation 0 1 x = (x.1, -x.2.1, -x.2.2)
-/
#guard_msgs in
#check Obelisk.Substrate.pairRotation_ising

/--
info: 'Obelisk.Substrate.pairRotation_ising_sq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.pairRotation_ising_sq

/--
info: Obelisk.Substrate.pairRotation_ising_sq (x : Obelisk.Substrate.Spin3) :
  Obelisk.Substrate.pairRotation 0 1 (Obelisk.Substrate.pairRotation 0 1 x) = x
-/
#guard_msgs in
#check Obelisk.Substrate.pairRotation_ising_sq

/--
info: 'Obelisk.Substrate.mirror_trace_identity' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.mirror_trace_identity

/--
info: Obelisk.Substrate.mirror_trace_identity (t : ℝ) (ht : 2 + t ≠ 0) :
  2 * (2 * (2 / (2 + t) - 1) ^ 2 - 1) = 2 - 16 * (1 + t) / (2 + t) ^ 2
-/
#guard_msgs in
#check Obelisk.Substrate.mirror_trace_identity

/--
info: 'Obelisk.Substrate.two_lt_of_lt_neg_one' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.two_lt_of_lt_neg_one

/--
info: Obelisk.Substrate.two_lt_of_lt_neg_one (t : ℝ) (h1 : -2 < t) (h2 : t < -1) : 2 < 2 - 16 * (1 + t) / (2 + t) ^ 2
-/
#guard_msgs in
#check Obelisk.Substrate.two_lt_of_lt_neg_one

/--
info: 'Obelisk.Substrate.exists_coprime_between' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.exists_coprime_between

/--
info: Obelisk.Substrate.exists_coprime_between (n : ℕ) (hn : 5 ≤ n) (h6 : n ≠ 6) (h10 : n ≠ 10) :
  ∃ (j : ℕ), j.Coprime n ∧ n < 3 * j ∧ 2 * j < n
-/
#guard_msgs in
#check Obelisk.Substrate.exists_coprime_between

/-! ## ObeliskV6.Analysis.Substrate.PairingOrder — `ObeliskV6/Analysis/Substrate/PairingOrder.lean` -/

/--
info: 'Obelisk.Substrate.cos_rational_angle_ne' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.cos_rational_angle_ne

/--
info: Obelisk.Substrate.cos_rational_angle_ne (n : ℕ) (hn : 5 ≤ n) (h6 : n ≠ 6) (h10 : n ≠ 10) (a b : ℕ) (hb : 0 < b) :
  Real.cos (Real.pi * (↑a : ℝ) / (↑b : ℝ)) * (1 + Real.cos (2 * Real.pi / (↑n : ℝ))) +
      Real.cos (2 * Real.pi / (↑n : ℝ)) ≠
    0
-/
#guard_msgs in
#check Obelisk.Substrate.cos_rational_angle_ne

/-! ## ObeliskV6.Analysis.Substrate.PairingHalfTurn — `ObeliskV6/Analysis/Substrate/PairingHalfTurn.lean` -/

/--
info: 'Obelisk.Substrate.pairRotation_ising_eq_conj' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.pairRotation_ising_eq_conj

/--
info: Obelisk.Substrate.pairRotation_ising_eq_conj (x : Obelisk.Substrate.Spin3) :
  Obelisk.Substrate.pairRotation 0 1 x =
    (2 * (Obelisk.Substrate.spin3Law.trace : Obelisk.Substrate.Spin3 → ℝ) x) • Obelisk.Substrate.spin3Law.e - x
-/
#guard_msgs in
#check Obelisk.Substrate.pairRotation_ising_eq_conj

/--
info: 'Obelisk.Substrate.mul_pairRotation_ising' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.mul_pairRotation_ising

/--
info: Obelisk.Substrate.mul_pairRotation_ising (x : Obelisk.Substrate.Spin3) :
  Obelisk.Substrate.spin3Law.mul x (Obelisk.Substrate.pairRotation 0 1 x) =
    Obelisk.Substrate.spin3Law.norm x • Obelisk.Substrate.spin3Law.e
-/
#guard_msgs in
#check Obelisk.Substrate.mul_pairRotation_ising

/--
info: 'Obelisk.Substrate.pairRotation_ising_chanOne' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.pairRotation_ising_chanOne

/--
info: Obelisk.Substrate.pairRotation_ising_chanOne :
  Obelisk.Substrate.pairRotation 0 1 Obelisk.Substrate.chanOne = Obelisk.Substrate.chanPsi
-/
#guard_msgs in
#check Obelisk.Substrate.pairRotation_ising_chanOne

/--
info: 'Obelisk.Substrate.pairRotation_ising_chanPsi' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.pairRotation_ising_chanPsi

/--
info: Obelisk.Substrate.pairRotation_ising_chanPsi :
  Obelisk.Substrate.pairRotation 0 1 Obelisk.Substrate.chanPsi = Obelisk.Substrate.chanOne
-/
#guard_msgs in
#check Obelisk.Substrate.pairRotation_ising_chanPsi

/--
info: 'Obelisk.Substrate.pairRotation_ising_one' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.pairRotation_ising_one

/--
info: Obelisk.Substrate.pairRotation_ising_one :
  Obelisk.Substrate.pairRotation 0 1 (Obelisk.Substrate.isingElt ObeliskV6.Fusion.Ising.L.one) =
    Obelisk.Substrate.isingElt ObeliskV6.Fusion.Ising.L.one
-/
#guard_msgs in
#check Obelisk.Substrate.pairRotation_ising_one

/--
info: 'Obelisk.Substrate.pairRotation_ising_eta' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.pairRotation_ising_eta

/--
info: Obelisk.Substrate.pairRotation_ising_eta :
  Obelisk.Substrate.pairRotation 0 1 (Obelisk.Substrate.isingElt ObeliskV6.Fusion.Ising.L.eta) =
    -Obelisk.Substrate.isingElt ObeliskV6.Fusion.Ising.L.eta
-/
#guard_msgs in
#check Obelisk.Substrate.pairRotation_ising_eta

/--
info: 'Obelisk.Substrate.pairRotation_ising_fixed_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.pairRotation_ising_fixed_iff

/--
info: Obelisk.Substrate.pairRotation_ising_fixed_iff (x : Obelisk.Substrate.Spin3) :
  Obelisk.Substrate.pairRotation 0 1 x = x ↔ x.2.1 = 0 ∧ x.2.2 = 0
-/
#guard_msgs in
#check Obelisk.Substrate.pairRotation_ising_fixed_iff

/--
info: 'Obelisk.Substrate.pairRotation_ising_meridian' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.pairRotation_ising_meridian

/--
info: Obelisk.Substrate.pairRotation_ising_meridian {Θ : Type}
  (μ : Obelisk.Substrate.MeridianDirections Obelisk.Substrate.spin3Law Θ) (θ : Θ) (x y : ℝ) :
  Obelisk.Substrate.pairRotation 0 1 (x • Obelisk.Substrate.spin3Law.e + y • μ.dir θ) =
    x • Obelisk.Substrate.spin3Law.e + -y • μ.dir θ
-/
#guard_msgs in
#check Obelisk.Substrate.pairRotation_ising_meridian

/--
info: 'Obelisk.Substrate.pairRotation_ising_relabel' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.pairRotation_ising_relabel

/--
info: Obelisk.Substrate.pairRotation_ising_relabel {Θ : Type}
  (μ : Obelisk.Substrate.MeridianDirections Obelisk.Substrate.spin3Law Θ) (g : Θ → Θ)
  (hg : ∀ (θ : Θ), μ.dir (g θ) = -μ.dir θ) (p : Obelisk.Pt ℝ Θ) :
  Obelisk.Substrate.pairRotation 0 1 (Obelisk.Substrate.meridianField Obelisk.Substrate.spin3Law μ p) =
    Obelisk.Substrate.meridianField Obelisk.Substrate.spin3Law μ (Obelisk.relabel g p)
-/
#guard_msgs in
#check Obelisk.Substrate.pairRotation_ising_relabel

/--
info: 'Obelisk.Substrate.pairRotation_ising_circle' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.pairRotation_ising_circle

/--
info: Obelisk.Substrate.pairRotation_ising_circle (p : Obelisk.Pt ℝ ℝ) :
  Obelisk.Substrate.pairRotation 0 1
      (Obelisk.Substrate.meridianField Obelisk.Substrate.spin3Law Obelisk.Substrate.spin3CircleDir p) =
    Obelisk.Substrate.meridianField Obelisk.Substrate.spin3Law Obelisk.Substrate.spin3CircleDir
      (Obelisk.relabel (fun (θ : ℝ) => θ + Real.pi) p)
-/
#guard_msgs in
#check Obelisk.Substrate.pairRotation_ising_circle

/--
info: 'Obelisk.Substrate.pairRotation_ising_fixed_meridianField' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.pairRotation_ising_fixed_meridianField

/--
info: Obelisk.Substrate.pairRotation_ising_fixed_meridianField {Θ : Type}
  (μ : Obelisk.Substrate.MeridianDirections Obelisk.Substrate.spin3Law Θ) (p : Obelisk.Pt ℝ Θ) :
  Obelisk.Substrate.pairRotation 0 1 (Obelisk.Substrate.meridianField Obelisk.Substrate.spin3Law μ p) =
      Obelisk.Substrate.meridianField Obelisk.Substrate.spin3Law μ p ↔
    p.r = 0
-/
#guard_msgs in
#check Obelisk.Substrate.pairRotation_ising_fixed_meridianField

/-! ## ObeliskV6.Analysis.Substrate.RevolutionVolumes — `ObeliskV6/Analysis/Substrate/RevolutionVolumes.lean` -/

/--
info: @[reducible] def Obelisk.Substrate.Revolution.Point : Type :=
EuclideanSpace ℝ (Fin 2) × ℝ
-/
#guard_msgs in
#print Obelisk.Substrate.Revolution.Point

/--
info: def Obelisk.Substrate.Revolution.cone : Set Obelisk.Substrate.Revolution.Point :=
{p : Obelisk.Substrate.Revolution.Point | 0 ≤ p.2 ∧ p.2 ≤ 1 ∧ ‖p.1‖ ≤ 1 - p.2}
-/
#guard_msgs in
#print Obelisk.Substrate.Revolution.cone

/--
info: def Obelisk.Substrate.Revolution.cylinder : Set Obelisk.Substrate.Revolution.Point :=
{p : Obelisk.Substrate.Revolution.Point | 0 ≤ p.2 ∧ p.2 ≤ 1 ∧ ‖p.1‖ ≤ 1}
-/
#guard_msgs in
#print Obelisk.Substrate.Revolution.cylinder

/--
info: 'Obelisk.Substrate.Revolution.cone_isClosed' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.Revolution.cone_isClosed

/--
info: Obelisk.Substrate.Revolution.cone_isClosed : IsClosed Obelisk.Substrate.Revolution.cone
-/
#guard_msgs in
#check Obelisk.Substrate.Revolution.cone_isClosed

/--
info: 'Obelisk.Substrate.Revolution.cylinder_isClosed' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.Revolution.cylinder_isClosed

/--
info: Obelisk.Substrate.Revolution.cylinder_isClosed : IsClosed Obelisk.Substrate.Revolution.cylinder
-/
#guard_msgs in
#check Obelisk.Substrate.Revolution.cylinder_isClosed

/--
info: 'Obelisk.Substrate.Revolution.volume_slices' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.Revolution.volume_slices

/--
info: Obelisk.Substrate.Revolution.volume_slices (r : ℝ → ℝ) (hr : Continuous r) (hr0 : ∀ z ∈ Set.Icc 0 1, 0 ≤ r z) :
  (MeasureTheory.volume : Set Obelisk.Substrate.Revolution.Point → ENNReal)
      {p : Obelisk.Substrate.Revolution.Point | 0 ≤ p.2 ∧ p.2 ≤ 1 ∧ ‖p.1‖ ≤ r p.2} =
    ENNReal.ofReal (∫ (z : ℝ) in 0..1, r z ^ 2 * Real.pi)
-/
#guard_msgs in
#check Obelisk.Substrate.Revolution.volume_slices

/--
info: 'Obelisk.Substrate.Revolution.volume_cone' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.Revolution.volume_cone

/--
info: Obelisk.Substrate.Revolution.volume_cone :
  (MeasureTheory.volume : Set Obelisk.Substrate.Revolution.Point → ENNReal) Obelisk.Substrate.Revolution.cone =
    ENNReal.ofReal (Real.pi / 3)
-/
#guard_msgs in
#check Obelisk.Substrate.Revolution.volume_cone

/--
info: 'Obelisk.Substrate.Revolution.volume_cylinder' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.Revolution.volume_cylinder

/--
info: Obelisk.Substrate.Revolution.volume_cylinder :
  (MeasureTheory.volume : Set Obelisk.Substrate.Revolution.Point → ENNReal) Obelisk.Substrate.Revolution.cylinder =
    ENNReal.ofReal Real.pi
-/
#guard_msgs in
#check Obelisk.Substrate.Revolution.volume_cylinder
/-! ## ObeliskV6.Analysis.Substrate.PairingInfinite — `ObeliskV6/Analysis/Substrate/PairingInfinite.lean` -/

/--
info: 'Obelisk.Substrate.cos_rational_angle_ne_six' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.cos_rational_angle_ne_six

/--
info: Obelisk.Substrate.cos_rational_angle_ne_six (a b : ℕ) :
  Real.cos (Real.pi * (↑a : ℝ) / (↑b : ℝ)) * (1 + Real.cos (2 * Real.pi / (↑6 : ℝ))) +
      Real.cos (2 * Real.pi / (↑6 : ℝ)) ≠
    0
-/
#guard_msgs in
#check Obelisk.Substrate.cos_rational_angle_ne_six

/--
info: 'Obelisk.Substrate.cos_rational_angle_ne_ten' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.cos_rational_angle_ne_ten

/--
info: Obelisk.Substrate.cos_rational_angle_ne_ten (a b : ℕ) :
  Real.cos (Real.pi * (↑a : ℝ) / (↑b : ℝ)) * (1 + Real.cos (2 * Real.pi / (↑10 : ℝ))) +
      Real.cos (2 * Real.pi / (↑10 : ℝ)) ≠
    0
-/
#guard_msgs in
#check Obelisk.Substrate.cos_rational_angle_ne_ten

/--
info: 'Obelisk.Substrate.cos_rational_angle_ne_all' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.cos_rational_angle_ne_all

/--
info: Obelisk.Substrate.cos_rational_angle_ne_all (n : ℕ) (hn : 5 ≤ n) (a b : ℕ) (hb : 0 < b) :
  Real.cos (Real.pi * (↑a : ℝ) / (↑b : ℝ)) * (1 + Real.cos (2 * Real.pi / (↑n : ℝ))) +
      Real.cos (2 * Real.pi / (↑n : ℝ)) ≠
    0
-/
#guard_msgs in
#check Obelisk.Substrate.cos_rational_angle_ne_all

/--
info: def Obelisk.Substrate.spinRot : ℝ → Obelisk.Substrate.Spin3 → Obelisk.Substrate.Spin3 :=
fun (φ : ℝ) (x : Obelisk.Substrate.Spin3) =>
  (x.1, Real.cos φ * x.2.1 - Real.sin φ * x.2.2, Real.sin φ * x.2.1 + Real.cos φ * x.2.2)
-/
#guard_msgs in
#print Obelisk.Substrate.spinRot

/--
info: 'Obelisk.Substrate.spinRot_add' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.spinRot_add

/--
info: Obelisk.Substrate.spinRot_add (φ ψ : ℝ) (x : Obelisk.Substrate.Spin3) :
  Obelisk.Substrate.spinRot φ (Obelisk.Substrate.spinRot ψ x) = Obelisk.Substrate.spinRot (φ + ψ) x
-/
#guard_msgs in
#check Obelisk.Substrate.spinRot_add

/--
info: 'Obelisk.Substrate.spinRot_iterate' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.spinRot_iterate

/--
info: Obelisk.Substrate.spinRot_iterate (φ : ℝ) (k : ℕ) (x : Obelisk.Substrate.Spin3) :
  (Obelisk.Substrate.spinRot φ)^[k] x = Obelisk.Substrate.spinRot ((↑k : ℝ) * φ) x
-/
#guard_msgs in
#check Obelisk.Substrate.spinRot_iterate

/--
info: 'Obelisk.Substrate.pairRotation_eq_spinRot' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.pairRotation_eq_spinRot

/--
info: Obelisk.Substrate.pairRotation_eq_spinRot (θ : ℝ) :
  Obelisk.Substrate.pairRotation (Real.cos θ) (Real.sin θ) = Obelisk.Substrate.spinRot (2 * θ)
-/
#guard_msgs in
#check Obelisk.Substrate.pairRotation_eq_spinRot

/--
info: 'Obelisk.Substrate.cos_rational_of_pairRotation_iterate' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.cos_rational_of_pairRotation_iterate

/--
info: Obelisk.Substrate.cos_rational_of_pairRotation_iterate (u v : ℝ) (h : u ^ 2 + v ^ 2 = 1) (k : ℕ) (hk : 0 < k)
  (hid : (Obelisk.Substrate.pairRotation u v)^[k] = id) : ∃ (a : ℕ), Real.cos (Real.pi * (↑a : ℝ) / (↑k : ℝ)) = u
-/
#guard_msgs in
#check Obelisk.Substrate.cos_rational_of_pairRotation_iterate

/--
info: 'Obelisk.Substrate.mirror_axis_unit' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.mirror_axis_unit

/--
info: Obelisk.Substrate.mirror_axis_unit (d s : ℝ) (hd : d ≠ 0) (hs : s ^ 2 = d ^ 2 - 1) :
  (2 / d ^ 2 - 1) ^ 2 + (2 * s / d ^ 2) ^ 2 = 1
-/
#guard_msgs in
#check Obelisk.Substrate.mirror_axis_unit

/--
info: 'Obelisk.Substrate.pairRotation_iterate_ne_id' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.pairRotation_iterate_ne_id

/--
info: Obelisk.Substrate.pairRotation_iterate_ne_id (n : ℕ) (hn : 5 ≤ n) (d s : ℝ)
  (hd : d ^ 2 = 2 + 2 * Real.cos (2 * Real.pi / (↑n : ℝ))) (hs : s ^ 2 = d ^ 2 - 1) (k : ℕ) (hk : 0 < k) :
  (Obelisk.Substrate.pairRotation (2 / d ^ 2 - 1) (2 * s / d ^ 2))^[k] ≠ id
-/
#guard_msgs in
#check Obelisk.Substrate.pairRotation_iterate_ne_id

/--
info: 'Obelisk.Substrate.mirrorOne_mirrorOne' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.mirrorOne_mirrorOne

/--
info: Obelisk.Substrate.mirrorOne_mirrorOne (x : Obelisk.Substrate.Spin3) :
  Obelisk.Substrate.mirrorOne (Obelisk.Substrate.mirrorOne x) = x
-/
#guard_msgs in
#check Obelisk.Substrate.mirrorOne_mirrorOne

/--
info: 'Obelisk.Substrate.mirrorAxis_mirrorAxis' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.mirrorAxis_mirrorAxis

/--
info: Obelisk.Substrate.mirrorAxis_mirrorAxis (u v : ℝ) (h : u ^ 2 + v ^ 2 = 1) (x : Obelisk.Substrate.Spin3) :
  Obelisk.Substrate.mirrorAxis u v (Obelisk.Substrate.mirrorAxis u v x) = x
-/
#guard_msgs in
#check Obelisk.Substrate.mirrorAxis_mirrorAxis

/--
info: def Obelisk.Substrate.mirrorOneEquiv : Obelisk.Substrate.Spin3 ≃ₗ[ℝ] Obelisk.Substrate.Spin3 :=
{ toFun := Obelisk.Substrate.mirrorOne, map_add' := Obelisk.Substrate.mirrorOneEquiv._proof_1,
  map_smul' := Obelisk.Substrate.mirrorOneEquiv._proof_2, invFun := Obelisk.Substrate.mirrorOne,
  left_inv := Obelisk.Substrate.mirrorOne_mirrorOne, right_inv := Obelisk.Substrate.mirrorOne_mirrorOne }
-/
#guard_msgs in
#print Obelisk.Substrate.mirrorOneEquiv

/--
info: def Obelisk.Substrate.mirrorAxisEquiv : (u v : ℝ) →
  u ^ 2 + v ^ 2 = 1 → Obelisk.Substrate.Spin3 ≃ₗ[ℝ] Obelisk.Substrate.Spin3 :=
fun (u v : ℝ) (h : u ^ 2 + v ^ 2 = 1) =>
  { toFun := Obelisk.Substrate.mirrorAxis u v, map_add' := ⋯, map_smul' := ⋯,
    invFun := Obelisk.Substrate.mirrorAxis u v, left_inv := ⋯, right_inv := ⋯ }
-/
#guard_msgs in
#print Obelisk.Substrate.mirrorAxisEquiv

/--
info: 'Obelisk.Substrate.mirrorOneEquiv_apply' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.mirrorOneEquiv_apply

/--
info: Obelisk.Substrate.mirrorOneEquiv_apply (x : Obelisk.Substrate.Spin3) :
  (Obelisk.Substrate.mirrorOneEquiv : Obelisk.Substrate.Spin3 → Obelisk.Substrate.Spin3) x =
    Obelisk.Substrate.mirrorOne x
-/
#guard_msgs in
#check Obelisk.Substrate.mirrorOneEquiv_apply

/--
info: 'Obelisk.Substrate.mirrorAxisEquiv_apply' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.mirrorAxisEquiv_apply

/--
info: Obelisk.Substrate.mirrorAxisEquiv_apply (u v : ℝ) (h : u ^ 2 + v ^ 2 = 1) (x : Obelisk.Substrate.Spin3) :
  (Obelisk.Substrate.mirrorAxisEquiv u v h : Obelisk.Substrate.Spin3 → Obelisk.Substrate.Spin3) x =
    Obelisk.Substrate.mirrorAxis u v x
-/
#guard_msgs in
#check Obelisk.Substrate.mirrorAxisEquiv_apply

/--
info: def Obelisk.Substrate.pairRotationEquiv : (u v : ℝ) →
  u ^ 2 + v ^ 2 = 1 → Obelisk.Substrate.Spin3 ≃ₗ[ℝ] Obelisk.Substrate.Spin3 :=
fun (u v : ℝ) (h : u ^ 2 + v ^ 2 = 1) => Obelisk.Substrate.mirrorAxisEquiv u v h * Obelisk.Substrate.mirrorOneEquiv
-/
#guard_msgs in
#print Obelisk.Substrate.pairRotationEquiv

/--
info: 'Obelisk.Substrate.pairRotationEquiv_apply' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.pairRotationEquiv_apply

/--
info: Obelisk.Substrate.pairRotationEquiv_apply (u v : ℝ) (h : u ^ 2 + v ^ 2 = 1) (x : Obelisk.Substrate.Spin3) :
  (Obelisk.Substrate.pairRotationEquiv u v h : Obelisk.Substrate.Spin3 → Obelisk.Substrate.Spin3) x =
    Obelisk.Substrate.pairRotation u v x
-/
#guard_msgs in
#check Obelisk.Substrate.pairRotationEquiv_apply

/--
info: 'Obelisk.Substrate.mirrorOneEquiv_mul_self' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.mirrorOneEquiv_mul_self

/--
info: Obelisk.Substrate.mirrorOneEquiv_mul_self : Obelisk.Substrate.mirrorOneEquiv * Obelisk.Substrate.mirrorOneEquiv = 1
-/
#guard_msgs in
#check Obelisk.Substrate.mirrorOneEquiv_mul_self

/--
info: 'Obelisk.Substrate.mirrorAxisEquiv_mul_self' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.mirrorAxisEquiv_mul_self

/--
info: Obelisk.Substrate.mirrorAxisEquiv_mul_self (u v : ℝ) (h : u ^ 2 + v ^ 2 = 1) :
  Obelisk.Substrate.mirrorAxisEquiv u v h * Obelisk.Substrate.mirrorAxisEquiv u v h = 1
-/
#guard_msgs in
#check Obelisk.Substrate.mirrorAxisEquiv_mul_self

/--
info: 'Obelisk.Substrate.mirrorOneEquiv_isAut' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.mirrorOneEquiv_isAut

/--
info: Obelisk.Substrate.mirrorOneEquiv_isAut :
  Obelisk.Substrate.IsAut Obelisk.Substrate.spin3Law Obelisk.Substrate.mirrorOneEquiv
-/
#guard_msgs in
#check Obelisk.Substrate.mirrorOneEquiv_isAut

/--
info: 'Obelisk.Substrate.mirrorAxisEquiv_isAut' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.mirrorAxisEquiv_isAut

/--
info: Obelisk.Substrate.mirrorAxisEquiv_isAut (u v : ℝ) (h : u ^ 2 + v ^ 2 = 1) :
  Obelisk.Substrate.IsAut Obelisk.Substrate.spin3Law (Obelisk.Substrate.mirrorAxisEquiv u v h)
-/
#guard_msgs in
#check Obelisk.Substrate.mirrorAxisEquiv_isAut

/--
info: 'Obelisk.Substrate.pairRotationEquiv_mem_aut' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.pairRotationEquiv_mem_aut

/--
info: Obelisk.Substrate.pairRotationEquiv_mem_aut (u v : ℝ) (h : u ^ 2 + v ^ 2 = 1) :
  Obelisk.Substrate.pairRotationEquiv u v h ∈ Obelisk.Substrate.autSubgroup Obelisk.Substrate.spin3Law
-/
#guard_msgs in
#check Obelisk.Substrate.pairRotationEquiv_mem_aut

/--
info: 'Obelisk.Substrate.mirrorOne_conj_pairRotation' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.mirrorOne_conj_pairRotation

/--
info: Obelisk.Substrate.mirrorOne_conj_pairRotation (u v : ℝ) (h : u ^ 2 + v ^ 2 = 1) :
  Obelisk.Substrate.mirrorOneEquiv * Obelisk.Substrate.pairRotationEquiv u v h * Obelisk.Substrate.mirrorOneEquiv =
    (Obelisk.Substrate.pairRotationEquiv u v h)⁻¹
-/
#guard_msgs in
#check Obelisk.Substrate.mirrorOne_conj_pairRotation

/--
info: 'Obelisk.Substrate.pairRotationEquiv_pow_apply' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.pairRotationEquiv_pow_apply

/--
info: Obelisk.Substrate.pairRotationEquiv_pow_apply (u v : ℝ) (h : u ^ 2 + v ^ 2 = 1) (k : ℕ) (x : Obelisk.Substrate.Spin3) :
  (Obelisk.Substrate.pairRotationEquiv u v h ^ k : Obelisk.Substrate.Spin3 → Obelisk.Substrate.Spin3) x =
    (Obelisk.Substrate.pairRotation u v)^[k] x
-/
#guard_msgs in
#check Obelisk.Substrate.pairRotationEquiv_pow_apply

/--
info: 'Obelisk.Substrate.pairRotationEquiv_pow_ne_one' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.pairRotationEquiv_pow_ne_one

/--
info: Obelisk.Substrate.pairRotationEquiv_pow_ne_one (n : ℕ) (hn : 5 ≤ n) (d s : ℝ) (hd0 : d ≠ 0)
  (hd : d ^ 2 = 2 + 2 * Real.cos (2 * Real.pi / (↑n : ℝ))) (hs : s ^ 2 = d ^ 2 - 1) (k : ℕ) (hk : 0 < k) :
  Obelisk.Substrate.pairRotationEquiv (2 / d ^ 2 - 1) (2 * s / d ^ 2) ⋯ ^ k ≠ 1
-/
#guard_msgs in
#check Obelisk.Substrate.pairRotationEquiv_pow_ne_one

/--
info: 'Obelisk.Substrate.orderOf_pairRotationEquiv' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.orderOf_pairRotationEquiv

/--
info: Obelisk.Substrate.orderOf_pairRotationEquiv (n : ℕ) (hn : 5 ≤ n) (d s : ℝ) (hd0 : d ≠ 0)
  (hd : d ^ 2 = 2 + 2 * Real.cos (2 * Real.pi / (↑n : ℝ))) (hs : s ^ 2 = d ^ 2 - 1) :
  orderOf (Obelisk.Substrate.pairRotationEquiv (2 / d ^ 2 - 1) (2 * s / d ^ 2) ⋯) = 0
-/
#guard_msgs in
#check Obelisk.Substrate.orderOf_pairRotationEquiv

/--
info: 'Obelisk.Substrate.pairingMirrors_closure_infinite' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.pairingMirrors_closure_infinite

/--
info: Obelisk.Substrate.pairingMirrors_closure_infinite (n : ℕ) (hn : 5 ≤ n) (d s : ℝ) (hd0 : d ≠ 0)
  (hd : d ^ 2 = 2 + 2 * Real.cos (2 * Real.pi / (↑n : ℝ))) (hs : s ^ 2 = d ^ 2 - 1) :
  Subgroup.closure
        {Obelisk.Substrate.mirrorOneEquiv, Obelisk.Substrate.mirrorAxisEquiv (2 / d ^ 2 - 1) (2 * s / d ^ 2) ⋯} ≤
      Obelisk.Substrate.autSubgroup Obelisk.Substrate.spin3Law ∧
    (↑(Subgroup.closure
            {Obelisk.Substrate.mirrorOneEquiv, Obelisk.Substrate.mirrorAxisEquiv (2 / d ^ 2 - 1) (2 * s / d ^ 2) ⋯}) :
        Set (Obelisk.Substrate.Spin3 ≃ₗ[ℝ] Obelisk.Substrate.Spin3)).Infinite
-/
#guard_msgs in
#check Obelisk.Substrate.pairingMirrors_closure_infinite

/-! ## ObeliskV6.Analysis.Games.Replicator — `ObeliskV6/Analysis/Games/Replicator.lean` -/

/--
info: def ObeliskV6.Analysis.Games.ZeroSum : {n : ℕ} → (Fin n → Fin n → ℝ) → Prop :=
fun {n : ℕ} (A : Fin n → Fin n → ℝ) => ∀ (i j : Fin n), A i j + A j i = 0
-/
#guard_msgs in
#print ObeliskV6.Analysis.Games.ZeroSum

/--
info: def ObeliskV6.Analysis.Games.payoff : {n : ℕ} → (Fin n → Fin n → ℝ) → (Fin n → ℝ) → Fin n → ℝ :=
fun {n : ℕ} (A : Fin n → Fin n → ℝ) (x : Fin n → ℝ) (i : Fin n) => ∑ j : Fin n, A i j * x j
-/
#guard_msgs in
#print ObeliskV6.Analysis.Games.payoff

/--
info: def ObeliskV6.Analysis.Games.meanPayoff : {n : ℕ} → (Fin n → Fin n → ℝ) → (Fin n → ℝ) → ℝ :=
fun {n : ℕ} (A : Fin n → Fin n → ℝ) (x : Fin n → ℝ) => ∑ i : Fin n, x i * ObeliskV6.Analysis.Games.payoff A x i
-/
#guard_msgs in
#print ObeliskV6.Analysis.Games.meanPayoff

/--
info: def ObeliskV6.Analysis.Games.relEntropy : {n : ℕ} → (Fin n → ℝ) → (Fin n → ℝ) → ℝ :=
fun {n : ℕ} (p x : Fin n → ℝ) => ∑ i : Fin n, p i * Real.log (p i / x i)
-/
#guard_msgs in
#print ObeliskV6.Analysis.Games.relEntropy

/--
info: 'ObeliskV6.Analysis.Games.quad_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Games.quad_zero

/--
info: ObeliskV6.Analysis.Games.quad_zero {n : ℕ} (A : Fin n → Fin n → ℝ) (hA : ObeliskV6.Analysis.Games.ZeroSum A)
  (x : Fin n → ℝ) : ObeliskV6.Analysis.Games.meanPayoff A x = 0
-/
#guard_msgs in
#check ObeliskV6.Analysis.Games.quad_zero

/--
info: 'ObeliskV6.Analysis.Games.rest_pairing_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Games.rest_pairing_zero

/--
info: ObeliskV6.Analysis.Games.rest_pairing_zero {n : ℕ} (A : Fin n → Fin n → ℝ) (hA : ObeliskV6.Analysis.Games.ZeroSum A)
  (p : Fin n → ℝ) (hp : ∀ (i : Fin n), ObeliskV6.Analysis.Games.payoff A p i = 0) (x : Fin n → ℝ) :
  ∑ i : Fin n, p i * ObeliskV6.Analysis.Games.payoff A x i = 0
-/
#guard_msgs in
#check ObeliskV6.Analysis.Games.rest_pairing_zero

/--
info: def ObeliskV6.Analysis.Games.potential : {n : ℕ} → (Fin n → ℝ) → (Fin n → ℝ) → ℝ :=
fun {n : ℕ} (p x : Fin n → ℝ) => ∑ i : Fin n, p i * Real.log (x i)
-/
#guard_msgs in
#print ObeliskV6.Analysis.Games.potential

/--
info: 'ObeliskV6.Analysis.Games.potential_hasDerivAt_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Games.potential_hasDerivAt_zero

/--
info: ObeliskV6.Analysis.Games.potential_hasDerivAt_zero {n : ℕ} (A : Fin n → Fin n → ℝ)
  (hA : ObeliskV6.Analysis.Games.ZeroSum A) (p : Fin n → ℝ)
  (hp : ∀ (i : Fin n), ObeliskV6.Analysis.Games.payoff A p i = 0) (x : ℝ → Fin n → ℝ)
  (hx : ∀ (t : ℝ) (i : Fin n), 0 < x t i)
  (hflow :
    ∀ (t : ℝ) (i : Fin n),
      HasDerivAt (fun (s : ℝ) => x s i)
        (x t i * (ObeliskV6.Analysis.Games.payoff A (x t) i - ObeliskV6.Analysis.Games.meanPayoff A (x t))) t)
  (t : ℝ) : HasDerivAt (fun (s : ℝ) => ObeliskV6.Analysis.Games.potential p (x s)) 0 t
-/
#guard_msgs in
#check ObeliskV6.Analysis.Games.potential_hasDerivAt_zero

/--
info: 'ObeliskV6.Analysis.Games.potential_const' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Games.potential_const

/--
info: ObeliskV6.Analysis.Games.potential_const {n : ℕ} (A : Fin n → Fin n → ℝ) (hA : ObeliskV6.Analysis.Games.ZeroSum A)
  (p : Fin n → ℝ) (hp : ∀ (i : Fin n), ObeliskV6.Analysis.Games.payoff A p i = 0) (x : ℝ → Fin n → ℝ)
  (hx : ∀ (t : ℝ) (i : Fin n), 0 < x t i)
  (hflow :
    ∀ (t : ℝ) (i : Fin n),
      HasDerivAt (fun (s : ℝ) => x s i)
        (x t i * (ObeliskV6.Analysis.Games.payoff A (x t) i - ObeliskV6.Analysis.Games.meanPayoff A (x t))) t)
  (s t : ℝ) : ObeliskV6.Analysis.Games.potential p (x s) = ObeliskV6.Analysis.Games.potential p (x t)
-/
#guard_msgs in
#check ObeliskV6.Analysis.Games.potential_const

/--
info: 'ObeliskV6.Analysis.Games.relEntropy_const' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Games.relEntropy_const

/--
info: ObeliskV6.Analysis.Games.relEntropy_const {n : ℕ} (A : Fin n → Fin n → ℝ) (hA : ObeliskV6.Analysis.Games.ZeroSum A)
  (p : Fin n → ℝ) (hp : ∀ (i : Fin n), ObeliskV6.Analysis.Games.payoff A p i = 0) (x : ℝ → Fin n → ℝ)
  (hx : ∀ (t : ℝ) (i : Fin n), 0 < x t i)
  (hflow :
    ∀ (t : ℝ) (i : Fin n),
      HasDerivAt (fun (s : ℝ) => x s i)
        (x t i * (ObeliskV6.Analysis.Games.payoff A (x t) i - ObeliskV6.Analysis.Games.meanPayoff A (x t))) t)
  (hp0 : ∀ (i : Fin n), 0 < p i) (s t : ℝ) :
  ObeliskV6.Analysis.Games.relEntropy p (x s) = ObeliskV6.Analysis.Games.relEntropy p (x t)
-/
#guard_msgs in
#check ObeliskV6.Analysis.Games.relEntropy_const

/-! ## ObeliskV6.Analysis.Information.Shannon — `ObeliskV6/Analysis/Information/Shannon.lean` -/

/--
info: def ObeliskV6.Analysis.Information.Shannon.relEnt.{u_1} : {ι : Type u_1} → [Fintype ι] → (ι → ℝ) → (ι → ℝ) → ℝ :=
fun {ι : Type u_1} [Fintype ι] (p q : ι → ℝ) => ∑ i : ι, p i * Real.log (p i / q i)
-/
#guard_msgs in
#print ObeliskV6.Analysis.Information.Shannon.relEnt

/--
info: 'ObeliskV6.Analysis.Information.Shannon.gibbs_pt' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Information.Shannon.gibbs_pt

/--
info: ObeliskV6.Analysis.Information.Shannon.gibbs_pt {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (hst : 0 < s → 0 < t) :
  s - t ≤ s * Real.log (s / t)
-/
#guard_msgs in
#check ObeliskV6.Analysis.Information.Shannon.gibbs_pt

/--
info: 'ObeliskV6.Analysis.Information.Shannon.gibbs_pt_strict' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Information.Shannon.gibbs_pt_strict

/--
info: ObeliskV6.Analysis.Information.Shannon.gibbs_pt_strict {s t : ℝ} (hs : 0 < s) (ht : 0 < t) (hne : s ≠ t) :
  s - t < s * Real.log (s / t)
-/
#guard_msgs in
#check ObeliskV6.Analysis.Information.Shannon.gibbs_pt_strict

/--
info: 'ObeliskV6.Analysis.Information.Shannon.relEnt_ge_sub' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Information.Shannon.relEnt_ge_sub

/--
info: ObeliskV6.Analysis.Information.Shannon.relEnt_ge_sub.{u_1} {ι : Type u_1} [Fintype ι] {p q : ι → ℝ}
  (hp : ∀ (i : ι), 0 ≤ p i) (hq : ∀ (i : ι), 0 ≤ q i) (hpq : ∀ (i : ι), 0 < p i → 0 < q i) :
  ∑ i : ι, p i - ∑ i : ι, q i ≤ ObeliskV6.Analysis.Information.Shannon.relEnt p q
-/
#guard_msgs in
#check ObeliskV6.Analysis.Information.Shannon.relEnt_ge_sub

/--
info: 'ObeliskV6.Analysis.Information.Shannon.relEnt_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Information.Shannon.relEnt_nonneg

/--
info: ObeliskV6.Analysis.Information.Shannon.relEnt_nonneg.{u_1} {ι : Type u_1} [Fintype ι] {p q : ι → ℝ}
  (hp : ∀ (i : ι), 0 ≤ p i) (hq : ∀ (i : ι), 0 ≤ q i) (hpq : ∀ (i : ι), 0 < p i → 0 < q i)
  (htot : ∑ i : ι, p i = ∑ i : ι, q i) : 0 ≤ ObeliskV6.Analysis.Information.Shannon.relEnt p q
-/
#guard_msgs in
#check ObeliskV6.Analysis.Information.Shannon.relEnt_nonneg

/--
info: 'ObeliskV6.Analysis.Information.Shannon.relEnt_eq_zero_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Information.Shannon.relEnt_eq_zero_iff

/--
info: ObeliskV6.Analysis.Information.Shannon.relEnt_eq_zero_iff.{u_1} {ι : Type u_1} [Fintype ι] {p q : ι → ℝ}
  (hp : ∀ (i : ι), 0 < p i) (hq : ∀ (i : ι), 0 < q i) (htot : ∑ i : ι, p i = ∑ i : ι, q i) :
  ObeliskV6.Analysis.Information.Shannon.relEnt p q = 0 ↔ p = q
-/
#guard_msgs in
#check ObeliskV6.Analysis.Information.Shannon.relEnt_eq_zero_iff

/--
info: 'ObeliskV6.Analysis.Information.Shannon.relEnt_eq_games' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Information.Shannon.relEnt_eq_games

/--
info: ObeliskV6.Analysis.Information.Shannon.relEnt_eq_games {n : ℕ} (p x : Fin n → ℝ) :
  ObeliskV6.Analysis.Games.relEntropy p x = ObeliskV6.Analysis.Information.Shannon.relEnt p x
-/
#guard_msgs in
#check ObeliskV6.Analysis.Information.Shannon.relEnt_eq_games

/--
info: def ObeliskV6.Analysis.Information.Shannon.Stochastic.{u_1, u_2} : {ι : Type u_1} →
  {κ : Type u_2} → [Fintype κ] → (ι → κ → ℝ) → Prop :=
fun {ι : Type u_1} {κ : Type u_2} [Fintype κ] (M : ι → κ → ℝ) =>
  (∀ (i : ι) (k : κ), 0 ≤ M i k) ∧ ∀ (i : ι), ∑ k : κ, M i k = 1
-/
#guard_msgs in
#print ObeliskV6.Analysis.Information.Shannon.Stochastic

/--
info: def ObeliskV6.Analysis.Information.Shannon.push.{u_1, u_2} : {ι : Type u_1} →
  {κ : Type u_2} → [Fintype ι] → (ι → κ → ℝ) → (ι → ℝ) → κ → ℝ :=
fun {ι : Type u_1} {κ : Type u_2} [Fintype ι] (M : ι → κ → ℝ) (p : ι → ℝ) (k : κ) => ∑ i : ι, p i * M i k
-/
#guard_msgs in
#print ObeliskV6.Analysis.Information.Shannon.push

/--
info: 'ObeliskV6.Analysis.Information.Shannon.push_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Information.Shannon.push_nonneg

/--
info: ObeliskV6.Analysis.Information.Shannon.push_nonneg.{u_1, u_2} {ι : Type u_1} {κ : Type u_2} [Fintype ι] {M : ι → κ → ℝ}
  (hM : ∀ (i : ι) (k : κ), 0 ≤ M i k) {p : ι → ℝ} (hp : ∀ (i : ι), 0 ≤ p i) (k : κ) :
  0 ≤ ObeliskV6.Analysis.Information.Shannon.push M p k
-/
#guard_msgs in
#check ObeliskV6.Analysis.Information.Shannon.push_nonneg

/--
info: 'ObeliskV6.Analysis.Information.Shannon.sum_push' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Information.Shannon.sum_push

/--
info: ObeliskV6.Analysis.Information.Shannon.sum_push.{u_1, u_2} {ι : Type u_1} {κ : Type u_2} [Fintype ι] [Fintype κ]
  {M : ι → κ → ℝ} (hM : ∀ (i : ι), ∑ k : κ, M i k = 1) (p : ι → ℝ) :
  ∑ k : κ, ObeliskV6.Analysis.Information.Shannon.push M p k = ∑ i : ι, p i
-/
#guard_msgs in
#check ObeliskV6.Analysis.Information.Shannon.sum_push

/--
info: 'ObeliskV6.Analysis.Information.Shannon.push_pos_of' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Information.Shannon.push_pos_of

/--
info: ObeliskV6.Analysis.Information.Shannon.push_pos_of.{u_1, u_2} {ι : Type u_1} {κ : Type u_2} [Fintype ι] {M : ι → κ → ℝ}
  (hM : ∀ (i : ι) (k : κ), 0 ≤ M i k) {p : ι → ℝ} (hp : ∀ (i : ι), 0 ≤ p i) {i : ι} {k : κ} (hpi : 0 < p i)
  (hik : 0 < M i k) : 0 < ObeliskV6.Analysis.Information.Shannon.push M p k
-/
#guard_msgs in
#check ObeliskV6.Analysis.Information.Shannon.push_pos_of

/--
info: 'ObeliskV6.Analysis.Information.Shannon.push_ac' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Information.Shannon.push_ac

/--
info: ObeliskV6.Analysis.Information.Shannon.push_ac.{u_1, u_2} {ι : Type u_1} {κ : Type u_2} [Fintype ι] {M : ι → κ → ℝ}
  (hM : ∀ (i : ι) (k : κ), 0 ≤ M i k) {p q : ι → ℝ} (hp : ∀ (i : ι), 0 ≤ p i) (hq : ∀ (i : ι), 0 ≤ q i)
  (hpq : ∀ (i : ι), 0 < p i → 0 < q i) (k : κ) :
  0 < ObeliskV6.Analysis.Information.Shannon.push M p k → 0 < ObeliskV6.Analysis.Information.Shannon.push M q k
-/
#guard_msgs in
#check ObeliskV6.Analysis.Information.Shannon.push_ac

/--
info: 'ObeliskV6.Analysis.Information.Shannon.dpi_term' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Information.Shannon.dpi_term

/--
info: ObeliskV6.Analysis.Information.Shannon.dpi_term {a b m c d : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : 0 < a → 0 < b)
  (hm : 0 ≤ m) (hc : 0 ≤ c) (hd : 0 ≤ d) (hcd : 0 < a → 0 < m → 0 < c ∧ 0 < d) :
  a * m - b * m * (c / d) ≤ a * m * (Real.log (a / b) - Real.log (c / d))
-/
#guard_msgs in
#check ObeliskV6.Analysis.Information.Shannon.dpi_term

/--
info: 'ObeliskV6.Analysis.Information.Shannon.relEnt_push_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Information.Shannon.relEnt_push_le

/--
info: ObeliskV6.Analysis.Information.Shannon.relEnt_push_le.{u_1, u_2} {ι : Type u_1} {κ : Type u_2} [Fintype ι] [Fintype κ]
  {M : ι → κ → ℝ} (hM : ObeliskV6.Analysis.Information.Shannon.Stochastic M) {p q : ι → ℝ} (hp : ∀ (i : ι), 0 ≤ p i)
  (hq : ∀ (i : ι), 0 ≤ q i) (hpq : ∀ (i : ι), 0 < p i → 0 < q i) :
  ObeliskV6.Analysis.Information.Shannon.relEnt (ObeliskV6.Analysis.Information.Shannon.push M p)
      (ObeliskV6.Analysis.Information.Shannon.push M q) ≤
    ObeliskV6.Analysis.Information.Shannon.relEnt p q
-/
#guard_msgs in
#check ObeliskV6.Analysis.Information.Shannon.relEnt_push_le

/--
info: def ObeliskV6.Analysis.Information.Shannon.ent.{u_1} : {ι : Type u_1} → [Fintype ι] → (ι → ℝ) → ℝ :=
fun {ι : Type u_1} [Fintype ι] (p : ι → ℝ) => ∑ i : ι, (p i).negMulLog
-/
#guard_msgs in
#print ObeliskV6.Analysis.Information.Shannon.ent

/--
info: 'ObeliskV6.Analysis.Information.Shannon.relEnt_eq_sub' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Information.Shannon.relEnt_eq_sub

/--
info: ObeliskV6.Analysis.Information.Shannon.relEnt_eq_sub.{u_1} {ι : Type u_1} [Fintype ι] {p q : ι → ℝ}
  (hp : ∀ (i : ι), 0 ≤ p i) (hpq : ∀ (i : ι), 0 < p i → 0 < q i) :
  ObeliskV6.Analysis.Information.Shannon.relEnt p q =
    -ObeliskV6.Analysis.Information.Shannon.ent p - ∑ i : ι, p i * Real.log (q i)
-/
#guard_msgs in
#check ObeliskV6.Analysis.Information.Shannon.relEnt_eq_sub

/--
info: def ObeliskV6.Analysis.Information.Shannon.rowTot.{u_1, u_2} : {I : Type u_1} →
  {J : Type u_2} → [Fintype J] → (I × J → ℝ) → I → ℝ :=
fun {I : Type u_1} {J : Type u_2} [Fintype J] (P : I × J → ℝ) (i : I) => ∑ j : J, P (i, j)
-/
#guard_msgs in
#print ObeliskV6.Analysis.Information.Shannon.rowTot

/--
info: def ObeliskV6.Analysis.Information.Shannon.colTot.{u_1, u_2} : {I : Type u_1} →
  {J : Type u_2} → [Fintype I] → (I × J → ℝ) → J → ℝ :=
fun {I : Type u_1} {J : Type u_2} [Fintype I] (P : I × J → ℝ) (j : J) => ∑ i : I, P (i, j)
-/
#guard_msgs in
#print ObeliskV6.Analysis.Information.Shannon.colTot

/--
info: def ObeliskV6.Analysis.Information.Shannon.grand.{u_1, u_2} : {I : Type u_1} →
  {J : Type u_2} → [Fintype I] → [Fintype J] → (I × J → ℝ) → ℝ :=
fun {I : Type u_1} {J : Type u_2} [Fintype I] [Fintype J] (P : I × J → ℝ) => ∑ z : I × J, P z
-/
#guard_msgs in
#print ObeliskV6.Analysis.Information.Shannon.grand

/--
info: def ObeliskV6.Analysis.Information.Shannon.productPart.{u_1, u_2} : {I : Type u_1} →
  {J : Type u_2} → [Fintype I] → [Fintype J] → (I × J → ℝ) → I × J → ℝ :=
fun {I : Type u_1} {J : Type u_2} [Fintype I] [Fintype J] (P : I × J → ℝ) (z : I × J) =>
  ObeliskV6.Analysis.Information.Shannon.rowTot P z.1 * ObeliskV6.Analysis.Information.Shannon.colTot P z.2 /
    ObeliskV6.Analysis.Information.Shannon.grand P
-/
#guard_msgs in
#print ObeliskV6.Analysis.Information.Shannon.productPart

/--
info: def ObeliskV6.Analysis.Information.Shannon.sharedInfo.{u_1, u_2} : {I : Type u_1} →
  {J : Type u_2} → [Fintype I] → [Fintype J] → (I × J → ℝ) → ℝ :=
fun {I : Type u_1} {J : Type u_2} [Fintype I] [Fintype J] (P : I × J → ℝ) =>
  ObeliskV6.Analysis.Information.Shannon.relEnt P (ObeliskV6.Analysis.Information.Shannon.productPart P)
-/
#guard_msgs in
#print ObeliskV6.Analysis.Information.Shannon.sharedInfo

/--
info: def ObeliskV6.Analysis.Information.Shannon.kron.{u_1, u_2, u_3, u_4} : {I : Type u_1} →
  {J : Type u_2} → {K : Type u_3} → {L : Type u_4} → (I → K → ℝ) → (J → L → ℝ) → I × J → K × L → ℝ :=
fun {I : Type u_1} {J : Type u_2} {K : Type u_3} {L : Type u_4} (M₁ : I → K → ℝ) (M₂ : J → L → ℝ) (a : I × J)
    (k : K × L) =>
  M₁ a.1 k.1 * M₂ a.2 k.2
-/
#guard_msgs in
#print ObeliskV6.Analysis.Information.Shannon.kron

/--
info: 'ObeliskV6.Analysis.Information.Shannon.stochastic_kron' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Information.Shannon.stochastic_kron

/--
info: ObeliskV6.Analysis.Information.Shannon.stochastic_kron.{u_1, u_2, u_3, u_4} {I : Type u_1} {J : Type u_2} {K : Type u_3}
  {L : Type u_4} [Fintype K] [Fintype L] {M₁ : I → K → ℝ} {M₂ : J → L → ℝ}
  (h1 : ObeliskV6.Analysis.Information.Shannon.Stochastic M₁)
  (h2 : ObeliskV6.Analysis.Information.Shannon.Stochastic M₂) :
  ObeliskV6.Analysis.Information.Shannon.Stochastic (ObeliskV6.Analysis.Information.Shannon.kron M₁ M₂)
-/
#guard_msgs in
#check ObeliskV6.Analysis.Information.Shannon.stochastic_kron

/--
info: 'ObeliskV6.Analysis.Information.Shannon.rowTot_push_kron' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Information.Shannon.rowTot_push_kron

/--
info: ObeliskV6.Analysis.Information.Shannon.rowTot_push_kron.{u_1, u_2, u_3, u_4} {I : Type u_1} {J : Type u_2}
  {K : Type u_3} {L : Type u_4} [Fintype I] [Fintype J] [Fintype L] {M₁ : I → K → ℝ} {M₂ : J → L → ℝ}
  (h2 : ∀ (b : J), ∑ j : L, M₂ b j = 1) (P : I × J → ℝ) (i : K) :
  ObeliskV6.Analysis.Information.Shannon.rowTot
      (ObeliskV6.Analysis.Information.Shannon.push (ObeliskV6.Analysis.Information.Shannon.kron M₁ M₂) P) i =
    ObeliskV6.Analysis.Information.Shannon.push M₁ (ObeliskV6.Analysis.Information.Shannon.rowTot P) i
-/
#guard_msgs in
#check ObeliskV6.Analysis.Information.Shannon.rowTot_push_kron

/--
info: 'ObeliskV6.Analysis.Information.Shannon.colTot_push_kron' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Information.Shannon.colTot_push_kron

/--
info: ObeliskV6.Analysis.Information.Shannon.colTot_push_kron.{u_1, u_2, u_3, u_4} {I : Type u_1} {J : Type u_2}
  {K : Type u_3} {L : Type u_4} [Fintype I] [Fintype J] [Fintype K] {M₁ : I → K → ℝ} {M₂ : J → L → ℝ}
  (h1 : ∀ (a : I), ∑ i : K, M₁ a i = 1) (P : I × J → ℝ) (j : L) :
  ObeliskV6.Analysis.Information.Shannon.colTot
      (ObeliskV6.Analysis.Information.Shannon.push (ObeliskV6.Analysis.Information.Shannon.kron M₁ M₂) P) j =
    ObeliskV6.Analysis.Information.Shannon.push M₂ (ObeliskV6.Analysis.Information.Shannon.colTot P) j
-/
#guard_msgs in
#check ObeliskV6.Analysis.Information.Shannon.colTot_push_kron

/--
info: 'ObeliskV6.Analysis.Information.Shannon.grand_push_kron' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Information.Shannon.grand_push_kron

/--
info: ObeliskV6.Analysis.Information.Shannon.grand_push_kron.{u_1, u_2, u_3, u_4} {I : Type u_1} {J : Type u_2} {K : Type u_3}
  {L : Type u_4} [Fintype I] [Fintype J] [Fintype K] [Fintype L] {M₁ : I → K → ℝ} {M₂ : J → L → ℝ}
  (h1 : ObeliskV6.Analysis.Information.Shannon.Stochastic M₁)
  (h2 : ObeliskV6.Analysis.Information.Shannon.Stochastic M₂) (P : I × J → ℝ) :
  ObeliskV6.Analysis.Information.Shannon.grand
      (ObeliskV6.Analysis.Information.Shannon.push (ObeliskV6.Analysis.Information.Shannon.kron M₁ M₂) P) =
    ObeliskV6.Analysis.Information.Shannon.grand P
-/
#guard_msgs in
#check ObeliskV6.Analysis.Information.Shannon.grand_push_kron

/--
info: 'ObeliskV6.Analysis.Information.Shannon.productPart_push_kron' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Information.Shannon.productPart_push_kron

/--
info: ObeliskV6.Analysis.Information.Shannon.productPart_push_kron.{u_1, u_2, u_3, u_4} {I : Type u_1} {J : Type u_2}
  {K : Type u_3} {L : Type u_4} [Fintype I] [Fintype J] [Fintype K] [Fintype L] {M₁ : I → K → ℝ} {M₂ : J → L → ℝ}
  (h1 : ObeliskV6.Analysis.Information.Shannon.Stochastic M₁)
  (h2 : ObeliskV6.Analysis.Information.Shannon.Stochastic M₂) (P : I × J → ℝ) :
  ObeliskV6.Analysis.Information.Shannon.productPart
      (ObeliskV6.Analysis.Information.Shannon.push (ObeliskV6.Analysis.Information.Shannon.kron M₁ M₂) P) =
    ObeliskV6.Analysis.Information.Shannon.push (ObeliskV6.Analysis.Information.Shannon.kron M₁ M₂)
      (ObeliskV6.Analysis.Information.Shannon.productPart P)
-/
#guard_msgs in
#check ObeliskV6.Analysis.Information.Shannon.productPart_push_kron

/--
info: 'ObeliskV6.Analysis.Information.Shannon.le_rowTot' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Information.Shannon.le_rowTot

/--
info: ObeliskV6.Analysis.Information.Shannon.le_rowTot.{u_1, u_2} {I : Type u_1} {J : Type u_2} [Fintype J] {P : I × J → ℝ}
  (hP : ∀ (z : I × J), 0 ≤ P z) (z : I × J) : P z ≤ ObeliskV6.Analysis.Information.Shannon.rowTot P z.1
-/
#guard_msgs in
#check ObeliskV6.Analysis.Information.Shannon.le_rowTot

/--
info: 'ObeliskV6.Analysis.Information.Shannon.le_colTot' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Information.Shannon.le_colTot

/--
info: ObeliskV6.Analysis.Information.Shannon.le_colTot.{u_1, u_2} {I : Type u_1} {J : Type u_2} [Fintype I] {P : I × J → ℝ}
  (hP : ∀ (z : I × J), 0 ≤ P z) (z : I × J) : P z ≤ ObeliskV6.Analysis.Information.Shannon.colTot P z.2
-/
#guard_msgs in
#check ObeliskV6.Analysis.Information.Shannon.le_colTot

/--
info: 'ObeliskV6.Analysis.Information.Shannon.le_grand' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Information.Shannon.le_grand

/--
info: ObeliskV6.Analysis.Information.Shannon.le_grand.{u_1, u_2} {I : Type u_1} {J : Type u_2} [Fintype I] [Fintype J]
  {P : I × J → ℝ} (hP : ∀ (z : I × J), 0 ≤ P z) (z : I × J) : P z ≤ ObeliskV6.Analysis.Information.Shannon.grand P
-/
#guard_msgs in
#check ObeliskV6.Analysis.Information.Shannon.le_grand

/--
info: 'ObeliskV6.Analysis.Information.Shannon.productPart_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Information.Shannon.productPart_nonneg

/--
info: ObeliskV6.Analysis.Information.Shannon.productPart_nonneg.{u_1, u_2} {I : Type u_1} {J : Type u_2} [Fintype I]
  [Fintype J] {P : I × J → ℝ} (hP : ∀ (z : I × J), 0 ≤ P z) (z : I × J) :
  0 ≤ ObeliskV6.Analysis.Information.Shannon.productPart P z
-/
#guard_msgs in
#check ObeliskV6.Analysis.Information.Shannon.productPart_nonneg

/--
info: 'ObeliskV6.Analysis.Information.Shannon.productPart_pos_of' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Information.Shannon.productPart_pos_of

/--
info: ObeliskV6.Analysis.Information.Shannon.productPart_pos_of.{u_1, u_2} {I : Type u_1} {J : Type u_2} [Fintype I]
  [Fintype J] {P : I × J → ℝ} (hP : ∀ (z : I × J), 0 ≤ P z) {z : I × J} (hz : 0 < P z) :
  0 < ObeliskV6.Analysis.Information.Shannon.productPart P z
-/
#guard_msgs in
#check ObeliskV6.Analysis.Information.Shannon.productPart_pos_of

/--
info: 'ObeliskV6.Analysis.Information.Shannon.grand_productPart' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Information.Shannon.grand_productPart

/--
info: ObeliskV6.Analysis.Information.Shannon.grand_productPart.{u_1, u_2} {I : Type u_1} {J : Type u_2} [Fintype I]
  [Fintype J] (P : I × J → ℝ) :
  ObeliskV6.Analysis.Information.Shannon.grand (ObeliskV6.Analysis.Information.Shannon.productPart P) =
    ObeliskV6.Analysis.Information.Shannon.grand P
-/
#guard_msgs in
#check ObeliskV6.Analysis.Information.Shannon.grand_productPart

/--
info: 'ObeliskV6.Analysis.Information.Shannon.sharedInfo_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Information.Shannon.sharedInfo_nonneg

/--
info: ObeliskV6.Analysis.Information.Shannon.sharedInfo_nonneg.{u_1, u_2} {I : Type u_1} {J : Type u_2} [Fintype I]
  [Fintype J] {P : I × J → ℝ} (hP : ∀ (z : I × J), 0 ≤ P z) : 0 ≤ ObeliskV6.Analysis.Information.Shannon.sharedInfo P
-/
#guard_msgs in
#check ObeliskV6.Analysis.Information.Shannon.sharedInfo_nonneg

/--
info: 'ObeliskV6.Analysis.Information.Shannon.sharedInfo_push_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Information.Shannon.sharedInfo_push_le

/--
info: ObeliskV6.Analysis.Information.Shannon.sharedInfo_push_le.{u_1, u_2, u_3, u_4} {I : Type u_1} {J : Type u_2}
  {K : Type u_3} {L : Type u_4} [Fintype I] [Fintype J] [Fintype K] [Fintype L] {M₁ : I → K → ℝ} {M₂ : J → L → ℝ}
  (h1 : ObeliskV6.Analysis.Information.Shannon.Stochastic M₁)
  (h2 : ObeliskV6.Analysis.Information.Shannon.Stochastic M₂) {P : I × J → ℝ} (hP : ∀ (z : I × J), 0 ≤ P z) :
  ObeliskV6.Analysis.Information.Shannon.sharedInfo
      (ObeliskV6.Analysis.Information.Shannon.push (ObeliskV6.Analysis.Information.Shannon.kron M₁ M₂) P) ≤
    ObeliskV6.Analysis.Information.Shannon.sharedInfo P
-/
#guard_msgs in
#check ObeliskV6.Analysis.Information.Shannon.sharedInfo_push_le

/--
info: 'ObeliskV6.Analysis.Information.Shannon.sharedInfo_antitone' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Information.Shannon.sharedInfo_antitone

/--
info: ObeliskV6.Analysis.Information.Shannon.sharedInfo_antitone.{u_1, u_2} {I : Type u_1} {J : Type u_2} [Fintype I]
  [Fintype J] {M₁ : I → I → ℝ} {M₂ : J → J → ℝ} (h1 : ObeliskV6.Analysis.Information.Shannon.Stochastic M₁)
  (h2 : ObeliskV6.Analysis.Information.Shannon.Stochastic M₂) (Ps : ℕ → I × J → ℝ) (h0 : ∀ (z : I × J), 0 ≤ Ps 0 z)
  (hstep :
    ∀ (t : ℕ),
      Ps (t + 1) =
        ObeliskV6.Analysis.Information.Shannon.push (ObeliskV6.Analysis.Information.Shannon.kron M₁ M₂) (Ps t)) :
  Antitone fun (t : ℕ) => ObeliskV6.Analysis.Information.Shannon.sharedInfo (Ps t)
-/
#guard_msgs in
#check ObeliskV6.Analysis.Information.Shannon.sharedInfo_antitone

/--
info: 'ObeliskV6.Analysis.Information.Shannon.sharedInfo_eq_zero_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Information.Shannon.sharedInfo_eq_zero_iff

/--
info: ObeliskV6.Analysis.Information.Shannon.sharedInfo_eq_zero_iff.{u_1, u_2} {I : Type u_1} {J : Type u_2} [Fintype I]
  [Fintype J] {P : I × J → ℝ} (hP : ∀ (z : I × J), 0 < P z) :
  ObeliskV6.Analysis.Information.Shannon.sharedInfo P = 0 ↔
    ∃ (a : I → ℝ) (b : J → ℝ), ∀ (z : I × J), P z = a z.1 * b z.2
-/
#guard_msgs in
#check ObeliskV6.Analysis.Information.Shannon.sharedInfo_eq_zero_iff

/--
info: def ObeliskV6.Analysis.Information.Shannon.fibre.{u_1, u_2} : {ι : Type u_1} →
  {κ : Type u_2} → [Fintype ι] → [DecidableEq κ] → (ι → κ) → ι → Finset ι :=
fun {ι : Type u_1} {κ : Type u_2} [Fintype ι] [DecidableEq κ] (f : ι → κ) (x : ι) => {y : ι | f y = f x}
-/
#guard_msgs in
#print ObeliskV6.Analysis.Information.Shannon.fibre

/--
info: def ObeliskV6.Analysis.Information.Shannon.avg.{u_1, u_2} : {ι : Type u_1} →
  {κ : Type u_2} → [Fintype ι] → [DecidableEq κ] → (ι → κ) → (ι → ℝ) → ι → ℝ :=
fun {ι : Type u_1} {κ : Type u_2} [Fintype ι] [DecidableEq κ] (f : ι → κ) (p : ι → ℝ) (x : ι) =>
  (∑ y ∈ ObeliskV6.Analysis.Information.Shannon.fibre f x, p y) /
    (↑(ObeliskV6.Analysis.Information.Shannon.fibre f x).card : ℝ)
-/
#guard_msgs in
#print ObeliskV6.Analysis.Information.Shannon.avg

/--
info: def ObeliskV6.Analysis.Information.Shannon.loss.{u_1, u_2} : {ι : Type u_1} →
  {κ : Type u_2} → [Fintype ι] → [DecidableEq κ] → (ι → κ) → (ι → ℝ) → ℝ :=
fun {ι : Type u_1} {κ : Type u_2} [Fintype ι] [DecidableEq κ] (f : ι → κ) (p : ι → ℝ) =>
  ObeliskV6.Analysis.Information.Shannon.relEnt p (ObeliskV6.Analysis.Information.Shannon.avg f p)
-/
#guard_msgs in
#print ObeliskV6.Analysis.Information.Shannon.loss

/--
info: 'ObeliskV6.Analysis.Information.Shannon.mem_fibre_self' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Information.Shannon.mem_fibre_self

/--
info: ObeliskV6.Analysis.Information.Shannon.mem_fibre_self.{u_1, u_2} {ι : Type u_1} {κ : Type u_2} [Fintype ι] [Fintype κ]
  [DecidableEq κ] (f : ι → κ) (x : ι) : x ∈ ObeliskV6.Analysis.Information.Shannon.fibre f x
-/
#guard_msgs in
#check ObeliskV6.Analysis.Information.Shannon.mem_fibre_self

/--
info: 'ObeliskV6.Analysis.Information.Shannon.fibre_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Information.Shannon.fibre_eq

/--
info: ObeliskV6.Analysis.Information.Shannon.fibre_eq.{u_1, u_2} {ι : Type u_1} {κ : Type u_2} [Fintype ι] [Fintype κ]
  [DecidableEq κ] {f : ι → κ} {x y : ι} (h : f y = f x) :
  ObeliskV6.Analysis.Information.Shannon.fibre f y = ObeliskV6.Analysis.Information.Shannon.fibre f x
-/
#guard_msgs in
#check ObeliskV6.Analysis.Information.Shannon.fibre_eq

/--
info: 'ObeliskV6.Analysis.Information.Shannon.card_fibre_pos' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Information.Shannon.card_fibre_pos

/--
info: ObeliskV6.Analysis.Information.Shannon.card_fibre_pos.{u_1, u_2} {ι : Type u_1} {κ : Type u_2} [Fintype ι] [Fintype κ]
  [DecidableEq κ] (f : ι → κ) (x : ι) : 0 < (↑(ObeliskV6.Analysis.Information.Shannon.fibre f x).card : ℝ)
-/
#guard_msgs in
#check ObeliskV6.Analysis.Information.Shannon.card_fibre_pos

/--
info: 'ObeliskV6.Analysis.Information.Shannon.avg_const' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Information.Shannon.avg_const

/--
info: ObeliskV6.Analysis.Information.Shannon.avg_const.{u_1, u_2} {ι : Type u_1} {κ : Type u_2} [Fintype ι] [Fintype κ]
  [DecidableEq κ] {f : ι → κ} (p : ι → ℝ) {x y : ι} (h : f y = f x) :
  ObeliskV6.Analysis.Information.Shannon.avg f p y = ObeliskV6.Analysis.Information.Shannon.avg f p x
-/
#guard_msgs in
#check ObeliskV6.Analysis.Information.Shannon.avg_const

/--
info: 'ObeliskV6.Analysis.Information.Shannon.sum_avg_fibre' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Information.Shannon.sum_avg_fibre

/--
info: ObeliskV6.Analysis.Information.Shannon.sum_avg_fibre.{u_1, u_2} {ι : Type u_1} {κ : Type u_2} [Fintype ι] [Fintype κ]
  [DecidableEq κ] (f : ι → κ) (p : ι → ℝ) (x : ι) :
  ∑ y ∈ ObeliskV6.Analysis.Information.Shannon.fibre f x, ObeliskV6.Analysis.Information.Shannon.avg f p y =
    ∑ y ∈ ObeliskV6.Analysis.Information.Shannon.fibre f x, p y
-/
#guard_msgs in
#check ObeliskV6.Analysis.Information.Shannon.sum_avg_fibre

/--
info: 'ObeliskV6.Analysis.Information.Shannon.sum_mul_avg' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Information.Shannon.sum_mul_avg

/--
info: ObeliskV6.Analysis.Information.Shannon.sum_mul_avg.{u_1, u_2} {ι : Type u_1} {κ : Type u_2} [Fintype ι] [Fintype κ]
  [DecidableEq κ] (f : ι → κ) (p : ι → ℝ) (h : κ → ℝ) :
  ∑ x : ι, p x * h (f x) = ∑ x : ι, ObeliskV6.Analysis.Information.Shannon.avg f p x * h (f x)
-/
#guard_msgs in
#check ObeliskV6.Analysis.Information.Shannon.sum_mul_avg

/--
info: 'ObeliskV6.Analysis.Information.Shannon.avg_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Information.Shannon.avg_nonneg

/--
info: ObeliskV6.Analysis.Information.Shannon.avg_nonneg.{u_1, u_2} {ι : Type u_1} {κ : Type u_2} [Fintype ι] [Fintype κ]
  [DecidableEq κ] (f : ι → κ) {p : ι → ℝ} (hp : ∀ (x : ι), 0 ≤ p x) (x : ι) :
  0 ≤ ObeliskV6.Analysis.Information.Shannon.avg f p x
-/
#guard_msgs in
#check ObeliskV6.Analysis.Information.Shannon.avg_nonneg

/--
info: 'ObeliskV6.Analysis.Information.Shannon.avg_pos_of' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Information.Shannon.avg_pos_of

/--
info: ObeliskV6.Analysis.Information.Shannon.avg_pos_of.{u_1, u_2} {ι : Type u_1} {κ : Type u_2} [Fintype ι] [Fintype κ]
  [DecidableEq κ] (f : ι → κ) {p : ι → ℝ} (hp : ∀ (x : ι), 0 ≤ p x) {x : ι} (hx : 0 < p x) :
  0 < ObeliskV6.Analysis.Information.Shannon.avg f p x
-/
#guard_msgs in
#check ObeliskV6.Analysis.Information.Shannon.avg_pos_of

/--
info: 'ObeliskV6.Analysis.Information.Shannon.sum_avg' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Information.Shannon.sum_avg

/--
info: ObeliskV6.Analysis.Information.Shannon.sum_avg.{u_1, u_2} {ι : Type u_1} {κ : Type u_2} [Fintype ι] [Fintype κ]
  [DecidableEq κ] (f : ι → κ) (p : ι → ℝ) : ∑ x : ι, ObeliskV6.Analysis.Information.Shannon.avg f p x = ∑ x : ι, p x
-/
#guard_msgs in
#check ObeliskV6.Analysis.Information.Shannon.sum_avg

/--
info: 'ObeliskV6.Analysis.Information.Shannon.loss_eq_ent_sub' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Information.Shannon.loss_eq_ent_sub

/--
info: ObeliskV6.Analysis.Information.Shannon.loss_eq_ent_sub.{u_1, u_2} {ι : Type u_1} {κ : Type u_2} [Fintype ι] [Fintype κ]
  [DecidableEq κ] (f : ι → κ) {p : ι → ℝ} (hp : ∀ (x : ι), 0 ≤ p x) :
  ObeliskV6.Analysis.Information.Shannon.loss f p =
    ObeliskV6.Analysis.Information.Shannon.ent (ObeliskV6.Analysis.Information.Shannon.avg f p) -
      ObeliskV6.Analysis.Information.Shannon.ent p
-/
#guard_msgs in
#check ObeliskV6.Analysis.Information.Shannon.loss_eq_ent_sub

/--
info: 'ObeliskV6.Analysis.Information.Shannon.loss_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Information.Shannon.loss_nonneg

/--
info: ObeliskV6.Analysis.Information.Shannon.loss_nonneg.{u_1, u_2} {ι : Type u_1} {κ : Type u_2} [Fintype ι] [Fintype κ]
  [DecidableEq κ] (f : ι → κ) {p : ι → ℝ} (hp : ∀ (x : ι), 0 ≤ p x) :
  0 ≤ ObeliskV6.Analysis.Information.Shannon.loss f p
-/
#guard_msgs in
#check ObeliskV6.Analysis.Information.Shannon.loss_nonneg

/--
info: 'ObeliskV6.Analysis.Information.Shannon.avg_avg_comp' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Information.Shannon.avg_avg_comp

/--
info: ObeliskV6.Analysis.Information.Shannon.avg_avg_comp.{u_1, u_2, u_3} {ι : Type u_1} {κ : Type u_2} {μ : Type u_3}
  [Fintype ι] [Fintype κ] [Fintype μ] [DecidableEq κ] [DecidableEq μ] (f : ι → κ) (g : κ → μ) (p : ι → ℝ) :
  ObeliskV6.Analysis.Information.Shannon.avg (g ∘ f) (ObeliskV6.Analysis.Information.Shannon.avg f p) =
    ObeliskV6.Analysis.Information.Shannon.avg (g ∘ f) p
-/
#guard_msgs in
#check ObeliskV6.Analysis.Information.Shannon.avg_avg_comp

/--
info: 'ObeliskV6.Analysis.Information.Shannon.loss_comp' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Information.Shannon.loss_comp

/--
info: ObeliskV6.Analysis.Information.Shannon.loss_comp.{u_1, u_2, u_3} {ι : Type u_1} {κ : Type u_2} {μ : Type u_3}
  [Fintype ι] [Fintype κ] [Fintype μ] [DecidableEq κ] [DecidableEq μ] (f : ι → κ) (g : κ → μ) {p : ι → ℝ}
  (hp : ∀ (x : ι), 0 ≤ p x) :
  ObeliskV6.Analysis.Information.Shannon.loss (g ∘ f) p =
    ObeliskV6.Analysis.Information.Shannon.loss f p +
      ObeliskV6.Analysis.Information.Shannon.loss (g ∘ f) (ObeliskV6.Analysis.Information.Shannon.avg f p)
-/
#guard_msgs in
#check ObeliskV6.Analysis.Information.Shannon.loss_comp

/--
info: 'ObeliskV6.Analysis.Information.Shannon.loss_le_comp' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Information.Shannon.loss_le_comp

/--
info: ObeliskV6.Analysis.Information.Shannon.loss_le_comp.{u_1, u_2, u_3} {ι : Type u_1} {κ : Type u_2} {μ : Type u_3}
  [Fintype ι] [Fintype κ] [Fintype μ] [DecidableEq κ] [DecidableEq μ] (f : ι → κ) (g : κ → μ) {p : ι → ℝ}
  (hp : ∀ (x : ι), 0 ≤ p x) :
  ObeliskV6.Analysis.Information.Shannon.loss f p ≤ ObeliskV6.Analysis.Information.Shannon.loss (g ∘ f) p
-/
#guard_msgs in
#check ObeliskV6.Analysis.Information.Shannon.loss_le_comp

/--
info: def ObeliskV6.Analysis.Information.Shannon.Refines.{u_1, u_2} : {ι : Type u_1} → {κ : Type u_2} → (ℕ → ι → κ) → Prop :=
fun {ι : Type u_1} {κ : Type u_2} (c : ℕ → ι → κ) => ∀ (k : ℕ), ∃ (g : κ → κ), c (k + 1) = g ∘ c k
-/
#guard_msgs in
#print ObeliskV6.Analysis.Information.Shannon.Refines

/--
info: 'ObeliskV6.Analysis.Information.Shannon.avg_avg_of_refines' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Information.Shannon.avg_avg_of_refines

/--
info: ObeliskV6.Analysis.Information.Shannon.avg_avg_of_refines.{u_1, u_2} {ι : Type u_1} [Fintype ι] {κ : Type u_2}
  [Fintype κ] [DecidableEq κ] {c : ℕ → ι → κ} (hc : ObeliskV6.Analysis.Information.Shannon.Refines c) (k : ℕ)
  (p : ι → ℝ) :
  ObeliskV6.Analysis.Information.Shannon.avg (c (k + 1)) (ObeliskV6.Analysis.Information.Shannon.avg (c k) p) =
    ObeliskV6.Analysis.Information.Shannon.avg (c (k + 1)) p
-/
#guard_msgs in
#check ObeliskV6.Analysis.Information.Shannon.avg_avg_of_refines

/--
info: 'ObeliskV6.Analysis.Information.Shannon.loss_chain' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Information.Shannon.loss_chain

/--
info: ObeliskV6.Analysis.Information.Shannon.loss_chain.{u_1, u_2} {ι : Type u_1} [Fintype ι] {κ : Type u_2} [Fintype κ]
  [DecidableEq κ] {c : ℕ → ι → κ} (hc : ObeliskV6.Analysis.Information.Shannon.Refines c) {p : ι → ℝ}
  (hp : ∀ (x : ι), 0 ≤ p x) (n : ℕ) :
  ObeliskV6.Analysis.Information.Shannon.loss (c n) p =
    ObeliskV6.Analysis.Information.Shannon.loss (c 0) p +
      ∑ k ∈ Finset.range n,
        ObeliskV6.Analysis.Information.Shannon.loss (c (k + 1)) (ObeliskV6.Analysis.Information.Shannon.avg (c k) p)
-/
#guard_msgs in
#check ObeliskV6.Analysis.Information.Shannon.loss_chain

/--
info: def ObeliskV6.Analysis.Information.Shannon.forget : Fin 2 → Unit :=
fun (x : Fin 2) => ()
-/
#guard_msgs in
#print ObeliskV6.Analysis.Information.Shannon.forget

/--
info: 'ObeliskV6.Analysis.Information.Shannon.avg_pair' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Information.Shannon.avg_pair

/--
info: ObeliskV6.Analysis.Information.Shannon.avg_pair (p : Fin 2 → ℝ) (x : Fin 2) :
  ObeliskV6.Analysis.Information.Shannon.avg ObeliskV6.Analysis.Information.Shannon.forget p x = (p 0 + p 1) / 2
-/
#guard_msgs in
#check ObeliskV6.Analysis.Information.Shannon.avg_pair

/--
info: 'ObeliskV6.Analysis.Information.Shannon.fold_loss_two' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Information.Shannon.fold_loss_two

/--
info: ObeliskV6.Analysis.Information.Shannon.fold_loss_two {p : Fin 2 → ℝ} (hp : ∀ (x : Fin 2), 0 ≤ p x)
  (h1 : p 0 + p 1 = 1) :
  ObeliskV6.Analysis.Information.Shannon.loss ObeliskV6.Analysis.Information.Shannon.forget p =
    Real.log 2 - ObeliskV6.Analysis.Information.Shannon.ent p
-/
#guard_msgs in
#check ObeliskV6.Analysis.Information.Shannon.fold_loss_two

/--
info: 'ObeliskV6.Analysis.Information.Shannon.fold_loss_point' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Information.Shannon.fold_loss_point

/--
info: ObeliskV6.Analysis.Information.Shannon.fold_loss_point :
  (ObeliskV6.Analysis.Information.Shannon.loss ObeliskV6.Analysis.Information.Shannon.forget fun (x : Fin 2) =>
      if x = 0 then 1 else 0) =
    Real.log 2
-/
#guard_msgs in
#check ObeliskV6.Analysis.Information.Shannon.fold_loss_point

/-! ## ObeliskV6.Analysis.Substrate.PairingInvariants — `ObeliskV6/Analysis/Substrate/PairingInvariants.lean` -/

/--
info: def Obelisk.Substrate.pairingField : {Θ : Type} →
  Obelisk.Substrate.MeridianDirections Obelisk.Substrate.spin3Law Θ → Obelisk.Pt ℝ Θ → Matrix (Fin 2) (Fin 2) ℝ :=
fun {Θ : Type} (μ : Obelisk.Substrate.MeridianDirections Obelisk.Substrate.spin3Law Θ) (p : Obelisk.Pt ℝ Θ) =>
  Obelisk.Substrate.pairingOp (Obelisk.Substrate.meridianField Obelisk.Substrate.spin3Law μ p)
-/
#guard_msgs in
#print Obelisk.Substrate.pairingField

/--
info: def Obelisk.Substrate.pairingDir : {Θ : Type} →
  Obelisk.Substrate.MeridianDirections Obelisk.Substrate.spin3Law Θ → Θ → Matrix (Fin 2) (Fin 2) ℝ :=
fun {Θ : Type} (μ : Obelisk.Substrate.MeridianDirections Obelisk.Substrate.spin3Law Θ) (θ : Θ) =>
  Obelisk.Substrate.pairingOp (μ.dir θ)
-/
#guard_msgs in
#print Obelisk.Substrate.pairingDir

/--
info: def Obelisk.Substrate.boundaryProjector : {Θ : Type} →
  Obelisk.Substrate.MeridianDirections Obelisk.Substrate.spin3Law Θ → Θ → Matrix (Fin 2) (Fin 2) ℝ :=
fun {Θ : Type} (μ : Obelisk.Substrate.MeridianDirections Obelisk.Substrate.spin3Law Θ) (θ : Θ) =>
  Obelisk.Substrate.pairingOp (Obelisk.Substrate.spectralIdempotent Obelisk.Substrate.spin3Law (μ.dir θ) 1)
-/
#guard_msgs in
#print Obelisk.Substrate.boundaryProjector

/--
info: 'Obelisk.Substrate.pairingField_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.pairingField_eq

/--
info: Obelisk.Substrate.pairingField_eq {Θ : Type} (μ : Obelisk.Substrate.MeridianDirections Obelisk.Substrate.spin3Law Θ)
  (p : Obelisk.Pt ℝ Θ) : Obelisk.Substrate.pairingField μ p = (1 - p.h) • 1 + p.r • Obelisk.Substrate.pairingDir μ p.θ
-/
#guard_msgs in
#check Obelisk.Substrate.pairingField_eq

/--
info: 'Obelisk.Substrate.pairingField_det' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.pairingField_det

/--
info: Obelisk.Substrate.pairingField_det {Θ : Type} (μ : Obelisk.Substrate.MeridianDirections Obelisk.Substrate.spin3Law Θ)
  (p : Obelisk.Pt ℝ Θ) : (Obelisk.Substrate.pairingField μ p).det = (1 - p.h) ^ 2 - p.r ^ 2
-/
#guard_msgs in
#check Obelisk.Substrate.pairingField_det

/--
info: 'Obelisk.Substrate.pairingField_trace' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.pairingField_trace

/--
info: Obelisk.Substrate.pairingField_trace {Θ : Type} (μ : Obelisk.Substrate.MeridianDirections Obelisk.Substrate.spin3Law Θ)
  (p : Obelisk.Pt ℝ Θ) : (Obelisk.Substrate.pairingField μ p).trace = 2 * (1 - p.h)
-/
#guard_msgs in
#check Obelisk.Substrate.pairingField_trace

/--
info: 'Obelisk.Substrate.pairingField_apex' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.pairingField_apex

/--
info: Obelisk.Substrate.pairingField_apex {Θ : Type} (μ : Obelisk.Substrate.MeridianDirections Obelisk.Substrate.spin3Law Θ)
  (θ : Θ) : Obelisk.Substrate.pairingField μ (Obelisk.apex θ) = 0
-/
#guard_msgs in
#check Obelisk.Substrate.pairingField_apex

/--
info: 'Obelisk.Substrate.inInterior_iff_det_pos' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.inInterior_iff_det_pos

/--
info: Obelisk.Substrate.inInterior_iff_det_pos {Θ : Type}
  (μ : Obelisk.Substrate.MeridianDirections Obelisk.Substrate.spin3Law Θ) (p : Obelisk.Pt ℝ Θ) (hh0 : 0 ≤ p.h)
  (hh1 : p.h < 1) (hr0 : 0 ≤ p.r) : Obelisk.InInterior p ↔ 0 < (Obelisk.Substrate.pairingField μ p).det
-/
#guard_msgs in
#check Obelisk.Substrate.inInterior_iff_det_pos

/--
info: 'Obelisk.Substrate.onLateralInterface_iff_det_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.onLateralInterface_iff_det_zero

/--
info: Obelisk.Substrate.onLateralInterface_iff_det_zero {Θ : Type}
  (μ : Obelisk.Substrate.MeridianDirections Obelisk.Substrate.spin3Law Θ) (p : Obelisk.Pt ℝ Θ) (hh0 : 0 ≤ p.h)
  (hh1 : p.h < 1) (hr0 : 0 ≤ p.r) : Obelisk.OnLateralInterface p ↔ (Obelisk.Substrate.pairingField μ p).det = 0
-/
#guard_msgs in
#check Obelisk.Substrate.onLateralInterface_iff_det_zero

/--
info: 'Obelisk.Substrate.isCell_iff_det_nonpos' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.isCell_iff_det_nonpos

/--
info: Obelisk.Substrate.isCell_iff_det_nonpos {Θ : Type}
  (μ : Obelisk.Substrate.MeridianDirections Obelisk.Substrate.spin3Law Θ) (p : Obelisk.Pt ℝ Θ) (hh1 : p.h < 1)
  (hr0 : 0 ≤ p.r) (hr1 : p.r ≤ 1) : Obelisk.IsCell p ↔ (Obelisk.Substrate.pairingField μ p).det ≤ 0
-/
#guard_msgs in
#check Obelisk.Substrate.isCell_iff_det_nonpos

/--
info: 'Obelisk.Substrate.boundaryProjector_idem' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.boundaryProjector_idem

/--
info: Obelisk.Substrate.boundaryProjector_idem {Θ : Type}
  (μ : Obelisk.Substrate.MeridianDirections Obelisk.Substrate.spin3Law Θ) (θ : Θ) :
  Obelisk.Substrate.boundaryProjector μ θ * Obelisk.Substrate.boundaryProjector μ θ =
    Obelisk.Substrate.boundaryProjector μ θ
-/
#guard_msgs in
#check Obelisk.Substrate.boundaryProjector_idem

/--
info: 'Obelisk.Substrate.boundaryProjector_trace' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.boundaryProjector_trace

/--
info: Obelisk.Substrate.boundaryProjector_trace {Θ : Type}
  (μ : Obelisk.Substrate.MeridianDirections Obelisk.Substrate.spin3Law Θ) (θ : Θ) :
  (Obelisk.Substrate.boundaryProjector μ θ).trace = 1
-/
#guard_msgs in
#check Obelisk.Substrate.boundaryProjector_trace

/--
info: 'Obelisk.Substrate.boundaryProjector_det' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.boundaryProjector_det

/--
info: Obelisk.Substrate.boundaryProjector_det {Θ : Type}
  (μ : Obelisk.Substrate.MeridianDirections Obelisk.Substrate.spin3Law Θ) (θ : Θ) :
  (Obelisk.Substrate.boundaryProjector μ θ).det = 0
-/
#guard_msgs in
#check Obelisk.Substrate.boundaryProjector_det

/--
info: 'Obelisk.Substrate.pairingField_boundary' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.pairingField_boundary

/--
info: Obelisk.Substrate.pairingField_boundary {Θ : Type}
  (μ : Obelisk.Substrate.MeridianDirections Obelisk.Substrate.spin3Law Θ) (p : Obelisk.Pt ℝ Θ)
  (hp : Obelisk.OnLateralInterface p) :
  Obelisk.Substrate.pairingField μ p = (2 * (1 - p.h)) • Obelisk.Substrate.boundaryProjector μ p.θ
-/
#guard_msgs in
#check Obelisk.Substrate.pairingField_boundary

/--
info: 'Obelisk.Substrate.pairingDir_mul_self' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.pairingDir_mul_self

/--
info: Obelisk.Substrate.pairingDir_mul_self {Θ : Type} (μ : Obelisk.Substrate.MeridianDirections Obelisk.Substrate.spin3Law Θ)
  (θ : Θ) : Obelisk.Substrate.pairingDir μ θ * Obelisk.Substrate.pairingDir μ θ = 1
-/
#guard_msgs in
#check Obelisk.Substrate.pairingDir_mul_self

/--
info: 'Obelisk.Substrate.pairingDir_trace' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.pairingDir_trace

/--
info: Obelisk.Substrate.pairingDir_trace {Θ : Type} (μ : Obelisk.Substrate.MeridianDirections Obelisk.Substrate.spin3Law Θ)
  (θ : Θ) : (Obelisk.Substrate.pairingDir μ θ).trace = 0
-/
#guard_msgs in
#check Obelisk.Substrate.pairingDir_trace

/--
info: 'Obelisk.Substrate.pairingDir_commute' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.pairingDir_commute

/--
info: Obelisk.Substrate.pairingDir_commute {Θ : Type} (μ : Obelisk.Substrate.MeridianDirections Obelisk.Substrate.spin3Law Θ)
  (p : Obelisk.Pt ℝ Θ) :
  Obelisk.Substrate.pairingDir μ p.θ * Obelisk.Substrate.pairingField μ p =
    Obelisk.Substrate.pairingField μ p * Obelisk.Substrate.pairingDir μ p.θ
-/
#guard_msgs in
#check Obelisk.Substrate.pairingDir_commute

/--
info: 'Obelisk.Substrate.pairingField_swap' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.pairingField_swap

/--
info: Obelisk.Substrate.pairingField_swap {Θ : Type} (μ : Obelisk.Substrate.MeridianDirections Obelisk.Substrate.spin3Law Θ)
  (p : Obelisk.Pt ℝ Θ) :
  Obelisk.Substrate.pairingField μ (Obelisk.swap p) =
    Obelisk.Substrate.pairingDir μ p.θ * Obelisk.Substrate.pairingField μ p
-/
#guard_msgs in
#check Obelisk.Substrate.pairingField_swap

/--
info: 'Obelisk.Substrate.pairingField_swap_jordan' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.pairingField_swap_jordan

/--
info: Obelisk.Substrate.pairingField_swap_jordan {Θ : Type}
  (μ : Obelisk.Substrate.MeridianDirections Obelisk.Substrate.spin3Law Θ) (p : Obelisk.Pt ℝ Θ) :
  Obelisk.Substrate.pairingField μ (Obelisk.swap p) =
    (1 / 2) •
      (Obelisk.Substrate.pairingDir μ p.θ * Obelisk.Substrate.pairingField μ p +
        Obelisk.Substrate.pairingField μ p * Obelisk.Substrate.pairingDir μ p.θ)
-/
#guard_msgs in
#check Obelisk.Substrate.pairingField_swap_jordan

/--
info: def Obelisk.Substrate.twoChanLine : ℝ → Obelisk.Substrate.Spin3 :=
fun (d : ℝ) => (d / 2, d / 2, 0)
-/
#guard_msgs in
#print Obelisk.Substrate.twoChanLine

/--
info: def Obelisk.Substrate.twoChanSecond : ℝ → Obelisk.Substrate.Spin3 :=
fun (d : ℝ) => (d ^ 2 / 2 - 1, d ^ 2 / 2, 0)
-/
#guard_msgs in
#print Obelisk.Substrate.twoChanSecond

/--
info: 'Obelisk.Substrate.twoChanLine_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.twoChanLine_eq

/--
info: Obelisk.Substrate.twoChanLine_eq (d : ℝ) : Obelisk.Substrate.twoChanLine d = d • Obelisk.Substrate.chanOne
-/
#guard_msgs in
#check Obelisk.Substrate.twoChanLine_eq

/--
info: 'Obelisk.Substrate.twoChanSecond_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.twoChanSecond_eq

/--
info: Obelisk.Substrate.twoChanSecond_eq (d : ℝ) :
  Obelisk.Substrate.twoChanSecond d = (d ^ 2 - 1) • Obelisk.Substrate.chanOne - Obelisk.Substrate.chanPsi
-/
#guard_msgs in
#check Obelisk.Substrate.twoChanSecond_eq

/--
info: 'Obelisk.Substrate.pairingOp_twoChanLine' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.pairingOp_twoChanLine

/--
info: Obelisk.Substrate.pairingOp_twoChanLine (d : ℝ) :
  Obelisk.Substrate.pairingOp (Obelisk.Substrate.twoChanLine d) = !![d, 0; 0, 0]
-/
#guard_msgs in
#check Obelisk.Substrate.pairingOp_twoChanLine

/--
info: 'Obelisk.Substrate.pairingOp_twoChanSecond' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.pairingOp_twoChanSecond

/--
info: Obelisk.Substrate.pairingOp_twoChanSecond (d : ℝ) :
  Obelisk.Substrate.pairingOp (Obelisk.Substrate.twoChanSecond d) = !![d ^ 2 - 1, 0; 0, -1]
-/
#guard_msgs in
#check Obelisk.Substrate.pairingOp_twoChanSecond

/--
info: 'Obelisk.Substrate.twoChanLine_sq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.twoChanLine_sq

/--
info: Obelisk.Substrate.twoChanLine_sq (d : ℝ) :
  Obelisk.Substrate.spin3Law.mul (Obelisk.Substrate.twoChanLine d) (Obelisk.Substrate.twoChanLine d) =
    Obelisk.Substrate.spin3Law.e + Obelisk.Substrate.twoChanSecond d
-/
#guard_msgs in
#check Obelisk.Substrate.twoChanLine_sq

/--
info: 'Obelisk.Substrate.twoChanLine_mul_self' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.twoChanLine_mul_self

/--
info: Obelisk.Substrate.twoChanLine_mul_self (d : ℝ) :
  Obelisk.Substrate.spin3Law.mul (Obelisk.Substrate.twoChanLine d) (Obelisk.Substrate.twoChanLine d) =
    d • Obelisk.Substrate.twoChanLine d
-/
#guard_msgs in
#check Obelisk.Substrate.twoChanLine_mul_self

/--
info: 'Obelisk.Substrate.twoChanSecond_mul_line' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.twoChanSecond_mul_line

/--
info: Obelisk.Substrate.twoChanSecond_mul_line (d : ℝ) :
  Obelisk.Substrate.spin3Law.mul (Obelisk.Substrate.twoChanSecond d) (Obelisk.Substrate.twoChanLine d) =
    (d ^ 2 - 1) • Obelisk.Substrate.twoChanLine d
-/
#guard_msgs in
#check Obelisk.Substrate.twoChanSecond_mul_line

/--
info: 'Obelisk.Substrate.twoChanLine_norm' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.twoChanLine_norm

/--
info: Obelisk.Substrate.twoChanLine_norm (d : ℝ) : Obelisk.Substrate.spin3Law.norm (Obelisk.Substrate.twoChanLine d) = 0
-/
#guard_msgs in
#check Obelisk.Substrate.twoChanLine_norm

/--
info: 'Obelisk.Substrate.twoChanSecond_norm' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.twoChanSecond_norm

/--
info: Obelisk.Substrate.twoChanSecond_norm (d : ℝ) :
  Obelisk.Substrate.spin3Law.norm (Obelisk.Substrate.twoChanSecond d) = -(d ^ 2 - 1)
-/
#guard_msgs in
#check Obelisk.Substrate.twoChanSecond_norm

/--
info: 'Obelisk.Substrate.recouplingOf_eq_axisOp' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.recouplingOf_eq_axisOp

/--
info: Obelisk.Substrate.recouplingOf_eq_axisOp (d s : ℝ) :
  Obelisk.Substrate.recouplingOf d s = Obelisk.Substrate.axisOp (1 / d) (s / d)
-/
#guard_msgs in
#check Obelisk.Substrate.recouplingOf_eq_axisOp

/--
info: 'Obelisk.Substrate.mirrorAxis_involutive' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.mirrorAxis_involutive

/--
info: Obelisk.Substrate.mirrorAxis_involutive (u v : ℝ) (h : u ^ 2 + v ^ 2 = 1) (x : Obelisk.Substrate.Spin3) :
  Obelisk.Substrate.mirrorAxis u v (Obelisk.Substrate.mirrorAxis u v x) = x
-/
#guard_msgs in
#check Obelisk.Substrate.mirrorAxis_involutive

/--
info: 'Obelisk.Substrate.mirrorAxis_mul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.mirrorAxis_mul

/--
info: Obelisk.Substrate.mirrorAxis_mul (u v : ℝ) (h : u ^ 2 + v ^ 2 = 1) (x y : Obelisk.Substrate.Spin3) :
  Obelisk.Substrate.mirrorAxis u v (Obelisk.Substrate.spin3Law.mul x y) =
    Obelisk.Substrate.spin3Law.mul (Obelisk.Substrate.mirrorAxis u v x) (Obelisk.Substrate.mirrorAxis u v y)
-/
#guard_msgs in
#check Obelisk.Substrate.mirrorAxis_mul

/--
info: def Obelisk.Substrate.mirrorAxisLin : ℝ → ℝ → Obelisk.Substrate.Spin3 →ₗ[ℝ] Obelisk.Substrate.Spin3 :=
fun (u v : ℝ) => { toFun := Obelisk.Substrate.mirrorAxis u v, map_add' := ⋯, map_smul' := ⋯ }
-/
#guard_msgs in
#print Obelisk.Substrate.mirrorAxisLin

/--
info: 'Obelisk.Substrate.recoupling_axis_unit' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.recoupling_axis_unit

/--
info: Obelisk.Substrate.recoupling_axis_unit (d s : ℝ) (hd : d ≠ 0) (hs : s ^ 2 = d ^ 2 - 1) : (1 / d) ^ 2 + (s / d) ^ 2 = 1
-/
#guard_msgs in
#check Obelisk.Substrate.recoupling_axis_unit

/--
info: def Obelisk.Substrate.twoChanRepair : (d s : ℝ) →
  d ≠ 0 → s ^ 2 = d ^ 2 - 1 → Obelisk.Substrate.Spin3 ≃ₗ[ℝ] Obelisk.Substrate.Spin3 :=
fun (d s : ℝ) (hd : d ≠ 0) (hs : s ^ 2 = d ^ 2 - 1) =>
  LinearEquiv.ofInvolutive (Obelisk.Substrate.mirrorAxisLin (1 / d) (s / d)) ⋯
-/
#guard_msgs in
#print Obelisk.Substrate.twoChanRepair

/--
info: 'Obelisk.Substrate.twoChanRepair_apply' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.twoChanRepair_apply

/--
info: Obelisk.Substrate.twoChanRepair_apply (d s : ℝ) (hd : d ≠ 0) (hs : s ^ 2 = d ^ 2 - 1) (x : Obelisk.Substrate.Spin3) :
  (Obelisk.Substrate.twoChanRepair d s hd hs : Obelisk.Substrate.Spin3 → Obelisk.Substrate.Spin3) x =
    Obelisk.Substrate.mirrorAxis (1 / d) (s / d) x
-/
#guard_msgs in
#check Obelisk.Substrate.twoChanRepair_apply

/--
info: 'Obelisk.Substrate.pairingOp_twoChanRepair' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.pairingOp_twoChanRepair

/--
info: Obelisk.Substrate.pairingOp_twoChanRepair (d s : ℝ) (hd : d ≠ 0) (hs : s ^ 2 = d ^ 2 - 1)
  (x : Obelisk.Substrate.Spin3) :
  Obelisk.Substrate.pairingOp
      ((Obelisk.Substrate.twoChanRepair d s hd hs : Obelisk.Substrate.Spin3 → Obelisk.Substrate.Spin3) x) =
    Obelisk.Substrate.recouplingOf d s * Obelisk.Substrate.pairingOp x * Obelisk.Substrate.recouplingOf d s
-/
#guard_msgs in
#check Obelisk.Substrate.pairingOp_twoChanRepair

/--
info: 'Obelisk.Substrate.twoChanRepair_isAut' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.twoChanRepair_isAut

/--
info: Obelisk.Substrate.twoChanRepair_isAut (d s : ℝ) (hd : d ≠ 0) (hs : s ^ 2 = d ^ 2 - 1) :
  Obelisk.Substrate.IsAut Obelisk.Substrate.spin3Law (Obelisk.Substrate.twoChanRepair d s hd hs)
-/
#guard_msgs in
#check Obelisk.Substrate.twoChanRepair_isAut

/--
info: 'Obelisk.Substrate.twoChanRepair_chanOne' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.twoChanRepair_chanOne

/--
info: Obelisk.Substrate.twoChanRepair_chanOne (d s : ℝ) (hd : d ≠ 0) (hs : s ^ 2 = d ^ 2 - 1) :
  (Obelisk.Substrate.twoChanRepair d s hd hs : Obelisk.Substrate.Spin3 → Obelisk.Substrate.Spin3)
      Obelisk.Substrate.chanOne =
    (1 / 2, (2 / d ^ 2 - 1) / 2, 2 * s / d ^ 2 / 2)
-/
#guard_msgs in
#check Obelisk.Substrate.twoChanRepair_chanOne

/--
info: 'Obelisk.Substrate.twoChanRepair_chanPsi' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.twoChanRepair_chanPsi

/--
info: Obelisk.Substrate.twoChanRepair_chanPsi (d s : ℝ) (hd : d ≠ 0) (hs : s ^ 2 = d ^ 2 - 1) :
  (Obelisk.Substrate.twoChanRepair d s hd hs : Obelisk.Substrate.Spin3 → Obelisk.Substrate.Spin3)
      Obelisk.Substrate.chanPsi =
    (1 / 2, -(2 / d ^ 2 - 1) / 2, -(2 * s / d ^ 2) / 2)
-/
#guard_msgs in
#check Obelisk.Substrate.twoChanRepair_chanPsi

/--
info: 'Obelisk.Substrate.twoChan_axis_unit' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.twoChan_axis_unit

/--
info: Obelisk.Substrate.twoChan_axis_unit (d s : ℝ) (hd : d ≠ 0) (hs : s ^ 2 = d ^ 2 - 1) :
  (2 / d ^ 2 - 1) ^ 2 + (2 * s / d ^ 2) ^ 2 = 1
-/
#guard_msgs in
#check Obelisk.Substrate.twoChan_axis_unit

/--
info: 'Obelisk.Substrate.mirrorAxis_eq_repair_conj' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.mirrorAxis_eq_repair_conj

/--
info: Obelisk.Substrate.mirrorAxis_eq_repair_conj (d s : ℝ) (hd : d ≠ 0) (hs : s ^ 2 = d ^ 2 - 1)
  (x : Obelisk.Substrate.Spin3) :
  Obelisk.Substrate.mirrorAxis (2 / d ^ 2 - 1) (2 * s / d ^ 2) x =
    (Obelisk.Substrate.twoChanRepair d s hd hs : Obelisk.Substrate.Spin3 → Obelisk.Substrate.Spin3)
      (Obelisk.Substrate.mirrorOne
        ((Obelisk.Substrate.twoChanRepair d s hd hs : Obelisk.Substrate.Spin3 → Obelisk.Substrate.Spin3) x))
-/
#guard_msgs in
#check Obelisk.Substrate.mirrorAxis_eq_repair_conj

/--
info: 'Obelisk.Substrate.two_rootHalf_sq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.two_rootHalf_sq

/--
info: Obelisk.Substrate.two_rootHalf_sq : (2 * Obelisk.Substrate.rootHalf) ^ 2 = 2
-/
#guard_msgs in
#check Obelisk.Substrate.two_rootHalf_sq

/--
info: 'Obelisk.Substrate.twoChanLine_ising' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.twoChanLine_ising

/--
info: Obelisk.Substrate.twoChanLine_ising :
  Obelisk.Substrate.twoChanLine (2 * Obelisk.Substrate.rootHalf) = Obelisk.Substrate.isingElt ObeliskV6.Fusion.Ising.L.N
-/
#guard_msgs in
#check Obelisk.Substrate.twoChanLine_ising

/--
info: 'Obelisk.Substrate.twoChanSecond_ising' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.twoChanSecond_ising

/--
info: Obelisk.Substrate.twoChanSecond_ising :
  Obelisk.Substrate.twoChanSecond (2 * Obelisk.Substrate.rootHalf) =
    Obelisk.Substrate.isingElt ObeliskV6.Fusion.Ising.L.eta
-/
#guard_msgs in
#check Obelisk.Substrate.twoChanSecond_ising

/--
info: 'Obelisk.Substrate.inv_two_rootHalf' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.inv_two_rootHalf

/--
info: Obelisk.Substrate.inv_two_rootHalf : 1 / (2 * Obelisk.Substrate.rootHalf) = Obelisk.Substrate.rootHalf
-/
#guard_msgs in
#check Obelisk.Substrate.inv_two_rootHalf

/--
info: 'Obelisk.Substrate.recouplingOf_ising' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.recouplingOf_ising

/--
info: Obelisk.Substrate.recouplingOf_ising :
  Obelisk.Substrate.recouplingOf (2 * Obelisk.Substrate.rootHalf) 1 = Obelisk.Substrate.recoupling
-/
#guard_msgs in
#check Obelisk.Substrate.recouplingOf_ising

/--
info: 'Obelisk.Substrate.twoChanRepair_ising' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.twoChanRepair_ising

/--
info: Obelisk.Substrate.twoChanRepair_ising (hd : 2 * Obelisk.Substrate.rootHalf ≠ 0)
  (hs : 1 ^ 2 = (2 * Obelisk.Substrate.rootHalf) ^ 2 - 1) (x : Obelisk.Substrate.Spin3) :
  (Obelisk.Substrate.twoChanRepair (2 * Obelisk.Substrate.rootHalf) 1 hd hs :
        Obelisk.Substrate.Spin3 → Obelisk.Substrate.Spin3)
      x =
    (Obelisk.Substrate.repair : Obelisk.Substrate.Spin3 → Obelisk.Substrate.Spin3) x
-/
#guard_msgs in
#check Obelisk.Substrate.twoChanRepair_ising

/--
info: def Obelisk.Substrate.twoChanDim : ℕ → ℝ :=
fun (n : ℕ) => 2 * Real.cos (Real.pi / (↑n : ℝ))
-/
#guard_msgs in
#print Obelisk.Substrate.twoChanDim

/--
info: 'Obelisk.Substrate.twoChanDim_sq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.twoChanDim_sq

/--
info: Obelisk.Substrate.twoChanDim_sq (n : ℕ) : Obelisk.Substrate.twoChanDim n ^ 2 = 2 + 2 * Real.cos (2 * Real.pi / (↑n : ℝ))
-/
#guard_msgs in
#check Obelisk.Substrate.twoChanDim_sq

/--
info: 'Obelisk.Substrate.twoChanDim_pos' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.twoChanDim_pos

/--
info: Obelisk.Substrate.twoChanDim_pos (n : ℕ) (hn : 3 ≤ n) : 0 < Obelisk.Substrate.twoChanDim n
-/
#guard_msgs in
#check Obelisk.Substrate.twoChanDim_pos

/--
info: 'Obelisk.Substrate.twoChanDim_exists_s' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.twoChanDim_exists_s

/--
info: Obelisk.Substrate.twoChanDim_exists_s (n : ℕ) (hn : 3 ≤ n) :
  ∃ (s : ℝ), 0 ≤ s ∧ s ^ 2 = Obelisk.Substrate.twoChanDim n ^ 2 - 1
-/
#guard_msgs in
#check Obelisk.Substrate.twoChanDim_exists_s

/--
info: 'Obelisk.Substrate.twoChanDim_four' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.twoChanDim_four

/--
info: Obelisk.Substrate.twoChanDim_four : Obelisk.Substrate.twoChanDim 4 ^ 2 = 2
-/
#guard_msgs in
#check Obelisk.Substrate.twoChanDim_four

/--
info: 'Obelisk.Substrate.twoChanAxis_cos' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.twoChanAxis_cos

/--
info: Obelisk.Substrate.twoChanAxis_cos (n : ℕ) (hn : 3 ≤ n) :
  (2 / Obelisk.Substrate.twoChanDim n ^ 2 - 1) * (1 + Real.cos (2 * Real.pi / (↑n : ℝ))) =
    -Real.cos (2 * Real.pi / (↑n : ℝ))
-/
#guard_msgs in
#check Obelisk.Substrate.twoChanAxis_cos

/--
info: 'Obelisk.Substrate.twoChanAxis_not_rational' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.twoChanAxis_not_rational

/--
info: Obelisk.Substrate.twoChanAxis_not_rational (n : ℕ) (hn : 5 ≤ n) (h6 : n ≠ 6) (h10 : n ≠ 10) (a b : ℕ) (hb : 0 < b) :
  2 / Obelisk.Substrate.twoChanDim n ^ 2 - 1 ≠ Real.cos (Real.pi * (↑a : ℝ) / (↑b : ℝ))
-/
#guard_msgs in
#check Obelisk.Substrate.twoChanAxis_not_rational

/--
info: 'Obelisk.Substrate.twoChanAxis_not_rational_all' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.twoChanAxis_not_rational_all

/--
info: Obelisk.Substrate.twoChanAxis_not_rational_all (n : ℕ) (hn : 5 ≤ n) (a b : ℕ) (hb : 0 < b) :
  2 / Obelisk.Substrate.twoChanDim n ^ 2 - 1 ≠ Real.cos (Real.pi * (↑a : ℝ) / (↑b : ℝ))
-/
#guard_msgs in
#check Obelisk.Substrate.twoChanAxis_not_rational_all

/--
info: 'Obelisk.Substrate.twoChanDim_pairRotation_iterate_ne_id' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.twoChanDim_pairRotation_iterate_ne_id

/--
info: Obelisk.Substrate.twoChanDim_pairRotation_iterate_ne_id (n : ℕ) (hn : 5 ≤ n) (s : ℝ)
  (hs : s ^ 2 = Obelisk.Substrate.twoChanDim n ^ 2 - 1) (k : ℕ) (hk : 0 < k) :
  (Obelisk.Substrate.pairRotation (2 / Obelisk.Substrate.twoChanDim n ^ 2 - 1)
        (2 * s / Obelisk.Substrate.twoChanDim n ^ 2))^[k] ≠
    id
-/
#guard_msgs in
#check Obelisk.Substrate.twoChanDim_pairRotation_iterate_ne_id

/-! ## ObeliskV6.Analysis.Substrate.BoundarySymmetryAverage — `ObeliskV6/Analysis/Substrate/BoundarySymmetryAverage.lean` -/

/--
info: def Obelisk.Substrate.coordForm.{u_1} : {E : Type u_1} →
  [inst : AddCommGroup E] → [inst_1 : Module ℝ E] → [FiniteDimensional ℝ E] → LinearMap.BilinForm ℝ E :=
fun {E : Type u_1} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E] =>
  LinearMap.mk₂ ℝ
    (fun (u v : E) =>
      ∑ i : Fin (Module.finrank ℝ E),
        (((Module.finBasis ℝ E).repr : E → Fin (Module.finrank ℝ E) →₀ ℝ) u : Fin (Module.finrank ℝ E) → ℝ) i *
          (((Module.finBasis ℝ E).repr : E → Fin (Module.finrank ℝ E) →₀ ℝ) v : Fin (Module.finrank ℝ E) → ℝ) i)
    ⋯ ⋯ ⋯ ⋯
-/
#guard_msgs in
#print Obelisk.Substrate.coordForm

/--
info: 'Obelisk.Substrate.coordForm_apply' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.coordForm_apply

/--
info: Obelisk.Substrate.coordForm_apply.{u_1} {E : Type u_1} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E] (u v : E) :
  ((Obelisk.Substrate.coordForm : E → E →ₗ[ℝ] ℝ) u : E → ℝ) v =
    ∑ i : Fin (Module.finrank ℝ E),
      (((Module.finBasis ℝ E).repr : E → Fin (Module.finrank ℝ E) →₀ ℝ) u : Fin (Module.finrank ℝ E) → ℝ) i *
        (((Module.finBasis ℝ E).repr : E → Fin (Module.finrank ℝ E) →₀ ℝ) v : Fin (Module.finrank ℝ E) → ℝ) i
-/
#guard_msgs in
#check Obelisk.Substrate.coordForm_apply

/--
info: 'Obelisk.Substrate.coordForm_symm' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.coordForm_symm

/--
info: Obelisk.Substrate.coordForm_symm.{u_1} {E : Type u_1} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E] (u v : E) :
  ((Obelisk.Substrate.coordForm : E → E →ₗ[ℝ] ℝ) u : E → ℝ) v =
    ((Obelisk.Substrate.coordForm : E → E →ₗ[ℝ] ℝ) v : E → ℝ) u
-/
#guard_msgs in
#check Obelisk.Substrate.coordForm_symm

/--
info: 'Obelisk.Substrate.coordForm_pos' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.coordForm_pos

/--
info: Obelisk.Substrate.coordForm_pos.{u_1} {E : Type u_1} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E] (u : E)
  (hu : u ≠ 0) : 0 < ((Obelisk.Substrate.coordForm : E → E →ₗ[ℝ] ℝ) u : E → ℝ) u
-/
#guard_msgs in
#check Obelisk.Substrate.coordForm_pos

/--
info: def Obelisk.Substrate.avgForm.{u_1} : {E : Type u_1} →
  [inst : AddCommGroup E] →
    [inst_1 : Module ℝ E] →
      (G : Subgroup (E ≃ₗ[ℝ] E)) → [Fintype ↥G] → LinearMap.BilinForm ℝ E → LinearMap.BilinForm ℝ E :=
fun {E : Type u_1} [AddCommGroup E] [Module ℝ E] (G : Subgroup (E ≃ₗ[ℝ] E)) [Fintype ↥G]
    (B : LinearMap.BilinForm ℝ E) =>
  ∑ g : ↥G, LinearMap.compl₁₂ B (↑(↑g : E ≃ₗ[ℝ] E) : E →ₗ[ℝ] E) (↑(↑g : E ≃ₗ[ℝ] E) : E →ₗ[ℝ] E)
-/
#guard_msgs in
#print Obelisk.Substrate.avgForm

/--
info: 'Obelisk.Substrate.avgForm_apply' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.avgForm_apply

/--
info: Obelisk.Substrate.avgForm_apply.{u_1} {E : Type u_1} [AddCommGroup E] [Module ℝ E] (G : Subgroup (E ≃ₗ[ℝ] E))
  [Fintype ↥G] (B : LinearMap.BilinForm ℝ E) (u v : E) :
  ((Obelisk.Substrate.avgForm G B : E → E →ₗ[ℝ] ℝ) u : E → ℝ) v =
    ∑ g : ↥G, ((B : E → E →ₗ[ℝ] ℝ) (((↑g : E ≃ₗ[ℝ] E) : E → E) u) : E → ℝ) (((↑g : E ≃ₗ[ℝ] E) : E → E) v)
-/
#guard_msgs in
#check Obelisk.Substrate.avgForm_apply

/--
info: 'Obelisk.Substrate.avgForm_invariant' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.avgForm_invariant

/--
info: Obelisk.Substrate.avgForm_invariant.{u_1} {E : Type u_1} [AddCommGroup E] [Module ℝ E] (G : Subgroup (E ≃ₗ[ℝ] E))
  [Fintype ↥G] (B : LinearMap.BilinForm ℝ E) (h : E ≃ₗ[ℝ] E) (hh : h ∈ G) (u v : E) :
  ((Obelisk.Substrate.avgForm G B : E → E →ₗ[ℝ] ℝ) ((h : E → E) u) : E → ℝ) ((h : E → E) v) =
    ((Obelisk.Substrate.avgForm G B : E → E →ₗ[ℝ] ℝ) u : E → ℝ) v
-/
#guard_msgs in
#check Obelisk.Substrate.avgForm_invariant

/--
info: 'Obelisk.Substrate.avgForm_symm' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.avgForm_symm

/--
info: Obelisk.Substrate.avgForm_symm.{u_1} {E : Type u_1} [AddCommGroup E] [Module ℝ E] (G : Subgroup (E ≃ₗ[ℝ] E))
  [Fintype ↥G] (B : LinearMap.BilinForm ℝ E)
  (hB : ∀ (u v : E), ((B : E → E →ₗ[ℝ] ℝ) u : E → ℝ) v = ((B : E → E →ₗ[ℝ] ℝ) v : E → ℝ) u) (u v : E) :
  ((Obelisk.Substrate.avgForm G B : E → E →ₗ[ℝ] ℝ) u : E → ℝ) v =
    ((Obelisk.Substrate.avgForm G B : E → E →ₗ[ℝ] ℝ) v : E → ℝ) u
-/
#guard_msgs in
#check Obelisk.Substrate.avgForm_symm

/--
info: 'Obelisk.Substrate.avgForm_pos' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.avgForm_pos

/--
info: Obelisk.Substrate.avgForm_pos.{u_1} {E : Type u_1} [AddCommGroup E] [Module ℝ E] (G : Subgroup (E ≃ₗ[ℝ] E)) [Fintype ↥G]
  (B : LinearMap.BilinForm ℝ E) (hB : ∀ (u : E), u ≠ 0 → 0 < ((B : E → E →ₗ[ℝ] ℝ) u : E → ℝ) u) (u : E) (hu : u ≠ 0) :
  0 < ((Obelisk.Substrate.avgForm G B : E → E →ₗ[ℝ] ℝ) u : E → ℝ) u
-/
#guard_msgs in
#check Obelisk.Substrate.avgForm_pos

/--
info: 'Obelisk.Substrate.exists_invariant_form_of_finite' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.exists_invariant_form_of_finite

/--
info: Obelisk.Substrate.exists_invariant_form_of_finite.{u_1} {E : Type u_1} [AddCommGroup E] [Module ℝ E]
  (G : Subgroup (E ≃ₗ[ℝ] E)) [Fintype ↥G] [FiniteDimensional ℝ E] :
  ∃ (B : LinearMap.BilinForm ℝ E),
    (∀ (u v : E), ((B : E → E →ₗ[ℝ] ℝ) u : E → ℝ) v = ((B : E → E →ₗ[ℝ] ℝ) v : E → ℝ) u) ∧
      (∀ (u : E), u ≠ 0 → 0 < ((B : E → E →ₗ[ℝ] ℝ) u : E → ℝ) u) ∧
        ∀ g ∈ G,
          ∀ (u v : E), ((B : E → E →ₗ[ℝ] ℝ) ((g : E → E) u) : E → ℝ) ((g : E → E) v) = ((B : E → E →ₗ[ℝ] ℝ) u : E → ℝ) v
-/
#guard_msgs in
#check Obelisk.Substrate.exists_invariant_form_of_finite

/--
info: def Obelisk.Substrate.haarIntegrand.{u_1, u_2} : {E : Type u_1} →
  [inst : AddCommGroup E] →
    [inst_1 : Module ℝ E] →
      {G : Type u_2} → [inst_2 : Group G] → (G →* E →ₗ[ℝ] E) → LinearMap.BilinForm ℝ E → E → E → G → ℝ :=
fun {E : Type u_1} [AddCommGroup E] [Module ℝ E] {G : Type u_2} [Group G] (ρ : G →* E →ₗ[ℝ] E)
    (B : LinearMap.BilinForm ℝ E) (u v : E) (g : G) =>
  ((B : E → E →ₗ[ℝ] ℝ) (((ρ : G → E →ₗ[ℝ] E) g⁻¹ : E → E) u) : E → ℝ) (((ρ : G → E →ₗ[ℝ] E) g⁻¹ : E → E) v)
-/
#guard_msgs in
#print Obelisk.Substrate.haarIntegrand

/--
info: 'Obelisk.Substrate.haarIntegrand_continuous' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.haarIntegrand_continuous

/--
info: Obelisk.Substrate.haarIntegrand_continuous.{u_1, u_2} {E : Type u_1} [AddCommGroup E] [Module ℝ E] {G : Type u_2}
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G] (ρ : G →* E →ₗ[ℝ] E) (B : LinearMap.BilinForm ℝ E)
  (hcont :
    ∀ (u v : E),
      Continuous fun (g : G) =>
        ((B : E → E →ₗ[ℝ] ℝ) (((ρ : G → E →ₗ[ℝ] E) g : E → E) u) : E → ℝ) (((ρ : G → E →ₗ[ℝ] E) g : E → E) v))
  (u v : E) : Continuous (Obelisk.Substrate.haarIntegrand ρ B u v)
-/
#guard_msgs in
#check Obelisk.Substrate.haarIntegrand_continuous

/--
info: 'Obelisk.Substrate.haarIntegrand_integrable' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.haarIntegrand_integrable

/--
info: Obelisk.Substrate.haarIntegrand_integrable.{u_1, u_2} {E : Type u_1} [AddCommGroup E] [Module ℝ E] {G : Type u_2}
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [MeasurableSpace G] [BorelSpace G]
  (ρ : G →* E →ₗ[ℝ] E) (B : LinearMap.BilinForm ℝ E)
  (hcont :
    ∀ (u v : E),
      Continuous fun (g : G) =>
        ((B : E → E →ₗ[ℝ] ℝ) (((ρ : G → E →ₗ[ℝ] E) g : E → E) u) : E → ℝ) (((ρ : G → E →ₗ[ℝ] E) g : E → E) v))
  (u v : E) : MeasureTheory.Integrable (Obelisk.Substrate.haarIntegrand ρ B u v) MeasureTheory.Measure.haar
-/
#guard_msgs in
#check Obelisk.Substrate.haarIntegrand_integrable

/--
info: def Obelisk.Substrate.haarForm.{u_1, u_2} : {E : Type u_1} →
  [inst : AddCommGroup E] →
    [inst_1 : Module ℝ E] →
      {G : Type u_2} →
        [inst_2 : Group G] →
          [inst_3 : TopologicalSpace G] →
            [IsTopologicalGroup G] →
              [CompactSpace G] →
                [T2Space G] →
                  [inst_7 : MeasurableSpace G] →
                    [BorelSpace G] →
                      (ρ : G →* E →ₗ[ℝ] E) →
                        (B : LinearMap.BilinForm ℝ E) →
                          (∀ (u v : E),
                              Continuous fun (g : G) =>
                                ((B : E → E →ₗ[ℝ] ℝ) (((ρ : G → E →ₗ[ℝ] E) g : E → E) u) : E → ℝ)
                                  (((ρ : G → E →ₗ[ℝ] E) g : E → E) v)) →
                            LinearMap.BilinForm ℝ E :=
fun {E : Type u_1} [AddCommGroup E] [Module ℝ E] {G : Type u_2} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [MeasurableSpace G] [BorelSpace G] (ρ : G →* E →ₗ[ℝ] E) (B : LinearMap.BilinForm ℝ E)
    (hcont :
      ∀ (u v : E),
        Continuous fun (g : G) =>
          ((B : E → E →ₗ[ℝ] ℝ) (((ρ : G → E →ₗ[ℝ] E) g : E → E) u) : E → ℝ) (((ρ : G → E →ₗ[ℝ] E) g : E → E) v)) =>
  LinearMap.mk₂ ℝ (fun (u v : E) => ∫ (g : G), Obelisk.Substrate.haarIntegrand ρ B u v g ∂MeasureTheory.Measure.haar) ⋯
    ⋯ ⋯ ⋯
-/
#guard_msgs in
#print Obelisk.Substrate.haarForm

/--
info: 'Obelisk.Substrate.haarForm_apply' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.haarForm_apply

/--
info: Obelisk.Substrate.haarForm_apply.{u_1, u_2} {E : Type u_1} [AddCommGroup E] [Module ℝ E] {G : Type u_2} [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [MeasurableSpace G] [BorelSpace G]
  (ρ : G →* E →ₗ[ℝ] E) (B : LinearMap.BilinForm ℝ E)
  (hcont :
    ∀ (u v : E),
      Continuous fun (g : G) =>
        ((B : E → E →ₗ[ℝ] ℝ) (((ρ : G → E →ₗ[ℝ] E) g : E → E) u) : E → ℝ) (((ρ : G → E →ₗ[ℝ] E) g : E → E) v))
  (u v : E) :
  ((Obelisk.Substrate.haarForm ρ B hcont : E → E →ₗ[ℝ] ℝ) u : E → ℝ) v =
    ∫ (g : G), Obelisk.Substrate.haarIntegrand ρ B u v g ∂MeasureTheory.Measure.haar
-/
#guard_msgs in
#check Obelisk.Substrate.haarForm_apply

/--
info: 'Obelisk.Substrate.haarForm_invariant' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.haarForm_invariant

/--
info: Obelisk.Substrate.haarForm_invariant.{u_1, u_2} {E : Type u_1} [AddCommGroup E] [Module ℝ E] {G : Type u_2} [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [MeasurableSpace G] [BorelSpace G]
  (ρ : G →* E →ₗ[ℝ] E) (B : LinearMap.BilinForm ℝ E)
  (hcont :
    ∀ (u v : E),
      Continuous fun (g : G) =>
        ((B : E → E →ₗ[ℝ] ℝ) (((ρ : G → E →ₗ[ℝ] E) g : E → E) u) : E → ℝ) (((ρ : G → E →ₗ[ℝ] E) g : E → E) v))
  (h : G) (u v : E) :
  ((Obelisk.Substrate.haarForm ρ B hcont : E → E →ₗ[ℝ] ℝ) (((ρ : G → E →ₗ[ℝ] E) h : E → E) u) : E → ℝ)
      (((ρ : G → E →ₗ[ℝ] E) h : E → E) v) =
    ((Obelisk.Substrate.haarForm ρ B hcont : E → E →ₗ[ℝ] ℝ) u : E → ℝ) v
-/
#guard_msgs in
#check Obelisk.Substrate.haarForm_invariant

/--
info: 'Obelisk.Substrate.haarForm_symm' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.haarForm_symm

/--
info: Obelisk.Substrate.haarForm_symm.{u_1, u_2} {E : Type u_1} [AddCommGroup E] [Module ℝ E] {G : Type u_2} [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [MeasurableSpace G] [BorelSpace G]
  (ρ : G →* E →ₗ[ℝ] E) (B : LinearMap.BilinForm ℝ E)
  (hcont :
    ∀ (u v : E),
      Continuous fun (g : G) =>
        ((B : E → E →ₗ[ℝ] ℝ) (((ρ : G → E →ₗ[ℝ] E) g : E → E) u) : E → ℝ) (((ρ : G → E →ₗ[ℝ] E) g : E → E) v))
  (hB : ∀ (u v : E), ((B : E → E →ₗ[ℝ] ℝ) u : E → ℝ) v = ((B : E → E →ₗ[ℝ] ℝ) v : E → ℝ) u) (u v : E) :
  ((Obelisk.Substrate.haarForm ρ B hcont : E → E →ₗ[ℝ] ℝ) u : E → ℝ) v =
    ((Obelisk.Substrate.haarForm ρ B hcont : E → E →ₗ[ℝ] ℝ) v : E → ℝ) u
-/
#guard_msgs in
#check Obelisk.Substrate.haarForm_symm

/--
info: 'Obelisk.Substrate.haarForm_pos' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.haarForm_pos

/--
info: Obelisk.Substrate.haarForm_pos.{u_1, u_2} {E : Type u_1} [AddCommGroup E] [Module ℝ E] {G : Type u_2} [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [MeasurableSpace G] [BorelSpace G]
  (ρ : G →* E →ₗ[ℝ] E) (B : LinearMap.BilinForm ℝ E)
  (hcont :
    ∀ (u v : E),
      Continuous fun (g : G) =>
        ((B : E → E →ₗ[ℝ] ℝ) (((ρ : G → E →ₗ[ℝ] E) g : E → E) u) : E → ℝ) (((ρ : G → E →ₗ[ℝ] E) g : E → E) v))
  (hB : ∀ (u : E), u ≠ 0 → 0 < ((B : E → E →ₗ[ℝ] ℝ) u : E → ℝ) u) (u : E) (hu : u ≠ 0) :
  0 < ((Obelisk.Substrate.haarForm ρ B hcont : E → E →ₗ[ℝ] ℝ) u : E → ℝ) u
-/
#guard_msgs in
#check Obelisk.Substrate.haarForm_pos

/--
info: 'Obelisk.Substrate.exists_invariant_form_of_compact' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.exists_invariant_form_of_compact

/--
info: Obelisk.Substrate.exists_invariant_form_of_compact.{u_1, u_2} {E : Type u_1} [AddCommGroup E] [Module ℝ E]
  {G : Type u_2} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [MeasurableSpace G]
  [BorelSpace G] (ρ : G →* E →ₗ[ℝ] E) [FiniteDimensional ℝ E]
  (hρ : ∀ (f : E →ₗ[ℝ] ℝ) (u : E), Continuous fun (g : G) => (f : E → ℝ) (((ρ : G → E →ₗ[ℝ] E) g : E → E) u)) :
  ∃ (B : LinearMap.BilinForm ℝ E),
    (∀ (u v : E), ((B : E → E →ₗ[ℝ] ℝ) u : E → ℝ) v = ((B : E → E →ₗ[ℝ] ℝ) v : E → ℝ) u) ∧
      (∀ (u : E), u ≠ 0 → 0 < ((B : E → E →ₗ[ℝ] ℝ) u : E → ℝ) u) ∧
        ∀ (g : G) (u v : E),
          ((B : E → E →ₗ[ℝ] ℝ) (((ρ : G → E →ₗ[ℝ] E) g : E → E) u) : E → ℝ) (((ρ : G → E →ₗ[ℝ] E) g : E → E) v) =
            ((B : E → E →ₗ[ℝ] ℝ) u : E → ℝ) v
-/
#guard_msgs in
#check Obelisk.Substrate.exists_invariant_form_of_compact

/--
info: def Obelisk.Substrate.formLaw.{u_1} : {V : Type u_1} →
  [inst : AddCommGroup V] →
    [inst_1 : Module ℝ V] →
      (B : LinearMap.BilinForm ℝ V) →
        (∀ (u v : V), ((B : V → V →ₗ[ℝ] ℝ) u : V → ℝ) v = ((B : V → V →ₗ[ℝ] ℝ) v : V → ℝ) u) →
          Obelisk.Substrate.QuadraticLaw (ℝ × V) :=
fun {V : Type u_1} [AddCommGroup V] [Module ℝ V] (B : LinearMap.BilinForm ℝ V)
    (hB : ∀ (u v : V), ((B : V → V →ₗ[ℝ] ℝ) u : V → ℝ) v = ((B : V → V →ₗ[ℝ] ℝ) v : V → ℝ) u) =>
  { mul := fun (x y : ℝ × V) => (x.1 * y.1 + ((B : V → V →ₗ[ℝ] ℝ) x.2 : V → ℝ) y.2, x.1 • y.2 + y.1 • x.2), e := (1, 0),
    mul_e := ⋯, mul_comm := ⋯, mul_add := ⋯, mul_smul := ⋯, trace := LinearMap.fst ℝ ℝ V, trace_e := ⋯,
    norm := fun (x : ℝ × V) => x.1 ^ 2 - ((B : V → V →ₗ[ℝ] ℝ) x.2 : V → ℝ) x.2, square := ⋯ }
-/
#guard_msgs in
#print Obelisk.Substrate.formLaw

/--
info: 'Obelisk.Substrate.gauge_sq_eq_const_mul_form' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.gauge_sq_eq_const_mul_form

/--
info: Obelisk.Substrate.gauge_sq_eq_const_mul_form.{u_1} {V : Type u_1} [AddCommGroup V] [Module ℝ V] (N : V → ℝ)
  (hhom : ∀ (t : ℝ) (u : V), 0 ≤ t → N (t • u) = t * N u) (hpos : ∀ (u : V), u ≠ 0 → 0 < N u)
  (B : LinearMap.BilinForm ℝ V) (hBpos : ∀ (u : V), u ≠ 0 → 0 < ((B : V → V →ₗ[ℝ] ℝ) u : V → ℝ) u) (G : Set (V →ₗ[ℝ] V))
  (hinv :
    ∀ g ∈ G,
      ∀ (u : V), ((B : V → V →ₗ[ℝ] ℝ) ((g : V → V) u) : V → ℝ) ((g : V → V) u) = ((B : V → V →ₗ[ℝ] ℝ) u : V → ℝ) u)
  (htrans : ∀ (u v : V), N u = 1 → N v = 1 → ∃ g ∈ G, (g : V → V) u = v) :
  ∃ (c : ℝ), 0 < c ∧ ∀ (u : V), N u ^ 2 = c * ((B : V → V →ₗ[ℝ] ℝ) u : V → ℝ) u
-/
#guard_msgs in
#check Obelisk.Substrate.gauge_sq_eq_const_mul_form

/--
info: 'Obelisk.Substrate.exists_quadraticLaw_of_transitive_form_isometries' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.exists_quadraticLaw_of_transitive_form_isometries

/--
info: Obelisk.Substrate.exists_quadraticLaw_of_transitive_form_isometries.{u_1} {V : Type u_1} [AddCommGroup V] [Module ℝ V]
  (N : V → ℝ) (hhom : ∀ (t : ℝ) (u : V), 0 ≤ t → N (t • u) = t * N u) (hpos : ∀ (u : V), u ≠ 0 → 0 < N u)
  (B : LinearMap.BilinForm ℝ V)
  (hBsymm : ∀ (u v : V), ((B : V → V →ₗ[ℝ] ℝ) u : V → ℝ) v = ((B : V → V →ₗ[ℝ] ℝ) v : V → ℝ) u)
  (hBpos : ∀ (u : V), u ≠ 0 → 0 < ((B : V → V →ₗ[ℝ] ℝ) u : V → ℝ) u) (G : Set (V →ₗ[ℝ] V))
  (hinv :
    ∀ g ∈ G,
      ∀ (u : V), ((B : V → V →ₗ[ℝ] ℝ) ((g : V → V) u) : V → ℝ) ((g : V → V) u) = ((B : V → V →ₗ[ℝ] ℝ) u : V → ℝ) u)
  (htrans : ∀ (u v : V), N u = 1 → N v = 1 → ∃ g ∈ G, (g : V → V) u = v) :
  ∃ (J : Obelisk.Substrate.QuadraticLaw (ℝ × V)),
    J.e = (1, 0) ∧ ∀ (x : ℝ × V), J.mul x x = (x.1 ^ 2 + N x.2 ^ 2, (2 * x.1) • x.2)
-/
#guard_msgs in
#check Obelisk.Substrate.exists_quadraticLaw_of_transitive_form_isometries

/--
info: 'Obelisk.Substrate.exists_quadraticLaw_of_transitive_finite_group' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.exists_quadraticLaw_of_transitive_finite_group

/--
info: Obelisk.Substrate.exists_quadraticLaw_of_transitive_finite_group.{u_1} {V : Type u_1} [AddCommGroup V] [Module ℝ V]
  [FiniteDimensional ℝ V] (N : V → ℝ) (hhom : ∀ (t : ℝ) (u : V), 0 ≤ t → N (t • u) = t * N u)
  (hpos : ∀ (u : V), u ≠ 0 → 0 < N u) (G : Subgroup (V ≃ₗ[ℝ] V)) [Fintype ↥G]
  (htrans : ∀ (u v : V), N u = 1 → N v = 1 → ∃ g ∈ G, (g : V → V) u = v) :
  ∃ (J : Obelisk.Substrate.QuadraticLaw (ℝ × V)),
    J.e = (1, 0) ∧ ∀ (x : ℝ × V), J.mul x x = (x.1 ^ 2 + N x.2 ^ 2, (2 * x.1) • x.2)
-/
#guard_msgs in
#check Obelisk.Substrate.exists_quadraticLaw_of_transitive_finite_group

/--
info: 'Obelisk.Substrate.exists_quadraticLaw_of_transitive_compact_group' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.exists_quadraticLaw_of_transitive_compact_group

/--
info: Obelisk.Substrate.exists_quadraticLaw_of_transitive_compact_group.{u_1, u_2} {V : Type u_1} [AddCommGroup V]
  [Module ℝ V] [FiniteDimensional ℝ V] (N : V → ℝ) (hhom : ∀ (t : ℝ) (u : V), 0 ≤ t → N (t • u) = t * N u)
  (hpos : ∀ (u : V), u ≠ 0 → 0 < N u) {G : Type u_2} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [MeasurableSpace G] [BorelSpace G] (ρ : G →* V →ₗ[ℝ] V)
  (hρ : ∀ (f : V →ₗ[ℝ] ℝ) (u : V), Continuous fun (g : G) => (f : V → ℝ) (((ρ : G → V →ₗ[ℝ] V) g : V → V) u))
  (htrans : ∀ (u v : V), N u = 1 → N v = 1 → ∃ (g : G), ((ρ : G → V →ₗ[ℝ] V) g : V → V) u = v) :
  ∃ (J : Obelisk.Substrate.QuadraticLaw (ℝ × V)),
    J.e = (1, 0) ∧ ∀ (x : ℝ × V), J.mul x x = (x.1 ^ 2 + N x.2 ^ 2, (2 * x.1) • x.2)
-/
#guard_msgs in
#check Obelisk.Substrate.exists_quadraticLaw_of_transitive_compact_group

/-! ## ObeliskV6.Analysis.KrylovPBHSmall — `ObeliskV6/Analysis/KrylovPBHSmall.lean` -/

/--
info: 'ObeliskV6.Analysis.KrylovPBH.volE_cast_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.KrylovPBH.volE_cast_ne_zero

/--
info: ObeliskV6.Analysis.KrylovPBH.volE_cast_ne_zero (n : ℕ) (hn : 1 ≤ n) (a b : ℕ) :
  (↑(Obelisk.Readings.ConeReductions.volE n a b) : ℂ) ≠ 0
-/
#guard_msgs in
#check ObeliskV6.Analysis.KrylovPBH.volE_cast_ne_zero

/--
info: 'ObeliskV6.Analysis.KrylovPBH.volIT_cast_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.KrylovPBH.volIT_cast_ne_zero

/--
info: ObeliskV6.Analysis.KrylovPBH.volIT_cast_ne_zero (n : ℕ) (hn : 1 ≤ n) (a b : ℕ) :
  (↑(Obelisk.Readings.ConeReductions.volIT n a b) : ℂ) ≠ 0
-/
#guard_msgs in
#check ObeliskV6.Analysis.KrylovPBH.volIT_cast_ne_zero

/--
info: 'ObeliskV6.Analysis.KrylovPBH.sheetLE_three_eigenvalue' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.KrylovPBH.sheetLE_three_eigenvalue

/--
info: ObeliskV6.Analysis.KrylovPBH.sheetLE_three_eigenvalue (lam : ℂ) (hlam : lam ≠ 0)
  (h :
    Obelisk.Readings.ConeJointPBH.HasSheetEig ObeliskV6.Analysis.KrylovPBH.ratHomComplex 3 lam
      (Obelisk.Readings.ConeReductions.sheetLEKernel 3)) :
  225 * lam ^ 5 + 4110 * lam ^ 4 + 28134 * lam ^ 3 + 89497 * lam ^ 2 + 130968 * lam + 69440 = 0
-/
#guard_msgs in
#check ObeliskV6.Analysis.KrylovPBH.sheetLE_three_eigenvalue

/--
info: 'ObeliskV6.Analysis.KrylovPBH.sheetLIT_three_eigenvalue' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.KrylovPBH.sheetLIT_three_eigenvalue

/--
info: ObeliskV6.Analysis.KrylovPBH.sheetLIT_three_eigenvalue (lam : ℂ) (hlam : lam ≠ 0)
  (h :
    Obelisk.Readings.ConeJointPBH.HasSheetEig ObeliskV6.Analysis.KrylovPBH.ratHomComplex 3 lam
      (Obelisk.Readings.ConeReductions.sheetLITKernel 3)) :
  45 * lam ^ 5 + 762 * lam ^ 4 + 4788 * lam ^ 3 + 13859 * lam ^ 2 + 18240 * lam + 8512 = 0
-/
#guard_msgs in
#check ObeliskV6.Analysis.KrylovPBH.sheetLIT_three_eigenvalue

/--
info: 'ObeliskV6.Analysis.KrylovPBH.sheetsDisjoint_three' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.KrylovPBH.sheetsDisjoint_three

/--
info: ObeliskV6.Analysis.KrylovPBH.sheetsDisjoint_three : ObeliskV6.Analysis.KrylovPBH.SheetsDisjoint 3
-/
#guard_msgs in
#check ObeliskV6.Analysis.KrylovPBH.sheetsDisjoint_three

/--
info: 'ObeliskV6.Analysis.KrylovPBH.cone_blind_over_time_eq_zero_three' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.KrylovPBH.cone_blind_over_time_eq_zero_three

/--
info: ObeliskV6.Analysis.KrylovPBH.cone_blind_over_time_eq_zero_three (v : Obelisk.Readings.ProductChannel.Vec)
  (hblind :
    ∀ (k m : ℕ),
      m < 3 →
        Obelisk.Readings.ProductChannel.finePooled 3
            (Obelisk.Readings.ProductChannel.iterOp (Obelisk.Readings.ProductChannel.L0 true 3) k v) m =
          0)
  (s : Obelisk.Readings.ProductChannel.Side) (i j : ℕ) : Obelisk.Readings.ProductChannel.validSite 3 s i j → v s i j = 0
-/
#guard_msgs in
#check ObeliskV6.Analysis.KrylovPBH.cone_blind_over_time_eq_zero_three

/--
info: 'ObeliskV6.Analysis.KrylovPBH.sheetLE_four_eigenvalue' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.KrylovPBH.sheetLE_four_eigenvalue

/--
info: ObeliskV6.Analysis.KrylovPBH.sheetLE_four_eigenvalue (lam : ℂ) (hlam : lam ≠ 0)
  (h :
    Obelisk.Readings.ConeJointPBH.HasSheetEig ObeliskV6.Analysis.KrylovPBH.ratHomComplex 4 lam
      (Obelisk.Readings.ConeReductions.sheetLEKernel 4)) :
  385875 * lam ^ 9 + 12594225 * lam ^ 8 + 176030400 * lam ^ 7 + 1378699310 * lam ^ 6 + 6641670335 * lam ^ 5 +
              20299998830 * lam ^ 4 +
            39086496051 * lam ^ 3 +
          45277427696 * lam ^ 2 +
        28259272768 * lam +
      7113415680 =
    0
-/
#guard_msgs in
#check ObeliskV6.Analysis.KrylovPBH.sheetLE_four_eigenvalue

/--
info: 'ObeliskV6.Analysis.KrylovPBH.sheetLIT_four_eigenvalue' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.KrylovPBH.sheetLIT_four_eigenvalue

/--
info: ObeliskV6.Analysis.KrylovPBH.sheetLIT_four_eigenvalue (lam : ℂ) (hlam : lam ≠ 0)
  (h :
    Obelisk.Readings.ConeJointPBH.HasSheetEig ObeliskV6.Analysis.KrylovPBH.ratHomComplex 4 lam
      (Obelisk.Readings.ConeReductions.sheetLITKernel 4)) :
  1575 * lam ^ 9 + 49845 * lam ^ 8 + 674400 * lam ^ 7 + 5104678 * lam ^ 6 + 23728827 * lam ^ 5 + 69888326 * lam ^ 4 +
            129527383 * lam ^ 3 +
          144273264 * lam ^ 2 +
        86398016 * lam +
      20714496 =
    0
-/
#guard_msgs in
#check ObeliskV6.Analysis.KrylovPBH.sheetLIT_four_eigenvalue

/--
info: 'ObeliskV6.Analysis.KrylovPBH.sheetsDisjoint_four' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.KrylovPBH.sheetsDisjoint_four

/--
info: ObeliskV6.Analysis.KrylovPBH.sheetsDisjoint_four : ObeliskV6.Analysis.KrylovPBH.SheetsDisjoint 4
-/
#guard_msgs in
#check ObeliskV6.Analysis.KrylovPBH.sheetsDisjoint_four

/--
info: 'ObeliskV6.Analysis.KrylovPBH.cone_blind_over_time_eq_zero_four' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.KrylovPBH.cone_blind_over_time_eq_zero_four

/--
info: ObeliskV6.Analysis.KrylovPBH.cone_blind_over_time_eq_zero_four (v : Obelisk.Readings.ProductChannel.Vec)
  (hblind :
    ∀ (k m : ℕ),
      m < 4 →
        Obelisk.Readings.ProductChannel.finePooled 4
            (Obelisk.Readings.ProductChannel.iterOp (Obelisk.Readings.ProductChannel.L0 true 4) k v) m =
          0)
  (s : Obelisk.Readings.ProductChannel.Side) (i j : ℕ) : Obelisk.Readings.ProductChannel.validSite 4 s i j → v s i j = 0
-/
#guard_msgs in
#check ObeliskV6.Analysis.KrylovPBH.cone_blind_over_time_eq_zero_four
