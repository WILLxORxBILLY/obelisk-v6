import ObeliskV6.Analysis.Bethe
import ObeliskV6.Analysis.BetheN
import ObeliskV6.Analysis.BetheBlock
import ObeliskV6.Analysis.BetheCycle
import ObeliskV6.Analysis.BetheCited
import ObeliskV6.Analysis.FoldBit
import ObeliskV6.Analysis.LogBarrier
import ObeliskV6.Analysis.V3.Canon.Axioms
import ObeliskV6.Analysis.V3.Canon.AxiomsSlice2
import ObeliskV6.Analysis.V3.Canon.Contraction
import ObeliskV6.Analysis.V3.Canon.Fields
import ObeliskV6.Analysis.V3.Canon.Geometry
import ObeliskV6.Analysis.V3.Canon.Measurement
import ObeliskV6.Analysis.V3.Canon.State
import ObeliskV6.Analysis.V3.Canon.Swap
import ObeliskV6.Analysis.V3.Lenses.QubitChart
import ObeliskV6.Analysis.V3.Acquisition
import ObeliskV6.Analysis.V3.ApexEmbedding
import ObeliskV6.Analysis.V3.Bridge
import ObeliskV6.Analysis.V3.ChiralScattering
import ObeliskV6.Analysis.V3.CoherentMixture
import ObeliskV6.Analysis.V3.ConeMirror
import ObeliskV6.Analysis.V3.Folds
import ObeliskV6.Analysis.V3.FortyFive
import ObeliskV6.Analysis.V3.FourChannels
import ObeliskV6.Analysis.V3.GapSelection
import ObeliskV6.Analysis.V3.GramChart
import ObeliskV6.Analysis.V3.HalfTurn
import ObeliskV6.Analysis.V3.HilbertStructure
import ObeliskV6.Analysis.V3.HysteresisRegulator
import ObeliskV6.Analysis.V3.Landing
import ObeliskV6.Analysis.V3.MediatedAcquisition
import ObeliskV6.Analysis.V3.MirrorMeasure
import ObeliskV6.Analysis.V3.NonGaussianPorts
import ObeliskV6.Analysis.V3.PolarBridge
import ObeliskV6.Analysis.V3.Polarity
import ObeliskV6.Analysis.V3.ReciprocalObserver
import ObeliskV6.Analysis.V3.ReferentialComputation
import ObeliskV6.Analysis.V3.ShannonCells
import ObeliskV6.Analysis.V3.StokesMatrix
import ObeliskV6.Analysis.V3.TheoremR1AndAdjoint
import ObeliskV6.Analysis.V3.TotalsAndPairings
import ObeliskV6.Analysis.V3.TransportAndInstruments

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

/-! ## `ObeliskV6/Analysis/V3/Canon/Contraction.lean` -/

/--
info: def ObeliskV3.contract : {α Θ : Type} → [Lean.Grind.CommRing α] → α → ObeliskV3.Pt α Θ → ObeliskV3.Pt α Θ :=
fun {α Θ : Type} [Lean.Grind.CommRing α] (c : α) (p : ObeliskV3.Pt α Θ) =>
  { r := c * p.r, θ := p.θ, h := 1 - c * (1 - p.h) }
-/
#guard_msgs in
#print ObeliskV3.contract

/--
info: 'ObeliskV3.contract_keeps_θ' does not depend on any axioms
-/
#guard_msgs in
#print axioms ObeliskV3.contract_keeps_θ

/--
info: ObeliskV3.contract_keeps_θ {α Θ : Type} [Lean.Grind.CommRing α] (c : α) (p : ObeliskV3.Pt α Θ) :
  (ObeliskV3.contract c p).θ = p.θ
-/
#guard_msgs in
#check ObeliskV3.contract_keeps_θ

/--
info: 'ObeliskV3.contract_apex' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3.contract_apex

/--
info: ObeliskV3.contract_apex {α Θ : Type} [Lean.Grind.CommRing α] (c : α) (θ : Θ) :
  ObeliskV3.contract c { r := 0, θ := θ, h := 1 } = { r := 0, θ := θ, h := 1 }
-/
#guard_msgs in
#check ObeliskV3.contract_apex

/--
info: 'ObeliskV3.contract_D' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3.contract_D

/--
info: ObeliskV3.contract_D {α Θ : Type} [Lean.Grind.CommRing α] (c : α) (p : ObeliskV3.Pt α Θ) :
  ObeliskV3.D (ObeliskV3.contract c p).h = c * ObeliskV3.D p.h
-/
#guard_msgs in
#check ObeliskV3.contract_D

/--
info: 'ObeliskV3.contract_comp' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3.contract_comp

/--
info: ObeliskV3.contract_comp {α Θ : Type} [Lean.Grind.CommRing α] (c c' : α) (p : ObeliskV3.Pt α Θ) :
  ObeliskV3.contract c (ObeliskV3.contract c' p) = ObeliskV3.contract (c * c') p
-/
#guard_msgs in
#check ObeliskV3.contract_comp

/--
info: 'ObeliskV3.contract_one' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3.contract_one

/--
info: ObeliskV3.contract_one {α Θ : Type} [Lean.Grind.CommRing α] (p : ObeliskV3.Pt α Θ) : ObeliskV3.contract 1 p = p
-/
#guard_msgs in
#check ObeliskV3.contract_one

/--
info: 'ObeliskV3.contract_departure' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3.contract_departure

/--
info: ObeliskV3.contract_departure {α Θ : Type} [Lean.Grind.CommRing α] (c : α) (p : ObeliskV3.Pt α Θ) :
  ObeliskV3.departure (ObeliskV3.contract c p) = c * ObeliskV3.departure p
-/
#guard_msgs in
#check ObeliskV3.contract_departure

/--
info: 'ObeliskV3.contract_scales_sq_dist' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3.contract_scales_sq_dist

/--
info: ObeliskV3.contract_scales_sq_dist {α Θ : Type} [Lean.Grind.CommRing α] (c : α) (p q : ObeliskV3.Pt α Θ) :
  ((ObeliskV3.contract c p).r - (ObeliskV3.contract c q).r) ^ 2 +
      ((ObeliskV3.contract c p).h - (ObeliskV3.contract c q).h) ^ 2 =
    c ^ 2 * ((p.r - q.r) ^ 2 + (p.h - q.h) ^ 2)
-/
#guard_msgs in
#check ObeliskV3.contract_scales_sq_dist

/--
info: 'ObeliskV3.contract_scales_sq_dist_to_apex' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3.contract_scales_sq_dist_to_apex

/--
info: ObeliskV3.contract_scales_sq_dist_to_apex {α Θ : Type} [Lean.Grind.CommRing α] (c : α) (p : ObeliskV3.Pt α Θ) :
  (ObeliskV3.contract c p).r ^ 2 + (1 - (ObeliskV3.contract c p).h) ^ 2 = c ^ 2 * (p.r ^ 2 + (1 - p.h) ^ 2)
-/
#guard_msgs in
#check ObeliskV3.contract_scales_sq_dist_to_apex

/--
info: 'ObeliskV3.contract_inverse' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3.contract_inverse

/--
info: ObeliskV3.contract_inverse {α Θ : Type} [Lean.Grind.CommRing α] (c c' : α) (hc : c * c' = 1) (q : ObeliskV3.Pt α Θ) :
  ObeliskV3.contract c (ObeliskV3.contract c' q) = q
-/
#guard_msgs in
#check ObeliskV3.contract_inverse

/--
info: 'ObeliskV3.scale_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3.scale_le

/--
info: ObeliskV3.scale_le {α : Type} [Lean.Grind.CommRing α] [LE α] [LT α] [Std.IsLinearOrder α] [Std.LawfulOrderLT α]
  [Lean.Grind.OrderedRing α] (c a b : α) (c0 : 0 ≤ c) (hab : a ≤ b) : c * a ≤ c * b
-/
#guard_msgs in
#check ObeliskV3.scale_le

/--
info: 'ObeliskV3.scale_lt' does not depend on any axioms
-/
#guard_msgs in
#print axioms ObeliskV3.scale_lt

/--
info: ObeliskV3.scale_lt {α : Type} [Lean.Grind.CommRing α] [LE α] [LT α] [Std.IsLinearOrder α] [Lean.Grind.OrderedRing α]
  (c a b : α) (c0 : 0 < c) (hab : a < b) : c * a < c * b
-/
#guard_msgs in
#check ObeliskV3.scale_lt

/--
info: 'ObeliskV3.inverse_pos' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3.inverse_pos

/--
info: ObeliskV3.inverse_pos {α : Type} [Lean.Grind.CommRing α] [LE α] [LT α] [Std.IsLinearOrder α] [Std.LawfulOrderLT α]
  [Lean.Grind.OrderedRing α] (c c' : α) (c0 : 0 < c) (hc : c * c' = 1) : 0 < c'
-/
#guard_msgs in
#check ObeliskV3.inverse_pos

/--
info: 'ObeliskV3.contract_maps_cone' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3.contract_maps_cone

/--
info: ObeliskV3.contract_maps_cone {α Θ : Type} [Lean.Grind.CommRing α] [LE α] [LT α] [Std.IsLinearOrder α]
  [Std.LawfulOrderLT α] [Lean.Grind.OrderedRing α] (c : α) (c0 : 0 < c) (c1 : c ≤ 1) (p : ObeliskV3.Pt α Θ)
  (hp : ObeliskV3.InCone p) : ObeliskV3.InCone (ObeliskV3.contract c p) ∧ 1 - c ≤ (ObeliskV3.contract c p).h
-/
#guard_msgs in
#check ObeliskV3.contract_maps_cone

/--
info: 'ObeliskV3.contract_cone_onto' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3.contract_cone_onto

/--
info: ObeliskV3.contract_cone_onto {α Θ : Type} [Lean.Grind.CommRing α] [LE α] [LT α] [Std.IsLinearOrder α]
  [Std.LawfulOrderLT α] [Lean.Grind.OrderedRing α] (c c' : α) (c0 : 0 < c) (hc : c * c' = 1) (q : ObeliskV3.Pt α Θ)
  (hq : ObeliskV3.InCone q) (hh : 1 - c ≤ q.h) :
  ObeliskV3.InCone (ObeliskV3.contract c' q) ∧ ObeliskV3.contract c (ObeliskV3.contract c' q) = q
-/
#guard_msgs in
#check ObeliskV3.contract_cone_onto

/--
info: 'ObeliskV3.contract_height_lt_one' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3.contract_height_lt_one

/--
info: ObeliskV3.contract_height_lt_one {α Θ : Type} [Lean.Grind.CommRing α] [LE α] [LT α] [Std.IsLinearOrder α]
  [Std.LawfulOrderLT α] [Lean.Grind.OrderedRing α] (c : α) (c0 : 0 < c) (p : ObeliskV3.Pt α Θ) (hp : p.h < 1) :
  (ObeliskV3.contract c p).h < 1
-/
#guard_msgs in
#check ObeliskV3.contract_height_lt_one

/--
info: 'ObeliskV3.contract_maps_gamma' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3.contract_maps_gamma

/--
info: ObeliskV3.contract_maps_gamma {α Θ : Type} [Lean.Grind.CommRing α] [LE α] [LT α] [Std.IsLinearOrder α]
  [Std.LawfulOrderLT α] [Lean.Grind.OrderedRing α] (c : α) (c0 : 0 < c) (c1 : c ≤ 1) (p : ObeliskV3.Pt α Θ)
  (hp : ObeliskV3.InGamma p) : ObeliskV3.InGamma (ObeliskV3.contract c p)
-/
#guard_msgs in
#check ObeliskV3.contract_maps_gamma

/--
info: 'ObeliskV3.contract_maps_interior' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3.contract_maps_interior

/--
info: ObeliskV3.contract_maps_interior {α Θ : Type} [Lean.Grind.CommRing α] [LE α] [LT α] [Std.IsLinearOrder α]
  [Std.LawfulOrderLT α] [Lean.Grind.OrderedRing α] (c : α) (c0 : 0 < c) (c1 : c ≤ 1) (p : ObeliskV3.Pt α Θ)
  (hp : ObeliskV3.InInterior p) : ObeliskV3.InInterior (ObeliskV3.contract c p)
-/
#guard_msgs in
#check ObeliskV3.contract_maps_interior

/--
info: 'ObeliskV3.contract_maps_cells' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3.contract_maps_cells

/--
info: ObeliskV3.contract_maps_cells {α Θ : Type} [Lean.Grind.CommRing α] [LE α] [LT α] [Std.IsLinearOrder α]
  [Std.LawfulOrderLT α] [Lean.Grind.OrderedRing α] (c : α) (c0 : 0 < c) (c1 : c ≤ 1) (p : ObeliskV3.Pt α Θ)
  (hp : ObeliskV3.InCellDomain p) :
  ObeliskV3.InCellDomain (ObeliskV3.contract c p) ∧ 1 - c ≤ (ObeliskV3.contract c p).h ∧ (ObeliskV3.contract c p).r ≤ c
-/
#guard_msgs in
#check ObeliskV3.contract_maps_cells

/--
info: 'ObeliskV3.contract_misses_cells_beyond_c' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3.contract_misses_cells_beyond_c

/--
info: ObeliskV3.contract_misses_cells_beyond_c {α Θ : Type} [Lean.Grind.CommRing α] [LE α] [LT α] [Std.IsLinearOrder α]
  [Std.LawfulOrderLT α] [Lean.Grind.OrderedRing α] (c : α) (c0 : 0 < c) (p q : ObeliskV3.Pt α Θ)
  (hp : ObeliskV3.InCellDomain p) (hq : c < q.r) : ObeliskV3.contract c p ≠ q
-/
#guard_msgs in
#check ObeliskV3.contract_misses_cells_beyond_c

/--
info: 'ObeliskV3.contract_proper_subregion' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3.contract_proper_subregion

/--
info: ObeliskV3.contract_proper_subregion {α Θ : Type} [Lean.Grind.CommRing α] [LE α] [LT α] [Std.IsLinearOrder α]
  [Std.LawfulOrderLT α] [Lean.Grind.OrderedRing α] (c : α) (c0 : 0 < c) (c1 : c < 1) (θ : Θ) :
  ObeliskV3.InCellDomain { r := 1, θ := θ, h := 0 } ∧
    ∀ (p : ObeliskV3.Pt α Θ), ObeliskV3.InCellDomain p → ObeliskV3.contract c p ≠ { r := 1, θ := θ, h := 0 }
-/
#guard_msgs in
#check ObeliskV3.contract_proper_subregion

/--
info: 'ObeliskV3.contract_exteriorSite_cell_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3.contract_exteriorSite_cell_iff

/--
info: ObeliskV3.contract_exteriorSite_cell_iff {α Θ : Type} [Lean.Grind.CommRing α] [LE α] [LT α] [Std.IsLinearOrder α]
  [Std.LawfulOrderLT α] [Lean.Grind.OrderedRing α] (c : α) (c0 : 0 < c) (c1 : c ≤ 1) (p : ObeliskV3.Pt α Θ)
  (hp : ObeliskV3.IsExteriorSite p) : ObeliskV3.InCellDomain (ObeliskV3.contract c p) ↔ c * p.r ≤ 1
-/
#guard_msgs in
#check ObeliskV3.contract_exteriorSite_cell_iff

/--
info: 'ObeliskV3.contract_noncell_to_cell' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3.contract_noncell_to_cell

/--
info: ObeliskV3.contract_noncell_to_cell {α Θ : Type} [Lean.Grind.CommRing α] [LE α] [LT α] [Std.IsLinearOrder α]
  [Std.LawfulOrderLT α] [Lean.Grind.OrderedRing α] (c : α) (c0 : 0 < c) (c1 : c ≤ 1) (p : ObeliskV3.Pt α Θ)
  (hp : ObeliskV3.IsExteriorSite p) (hr : 1 < p.r) (hcr : c * p.r ≤ 1) :
  ¬ObeliskV3.IsCell p ∧ ObeliskV3.InCellDomain (ObeliskV3.contract c p)
-/
#guard_msgs in
#check ObeliskV3.contract_noncell_to_cell

/--
info: 'ObeliskV3.contract_maps_exteriorSites' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3.contract_maps_exteriorSites

/--
info: ObeliskV3.contract_maps_exteriorSites {α Θ : Type} [Lean.Grind.CommRing α] [LE α] [LT α] [Std.IsLinearOrder α]
  [Std.LawfulOrderLT α] [Lean.Grind.OrderedRing α] (c : α) (c0 : 0 < c) (c1 : c ≤ 1) (p : ObeliskV3.Pt α Θ)
  (hp : ObeliskV3.IsExteriorSite p) : ObeliskV3.IsExteriorSite (ObeliskV3.contract c p)
-/
#guard_msgs in
#check ObeliskV3.contract_maps_exteriorSites

/-! ## `ObeliskV6/Analysis/V3/Canon/Fields.lean` -/

/--
info: def ObeliskV3.InGamma : {α Θ : Type} → [Lean.Grind.CommRing α] → [LE α] → ObeliskV3.Pt α Θ → Prop :=
fun {α Θ : Type} [Lean.Grind.CommRing α] [LE α] (p : ObeliskV3.Pt α Θ) => p.r = 1 - p.h ∧ 0 ≤ p.h ∧ p.h ≤ 1
-/
#guard_msgs in
#print ObeliskV3.InGamma

/--
info: def ObeliskV3.IsApexPoint : {α Θ : Type} → [Lean.Grind.CommRing α] → ObeliskV3.Pt α Θ → Prop :=
fun {α Θ : Type} [Lean.Grind.CommRing α] (p : ObeliskV3.Pt α Θ) => p.r = 0 ∧ p.h = 1
-/
#guard_msgs in
#print ObeliskV3.IsApexPoint

/--
info: def ObeliskV3.pairA : {α Θ : Type} → ObeliskV3.Pt α Θ → α :=
fun {α Θ : Type} (p : ObeliskV3.Pt α Θ) => p.h
-/
#guard_msgs in
#print ObeliskV3.pairA

/--
info: def ObeliskV3.pairB : {α Θ : Type} → [Lean.Grind.CommRing α] → ObeliskV3.Pt α Θ → α :=
fun {α Θ : Type} [Lean.Grind.CommRing α] (p : ObeliskV3.Pt α Θ) => 1 - p.r
-/
#guard_msgs in
#print ObeliskV3.pairB

/--
info: def ObeliskV3.InPairRange : {α : Type} → [Lean.Grind.CommRing α] → [LE α] → [LT α] → α → α → Prop :=
fun {α : Type} [Lean.Grind.CommRing α] [LE α] [LT α] (a b : α) => 0 ≤ b ∧ b ≤ a ∧ a < 1
-/
#guard_msgs in
#print ObeliskV3.InPairRange

/--
info: def ObeliskV3.ofPair : {α Θ : Type} → [Lean.Grind.CommRing α] → α → α → Θ → ObeliskV3.Pt α Θ :=
fun {α Θ : Type} [Lean.Grind.CommRing α] (a b : α) (θ : Θ) => { r := 1 - b, θ := θ, h := a }
-/
#guard_msgs in
#print ObeliskV3.ofPair

/--
info: 'ObeliskV3.ofPair_pair' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3.ofPair_pair

/--
info: ObeliskV3.ofPair_pair {α Θ : Type} [Lean.Grind.CommRing α] (p : ObeliskV3.Pt α Θ) :
  ObeliskV3.ofPair (ObeliskV3.pairA p) (ObeliskV3.pairB p) p.θ = p
-/
#guard_msgs in
#check ObeliskV3.ofPair_pair

/--
info: 'ObeliskV3.pair_ofPair' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3.pair_ofPair

/--
info: ObeliskV3.pair_ofPair {α Θ : Type} [Lean.Grind.CommRing α] (a b : α) (θ : Θ) :
  ObeliskV3.pairA (ObeliskV3.ofPair a b θ) = a ∧
    ObeliskV3.pairB (ObeliskV3.ofPair a b θ) = b ∧ (ObeliskV3.ofPair a b θ).θ = θ
-/
#guard_msgs in
#check ObeliskV3.pair_ofPair

/--
info: 'ObeliskV3.pair_injective' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3.pair_injective

/--
info: ObeliskV3.pair_injective {α Θ : Type} [Lean.Grind.CommRing α] (p q : ObeliskV3.Pt α Θ)
  (ha : ObeliskV3.pairA p = ObeliskV3.pairA q) (hb : ObeliskV3.pairB p = ObeliskV3.pairB q) (hθ : p.θ = q.θ) : p = q
-/
#guard_msgs in
#check ObeliskV3.pair_injective

/--
info: 'ObeliskV3.setpoints_in_pair_coordinates' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3.setpoints_in_pair_coordinates

/--
info: ObeliskV3.setpoints_in_pair_coordinates {α Θ : Type} [Lean.Grind.CommRing α] (p : ObeliskV3.Pt α Θ) :
  ObeliskV3.radialSetpoint p = { r := 1 - ObeliskV3.pairA p, θ := p.θ, h := ObeliskV3.pairA p } ∧
    ObeliskV3.verticalSetpoint p = { r := 1 - ObeliskV3.pairB p, θ := p.θ, h := ObeliskV3.pairB p }
-/
#guard_msgs in
#check ObeliskV3.setpoints_in_pair_coordinates

/--
info: 'ObeliskV3.departure_eq_a_sub_b' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3.departure_eq_a_sub_b

/--
info: ObeliskV3.departure_eq_a_sub_b {α Θ : Type} [Lean.Grind.CommRing α] (p : ObeliskV3.Pt α Θ) :
  ObeliskV3.departure p = ObeliskV3.pairA p - ObeliskV3.pairB p
-/
#guard_msgs in
#check ObeliskV3.departure_eq_a_sub_b

/--
info: 'ObeliskV3.pairA_eq_pairB_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3.pairA_eq_pairB_iff

/--
info: ObeliskV3.pairA_eq_pairB_iff {α Θ : Type} [Lean.Grind.CommRing α] (p : ObeliskV3.Pt α Θ) :
  ObeliskV3.pairA p = ObeliskV3.pairB p ↔ ObeliskV3.departure p = 0
-/
#guard_msgs in
#check ObeliskV3.pairA_eq_pairB_iff

/--
info: 'ObeliskV3.pairB_eq_zero_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3.pairB_eq_zero_iff

/--
info: ObeliskV3.pairB_eq_zero_iff {α Θ : Type} [Lean.Grind.CommRing α] (p : ObeliskV3.Pt α Θ) :
  ObeliskV3.pairB p = 0 ↔ p.r = 1
-/
#guard_msgs in
#check ObeliskV3.pairB_eq_zero_iff

/--
info: 'ObeliskV3.centerline_point_sq_dist_to_apex' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3.centerline_point_sq_dist_to_apex

/--
info: ObeliskV3.centerline_point_sq_dist_to_apex {α Θ : Type} [Lean.Grind.CommRing α] (θ : Θ) (ε : α) :
  { r := 0, θ := θ, h := 1 - ε }.r ^ 2 + (1 - { r := 0, θ := θ, h := 1 - ε }.h) ^ 2 = ε ^ 2
-/
#guard_msgs in
#check ObeliskV3.centerline_point_sq_dist_to_apex

/--
info: 'ObeliskV3.surface_point_sq_dist_to_apex' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3.surface_point_sq_dist_to_apex

/--
info: ObeliskV3.surface_point_sq_dist_to_apex {α Θ : Type} [Lean.Grind.CommRing α] (θ : Θ) (ε : α) :
  { r := ε, θ := θ, h := 1 - ε }.r ^ 2 + (1 - { r := ε, θ := θ, h := 1 - ε }.h) ^ 2 = 2 * ε ^ 2
-/
#guard_msgs in
#check ObeliskV3.surface_point_sq_dist_to_apex

/--
info: 'ObeliskV3.inGamma_iff_onConicalSurface' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3.inGamma_iff_onConicalSurface

/--
info: ObeliskV3.inGamma_iff_onConicalSurface {α Θ : Type} [Lean.Grind.CommRing α] [LE α] [LT α] [Std.IsLinearOrder α]
  [Std.LawfulOrderLT α] [Lean.Grind.OrderedRing α] (p : ObeliskV3.Pt α Θ) :
  ObeliskV3.InGamma p ↔ ObeliskV3.OnConicalSurface p
-/
#guard_msgs in
#check ObeliskV3.inGamma_iff_onConicalSurface

/--
info: 'ObeliskV3.inGamma0_iff_inGamma_below_apex' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3.inGamma0_iff_inGamma_below_apex

/--
info: ObeliskV3.inGamma0_iff_inGamma_below_apex {α Θ : Type} [Lean.Grind.CommRing α] [LE α] [LT α] [Std.IsLinearOrder α]
  [Std.LawfulOrderLT α] [Lean.Grind.OrderedRing α] (p : ObeliskV3.Pt α Θ) :
  ObeliskV3.InGamma0 p ↔ ObeliskV3.InGamma p ∧ p.h < 1
-/
#guard_msgs in
#check ObeliskV3.inGamma0_iff_inGamma_below_apex

/--
info: 'ObeliskV3.inCone_iff_interior_or_gamma' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3.inCone_iff_interior_or_gamma

/--
info: ObeliskV3.inCone_iff_interior_or_gamma {α Θ : Type} [Lean.Grind.CommRing α] [LE α] [LT α] [Std.IsLinearOrder α]
  [Std.LawfulOrderLT α] [Lean.Grind.OrderedRing α] (p : ObeliskV3.Pt α Θ) :
  ObeliskV3.InCone p ↔ ObeliskV3.InInterior p ∨ ObeliskV3.InGamma p
-/
#guard_msgs in
#check ObeliskV3.inCone_iff_interior_or_gamma

/--
info: 'ObeliskV3.interior_gamma_disjoint' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3.interior_gamma_disjoint

/--
info: ObeliskV3.interior_gamma_disjoint {α Θ : Type} [Lean.Grind.CommRing α] [LE α] [LT α] [Std.IsLinearOrder α]
  [Std.LawfulOrderLT α] [Lean.Grind.OrderedRing α] (p : ObeliskV3.Pt α Θ) :
  ¬(ObeliskV3.InInterior p ∧ ObeliskV3.InGamma p)
-/
#guard_msgs in
#check ObeliskV3.interior_gamma_disjoint

/--
info: 'ObeliskV3.interior_cellDomain_disjoint' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3.interior_cellDomain_disjoint

/--
info: ObeliskV3.interior_cellDomain_disjoint {α Θ : Type} [Lean.Grind.CommRing α] [LE α] [LT α] [Std.IsLinearOrder α]
  [Std.LawfulOrderLT α] [Lean.Grind.OrderedRing α] (p : ObeliskV3.Pt α Θ) :
  ¬(ObeliskV3.InInterior p ∧ ObeliskV3.InCellDomain p)
-/
#guard_msgs in
#check ObeliskV3.interior_cellDomain_disjoint

/--
info: 'ObeliskV3.cellDomain_inter_cone' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3.cellDomain_inter_cone

/--
info: ObeliskV3.cellDomain_inter_cone {α Θ : Type} [Lean.Grind.CommRing α] [LE α] [LT α] [Std.IsLinearOrder α]
  [Std.LawfulOrderLT α] [Lean.Grind.OrderedRing α] (p : ObeliskV3.Pt α Θ) :
  ObeliskV3.InCellDomain p ∧ ObeliskV3.InCone p ↔ ObeliskV3.InGamma0 p
-/
#guard_msgs in
#check ObeliskV3.cellDomain_inter_cone

/--
info: 'ObeliskV3.inGamma0_iff_cell_departure_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3.inGamma0_iff_cell_departure_zero

/--
info: ObeliskV3.inGamma0_iff_cell_departure_zero {α Θ : Type} [Lean.Grind.CommRing α] [LE α] [LT α] [Std.IsLinearOrder α]
  [Std.LawfulOrderLT α] [Lean.Grind.OrderedRing α] (p : ObeliskV3.Pt α Θ) :
  ObeliskV3.InGamma0 p ↔ ObeliskV3.InCellDomain p ∧ ObeliskV3.departure p = 0
-/
#guard_msgs in
#check ObeliskV3.inGamma0_iff_cell_departure_zero

/--
info: 'ObeliskV3.interior_points_near_gamma0' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3.interior_points_near_gamma0

/--
info: ObeliskV3.interior_points_near_gamma0 {α Θ : Type} [Lean.Grind.CommRing α] [LE α] [LT α] [Std.IsLinearOrder α]
  [Std.LawfulOrderLT α] [Lean.Grind.OrderedRing α] (p : ObeliskV3.Pt α Θ) (hp : ObeliskV3.InGamma0 p) (ε : α)
  (h0 : 0 < ε) (h1 : ε ≤ p.r) : ObeliskV3.InInterior { r := p.r - ε, θ := p.θ, h := p.h }
-/
#guard_msgs in
#check ObeliskV3.interior_points_near_gamma0

/--
info: 'ObeliskV3.apex_on_gamma_in_neither_domain' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3.apex_on_gamma_in_neither_domain

/--
info: ObeliskV3.apex_on_gamma_in_neither_domain {α Θ : Type} [Lean.Grind.CommRing α] [LE α] [LT α] [Std.IsLinearOrder α]
  [Std.LawfulOrderLT α] [Lean.Grind.OrderedRing α] (p : ObeliskV3.Pt α Θ) (hp : ObeliskV3.IsApexPoint p) :
  ObeliskV3.InGamma p ∧ ¬ObeliskV3.InInterior p ∧ ¬ObeliskV3.InCellDomain p
-/
#guard_msgs in
#check ObeliskV3.apex_on_gamma_in_neither_domain

/--
info: 'ObeliskV3.interior_points_near_apex' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3.interior_points_near_apex

/--
info: ObeliskV3.interior_points_near_apex {α Θ : Type} [Lean.Grind.CommRing α] [LE α] [LT α] [Std.IsLinearOrder α]
  [Std.LawfulOrderLT α] [Lean.Grind.OrderedRing α] (θ : Θ) (ε : α) (h0 : 0 < ε) (h1 : ε ≤ 1) :
  ObeliskV3.InInterior { r := 0, θ := θ, h := 1 - ε }
-/
#guard_msgs in
#check ObeliskV3.interior_points_near_apex

/--
info: 'ObeliskV3.cells_near_apex' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3.cells_near_apex

/--
info: ObeliskV3.cells_near_apex {α Θ : Type} [Lean.Grind.CommRing α] [LE α] [LT α] [Std.IsLinearOrder α] [Std.LawfulOrderLT α]
  [Lean.Grind.OrderedRing α] (θ : Θ) (ε : α) (h0 : 0 < ε) (h1 : ε ≤ 1) :
  ObeliskV3.InCellDomain { r := ε, θ := θ, h := 1 - ε }
-/
#guard_msgs in
#check ObeliskV3.cells_near_apex

/--
info: 'ObeliskV3.no_interior_point_near_cell_off_gamma' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3.no_interior_point_near_cell_off_gamma

/--
info: ObeliskV3.no_interior_point_near_cell_off_gamma {α Θ : Type} [Lean.Grind.CommRing α] [LE α] [LT α] [Std.IsLinearOrder α]
  [Std.LawfulOrderLT α] [Lean.Grind.OrderedRing α] (p q : ObeliskV3.Pt α Θ) (e₁ e₂ : α) (hr : p.r - e₁ < q.r)
  (hh : p.h - e₂ < q.h) (he : e₁ + e₂ ≤ ObeliskV3.departure p) : ¬ObeliskV3.InInterior q
-/
#guard_msgs in
#check ObeliskV3.no_interior_point_near_cell_off_gamma

/--
info: 'ObeliskV3.no_cell_near_interior_point' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3.no_cell_near_interior_point

/--
info: ObeliskV3.no_cell_near_interior_point {α Θ : Type} [Lean.Grind.CommRing α] [LE α] [LT α] [Std.IsLinearOrder α]
  [Std.LawfulOrderLT α] [Lean.Grind.OrderedRing α] (p q : ObeliskV3.Pt α Θ) (e₁ e₂ : α) (hr : q.r < p.r + e₁)
  (hh : q.h < p.h + e₂) (he : e₁ + e₂ ≤ 1 - p.h - p.r) : ¬ObeliskV3.InCellDomain q
-/
#guard_msgs in
#check ObeliskV3.no_cell_near_interior_point

/--
info: 'ObeliskV3.separation_margins_positive' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3.separation_margins_positive

/--
info: ObeliskV3.separation_margins_positive {α Θ : Type} [Lean.Grind.CommRing α] [LE α] [LT α] [Std.IsLinearOrder α]
  [Std.LawfulOrderLT α] [Lean.Grind.OrderedRing α] (p : ObeliskV3.Pt α Θ) :
  (ObeliskV3.InCellDomain p ∧ ¬ObeliskV3.InGamma0 p → 0 < ObeliskV3.departure p) ∧
    (ObeliskV3.InInterior p → 0 < 1 - p.h - p.r)
-/
#guard_msgs in
#check ObeliskV3.separation_margins_positive

/--
info: 'ObeliskV3.pair_range_of_cell' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3.pair_range_of_cell

/--
info: ObeliskV3.pair_range_of_cell {α Θ : Type} [Lean.Grind.CommRing α] [LE α] [LT α] [Std.IsLinearOrder α]
  [Std.LawfulOrderLT α] [Lean.Grind.OrderedRing α] (p : ObeliskV3.Pt α Θ) (hp : ObeliskV3.InCellDomain p) :
  ObeliskV3.InPairRange (ObeliskV3.pairA p) (ObeliskV3.pairB p)
-/
#guard_msgs in
#check ObeliskV3.pair_range_of_cell

/--
info: 'ObeliskV3.ofPair_in_cellDomain' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3.ofPair_in_cellDomain

/--
info: ObeliskV3.ofPair_in_cellDomain {α Θ : Type} [Lean.Grind.CommRing α] [LE α] [LT α] [Std.IsLinearOrder α]
  [Std.LawfulOrderLT α] [Lean.Grind.OrderedRing α] (a b : α) (θ : Θ) (h : ObeliskV3.InPairRange a b) :
  ObeliskV3.InCellDomain (ObeliskV3.ofPair a b θ)
-/
#guard_msgs in
#check ObeliskV3.ofPair_in_cellDomain

/--
info: 'ObeliskV3.inCellDomain_iff_pair_in_range' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3.inCellDomain_iff_pair_in_range

/--
info: ObeliskV3.inCellDomain_iff_pair_in_range {α Θ : Type} [Lean.Grind.CommRing α] [LE α] [LT α] [Std.IsLinearOrder α]
  [Std.LawfulOrderLT α] [Lean.Grind.OrderedRing α] (p : ObeliskV3.Pt α Θ) :
  ObeliskV3.InCellDomain p ↔ ObeliskV3.InPairRange (ObeliskV3.pairA p) (ObeliskV3.pairB p)
-/
#guard_msgs in
#check ObeliskV3.inCellDomain_iff_pair_in_range

/--
info: 'ObeliskV3.pair_surjective' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3.pair_surjective

/--
info: ObeliskV3.pair_surjective {α Θ : Type} [Lean.Grind.CommRing α] [LE α] [LT α] [Std.IsLinearOrder α] [Std.LawfulOrderLT α]
  [Lean.Grind.OrderedRing α] (a b : α) (θ : Θ) (h : ObeliskV3.InPairRange a b) :
  ∃ (p : ObeliskV3.Pt α Θ), ObeliskV3.InCellDomain p ∧ ObeliskV3.pairA p = a ∧ ObeliskV3.pairB p = b ∧ p.θ = θ
-/
#guard_msgs in
#check ObeliskV3.pair_surjective

/--
info: 'ObeliskV3.setpoints_on_gamma0' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3.setpoints_on_gamma0

/--
info: ObeliskV3.setpoints_on_gamma0 {α Θ : Type} [Lean.Grind.CommRing α] [LE α] [LT α] [Std.IsLinearOrder α]
  [Std.LawfulOrderLT α] [Lean.Grind.OrderedRing α] (p : ObeliskV3.Pt α Θ) (hp : ObeliskV3.InCellDomain p) :
  ObeliskV3.InGamma0 (ObeliskV3.radialSetpoint p) ∧ ObeliskV3.InGamma0 (ObeliskV3.verticalSetpoint p)
-/
#guard_msgs in
#check ObeliskV3.setpoints_on_gamma0

/--
info: 'ObeliskV3.pair_diagonal' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3.pair_diagonal

/--
info: ObeliskV3.pair_diagonal {α Θ : Type} [Lean.Grind.CommRing α] [LE α] [LT α] (p : ObeliskV3.Pt α Θ)
  (hp : ObeliskV3.InCellDomain p) (hab : ObeliskV3.pairA p = ObeliskV3.pairB p) :
  ObeliskV3.InGamma0 p ∧ ObeliskV3.radialSetpoint p = p ∧ ObeliskV3.verticalSetpoint p = p
-/
#guard_msgs in
#check ObeliskV3.pair_diagonal

/--
info: 'ObeliskV3.pairA_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3.pairA_eq_zero

/--
info: ObeliskV3.pairA_eq_zero {α Θ : Type} [Lean.Grind.CommRing α] [LE α] [LT α] [Std.IsLinearOrder α] [Std.LawfulOrderLT α]
  [Lean.Grind.OrderedRing α] (p : ObeliskV3.Pt α Θ) (hp : ObeliskV3.InCellDomain p) (ha : ObeliskV3.pairA p = 0) :
  ObeliskV3.pairB p = 0 ∧ p = { r := 1, θ := p.θ, h := 0 }
-/
#guard_msgs in
#check ObeliskV3.pairA_eq_zero

/--
info: 'ObeliskV3.pair_below_one' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3.pair_below_one

/--
info: ObeliskV3.pair_below_one {α Θ : Type} [Lean.Grind.CommRing α] [LE α] [LT α] [Std.IsLinearOrder α] [Std.LawfulOrderLT α]
  [Lean.Grind.OrderedRing α] (p : ObeliskV3.Pt α Θ) (hp : ObeliskV3.InCellDomain p) :
  ObeliskV3.pairA p < 1 ∧
    ObeliskV3.pairB p < 1 ∧
      ¬ObeliskV3.IsApexPoint (ObeliskV3.radialSetpoint p) ∧ ¬ObeliskV3.IsApexPoint (ObeliskV3.verticalSetpoint p)
-/
#guard_msgs in
#check ObeliskV3.pair_below_one

/-! ## `ObeliskV6/Analysis/V3/Canon/Geometry.lean` -/

/--
info: def ObeliskV3.D : {α : Type} → [Lean.Grind.CommRing α] → α → α :=
fun {α : Type} [Lean.Grind.CommRing α] (h : α) => 1 - h
-/
#guard_msgs in
#print ObeliskV3.D

/--
info: def ObeliskV3.InCone : {α Θ : Type} → [Lean.Grind.CommRing α] → [LE α] → ObeliskV3.Pt α Θ → Prop :=
fun {α Θ : Type} [Lean.Grind.CommRing α] [LE α] (p : ObeliskV3.Pt α Θ) => 0 ≤ p.h ∧ p.h ≤ 1 ∧ 0 ≤ p.r ∧ p.r ≤ 1 - p.h
-/
#guard_msgs in
#print ObeliskV3.InCone

/--
info: def ObeliskV3.OnConicalSurface : {α Θ : Type} → [Lean.Grind.CommRing α] → [LE α] → ObeliskV3.Pt α Θ → Prop :=
fun {α Θ : Type} [Lean.Grind.CommRing α] [LE α] (p : ObeliskV3.Pt α Θ) => ObeliskV3.InCone p ∧ p.r = 1 - p.h
-/
#guard_msgs in
#print ObeliskV3.OnConicalSurface

/--
info: def ObeliskV3.IsExteriorSite : {α Θ : Type} → [Lean.Grind.CommRing α] → [LE α] → [LT α] → ObeliskV3.Pt α Θ → Prop :=
fun {α Θ : Type} [Lean.Grind.CommRing α] [LE α] [LT α] (p : ObeliskV3.Pt α Θ) => 0 ≤ p.h ∧ p.h < 1 ∧ 1 - p.h ≤ p.r
-/
#guard_msgs in
#print ObeliskV3.IsExteriorSite

/--
info: def ObeliskV3.radialSetpoint : {α Θ : Type} → [Lean.Grind.CommRing α] → ObeliskV3.Pt α Θ → ObeliskV3.Pt α Θ :=
fun {α Θ : Type} [Lean.Grind.CommRing α] (p : ObeliskV3.Pt α Θ) => { r := 1 - p.h, θ := p.θ, h := p.h }
-/
#guard_msgs in
#print ObeliskV3.radialSetpoint

/--
info: def ObeliskV3.verticalSetpoint : {α Θ : Type} → [Lean.Grind.CommRing α] → ObeliskV3.Pt α Θ → ObeliskV3.Pt α Θ :=
fun {α Θ : Type} [Lean.Grind.CommRing α] (p : ObeliskV3.Pt α Θ) => { r := p.r, θ := p.θ, h := 1 - p.r }
-/
#guard_msgs in
#print ObeliskV3.verticalSetpoint

/--
info: def ObeliskV3.TwoSetpointAdmissible : {α Θ : Type} → [Lean.Grind.CommRing α] → [LE α] → ObeliskV3.Pt α Θ → Prop :=
fun {α Θ : Type} [Lean.Grind.CommRing α] [LE α] (p : ObeliskV3.Pt α Θ) =>
  ObeliskV3.InCone (ObeliskV3.radialSetpoint p) ∧ ObeliskV3.InCone (ObeliskV3.verticalSetpoint p)
-/
#guard_msgs in
#print ObeliskV3.TwoSetpointAdmissible

/--
info: def ObeliskV3.IsCell : {α Θ : Type} → [Lean.Grind.CommRing α] → [LE α] → [LT α] → ObeliskV3.Pt α Θ → Prop :=
fun {α Θ : Type} [Lean.Grind.CommRing α] [LE α] [LT α] (p : ObeliskV3.Pt α Θ) =>
  ObeliskV3.IsExteriorSite p ∧ ObeliskV3.TwoSetpointAdmissible p
-/
#guard_msgs in
#print ObeliskV3.IsCell

/--
info: def ObeliskV3.InCellDomain : {α Θ : Type} → [Lean.Grind.CommRing α] → [LE α] → [LT α] → ObeliskV3.Pt α Θ → Prop :=
fun {α Θ : Type} [Lean.Grind.CommRing α] [LE α] [LT α] (p : ObeliskV3.Pt α Θ) =>
  0 ≤ p.h ∧ p.h < 1 ∧ 1 - p.h ≤ p.r ∧ p.r ≤ 1
-/
#guard_msgs in
#print ObeliskV3.InCellDomain

/--
info: def ObeliskV3.departure : {α Θ : Type} → [Lean.Grind.CommRing α] → ObeliskV3.Pt α Θ → α :=
fun {α Θ : Type} [Lean.Grind.CommRing α] (p : ObeliskV3.Pt α Θ) => p.r + p.h - 1
-/
#guard_msgs in
#print ObeliskV3.departure

/--
info: def ObeliskV3.radialArm : {α Θ : Type} → [Lean.Grind.CommRing α] → ObeliskV3.Pt α Θ → α :=
fun {α Θ : Type} [Lean.Grind.CommRing α] (p : ObeliskV3.Pt α Θ) => p.r - (ObeliskV3.radialSetpoint p).r
-/
#guard_msgs in
#print ObeliskV3.radialArm

/--
info: def ObeliskV3.verticalArm : {α Θ : Type} → [Lean.Grind.CommRing α] → ObeliskV3.Pt α Θ → α :=
fun {α Θ : Type} [Lean.Grind.CommRing α] (p : ObeliskV3.Pt α Θ) => p.h - (ObeliskV3.verticalSetpoint p).h
-/
#guard_msgs in
#print ObeliskV3.verticalArm

/--
info: 'ObeliskV3.radialSetpoint_keeps_θ_h' does not depend on any axioms
-/
#guard_msgs in
#print axioms ObeliskV3.radialSetpoint_keeps_θ_h

/--
info: ObeliskV3.radialSetpoint_keeps_θ_h {α Θ : Type} [Lean.Grind.CommRing α] (p : ObeliskV3.Pt α Θ) :
  (ObeliskV3.radialSetpoint p).θ = p.θ ∧ (ObeliskV3.radialSetpoint p).h = p.h
-/
#guard_msgs in
#check ObeliskV3.radialSetpoint_keeps_θ_h

/--
info: 'ObeliskV3.verticalSetpoint_keeps_r_θ' does not depend on any axioms
-/
#guard_msgs in
#print axioms ObeliskV3.verticalSetpoint_keeps_r_θ

/--
info: ObeliskV3.verticalSetpoint_keeps_r_θ {α Θ : Type} [Lean.Grind.CommRing α] (p : ObeliskV3.Pt α Θ) :
  (ObeliskV3.verticalSetpoint p).r = p.r ∧ (ObeliskV3.verticalSetpoint p).θ = p.θ
-/
#guard_msgs in
#check ObeliskV3.verticalSetpoint_keeps_r_θ

/--
info: 'ObeliskV3.radialArm_eq_departure' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3.radialArm_eq_departure

/--
info: ObeliskV3.radialArm_eq_departure {α Θ : Type} [Lean.Grind.CommRing α] (p : ObeliskV3.Pt α Θ) :
  ObeliskV3.radialArm p = ObeliskV3.departure p
-/
#guard_msgs in
#check ObeliskV3.radialArm_eq_departure

/--
info: 'ObeliskV3.verticalArm_eq_departure' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3.verticalArm_eq_departure

/--
info: ObeliskV3.verticalArm_eq_departure {α Θ : Type} [Lean.Grind.CommRing α] (p : ObeliskV3.Pt α Θ) :
  ObeliskV3.verticalArm p = ObeliskV3.departure p
-/
#guard_msgs in
#check ObeliskV3.verticalArm_eq_departure

/--
info: 'ObeliskV3.arms_equal' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3.arms_equal

/--
info: ObeliskV3.arms_equal {α Θ : Type} [Lean.Grind.CommRing α] (p : ObeliskV3.Pt α Θ) :
  ObeliskV3.radialArm p = ObeliskV3.verticalArm p
-/
#guard_msgs in
#check ObeliskV3.arms_equal

/--
info: 'ObeliskV3.arm_displacements' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3.arm_displacements

/--
info: ObeliskV3.arm_displacements {α Θ : Type} [Lean.Grind.CommRing α] (p : ObeliskV3.Pt α Θ) :
  p.r - (ObeliskV3.radialSetpoint p).r = ObeliskV3.departure p ∧
    p.h - (ObeliskV3.radialSetpoint p).h = 0 ∧
      p.r - (ObeliskV3.verticalSetpoint p).r = 0 ∧ p.h - (ObeliskV3.verticalSetpoint p).h = ObeliskV3.departure p
-/
#guard_msgs in
#check ObeliskV3.arm_displacements

/--
info: 'ObeliskV3.arms_orthogonal' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3.arms_orthogonal

/--
info: ObeliskV3.arms_orthogonal {α Θ : Type} [Lean.Grind.CommRing α] (p : ObeliskV3.Pt α Θ) :
  (p.r - (ObeliskV3.radialSetpoint p).r) * (p.r - (ObeliskV3.verticalSetpoint p).r) +
      (p.h - (ObeliskV3.radialSetpoint p).h) * (p.h - (ObeliskV3.verticalSetpoint p).h) =
    0
-/
#guard_msgs in
#check ObeliskV3.arms_orthogonal

/--
info: 'ObeliskV3.arms_sq_length' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3.arms_sq_length

/--
info: ObeliskV3.arms_sq_length {α Θ : Type} [Lean.Grind.CommRing α] (p : ObeliskV3.Pt α Θ) :
  (p.r - (ObeliskV3.radialSetpoint p).r) ^ 2 + (p.h - (ObeliskV3.radialSetpoint p).h) ^ 2 = ObeliskV3.departure p ^ 2 ∧
    (p.r - (ObeliskV3.verticalSetpoint p).r) ^ 2 + (p.h - (ObeliskV3.verticalSetpoint p).h) ^ 2 =
      ObeliskV3.departure p ^ 2
-/
#guard_msgs in
#check ObeliskV3.arms_sq_length

/--
info: 'ObeliskV3.departure_eq_r_sub_D' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3.departure_eq_r_sub_D

/--
info: ObeliskV3.departure_eq_r_sub_D {α Θ : Type} [Lean.Grind.CommRing α] (p : ObeliskV3.Pt α Θ) :
  ObeliskV3.departure p = p.r - (1 - p.h) ∧ ObeliskV3.departure p = p.r - ObeliskV3.D p.h
-/
#guard_msgs in
#check ObeliskV3.departure_eq_r_sub_D

/--
info: 'ObeliskV3.departure_eq_height_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3.departure_eq_height_iff

/--
info: ObeliskV3.departure_eq_height_iff {α Θ : Type} [Lean.Grind.CommRing α] (p : ObeliskV3.Pt α Θ) :
  ObeliskV3.departure p = p.h ↔ p.r = 1
-/
#guard_msgs in
#check ObeliskV3.departure_eq_height_iff

/--
info: 'ObeliskV3.departure_eq_zero_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3.departure_eq_zero_iff

/--
info: ObeliskV3.departure_eq_zero_iff {α Θ : Type} [Lean.Grind.CommRing α] (p : ObeliskV3.Pt α Θ) :
  ObeliskV3.departure p = 0 ↔ p.r = 1 - p.h
-/
#guard_msgs in
#check ObeliskV3.departure_eq_zero_iff

/--
info: 'ObeliskV3.exteriorSite_off_centerline' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3.exteriorSite_off_centerline

/--
info: ObeliskV3.exteriorSite_off_centerline {α Θ : Type} [Lean.Grind.CommRing α] [LE α] [LT α] [Std.IsLinearOrder α]
  [Std.LawfulOrderLT α] [Lean.Grind.OrderedRing α] (p : ObeliskV3.Pt α Θ) (hp : ObeliskV3.IsExteriorSite p) :
  0 < ObeliskV3.D p.h ∧ 0 < p.r
-/
#guard_msgs in
#check ObeliskV3.exteriorSite_off_centerline

/--
info: 'ObeliskV3.interior_not_exteriorSite' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3.interior_not_exteriorSite

/--
info: ObeliskV3.interior_not_exteriorSite {α Θ : Type} [Lean.Grind.CommRing α] [LE α] [LT α] [Std.IsLinearOrder α]
  [Std.LawfulOrderLT α] [Lean.Grind.OrderedRing α] (p : ObeliskV3.Pt α Θ) (hr : p.r < 1 - p.h) :
  ¬ObeliskV3.IsExteriorSite p
-/
#guard_msgs in
#check ObeliskV3.interior_not_exteriorSite

/--
info: 'ObeliskV3.radialSetpoint_valid' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3.radialSetpoint_valid

/--
info: ObeliskV3.radialSetpoint_valid {α Θ : Type} [Lean.Grind.CommRing α] [LE α] [LT α] [Std.IsLinearOrder α]
  [Std.LawfulOrderLT α] [Lean.Grind.OrderedRing α] (p : ObeliskV3.Pt α Θ) (hp : ObeliskV3.IsExteriorSite p) :
  ObeliskV3.OnConicalSurface (ObeliskV3.radialSetpoint p)
-/
#guard_msgs in
#check ObeliskV3.radialSetpoint_valid

/--
info: 'ObeliskV3.verticalSetpoint_valid_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3.verticalSetpoint_valid_iff

/--
info: ObeliskV3.verticalSetpoint_valid_iff {α Θ : Type} [Lean.Grind.CommRing α] [LE α] [LT α] [Std.IsLinearOrder α]
  [Std.LawfulOrderLT α] [Lean.Grind.OrderedRing α] (p : ObeliskV3.Pt α Θ) :
  ObeliskV3.InCone (ObeliskV3.verticalSetpoint p) ↔ 0 ≤ p.r ∧ p.r ≤ 1
-/
#guard_msgs in
#check ObeliskV3.verticalSetpoint_valid_iff

/--
info: 'ObeliskV3.verticalSetpoint_on_surface' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3.verticalSetpoint_on_surface

/--
info: ObeliskV3.verticalSetpoint_on_surface {α Θ : Type} [Lean.Grind.CommRing α] [LE α] [LT α] [Std.IsLinearOrder α]
  [Std.LawfulOrderLT α] [Lean.Grind.OrderedRing α] (p : ObeliskV3.Pt α Θ)
  (hv : ObeliskV3.InCone (ObeliskV3.verticalSetpoint p)) : ObeliskV3.OnConicalSurface (ObeliskV3.verticalSetpoint p)
-/
#guard_msgs in
#check ObeliskV3.verticalSetpoint_on_surface

/--
info: 'ObeliskV3.radial_admissibility_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3.radial_admissibility_bound

/--
info: ObeliskV3.radial_admissibility_bound {α Θ : Type} [Lean.Grind.CommRing α] [LE α] [LT α] [Std.IsLinearOrder α]
  [Std.LawfulOrderLT α] [Lean.Grind.OrderedRing α] (p : ObeliskV3.Pt α Θ) (hp : ObeliskV3.IsExteriorSite p) :
  ObeliskV3.TwoSetpointAdmissible p ↔ 1 - p.h ≤ p.r ∧ p.r ≤ 1
-/
#guard_msgs in
#check ObeliskV3.radial_admissibility_bound

/--
info: 'ObeliskV3.admissible_radius_range' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3.admissible_radius_range

/--
info: ObeliskV3.admissible_radius_range {α Θ : Type} [Lean.Grind.CommRing α] [LE α] [LT α] [Std.IsLinearOrder α]
  [Std.LawfulOrderLT α] [Lean.Grind.OrderedRing α] (p : ObeliskV3.Pt α Θ) (hp : ObeliskV3.IsExteriorSite p)
  (ha : ObeliskV3.TwoSetpointAdmissible p) : 0 < p.r ∧ p.r ≤ 1
-/
#guard_msgs in
#check ObeliskV3.admissible_radius_range

/--
info: 'ObeliskV3.verticalSetpoint_invalid_beyond_unit_radius' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3.verticalSetpoint_invalid_beyond_unit_radius

/--
info: ObeliskV3.verticalSetpoint_invalid_beyond_unit_radius {α Θ : Type} [Lean.Grind.CommRing α] [LE α] [LT α]
  [Std.IsLinearOrder α] [Std.LawfulOrderLT α] [Lean.Grind.OrderedRing α] (p : ObeliskV3.Pt α Θ) (hr : 1 < p.r) :
  (ObeliskV3.verticalSetpoint p).h < 0 ∧ ¬ObeliskV3.InCone (ObeliskV3.verticalSetpoint p)
-/
#guard_msgs in
#check ObeliskV3.verticalSetpoint_invalid_beyond_unit_radius

/--
info: 'ObeliskV3.isCell_iff_inCellDomain' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3.isCell_iff_inCellDomain

/--
info: ObeliskV3.isCell_iff_inCellDomain {α Θ : Type} [Lean.Grind.CommRing α] [LE α] [LT α] [Std.IsLinearOrder α]
  [Std.LawfulOrderLT α] [Lean.Grind.OrderedRing α] (p : ObeliskV3.Pt α Θ) :
  ObeliskV3.IsCell p ↔ ObeliskV3.InCellDomain p
-/
#guard_msgs in
#check ObeliskV3.isCell_iff_inCellDomain

/--
info: 'ObeliskV3.no_cell_beyond_unit_radius' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3.no_cell_beyond_unit_radius

/--
info: ObeliskV3.no_cell_beyond_unit_radius {α Θ : Type} [Lean.Grind.CommRing α] [LE α] [LT α] [Std.IsLinearOrder α]
  [Std.LawfulOrderLT α] [Lean.Grind.OrderedRing α] (p : ObeliskV3.Pt α Θ) (hr : 1 < p.r) : ¬ObeliskV3.IsCell p
-/
#guard_msgs in
#check ObeliskV3.no_cell_beyond_unit_radius

/--
info: 'ObeliskV3.no_cell_at_apex_level' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3.no_cell_at_apex_level

/--
info: ObeliskV3.no_cell_at_apex_level {α Θ : Type} [Lean.Grind.CommRing α] [LE α] [LT α] [Std.IsLinearOrder α]
  [Std.LawfulOrderLT α] [Lean.Grind.OrderedRing α] (p : ObeliskV3.Pt α Θ) (hh : p.h = 1) : ¬ObeliskV3.IsCell p
-/
#guard_msgs in
#check ObeliskV3.no_cell_at_apex_level

/--
info: 'ObeliskV3.arm_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3.arm_nonneg

/--
info: ObeliskV3.arm_nonneg {α Θ : Type} [Lean.Grind.CommRing α] [LE α] [LT α] [Std.IsLinearOrder α] [Std.LawfulOrderLT α]
  [Lean.Grind.OrderedRing α] (p : ObeliskV3.Pt α Θ) (hp : ObeliskV3.IsCell p) :
  0 ≤ ObeliskV3.radialArm p ∧ 0 ≤ ObeliskV3.verticalArm p
-/
#guard_msgs in
#check ObeliskV3.arm_nonneg

/--
info: 'ObeliskV3.departure_bounds' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3.departure_bounds

/--
info: ObeliskV3.departure_bounds {α Θ : Type} [Lean.Grind.CommRing α] [LE α] [LT α] [Std.IsLinearOrder α]
  [Std.LawfulOrderLT α] [Lean.Grind.OrderedRing α] (p : ObeliskV3.Pt α Θ) (hp : ObeliskV3.IsCell p) :
  0 ≤ ObeliskV3.departure p ∧ ObeliskV3.departure p ≤ p.h
-/
#guard_msgs in
#check ObeliskV3.departure_bounds

/--
info: 'ObeliskV3.base_closure' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3.base_closure

/--
info: ObeliskV3.base_closure {α Θ : Type} [Lean.Grind.CommRing α] [LE α] [LT α] [Std.IsLinearOrder α] [Std.LawfulOrderLT α]
  [Lean.Grind.OrderedRing α] (p : ObeliskV3.Pt α Θ) (hp : ObeliskV3.IsCell p) (hh : p.h = 0) :
  p.r = 1 ∧ ObeliskV3.departure p = 0
-/
#guard_msgs in
#check ObeliskV3.base_closure

/--
info: 'ObeliskV3.edge_base' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3.edge_base

/--
info: ObeliskV3.edge_base {α Θ : Type} [Lean.Grind.CommRing α] [LE α] [LT α] [Std.IsLinearOrder α] [Std.LawfulOrderLT α]
  [Lean.Grind.OrderedRing α] (p : ObeliskV3.Pt α Θ) (hp : ObeliskV3.IsCell p) (hh : p.h = 0) :
  p = { r := 1, θ := p.θ, h := 0 } ∧ ObeliskV3.radialSetpoint p = p ∧ ObeliskV3.verticalSetpoint p = p
-/
#guard_msgs in
#check ObeliskV3.edge_base

/--
info: 'ObeliskV3.edge_outerBound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3.edge_outerBound

/--
info: ObeliskV3.edge_outerBound {α Θ : Type} [Lean.Grind.CommRing α] [LE α] [LT α] [Std.IsLinearOrder α] [Std.LawfulOrderLT α]
  [Lean.Grind.OrderedRing α] (θ : Θ) (h : α) (h0 : 0 ≤ h) (h1 : h < 1) :
  ObeliskV3.IsCell { r := 1, θ := θ, h := h } ∧
    ObeliskV3.verticalSetpoint { r := 1, θ := θ, h := h } = { r := 1, θ := θ, h := 0 } ∧
      ObeliskV3.radialSetpoint { r := 1, θ := θ, h := h } = { r := 1 - h, θ := θ, h := h } ∧
        ObeliskV3.departure { r := 1, θ := θ, h := h } = h
-/
#guard_msgs in
#check ObeliskV3.edge_outerBound

/--
info: 'ObeliskV3.edge_conicalSurface' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3.edge_conicalSurface

/--
info: ObeliskV3.edge_conicalSurface {α Θ : Type} [Lean.Grind.CommRing α] [LE α] [LT α] [Std.IsLinearOrder α]
  [Std.LawfulOrderLT α] [Lean.Grind.OrderedRing α] (θ : Θ) (h : α) (h0 : 0 ≤ h) (h1 : h < 1) :
  ObeliskV3.IsCell { r := 1 - h, θ := θ, h := h } ∧
    ObeliskV3.InCone { r := 1 - h, θ := θ, h := h } ∧
      ObeliskV3.departure { r := 1 - h, θ := θ, h := h } = 0 ∧
        ObeliskV3.radialSetpoint { r := 1 - h, θ := θ, h := h } = { r := 1 - h, θ := θ, h := h } ∧
          ObeliskV3.verticalSetpoint { r := 1 - h, θ := θ, h := h } = { r := 1 - h, θ := θ, h := h }
-/
#guard_msgs in
#check ObeliskV3.edge_conicalSurface

/-! ## `ObeliskV6/Analysis/V3/Canon/Measurement.lean` -/

/--
info: 'ObeliskV3.gap_eq_volume_outside_cone' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3.gap_eq_volume_outside_cone

/--
info: ObeliskV3.gap_eq_volume_outside_cone {α : Type} [Lean.Grind.CommRing α] (volS volC volRest : α)
  (additive : volS = volC + volRest) : volS - volC = volRest
-/
#guard_msgs in
#check ObeliskV3.gap_eq_volume_outside_cone

/--
info: 'ObeliskV3.gap_eq_zero_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3.gap_eq_zero_iff

/--
info: ObeliskV3.gap_eq_zero_iff {α : Type} [Lean.Grind.CommRing α] (volS volC volRest : α)
  (additive : volS = volC + volRest) : volS - volC = 0 ↔ volRest = 0
-/
#guard_msgs in
#check ObeliskV3.gap_eq_zero_iff

/--
info: def ObeliskV3.forwardDifference : {α : Type} → [Lean.Grind.CommRing α] → {T : Type} → (T → α) → T → T → α :=
fun {α : Type} [Lean.Grind.CommRing α] {T : Type} (Q : T → α) (t' t : T) => Q t - Q t'
-/
#guard_msgs in
#print ObeliskV3.forwardDifference

/--
info: def ObeliskV3.dG : {α : Type} → [Lean.Grind.CommRing α] → {T : Type} → (T → α) → T → T → α :=
fun {α : Type} [Lean.Grind.CommRing α] {T : Type} (G : T → α) (t' t : T) => G t' - G t
-/
#guard_msgs in
#print ObeliskV3.dG

/--
info: 'ObeliskV3.dG_eq_neg_forwardDifference' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3.dG_eq_neg_forwardDifference

/--
info: ObeliskV3.dG_eq_neg_forwardDifference {α : Type} [Lean.Grind.CommRing α] {T : Type} (G : T → α) (t' t : T) :
  ObeliskV3.dG G t' t = -ObeliskV3.forwardDifference G t' t
-/
#guard_msgs in
#check ObeliskV3.dG_eq_neg_forwardDifference

/--
info: 'ObeliskV3.dG_swap' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3.dG_swap

/--
info: ObeliskV3.dG_swap {α : Type} [Lean.Grind.CommRing α] {T : Type} (G : T → α) (t' t : T) :
  ObeliskV3.dG G t t' = -ObeliskV3.dG G t' t
-/
#guard_msgs in
#check ObeliskV3.dG_swap

/--
info: def ObeliskV3.vProduct : {α : Type} → [Lean.Grind.CommRing α] → α → α → α :=
fun {α : Type} [Lean.Grind.CommRing α] (l2 l3 : α) => l2 * l3
-/
#guard_msgs in
#print ObeliskV3.vProduct

/--
info: 'ObeliskV3.gap_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3.gap_nonneg

/--
info: ObeliskV3.gap_nonneg {α : Type} [Lean.Grind.CommRing α] [LE α] [LT α] [Std.IsLinearOrder α] [Std.LawfulOrderLT α]
  [Lean.Grind.OrderedRing α] (volS volC volRest : α) (additive : volS = volC + volRest) (rest_nonneg : 0 ≤ volRest) :
  0 ≤ volS - volC
-/
#guard_msgs in
#check ObeliskV3.gap_nonneg

/--
info: 'ObeliskV3.l2ext_eq_zero_of_inoperative' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3.l2ext_eq_zero_of_inoperative

/--
info: ObeliskV3.l2ext_eq_zero_of_inoperative {α : Type} [Lean.Grind.CommRing α] [LE α] [LT α] [Std.IsLinearOrder α]
  [Std.LawfulOrderLT α] [Lean.Grind.OrderedRing α] (l2ext : α) (l1 : Bool) (range : 0 ≤ l2ext ∧ l2ext ≤ 1)
  (positive_iff : 0 < l2ext ↔ l1 = true) (inoperative : l1 = false) : l2ext = 0
-/
#guard_msgs in
#check ObeliskV3.l2ext_eq_zero_of_inoperative

/--
info: 'ObeliskV3.dG_sign' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3.dG_sign

/--
info: ObeliskV3.dG_sign {α : Type} [Lean.Grind.CommRing α] [LE α] [LT α] [Std.IsLinearOrder α] [Std.LawfulOrderLT α]
  [Lean.Grind.OrderedRing α] {T : Type} (G : T → α) (t' t : T) :
  (0 < ObeliskV3.dG G t' t ↔ G t < G t') ∧
    (ObeliskV3.dG G t' t = 0 ↔ G t' = G t) ∧ (ObeliskV3.dG G t' t < 0 ↔ G t' < G t)
-/
#guard_msgs in
#check ObeliskV3.dG_sign

/--
info: 'ObeliskV3.normalizer_never_reaches_bounds' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3.normalizer_never_reaches_bounds

/--
info: ObeliskV3.normalizer_never_reaches_bounds {α : Type} [Lean.Grind.CommRing α] [LE α] [LT α] [Std.IsLinearOrder α]
  [Std.LawfulOrderLT α] [Lean.Grind.OrderedRing α] (n : α → α) (increasing : ∀ (x y : α), x < y → n x < n y)
  (range : ∀ (x : α), -1 ≤ n x ∧ n x ≤ 1) (x : α) : -1 < n x ∧ n x < 1
-/
#guard_msgs in
#check ObeliskV3.normalizer_never_reaches_bounds

/--
info: 'ObeliskV3.normalizer_sign' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3.normalizer_sign

/--
info: ObeliskV3.normalizer_sign {α : Type} [Lean.Grind.CommRing α] [LE α] [LT α] [Std.IsLinearOrder α] [Std.LawfulOrderLT α]
  [Lean.Grind.OrderedRing α] (n : α → α) (increasing : ∀ (x y : α), x < y → n x < n y) (zero : n 0 = 0) (x : α) :
  (0 < n x ↔ 0 < x) ∧ (n x = 0 ↔ x = 0) ∧ (n x < 0 ↔ x < 0)
-/
#guard_msgs in
#check ObeliskV3.normalizer_sign

/--
info: 'ObeliskV3.rG_bounds' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3.rG_bounds

/--
info: ObeliskV3.rG_bounds {α : Type} [Lean.Grind.CommRing α] [LE α] [LT α] [Std.IsLinearOrder α] [Std.LawfulOrderLT α]
  [Lean.Grind.OrderedRing α] {T : Type} (n : α → α) (increasing : ∀ (x y : α), x < y → n x < n y)
  (range : ∀ (x : α), -1 ≤ n x ∧ n x ≤ 1) (G : T → α) (t' t : T) :
  -1 < n (ObeliskV3.dG G t' t) ∧ n (ObeliskV3.dG G t' t) < 1
-/
#guard_msgs in
#check ObeliskV3.rG_bounds

/--
info: 'ObeliskV3.rG_sign' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3.rG_sign

/--
info: ObeliskV3.rG_sign {α : Type} [Lean.Grind.CommRing α] [LE α] [LT α] [Std.IsLinearOrder α] [Std.LawfulOrderLT α]
  [Lean.Grind.OrderedRing α] {T : Type} (n : α → α) (increasing : ∀ (x y : α), x < y → n x < n y) (zero : n 0 = 0)
  (G : T → α) (t' t : T) : (0 < n (ObeliskV3.dG G t' t) ↔ G t < G t') ∧ (n (ObeliskV3.dG G t' t) = 0 ↔ G t' = G t)
-/
#guard_msgs in
#check ObeliskV3.rG_sign

/--
info: 'ObeliskV3.vProduct_bounds' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3.vProduct_bounds

/--
info: ObeliskV3.vProduct_bounds {α : Type} [Lean.Grind.CommRing α] [LE α] [LT α] [Std.IsLinearOrder α] [Std.LawfulOrderLT α]
  [Lean.Grind.OrderedRing α] (l2 g : α) (h0 : 0 ≤ l2) (h1 : l2 ≤ 1) (g0 : 0 ≤ g) :
  0 ≤ ObeliskV3.vProduct l2 g ∧ ObeliskV3.vProduct l2 g ≤ g
-/
#guard_msgs in
#check ObeliskV3.vProduct_bounds

/--
info: 'ObeliskV3.product_not_injective' does not depend on any axioms
-/
#guard_msgs in
#print axioms ObeliskV3.product_not_injective

/--
info: ObeliskV3.product_not_injective : ∃ (a : ℤ) (b : ℤ) (c : ℤ) (d : ℤ), (a, b) ≠ (c, d) ∧ a * b = c * d
-/
#guard_msgs in
#check ObeliskV3.product_not_injective

/--
info: def ObeliskV3.OperativeOnClosedSpan : {T : Type} → [LE T] → (T → Bool) → T → T → Prop :=
fun {T : Type} [LE T] (l1 : T → Bool) (t' t : T) => ∀ (s : T), t' ≤ s → s ≤ t → l1 s = true
-/
#guard_msgs in
#print ObeliskV3.OperativeOnClosedSpan

/--
info: def ObeliskV3.OperativeOnHalfOpenWindow : {T : Type} → [LE T] → [LT T] → (T → Bool) → T → T → Prop :=
fun {T : Type} [LE T] [LT T] (l1 : T → Bool) (t' t : T) => ∀ (s : T), t' < s → s ≤ t → l1 s = true
-/
#guard_msgs in
#print ObeliskV3.OperativeOnHalfOpenWindow

/--
info: 'ObeliskV3.closedSpan_includes_endpoints' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ObeliskV3.closedSpan_includes_endpoints

/--
info: ObeliskV3.closedSpan_includes_endpoints {T : Type} [LE T] [LT T] [Std.IsLinearOrder T] [Std.LawfulOrderLT T]
  (l1 : T → Bool) (t' t : T) (ht : t' < t) (h : ObeliskV3.OperativeOnClosedSpan l1 t' t) : l1 t' = true ∧ l1 t = true
-/
#guard_msgs in
#check ObeliskV3.closedSpan_includes_endpoints

/--
info: 'ObeliskV3.closedSpan_implies_halfOpenWindow' does not depend on any axioms
-/
#guard_msgs in
#print axioms ObeliskV3.closedSpan_implies_halfOpenWindow

/--
info: ObeliskV3.closedSpan_implies_halfOpenWindow {T : Type} [LE T] [LT T] [Std.LawfulOrderLT T] (l1 : T → Bool) (t' t : T)
  (h : ObeliskV3.OperativeOnClosedSpan l1 t' t) : ObeliskV3.OperativeOnHalfOpenWindow l1 t' t
-/
#guard_msgs in
#check ObeliskV3.closedSpan_implies_halfOpenWindow

/--
info: 'ObeliskV3.closedSpan_iff_halfOpenWindow_and_early' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3.closedSpan_iff_halfOpenWindow_and_early

/--
info: ObeliskV3.closedSpan_iff_halfOpenWindow_and_early {T : Type} [LE T] [LT T] [Std.IsLinearOrder T] [Std.LawfulOrderLT T]
  (l1 : T → Bool) (t' t : T) (ht : t' ≤ t) :
  ObeliskV3.OperativeOnClosedSpan l1 t' t ↔ ObeliskV3.OperativeOnHalfOpenWindow l1 t' t ∧ l1 t' = true
-/
#guard_msgs in
#check ObeliskV3.closedSpan_iff_halfOpenWindow_and_early

/--
info: 'ObeliskV3.not_before_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3.not_before_iff

/--
info: ObeliskV3.not_before_iff {T : Type} [LE T] [LT T] [Std.IsLinearOrder T] [Std.LawfulOrderLT T] (t' t : T) :
  ¬t' < t ↔ t ≤ t'
-/
#guard_msgs in
#check ObeliskV3.not_before_iff

/--
info: 'ObeliskV3.halfOpenWindow_does_not_imply_closedSpan' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3.halfOpenWindow_does_not_imply_closedSpan

/--
info: ObeliskV3.halfOpenWindow_does_not_imply_closedSpan :
  ∃ (l1 : ℕ → Bool) (t' : ℕ) (t : ℕ),
    t' < t ∧ ObeliskV3.OperativeOnHalfOpenWindow l1 t' t ∧ ¬ObeliskV3.OperativeOnClosedSpan l1 t' t
-/
#guard_msgs in
#check ObeliskV3.halfOpenWindow_does_not_imply_closedSpan

/--
info: def ObeliskV3.Absent : {T α : Type} → ObeliskV3.TwoEndpointInput T α → Prop :=
fun {T α : Type} (i : ObeliskV3.TwoEndpointInput T α) => i.aSupplied = false
-/
#guard_msgs in
#print ObeliskV3.Absent

/--
info: def ObeliskV3.Inoperative : {T : Type} → [LE T] → {α : Type} → ObeliskV3.TwoEndpointInput T α → Prop :=
fun {T : Type} [LE T] {α : Type} (i : ObeliskV3.TwoEndpointInput T α) =>
  i.aSupplied = true ∧ i.requiresOperativity = true ∧ ∃ (s : T), i.early ≤ s ∧ s ≤ i.late ∧ i.l1 s = false
-/
#guard_msgs in
#print ObeliskV3.Inoperative

/--
info: def ObeliskV3.MalformedDomain : {T : Type} → [LT T] → {α : Type} → ObeliskV3.TwoEndpointInput T α → Prop :=
fun {T : Type} [LT T] {α : Type} (i : ObeliskV3.TwoEndpointInput T α) => ¬i.early < i.late
-/
#guard_msgs in
#print ObeliskV3.MalformedDomain

/--
info: def ObeliskV3.MissingData : {T α : Type} → ObeliskV3.TwoEndpointInput T α → Prop :=
fun {T α : Type} (i : ObeliskV3.TwoEndpointInput T α) => i.qEarly = none ∨ i.qLate = none ∨ i.othersAvailable = false
-/
#guard_msgs in
#print ObeliskV3.MissingData

/--
info: def ObeliskV3.Underspecified : {T : Type} → [LT T] → {α : Type} → ObeliskV3.TwoEndpointInput T α → Prop :=
fun {T : Type} [LT T] {α : Type} (i : ObeliskV3.TwoEndpointInput T α) =>
  ObeliskV3.MalformedDomain i ∨ ObeliskV3.MissingData i
-/
#guard_msgs in
#print ObeliskV3.Underspecified

/--
info: def ObeliskV3.SignUndetermined : {T α : Type} → ObeliskV3.TwoEndpointInput T α → Prop :=
fun {T α : Type} (i : ObeliskV3.TwoEndpointInput T α) => i.qEarly = none ∨ i.qLate = none
-/
#guard_msgs in
#print ObeliskV3.SignUndetermined

/--
info: def ObeliskV3.Evaluable : {T : Type} → [LE T] → [LT T] → {α : Type} → ObeliskV3.TwoEndpointInput T α → Prop :=
fun {T : Type} [LE T] [LT T] {α : Type} (i : ObeliskV3.TwoEndpointInput T α) =>
  i.aSupplied = true ∧
    i.early < i.late ∧
      (∃ (a : α) (b : α), i.qEarly = some a ∧ i.qLate = some b) ∧
        i.othersAvailable = true ∧ (i.requiresOperativity = true → ObeliskV3.OperativeOnClosedSpan i.l1 i.early i.late)
-/
#guard_msgs in
#print ObeliskV3.Evaluable

/--
info: 'ObeliskV3.absent_inoperative_exclusive' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3.absent_inoperative_exclusive

/--
info: ObeliskV3.absent_inoperative_exclusive {T : Type} [LE T] {α : Type} (i : ObeliskV3.TwoEndpointInput T α) :
  ¬(ObeliskV3.Absent i ∧ ObeliskV3.Inoperative i)
-/
#guard_msgs in
#check ObeliskV3.absent_inoperative_exclusive

/--
info: 'ObeliskV3.evaluable_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3.evaluable_iff

/--
info: ObeliskV3.evaluable_iff {T : Type} [LE T] [LT T] {α : Type} (i : ObeliskV3.TwoEndpointInput T α) :
  ObeliskV3.Evaluable i ↔ ¬ObeliskV3.Absent i ∧ ¬ObeliskV3.Inoperative i ∧ ¬ObeliskV3.Underspecified i
-/
#guard_msgs in
#check ObeliskV3.evaluable_iff

/--
info: 'ObeliskV3.not_before_is_malformed' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3.not_before_is_malformed

/--
info: ObeliskV3.not_before_is_malformed {T : Type} [LE T] [LT T] [Std.IsLinearOrder T] [Std.LawfulOrderLT T] {α : Type}
  (i : ObeliskV3.TwoEndpointInput T α) (h : i.late ≤ i.early) :
  ObeliskV3.MalformedDomain i ∧ ObeliskV3.Underspecified i ∧ ¬ObeliskV3.Evaluable i
-/
#guard_msgs in
#check ObeliskV3.not_before_is_malformed

/--
info: 'ObeliskV3.inoperative_at_early_endpoint' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3.inoperative_at_early_endpoint

/--
info: ObeliskV3.inoperative_at_early_endpoint {T : Type} [LE T] [LT T] [Std.IsLinearOrder T] [Std.LawfulOrderLT T] {α : Type}
  (i : ObeliskV3.TwoEndpointInput T α) (ha : i.aSupplied = true) (hreq : i.requiresOperativity = true)
  (hlt : i.early < i.late) (hl : i.l1 i.early = false) : ObeliskV3.Inoperative i ∧ ¬ObeliskV3.Evaluable i
-/
#guard_msgs in
#check ObeliskV3.inoperative_at_early_endpoint

/--
info: 'ObeliskV3.inoperative_depends_on_span_only' does not depend on any axioms
-/
#guard_msgs in
#print axioms ObeliskV3.inoperative_depends_on_span_only

/--
info: ObeliskV3.inoperative_depends_on_span_only {T : Type} [LE T] {α : Type} (i : ObeliskV3.TwoEndpointInput T α)
  (l1' : T → Bool) (agree : ∀ (s : T), i.early ≤ s → s ≤ i.late → l1' s = i.l1 s) :
  ObeliskV3.Inoperative
      { aSupplied := i.aSupplied, early := i.early, late := i.late, l1 := l1',
        requiresOperativity := i.requiresOperativity, qEarly := i.qEarly, qLate := i.qLate,
        othersAvailable := i.othersAvailable } ↔
    ObeliskV3.Inoperative i
-/
#guard_msgs in
#check ObeliskV3.inoperative_depends_on_span_only

/--
info: 'ObeliskV3.signUndetermined_not_evaluable' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3.signUndetermined_not_evaluable

/--
info: ObeliskV3.signUndetermined_not_evaluable {T : Type} [LE T] [LT T] {α : Type} (i : ObeliskV3.TwoEndpointInput T α)
  (h : ObeliskV3.SignUndetermined i) : ObeliskV3.MissingData i ∧ ¬ObeliskV3.Evaluable i
-/
#guard_msgs in
#check ObeliskV3.signUndetermined_not_evaluable

/--
info: def ObeliskV3.readingDG : {T : Type} → ObeliskV3.TwoEndpointInput T ℤ → Option ℤ :=
fun {T : Type} (i : ObeliskV3.TwoEndpointInput T ℤ) =>
  match i.qEarly, i.qLate with
  | some a, some b => some (a - b)
  | x, x_1 => none
-/
#guard_msgs in
#print ObeliskV3.readingDG

/--
info: 'ObeliskV3.valid_numerical_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3.valid_numerical_zero

/--
info: ObeliskV3.valid_numerical_zero :
  ∃ (i : ObeliskV3.TwoEndpointInput ℕ ℤ),
    ObeliskV3.Evaluable i ∧
      ObeliskV3.readingDG i = some 0 ∧ ¬ObeliskV3.Absent i ∧ ¬ObeliskV3.Inoperative i ∧ ¬ObeliskV3.Underspecified i
-/
#guard_msgs in
#check ObeliskV3.valid_numerical_zero

/--
info: 'ObeliskV3.inoperative_is_not_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3.inoperative_is_not_zero

/--
info: ObeliskV3.inoperative_is_not_zero :
  ∃ (i : ObeliskV3.TwoEndpointInput ℕ ℤ),
    ObeliskV3.readingDG i = some 0 ∧ ObeliskV3.Inoperative i ∧ ¬ObeliskV3.Evaluable i
-/
#guard_msgs in
#check ObeliskV3.inoperative_is_not_zero

/--
info: 'ObeliskV3.reasons_can_hold_together' does not depend on any axioms
-/
#guard_msgs in
#print axioms ObeliskV3.reasons_can_hold_together

/--
info: ObeliskV3.reasons_can_hold_together :
  ∃ (i : ObeliskV3.TwoEndpointInput ℕ ℤ),
    ObeliskV3.Absent i ∧ ObeliskV3.MalformedDomain i ∧ ObeliskV3.MissingData i ∧ ObeliskV3.SignUndetermined i
-/
#guard_msgs in
#check ObeliskV3.reasons_can_hold_together

/--
info: 'ObeliskV3.inoperative_and_underspecified_together' does not depend on any axioms
-/
#guard_msgs in
#print axioms ObeliskV3.inoperative_and_underspecified_together

/--
info: ObeliskV3.inoperative_and_underspecified_together :
  ∃ (i : ObeliskV3.TwoEndpointInput ℕ ℤ), ObeliskV3.Inoperative i ∧ ObeliskV3.Underspecified i
-/
#guard_msgs in
#check ObeliskV3.inoperative_and_underspecified_together

/-! ## `ObeliskV6/Analysis/V3/Canon/State.lean` -/

/--
info: def ObeliskV3.gapOf : {State Config Region α : Type} →
  [Sub α] → (State → Config) → (Config → Region) → (Region → α) → α → State → α :=
fun {State Config Region α : Type} [Sub α] (Cfg : State → Config) (S : Config → Region) (vol : Region → α) (volC : α)
    (X : State) =>
  vol (S (Cfg X)) - volC
-/
#guard_msgs in
#print ObeliskV3.gapOf

/--
info: 'ObeliskV3.gap_depends_on_configuration_only' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ObeliskV3.gap_depends_on_configuration_only

/--
info: ObeliskV3.gap_depends_on_configuration_only {State Config Region α : Type} [Sub α] (Cfg : State → Config)
  (S : Config → Region) (vol : Region → α) (volC : α) (X Y : State) (h : Cfg X = Cfg Y) :
  ObeliskV3.gapOf Cfg S vol volC X = ObeliskV3.gapOf Cfg S vol volC Y
-/
#guard_msgs in
#check ObeliskV3.gap_depends_on_configuration_only

/--
info: def ObeliskV3.ToyState.stepWithHistory : ObeliskV3.ToyState → ObeliskV3.ToyState :=
fun (x : ObeliskV3.ToyState) => { cfg := x.cfg ^^ x.trace, trace := x.trace }
-/
#guard_msgs in
#print ObeliskV3.ToyState.stepWithHistory

/--
info: def ObeliskV3.ToyState.stepWithoutHistory : ObeliskV3.ToyState → ObeliskV3.ToyState :=
fun (x : ObeliskV3.ToyState) => { cfg := !x.cfg, trace := x.trace }
-/
#guard_msgs in
#print ObeliskV3.ToyState.stepWithoutHistory

/--
info: 'ObeliskV3.same_configuration_different_trace_and_future' does not depend on any axioms
-/
#guard_msgs in
#print axioms ObeliskV3.same_configuration_different_trace_and_future

/--
info: ObeliskV3.same_configuration_different_trace_and_future :
  ∃ (x : ObeliskV3.ToyState) (y : ObeliskV3.ToyState),
    x.cfg = y.cfg ∧ x.trace ≠ y.trace ∧ x.stepWithHistory.cfg ≠ y.stepWithHistory.cfg
-/
#guard_msgs in
#check ObeliskV3.same_configuration_different_trace_and_future

/--
info: 'ObeliskV3.trace_not_recoverable_from_configuration' does not depend on any axioms
-/
#guard_msgs in
#print axioms ObeliskV3.trace_not_recoverable_from_configuration

/--
info: ObeliskV3.trace_not_recoverable_from_configuration : ¬∃ (f : Bool → Bool), ∀ (x : ObeliskV3.ToyState), x.trace = f x.cfg
-/
#guard_msgs in
#check ObeliskV3.trace_not_recoverable_from_configuration

/--
info: 'ObeliskV3.configuration_not_sufficient' does not depend on any axioms
-/
#guard_msgs in
#print axioms ObeliskV3.configuration_not_sufficient

/--
info: ObeliskV3.configuration_not_sufficient :
  ¬∃ (f : Bool → Bool), ∀ (x : ObeliskV3.ToyState), x.stepWithHistory.cfg = f x.cfg
-/
#guard_msgs in
#check ObeliskV3.configuration_not_sufficient

/--
info: 'ObeliskV3.history_dependence_not_required' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ObeliskV3.history_dependence_not_required

/--
info: ObeliskV3.history_dependence_not_required (x y : ObeliskV3.ToyState) :
  x.cfg = y.cfg → x.stepWithoutHistory.cfg = y.stepWithoutHistory.cfg
-/
#guard_msgs in
#check ObeliskV3.history_dependence_not_required

/--
info: 'ObeliskV3.trace_reaches_later_gap_through_transition' does not depend on any axioms
-/
#guard_msgs in
#print axioms ObeliskV3.trace_reaches_later_gap_through_transition

/--
info: ObeliskV3.trace_reaches_later_gap_through_transition (g : Bool → ℕ) (hg : g false ≠ g true) :
  ∃ (x : ObeliskV3.ToyState) (y : ObeliskV3.ToyState),
    g x.cfg = g y.cfg ∧ g x.stepWithHistory.cfg ≠ g y.stepWithHistory.cfg
-/
#guard_msgs in
#check ObeliskV3.trace_reaches_later_gap_through_transition

/-! ## `ObeliskV6/Analysis/V3/Canon/Swap.lean` -/

/--
info: def ObeliskV3.InEo : {α Θ : Type} → [Lean.Grind.CommRing α] → [LE α] → [LT α] → ObeliskV3.Pt α Θ → Prop :=
fun {α Θ : Type} [Lean.Grind.CommRing α] [LE α] [LT α] (p : ObeliskV3.Pt α Θ) =>
  0 ≤ p.h ∧ p.h < 1 ∧ 1 - p.h < p.r ∧ p.r ≤ 1
-/
#guard_msgs in
#print ObeliskV3.InEo

/--
info: def ObeliskV3.InIo : {α Θ : Type} → [Lean.Grind.CommRing α] → [LE α] → [LT α] → ObeliskV3.Pt α Θ → Prop :=
fun {α Θ : Type} [Lean.Grind.CommRing α] [LE α] [LT α] (p : ObeliskV3.Pt α Θ) =>
  0 ≤ p.h ∧ p.h < 1 ∧ 0 < p.r ∧ p.r < 1 - p.h
-/
#guard_msgs in
#print ObeliskV3.InIo

/--
info: def ObeliskV3.InGamma0 : {α Θ : Type} → [Lean.Grind.CommRing α] → [LE α] → [LT α] → ObeliskV3.Pt α Θ → Prop :=
fun {α Θ : Type} [Lean.Grind.CommRing α] [LE α] [LT α] (p : ObeliskV3.Pt α Θ) => 0 ≤ p.h ∧ p.h < 1 ∧ p.r = 1 - p.h
-/
#guard_msgs in
#print ObeliskV3.InGamma0

/--
info: def ObeliskV3.InInterior : {α Θ : Type} → [Lean.Grind.CommRing α] → [LE α] → [LT α] → ObeliskV3.Pt α Θ → Prop :=
fun {α Θ : Type} [Lean.Grind.CommRing α] [LE α] [LT α] (p : ObeliskV3.Pt α Θ) =>
  0 ≤ p.h ∧ p.h < 1 ∧ 0 ≤ p.r ∧ p.r < 1 - p.h
-/
#guard_msgs in
#print ObeliskV3.InInterior

/--
info: def ObeliskV3.swap : {α Θ : Type} → [Lean.Grind.CommRing α] → ObeliskV3.Pt α Θ → ObeliskV3.Pt α Θ :=
fun {α Θ : Type} [Lean.Grind.CommRing α] (p : ObeliskV3.Pt α Θ) => { r := 1 - p.h, θ := p.θ, h := 1 - p.r }
-/
#guard_msgs in
#print ObeliskV3.swap

/--
info: 'ObeliskV3.swap_keeps_θ' does not depend on any axioms
-/
#guard_msgs in
#print axioms ObeliskV3.swap_keeps_θ

/--
info: ObeliskV3.swap_keeps_θ {α Θ : Type} [Lean.Grind.CommRing α] (p : ObeliskV3.Pt α Θ) : (ObeliskV3.swap p).θ = p.θ
-/
#guard_msgs in
#check ObeliskV3.swap_keeps_θ

/--
info: 'ObeliskV3.swap_exchanges_r_D' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3.swap_exchanges_r_D

/--
info: ObeliskV3.swap_exchanges_r_D {α Θ : Type} [Lean.Grind.CommRing α] (p : ObeliskV3.Pt α Θ) :
  (ObeliskV3.swap p).r = ObeliskV3.D p.h ∧ ObeliskV3.D (ObeliskV3.swap p).h = p.r
-/
#guard_msgs in
#check ObeliskV3.swap_exchanges_r_D

/--
info: 'ObeliskV3.swap_swap' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3.swap_swap

/--
info: ObeliskV3.swap_swap {α Θ : Type} [Lean.Grind.CommRing α] (p : ObeliskV3.Pt α Θ) : ObeliskV3.swap (ObeliskV3.swap p) = p
-/
#guard_msgs in
#check ObeliskV3.swap_swap

/--
info: 'ObeliskV3.swap_injective' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3.swap_injective

/--
info: ObeliskV3.swap_injective {α Θ : Type} [Lean.Grind.CommRing α] (p q : ObeliskV3.Pt α Θ)
  (hpq : ObeliskV3.swap p = ObeliskV3.swap q) : p = q
-/
#guard_msgs in
#check ObeliskV3.swap_injective

/--
info: 'ObeliskV3.swap_preserves_sq_dist_to_apex' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3.swap_preserves_sq_dist_to_apex

/--
info: ObeliskV3.swap_preserves_sq_dist_to_apex {α Θ : Type} [Lean.Grind.CommRing α] (p : ObeliskV3.Pt α Θ) :
  (ObeliskV3.swap p).r ^ 2 + (1 - (ObeliskV3.swap p).h) ^ 2 = p.r ^ 2 + (1 - p.h) ^ 2
-/
#guard_msgs in
#check ObeliskV3.swap_preserves_sq_dist_to_apex

/--
info: 'ObeliskV3.swap_apex' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3.swap_apex

/--
info: ObeliskV3.swap_apex {α Θ : Type} [Lean.Grind.CommRing α] (θ : Θ) :
  ObeliskV3.swap { r := 0, θ := θ, h := 1 } = { r := 0, θ := θ, h := 1 }
-/
#guard_msgs in
#check ObeliskV3.swap_apex

/--
info: 'ObeliskV3.swap_affine' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3.swap_affine

/--
info: ObeliskV3.swap_affine {α Θ : Type} [Lean.Grind.CommRing α] (p : ObeliskV3.Pt α Θ) :
  (ObeliskV3.swap p).r = 0 * p.r + -1 * p.h + 1 ∧ (ObeliskV3.swap p).h = -1 * p.r + 0 * p.h + 1
-/
#guard_msgs in
#check ObeliskV3.swap_affine

/--
info: 'ObeliskV3.swap_linear_part_det' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3.swap_linear_part_det

/--
info: ObeliskV3.swap_linear_part_det {α : Type} [Lean.Grind.CommRing α] : 0 * 0 - -1 * -1 = -1
-/
#guard_msgs in
#check ObeliskV3.swap_linear_part_det

/--
info: 'ObeliskV3.swap_linear_part_orthogonal' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3.swap_linear_part_orthogonal

/--
info: ObeliskV3.swap_linear_part_orthogonal {α : Type} [Lean.Grind.CommRing α] :
  0 * 0 + -1 * -1 = 1 ∧ 0 * -1 + -1 * 0 = 0 ∧ -1 * 0 + 0 * -1 = 0 ∧ -1 * -1 + 0 * 0 = 1
-/
#guard_msgs in
#check ObeliskV3.swap_linear_part_orthogonal

/--
info: 'ObeliskV3.swap_reflection_formula' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3.swap_reflection_formula

/--
info: ObeliskV3.swap_reflection_formula {α Θ : Type} [Lean.Grind.CommRing α] (p : ObeliskV3.Pt α Θ) :
  (ObeliskV3.swap p).r = p.r - ObeliskV3.departure p * 1 ∧ (ObeliskV3.swap p).h = p.h - ObeliskV3.departure p * 1
-/
#guard_msgs in
#check ObeliskV3.swap_reflection_formula

/--
info: 'ObeliskV3.swap_mirror' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3.swap_mirror

/--
info: ObeliskV3.swap_mirror {α Θ : Type} [Lean.Grind.CommRing α] (p : ObeliskV3.Pt α Θ) :
  (ObeliskV3.swap p).r - p.r = (ObeliskV3.swap p).h - p.h ∧
    p.r + (ObeliskV3.swap p).r + (p.h + (ObeliskV3.swap p).h) = 2
-/
#guard_msgs in
#check ObeliskV3.swap_mirror

/--
info: 'ObeliskV3.swap_meridional_isometry' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3.swap_meridional_isometry

/--
info: ObeliskV3.swap_meridional_isometry {α Θ : Type} [Lean.Grind.CommRing α] (p q : ObeliskV3.Pt α Θ) :
  ((ObeliskV3.swap p).r - (ObeliskV3.swap q).r) ^ 2 + ((ObeliskV3.swap p).h - (ObeliskV3.swap q).h) ^ 2 =
    (p.r - q.r) ^ 2 + (p.h - q.h) ^ 2
-/
#guard_msgs in
#check ObeliskV3.swap_meridional_isometry

/--
info: 'ObeliskV3.swap_departure' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3.swap_departure

/--
info: ObeliskV3.swap_departure {α Θ : Type} [Lean.Grind.CommRing α] (p : ObeliskV3.Pt α Θ) :
  ObeliskV3.departure (ObeliskV3.swap p) = -ObeliskV3.departure p
-/
#guard_msgs in
#check ObeliskV3.swap_departure

/--
info: 'ObeliskV3.inEo_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3.inEo_iff

/--
info: ObeliskV3.inEo_iff {α Θ : Type} [Lean.Grind.CommRing α] [LE α] [LT α] [Std.IsLinearOrder α] [Std.LawfulOrderLT α]
  [Lean.Grind.OrderedRing α] (p : ObeliskV3.Pt α Θ) : ObeliskV3.InEo p ↔ ObeliskV3.InCellDomain p ∧ p.r ≠ 1 - p.h
-/
#guard_msgs in
#check ObeliskV3.inEo_iff

/--
info: 'ObeliskV3.inIo_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3.inIo_iff

/--
info: ObeliskV3.inIo_iff {α Θ : Type} [Lean.Grind.CommRing α] [LE α] [LT α] [Std.IsLinearOrder α] [Std.LawfulOrderLT α]
  [Lean.Grind.OrderedRing α] (p : ObeliskV3.Pt α Θ) : ObeliskV3.InIo p ↔ ObeliskV3.InInterior p ∧ p.r ≠ 0
-/
#guard_msgs in
#check ObeliskV3.inIo_iff

/--
info: 'ObeliskV3.inGamma0_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3.inGamma0_iff

/--
info: ObeliskV3.inGamma0_iff {α Θ : Type} [Lean.Grind.CommRing α] [LE α] [LT α] [Std.IsLinearOrder α] [Std.LawfulOrderLT α]
  [Lean.Grind.OrderedRing α] (p : ObeliskV3.Pt α Θ) : ObeliskV3.InGamma0 p ↔ ObeliskV3.OnConicalSurface p ∧ p.h ≠ 1
-/
#guard_msgs in
#check ObeliskV3.inGamma0_iff

/--
info: 'ObeliskV3.inCellDomain_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3.inCellDomain_iff

/--
info: ObeliskV3.inCellDomain_iff {α Θ : Type} [Lean.Grind.CommRing α] [LE α] [LT α] [Std.IsLinearOrder α]
  [Std.LawfulOrderLT α] [Lean.Grind.OrderedRing α] (p : ObeliskV3.Pt α Θ) :
  ObeliskV3.InCellDomain p ↔ ObeliskV3.InEo p ∨ ObeliskV3.InGamma0 p
-/
#guard_msgs in
#check ObeliskV3.inCellDomain_iff

/--
info: 'ObeliskV3.domains_disjoint' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3.domains_disjoint

/--
info: ObeliskV3.domains_disjoint {α Θ : Type} [Lean.Grind.CommRing α] [LE α] [LT α] [Std.IsLinearOrder α]
  [Std.LawfulOrderLT α] [Lean.Grind.OrderedRing α] (p : ObeliskV3.Pt α Θ) :
  ¬(ObeliskV3.InEo p ∧ ObeliskV3.InIo p) ∧
    ¬(ObeliskV3.InEo p ∧ ObeliskV3.InGamma0 p) ∧ ¬(ObeliskV3.InIo p ∧ ObeliskV3.InGamma0 p)
-/
#guard_msgs in
#check ObeliskV3.domains_disjoint

/--
info: 'ObeliskV3.domains_off_centerline' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3.domains_off_centerline

/--
info: ObeliskV3.domains_off_centerline {α Θ : Type} [Lean.Grind.CommRing α] [LE α] [LT α] [Std.IsLinearOrder α]
  [Std.LawfulOrderLT α] [Lean.Grind.OrderedRing α] (p : ObeliskV3.Pt α Θ) (hp : ObeliskV3.InEo p ∨ ObeliskV3.InIo p) :
  0 < p.r
-/
#guard_msgs in
#check ObeliskV3.domains_off_centerline

/--
info: 'ObeliskV3.swap_maps_Eo_to_Io' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3.swap_maps_Eo_to_Io

/--
info: ObeliskV3.swap_maps_Eo_to_Io {α Θ : Type} [Lean.Grind.CommRing α] [LE α] [LT α] [Std.IsLinearOrder α]
  [Std.LawfulOrderLT α] [Lean.Grind.OrderedRing α] (p : ObeliskV3.Pt α Θ) (hp : ObeliskV3.InEo p) :
  ObeliskV3.InIo (ObeliskV3.swap p)
-/
#guard_msgs in
#check ObeliskV3.swap_maps_Eo_to_Io

/--
info: 'ObeliskV3.swap_maps_Io_to_Eo' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3.swap_maps_Io_to_Eo

/--
info: ObeliskV3.swap_maps_Io_to_Eo {α Θ : Type} [Lean.Grind.CommRing α] [LE α] [LT α] [Std.IsLinearOrder α]
  [Std.LawfulOrderLT α] [Lean.Grind.OrderedRing α] (p : ObeliskV3.Pt α Θ) (hp : ObeliskV3.InIo p) :
  ObeliskV3.InEo (ObeliskV3.swap p)
-/
#guard_msgs in
#check ObeliskV3.swap_maps_Io_to_Eo

/--
info: 'ObeliskV3.swap_Eo_onto_Io' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3.swap_Eo_onto_Io

/--
info: ObeliskV3.swap_Eo_onto_Io {α Θ : Type} [Lean.Grind.CommRing α] [LE α] [LT α] [Std.IsLinearOrder α] [Std.LawfulOrderLT α]
  [Lean.Grind.OrderedRing α] (q : ObeliskV3.Pt α Θ) (hq : ObeliskV3.InIo q) :
  ∃ (p : ObeliskV3.Pt α Θ), ObeliskV3.InEo p ∧ ObeliskV3.swap p = q
-/
#guard_msgs in
#check ObeliskV3.swap_Eo_onto_Io

/--
info: 'ObeliskV3.swap_Io_onto_Eo' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3.swap_Io_onto_Eo

/--
info: ObeliskV3.swap_Io_onto_Eo {α Θ : Type} [Lean.Grind.CommRing α] [LE α] [LT α] [Std.IsLinearOrder α] [Std.LawfulOrderLT α]
  [Lean.Grind.OrderedRing α] (q : ObeliskV3.Pt α Θ) (hq : ObeliskV3.InEo q) :
  ∃ (p : ObeliskV3.Pt α Θ), ObeliskV3.InIo p ∧ ObeliskV3.swap p = q
-/
#guard_msgs in
#check ObeliskV3.swap_Io_onto_Eo

/--
info: 'ObeliskV3.swap_exchanges_domains' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3.swap_exchanges_domains

/--
info: ObeliskV3.swap_exchanges_domains {α Θ : Type} [Lean.Grind.CommRing α] [LE α] [LT α] [Std.IsLinearOrder α]
  [Std.LawfulOrderLT α] [Lean.Grind.OrderedRing α] (p : ObeliskV3.Pt α Θ) :
  (ObeliskV3.InEo p ↔ ObeliskV3.InIo (ObeliskV3.swap p)) ∧ (ObeliskV3.InIo p ↔ ObeliskV3.InEo (ObeliskV3.swap p))
-/
#guard_msgs in
#check ObeliskV3.swap_exchanges_domains

/--
info: 'ObeliskV3.swap_fixes_Gamma0' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3.swap_fixes_Gamma0

/--
info: ObeliskV3.swap_fixes_Gamma0 {α Θ : Type} [Lean.Grind.CommRing α] [LE α] [LT α] (p : ObeliskV3.Pt α Θ)
  (hp : ObeliskV3.InGamma0 p) : ObeliskV3.swap p = p
-/
#guard_msgs in
#check ObeliskV3.swap_fixes_Gamma0

/--
info: 'ObeliskV3.swap_maps_Gamma0' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3.swap_maps_Gamma0

/--
info: ObeliskV3.swap_maps_Gamma0 {α Θ : Type} [Lean.Grind.CommRing α] [LE α] [LT α] (p : ObeliskV3.Pt α Θ)
  (hp : ObeliskV3.InGamma0 p) : ObeliskV3.InGamma0 (ObeliskV3.swap p)
-/
#guard_msgs in
#check ObeliskV3.swap_maps_Gamma0

/--
info: 'ObeliskV3.swap_centerline_leaves_domains' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3.swap_centerline_leaves_domains

/--
info: ObeliskV3.swap_centerline_leaves_domains {α Θ : Type} [Lean.Grind.CommRing α] [LE α] [LT α] [Std.IsLinearOrder α]
  [Std.LawfulOrderLT α] [Lean.Grind.OrderedRing α] (p : ObeliskV3.Pt α Θ) (hr : p.r = 0) (h1 : p.h < 1) :
  0 < (ObeliskV3.swap p).r ∧
    (ObeliskV3.swap p).h = 1 ∧ ¬ObeliskV3.InCellDomain (ObeliskV3.swap p) ∧ ¬ObeliskV3.InInterior (ObeliskV3.swap p)
-/
#guard_msgs in
#check ObeliskV3.swap_centerline_leaves_domains

/--
info: 'ObeliskV3.centerline_in_no_domain' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3.centerline_in_no_domain

/--
info: ObeliskV3.centerline_in_no_domain {α Θ : Type} [Lean.Grind.CommRing α] [LE α] [LT α] [Std.IsLinearOrder α]
  [Std.LawfulOrderLT α] [Lean.Grind.OrderedRing α] (p : ObeliskV3.Pt α Θ) (hr : p.r = 0) (h1 : p.h < 1) :
  ¬ObeliskV3.InEo p ∧ ¬ObeliskV3.InIo p ∧ ¬ObeliskV3.InGamma0 p
-/
#guard_msgs in
#check ObeliskV3.centerline_in_no_domain

/--
info: 'ObeliskV3.swap_beyond_unit_radius' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3.swap_beyond_unit_radius

/--
info: ObeliskV3.swap_beyond_unit_radius {α Θ : Type} [Lean.Grind.CommRing α] [LE α] [LT α] [Std.IsLinearOrder α]
  [Std.LawfulOrderLT α] [Lean.Grind.OrderedRing α] (p : ObeliskV3.Pt α Θ) (hr : 1 < p.r) :
  ¬ObeliskV3.InEo p ∧ ¬ObeliskV3.InIo p ∧ (0 ≤ p.h → ¬ObeliskV3.InGamma0 p) ∧ (ObeliskV3.swap p).h < 0
-/
#guard_msgs in
#check ObeliskV3.swap_beyond_unit_radius

/--
info: 'ObeliskV3.volume_factor_bounds_on_Eo' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3.volume_factor_bounds_on_Eo

/--
info: ObeliskV3.volume_factor_bounds_on_Eo {α Θ : Type} [Lean.Grind.CommRing α] [LE α] [LT α] [Std.IsLinearOrder α]
  [Std.LawfulOrderLT α] [Lean.Grind.OrderedRing α] (p : ObeliskV3.Pt α Θ) (hp : ObeliskV3.InEo p) :
  0 < 1 - p.h ∧ 1 - p.h < p.r
-/
#guard_msgs in
#check ObeliskV3.volume_factor_bounds_on_Eo

/--
info: 'ObeliskV3.volume_factor_bounds_on_Io' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3.volume_factor_bounds_on_Io

/--
info: ObeliskV3.volume_factor_bounds_on_Io {α Θ : Type} [Lean.Grind.CommRing α] [LE α] [LT α] (p : ObeliskV3.Pt α Θ)
  (hp : ObeliskV3.InIo p) : 0 < p.r ∧ p.r < 1 - p.h
-/
#guard_msgs in
#check ObeliskV3.volume_factor_bounds_on_Io

/--
info: 'ObeliskV3.angular_coefficients_agree_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3.angular_coefficients_agree_iff

/--
info: ObeliskV3.angular_coefficients_agree_iff {α Θ : Type} [Lean.Grind.CommRing α] [LE α] [LT α] [Std.IsLinearOrder α]
  [Std.LawfulOrderLT α] [Lean.Grind.OrderedRing α] (p : ObeliskV3.Pt α Θ)
  (hp : ObeliskV3.InEo p ∨ ObeliskV3.InIo p ∨ ObeliskV3.InGamma0 p) : (ObeliskV3.swap p).r = p.r ↔ ObeliskV3.InGamma0 p
-/
#guard_msgs in
#check ObeliskV3.angular_coefficients_agree_iff

/-! ## `ObeliskV6/Analysis/V3/Lenses/QubitChart.lean` -/

/--
info: def ObeliskV3.Bloch.sqNorm : {α : Type} → [Lean.Grind.CommRing α] → ObeliskV3.Bloch α → α :=
fun {α : Type} [Lean.Grind.CommRing α] (v : ObeliskV3.Bloch α) => v.x ^ 2 + v.y ^ 2 + v.z ^ 2
-/
#guard_msgs in
#print ObeliskV3.Bloch.sqNorm

/--
info: def ObeliskV3.Bloch.transverseSq : {α : Type} → [Lean.Grind.CommRing α] → ObeliskV3.Bloch α → α :=
fun {α : Type} [Lean.Grind.CommRing α] (v : ObeliskV3.Bloch α) => v.x ^ 2 + v.y ^ 2
-/
#guard_msgs in
#print ObeliskV3.Bloch.transverseSq

/--
info: def ObeliskV3.Bloch.purityTwice : {α : Type} → [Lean.Grind.CommRing α] → ObeliskV3.Bloch α → α :=
fun {α : Type} [Lean.Grind.CommRing α] (v : ObeliskV3.Bloch α) => 1 + v.sqNorm
-/
#guard_msgs in
#print ObeliskV3.Bloch.purityTwice

/--
info: def ObeliskV3.Bloch.dephase : {α : Type} → [Lean.Grind.CommRing α] → ObeliskV3.Bloch α → ObeliskV3.Bloch α :=
fun {α : Type} [Lean.Grind.CommRing α] (v : ObeliskV3.Bloch α) => { x := 0, y := 0, z := v.z }
-/
#guard_msgs in
#print ObeliskV3.Bloch.dephase

/--
info: def ObeliskV3.Bloch.partialDephase : {α : Type} → [Lean.Grind.CommRing α] → α → ObeliskV3.Bloch α → ObeliskV3.Bloch α :=
fun {α : Type} [Lean.Grind.CommRing α] (η : α) (v : ObeliskV3.Bloch α) => { x := η * v.x, y := η * v.y, z := v.z }
-/
#guard_msgs in
#print ObeliskV3.Bloch.partialDephase

/--
info: def ObeliskV3.Bloch.zRot : {α : Type} → [Lean.Grind.CommRing α] → α → α → ObeliskV3.Bloch α → ObeliskV3.Bloch α :=
fun {α : Type} [Lean.Grind.CommRing α] (c s : α) (v : ObeliskV3.Bloch α) =>
  { x := c * v.x - s * v.y, y := s * v.x + c * v.y, z := v.z }
-/
#guard_msgs in
#print ObeliskV3.Bloch.zRot

/--
info: def ObeliskV3.Bloch.scale : {α : Type} → [Lean.Grind.CommRing α] → α → ObeliskV3.Bloch α → ObeliskV3.Bloch α :=
fun {α : Type} [Lean.Grind.CommRing α] (c : α) (v : ObeliskV3.Bloch α) => { x := c * v.x, y := c * v.y, z := c * v.z }
-/
#guard_msgs in
#print ObeliskV3.Bloch.scale

/--
info: def ObeliskV3.Bloch.diagonal : {α : Type} → [Lean.Grind.CommRing α] → α → ObeliskV3.Bloch α :=
fun {α : Type} [Lean.Grind.CommRing α] (t : α) => { x := 0, y := 0, z := t }
-/
#guard_msgs in
#print ObeliskV3.Bloch.diagonal

/--
info: def ObeliskV3.Bloch.dot : {α : Type} → [Lean.Grind.CommRing α] → ObeliskV3.Bloch α → ObeliskV3.Bloch α → α :=
fun {α : Type} [Lean.Grind.CommRing α] (a v : ObeliskV3.Bloch α) => a.x * v.x + a.y * v.y + a.z * v.z
-/
#guard_msgs in
#print ObeliskV3.Bloch.dot

/--
info: def ObeliskV3.Represents : {α Θ : Type} → [Lean.Grind.CommRing α] → ObeliskV3.Bloch α → ObeliskV3.Pt α Θ → Prop :=
fun {α Θ : Type} [Lean.Grind.CommRing α] (v : ObeliskV3.Bloch α) (p : ObeliskV3.Pt α Θ) =>
  v.z = ObeliskV3.D p.h ∧ v.sqNorm = p.r ^ 2
-/
#guard_msgs in
#print ObeliskV3.Represents

/--
info: 'ObeliskV3.represents_z' does not depend on any axioms
-/
#guard_msgs in
#print axioms ObeliskV3.represents_z

/--
info: ObeliskV3.represents_z {α Θ : Type} [Lean.Grind.CommRing α] (v : ObeliskV3.Bloch α) (p : ObeliskV3.Pt α Θ)
  (hv : ObeliskV3.Represents v p) : v.z = ObeliskV3.D p.h
-/
#guard_msgs in
#check ObeliskV3.represents_z

/--
info: 'ObeliskV3.represents_transverseSq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3.represents_transverseSq

/--
info: ObeliskV3.represents_transverseSq {α Θ : Type} [Lean.Grind.CommRing α] (v : ObeliskV3.Bloch α) (p : ObeliskV3.Pt α Θ)
  (hv : ObeliskV3.Represents v p) : v.transverseSq = (p.r - ObeliskV3.D p.h) * (p.r + ObeliskV3.D p.h)
-/
#guard_msgs in
#check ObeliskV3.represents_transverseSq

/--
info: 'ObeliskV3.represents_transverseSq_departure' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3.represents_transverseSq_departure

/--
info: ObeliskV3.represents_transverseSq_departure {α Θ : Type} [Lean.Grind.CommRing α] (v : ObeliskV3.Bloch α)
  (p : ObeliskV3.Pt α Θ) (hv : ObeliskV3.Represents v p) :
  v.transverseSq = ObeliskV3.departure p * (p.r + ObeliskV3.D p.h)
-/
#guard_msgs in
#check ObeliskV3.represents_transverseSq_departure

/--
info: 'ObeliskV3.represents_purityTwice' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3.represents_purityTwice

/--
info: ObeliskV3.represents_purityTwice {α Θ : Type} [Lean.Grind.CommRing α] (v : ObeliskV3.Bloch α) (p : ObeliskV3.Pt α Θ)
  (hv : ObeliskV3.Represents v p) : v.purityTwice = 1 + p.r ^ 2
-/
#guard_msgs in
#check ObeliskV3.represents_purityTwice

/--
info: 'ObeliskV3.dephase_represents_radialSetpoint' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3.dephase_represents_radialSetpoint

/--
info: ObeliskV3.dephase_represents_radialSetpoint {α Θ : Type} [Lean.Grind.CommRing α] (v : ObeliskV3.Bloch α)
  (p : ObeliskV3.Pt α Θ) (hv : ObeliskV3.Represents v p) : ObeliskV3.Represents v.dephase (ObeliskV3.radialSetpoint p)
-/
#guard_msgs in
#check ObeliskV3.dephase_represents_radialSetpoint

/--
info: 'ObeliskV3.diagonal_represents_verticalSetpoint' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3.diagonal_represents_verticalSetpoint

/--
info: ObeliskV3.diagonal_represents_verticalSetpoint {α Θ : Type} [Lean.Grind.CommRing α] (p : ObeliskV3.Pt α Θ) :
  ObeliskV3.Represents (ObeliskV3.Bloch.diagonal p.r) (ObeliskV3.verticalSetpoint p)
-/
#guard_msgs in
#check ObeliskV3.diagonal_represents_verticalSetpoint

/--
info: 'ObeliskV3.diagonal_keeps_sqNorm' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3.diagonal_keeps_sqNorm

/--
info: ObeliskV3.diagonal_keeps_sqNorm {α Θ : Type} [Lean.Grind.CommRing α] (v : ObeliskV3.Bloch α) (p : ObeliskV3.Pt α Θ)
  (hv : ObeliskV3.Represents v p) :
  (ObeliskV3.Bloch.diagonal p.r).sqNorm = v.sqNorm ∧ (ObeliskV3.Bloch.diagonal p.r).purityTwice = v.purityTwice
-/
#guard_msgs in
#check ObeliskV3.diagonal_keeps_sqNorm

/--
info: 'ObeliskV3.dephase_purityTwice' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3.dephase_purityTwice

/--
info: ObeliskV3.dephase_purityTwice {α Θ : Type} [Lean.Grind.CommRing α] (v : ObeliskV3.Bloch α) (p : ObeliskV3.Pt α Θ)
  (hv : ObeliskV3.Represents v p) : v.dephase.purityTwice = 1 + ObeliskV3.D p.h ^ 2
-/
#guard_msgs in
#check ObeliskV3.dephase_purityTwice

/--
info: 'ObeliskV3.endpoints_sqNorm_gap' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3.endpoints_sqNorm_gap

/--
info: ObeliskV3.endpoints_sqNorm_gap {α Θ : Type} [Lean.Grind.CommRing α] (v : ObeliskV3.Bloch α) (p : ObeliskV3.Pt α Θ)
  (hv : ObeliskV3.Represents v p) : (ObeliskV3.Bloch.diagonal p.r).sqNorm - v.dephase.sqNorm = v.transverseSq
-/
#guard_msgs in
#check ObeliskV3.endpoints_sqNorm_gap

/--
info: 'ObeliskV3.zRot_represents' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3.zRot_represents

/--
info: ObeliskV3.zRot_represents {α Θ : Type} [Lean.Grind.CommRing α] (c s : α) (hcs : c ^ 2 + s ^ 2 = 1)
  (v : ObeliskV3.Bloch α) (p : ObeliskV3.Pt α Θ) (hv : ObeliskV3.Represents v p) :
  ObeliskV3.Represents (ObeliskV3.Bloch.zRot c s v) p
-/
#guard_msgs in
#check ObeliskV3.zRot_represents

/--
info: 'ObeliskV3.zRot_comp' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3.zRot_comp

/--
info: ObeliskV3.zRot_comp {α : Type} [Lean.Grind.CommRing α] (c s c' s' : α) (v : ObeliskV3.Bloch α) :
  ObeliskV3.Bloch.zRot c s (ObeliskV3.Bloch.zRot c' s' v) = ObeliskV3.Bloch.zRot (c * c' - s * s') (s * c' + c * s') v
-/
#guard_msgs in
#check ObeliskV3.zRot_comp

/--
info: 'ObeliskV3.zRot_one' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3.zRot_one

/--
info: ObeliskV3.zRot_one {α : Type} [Lean.Grind.CommRing α] (v : ObeliskV3.Bloch α) : ObeliskV3.Bloch.zRot 1 0 v = v
-/
#guard_msgs in
#check ObeliskV3.zRot_one

/--
info: 'ObeliskV3.scale_represents_contract' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3.scale_represents_contract

/--
info: ObeliskV3.scale_represents_contract {α Θ : Type} [Lean.Grind.CommRing α] (c : α) (v : ObeliskV3.Bloch α)
  (p : ObeliskV3.Pt α Θ) (hv : ObeliskV3.Represents v p) :
  ObeliskV3.Represents (ObeliskV3.Bloch.scale c v) (ObeliskV3.contract c p)
-/
#guard_msgs in
#check ObeliskV3.scale_represents_contract

/--
info: 'ObeliskV3.scale_comp' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3.scale_comp

/--
info: ObeliskV3.scale_comp {α : Type} [Lean.Grind.CommRing α] (c b : α) (v : ObeliskV3.Bloch α) :
  ObeliskV3.Bloch.scale c (ObeliskV3.Bloch.scale b v) = ObeliskV3.Bloch.scale (c * b) v
-/
#guard_msgs in
#check ObeliskV3.scale_comp

/--
info: 'ObeliskV3.scale_one' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3.scale_one

/--
info: ObeliskV3.scale_one {α : Type} [Lean.Grind.CommRing α] (v : ObeliskV3.Bloch α) : ObeliskV3.Bloch.scale 1 v = v
-/
#guard_msgs in
#check ObeliskV3.scale_one

/--
info: 'ObeliskV3.partialDephase_chart' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3.partialDephase_chart

/--
info: ObeliskV3.partialDephase_chart {α Θ : Type} [Lean.Grind.CommRing α] (η : α) (v : ObeliskV3.Bloch α)
  (p : ObeliskV3.Pt α Θ) (hv : ObeliskV3.Represents v p) :
  (ObeliskV3.Bloch.partialDephase η v).z = ObeliskV3.D p.h ∧
    (ObeliskV3.Bloch.partialDephase η v).sqNorm = ObeliskV3.D p.h ^ 2 + η ^ 2 * (p.r ^ 2 - ObeliskV3.D p.h ^ 2)
-/
#guard_msgs in
#check ObeliskV3.partialDephase_chart

/--
info: 'ObeliskV3.partialDephase_endpoints' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3.partialDephase_endpoints

/--
info: ObeliskV3.partialDephase_endpoints {α : Type} [Lean.Grind.CommRing α] (v : ObeliskV3.Bloch α) :
  ObeliskV3.Bloch.partialDephase 1 v = v ∧ ObeliskV3.Bloch.partialDephase 0 v = v.dephase
-/
#guard_msgs in
#check ObeliskV3.partialDephase_endpoints

/--
info: 'ObeliskV3.z_kept' does not depend on any axioms
-/
#guard_msgs in
#print axioms ObeliskV3.z_kept

/--
info: ObeliskV3.z_kept {α : Type} [Lean.Grind.CommRing α] (η c s : α) (v : ObeliskV3.Bloch α) :
  v.dephase.z = v.z ∧ (ObeliskV3.Bloch.partialDephase η v).z = v.z ∧ (ObeliskV3.Bloch.zRot c s v).z = v.z
-/
#guard_msgs in
#check ObeliskV3.z_kept

/--
info: 'ObeliskV3.centre_represents_apex' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3.centre_represents_apex

/--
info: ObeliskV3.centre_represents_apex {α Θ : Type} [Lean.Grind.CommRing α] (θ : Θ) :
  ObeliskV3.Represents { x := 0, y := 0, z := 0 } { r := 0, θ := θ, h := 1 }
-/
#guard_msgs in
#check ObeliskV3.centre_represents_apex

/--
info: 'ObeliskV3.pole_represents_base' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3.pole_represents_base

/--
info: ObeliskV3.pole_represents_base {α Θ : Type} [Lean.Grind.CommRing α] (θ : Θ) :
  ObeliskV3.Represents { x := 0, y := 0, z := 1 } { r := 1, θ := θ, h := 0 }
-/
#guard_msgs in
#check ObeliskV3.pole_represents_base

/--
info: 'ObeliskV3.lagrange_identity' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3.lagrange_identity

/--
info: ObeliskV3.lagrange_identity {α : Type} [Lean.Grind.CommRing α] (a v : ObeliskV3.Bloch α) :
  a.sqNorm * v.sqNorm - a.dot v ^ 2 =
    (a.x * v.y - a.y * v.x) ^ 2 + (a.x * v.z - a.z * v.x) ^ 2 + (a.y * v.z - a.z * v.y) ^ 2
-/
#guard_msgs in
#check ObeliskV3.lagrange_identity

/--
info: 'ObeliskV3.mul_nonneg'' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3.mul_nonneg'

/--
info: ObeliskV3.mul_nonneg' {α : Type} [Lean.Grind.CommRing α] [LE α] [LT α] [Std.IsLinearOrder α] [Std.LawfulOrderLT α]
  [Lean.Grind.OrderedRing α] (a b : α) (a0 : 0 ≤ a) (b0 : 0 ≤ b) : 0 ≤ a * b
-/
#guard_msgs in
#check ObeliskV3.mul_nonneg'

/--
info: 'ObeliskV3.sq_nonneg'' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3.sq_nonneg'

/--
info: ObeliskV3.sq_nonneg' {α : Type} [Lean.Grind.CommRing α] [LE α] [LT α] [Std.IsLinearOrder α] [Std.LawfulOrderLT α]
  [Lean.Grind.OrderedRing α] (a : α) : 0 ≤ a ^ 2
-/
#guard_msgs in
#check ObeliskV3.sq_nonneg'

/--
info: 'ObeliskV3.le_of_sq_le_sq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3.le_of_sq_le_sq

/--
info: ObeliskV3.le_of_sq_le_sq {α : Type} [Lean.Grind.CommRing α] [LE α] [LT α] [Std.IsLinearOrder α] [Std.LawfulOrderLT α]
  [Lean.Grind.OrderedRing α] (a b : α) (b0 : 0 ≤ b) (h : a ^ 2 ≤ b ^ 2) : a ≤ b
-/
#guard_msgs in
#check ObeliskV3.le_of_sq_le_sq

/--
info: 'ObeliskV3.sq_le_one' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3.sq_le_one

/--
info: ObeliskV3.sq_le_one {α : Type} [Lean.Grind.CommRing α] [LE α] [LT α] [Std.IsLinearOrder α] [Std.LawfulOrderLT α]
  [Lean.Grind.OrderedRing α] (a : α) (a0 : 0 ≤ a) (a1 : a ≤ 1) : a ^ 2 ≤ 1
-/
#guard_msgs in
#check ObeliskV3.sq_le_one

/--
info: 'ObeliskV3.neg_le_of_sq_le_sq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3.neg_le_of_sq_le_sq

/--
info: ObeliskV3.neg_le_of_sq_le_sq {α : Type} [Lean.Grind.CommRing α] [LE α] [LT α] [Std.IsLinearOrder α]
  [Std.LawfulOrderLT α] [Lean.Grind.OrderedRing α] (s b : α) (b0 : 0 ≤ b) (h : s ^ 2 ≤ b ^ 2) : -b ≤ s
-/
#guard_msgs in
#check ObeliskV3.neg_le_of_sq_le_sq

/--
info: 'ObeliskV3.represents_cell_in_upper_half_ball' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3.represents_cell_in_upper_half_ball

/--
info: ObeliskV3.represents_cell_in_upper_half_ball {α Θ : Type} [Lean.Grind.CommRing α] [LE α] [LT α] [Std.IsLinearOrder α]
  [Std.LawfulOrderLT α] [Lean.Grind.OrderedRing α] (v : ObeliskV3.Bloch α) (p : ObeliskV3.Pt α Θ)
  (hp : ObeliskV3.IsCell p) (hv : ObeliskV3.Represents v p) : 0 < v.z ∧ v.sqNorm ≤ 1 ∧ v.z ≤ p.r
-/
#guard_msgs in
#check ObeliskV3.represents_cell_in_upper_half_ball

/--
info: 'ObeliskV3.represents_cell_transverseSq_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3.represents_cell_transverseSq_nonneg

/--
info: ObeliskV3.represents_cell_transverseSq_nonneg {α Θ : Type} [Lean.Grind.CommRing α] [LE α] [LT α] [Std.IsLinearOrder α]
  [Std.LawfulOrderLT α] [Lean.Grind.OrderedRing α] (v : ObeliskV3.Bloch α) (p : ObeliskV3.Pt α Θ)
  (hp : ObeliskV3.IsCell p) (hv : ObeliskV3.Represents v p) : 0 ≤ v.transverseSq
-/
#guard_msgs in
#check ObeliskV3.represents_cell_transverseSq_nonneg

/--
info: 'ObeliskV3.upper_half_ball_is_cell' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3.upper_half_ball_is_cell

/--
info: ObeliskV3.upper_half_ball_is_cell {α Θ : Type} [Lean.Grind.CommRing α] [LE α] [LT α] [Std.IsLinearOrder α]
  [Std.LawfulOrderLT α] [Lean.Grind.OrderedRing α] (v : ObeliskV3.Bloch α) (θ : Θ) (r : α) (hz : 0 < v.z)
  (hball : v.sqNorm ≤ 1) (r0 : 0 ≤ r) (hr : r ^ 2 = v.sqNorm) :
  ObeliskV3.IsCell { r := r, θ := θ, h := 1 - v.z } ∧ ObeliskV3.Represents v { r := r, θ := θ, h := 1 - v.z }
-/
#guard_msgs in
#check ObeliskV3.upper_half_ball_is_cell

/--
info: 'ObeliskV3.partialDephase_stays_in_domain' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3.partialDephase_stays_in_domain

/--
info: ObeliskV3.partialDephase_stays_in_domain {α Θ : Type} [Lean.Grind.CommRing α] [LE α] [LT α] [Std.IsLinearOrder α]
  [Std.LawfulOrderLT α] [Lean.Grind.OrderedRing α] (η : α) (η0 : 0 ≤ η) (η1 : η ≤ 1) (v : ObeliskV3.Bloch α)
  (p : ObeliskV3.Pt α Θ) (hp : ObeliskV3.IsCell p) (hv : ObeliskV3.Represents v p) :
  ObeliskV3.D p.h ^ 2 ≤ (ObeliskV3.Bloch.partialDephase η v).sqNorm ∧
    (ObeliskV3.Bloch.partialDephase η v).sqNorm ≤ p.r ^ 2
-/
#guard_msgs in
#check ObeliskV3.partialDephase_stays_in_domain

/--
info: 'ObeliskV3.partialDephase_image_is_cell' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3.partialDephase_image_is_cell

/--
info: ObeliskV3.partialDephase_image_is_cell {α Θ : Type} [Lean.Grind.CommRing α] [LE α] [LT α] [Std.IsLinearOrder α]
  [Std.LawfulOrderLT α] [Lean.Grind.OrderedRing α] (η : α) (η0 : 0 ≤ η) (η1 : η ≤ 1) (v : ObeliskV3.Bloch α)
  (p : ObeliskV3.Pt α Θ) (hp : ObeliskV3.IsCell p) (hv : ObeliskV3.Represents v p) (r' : α) (r0 : 0 ≤ r')
  (hr : r' ^ 2 = (ObeliskV3.Bloch.partialDephase η v).sqNorm) :
  ObeliskV3.IsCell { r := r', θ := p.θ, h := p.h } ∧
    ObeliskV3.Represents (ObeliskV3.Bloch.partialDephase η v) { r := r', θ := p.θ, h := p.h }
-/
#guard_msgs in
#check ObeliskV3.partialDephase_image_is_cell

/--
info: 'ObeliskV3.dot_sq_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3.dot_sq_le

/--
info: ObeliskV3.dot_sq_le {α : Type} [Lean.Grind.CommRing α] [LE α] [LT α] [Std.IsLinearOrder α] [Std.LawfulOrderLT α]
  [Lean.Grind.OrderedRing α] (a v : ObeliskV3.Bloch α) : a.dot v ^ 2 ≤ a.sqNorm * v.sqNorm
-/
#guard_msgs in
#check ObeliskV3.dot_sq_le

/--
info: 'ObeliskV3.affine_z_nonneg_of_norm_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3.affine_z_nonneg_of_norm_le

/--
info: ObeliskV3.affine_z_nonneg_of_norm_le {α : Type} [Lean.Grind.CommRing α] [LE α] [LT α] [Std.IsLinearOrder α]
  [Std.LawfulOrderLT α] [Lean.Grind.OrderedRing α] (a v : ObeliskV3.Bloch α) (b : α) (b0 : 0 ≤ b)
  (ha : a.sqNorm ≤ b ^ 2) (hv : v.sqNorm ≤ 1) : 0 ≤ a.dot v + b
-/
#guard_msgs in
#check ObeliskV3.affine_z_nonneg_of_norm_le

/--
info: 'ObeliskV3.affine_z_nonneg_on_upper_half_ball' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3.affine_z_nonneg_on_upper_half_ball

/--
info: ObeliskV3.affine_z_nonneg_on_upper_half_ball {α : Type} [Lean.Grind.CommRing α] [LE α] [LT α] [Std.IsLinearOrder α]
  [Std.LawfulOrderLT α] [Lean.Grind.OrderedRing α] (a v : ObeliskV3.Bloch α) (b : α) (az0 : 0 ≤ a.z) (b0 : 0 ≤ b)
  (ha : a.transverseSq ≤ b ^ 2) (hv : v.sqNorm ≤ 1) (hz : 0 ≤ v.z) : 0 ≤ a.dot v + b
-/
#guard_msgs in
#check ObeliskV3.affine_z_nonneg_on_upper_half_ball

/-! ## `ObeliskV6/Analysis/V3/Acquisition.lean` -/

/--
info: 'ObeliskV3M.Acquisition.sq_sqrt_two' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3M.Acquisition.sq_sqrt_two

/--
info: ObeliskV3M.Acquisition.sq_sqrt_two : √2 ^ 2 = 2
-/
#guard_msgs in
#check ObeliskV3M.Acquisition.sq_sqrt_two

/--
info: 'ObeliskV3M.Acquisition.cInf_ratio' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3M.Acquisition.cInf_ratio

/--
info: ObeliskV3M.Acquisition.cInf_ratio (t : ℝ) : (1 + t) ^ 2 / (1 + t ^ 2) ^ 2 ≤ (3 + 2 * √2) / 4
-/
#guard_msgs in
#check ObeliskV3M.Acquisition.cInf_ratio

/--
info: 'ObeliskV3M.Acquisition.cInf_attained' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3M.Acquisition.cInf_attained

/--
info: ObeliskV3M.Acquisition.cInf_attained : (1 + (√2 - 1)) ^ 2 / (1 + (√2 - 1) ^ 2) ^ 2 = (3 + 2 * √2) / 4
-/
#guard_msgs in
#check ObeliskV3M.Acquisition.cInf_attained

/--
info: 'ObeliskV3M.Acquisition.phi_log_slope_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3M.Acquisition.phi_log_slope_le

/--
info: ObeliskV3M.Acquisition.phi_log_slope_le (x μ : ℝ) (hx : 0 ≤ x) (hx1 : x < 1) (hμ : 0 ≤ μ) :
  x / (1 + x) - 2 * x ^ 2 / (1 + x ^ 2) +
      μ * x * (1 - 2 * x + μ * (1 - x) ^ 2) / ((1 + μ * (1 - x)) * (1 + μ * (1 - x ^ 2))) ≤
    1 / 2
-/
#guard_msgs in
#check ObeliskV3M.Acquisition.phi_log_slope_le

/--
info: 'ObeliskV3M.Acquisition.phi_at_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3M.Acquisition.phi_at_zero

/--
info: ObeliskV3M.Acquisition.phi_at_zero (μ : ℝ) (hμ : 0 ≤ μ) :
  (1 + 0) * (1 + μ * (1 - 0 ^ 2)) / ((1 + 0 ^ 2) * (1 + μ * (1 - 0))) = 1
-/
#guard_msgs in
#check ObeliskV3M.Acquisition.phi_at_zero

/--
info: 'ObeliskV3M.Acquisition.rho_sq_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3M.Acquisition.rho_sq_le

/--
info: ObeliskV3M.Acquisition.rho_sq_le {k η a b : ℝ} (hk : 0 < k) (hdiam : a ^ 2 + b ^ 2 ≤ η ^ 2) :
  1 + b ^ 2 / (k ^ 2 + a ^ 2) ≤ 1 + η ^ 2 / k ^ 2
-/
#guard_msgs in
#check ObeliskV3M.Acquisition.rho_sq_le

/--
info: 'ObeliskV3M.Acquisition.two_mode_coefficients' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3M.Acquisition.two_mode_coefficients

/--
info: ObeliskV3M.Acquisition.two_mode_coefficients (a b g : ℝ) (hΔ : 1 + a ^ 2 + b ^ 2 - g ^ 2 * (1 + a ^ 2) ≠ 0) :
  have σa := 1 + a ^ 2;
  have S := 1 + a ^ 2 + b ^ 2;
  have Δ := S - g ^ 2 * σa;
  have c0 := S / Δ;
  have cz := g * σa / Δ;
  have cy := -b * cz / σa;
  have cx := a * b * cz / σa;
  c0 - g * cz = 1 ∧ cx + a * cy = 0 ∧ cy - a * cx + b * cz = 0 ∧ cz - g * c0 - b * cy = 0
-/
#guard_msgs in
#check ObeliskV3M.Acquisition.two_mode_coefficients

/--
info: 'ObeliskV3M.Acquisition.disk_scalar' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3M.Acquisition.disk_scalar

/--
info: ObeliskV3M.Acquisition.disk_scalar {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hs : x + y ≤ 1) :
  (x - y) ^ 2 + (√(x * (1 - x)) + √(y * (1 - y))) ^ 2 ≤ 1
-/
#guard_msgs in
#check ObeliskV3M.Acquisition.disk_scalar

/--
info: 'ObeliskV3M.Acquisition.declared_plane_trig' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3M.Acquisition.declared_plane_trig

/--
info: ObeliskV3M.Acquisition.declared_plane_trig {m φ : ℝ} (hm : 0 < m) :
  2 * (1 + Real.sin φ) / (1 + 2 * m - Real.cos φ) ≤ 1 / m + 1 / (1 + m)
-/
#guard_msgs in
#check ObeliskV3M.Acquisition.declared_plane_trig

/--
info: 'ObeliskV3M.Acquisition.one_over_m_mono' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3M.Acquisition.one_over_m_mono

/--
info: ObeliskV3M.Acquisition.one_over_m_mono {m t : ℝ} (hm : 0 < m) (ht : m ≤ t) : 1 / t + 1 / (1 + t) ≤ 1 / m + 1 / (1 + m)
-/
#guard_msgs in
#check ObeliskV3M.Acquisition.one_over_m_mono

/--
info: 'ObeliskV3M.Acquisition.declared_plane_ceiling' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3M.Acquisition.declared_plane_ceiling

/--
info: ObeliskV3M.Acquisition.declared_plane_ceiling {m s : ℝ} (_hm : 0 < m) (hs : 1 ≤ s) (hfloor : 1 / s ≤ m) :
  1 / m + 1 / (1 + m) ≤ s + s / (1 + s) ∧ s + s / (1 + s) < s + 1
-/
#guard_msgs in
#check ObeliskV3M.Acquisition.declared_plane_ceiling

/--
info: 'ObeliskV3M.Acquisition.stationary_covariance' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3M.Acquisition.stationary_covariance

/--
info: ObeliskV3M.Acquisition.stationary_covariance (k g : ℝ) (hgap : k ^ 2 ≠ g ^ 2) :
  have p := k / (2 * (k ^ 2 - g ^ 2));
  have q := g / (2 * (k ^ 2 - g ^ 2));
  2 * k * p - 2 * g * q = 1 ∧ 2 * k * q - 2 * g * p = 0
-/
#guard_msgs in
#check ObeliskV3M.Acquisition.stationary_covariance

/--
info: 'ObeliskV3M.Acquisition.stationary_diagonal_even' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3M.Acquisition.stationary_diagonal_even

/--
info: ObeliskV3M.Acquisition.stationary_diagonal_even (k g : ℝ) (_hgap : k ^ 2 ≠ g ^ 2) :
  k / (2 * (k ^ 2 - g ^ 2)) = k / (2 * (k ^ 2 - (-g) ^ 2))
-/
#guard_msgs in
#check ObeliskV3M.Acquisition.stationary_diagonal_even

/--
info: 'ObeliskV3M.Acquisition.stationary_offdiagonal_odd' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3M.Acquisition.stationary_offdiagonal_odd

/--
info: ObeliskV3M.Acquisition.stationary_offdiagonal_odd (k g : ℝ) (_hgap : k ^ 2 ≠ g ^ 2) :
  -g / (2 * (k ^ 2 - (-g) ^ 2)) = -(g / (2 * (k ^ 2 - g ^ 2)))
-/
#guard_msgs in
#check ObeliskV3M.Acquisition.stationary_offdiagonal_odd

/--
info: def ObeliskV3M.Acquisition.kappaWitness : ℝ :=
-Real.exp (-1) * Real.sin 1 * (Real.sinh (1 / 5) * 25 / (73 * √2) + Real.cosh (1 / 5) * 5 / 73)
-/
#guard_msgs in
#print ObeliskV3M.Acquisition.kappaWitness

/--
info: 'ObeliskV3M.Acquisition.kappaWitness_neg' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3M.Acquisition.kappaWitness_neg

/--
info: ObeliskV3M.Acquisition.kappaWitness_neg : ObeliskV3M.Acquisition.kappaWitness < 0
-/
#guard_msgs in
#check ObeliskV3M.Acquisition.kappaWitness_neg

/--
info: 'ObeliskV3M.Acquisition.witness_trace' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3M.Acquisition.witness_trace

/--
info: ObeliskV3M.Acquisition.witness_trace : 2 * (199 / 200) / (1 + 5 ^ 2) + 8 * (1 / 200) / (4 + 5 ^ 2) = 235 / 3016
-/
#guard_msgs in
#check ObeliskV3M.Acquisition.witness_trace

/--
info: 'ObeliskV3M.Acquisition.witness_total_sq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3M.Acquisition.witness_total_sq

/--
info: ObeliskV3M.Acquisition.witness_total_sq :
  9 * (199 / 200) * (1 / 200) ^ 2 * 5 ^ 6 / ((1 + 5 ^ 2) ^ 2 * (4 + 5 ^ 2) ^ 2) = 1791 / 291080192
-/
#guard_msgs in
#check ObeliskV3M.Acquisition.witness_total_sq

/--
info: 'ObeliskV3M.Acquisition.witness_det_sq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3M.Acquisition.witness_det_sq

/--
info: ObeliskV3M.Acquisition.witness_det_sq :
  16 * (199 / 200) * (1 / 200) ^ 2 * 5 ^ 6 / ((1 + 5 ^ 2) ^ 2 * (4 + 5 ^ 2) ^ 4) = 199 / 15299902592
-/
#guard_msgs in
#check ObeliskV3M.Acquisition.witness_det_sq

/--
info: 'ObeliskV3M.Acquisition.witness_gap' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3M.Acquisition.witness_gap

/--
info: ObeliskV3M.Acquisition.witness_gap :
  have S := 235 / 3016;
  have tr2 := 1791 / 291080192;
  have det2 := 199 / 15299902592;
  have yStar := 26 / 4 * (S ^ 2 + tr2);
  S / 2 < yStar ∧ yStar * (yStar - S / 2) ^ 2 < det2 ∧ 4 * yStar / (S ^ 2 + tr2) = 26
-/
#guard_msgs in
#check ObeliskV3M.Acquisition.witness_gap

/--
info: 'ObeliskV3M.Acquisition.traceless_radius' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3M.Acquisition.traceless_radius

/--
info: ObeliskV3M.Acquisition.traceless_radius {a b c : ℝ} (hsum : a + b + c = 0) (hb : |b| ≤ |a|) (hc : |c| ≤ |a|) :
  have S := a ^ 2 + b ^ 2 + c ^ 2;
  a * b * c = a * (a ^ 2 - S / 2) ∧ S / 2 ≤ a ^ 2
-/
#guard_msgs in
#check ObeliskV3M.Acquisition.traceless_radius

/--
info: 'ObeliskV3M.Acquisition.ratio_from_square' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3M.Acquisition.ratio_from_square

/--
info: ObeliskV3M.Acquisition.ratio_from_square {S tr2 yStar y : ℝ} (hS : 0 ≤ S) (hyStar : S / 2 ≤ yStar) (hy : S / 2 ≤ y)
  (hstrict : yStar * (yStar - S / 2) ^ 2 < y * (y - S / 2) ^ 2) (hden : 0 < S ^ 2 + tr2)
  (hscale : 4 * yStar / (S ^ 2 + tr2) = 26) : 26 < 4 * y / (S ^ 2 + tr2)
-/
#guard_msgs in
#check ObeliskV3M.Acquisition.ratio_from_square

/--
info: 'ObeliskV3M.Acquisition.joint_estimate_implies_ceiling' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3M.Acquisition.joint_estimate_implies_ceiling

/--
info: ObeliskV3M.Acquisition.joint_estimate_implies_ceiling {K a q : ℝ} (hK : 0 ≤ K) :
  (|a| + √K * |q|) ^ 2 ≤ (K + 1) * (a ^ 2 + q ^ 2)
-/
#guard_msgs in
#check ObeliskV3M.Acquisition.joint_estimate_implies_ceiling

/--
info: 'ObeliskV3M.Acquisition.cInf_gt_one' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3M.Acquisition.cInf_gt_one

/--
info: ObeliskV3M.Acquisition.cInf_gt_one : 1 < (3 + 2 * √2) / 4
-/
#guard_msgs in
#check ObeliskV3M.Acquisition.cInf_gt_one

/--
info: 'ObeliskV3M.Acquisition.excess_tendsto_of_sandwich' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3M.Acquisition.excess_tendsto_of_sandwich

/--
info: ObeliskV3M.Acquisition.excess_tendsto_of_sandwich {f g : ℝ → ℝ} (hceil : ∀ (η : ℝ), 0 < η → f η ≤ 2)
  (hbelow : ∀ (η : ℝ), 0 < η → g η ≤ f η) (hbranch : Filter.Tendsto g Filter.atTop (nhds 2)) :
  Filter.Tendsto f Filter.atTop (nhds 2)
-/
#guard_msgs in
#check ObeliskV3M.Acquisition.excess_tendsto_of_sandwich

/--
info: 'ObeliskV3M.Acquisition.constant_below_two_fails' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3M.Acquisition.constant_below_two_fails

/--
info: ObeliskV3M.Acquisition.constant_below_two_fails {g : ℝ → ℝ} {C : ℝ} (hC : C < 2)
  (hbranch : Filter.Tendsto g Filter.atTop (nhds 2)) : ∃ (η : ℝ), 0 < η ∧ C < g η
-/
#guard_msgs in
#check ObeliskV3M.Acquisition.constant_below_two_fails

/--
info: 'ObeliskV3M.Acquisition.branch_excess_tendsto' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3M.Acquisition.branch_excess_tendsto

/--
info: ObeliskV3M.Acquisition.branch_excess_tendsto : Filter.Tendsto (fun (η : ℝ) => 2 - 4 * √2 / η) Filter.atTop (nhds 2)
-/
#guard_msgs in
#check ObeliskV3M.Acquisition.branch_excess_tendsto

/--
info: 'ObeliskV3M.Acquisition.quadratic_cost_tendsto' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3M.Acquisition.quadratic_cost_tendsto

/--
info: ObeliskV3M.Acquisition.quadratic_cost_tendsto :
  Filter.Tendsto (fun (η : ℝ) => (η ^ 2 + 2) / η ^ 2) Filter.atTop (nhds 1)
-/
#guard_msgs in
#check ObeliskV3M.Acquisition.quadratic_cost_tendsto

/--
info: 'ObeliskV3M.Acquisition.three_mode_trace_gap' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3M.Acquisition.three_mode_trace_gap

/--
info: ObeliskV3M.Acquisition.three_mode_trace_gap (r : ℝ) :
  have a := 1 + r;
  have b := 2 - r;
  have c := 1 - 2 * r;
  have B := (1 - r) * b ^ 2;
  B - r * a ^ 2 - 2 * c ^ 2 = (1 + r) * (2 + r) * c
-/
#guard_msgs in
#check ObeliskV3M.Acquisition.three_mode_trace_gap

/--
info: 'ObeliskV3M.Acquisition.three_mode_det_gap' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3M.Acquisition.three_mode_det_gap

/--
info: ObeliskV3M.Acquisition.three_mode_det_gap (r : ℝ) :
  have a := 1 + r;
  have b := 2 - r;
  have c := 1 - 2 * r;
  have B := (1 - r) * b ^ 2;
  (B - r * a ^ 2) * (B - 2 * c ^ 2) - 2 * a ^ 2 * b ^ 2 * c ^ 2 = 3 * r * (1 - r) * (1 + r) * c * (2 + 4 * r - r ^ 2)
-/
#guard_msgs in
#check ObeliskV3M.Acquisition.three_mode_det_gap

/--
info: 'ObeliskV3M.Acquisition.three_mode_overhead_gap' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3M.Acquisition.three_mode_overhead_gap

/--
info: ObeliskV3M.Acquisition.three_mode_overhead_gap (r : ℝ) :
  have b := 2 - r;
  have p := r * (1 - r);
  have l := 1 - p;
  have B := (1 - r) * b ^ 2;
  4 * l ^ 2 - B = r ^ 2 * (4 * r ^ 2 - 7 * r + 7)
-/
#guard_msgs in
#check ObeliskV3M.Acquisition.three_mode_overhead_gap

/--
info: 'ObeliskV3M.Acquisition.three_mode_l_minus_p' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3M.Acquisition.three_mode_l_minus_p

/--
info: ObeliskV3M.Acquisition.three_mode_l_minus_p (r : ℝ) :
  have p := r * (1 - r);
  have l := 1 - p;
  l - p = l ^ 2 - p ^ 2
-/
#guard_msgs in
#check ObeliskV3M.Acquisition.three_mode_l_minus_p

/--
info: 'ObeliskV3M.Acquisition.three_mode_quad_pos' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3M.Acquisition.three_mode_quad_pos

/--
info: ObeliskV3M.Acquisition.three_mode_quad_pos (r : ℝ) : 0 < 4 * r ^ 2 - 7 * r + 7
-/
#guard_msgs in
#check ObeliskV3M.Acquisition.three_mode_quad_pos

/--
info: 'ObeliskV3M.Acquisition.three_mode_signs' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3M.Acquisition.three_mode_signs

/--
info: ObeliskV3M.Acquisition.three_mode_signs {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1 / 2) :
  0 ≤ 1 - 2 * r ∧ 0 ≤ r * (1 - r) ∧ 0 < 1 - r * (1 - r)
-/
#guard_msgs in
#check ObeliskV3M.Acquisition.three_mode_signs

/--
info: 'ObeliskV3M.Acquisition.three_mode_deficit' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3M.Acquisition.three_mode_deficit

/--
info: ObeliskV3M.Acquisition.three_mode_deficit {l p B Q h : ℝ} (hl : 0 < l) (hQ : Q + p ≤ B * h ^ 2)
  (hid : l - p = l ^ 2 - p ^ 2) : 1 + 4 * h ^ 2 - (l + Q) / l ^ 2 ≥ (p ^ 2 + h ^ 2 * (4 * l ^ 2 - B)) / l ^ 2
-/
#guard_msgs in
#check ObeliskV3M.Acquisition.three_mode_deficit

/--
info: 'ObeliskV3M.Acquisition.quadForm_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3M.Acquisition.quadForm_nonneg

/--
info: ObeliskV3M.Acquisition.quadForm_nonneg {x z k a b : ℝ} (hx : 0 ≤ x) (hz : 0 ≤ z) (hdet : k ^ 2 ≤ x * z) :
  0 ≤ x * a ^ 2 + 2 * k * a * b + z * b ^ 2
-/
#guard_msgs in
#check ObeliskV3M.Acquisition.quadForm_nonneg

/--
info: 'ObeliskV3M.Acquisition.quadForm_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3M.Acquisition.quadForm_le

/--
info: ObeliskV3M.Acquisition.quadForm_le {σ x z k a b : ℝ} (hx : x ≤ σ) (hz : z ≤ σ) (hdet : k ^ 2 ≤ (σ - x) * (σ - z)) :
  x * a ^ 2 + 2 * k * a * b + z * b ^ 2 ≤ σ * (a ^ 2 + b ^ 2)
-/
#guard_msgs in
#check ObeliskV3M.Acquisition.quadForm_le

/--
info: 'ObeliskV3M.Acquisition.eigen_trace_split' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3M.Acquisition.eigen_trace_split

/--
info: ObeliskV3M.Acquisition.eigen_trace_split {d1 d2 q x z k lam1 : ℝ}
  (hchar : lam1 ^ 2 - (d1 + d2) * lam1 + d1 * d2 - q ^ 2 = 0) (hq : q ≠ 0) :
  have lam2 := d1 + d2 - lam1;
  have nsq := q ^ 2 + (lam1 - d1) ^ 2;
  d1 * x + d2 * z + 2 * q * k =
    (lam1 * (x * q ^ 2 + 2 * k * q * (lam1 - d1) + z * (lam1 - d1) ^ 2) +
        lam2 * (x * (lam1 - d1) ^ 2 - 2 * k * q * (lam1 - d1) + z * q ^ 2)) /
      nsq
-/
#guard_msgs in
#check ObeliskV3M.Acquisition.eigen_trace_split

/--
info: 'ObeliskV3M.Acquisition.weighted_eigen_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3M.Acquisition.weighted_eigen_le

/--
info: ObeliskV3M.Acquisition.weighted_eigen_le {lam1 lam2 t1 t2 B σ : ℝ} (htr : lam1 + lam2 ≤ B) (hord : lam2 ≤ lam1)
  (hB : lam1 ≤ B) (hB0 : 0 ≤ B) (ht1 : 0 ≤ t1) (ht2 : 0 ≤ t2) (hs1 : t1 ≤ σ) (hs2 : t2 ≤ σ) (hσ : 0 ≤ σ) :
  lam1 * t1 + lam2 * t2 ≤ B * σ
-/
#guard_msgs in
#check ObeliskV3M.Acquisition.weighted_eigen_le

/--
info: 'ObeliskV3M.Acquisition.small_gap_cubic_interpolation' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3M.Acquisition.small_gap_cubic_interpolation

/--
info: ObeliskV3M.Acquisition.small_gap_cubic_interpolation (t u v : ℝ) :
  t ^ 2 * u + t ^ 3 * v = t ^ 2 / 2 * ((1 + t) * (u + v) + (1 - t) * (u - v))
-/
#guard_msgs in
#check ObeliskV3M.Acquisition.small_gap_cubic_interpolation

/--
info: 'ObeliskV3M.Acquisition.small_gap_tail_deficit' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3M.Acquisition.small_gap_tail_deficit

/--
info: ObeliskV3M.Acquisition.small_gap_tail_deficit {z : ℝ} (hz : 0 ≤ z) : 3 * (1 + z ^ 2) * (1 - z ^ 2) ≤ 4 * (1 - z ^ 3)
-/
#guard_msgs in
#check ObeliskV3M.Acquisition.small_gap_tail_deficit

/--
info: def ObeliskV3M.Acquisition.mulRe : ℝ → ℝ → ℝ → ℝ → ℝ :=
fun (a b c d : ℝ) => a * c - b * d
-/
#guard_msgs in
#print ObeliskV3M.Acquisition.mulRe

/--
info: def ObeliskV3M.Acquisition.mulIm : ℝ → ℝ → ℝ → ℝ → ℝ :=
fun (a b c d : ℝ) => a * d + b * c
-/
#guard_msgs in
#print ObeliskV3M.Acquisition.mulIm

/--
info: 'ObeliskV3M.Acquisition.three_mode_cycle_det' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3M.Acquisition.three_mode_cycle_det

/--
info: ObeliskV3M.Acquisition.three_mode_cycle_det (r xr xi zr zi y : ℝ) :
  have a := 1 + r;
  have b := 2 - r;
  have c := 1 - 2 * r;
  have p := r * (1 - r);
  have x2 := xr ^ 2 + xi ^ 2;
  have z2 := zr ^ 2 + zi ^ 2;
  have kk := xr * zr - xi * zi;
  have Q := a ^ 2 * x2 + b ^ 2 * y ^ 2 + c ^ 2 * z2;
  have rhs := (1 - r) * b ^ 2 * y ^ 2 + r * a ^ 2 * x2 + 2 * c ^ 2 * z2 + 2 * a * b * c * y * kk;
  have t01r := a * xi;
  have t01i := -(a * xr);
  have t10r := a * xi;
  have t10i := a * xr;
  have t12r := c * zi;
  have t12i := -(c * zr);
  have t21r := c * zi;
  have t21i := c * zr;
  have t02 := b * y;
  have minor00 := -r * (r - 1) - ObeliskV3M.Acquisition.mulRe t12r t12i t21r t21i;
  have minor00i := -ObeliskV3M.Acquisition.mulIm t12r t12i t21r t21i;
  have inner10 := ObeliskV3M.Acquisition.mulRe t10r t10i (r - 1) 0 - ObeliskV3M.Acquisition.mulRe t12r t12i t02 0;
  have inner10i := ObeliskV3M.Acquisition.mulIm t10r t10i (r - 1) 0 - ObeliskV3M.Acquisition.mulIm t12r t12i t02 0;
  have inner20 := ObeliskV3M.Acquisition.mulRe t10r t10i t21r t21i - -r * t02;
  have inner20i := ObeliskV3M.Acquisition.mulIm t10r t10i t21r t21i;
  have detRe := minor00 - ObeliskV3M.Acquisition.mulRe t01r t01i inner10 inner10i + t02 * inner20;
  have detIm := minor00i - ObeliskV3M.Acquisition.mulIm t01r t01i inner10 inner10i + t02 * inner20i;
  detRe = Q + p - rhs ∧ detIm = 0
-/
#guard_msgs in
#check ObeliskV3M.Acquisition.three_mode_cycle_det

/--
info: 'ObeliskV3M.Acquisition.pure_state_gap_of_budget' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3M.Acquisition.pure_state_gap_of_budget

/--
info: ObeliskV3M.Acquisition.pure_state_gap_of_budget {r tail h σ : ℝ} (hr : 0 < r) (hr1 : r < 1) (ht : 0 ≤ tail)
  (hh : h ^ 2 ≤ 2) (hs : σ ^ 2 = 1 + 4 * h ^ 2) (hs0 : 0 ≤ σ) (budget : r / (1 - r) ^ 2 + (1 + r) / r * tail ≤ h ^ 2) :
  1 + r + tail ≤ σ * (1 - r)
-/
#guard_msgs in
#check ObeliskV3M.Acquisition.pure_state_gap_of_budget

/--
info: 'ObeliskV3M.Acquisition.psd_entries_of_form' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3M.Acquisition.psd_entries_of_form

/--
info: ObeliskV3M.Acquisition.psd_entries_of_form {x2 z2 k : ℝ}
  (hQ : ∀ (s t : ℝ), 0 ≤ x2 * s ^ 2 + 2 * k * s * t + z2 * t ^ 2) : 0 ≤ x2 ∧ 0 ≤ z2 ∧ k ^ 2 ≤ x2 * z2
-/
#guard_msgs in
#check ObeliskV3M.Acquisition.psd_entries_of_form

/--
info: 'ObeliskV3M.Acquisition.offdiag_block_budget' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3M.Acquisition.offdiag_block_budget

/--
info: ObeliskV3M.Acquisition.offdiag_block_budget {x2 z2 k σ : ℝ}
  (hQ :
    ∀ (s t : ℝ),
      0 ≤ x2 * s ^ 2 + 2 * k * s * t + z2 * t ^ 2 ∧ x2 * s ^ 2 + 2 * k * s * t + z2 * t ^ 2 ≤ σ * (s ^ 2 + t ^ 2)) :
  0 ≤ x2 ∧ x2 ≤ σ ∧ 0 ≤ z2 ∧ z2 ≤ σ ∧ k ^ 2 ≤ x2 * z2 ∧ k ^ 2 ≤ (σ - x2) * (σ - z2)
-/
#guard_msgs in
#check ObeliskV3M.Acquisition.offdiag_block_budget

/--
info: 'ObeliskV3M.Acquisition.diameter_leaves_room' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3M.Acquisition.diameter_leaves_room

/--
info: ObeliskV3M.Acquisition.diameter_leaves_room {x2 z2 k y2 h2 s t : ℝ}
  (hbound : x2 * s ^ 2 + 2 * k * s * t + z2 * t ^ 2 + y2 * (s ^ 2 + t ^ 2) ≤ h2 * (s ^ 2 + t ^ 2)) :
  x2 * s ^ 2 + 2 * k * s * t + z2 * t ^ 2 ≤ (h2 - y2) * (s ^ 2 + t ^ 2)
-/
#guard_msgs in
#check ObeliskV3M.Acquisition.diameter_leaves_room

/--
info: 'ObeliskV3M.Acquisition.middle_component_sq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3M.Acquisition.middle_component_sq

/--
info: ObeliskV3M.Acquisition.middle_component_sq (xr xi zr zi s t : ℝ) :
  have x2 := xr ^ 2 + xi ^ 2;
  have z2 := zr ^ 2 + zi ^ 2;
  have kk := xr * zr - xi * zi;
  (xr * s + zr * t) ^ 2 + (-(xi * s) + zi * t) ^ 2 = x2 * s ^ 2 + z2 * t ^ 2 + 2 * kk * s * t
-/
#guard_msgs in
#check ObeliskV3M.Acquisition.middle_component_sq

/--
info: 'ObeliskV3M.Acquisition.outer_components_cost' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3M.Acquisition.outer_components_cost

/--
info: ObeliskV3M.Acquisition.outer_components_cost (g0 g2 y s t : ℝ) :
  (g0 * s) ^ 2 + (y * t) ^ 2 + (g2 * t) ^ 2 + (y * s) ^ 2 ≥ y ^ 2 * (s ^ 2 + t ^ 2)
-/
#guard_msgs in
#check ObeliskV3M.Acquisition.outer_components_cost

/--
info: 'ObeliskV3M.Acquisition.norm_budget_for_block' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3M.Acquisition.norm_budget_for_block

/--
info: ObeliskV3M.Acquisition.norm_budget_for_block {mid outer y2 h2 norm2 : ℝ} (hsum : mid + outer ≤ h2 * norm2)
  (hcost : y2 * norm2 ≤ outer) : mid ≤ (h2 - y2) * norm2
-/
#guard_msgs in
#check ObeliskV3M.Acquisition.norm_budget_for_block

/--
info: 'ObeliskV3M.Acquisition.soft_mode_inverse_mean_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3M.Acquisition.soft_mode_inverse_mean_le

/--
info: ObeliskV3M.Acquisition.soft_mode_inverse_mean_le {μ σ η : ℝ} (hη : 0 ≤ η) (h : μ ^ 2 + σ ^ 2 ≤ η * σ) : μ ≤ η / 2
-/
#guard_msgs in
#check ObeliskV3M.Acquisition.soft_mode_inverse_mean_le

/--
info: 'ObeliskV3M.Acquisition.soft_mode_moment_identity' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3M.Acquisition.soft_mode_moment_identity

/--
info: ObeliskV3M.Acquisition.soft_mode_moment_identity.{u_1} {ι : Type u_1} [Fintype ι] (w c : ι → ℝ) (cmax η : ℝ)
  (hw1 : ∑ i : ι, w i = 1) (hcpos : ∀ (i : ι), c i ≠ 0) (hη : η ≠ 0) :
  have a := 1 / η;
  have d := ∑ i : ι, w i * c i;
  have μ := ∑ i : ι, w i / c i;
  have varC := ∑ i : ι, w i * (c i - d) ^ 2;
  cmax ^ 2 / 4 - cmax / (2 * η) - 1 / η ^ 2 =
    ∑ i : ι, w i * ((cmax - c i) * (c i - a) ^ 2 / c i) + (d - cmax / 2 - a) ^ 2 + cmax * a ^ 2 * (η / 2 - μ) +
      (varC - 1 / η ^ 2)
-/
#guard_msgs in
#check ObeliskV3M.Acquisition.soft_mode_moment_identity

/--
info: 'ObeliskV3M.Acquisition.soft_mode_eta_cmax_ge' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3M.Acquisition.soft_mode_eta_cmax_ge

/--
info: ObeliskV3M.Acquisition.soft_mode_eta_cmax_ge.{u_1} {ι : Type u_1} [Fintype ι] (w c : ι → ℝ) (cmax η : ℝ)
  (hw0 : ∀ (i : ι), 0 ≤ w i) (hw1 : ∑ i : ι, w i = 1) (hcpos : ∀ (i : ι), 0 < c i) (hcle : ∀ (i : ι), c i ≤ cmax)
  (hcmax : 0 ≤ cmax) (hη : 0 < η) (hvar : 1 / η ^ 2 ≤ ∑ i : ι, w i * (c i - ∑ j : ι, w j * c j) ^ 2)
  (hμ : ∑ i : ι, w i / c i ≤ η / 2) : 5 ≤ (η * cmax - 1) ^ 2 ∧ 1 + √5 ≤ η * cmax
-/
#guard_msgs in
#check ObeliskV3M.Acquisition.soft_mode_eta_cmax_ge

/--
info: 'ObeliskV3M.Acquisition.relaxed_witness_below_soft_mode_floor' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3M.Acquisition.relaxed_witness_below_soft_mode_floor

/--
info: ObeliskV3M.Acquisition.relaxed_witness_below_soft_mode_floor : 3 < 1 + √5
-/
#guard_msgs in
#check ObeliskV3M.Acquisition.relaxed_witness_below_soft_mode_floor

/--
info: 'ObeliskV3M.Acquisition.small_gap_resolvent_frobenius_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3M.Acquisition.small_gap_resolvent_frobenius_le

/--
info: ObeliskV3M.Acquisition.small_gap_resolvent_frobenius_le.{u_1} {ι : Type u_1} [Fintype ι] (g : ι → ℝ) (D : Matrix ι ι ℂ)
  (η : ℝ) (hdiam : ∀ (j k : ι), |g j - g k| ≤ η) :
  ∑ j : ι, ∑ k : ι, ‖(1 + Complex.I * (↑(g j - g k) : ℂ)) * D j k‖ ^ 2 ≤ (1 + η ^ 2) * ∑ j : ι, ∑ k : ι, ‖D j k‖ ^ 2
-/
#guard_msgs in
#check ObeliskV3M.Acquisition.small_gap_resolvent_frobenius_le

/--
info: 'ObeliskV3M.Acquisition.spectral_cube_tail_lower' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3M.Acquisition.spectral_cube_tail_lower

/--
info: ObeliskV3M.Acquisition.spectral_cube_tail_lower.{u_1} {ι : Type u_1} [Fintype ι] [DecidableEq ι] (lam : ι → ℝ) (i0 : ι)
  (L : ℝ) (hi0 : lam i0 = L) :
  have t := ∑ i : ι, lam i ^ 2;
  have z := √(t - L ^ 2);
  L ^ 3 - z ^ 3 ≤ ∑ i : ι, lam i ^ 3
-/
#guard_msgs in
#check ObeliskV3M.Acquisition.spectral_cube_tail_lower

/--
info: 'ObeliskV3M.Acquisition.spectral_trace_cube_ge_quad' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3M.Acquisition.spectral_trace_cube_ge_quad

/--
info: ObeliskV3M.Acquisition.spectral_trace_cube_ge_quad.{u_1} {ι : Type u_1} [Fintype ι] [DecidableEq ι] (d : ι → ℝ) (i0 : ι)
  (hi0 : d i0 = 1) :
  have l := ∑ i : ι, d i ^ 2;
  3 * l * (2 - l) / 4 ≤ ∑ i : ι, d i ^ 3
-/
#guard_msgs in
#check ObeliskV3M.Acquisition.spectral_trace_cube_ge_quad

/--
info: 'ObeliskV3M.Acquisition.small_gap_ratio_of_cubic_trace' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3M.Acquisition.small_gap_ratio_of_cubic_trace

/--
info: ObeliskV3M.Acquisition.small_gap_ratio_of_cubic_trace.{u_1} {ι : Type u_1} [Fintype ι] [DecidableEq ι] (d : ι → ℝ)
  (i0 : ι) (hi0 : d i0 = 1) {s trH2 csq : ℝ} (hs : 0 < s) (htrH2 : 0 ≤ trH2) (hcsq : 0 ≤ csq)
  (hres : trH2 ≤ s * ∑ i : ι, d i ^ 2) (hcubic : s * ∑ i : ι, d i ^ 3 ≤ 3 / 2 * (s * ∑ i : ι, d i ^ 2 - trH2)) :
  have l := ∑ i : ι, d i ^ 2;
  2 * trH2 / (l ^ 2 + csq) ≤ 2 * trH2 / l ^ 2 ∧ 2 * trH2 / l ^ 2 ≤ s
-/
#guard_msgs in
#check ObeliskV3M.Acquisition.small_gap_ratio_of_cubic_trace

/--
info: 'ObeliskV3M.Acquisition.full_pair_pair_ineq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3M.Acquisition.full_pair_pair_ineq

/--
info: ObeliskV3M.Acquisition.full_pair_pair_ineq {L x y : ℝ} (hx : x ≤ L) (hy : y ≤ L) :
  L / 3 * (x - y) ^ 2 - 2 / 3 * (x ^ 2 * (L - x) + y ^ 2 * (L - y)) ≤ (x + y) / 2 * (x - y) ^ 2
-/
#guard_msgs in
#check ObeliskV3M.Acquisition.full_pair_pair_ineq

/--
info: 'ObeliskV3M.Acquisition.full_pair_common_power_lower' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3M.Acquisition.full_pair_common_power_lower

/--
info: ObeliskV3M.Acquisition.full_pair_common_power_lower.{u_1} {ι : Type u_1} [Fintype ι] (lam : ι → ℝ) (g2 : ι → ι → ℝ)
  (L η : ℝ) (hlam : ∀ (j : ι), lam j ≤ L) (hg0 : ∀ (j k : ι), 0 ≤ g2 j k) (hgsym : ∀ (j k : ι), g2 j k = g2 k j)
  (hgrow : ∀ (j : ι), ∑ k : ι, g2 j k ≤ η ^ 2 / 4)
  (hnorm : ∑ j : ι, lam j ^ 2 + ∑ j : ι, ∑ k : ι, (lam j - lam k) ^ 2 * g2 j k = 2) :
  have t := ∑ j : ι, lam j ^ 2;
  have tr3 := ∑ j : ι, lam j ^ 3;
  have c := tr3 + ∑ j : ι, ∑ k : ι, lam j * (lam j - lam k) ^ 2 * g2 j k;
  have K := 1 + η ^ 2;
  (K + 2) / 3 * tr3 + L / 3 * (2 - K * t) ≤ c
-/
#guard_msgs in
#check ObeliskV3M.Acquisition.full_pair_common_power_lower

/--
info: 'ObeliskV3M.Acquisition.theorem_11_witness_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3M.Acquisition.theorem_11_witness_nonneg

/--
info: ObeliskV3M.Acquisition.theorem_11_witness_nonneg {q s : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hs0 : 0 ≤ s) :
  0 ≤
    9 * (q - 2) ^ 3 * (q - 1) * s ^ 2 + (q - 1) * (34 * q ^ 3 - 86 * q ^ 2 + 39 * q - 9) * s +
      q * (20 * q ^ 3 + 12 * q ^ 2 + 19 * q + 3)
-/
#guard_msgs in
#check ObeliskV3M.Acquisition.theorem_11_witness_nonneg

/--
info: 'ObeliskV3M.Acquisition.theorem_12b_cross_product_ge' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3M.Acquisition.theorem_12b_cross_product_ge

/--
info: ObeliskV3M.Acquisition.theorem_12b_cross_product_ge {q s : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
  12 / 5 ≤
    (72 * q ^ 4 - 180 * q ^ 3 + 162 * q ^ 2 - 63 * q + 9) * s ^ 2 +
        (272 * q ^ 4 - 660 * q ^ 3 + 625 * q ^ 2 - 291 * q + 54) * s +
      (160 * q ^ 4 - 240 * q ^ 3 + 194 * q ^ 2 - 78 * q + 18)
-/
#guard_msgs in
#check ObeliskV3M.Acquisition.theorem_12b_cross_product_ge

/--
info: 'ObeliskV3M.Acquisition.directional_quarter_cap_scalar' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3M.Acquisition.directional_quarter_cap_scalar

/--
info: ObeliskV3M.Acquisition.directional_quarter_cap_scalar {g τ u2 : ℝ} (hg : 0 ≤ g) (hτ : |τ| ≤ 1) (hu0 : 0 ≤ u2)
  (hu1 : u2 ≤ 1) : |-(g / 2) * τ * u2 / (1 + u2)| ≤ g / 4
-/
#guard_msgs in
#check ObeliskV3M.Acquisition.directional_quarter_cap_scalar

/--
info: 'ObeliskV3M.Acquisition.middle_factor_counterexample_exceeds' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3M.Acquisition.middle_factor_counterexample_exceeds

/--
info: ObeliskV3M.Acquisition.middle_factor_counterexample_exceeds :
  have g := 1 / 5;
  have s := g ^ 2;
  7 * s * (5 - s) * (3 * s + 10) / (s ^ 2 - 5 * s + 50) ^ 2 = g ^ 2 / (4 * (2 - g)) + 4847531 / 43597254420
-/
#guard_msgs in
#check ObeliskV3M.Acquisition.middle_factor_counterexample_exceeds

/--
info: 'ObeliskV3M.Acquisition.theorem_12_symmetric_endpoints_nonneg' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3M.Acquisition.theorem_12_symmetric_endpoints_nonneg

/--
info: ObeliskV3M.Acquisition.theorem_12_symmetric_endpoints_nonneg {q z : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hz0 : 0 ≤ z)
  (hz1 : z ≤ 1) :
  0 ≤
    (20 * q ^ 4 - 130 * q ^ 3 + 226 * q ^ 2 - 122 * q + 6) * z ^ 3 +
          (60 * q ^ 4 - 132 * q ^ 3 - 30 * q ^ 2 + 96 * q + 6) * z ^ 2 +
        (60 * q ^ 4 + 10 * q ^ 3 - 21 * q ^ 2 - 55 * q + 6) * z +
      q * (20 * q ^ 3 + 12 * q ^ 2 + 19 * q + 3)
-/
#guard_msgs in
#check ObeliskV3M.Acquisition.theorem_12_symmetric_endpoints_nonneg

/--
info: 'ObeliskV3M.Acquisition.theorem_13_off_center_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3M.Acquisition.theorem_13_off_center_nonneg

/--
info: ObeliskV3M.Acquisition.theorem_13_off_center_nonneg {q v : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hv0 : 0 ≤ v) (hv1 : v ≤ 1) :
  0 ≤
    (16 * q ^ 3 - 32 * q ^ 2 + 20 * q - 4) * (2 * v) ^ 4 + (-79 * q ^ 3 + 245 * q ^ 2 - 140 * q + 28) * (2 * v) ^ 3 +
          (313 * q ^ 3 - 551 * q ^ 2 + 410 * q - 64) * (2 * v) ^ 2 +
        (-636 * q ^ 3 + 648 * q ^ 2 - 114 * q + 156) * (2 * v) +
      (720 * q ^ 3 + 432 * q ^ 2 + 684 * q + 108)
-/
#guard_msgs in
#check ObeliskV3M.Acquisition.theorem_13_off_center_nonneg

/--
info: 'ObeliskV3M.Acquisition.sharp_onset_ratio_identity' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3M.Acquisition.sharp_onset_ratio_identity

/--
info: ObeliskV3M.Acquisition.sharp_onset_ratio_identity {m n W₂ : ℝ} (hm : 0 < m) (hn : 0 < n) (hW : 0 ≤ W₂) :
  (2 * m / (m ^ 2 + n ^ 2 + W₂)) ^ 2 = n⁻¹ ^ 2 * (1 + ((m - n) ^ 2 + W₂) / (2 * m * n))⁻¹ ^ 2
-/
#guard_msgs in
#check ObeliskV3M.Acquisition.sharp_onset_ratio_identity

/--
info: 'ObeliskV3M.Acquisition.sharp_onset_contrast_quad_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3M.Acquisition.sharp_onset_contrast_quad_le

/--
info: ObeliskV3M.Acquisition.sharp_onset_contrast_quad_le (ε d : ℝ) : 9 / 2 * ε * d - 54 * d ^ 2 ≤ 3 / 32 * ε ^ 2
-/
#guard_msgs in
#check ObeliskV3M.Acquisition.sharp_onset_contrast_quad_le

/--
info: 'ObeliskV3M.Acquisition.sharp_onset_full_pair_quad_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3M.Acquisition.sharp_onset_full_pair_quad_le

/--
info: ObeliskV3M.Acquisition.sharp_onset_full_pair_quad_le (ε d : ℝ) : 9 / 2 * ε * d - 441 / 4 * d ^ 2 ≤ 9 / 196 * ε ^ 2
-/
#guard_msgs in
#check ObeliskV3M.Acquisition.sharp_onset_full_pair_quad_le

/--
info: 'ObeliskV3M.Acquisition.sharp_onset_schur_cancellation' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3M.Acquisition.sharp_onset_schur_cancellation

/--
info: ObeliskV3M.Acquisition.sharp_onset_schur_cancellation :
  have r2 := (↑√2 : ℂ);
  have V0 := 1;
  have V1 := Complex.I * r2;
  have b0 := Complex.I / 9;
  have b1 := -2 * r2 / 9;
  have D :=
    -Complex.I *
      (V0 * (starRingEnd ℂ : ℂ → ℂ) b0 + V1 * (starRingEnd ℂ : ℂ → ℂ) b1 -
        (b0 * (starRingEnd ℂ : ℂ → ℂ) V0 + b1 * (starRingEnd ℂ : ℂ → ℂ) V1));
  have inv00 := -1;
  have inv01 := -2 * Complex.I * r2;
  have inv10 := 2 * Complex.I * r2;
  have inv11 := 1;
  have quad :=
    b0 * (inv00 * (starRingEnd ℂ : ℂ → ℂ) b0 + inv01 * (starRingEnd ℂ : ℂ → ℂ) b1) +
      b1 * (inv10 * (starRingEnd ℂ : ℂ → ℂ) b0 + inv11 * (starRingEnd ℂ : ℂ → ℂ) b1);
  D = -(10 / 9) ∧ D - quad = -1
-/
#guard_msgs in
#check ObeliskV3M.Acquisition.sharp_onset_schur_cancellation

/--
info: 'ObeliskV3M.Acquisition.damping_wall_soft_flux_factor' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3M.Acquisition.damping_wall_soft_flux_factor

/--
info: ObeliskV3M.Acquisition.damping_wall_soft_flux_factor {p : ℝ} (hp : p ≤ 3) : (1 - p / 2) ^ 2 * (1 + p) ≤ 1
-/
#guard_msgs in
#check ObeliskV3M.Acquisition.damping_wall_soft_flux_factor

/--
info: 'ObeliskV3M.Acquisition.damping_wall_fast_bandwidth_max' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3M.Acquisition.damping_wall_fast_bandwidth_max

/--
info: ObeliskV3M.Acquisition.damping_wall_fast_bandwidth_max (c l d : ℝ) :
  4 * (c - d) * (d - l) * (2 * c - 1) * (2 * l - 1) ≤ (c - l) ^ 2 * (2 * d - 1) ^ 2
-/
#guard_msgs in
#check ObeliskV3M.Acquisition.damping_wall_fast_bandwidth_max

/--
info: 'ObeliskV3M.Acquisition.damping_wall_chord_convexity' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3M.Acquisition.damping_wall_chord_convexity

/--
info: ObeliskV3M.Acquisition.damping_wall_chord_convexity {t a b z : ℝ} (ht : 0 < t) (ha : 1 / 2 < t * a) (haz : a ≤ z)
  (hzb : z ≤ b) : (b - a) * (z / (t * z - 1 / 2)) ≤ (b - z) * (a / (t * a - 1 / 2)) + (z - a) * (b / (t * b - 1 / 2))
-/
#guard_msgs in
#check ObeliskV3M.Acquisition.damping_wall_chord_convexity

/--
info: 'ObeliskV3M.Acquisition.damping_wall_false_obstruction_excess' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3M.Acquisition.damping_wall_false_obstruction_excess

/--
info: ObeliskV3M.Acquisition.damping_wall_false_obstruction_excess :
  have c1 := 4;
  have c2 := 4 / 7;
  have d11 := (c1 ^ 2 - 1) / 2 + 181 / 80;
  have d12 := 1 / 2;
  have d22 := (c2 ^ 2 - 1) / 2 + 11 / 80;
  have bDb := 400 * d11 + 40 * d12 + d22;
  have q' := 1713 / 490;
  (bDb / (q' * 401)) ^ 2 = 125 / 16 + 780228893461 / 30198366052416
-/
#guard_msgs in
#check ObeliskV3M.Acquisition.damping_wall_false_obstruction_excess

/--
info: 'ObeliskV3M.Acquisition.involution_block_factorization' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ObeliskV3M.Acquisition.involution_block_factorization

/--
info: ObeliskV3M.Acquisition.involution_block_factorization.{u_1} {R : Type u_1} [Ring R] (Q U V : R)
  (h : Q ^ 2 + U * V = 1) : 1 - Q ^ 2 = U * V
-/
#guard_msgs in
#check ObeliskV3M.Acquisition.involution_block_factorization

/--
info: 'ObeliskV3M.Acquisition.involution_attainment_identity' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ObeliskV3M.Acquisition.involution_attainment_identity

/--
info: ObeliskV3M.Acquisition.involution_attainment_identity.{u_1} {R : Type u_1} [Ring R] (Q q z : R) :
  have D := 1 - Q ^ 2;
  Q * (Q * q + z) + (D * q - Q * z) = q ∧ D * (Q * q + z) - Q * (D * q - Q * z) = z
-/
#guard_msgs in
#check ObeliskV3M.Acquisition.involution_attainment_identity

/--
info: 'ObeliskV3M.Acquisition.clamped_coordinate_arrival' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3M.Acquisition.clamped_coordinate_arrival

/--
info: ObeliskV3M.Acquisition.clamped_coordinate_arrival (z₀ η T : ℝ) (hz₀ : -1 ≤ z₀) (hη : 0 < η) (hT : 1 / η ≤ T) :
  0 ≤ z₀ + η * T
-/
#guard_msgs in
#check ObeliskV3M.Acquisition.clamped_coordinate_arrival

/--
info: 'ObeliskV3M.Acquisition.lyapunov_eigenvalue_sum_re_pos' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3M.Acquisition.lyapunov_eigenvalue_sum_re_pos

/--
info: ObeliskV3M.Acquisition.lyapunov_eigenvalue_sum_re_pos (lam μ : ℂ) (hlam : 0 < lam.re) (hμ : 0 < μ.re) :
  0 < (lam + star μ).re
-/
#guard_msgs in
#check ObeliskV3M.Acquisition.lyapunov_eigenvalue_sum_re_pos

/--
info: 'ObeliskV3M.Acquisition.lyapunov_eigenvalue_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3M.Acquisition.lyapunov_eigenvalue_ne_zero

/--
info: ObeliskV3M.Acquisition.lyapunov_eigenvalue_ne_zero (lam μ : ℂ) (hlam : 0 < lam.re) (hμ : 0 < μ.re) : lam + star μ ≠ 0
-/
#guard_msgs in
#check ObeliskV3M.Acquisition.lyapunov_eigenvalue_ne_zero

/--
info: 'ObeliskV3M.Acquisition.middle_factor_c_quad_prod' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3M.Acquisition.middle_factor_c_quad_prod

/--
info: ObeliskV3M.Acquisition.middle_factor_c_quad_prod (g : ℝ) (hg : g ^ 2 ≤ 1) :
  have c := (1 - √(1 - g ^ 2)) / 2;
  c * (1 - c) = g ^ 2 / 4
-/
#guard_msgs in
#check ObeliskV3M.Acquisition.middle_factor_c_quad_prod

/--
info: 'ObeliskV3M.Acquisition.middle_factor_c_at_four_fifths' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3M.Acquisition.middle_factor_c_at_four_fifths

/--
info: ObeliskV3M.Acquisition.middle_factor_c_at_four_fifths : (1 - √(1 - (4 / 5) ^ 2)) / 2 = 1 / 5
-/
#guard_msgs in
#check ObeliskV3M.Acquisition.middle_factor_c_at_four_fifths

/--
info: 'ObeliskV3M.Acquisition.middle_factor_c_at_sqrt_three_halves' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3M.Acquisition.middle_factor_c_at_sqrt_three_halves

/--
info: ObeliskV3M.Acquisition.middle_factor_c_at_sqrt_three_halves : (1 - √(1 - (√3 / 2) ^ 2)) / 2 = 1 / 4
-/
#guard_msgs in
#check ObeliskV3M.Acquisition.middle_factor_c_at_sqrt_three_halves

/--
info: 'ObeliskV3M.Acquisition.middle_factor_op_square_identity' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3M.Acquisition.middle_factor_op_square_identity

/--
info: ObeliskV3M.Acquisition.middle_factor_op_square_identity (op_sq x c : ℝ) :
  op_sq - (1 - c) * (2 * x - 1) = op_sq - 2 * (1 - c) * x + (1 - c) ^ 2 + c * (1 - c)
-/
#guard_msgs in
#check ObeliskV3M.Acquisition.middle_factor_op_square_identity

/--
info: 'ObeliskV3M.Acquisition.exterior_volume_factorization_algebra' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3M.Acquisition.exterior_volume_factorization_algebra

/--
info: ObeliskV3M.Acquisition.exterior_volume_factorization_algebra (r u : ℝ) : r * (r * u) = r ^ 2 * u
-/
#guard_msgs in
#check ObeliskV3M.Acquisition.exterior_volume_factorization_algebra

/--
info: 'ObeliskV3M.Acquisition.interior_volume_factorization_algebra' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3M.Acquisition.interior_volume_factorization_algebra

/--
info: ObeliskV3M.Acquisition.interior_volume_factorization_algebra (D e : ℝ) : D * e * (D * e) = D ^ 2 * e ^ 2
-/
#guard_msgs in
#check ObeliskV3M.Acquisition.interior_volume_factorization_algebra

/--
info: 'ObeliskV3M.Acquisition.bayes_classification_accuracy_rational' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3M.Acquisition.bayes_classification_accuracy_rational

/--
info: ObeliskV3M.Acquisition.bayes_classification_accuracy_rational : 1 / 2 * (1 / 2) + 1 / 2 * (3 / 4) = 5 / 8
-/
#guard_msgs in
#check ObeliskV3M.Acquisition.bayes_classification_accuracy_rational

/-! ## `ObeliskV6/Analysis/V3/ApexEmbedding.lean` -/

/--
info: 'ObeliskV3M.ApexEmbedding.lift_sum' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3M.ApexEmbedding.lift_sum

/--
info: ObeliskV3M.ApexEmbedding.lift_sum.{u_1, u_2, u_3} {n : Type u_1} {d : Type u_2} [Fintype n] [Fintype d] [DecidableEq n]
  [DecidableEq d] {ι : Type u_3} (s : Finset ι) (J : Matrix d n ℂ) (E : ι → Matrix n n ℂ) :
  ∑ e ∈ s, J * E e * J.conjTranspose = (J * ∑ e ∈ s, E e) * J.conjTranspose
-/
#guard_msgs in
#check ObeliskV3M.ApexEmbedding.lift_sum

/--
info: 'ObeliskV3M.ApexEmbedding.lift_parseval' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3M.ApexEmbedding.lift_parseval

/--
info: ObeliskV3M.ApexEmbedding.lift_parseval.{u_1, u_2, u_3} {n : Type u_1} {d : Type u_2} [Fintype n] [Fintype d]
  [DecidableEq n] [DecidableEq d] {ι : Type u_3} (s : Finset ι) (J : Matrix d n ℂ) (E : ι → Matrix n n ℂ)
  (P : Matrix n n ℂ) (hE : ∑ e ∈ s, E e = P) : ∑ e ∈ s, J * E e * J.conjTranspose = J * P * J.conjTranspose
-/
#guard_msgs in
#check ObeliskV3M.ApexEmbedding.lift_parseval

/--
info: 'ObeliskV3M.ApexEmbedding.lift_idempotent' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3M.ApexEmbedding.lift_idempotent

/--
info: ObeliskV3M.ApexEmbedding.lift_idempotent.{u_1, u_2} {n : Type u_1} {d : Type u_2} [Fintype n] [Fintype d]
  [DecidableEq n] [DecidableEq d] (J : Matrix d n ℂ) (hJ : J.conjTranspose * J = 1) (P : Matrix n n ℂ)
  (hP : P * P = P) : J * P * J.conjTranspose * (J * P * J.conjTranspose) = J * P * J.conjTranspose
-/
#guard_msgs in
#check ObeliskV3M.ApexEmbedding.lift_idempotent

/--
info: 'ObeliskV3M.ApexEmbedding.ledger' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3M.ApexEmbedding.ledger

/--
info: ObeliskV3M.ApexEmbedding.ledger.{u_2} {d : Type u_2} [Fintype d] [DecidableEq d] (R A B : Matrix d d ℂ) :
  (R * A).trace + (R * (B - A)).trace = (R * B).trace
-/
#guard_msgs in
#check ObeliskV3M.ApexEmbedding.ledger

/--
info: 'ObeliskV3M.ApexEmbedding.lifted_activity' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3M.ApexEmbedding.lifted_activity

/--
info: ObeliskV3M.ApexEmbedding.lifted_activity.{u_1, u_2} {n : Type u_1} {d : Type u_2} [Fintype n] [Fintype d]
  [DecidableEq n] [DecidableEq d] (J : Matrix d n ℂ) (R : Matrix d d ℂ) (u v : n → ℂ) :
  star (J.mulVec u) ⬝ᵥ R.mulVec (J.mulVec v) = star u ⬝ᵥ (J.conjTranspose * R * J).mulVec v
-/
#guard_msgs in
#check ObeliskV3M.ApexEmbedding.lifted_activity

/--
info: 'ObeliskV3M.ApexEmbedding.silence_right' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3M.ApexEmbedding.silence_right

/--
info: ObeliskV3M.ApexEmbedding.silence_right.{u_2} {d : Type u_2} [Fintype d] [DecidableEq d] (R : Matrix d d ℂ)
  (hR : R.PosSemidef) (u w : d → ℂ) (hu : star u ⬝ᵥ R.mulVec u = 0) : star w ⬝ᵥ R.mulVec u = 0
-/
#guard_msgs in
#check ObeliskV3M.ApexEmbedding.silence_right

/--
info: 'ObeliskV3M.ApexEmbedding.silence_left' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3M.ApexEmbedding.silence_left

/--
info: ObeliskV3M.ApexEmbedding.silence_left.{u_2} {d : Type u_2} [Fintype d] [DecidableEq d] (R : Matrix d d ℂ)
  (hR : R.PosSemidef) (u w : d → ℂ) (hu : star u ⬝ᵥ R.mulVec u = 0) : star u ⬝ᵥ R.mulVec w = 0
-/
#guard_msgs in
#check ObeliskV3M.ApexEmbedding.silence_left

/--
info: 'ObeliskV3M.ApexEmbedding.damping_floor' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3M.ApexEmbedding.damping_floor

/--
info: ObeliskV3M.ApexEmbedding.damping_floor.{u_1, u_3} {n : Type u_1} [Fintype n] [DecidableEq n] {m : Type u_3} [Fintype m]
  [DecidableEq m] (Kc : Matrix n n ℂ) (κ k : ℝ) (hKc : ∀ (x : n → ℂ), κ * (star x ⬝ᵥ x).re ≤ (star x ⬝ᵥ Kc.mulVec x).re)
  (x : n ⊕ m → ℂ) : min κ k * (star x ⬝ᵥ x).re ≤ (star x ⬝ᵥ (Matrix.fromBlocks Kc 0 0 ((↑k : ℂ) • 1)).mulVec x).re
-/
#guard_msgs in
#check ObeliskV3M.ApexEmbedding.damping_floor

/--
info: 'ObeliskV3M.ApexEmbedding.aggregate_posSemidef' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3M.ApexEmbedding.aggregate_posSemidef

/--
info: ObeliskV3M.ApexEmbedding.aggregate_posSemidef.{u_2, u_3} {d : Type u_2} [Fintype d] [DecidableEq d] {ι : Type u_3}
  (s : Finset ι) (w : ι → ℝ) (hw : ∀ (i : ι), 0 ≤ w i) (mu : ι → d → ℂ) (C : ι → Matrix d d ℂ)
  (hC : ∀ (i : ι), (C i).PosSemidef) :
  (∑ i ∈ s, (↑(w i) : ℂ) • (Matrix.vecMulVec (mu i) (star (mu i)) + C i)).PosSemidef
-/
#guard_msgs in
#check ObeliskV3M.ApexEmbedding.aggregate_posSemidef

/--
info: 'ObeliskV3M.ApexEmbedding.aggregate_coactivity' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3M.ApexEmbedding.aggregate_coactivity

/--
info: ObeliskV3M.ApexEmbedding.aggregate_coactivity.{u_2, u_3} {d : Type u_2} [Fintype d] [DecidableEq d] {ι : Type u_3}
  (s : Finset ι) (w : ι → ℂ) (Rk : ι → Matrix d d ℂ) (u v : d → ℂ) :
  star u ⬝ᵥ (∑ i ∈ s, w i • Rk i).mulVec v = ∑ i ∈ s, w i * star u ⬝ᵥ (Rk i).mulVec v
-/
#guard_msgs in
#check ObeliskV3M.ApexEmbedding.aggregate_coactivity

/--
info: 'ObeliskV3M.ApexEmbedding.transfer_coactivity' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3M.ApexEmbedding.transfer_coactivity

/--
info: ObeliskV3M.ApexEmbedding.transfer_coactivity.{u_2, u_3} {d : Type u_2} [Fintype d] [DecidableEq d] {d' : Type u_3}
  [Fintype d'] [DecidableEq d'] (T : Matrix d' d ℂ) (hT : T.conjTranspose * T = 1) (R : Matrix d d ℂ) (u v : d → ℂ) :
  star (T.mulVec u) ⬝ᵥ (T * R * T.conjTranspose).mulVec (T.mulVec v) = star u ⬝ᵥ R.mulVec v
-/
#guard_msgs in
#check ObeliskV3M.ApexEmbedding.transfer_coactivity

/--
info: 'ObeliskV3M.ApexEmbedding.step_posSemidef' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3M.ApexEmbedding.step_posSemidef

/--
info: ObeliskV3M.ApexEmbedding.step_posSemidef.{u_2} {d : Type u_2} [Fintype d] [DecidableEq d] (X P Q : Matrix d d ℂ)
  (hP : P.PosSemidef) (hQ : Q.PosSemidef) : (X * P * X.conjTranspose + Q).PosSemidef
-/
#guard_msgs in
#check ObeliskV3M.ApexEmbedding.step_posSemidef

/-! ## `ObeliskV6/Analysis/V3/Bridge.lean` -/

/--
info: @[reducible] def ObeliskV3M.RPt : Type :=
ObeliskV3.Pt ℝ ℝ
-/
#guard_msgs in
#print ObeliskV3M.RPt

/-! ## `ObeliskV6/Analysis/V3/ChiralScattering.lean` -/

/--
info: def ObeliskV3M.ChiralScattering.Btriv.{u_1} : {m : Type u_1} → [DecidableEq m] → ℝ → ℝ → Matrix m m ℂ → Matrix m m ℂ :=
fun {m : Type u_1} [DecidableEq m] (u v : ℝ) (U : Matrix m m ℂ) => (↑v : ℂ) • 1 + (↑u : ℂ) • U
-/
#guard_msgs in
#print ObeliskV3M.ChiralScattering.Btriv

/--
info: def ObeliskV3M.ChiralScattering.Bplus.{u_1} : {m : Type u_1} → [DecidableEq m] → ℝ → ℝ → Matrix m m ℂ → Matrix m m ℂ :=
fun {m : Type u_1} [DecidableEq m] (u v : ℝ) (U : Matrix m m ℂ) => (↑u : ℂ) • 1 + (↑v : ℂ) • U
-/
#guard_msgs in
#print ObeliskV3M.ChiralScattering.Bplus

/--
info: def ObeliskV3M.ChiralScattering.Bminus.{u_1} : {m : Type u_1} → [DecidableEq m] → ℝ → ℝ → Matrix m m ℂ → Matrix m m ℂ :=
fun {m : Type u_1} [DecidableEq m] (u v : ℝ) (U : Matrix m m ℂ) => (↑u : ℂ) • 1 + (↑v : ℂ) • U.conjTranspose
-/
#guard_msgs in
#print ObeliskV3M.ChiralScattering.Bminus

/--
info: 'ObeliskV3M.ChiralScattering.gram_plus_eq_triv' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3M.ChiralScattering.gram_plus_eq_triv

/--
info: ObeliskV3M.ChiralScattering.gram_plus_eq_triv.{u_1} {m : Type u_1} [Fintype m] [DecidableEq m] (u v : ℝ)
  (U : Matrix m m ℂ) (hU : U.conjTranspose * U = 1) :
  (ObeliskV3M.ChiralScattering.Bplus u v U).conjTranspose * ObeliskV3M.ChiralScattering.Bplus u v U =
    (ObeliskV3M.ChiralScattering.Btriv u v U).conjTranspose * ObeliskV3M.ChiralScattering.Btriv u v U
-/
#guard_msgs in
#check ObeliskV3M.ChiralScattering.gram_plus_eq_triv

/--
info: 'ObeliskV3M.ChiralScattering.gram_minus_eq_triv' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3M.ChiralScattering.gram_minus_eq_triv

/--
info: ObeliskV3M.ChiralScattering.gram_minus_eq_triv.{u_1} {m : Type u_1} [Fintype m] [DecidableEq m] (u v : ℝ)
  (U : Matrix m m ℂ) (hU₁ : U.conjTranspose * U = 1) (hU₂ : U * U.conjTranspose = 1) :
  (ObeliskV3M.ChiralScattering.Bminus u v U).conjTranspose * ObeliskV3M.ChiralScattering.Bminus u v U =
    (ObeliskV3M.ChiralScattering.Btriv u v U).conjTranspose * ObeliskV3M.ChiralScattering.Btriv u v U
-/
#guard_msgs in
#check ObeliskV3M.ChiralScattering.gram_minus_eq_triv

/--
info: def ObeliskV3M.ChiralScattering.chiralGrading.{u_1, u_2} : {T : Type u_1} →
  {m : Type u_2} → [DecidableEq T] → [DecidableEq m] → Matrix (T ⊕ m) (T ⊕ m) ℂ :=
fun {T : Type u_1} {m : Type u_2} [DecidableEq T] [DecidableEq m] => Matrix.fromBlocks 1 0 0 (-1)
-/
#guard_msgs in
#print ObeliskV3M.ChiralScattering.chiralGrading

/--
info: 'ObeliskV3M.ChiralScattering.chiralGrading_anticomm_K' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3M.ChiralScattering.chiralGrading_anticomm_K

/--
info: ObeliskV3M.ChiralScattering.chiralGrading_anticomm_K.{u_1, u_2} {T : Type u_1} {m : Type u_2} [Fintype T] [Fintype m]
  [DecidableEq T] [DecidableEq m] (B : Matrix T m ℂ) :
  ObeliskV3M.ChiralScattering.chiralGrading * Matrix.fromBlocks 0 B B.conjTranspose 0 +
      Matrix.fromBlocks 0 B B.conjTranspose 0 * ObeliskV3M.ChiralScattering.chiralGrading =
    0
-/
#guard_msgs in
#check ObeliskV3M.ChiralScattering.chiralGrading_anticomm_K

/--
info: 'ObeliskV3M.ChiralScattering.ker_chiral_index' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3M.ChiralScattering.ker_chiral_index

/--
info: ObeliskV3M.ChiralScattering.ker_chiral_index.{u_1, u_2} {T : Type u_1} {m : Type u_2} [Fintype T] [Fintype m]
  [DecidableEq T] [DecidableEq m] (d : ObeliskV3M.PolarBridge.PolarData T m) :
  (ObeliskV3M.ChiralScattering.chiralGrading * (1 - d.Pfull)).trace = (↑(Fintype.card T) : ℂ) - (↑(Fintype.card m) : ℂ)
-/
#guard_msgs in
#check ObeliskV3M.ChiralScattering.ker_chiral_index

/--
info: def ObeliskV3M.ChiralScattering.scatter.{u_1, u_2} : {N : Type u_1} →
  {P : Type u_2} → [Fintype N] → [DecidableEq P] → Matrix N P ℂ → Matrix N N ℂ → Matrix P P ℂ :=
fun {N : Type u_1} {P : Type u_2} [Fintype N] [DecidableEq P] (W : Matrix N P ℂ) (Rres : Matrix N N ℂ) =>
  1 - 2 • (W.conjTranspose * Rres * W)
-/
#guard_msgs in
#print ObeliskV3M.ChiralScattering.scatter

/--
info: 'ObeliskV3M.ChiralScattering.resolvent_sum_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3M.ChiralScattering.resolvent_sum_eq

/--
info: ObeliskV3M.ChiralScattering.resolvent_sum_eq.{u_1, u_2} {N : Type u_1} {P : Type u_2} [Fintype N] [Fintype P]
  [DecidableEq N] (K : Matrix N N ℂ) (W : Matrix N P ℂ) (Rres : Matrix N N ℂ) (hK : K.conjTranspose = K)
  (hR : (W * W.conjTranspose + Complex.I • K) * Rres = 1) :
  Rres + Rres.conjTranspose = 2 • (Rres.conjTranspose * W * W.conjTranspose * Rres)
-/
#guard_msgs in
#check ObeliskV3M.ChiralScattering.resolvent_sum_eq

/--
info: 'ObeliskV3M.ChiralScattering.scattering_unitary' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3M.ChiralScattering.scattering_unitary

/--
info: ObeliskV3M.ChiralScattering.scattering_unitary.{u_1, u_2} {N : Type u_1} {P : Type u_2} [Fintype N] [Fintype P]
  [DecidableEq N] [DecidableEq P] (K : Matrix N N ℂ) (W : Matrix N P ℂ) (Rres : Matrix N N ℂ) (hK : K.conjTranspose = K)
  (hR : (W * W.conjTranspose + Complex.I • K) * Rres = 1) :
  (ObeliskV3M.ChiralScattering.scatter W Rres).conjTranspose * ObeliskV3M.ChiralScattering.scatter W Rres = 1
-/
#guard_msgs in
#check ObeliskV3M.ChiralScattering.scattering_unitary

/--
info: 'ObeliskV3M.ChiralScattering.chiral_scattering_herm' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3M.ChiralScattering.chiral_scattering_herm

/--
info: ObeliskV3M.ChiralScattering.chiral_scattering_herm.{u_1, u_2} {N : Type u_1} {P : Type u_2} [Fintype N] [Fintype P]
  [DecidableEq N] [DecidableEq P] (K Γ : Matrix N N ℂ) (W : Matrix N P ℂ) (τ : Matrix P P ℂ) (Rres : Matrix N N ℂ)
  (hK : K.conjTranspose = K) (hΓ : Γ.conjTranspose = Γ) (hΓ2 : Γ * Γ = 1) (hanti : Γ * K + K * Γ = 0)
  (hτ : τ.conjTranspose = τ) (hτ2 : τ * τ = 1) (hGW : Γ * W = W * τ)
  (hR_left : (W * W.conjTranspose + Complex.I • K) * Rres = 1) :
  (τ * ObeliskV3M.ChiralScattering.scatter W Rres).conjTranspose = τ * ObeliskV3M.ChiralScattering.scatter W Rres
-/
#guard_msgs in
#check ObeliskV3M.ChiralScattering.chiral_scattering_herm

/--
info: def ObeliskV3M.ChiralScattering.leftChiralReflection.{u_1, u_2} : {PL : Type u_1} →
  {PR : Type u_2} → [Fintype PL] → Matrix PL PL ℂ → Matrix (PL ⊕ PR) (PL ⊕ PR) ℂ → Matrix PL PL ℂ :=
fun {PL : Type u_1} {PR : Type u_2} [Fintype PL] (τL : Matrix PL PL ℂ) (S : Matrix (PL ⊕ PR) (PL ⊕ PR) ℂ) =>
  τL * S.toBlocks₁₁
-/
#guard_msgs in
#print ObeliskV3M.ChiralScattering.leftChiralReflection

/--
info: 'ObeliskV3M.ChiralScattering.left_reflection_herm' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3M.ChiralScattering.left_reflection_herm

/--
info: ObeliskV3M.ChiralScattering.left_reflection_herm.{u_1, u_2} {PL : Type u_1} {PR : Type u_2} [Fintype PL] [Fintype PR]
  (τL : Matrix PL PL ℂ) (τR : Matrix PR PR ℂ) (S : Matrix (PL ⊕ PR) (PL ⊕ PR) ℂ)
  (hH : (Matrix.fromBlocks τL 0 0 τR * S).conjTranspose = Matrix.fromBlocks τL 0 0 τR * S) :
  (ObeliskV3M.ChiralScattering.leftChiralReflection τL S).conjTranspose =
    ObeliskV3M.ChiralScattering.leftChiralReflection τL S
-/
#guard_msgs in
#check ObeliskV3M.ChiralScattering.left_reflection_herm

/--
info: 'ObeliskV3M.ChiralScattering.left_reflection_defect_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3M.ChiralScattering.left_reflection_defect_eq

/--
info: ObeliskV3M.ChiralScattering.left_reflection_defect_eq.{u_1, u_2} {PL : Type u_1} {PR : Type u_2} [Fintype PL]
  [Fintype PR] [DecidableEq PL] [DecidableEq PR] (τL : Matrix PL PL ℂ) (S : Matrix (PL ⊕ PR) (PL ⊕ PR) ℂ)
  (hU : S.conjTranspose * S = 1) (hτL : τL.conjTranspose = τL) (hτL2 : τL * τL = 1)
  (hHL :
    (ObeliskV3M.ChiralScattering.leftChiralReflection τL S).conjTranspose =
      ObeliskV3M.ChiralScattering.leftChiralReflection τL S) :
  1 - ObeliskV3M.ChiralScattering.leftChiralReflection τL S * ObeliskV3M.ChiralScattering.leftChiralReflection τL S =
    S.toBlocks₂₁.conjTranspose * S.toBlocks₂₁
-/
#guard_msgs in
#check ObeliskV3M.ChiralScattering.left_reflection_defect_eq

/--
info: 'ObeliskV3M.ChiralScattering.left_reflection_defect_posSemidef' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3M.ChiralScattering.left_reflection_defect_posSemidef

/--
info: ObeliskV3M.ChiralScattering.left_reflection_defect_posSemidef.{u_1, u_2} {PL : Type u_1} {PR : Type u_2} [Fintype PL]
  [Fintype PR] [DecidableEq PL] [DecidableEq PR] (τL : Matrix PL PL ℂ) (S : Matrix (PL ⊕ PR) (PL ⊕ PR) ℂ)
  (hU : S.conjTranspose * S = 1) (hτL : τL.conjTranspose = τL) (hτL2 : τL * τL = 1)
  (hHL :
    (ObeliskV3M.ChiralScattering.leftChiralReflection τL S).conjTranspose =
      ObeliskV3M.ChiralScattering.leftChiralReflection τL S) :
  (1 -
      ObeliskV3M.ChiralScattering.leftChiralReflection τL S *
        ObeliskV3M.ChiralScattering.leftChiralReflection τL S).PosSemidef
-/
#guard_msgs in
#check ObeliskV3M.ChiralScattering.left_reflection_defect_posSemidef

/--
info: 'ObeliskV3M.ChiralScattering.left_reflection_sq_eq_one' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3M.ChiralScattering.left_reflection_sq_eq_one

/--
info: ObeliskV3M.ChiralScattering.left_reflection_sq_eq_one.{u_1, u_2} {PL : Type u_1} {PR : Type u_2} [Fintype PL]
  [Fintype PR] [DecidableEq PL] [DecidableEq PR] (τL : Matrix PL PL ℂ) (S : Matrix (PL ⊕ PR) (PL ⊕ PR) ℂ)
  (hU : S.conjTranspose * S = 1) (hτL : τL.conjTranspose = τL) (hτL2 : τL * τL = 1)
  (hHL :
    (ObeliskV3M.ChiralScattering.leftChiralReflection τL S).conjTranspose =
      ObeliskV3M.ChiralScattering.leftChiralReflection τL S)
  (ht : S.toBlocks₂₁ = 0) :
  ObeliskV3M.ChiralScattering.leftChiralReflection τL S * ObeliskV3M.ChiralScattering.leftChiralReflection τL S = 1
-/
#guard_msgs in
#check ObeliskV3M.ChiralScattering.left_reflection_sq_eq_one

/--
info: 'ObeliskV3M.ChiralScattering.taper_burgers_sum' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3M.ChiralScattering.taper_burgers_sum

/--
info: ObeliskV3M.ChiralScattering.taper_burgers_sum (R : ℕ) (m : ℕ → ℤ) : ∑ r ∈ Finset.range R, (m r - m (r + 1)) = m 0 - m R
-/
#guard_msgs in
#check ObeliskV3M.ChiralScattering.taper_burgers_sum

/--
info: def ObeliskV3M.ChiralScattering.apexChainB : (R : ℕ) → ℝ → ℝ → Matrix (Fin (R + 1)) (Fin R) ℂ :=
fun (R : ℕ) (u v : ℝ) =>
  (Matrix.of : (Fin (R + 1) → Fin R → ℂ) → Matrix (Fin (R + 1)) (Fin R) ℂ) fun (i : Fin (R + 1)) (j : Fin R) =>
    if (↑i : ℕ) = (↑j : ℕ) then (↑u : ℂ) else if (↑i : ℕ) = (↑j : ℕ) + 1 then (↑v : ℂ) else 0
-/
#guard_msgs in
#print ObeliskV3M.ChiralScattering.apexChainB

/--
info: def ObeliskV3M.ChiralScattering.apexZeroVec : (R : ℕ) → ℝ → ℝ → Fin (R + 1) → ℂ :=
fun (R : ℕ) (u v : ℝ) (i : Fin (R + 1)) => (-(↑u : ℂ)) ^ (↑i : ℕ) * (↑v : ℂ) ^ (R - (↑i : ℕ))
-/
#guard_msgs in
#print ObeliskV3M.ChiralScattering.apexZeroVec

/--
info: 'ObeliskV3M.ChiralScattering.apex_zero_endpoints' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3M.ChiralScattering.apex_zero_endpoints

/--
info: ObeliskV3M.ChiralScattering.apex_zero_endpoints (R : ℕ) (u v : ℝ) :
  ObeliskV3M.ChiralScattering.apexZeroVec R u v ⟨0, ⋯⟩ = (↑v : ℂ) ^ R ∧
    ObeliskV3M.ChiralScattering.apexZeroVec R u v (Fin.last R) = (-(↑u : ℂ)) ^ R
-/
#guard_msgs in
#check ObeliskV3M.ChiralScattering.apex_zero_endpoints

/--
info: 'ObeliskV3M.ChiralScattering.apex_chain_adj_ker' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3M.ChiralScattering.apex_chain_adj_ker

/--
info: ObeliskV3M.ChiralScattering.apex_chain_adj_ker (R : ℕ) (u v : ℝ) :
  (ObeliskV3M.ChiralScattering.apexChainB R u v).conjTranspose.mulVec (ObeliskV3M.ChiralScattering.apexZeroVec R u v) =
    0
-/
#guard_msgs in
#check ObeliskV3M.ChiralScattering.apex_chain_adj_ker

/--
info: 'ObeliskV3M.ChiralScattering.apex_chain_chiral_ker' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3M.ChiralScattering.apex_chain_chiral_ker

/--
info: ObeliskV3M.ChiralScattering.apex_chain_chiral_ker (R : ℕ) (u v : ℝ) :
  (Matrix.fromBlocks 0 (ObeliskV3M.ChiralScattering.apexChainB R u v)
          (ObeliskV3M.ChiralScattering.apexChainB R u v).conjTranspose 0).mulVec
      (Sum.elim (ObeliskV3M.ChiralScattering.apexZeroVec R u v) 0) =
    0
-/
#guard_msgs in
#check ObeliskV3M.ChiralScattering.apex_chain_chiral_ker

/--
info: 'ObeliskV3M.ChiralScattering.damped_chiral_scattering_herm' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3M.ChiralScattering.damped_chiral_scattering_herm

/--
info: ObeliskV3M.ChiralScattering.damped_chiral_scattering_herm.{u_1, u_2} {N : Type u_1} {P : Type u_2} [Fintype N]
  [Fintype P] [DecidableEq N] [DecidableEq P] (k0 : ℝ) (K Γ : Matrix N N ℂ) (W : Matrix N P ℂ) (τ : Matrix P P ℂ)
  (Rres : Matrix N N ℂ) (hK : K.conjTranspose = K) (hΓ : Γ.conjTranspose = Γ) (hΓ2 : Γ * Γ = 1)
  (hanti : Γ * K + K * Γ = 0) (hτ : τ.conjTranspose = τ) (hτ2 : τ * τ = 1) (hGW : Γ * W = W * τ)
  (hR : ((↑k0 : ℂ) • 1 + W * W.conjTranspose + Complex.I • K) * Rres = 1) :
  (τ * ObeliskV3M.ChiralScattering.scatter W Rres).conjTranspose = τ * ObeliskV3M.ChiralScattering.scatter W Rres
-/
#guard_msgs in
#check ObeliskV3M.ChiralScattering.damped_chiral_scattering_herm

/-! ## `ObeliskV6/Analysis/V3/CoherentMixture.lean` -/

/--
info: 'ObeliskV3M.CoherentMixture.conjTranspose_real' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3M.CoherentMixture.conjTranspose_real

/--
info: ObeliskV3M.CoherentMixture.conjTranspose_real.{u_3, u_4} {a : Type u_3} {b : Type u_4} (A : Matrix a b ℝ) :
  A.conjTranspose = A.transpose
-/
#guard_msgs in
#check ObeliskV3M.CoherentMixture.conjTranspose_real

/--
info: 'ObeliskV3M.CoherentMixture.conj_posSemidef' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3M.CoherentMixture.conj_posSemidef

/--
info: ObeliskV3M.CoherentMixture.conj_posSemidef.{u_1, u_3} {n : Type u_1} [Fintype n] {P : Matrix n n ℝ} (hP : P.PosSemidef)
  {m : Type u_3} [Fintype m] (T : Matrix m n ℝ) : (T * P * T.transpose).PosSemidef
-/
#guard_msgs in
#check ObeliskV3M.CoherentMixture.conj_posSemidef

/--
info: 'ObeliskV3M.CoherentMixture.joseph_posSemidef' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3M.CoherentMixture.joseph_posSemidef

/--
info: ObeliskV3M.CoherentMixture.joseph_posSemidef.{u_1, u_2} {n : Type u_1} {p : Type u_2} [Fintype n] [DecidableEq n]
  [Fintype p] {P : Matrix n n ℝ} (hP : P.PosSemidef) (K : Matrix n p ℝ) (H : Matrix p n ℝ) {N : Matrix p p ℝ}
  (hN : N.PosSemidef) : ((1 - K * H) * P * (1 - K * H).transpose + K * N * K.transpose).PosSemidef
-/
#guard_msgs in
#check ObeliskV3M.CoherentMixture.joseph_posSemidef

/--
info: 'ObeliskV3M.CoherentMixture.joseph_rankOne_posSemidef' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3M.CoherentMixture.joseph_rankOne_posSemidef

/--
info: ObeliskV3M.CoherentMixture.joseph_rankOne_posSemidef.{u_1} {n : Type u_1} [Fintype n] [DecidableEq n] {P : Matrix n n ℝ}
  (hP : P.PosSemidef) (K h : n → ℝ) {ν : ℝ} (hν : 0 ≤ ν) :
  ((1 - Matrix.vecMulVec K h) * P * (1 - Matrix.vecMulVec K h).transpose + ν • Matrix.vecMulVec K K).PosSemidef
-/
#guard_msgs in
#check ObeliskV3M.CoherentMixture.joseph_rankOne_posSemidef

/--
info: 'ObeliskV3M.CoherentMixture.joseph_then_tap' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3M.CoherentMixture.joseph_then_tap

/--
info: ObeliskV3M.CoherentMixture.joseph_then_tap.{u_1} {n : Type u_1} [Fintype n] [DecidableEq n] {P : Matrix n n ℝ}
  (hP : P.PosSemidef) (K h : n → ℝ) {ν : ℝ} (hν : 0 ≤ ν) (T : Matrix n n ℝ) :
  (T * ((1 - Matrix.vecMulVec K h) * P * (1 - Matrix.vecMulVec K h).transpose + ν • Matrix.vecMulVec K K) *
      T.transpose).PosSemidef
-/
#guard_msgs in
#check ObeliskV3M.CoherentMixture.joseph_then_tap

/--
info: 'ObeliskV3M.CoherentMixture.vphys_sub_half' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3M.CoherentMixture.vphys_sub_half

/--
info: ObeliskV3M.CoherentMixture.vphys_sub_half.{u_1} {n : Type u_1} [DecidableEq n] (P : Matrix n n ℝ) :
  (1 / 2) • 1 + P - (1 / 2) • 1 = P
-/
#guard_msgs in
#check ObeliskV3M.CoherentMixture.vphys_sub_half

/--
info: 'ObeliskV3M.CoherentMixture.vphys_posDef' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3M.CoherentMixture.vphys_posDef

/--
info: ObeliskV3M.CoherentMixture.vphys_posDef.{u_1} {n : Type u_1} [Fintype n] [DecidableEq n] {P : Matrix n n ℝ}
  (hP : P.PosSemidef) : ((1 / 2) • 1 + P).PosDef
-/
#guard_msgs in
#check ObeliskV3M.CoherentMixture.vphys_posDef

/--
info: 'ObeliskV3M.CoherentMixture.vphys_quadratic_floor' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3M.CoherentMixture.vphys_quadratic_floor

/--
info: ObeliskV3M.CoherentMixture.vphys_quadratic_floor.{u_1} {n : Type u_1} [Fintype n] [DecidableEq n] {P : Matrix n n ℝ}
  (hP : P.PosSemidef) (x : n → ℝ) : 1 / 2 * x ⬝ᵥ x ≤ x ⬝ᵥ ((1 / 2) • 1 + P).mulVec x
-/
#guard_msgs in
#check ObeliskV3M.CoherentMixture.vphys_quadratic_floor

/--
info: 'ObeliskV3M.CoherentMixture.state_posSemidef' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3M.CoherentMixture.state_posSemidef

/--
info: ObeliskV3M.CoherentMixture.state_posSemidef.{u_1} {k : Type u_1} [Fintype k] (m : k → ℂ) {C : Matrix k k ℂ}
  (hC : C.PosSemidef) : (Matrix.vecMulVec m (star m) + C).PosSemidef
-/
#guard_msgs in
#check ObeliskV3M.CoherentMixture.state_posSemidef

/--
info: 'ObeliskV3M.CoherentMixture.mean_part' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3M.CoherentMixture.mean_part

/--
info: ObeliskV3M.CoherentMixture.mean_part.{u_1} {k : Type u_1} [Fintype k] (m b : k → ℂ) :
  star b ⬝ᵥ (Matrix.vecMulVec m (star m)).mulVec b = star b ⬝ᵥ m * star (star b ⬝ᵥ m)
-/
#guard_msgs in
#check ObeliskV3M.CoherentMixture.mean_part

/--
info: 'ObeliskV3M.CoherentMixture.port_intensity_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3M.CoherentMixture.port_intensity_eq

/--
info: ObeliskV3M.CoherentMixture.port_intensity_eq.{u_1} {k : Type u_1} [Fintype k] (m b : k → ℂ) (C : Matrix k k ℂ) :
  star b ⬝ᵥ (Matrix.vecMulVec m (star m) + C).mulVec b =
    (↑((Complex.normSq : ℂ → ℝ) (star b ⬝ᵥ m)) : ℂ) + star b ⬝ᵥ C.mulVec b
-/
#guard_msgs in
#check ObeliskV3M.CoherentMixture.port_intensity_eq

/--
info: 'ObeliskV3M.CoherentMixture.port_silence' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3M.CoherentMixture.port_silence

/--
info: ObeliskV3M.CoherentMixture.port_silence.{u_1} {k : Type u_1} [Fintype k] (m b : k → ℂ) {C : Matrix k k ℂ}
  (hC : C.PosSemidef) (h0 : star b ⬝ᵥ (Matrix.vecMulVec m (star m) + C).mulVec b = 0) : star b ⬝ᵥ m = 0 ∧ C.mulVec b = 0
-/
#guard_msgs in
#check ObeliskV3M.CoherentMixture.port_silence

/--
info: def ObeliskV3M.CoherentMixture.tap.{u_1} : {k : Type u_1} → [DecidableEq k] → ℂ → (k → ℂ) → Matrix k k ℂ :=
fun {k : Type u_1} [DecidableEq k] (c : ℂ) (b : k → ℂ) => 1 + c • Matrix.vecMulVec b (star b)
-/
#guard_msgs in
#print ObeliskV3M.CoherentMixture.tap

/--
info: 'ObeliskV3M.CoherentMixture.tap_fixes_mean' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3M.CoherentMixture.tap_fixes_mean

/--
info: ObeliskV3M.CoherentMixture.tap_fixes_mean.{u_1} {k : Type u_1} [Fintype k] [DecidableEq k] (c : ℂ) (m b : k → ℂ)
  (hbm : star b ⬝ᵥ m = 0) : (ObeliskV3M.CoherentMixture.tap c b).mulVec m = m
-/
#guard_msgs in
#check ObeliskV3M.CoherentMixture.tap_fixes_mean

/--
info: 'ObeliskV3M.CoherentMixture.tap_fixes_cov' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3M.CoherentMixture.tap_fixes_cov

/--
info: ObeliskV3M.CoherentMixture.tap_fixes_cov.{u_1} {k : Type u_1} [Fintype k] [DecidableEq k] (c : ℂ) (b : k → ℂ)
  {C : Matrix k k ℂ} (hH : C.IsHermitian) (hCb : C.mulVec b = 0) :
  ObeliskV3M.CoherentMixture.tap c b * C * (ObeliskV3M.CoherentMixture.tap c b).conjTranspose = C
-/
#guard_msgs in
#check ObeliskV3M.CoherentMixture.tap_fixes_cov

/--
info: 'ObeliskV3M.CoherentMixture.silent_gain' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3M.CoherentMixture.silent_gain

/--
info: ObeliskV3M.CoherentMixture.silent_gain.{u_1} {k : Type u_1} [Fintype k] [DecidableEq k] (c : ℂ) (m b : k → ℂ)
  {C : Matrix k k ℂ} (hC : C.PosSemidef) (h0 : star b ⬝ᵥ (Matrix.vecMulVec m (star m) + C).mulVec b = 0) :
  C.mulVec b = 0 ∧
    star b ⬝ᵥ m = 0 ∧
      (ObeliskV3M.CoherentMixture.tap c b).mulVec m = m ∧
        ObeliskV3M.CoherentMixture.tap c b * C * (ObeliskV3M.CoherentMixture.tap c b).conjTranspose = C
-/
#guard_msgs in
#check ObeliskV3M.CoherentMixture.silent_gain

/--
info: 'ObeliskV3M.CoherentMixture.trace_outer' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3M.CoherentMixture.trace_outer

/--
info: ObeliskV3M.CoherentMixture.trace_outer.{u_1} {k : Type u_1} [Fintype k] (v : k → ℂ) :
  (Matrix.vecMulVec v (star v)).trace = star v ⬝ᵥ v
-/
#guard_msgs in
#check ObeliskV3M.CoherentMixture.trace_outer

/--
info: 'ObeliskV3M.CoherentMixture.write_trace' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3M.CoherentMixture.write_trace

/--
info: ObeliskV3M.CoherentMixture.write_trace.{u_1} {k : Type u_1} [Fintype k] (m f : k → ℂ) (C : Matrix k k ℂ) :
  (Matrix.vecMulVec (m + f) (star (m + f)) + C).trace - (Matrix.vecMulVec m (star m) + C).trace =
    star m ⬝ᵥ f + star f ⬝ᵥ m + star f ⬝ᵥ f
-/
#guard_msgs in
#check ObeliskV3M.CoherentMixture.write_trace

/--
info: 'ObeliskV3M.CoherentMixture.dot_self_normSq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3M.CoherentMixture.dot_self_normSq

/--
info: ObeliskV3M.CoherentMixture.dot_self_normSq.{u_1} {k : Type u_1} [Fintype k] (v : k → ℂ) :
  star v ⬝ᵥ v = (↑(∑ i : k, (Complex.normSq : ℂ → ℝ) (v i)) : ℂ)
-/
#guard_msgs in
#check ObeliskV3M.CoherentMixture.dot_self_normSq

/--
info: 'ObeliskV3M.CoherentMixture.write_identity' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3M.CoherentMixture.write_identity

/--
info: ObeliskV3M.CoherentMixture.write_identity.{u_1} {k : Type u_1} [Fintype k] (m f : k → ℂ) (C : Matrix k k ℂ) :
  (Matrix.vecMulVec (m + f) (star (m + f)) + C).trace - (Matrix.vecMulVec m (star m) + C).trace =
    (↑(2 * (star m ⬝ᵥ f).re + ∑ i : k, (Complex.normSq : ℂ → ℝ) (f i)) : ℂ)
-/
#guard_msgs in
#check ObeliskV3M.CoherentMixture.write_identity

/--
info: 'ObeliskV3M.CoherentMixture.write_along_mean' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3M.CoherentMixture.write_along_mean

/--
info: ObeliskV3M.CoherentMixture.write_along_mean.{u_1} {k : Type u_1} [Fintype k] (m : k → ℂ) (a : ℝ) (C : Matrix k k ℂ) :
  (Matrix.vecMulVec (m + (↑a : ℂ) • m) (star (m + (↑a : ℂ) • m)) + C).trace - (Matrix.vecMulVec m (star m) + C).trace =
    (↑((2 * a + a ^ 2) * ∑ i : k, (Complex.normSq : ℂ → ℝ) (m i)) : ℂ)
-/
#guard_msgs in
#check ObeliskV3M.CoherentMixture.write_along_mean

/--
info: 'ObeliskV3M.CoherentMixture.proj_idem' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3M.CoherentMixture.proj_idem

/--
info: ObeliskV3M.CoherentMixture.proj_idem.{u_1} {k : Type u_1} [Fintype k] (b : k → ℂ) (hb : star b ⬝ᵥ b = 1) :
  Matrix.vecMulVec b (star b) * Matrix.vecMulVec b (star b) = Matrix.vecMulVec b (star b)
-/
#guard_msgs in
#check ObeliskV3M.CoherentMixture.proj_idem

/--
info: 'ObeliskV3M.CoherentMixture.tap_gram' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3M.CoherentMixture.tap_gram

/--
info: ObeliskV3M.CoherentMixture.tap_gram.{u_1} {k : Type u_1} [Fintype k] [DecidableEq k] (b : k → ℂ) (hb : star b ⬝ᵥ b = 1)
  {ζ : ℝ} (hζ : 0 ≤ ζ) :
  (ObeliskV3M.CoherentMixture.tap ((↑√ζ : ℂ) - 1) b).conjTranspose * ObeliskV3M.CoherentMixture.tap ((↑√ζ : ℂ) - 1) b =
    1 - (↑(1 - ζ) : ℂ) • Matrix.vecMulVec b (star b)
-/
#guard_msgs in
#check ObeliskV3M.CoherentMixture.tap_gram

/--
info: 'ObeliskV3M.CoherentMixture.tap_contraction' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3M.CoherentMixture.tap_contraction

/--
info: ObeliskV3M.CoherentMixture.tap_contraction.{u_1} {k : Type u_1} [Fintype k] [DecidableEq k] (b : k → ℂ)
  (hb : star b ⬝ᵥ b = 1) {ζ : ℝ} (hζ0 : 0 ≤ ζ) (hζ1 : ζ ≤ 1) :
  (1 -
      (ObeliskV3M.CoherentMixture.tap ((↑√ζ : ℂ) - 1) b).conjTranspose *
        ObeliskV3M.CoherentMixture.tap ((↑√ζ : ℂ) - 1) b).PosSemidef
-/
#guard_msgs in
#check ObeliskV3M.CoherentMixture.tap_contraction

/-! ## `ObeliskV6/Analysis/V3/ConeMirror.lean` -/

/--
info: @[reducible] def ObeliskV3M.ConeMirror.Point : Type :=
EuclideanSpace ℝ (Fin 2) × ℝ
-/
#guard_msgs in
#print ObeliskV3M.ConeMirror.Point

/--
info: def ObeliskV3M.ConeMirror.cone : Set ObeliskV3M.ConeMirror.Point :=
{p : ObeliskV3M.ConeMirror.Point | 0 ≤ p.2 ∧ p.2 ≤ 1 ∧ ‖p.1‖ ≤ 1 - p.2}
-/
#guard_msgs in
#print ObeliskV3M.ConeMirror.cone

/--
info: def ObeliskV3M.ConeMirror.apexPt : ObeliskV3M.ConeMirror.Point :=
(0, 1)
-/
#guard_msgs in
#print ObeliskV3M.ConeMirror.apexPt

/--
info: def ObeliskV3M.ConeMirror.rd : ObeliskV3M.ConeMirror.Point → ℝ × ℝ :=
fun (p : ObeliskV3M.ConeMirror.Point) => (‖p.1‖, 1 - p.2)
-/
#guard_msgs in
#print ObeliskV3M.ConeMirror.rd

/--
info: def ObeliskV3M.ConeMirror.mirror : ℝ × ℝ → ℝ × ℝ :=
fun (q : ℝ × ℝ) => q.swap
-/
#guard_msgs in
#print ObeliskV3M.ConeMirror.mirror

/--
info: def ObeliskV3M.ConeMirror.unitSq : Set (ℝ × ℝ) :=
Set.Icc 0 1 ×ˢ Set.Icc 0 1
-/
#guard_msgs in
#print ObeliskV3M.ConeMirror.unitSq

/--
info: def ObeliskV3M.ConeMirror.outsideRD : Set (ℝ × ℝ) :=
{q : ℝ × ℝ | q ∈ ObeliskV3M.ConeMirror.unitSq ∧ q.2 ≤ q.1}
-/
#guard_msgs in
#print ObeliskV3M.ConeMirror.outsideRD

/--
info: def ObeliskV3M.ConeMirror.insideRD : Set (ℝ × ℝ) :=
{q : ℝ × ℝ | q ∈ ObeliskV3M.ConeMirror.unitSq ∧ q.1 ≤ q.2}
-/
#guard_msgs in
#print ObeliskV3M.ConeMirror.insideRD

/--
info: def ObeliskV3M.ConeMirror.surfaceRD : Set (ℝ × ℝ) :=
{q : ℝ × ℝ | q ∈ ObeliskV3M.ConeMirror.unitSq ∧ q.1 = q.2}
-/
#guard_msgs in
#print ObeliskV3M.ConeMirror.surfaceRD

/--
info: 'ObeliskV3M.ConeMirror.mirror_involutive' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3M.ConeMirror.mirror_involutive

/--
info: ObeliskV3M.ConeMirror.mirror_involutive : Function.Involutive ObeliskV3M.ConeMirror.mirror
-/
#guard_msgs in
#check ObeliskV3M.ConeMirror.mirror_involutive

/--
info: 'ObeliskV3M.ConeMirror.mirror_eq_self_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3M.ConeMirror.mirror_eq_self_iff

/--
info: ObeliskV3M.ConeMirror.mirror_eq_self_iff (q : ℝ × ℝ) : ObeliskV3M.ConeMirror.mirror q = q ↔ q.1 = q.2
-/
#guard_msgs in
#check ObeliskV3M.ConeMirror.mirror_eq_self_iff

/--
info: 'ObeliskV3M.ConeMirror.mirror_unitSq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3M.ConeMirror.mirror_unitSq

/--
info: ObeliskV3M.ConeMirror.mirror_unitSq :
  ObeliskV3M.ConeMirror.mirror '' ObeliskV3M.ConeMirror.unitSq = ObeliskV3M.ConeMirror.unitSq
-/
#guard_msgs in
#check ObeliskV3M.ConeMirror.mirror_unitSq

/--
info: 'ObeliskV3M.ConeMirror.mirror_outside' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3M.ConeMirror.mirror_outside

/--
info: ObeliskV3M.ConeMirror.mirror_outside :
  ObeliskV3M.ConeMirror.mirror '' ObeliskV3M.ConeMirror.outsideRD = ObeliskV3M.ConeMirror.insideRD
-/
#guard_msgs in
#check ObeliskV3M.ConeMirror.mirror_outside

/--
info: 'ObeliskV3M.ConeMirror.mirror_inside' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3M.ConeMirror.mirror_inside

/--
info: ObeliskV3M.ConeMirror.mirror_inside :
  ObeliskV3M.ConeMirror.mirror '' ObeliskV3M.ConeMirror.insideRD = ObeliskV3M.ConeMirror.outsideRD
-/
#guard_msgs in
#check ObeliskV3M.ConeMirror.mirror_inside

/--
info: 'ObeliskV3M.ConeMirror.outside_union_inside' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3M.ConeMirror.outside_union_inside

/--
info: ObeliskV3M.ConeMirror.outside_union_inside :
  ObeliskV3M.ConeMirror.outsideRD ∪ ObeliskV3M.ConeMirror.insideRD = ObeliskV3M.ConeMirror.unitSq
-/
#guard_msgs in
#check ObeliskV3M.ConeMirror.outside_union_inside

/--
info: 'ObeliskV3M.ConeMirror.outside_inter_inside' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3M.ConeMirror.outside_inter_inside

/--
info: ObeliskV3M.ConeMirror.outside_inter_inside :
  ObeliskV3M.ConeMirror.outsideRD ∩ ObeliskV3M.ConeMirror.insideRD = ObeliskV3M.ConeMirror.surfaceRD
-/
#guard_msgs in
#check ObeliskV3M.ConeMirror.outside_inter_inside

/--
info: def ObeliskV3M.ConeMirror.mirrorPt : ObeliskV3M.ConeMirror.Point → ObeliskV3M.ConeMirror.Point :=
fun (p : ObeliskV3M.ConeMirror.Point) => (((1 - p.2) / ‖p.1‖) • p.1, 1 - ‖p.1‖)
-/
#guard_msgs in
#print ObeliskV3M.ConeMirror.mirrorPt

/--
info: 'ObeliskV3M.ConeMirror.mirrorPt_snd' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3M.ConeMirror.mirrorPt_snd

/--
info: ObeliskV3M.ConeMirror.mirrorPt_snd (p : ObeliskV3M.ConeMirror.Point) : (ObeliskV3M.ConeMirror.mirrorPt p).2 = 1 - ‖p.1‖
-/
#guard_msgs in
#check ObeliskV3M.ConeMirror.mirrorPt_snd

/--
info: 'ObeliskV3M.ConeMirror.mirrorPt_mirrorPt' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3M.ConeMirror.mirrorPt_mirrorPt

/--
info: ObeliskV3M.ConeMirror.mirrorPt_mirrorPt {p : ObeliskV3M.ConeMirror.Point} (hr : 0 < ‖p.1‖) (hh : p.2 < 1) :
  ObeliskV3M.ConeMirror.mirrorPt (ObeliskV3M.ConeMirror.mirrorPt p) = p
-/
#guard_msgs in
#check ObeliskV3M.ConeMirror.mirrorPt_mirrorPt

/--
info: 'ObeliskV3M.ConeMirror.mirrorPt_top' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3M.ConeMirror.mirrorPt_top

/--
info: ObeliskV3M.ConeMirror.mirrorPt_top {p : ObeliskV3M.ConeMirror.Point} (hr : 0 < ‖p.1‖) (hh : p.2 = 1) :
  ObeliskV3M.ConeMirror.mirrorPt p = (0, 1 - ‖p.1‖) ∧
    ObeliskV3M.ConeMirror.mirrorPt (ObeliskV3M.ConeMirror.mirrorPt p) = ObeliskV3M.ConeMirror.apexPt ∧
      ObeliskV3M.ConeMirror.mirrorPt (ObeliskV3M.ConeMirror.mirrorPt p) ≠ p
-/
#guard_msgs in
#check ObeliskV3M.ConeMirror.mirrorPt_top

/--
info: def ObeliskV3M.ConeMirror.halfMirror : ℝ × ℝ → ℝ × ℝ :=
fun (q : ℝ × ℝ) => (1 - q.2, 1 - q.1)
-/
#guard_msgs in
#print ObeliskV3M.ConeMirror.halfMirror

/--
info: def ObeliskV3M.ConeMirror.sqd : ℝ × ℝ → ℝ × ℝ → ℝ :=
fun (a b : ℝ × ℝ) => (a.1 - b.1) ^ 2 + (a.2 - b.2) ^ 2
-/
#guard_msgs in
#print ObeliskV3M.ConeMirror.sqd

/--
info: 'ObeliskV3M.ConeMirror.halfMirror_dist' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3M.ConeMirror.halfMirror_dist

/--
info: ObeliskV3M.ConeMirror.halfMirror_dist (a b : ℝ × ℝ) :
  ObeliskV3M.ConeMirror.sqd (ObeliskV3M.ConeMirror.halfMirror a) (ObeliskV3M.ConeMirror.halfMirror b) =
    ObeliskV3M.ConeMirror.sqd a b
-/
#guard_msgs in
#check ObeliskV3M.ConeMirror.halfMirror_dist

/--
info: 'ObeliskV3M.ConeMirror.halfMirror_fixed_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3M.ConeMirror.halfMirror_fixed_iff

/--
info: ObeliskV3M.ConeMirror.halfMirror_fixed_iff (q : ℝ × ℝ) : ObeliskV3M.ConeMirror.halfMirror q = q ↔ q.1 + q.2 = 1
-/
#guard_msgs in
#check ObeliskV3M.ConeMirror.halfMirror_fixed_iff

/--
info: def ObeliskV3M.ConeMirror.cornerMap : ℝ → ℝ × ℝ → ℝ × ℝ :=
fun (k : ℝ) (q : ℝ × ℝ) => (k * (1 - q.2), 1 - q.1 / k)
-/
#guard_msgs in
#print ObeliskV3M.ConeMirror.cornerMap

/--
info: 'ObeliskV3M.ConeMirror.cornerMap_one' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3M.ConeMirror.cornerMap_one

/--
info: ObeliskV3M.ConeMirror.cornerMap_one : ObeliskV3M.ConeMirror.cornerMap 1 = ObeliskV3M.ConeMirror.halfMirror
-/
#guard_msgs in
#check ObeliskV3M.ConeMirror.cornerMap_one

/--
info: 'ObeliskV3M.ConeMirror.cornerMap_isometry_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3M.ConeMirror.cornerMap_isometry_iff

/--
info: ObeliskV3M.ConeMirror.cornerMap_isometry_iff {k : ℝ} (hk : 0 < k) :
  (∀ (a b : ℝ × ℝ),
      ObeliskV3M.ConeMirror.sqd (ObeliskV3M.ConeMirror.cornerMap k a) (ObeliskV3M.ConeMirror.cornerMap k b) =
        ObeliskV3M.ConeMirror.sqd a b) ↔
    k = 1
-/
#guard_msgs in
#check ObeliskV3M.ConeMirror.cornerMap_isometry_iff

/-! ## `ObeliskV6/Analysis/V3/Folds.lean` -/

/--
info: def ObeliskV3M.Folds.foldPair : ℝ × ℝ → ℝ :=
fun (x : ℝ × ℝ) => x.1 + x.2
-/
#guard_msgs in
#print ObeliskV3M.Folds.foldPair

/--
info: def ObeliskV3M.Folds.imbalance : ℝ × ℝ → ℝ :=
fun (x : ℝ × ℝ) => x.1 - x.2
-/
#guard_msgs in
#print ObeliskV3M.Folds.imbalance

/--
info: 'ObeliskV3M.Folds.foldPair_comm' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3M.Folds.foldPair_comm

/--
info: ObeliskV3M.Folds.foldPair_comm (x : ℝ × ℝ) :
  ObeliskV3M.Folds.foldPair x.swap = ObeliskV3M.Folds.foldPair x ∧
    ObeliskV3M.Folds.imbalance x.swap = -ObeliskV3M.Folds.imbalance x
-/
#guard_msgs in
#check ObeliskV3M.Folds.foldPair_comm

/--
info: 'ObeliskV3M.Folds.pair_recover' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3M.Folds.pair_recover

/--
info: ObeliskV3M.Folds.pair_recover (x : ℝ × ℝ) :
  x =
    ((ObeliskV3M.Folds.foldPair x + ObeliskV3M.Folds.imbalance x) / 2,
      (ObeliskV3M.Folds.foldPair x - ObeliskV3M.Folds.imbalance x) / 2)
-/
#guard_msgs in
#check ObeliskV3M.Folds.pair_recover

/--
info: 'ObeliskV3M.Folds.pair_eq_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3M.Folds.pair_eq_iff

/--
info: ObeliskV3M.Folds.pair_eq_iff (x y : ℝ × ℝ) :
  x = y ↔
    ObeliskV3M.Folds.foldPair x = ObeliskV3M.Folds.foldPair y ∧
      ObeliskV3M.Folds.imbalance x = ObeliskV3M.Folds.imbalance y
-/
#guard_msgs in
#check ObeliskV3M.Folds.pair_eq_iff

/--
info: def ObeliskV3M.Folds.oneSided : Bool → ℝ → ℝ × ℝ :=
fun (b : Bool) (m : ℝ) => if b = true then (m, 0) else (0, m)
-/
#guard_msgs in
#print ObeliskV3M.Folds.oneSided

/--
info: 'ObeliskV3M.Folds.oneSided_fold' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3M.Folds.oneSided_fold

/--
info: ObeliskV3M.Folds.oneSided_fold (b : Bool) (m : ℝ) : ObeliskV3M.Folds.foldPair (ObeliskV3M.Folds.oneSided b m) = m
-/
#guard_msgs in
#check ObeliskV3M.Folds.oneSided_fold

/--
info: 'ObeliskV3M.Folds.oneSided_injective' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3M.Folds.oneSided_injective

/--
info: ObeliskV3M.Folds.oneSided_injective {b b' : Bool} {m m' : ℝ} (hm : m ≠ 0)
  (h : ObeliskV3M.Folds.oneSided b m = ObeliskV3M.Folds.oneSided b' m') : b = b' ∧ m = m'
-/
#guard_msgs in
#check ObeliskV3M.Folds.oneSided_injective

/--
info: 'ObeliskV3M.Folds.oneSided_fibre_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3M.Folds.oneSided_fibre_eq

/--
info: ObeliskV3M.Folds.oneSided_fibre_eq {m : ℝ} (hm : m ≠ 0) :
  {x : ℝ × ℝ | (∃ (b : Bool) (n : ℝ), x = ObeliskV3M.Folds.oneSided b n) ∧ ObeliskV3M.Folds.foldPair x = m} =
      {(m, 0), (0, m)} ∧
    (m, 0) ≠ (0, m)
-/
#guard_msgs in
#check ObeliskV3M.Folds.oneSided_fibre_eq

/--
info: 'ObeliskV3M.Folds.foldPair_injective_of_side' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3M.Folds.foldPair_injective_of_side

/--
info: ObeliskV3M.Folds.foldPair_injective_of_side (b : Bool) {m m' : ℝ}
  (h :
    ObeliskV3M.Folds.foldPair (ObeliskV3M.Folds.oneSided b m) =
      ObeliskV3M.Folds.foldPair (ObeliskV3M.Folds.oneSided b m')) :
  ObeliskV3M.Folds.oneSided b m = ObeliskV3M.Folds.oneSided b m'
-/
#guard_msgs in
#check ObeliskV3M.Folds.foldPair_injective_of_side

/--
info: 'ObeliskV3M.Folds.branch_fraction_bounds' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3M.Folds.branch_fraction_bounds

/--
info: ObeliskV3M.Folds.branch_fraction_bounds {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (hs : 0 < p + q) :
  0 ≤ p / (p + q) ∧ p / (p + q) ≤ 1
-/
#guard_msgs in
#check ObeliskV3M.Folds.branch_fraction_bounds

/--
info: 'ObeliskV3M.Folds.pair_of_sum_fraction' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3M.Folds.pair_of_sum_fraction

/--
info: ObeliskV3M.Folds.pair_of_sum_fraction {p q : ℝ} (hs : p + q ≠ 0) :
  p = (p + q) * (p / (p + q)) ∧ q = (p + q) * (1 - p / (p + q))
-/
#guard_msgs in
#check ObeliskV3M.Folds.pair_of_sum_fraction

/--
info: def ObeliskV3M.Folds.foldSum : {Θ : Type} → (ObeliskV3.Pt ℝ Θ → ℝ) → ObeliskV3.Pt ℝ Θ → ℝ :=
fun {Θ : Type} (μ : ObeliskV3.Pt ℝ Θ → ℝ) (P : ObeliskV3.Pt ℝ Θ) => μ P + μ (ObeliskV3.swap P)
-/
#guard_msgs in
#print ObeliskV3M.Folds.foldSum

/--
info: def ObeliskV3M.Folds.foldImb : {Θ : Type} → (ObeliskV3.Pt ℝ Θ → ℝ) → ObeliskV3.Pt ℝ Θ → ℝ :=
fun {Θ : Type} (μ : ObeliskV3.Pt ℝ Θ → ℝ) (P : ObeliskV3.Pt ℝ Θ) => μ P - μ (ObeliskV3.swap P)
-/
#guard_msgs in
#print ObeliskV3M.Folds.foldImb

/--
info: 'ObeliskV3M.Folds.foldSum_swap' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3M.Folds.foldSum_swap

/--
info: ObeliskV3M.Folds.foldSum_swap {Θ : Type} (μ : ObeliskV3.Pt ℝ Θ → ℝ) (P : ObeliskV3.Pt ℝ Θ) :
  ObeliskV3M.Folds.foldSum μ (ObeliskV3.swap P) = ObeliskV3M.Folds.foldSum μ P
-/
#guard_msgs in
#check ObeliskV3M.Folds.foldSum_swap

/--
info: 'ObeliskV3M.Folds.foldImb_swap' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3M.Folds.foldImb_swap

/--
info: ObeliskV3M.Folds.foldImb_swap {Θ : Type} (μ : ObeliskV3.Pt ℝ Θ → ℝ) (P : ObeliskV3.Pt ℝ Θ) :
  ObeliskV3M.Folds.foldImb μ (ObeliskV3.swap P) = -ObeliskV3M.Folds.foldImb μ P
-/
#guard_msgs in
#check ObeliskV3M.Folds.foldImb_swap

/--
info: 'ObeliskV3M.Folds.foldImb_Gamma0' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3M.Folds.foldImb_Gamma0

/--
info: ObeliskV3M.Folds.foldImb_Gamma0 {Θ : Type} (μ : ObeliskV3.Pt ℝ Θ → ℝ) {P : ObeliskV3.Pt ℝ Θ}
  (hP : ObeliskV3.InGamma0 P) : ObeliskV3M.Folds.foldImb μ P = 0 ∧ ObeliskV3M.Folds.foldSum μ P = 2 * μ P
-/
#guard_msgs in
#check ObeliskV3M.Folds.foldImb_Gamma0

/--
info: 'ObeliskV3M.Folds.density_recover' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3M.Folds.density_recover

/--
info: ObeliskV3M.Folds.density_recover {Θ : Type} (μ : ObeliskV3.Pt ℝ Θ → ℝ) (P : ObeliskV3.Pt ℝ Θ) :
  μ P = (ObeliskV3M.Folds.foldSum μ P + ObeliskV3M.Folds.foldImb μ P) / 2 ∧
    μ (ObeliskV3.swap P) = (ObeliskV3M.Folds.foldSum μ P - ObeliskV3M.Folds.foldImb μ P) / 2
-/
#guard_msgs in
#check ObeliskV3M.Folds.density_recover

/--
info: 'ObeliskV3M.Folds.foldSum_total' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3M.Folds.foldSum_total

/--
info: ObeliskV3M.Folds.foldSum_total {Θ : Type} [DecidableEq (ObeliskV3.Pt ℝ Θ)] (μ : ObeliskV3.Pt ℝ Θ → ℝ)
  (S : Finset (ObeliskV3.Pt ℝ Θ)) (hS : ∀ P ∈ S, ObeliskV3.InEo P) :
  ∑ P ∈ S, ObeliskV3M.Folds.foldSum μ P = ∑ P ∈ S ∪ Finset.image ObeliskV3.swap S, μ P
-/
#guard_msgs in
#check ObeliskV3M.Folds.foldSum_total

/--
info: def ObeliskV3M.Folds.foldSumL : {Θ : Type} → (ObeliskV3.Pt ℝ Θ → ℝ) →ₗ[ℝ] ObeliskV3.Pt ℝ Θ → ℝ :=
fun {Θ : Type} => { toFun := ObeliskV3M.Folds.foldSum, map_add' := ⋯, map_smul' := ⋯ }
-/
#guard_msgs in
#print ObeliskV3M.Folds.foldSumL

/--
info: 'ObeliskV3M.Folds.foldSumL_apply' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3M.Folds.foldSumL_apply

/--
info: ObeliskV3M.Folds.foldSumL_apply {Θ : Type} (μ : ObeliskV3.Pt ℝ Θ → ℝ) :
  (ObeliskV3M.Folds.foldSumL : (ObeliskV3.Pt ℝ Θ → ℝ) → ObeliskV3.Pt ℝ Θ → ℝ) μ = ObeliskV3M.Folds.foldSum μ
-/
#guard_msgs in
#check ObeliskV3M.Folds.foldSumL_apply

/--
info: 'ObeliskV3M.Folds.foldSum_eq_zero_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3M.Folds.foldSum_eq_zero_iff

/--
info: ObeliskV3M.Folds.foldSum_eq_zero_iff {Θ : Type} (μ : ObeliskV3.Pt ℝ Θ → ℝ) :
  ObeliskV3M.Folds.foldSum μ = 0 ↔ ∀ (P : ObeliskV3.Pt ℝ Θ), μ (ObeliskV3.swap P) = -μ P
-/
#guard_msgs in
#check ObeliskV3M.Folds.foldSum_eq_zero_iff

/--
info: 'ObeliskV3M.Folds.projectable_iff' depends on axioms: [Classical.choice]
-/
#guard_msgs in
#print axioms ObeliskV3M.Folds.projectable_iff

/--
info: ObeliskV3M.Folds.projectable_iff.{u_1, u_2} {S : Type u_1} {T : Type u_2} (π : S → T) (hπ : Function.Surjective π)
  (f : S → S) : (∃ (g : T → T), ∀ (x : S), π (f x) = g (π x)) ↔ ∀ (x y : S), π x = π y → π (f x) = π (f y)
-/
#guard_msgs in
#check ObeliskV3M.Folds.projectable_iff

/--
info: 'ObeliskV3M.Folds.projectable_unique' depends on axioms: [Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3M.Folds.projectable_unique

/--
info: ObeliskV3M.Folds.projectable_unique.{u_1, u_2} {S : Type u_1} {T : Type u_2} {π : S → T} (hπ : Function.Surjective π)
  {f : S → S} {g g' : T → T} (hg : ∀ (x : S), π (f x) = g (π x)) (hg' : ∀ (x : S), π (f x) = g' (π x)) : g = g'
-/
#guard_msgs in
#check ObeliskV3M.Folds.projectable_unique

/--
info: def ObeliskV3M.Folds.swapSetoid : {Θ : Type} → Setoid (ObeliskV3.Pt ℝ Θ) :=
fun {Θ : Type} => { r := fun (P Q : ObeliskV3.Pt ℝ Θ) => Q = P ∨ Q = ObeliskV3.swap P, iseqv := ⋯ }
-/
#guard_msgs in
#print ObeliskV3M.Folds.swapSetoid

/--
info: def ObeliskV3M.Folds.swapFold : {Θ : Type} → ObeliskV3.Pt ℝ Θ → Quotient ObeliskV3M.Folds.swapSetoid :=
fun {Θ : Type} (P : ObeliskV3.Pt ℝ Θ) => ⟦P⟧
-/
#guard_msgs in
#print ObeliskV3M.Folds.swapFold

/--
info: 'ObeliskV3M.Folds.swapFold_closes_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3M.Folds.swapFold_closes_iff

/--
info: ObeliskV3M.Folds.swapFold_closes_iff {Θ : Type} (f : ObeliskV3.Pt ℝ Θ → ObeliskV3.Pt ℝ Θ) :
  (∃ (g : Quotient ObeliskV3M.Folds.swapSetoid → Quotient ObeliskV3M.Folds.swapSetoid),
      ∀ (P : ObeliskV3.Pt ℝ Θ), ObeliskV3M.Folds.swapFold (f P) = g (ObeliskV3M.Folds.swapFold P)) ↔
    ∀ (P : ObeliskV3.Pt ℝ Θ), f (ObeliskV3.swap P) = f P ∨ f (ObeliskV3.swap P) = ObeliskV3.swap (f P)
-/
#guard_msgs in
#check ObeliskV3M.Folds.swapFold_closes_iff

/--
info: 'ObeliskV3M.Folds.closure_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3M.Folds.closure_iff

/--
info: ObeliskV3M.Folds.closure_iff.{u_1, u_2, u_3} {R : Type u_1} {V : Type u_2} {W : Type u_3} [CommRing R] [AddCommGroup V]
  [Module R V] [AddCommGroup W] [Module R W] (Pv : V →ₗ[R] W) (hP : Function.Surjective (⇑Pv : V → W)) (F : V →ₗ[R] V) :
  (∃ (G : W →ₗ[R] W), Pv ∘ₗ F = G ∘ₗ Pv) ↔ ∀ (x : V), (Pv : V → W) x = 0 → (Pv : V → W) ((F : V → V) x) = 0
-/
#guard_msgs in
#check ObeliskV3M.Folds.closure_iff

/--
info: 'ObeliskV3M.Folds.closure_unique' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3M.Folds.closure_unique

/--
info: ObeliskV3M.Folds.closure_unique.{u_1, u_2, u_3} {R : Type u_1} {V : Type u_2} {W : Type u_3} [CommRing R]
  [AddCommGroup V] [Module R V] [AddCommGroup W] [Module R W] {Pv : V →ₗ[R] W} (hP : Function.Surjective (⇑Pv : V → W))
  {F : V →ₗ[R] V} {G G' : W →ₗ[R] W} (h : Pv ∘ₗ F = G ∘ₗ Pv) (h' : Pv ∘ₗ F = G' ∘ₗ Pv) : G = G'
-/
#guard_msgs in
#check ObeliskV3M.Folds.closure_unique

/--
info: 'ObeliskV3M.Folds.foldSum_closure_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3M.Folds.foldSum_closure_iff

/--
info: ObeliskV3M.Folds.foldSum_closure_iff {Θ : Type} (F : (ObeliskV3.Pt ℝ Θ → ℝ) →ₗ[ℝ] ObeliskV3.Pt ℝ Θ → ℝ) :
  (∃ (G : (ObeliskV3.Pt ℝ Θ → ℝ) →ₗ[ℝ] ObeliskV3.Pt ℝ Θ → ℝ),
      ObeliskV3M.Folds.foldSumL ∘ₗ F = G ∘ₗ ObeliskV3M.Folds.foldSumL) ↔
    ∀ (μ : ObeliskV3.Pt ℝ Θ → ℝ),
      (∀ (P : ObeliskV3.Pt ℝ Θ), μ (ObeliskV3.swap P) = -μ P) →
        ∀ (P : ObeliskV3.Pt ℝ Θ),
          (F : (ObeliskV3.Pt ℝ Θ → ℝ) → ObeliskV3.Pt ℝ Θ → ℝ) μ (ObeliskV3.swap P) =
            -(F : (ObeliskV3.Pt ℝ Θ → ℝ) → ObeliskV3.Pt ℝ Θ → ℝ) μ P
-/
#guard_msgs in
#check ObeliskV3M.Folds.foldSum_closure_iff

/--
info: 'ObeliskV3M.Folds.row_zero_of_diag_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3M.Folds.row_zero_of_diag_zero

/--
info: ObeliskV3M.Folds.row_zero_of_diag_zero.{u_1} {ι : Type u_1} [Fintype ι] [DecidableEq ι] {A : Matrix ι ι ℂ}
  (hA : A.PosSemidef) {i : ι} (hi : A i i = 0) (j : ι) : A i j = 0
-/
#guard_msgs in
#check ObeliskV3M.Folds.row_zero_of_diag_zero

/--
info: 'ObeliskV3M.Folds.no_coherence' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3M.Folds.no_coherence

/--
info: ObeliskV3M.Folds.no_coherence.{u_1} {ι : Type u_1} [Fintype ι] [DecidableEq ι] (M : (ι → ℝ) →ₗ[ℝ] Matrix ι ι ℂ)
  (hpos : ∀ (ρ : ι → ℝ), (∀ (i : ι), 0 ≤ ρ i) → ((M : (ι → ℝ) → Matrix ι ι ℂ) ρ).PosSemidef)
  (hdiag : ∀ (ρ : ι → ℝ) (i : ι), (M : (ι → ℝ) → Matrix ι ι ℂ) ρ i i = (↑(ρ i) : ℂ)) (ρ : ι → ℝ) :
  (M : (ι → ℝ) → Matrix ι ι ℂ) ρ = Matrix.diagonal fun (i : ι) => (↑(ρ i) : ℂ)
-/
#guard_msgs in
#check ObeliskV3M.Folds.no_coherence

/--
info: def ObeliskV3M.Folds.push.{u_1, u_2} : {X : Type u_1} →
  {Y : Type u_2} → [Fintype X] → [DecidableEq Y] → (X → Y) → (X → ℝ) → Y → ℝ :=
fun {X : Type u_1} {Y : Type u_2} [Fintype X] [DecidableEq Y] (f : X → Y) (μ : X → ℝ) (y : Y) =>
  ∑ x : X with f x = y, μ x
-/
#guard_msgs in
#print ObeliskV3M.Folds.push

/--
info: 'ObeliskV3M.Folds.push_total' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3M.Folds.push_total

/--
info: ObeliskV3M.Folds.push_total.{u_1, u_2} {X : Type u_1} {Y : Type u_2} [Fintype X] [DecidableEq Y] [Fintype Y] (f : X → Y)
  (μ : X → ℝ) : ∑ y : Y, ObeliskV3M.Folds.push f μ y = ∑ x : X, μ x
-/
#guard_msgs in
#check ObeliskV3M.Folds.push_total

/--
info: 'ObeliskV3M.Folds.reading_factors_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3M.Folds.reading_factors_iff

/--
info: ObeliskV3M.Folds.reading_factors_iff.{u_1, u_2} {X : Type u_1} {Y : Type u_2} [Fintype X] [DecidableEq Y] [Fintype Y]
  [DecidableEq X] {f : X → Y} (hf : Function.Surjective f) (K : X → Matrix (Fin 2) (Fin 2) ℂ) :
  (∃ (Kt : Y → Matrix (Fin 2) (Fin 2) ℂ),
      ∀ (ρ : X → ℝ), ∑ x : X, (↑(ρ x) : ℂ) • K x = ∑ y : Y, (↑(ObeliskV3M.Folds.push f ρ y) : ℂ) • Kt y) ↔
    ∀ (x x' : X), f x = f x' → K x = K x'
-/
#guard_msgs in
#check ObeliskV3M.Folds.reading_factors_iff

/--
info: def ObeliskV3M.Folds.blochTable : ℝ → ObeliskV3.Bloch ℝ → Matrix (Fin 2) (Fin 2) ℂ :=
fun (s : ℝ) (v : ObeliskV3.Bloch ℝ) =>
  !![(↑s : ℂ) + (↑v.z : ℂ), (↑v.x : ℂ) - (↑v.y : ℂ) * Complex.I;
    (↑v.x : ℂ) + (↑v.y : ℂ) * Complex.I, (↑s : ℂ) - (↑v.z : ℂ)]
-/
#guard_msgs in
#print ObeliskV3M.Folds.blochTable

/--
info: def ObeliskV3M.Folds.blochDiag : ℝ → ℝ → ℝ → Matrix (Fin 2) (Fin 2) ℂ → Matrix (Fin 2) (Fin 2) ℂ :=
fun (l1 l2 l3 : ℝ) (A : Matrix (Fin 2) (Fin 2) ℂ) =>
  !![(A 0 0 + A 1 1) / 2 + (↑l3 : ℂ) * ((A 0 0 - A 1 1) / 2),
      (↑l1 : ℂ) * ((A 0 1 + A 1 0) / 2) + (↑l2 : ℂ) * ((A 0 1 - A 1 0) / 2);
    (↑l1 : ℂ) * ((A 0 1 + A 1 0) / 2) - (↑l2 : ℂ) * ((A 0 1 - A 1 0) / 2),
      (A 0 0 + A 1 1) / 2 - (↑l3 : ℂ) * ((A 0 0 - A 1 1) / 2)]
-/
#guard_msgs in
#print ObeliskV3M.Folds.blochDiag

/--
info: 'ObeliskV3M.Folds.blochDiag_blochTable' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3M.Folds.blochDiag_blochTable

/--
info: ObeliskV3M.Folds.blochDiag_blochTable (l1 l2 l3 s : ℝ) (v : ObeliskV3.Bloch ℝ) :
  ObeliskV3M.Folds.blochDiag l1 l2 l3 (ObeliskV3M.Folds.blochTable s v) =
    ObeliskV3M.Folds.blochTable s { x := l1 * v.x, y := l2 * v.y, z := l3 * v.z }
-/
#guard_msgs in
#check ObeliskV3M.Folds.blochDiag_blochTable

/--
info: def ObeliskV3M.Folds.transposeAvg : Matrix (Fin 2) (Fin 2) ℂ → Matrix (Fin 2) (Fin 2) ℂ :=
fun (A : Matrix (Fin 2) (Fin 2) ℂ) => (1 / 2) • (A + A.transpose)
-/
#guard_msgs in
#print ObeliskV3M.Folds.transposeAvg

/--
info: 'ObeliskV3M.Folds.transposeAvg_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3M.Folds.transposeAvg_eq

/--
info: ObeliskV3M.Folds.transposeAvg_eq (A : Matrix (Fin 2) (Fin 2) ℂ) :
  ObeliskV3M.Folds.transposeAvg A = ObeliskV3M.Folds.blochDiag 1 0 1 A
-/
#guard_msgs in
#check ObeliskV3M.Folds.transposeAvg_eq

/--
info: 'ObeliskV3M.Folds.transposeAvg_blochTable' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3M.Folds.transposeAvg_blochTable

/--
info: ObeliskV3M.Folds.transposeAvg_blochTable (s : ℝ) (v : ObeliskV3.Bloch ℝ) :
  ObeliskV3M.Folds.transposeAvg (ObeliskV3M.Folds.blochTable s v) =
    ObeliskV3M.Folds.blochTable s { x := v.x, y := 0, z := v.z }
-/
#guard_msgs in
#check ObeliskV3M.Folds.transposeAvg_blochTable

/--
info: 'ObeliskV3M.Folds.transposeAvg_props' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3M.Folds.transposeAvg_props

/--
info: ObeliskV3M.Folds.transposeAvg_props (A : Matrix (Fin 2) (Fin 2) ℂ) :
  (ObeliskV3M.Folds.transposeAvg A).trace = A.trace ∧
    ObeliskV3M.Folds.transposeAvg (ObeliskV3M.Folds.transposeAvg A) = ObeliskV3M.Folds.transposeAvg A ∧
      (A.PosSemidef → (ObeliskV3M.Folds.transposeAvg A).PosSemidef)
-/
#guard_msgs in
#check ObeliskV3M.Folds.transposeAvg_props

/--
info: def ObeliskV3M.Folds.TwoPositive : (Matrix (Fin 2) (Fin 2) ℂ → Matrix (Fin 2) (Fin 2) ℂ) → Prop :=
fun (Φ : Matrix (Fin 2) (Fin 2) ℂ → Matrix (Fin 2) (Fin 2) ℂ) =>
  ∀ (A B C E : Matrix (Fin 2) (Fin 2) ℂ),
    (Matrix.fromBlocks A B C E).PosSemidef → (Matrix.fromBlocks (Φ A) (Φ B) (Φ C) (Φ E)).PosSemidef
-/
#guard_msgs in
#print ObeliskV3M.Folds.TwoPositive

/--
info: def ObeliskV3M.Folds.E00 : Matrix (Fin 2) (Fin 2) ℂ :=
!![1, 0; 0, 0]
-/
#guard_msgs in
#print ObeliskV3M.Folds.E00

/--
info: def ObeliskV3M.Folds.E01 : Matrix (Fin 2) (Fin 2) ℂ :=
!![0, 1; 0, 0]
-/
#guard_msgs in
#print ObeliskV3M.Folds.E01

/--
info: def ObeliskV3M.Folds.E10 : Matrix (Fin 2) (Fin 2) ℂ :=
!![0, 0; 1, 0]
-/
#guard_msgs in
#print ObeliskV3M.Folds.E10

/--
info: def ObeliskV3M.Folds.E11 : Matrix (Fin 2) (Fin 2) ℂ :=
!![0, 0; 0, 1]
-/
#guard_msgs in
#print ObeliskV3M.Folds.E11

/--
info: 'ObeliskV3M.Folds.omega_form' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3M.Folds.omega_form

/--
info: ObeliskV3M.Folds.omega_form (x : Fin 2 ⊕ Fin 2 → ℂ) :
  star x ⬝ᵥ
      (Matrix.fromBlocks ObeliskV3M.Folds.E00 ObeliskV3M.Folds.E01 ObeliskV3M.Folds.E10 ObeliskV3M.Folds.E11).mulVec x =
    (↑((Complex.normSq : ℂ → ℝ) (x (Sum.inl 0) + x (Sum.inr 1))) : ℂ)
-/
#guard_msgs in
#check ObeliskV3M.Folds.omega_form

/--
info: 'ObeliskV3M.Folds.omega_posSemidef' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3M.Folds.omega_posSemidef

/--
info: ObeliskV3M.Folds.omega_posSemidef :
  (Matrix.fromBlocks ObeliskV3M.Folds.E00 ObeliskV3M.Folds.E01 ObeliskV3M.Folds.E10 ObeliskV3M.Folds.E11).PosSemidef
-/
#guard_msgs in
#check ObeliskV3M.Folds.omega_posSemidef

/--
info: 'ObeliskV3M.Folds.image_form' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3M.Folds.image_form

/--
info: ObeliskV3M.Folds.image_form (l1 l2 l3 a b c d : ℝ) :
  star (Sum.elim ![(↑a : ℂ), (↑b : ℂ)] ![(↑c : ℂ), (↑d : ℂ)]) ⬝ᵥ
      (Matrix.fromBlocks (ObeliskV3M.Folds.blochDiag l1 l2 l3 ObeliskV3M.Folds.E00)
            (ObeliskV3M.Folds.blochDiag l1 l2 l3 ObeliskV3M.Folds.E01)
            (ObeliskV3M.Folds.blochDiag l1 l2 l3 ObeliskV3M.Folds.E10)
            (ObeliskV3M.Folds.blochDiag l1 l2 l3 ObeliskV3M.Folds.E11)).mulVec
        (Sum.elim ![(↑a : ℂ), (↑b : ℂ)] ![(↑c : ℂ), (↑d : ℂ)]) =
    (↑((1 + l3) / 2 * (a ^ 2 + d ^ 2) + (1 - l3) / 2 * (b ^ 2 + c ^ 2) + (l1 + l2) * a * d + (l1 - l2) * b * c) : ℂ)
-/
#guard_msgs in
#check ObeliskV3M.Folds.image_form

/--
info: 'ObeliskV3M.Folds.blochDiag_bounds' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3M.Folds.blochDiag_bounds

/--
info: ObeliskV3M.Folds.blochDiag_bounds {l1 l2 l3 : ℝ}
  (h : ObeliskV3M.Folds.TwoPositive (ObeliskV3M.Folds.blochDiag l1 l2 l3)) : |l1 + l2| ≤ 1 + l3 ∧ |l1 - l2| ≤ 1 - l3
-/
#guard_msgs in
#check ObeliskV3M.Folds.blochDiag_bounds

/--
info: 'ObeliskV3M.Folds.blur_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3M.Folds.blur_bound

/--
info: ObeliskV3M.Folds.blur_bound {l1 l3 : ℝ} (h : ObeliskV3M.Folds.TwoPositive (ObeliskV3M.Folds.blochDiag l1 0 l3)) :
  |l1| + |l3| ≤ 1
-/
#guard_msgs in
#check ObeliskV3M.Folds.blur_bound

/--
info: 'ObeliskV3M.Folds.transposeAvg_not_twoPositive' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3M.Folds.transposeAvg_not_twoPositive

/--
info: ObeliskV3M.Folds.transposeAvg_not_twoPositive : ¬ObeliskV3M.Folds.TwoPositive ObeliskV3M.Folds.transposeAvg
-/
#guard_msgs in
#check ObeliskV3M.Folds.transposeAvg_not_twoPositive

/-! ## `ObeliskV6/Analysis/V3/FortyFive.lean` -/

/--
info: def ObeliskV3M.FortyFive.InConeM : {Θ : Type} → ℝ → ObeliskV3.Pt ℝ Θ → Prop :=
fun {Θ : Type} (m : ℝ) (p : ObeliskV3.Pt ℝ Θ) => 0 ≤ p.h ∧ p.h ≤ 1 ∧ 0 ≤ p.r ∧ p.r ≤ m * (1 - p.h)
-/
#guard_msgs in
#print ObeliskV3M.FortyFive.InConeM

/--
info: def ObeliskV3M.FortyFive.IsExteriorSiteM : {Θ : Type} → ℝ → ObeliskV3.Pt ℝ Θ → Prop :=
fun {Θ : Type} (m : ℝ) (p : ObeliskV3.Pt ℝ Θ) => 0 ≤ p.h ∧ p.h < 1 ∧ m * (1 - p.h) ≤ p.r
-/
#guard_msgs in
#print ObeliskV3M.FortyFive.IsExteriorSiteM

/--
info: def ObeliskV3M.FortyFive.radialSetpointM : {Θ : Type} → ℝ → ObeliskV3.Pt ℝ Θ → ObeliskV3.Pt ℝ Θ :=
fun {Θ : Type} (m : ℝ) (p : ObeliskV3.Pt ℝ Θ) => { r := m * (1 - p.h), θ := p.θ, h := p.h }
-/
#guard_msgs in
#print ObeliskV3M.FortyFive.radialSetpointM

/--
info: def ObeliskV3M.FortyFive.verticalSetpointM : {Θ : Type} → ℝ → ObeliskV3.Pt ℝ Θ → ObeliskV3.Pt ℝ Θ :=
fun {Θ : Type} (m : ℝ) (p : ObeliskV3.Pt ℝ Θ) => { r := p.r, θ := p.θ, h := 1 - p.r / m }
-/
#guard_msgs in
#print ObeliskV3M.FortyFive.verticalSetpointM

/--
info: def ObeliskV3M.FortyFive.TwoSetpointAdmissibleM : {Θ : Type} → ℝ → ObeliskV3.Pt ℝ Θ → Prop :=
fun {Θ : Type} (m : ℝ) (p : ObeliskV3.Pt ℝ Θ) =>
  ObeliskV3M.FortyFive.InConeM m (ObeliskV3M.FortyFive.radialSetpointM m p) ∧
    ObeliskV3M.FortyFive.InConeM m (ObeliskV3M.FortyFive.verticalSetpointM m p)
-/
#guard_msgs in
#print ObeliskV3M.FortyFive.TwoSetpointAdmissibleM

/--
info: def ObeliskV3M.FortyFive.IsCellM : {Θ : Type} → ℝ → ObeliskV3.Pt ℝ Θ → Prop :=
fun {Θ : Type} (m : ℝ) (p : ObeliskV3.Pt ℝ Θ) =>
  ObeliskV3M.FortyFive.IsExteriorSiteM m p ∧ ObeliskV3M.FortyFive.TwoSetpointAdmissibleM m p
-/
#guard_msgs in
#print ObeliskV3M.FortyFive.IsCellM

/--
info: def ObeliskV3M.FortyFive.departureM : {Θ : Type} → ℝ → ObeliskV3.Pt ℝ Θ → ℝ :=
fun {Θ : Type} (m : ℝ) (p : ObeliskV3.Pt ℝ Θ) => p.r - m * (1 - p.h)
-/
#guard_msgs in
#print ObeliskV3M.FortyFive.departureM

/--
info: def ObeliskV3M.FortyFive.radialArmM : {Θ : Type} → ℝ → ObeliskV3.Pt ℝ Θ → ℝ :=
fun {Θ : Type} (m : ℝ) (p : ObeliskV3.Pt ℝ Θ) => p.r - (ObeliskV3M.FortyFive.radialSetpointM m p).r
-/
#guard_msgs in
#print ObeliskV3M.FortyFive.radialArmM

/--
info: def ObeliskV3M.FortyFive.verticalArmM : {Θ : Type} → ℝ → ObeliskV3.Pt ℝ Θ → ℝ :=
fun {Θ : Type} (m : ℝ) (p : ObeliskV3.Pt ℝ Θ) => p.h - (ObeliskV3M.FortyFive.verticalSetpointM m p).h
-/
#guard_msgs in
#print ObeliskV3M.FortyFive.verticalArmM

/--
info: 'ObeliskV3M.FortyFive.inConeM_one' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3M.FortyFive.inConeM_one

/--
info: ObeliskV3M.FortyFive.inConeM_one {Θ : Type} (p : ObeliskV3.Pt ℝ Θ) :
  ObeliskV3M.FortyFive.InConeM 1 p ↔ ObeliskV3.InCone p
-/
#guard_msgs in
#check ObeliskV3M.FortyFive.inConeM_one

/--
info: 'ObeliskV3M.FortyFive.setpointsM_one' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3M.FortyFive.setpointsM_one

/--
info: ObeliskV3M.FortyFive.setpointsM_one {Θ : Type} (p : ObeliskV3.Pt ℝ Θ) :
  ObeliskV3M.FortyFive.radialSetpointM 1 p = ObeliskV3.radialSetpoint p ∧
    ObeliskV3M.FortyFive.verticalSetpointM 1 p = ObeliskV3.verticalSetpoint p
-/
#guard_msgs in
#check ObeliskV3M.FortyFive.setpointsM_one

/--
info: 'ObeliskV3M.FortyFive.armsM_one' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3M.FortyFive.armsM_one

/--
info: ObeliskV3M.FortyFive.armsM_one {Θ : Type} (p : ObeliskV3.Pt ℝ Θ) :
  ObeliskV3M.FortyFive.departureM 1 p = ObeliskV3.departure p ∧
    ObeliskV3M.FortyFive.radialArmM 1 p = ObeliskV3.radialArm p ∧
      ObeliskV3M.FortyFive.verticalArmM 1 p = ObeliskV3.verticalArm p
-/
#guard_msgs in
#check ObeliskV3M.FortyFive.armsM_one

/--
info: 'ObeliskV3M.FortyFive.isCellM_one' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3M.FortyFive.isCellM_one

/--
info: ObeliskV3M.FortyFive.isCellM_one {Θ : Type} (p : ObeliskV3.Pt ℝ Θ) :
  ObeliskV3M.FortyFive.IsCellM 1 p ↔ ObeliskV3.IsCell p
-/
#guard_msgs in
#check ObeliskV3M.FortyFive.isCellM_one

/--
info: 'ObeliskV3M.FortyFive.eq_one_of_sq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3M.FortyFive.eq_one_of_sq

/--
info: ObeliskV3M.FortyFive.eq_one_of_sq {m : ℝ} (hm : 0 < m) (h : m ^ 2 = 1) : m = 1
-/
#guard_msgs in
#check ObeliskV3M.FortyFive.eq_one_of_sq

/--
info: 'ObeliskV3M.FortyFive.radialArmM_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3M.FortyFive.radialArmM_eq

/--
info: ObeliskV3M.FortyFive.radialArmM_eq {Θ : Type} (m : ℝ) (p : ObeliskV3.Pt ℝ Θ) :
  ObeliskV3M.FortyFive.radialArmM m p = ObeliskV3M.FortyFive.departureM m p
-/
#guard_msgs in
#check ObeliskV3M.FortyFive.radialArmM_eq

/--
info: 'ObeliskV3M.FortyFive.verticalArmM_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3M.FortyFive.verticalArmM_eq

/--
info: ObeliskV3M.FortyFive.verticalArmM_eq {Θ : Type} {m : ℝ} (hm : m ≠ 0) (p : ObeliskV3.Pt ℝ Θ) :
  ObeliskV3M.FortyFive.verticalArmM m p = ObeliskV3M.FortyFive.departureM m p / m
-/
#guard_msgs in
#check ObeliskV3M.FortyFive.verticalArmM_eq

/--
info: 'ObeliskV3M.FortyFive.arms_orthogonalM' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3M.FortyFive.arms_orthogonalM

/--
info: ObeliskV3M.FortyFive.arms_orthogonalM {Θ : Type} (m : ℝ) (p : ObeliskV3.Pt ℝ Θ) :
  (p.r - (ObeliskV3M.FortyFive.radialSetpointM m p).r) * (p.r - (ObeliskV3M.FortyFive.verticalSetpointM m p).r) +
      (p.h - (ObeliskV3M.FortyFive.radialSetpointM m p).h) * (p.h - (ObeliskV3M.FortyFive.verticalSetpointM m p).h) =
    0
-/
#guard_msgs in
#check ObeliskV3M.FortyFive.arms_orthogonalM

/--
info: 'ObeliskV3M.FortyFive.arms_equal_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3M.FortyFive.arms_equal_iff

/--
info: ObeliskV3M.FortyFive.arms_equal_iff {Θ : Type} {m : ℝ} (hm : 0 < m) {p : ObeliskV3.Pt ℝ Θ}
  (hout : m * (1 - p.h) < p.r) : ObeliskV3M.FortyFive.radialArmM m p = ObeliskV3M.FortyFive.verticalArmM m p ↔ m = 1
-/
#guard_msgs in
#check ObeliskV3M.FortyFive.arms_equal_iff

/--
info: 'ObeliskV3M.FortyFive.arms_equal_everywhere_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3M.FortyFive.arms_equal_everywhere_iff

/--
info: ObeliskV3M.FortyFive.arms_equal_everywhere_iff {Θ : Type} [Inhabited Θ] {m : ℝ} (hm : 0 < m) :
  (∀ (p : ObeliskV3.Pt ℝ Θ),
      ObeliskV3M.FortyFive.IsExteriorSiteM m p →
        ObeliskV3M.FortyFive.radialArmM m p = ObeliskV3M.FortyFive.verticalArmM m p) ↔
    m = 1
-/
#guard_msgs in
#check ObeliskV3M.FortyFive.arms_equal_everywhere_iff

/--
info: def ObeliskV3M.FortyFive.footM : {Θ : Type} → ℝ → ObeliskV3.Pt ℝ Θ → ObeliskV3.Pt ℝ Θ :=
fun {Θ : Type} (m : ℝ) (p : ObeliskV3.Pt ℝ Θ) =>
  { r := p.r - ObeliskV3M.FortyFive.departureM m p / (1 + m ^ 2), θ := p.θ,
    h := p.h - m * ObeliskV3M.FortyFive.departureM m p / (1 + m ^ 2) }
-/
#guard_msgs in
#print ObeliskV3M.FortyFive.footM

/--
info: def ObeliskV3M.FortyFive.midSetpointsM : {Θ : Type} → ℝ → ObeliskV3.Pt ℝ Θ → ObeliskV3.Pt ℝ Θ :=
fun {Θ : Type} (m : ℝ) (p : ObeliskV3.Pt ℝ Θ) =>
  { r := ((ObeliskV3M.FortyFive.radialSetpointM m p).r + (ObeliskV3M.FortyFive.verticalSetpointM m p).r) / 2, θ := p.θ,
    h := ((ObeliskV3M.FortyFive.radialSetpointM m p).h + (ObeliskV3M.FortyFive.verticalSetpointM m p).h) / 2 }
-/
#guard_msgs in
#print ObeliskV3M.FortyFive.midSetpointsM

/--
info: 'ObeliskV3M.FortyFive.footM_spec' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3M.FortyFive.footM_spec

/--
info: ObeliskV3M.FortyFive.footM_spec {Θ : Type} (m : ℝ) (p : ObeliskV3.Pt ℝ Θ) :
  (ObeliskV3M.FortyFive.footM m p).r = m * (1 - (ObeliskV3M.FortyFive.footM m p).h) ∧
    (p.r - (ObeliskV3M.FortyFive.footM m p).r) * -m + (p.h - (ObeliskV3M.FortyFive.footM m p).h) * 1 = 0
-/
#guard_msgs in
#check ObeliskV3M.FortyFive.footM_spec

/--
info: 'ObeliskV3M.FortyFive.foot_eq_midpoint_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3M.FortyFive.foot_eq_midpoint_iff

/--
info: ObeliskV3M.FortyFive.foot_eq_midpoint_iff {Θ : Type} {m : ℝ} (hm : 0 < m) {p : ObeliskV3.Pt ℝ Θ}
  (hoff : ObeliskV3M.FortyFive.departureM m p ≠ 0) :
  ObeliskV3M.FortyFive.footM m p = ObeliskV3M.FortyFive.midSetpointsM m p ↔ m = 1
-/
#guard_msgs in
#check ObeliskV3M.FortyFive.foot_eq_midpoint_iff

/--
info: 'ObeliskV3M.FortyFive.radialSetpointM_valid' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3M.FortyFive.radialSetpointM_valid

/--
info: ObeliskV3M.FortyFive.radialSetpointM_valid {Θ : Type} {m : ℝ} (hm : 0 ≤ m) {p : ObeliskV3.Pt ℝ Θ}
  (hp : ObeliskV3M.FortyFive.IsExteriorSiteM m p) :
  ObeliskV3M.FortyFive.InConeM m (ObeliskV3M.FortyFive.radialSetpointM m p) ∧
    (ObeliskV3M.FortyFive.radialSetpointM m p).r = m * (1 - (ObeliskV3M.FortyFive.radialSetpointM m p).h)
-/
#guard_msgs in
#check ObeliskV3M.FortyFive.radialSetpointM_valid

/--
info: 'ObeliskV3M.FortyFive.verticalSetpointM_valid_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3M.FortyFive.verticalSetpointM_valid_iff

/--
info: ObeliskV3M.FortyFive.verticalSetpointM_valid_iff {Θ : Type} {m : ℝ} (hm : 0 < m) (p : ObeliskV3.Pt ℝ Θ) :
  ObeliskV3M.FortyFive.InConeM m (ObeliskV3M.FortyFive.verticalSetpointM m p) ↔ 0 ≤ p.r ∧ p.r ≤ m
-/
#guard_msgs in
#check ObeliskV3M.FortyFive.verticalSetpointM_valid_iff

/--
info: 'ObeliskV3M.FortyFive.admissibleM_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3M.FortyFive.admissibleM_iff

/--
info: ObeliskV3M.FortyFive.admissibleM_iff {Θ : Type} {m : ℝ} (hm : 0 < m) {p : ObeliskV3.Pt ℝ Θ}
  (hp : ObeliskV3M.FortyFive.IsExteriorSiteM m p) : ObeliskV3M.FortyFive.TwoSetpointAdmissibleM m p ↔ p.r ≤ m
-/
#guard_msgs in
#check ObeliskV3M.FortyFive.admissibleM_iff

/--
info: 'ObeliskV3M.FortyFive.isCellM_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3M.FortyFive.isCellM_iff

/--
info: ObeliskV3M.FortyFive.isCellM_iff {Θ : Type} {m : ℝ} (hm : 0 < m) (p : ObeliskV3.Pt ℝ Θ) :
  ObeliskV3M.FortyFive.IsCellM m p ↔ 0 ≤ p.h ∧ p.h < 1 ∧ m * (1 - p.h) ≤ p.r ∧ p.r ≤ m
-/
#guard_msgs in
#check ObeliskV3M.FortyFive.isCellM_iff

/--
info: 'ObeliskV3M.FortyFive.envelope_unit_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3M.FortyFive.envelope_unit_iff

/--
info: ObeliskV3M.FortyFive.envelope_unit_iff {Θ : Type} [Inhabited Θ] {m : ℝ} (hm : 0 < m) :
  (∀ (p : ObeliskV3.Pt ℝ Θ),
      ObeliskV3M.FortyFive.IsExteriorSiteM m p → (ObeliskV3M.FortyFive.TwoSetpointAdmissibleM m p ↔ p.r ≤ 1)) ↔
    m = 1
-/
#guard_msgs in
#check ObeliskV3M.FortyFive.envelope_unit_iff

/--
info: 'ObeliskV3M.FortyFive.cells_eq_canon_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3M.FortyFive.cells_eq_canon_iff

/--
info: ObeliskV3M.FortyFive.cells_eq_canon_iff {Θ : Type} [Inhabited Θ] {m : ℝ} (hm : 0 < m) :
  (∀ (p : ObeliskV3.Pt ℝ Θ), ObeliskV3M.FortyFive.IsCellM m p ↔ ObeliskV3.IsCell p) ↔ m = 1
-/
#guard_msgs in
#check ObeliskV3M.FortyFive.cells_eq_canon_iff

/--
info: def ObeliskV3M.FortyFive.swapM : {Θ : Type} → ℝ → ObeliskV3.Pt ℝ Θ → ObeliskV3.Pt ℝ Θ :=
fun {Θ : Type} (m : ℝ) (p : ObeliskV3.Pt ℝ Θ) => { r := m * (1 - p.h), θ := p.θ, h := 1 - p.r / m }
-/
#guard_msgs in
#print ObeliskV3M.FortyFive.swapM

/--
info: 'ObeliskV3M.FortyFive.swapM_one' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3M.FortyFive.swapM_one

/--
info: ObeliskV3M.FortyFive.swapM_one {Θ : Type} (p : ObeliskV3.Pt ℝ Θ) : ObeliskV3M.FortyFive.swapM 1 p = ObeliskV3.swap p
-/
#guard_msgs in
#check ObeliskV3M.FortyFive.swapM_one

/--
info: 'ObeliskV3M.FortyFive.swapM_corner' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3M.FortyFive.swapM_corner

/--
info: ObeliskV3M.FortyFive.swapM_corner {Θ : Type} (m : ℝ) (p : ObeliskV3.Pt ℝ Θ) :
  ObeliskV3M.FortyFive.swapM m p =
    { r := (ObeliskV3M.FortyFive.radialSetpointM m p).r, θ := p.θ, h := (ObeliskV3M.FortyFive.verticalSetpointM m p).h }
-/
#guard_msgs in
#check ObeliskV3M.FortyFive.swapM_corner

/--
info: 'ObeliskV3M.FortyFive.swapM_swapM' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3M.FortyFive.swapM_swapM

/--
info: ObeliskV3M.FortyFive.swapM_swapM {Θ : Type} {m : ℝ} (hm : m ≠ 0) (p : ObeliskV3.Pt ℝ Θ) :
  ObeliskV3M.FortyFive.swapM m (ObeliskV3M.FortyFive.swapM m p) = p
-/
#guard_msgs in
#check ObeliskV3M.FortyFive.swapM_swapM

/--
info: 'ObeliskV3M.FortyFive.swapM_fixes_surface' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3M.FortyFive.swapM_fixes_surface

/--
info: ObeliskV3M.FortyFive.swapM_fixes_surface {Θ : Type} {m : ℝ} (hm : m ≠ 0) {p : ObeliskV3.Pt ℝ Θ}
  (hs : p.r = m * (1 - p.h)) : ObeliskV3M.FortyFive.swapM m p = p
-/
#guard_msgs in
#check ObeliskV3M.FortyFive.swapM_fixes_surface

/--
info: 'ObeliskV3M.FortyFive.swapM_affine_det' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3M.FortyFive.swapM_affine_det

/--
info: ObeliskV3M.FortyFive.swapM_affine_det {Θ : Type} {m : ℝ} (hm : m ≠ 0) (p : ObeliskV3.Pt ℝ Θ) :
  (ObeliskV3M.FortyFive.swapM m p).r = 0 * p.r + -m * p.h + m ∧
    (ObeliskV3M.FortyFive.swapM m p).h = -1 / m * p.r + 0 * p.h + 1 ∧ 0 * 0 - -m * (-1 / m) = -1
-/
#guard_msgs in
#check ObeliskV3M.FortyFive.swapM_affine_det

/--
info: def ObeliskV3M.FortyFive.InEoM : {Θ : Type} → ℝ → ObeliskV3.Pt ℝ Θ → Prop :=
fun {Θ : Type} (m : ℝ) (p : ObeliskV3.Pt ℝ Θ) => 0 ≤ p.h ∧ p.h < 1 ∧ m * (1 - p.h) < p.r ∧ p.r ≤ m
-/
#guard_msgs in
#print ObeliskV3M.FortyFive.InEoM

/--
info: def ObeliskV3M.FortyFive.InIoM : {Θ : Type} → ℝ → ObeliskV3.Pt ℝ Θ → Prop :=
fun {Θ : Type} (m : ℝ) (p : ObeliskV3.Pt ℝ Θ) => 0 ≤ p.h ∧ p.h < 1 ∧ 0 < p.r ∧ p.r < m * (1 - p.h)
-/
#guard_msgs in
#print ObeliskV3M.FortyFive.InIoM

/--
info: 'ObeliskV3M.FortyFive.regionsM_one' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3M.FortyFive.regionsM_one

/--
info: ObeliskV3M.FortyFive.regionsM_one {Θ : Type} (p : ObeliskV3.Pt ℝ Θ) :
  (ObeliskV3M.FortyFive.InEoM 1 p ↔ ObeliskV3.InEo p) ∧ (ObeliskV3M.FortyFive.InIoM 1 p ↔ ObeliskV3.InIo p)
-/
#guard_msgs in
#check ObeliskV3M.FortyFive.regionsM_one

/--
info: 'ObeliskV3M.FortyFive.swapM_exchanges' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3M.FortyFive.swapM_exchanges

/--
info: ObeliskV3M.FortyFive.swapM_exchanges {Θ : Type} {m : ℝ} (hm : 0 < m) (p : ObeliskV3.Pt ℝ Θ) :
  (ObeliskV3M.FortyFive.InEoM m p ↔ ObeliskV3M.FortyFive.InIoM m (ObeliskV3M.FortyFive.swapM m p)) ∧
    (ObeliskV3M.FortyFive.InIoM m p ↔ ObeliskV3M.FortyFive.InEoM m (ObeliskV3M.FortyFive.swapM m p))
-/
#guard_msgs in
#check ObeliskV3M.FortyFive.swapM_exchanges

/--
info: def ObeliskV3M.FortyFive.sqDist : {Θ : Type} → ObeliskV3.Pt ℝ Θ → ObeliskV3.Pt ℝ Θ → ℝ :=
fun {Θ : Type} (p q : ObeliskV3.Pt ℝ Θ) => (p.r - q.r) ^ 2 + (p.h - q.h) ^ 2
-/
#guard_msgs in
#print ObeliskV3M.FortyFive.sqDist

/--
info: 'ObeliskV3M.FortyFive.swapM_isometry_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3M.FortyFive.swapM_isometry_iff

/--
info: ObeliskV3M.FortyFive.swapM_isometry_iff {Θ : Type} [Inhabited Θ] {m : ℝ} (hm : 0 < m) :
  (∀ (p q : ObeliskV3.Pt ℝ Θ),
      ObeliskV3M.FortyFive.sqDist (ObeliskV3M.FortyFive.swapM m p) (ObeliskV3M.FortyFive.swapM m q) =
        ObeliskV3M.FortyFive.sqDist p q) ↔
    m = 1
-/
#guard_msgs in
#check ObeliskV3M.FortyFive.swapM_isometry_iff

/--
info: def ObeliskV3M.FortyFive.reflectM : {Θ : Type} → ℝ → ObeliskV3.Pt ℝ Θ → ObeliskV3.Pt ℝ Θ :=
fun {Θ : Type} (m : ℝ) (p : ObeliskV3.Pt ℝ Θ) =>
  { r := p.r - 2 * ObeliskV3M.FortyFive.departureM m p / (1 + m ^ 2), θ := p.θ,
    h := p.h - 2 * m * ObeliskV3M.FortyFive.departureM m p / (1 + m ^ 2) }
-/
#guard_msgs in
#print ObeliskV3M.FortyFive.reflectM

/--
info: 'ObeliskV3M.FortyFive.reflectM_isometry' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3M.FortyFive.reflectM_isometry

/--
info: ObeliskV3M.FortyFive.reflectM_isometry {Θ : Type} (m : ℝ) (p q : ObeliskV3.Pt ℝ Θ) :
  ObeliskV3M.FortyFive.sqDist (ObeliskV3M.FortyFive.reflectM m p) (ObeliskV3M.FortyFive.reflectM m q) =
    ObeliskV3M.FortyFive.sqDist p q
-/
#guard_msgs in
#check ObeliskV3M.FortyFive.reflectM_isometry

/--
info: 'ObeliskV3M.FortyFive.reflectM_fixes_surface' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3M.FortyFive.reflectM_fixes_surface

/--
info: ObeliskV3M.FortyFive.reflectM_fixes_surface {Θ : Type} (m : ℝ) {p : ObeliskV3.Pt ℝ Θ} (hs : p.r = m * (1 - p.h)) :
  ObeliskV3M.FortyFive.reflectM m p = p
-/
#guard_msgs in
#check ObeliskV3M.FortyFive.reflectM_fixes_surface

/--
info: 'ObeliskV3M.FortyFive.reflectM_reflectM' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3M.FortyFive.reflectM_reflectM

/--
info: ObeliskV3M.FortyFive.reflectM_reflectM {Θ : Type} (m : ℝ) (p : ObeliskV3.Pt ℝ Θ) :
  ObeliskV3M.FortyFive.reflectM m (ObeliskV3M.FortyFive.reflectM m p) = p
-/
#guard_msgs in
#check ObeliskV3M.FortyFive.reflectM_reflectM

/--
info: 'ObeliskV3M.FortyFive.reflectM_one' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3M.FortyFive.reflectM_one

/--
info: ObeliskV3M.FortyFive.reflectM_one {Θ : Type} (p : ObeliskV3.Pt ℝ Θ) :
  ObeliskV3M.FortyFive.reflectM 1 p = ObeliskV3.swap p
-/
#guard_msgs in
#check ObeliskV3M.FortyFive.reflectM_one

/--
info: 'ObeliskV3M.FortyFive.swapM_eq_reflectM_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3M.FortyFive.swapM_eq_reflectM_iff

/--
info: ObeliskV3M.FortyFive.swapM_eq_reflectM_iff {Θ : Type} [Inhabited Θ] {m : ℝ} (hm : 0 < m) :
  (∀ (p : ObeliskV3.Pt ℝ Θ), ObeliskV3M.FortyFive.swapM m p = ObeliskV3M.FortyFive.reflectM m p) ↔ m = 1
-/
#guard_msgs in
#check ObeliskV3M.FortyFive.swapM_eq_reflectM_iff

/--
info: def ObeliskV3M.FortyFive.InClosedOutM : {Θ : Type} → ℝ → ObeliskV3.Pt ℝ Θ → Prop :=
fun {Θ : Type} (m : ℝ) (p : ObeliskV3.Pt ℝ Θ) => 0 ≤ p.h ∧ p.h ≤ 1 ∧ m * (1 - p.h) ≤ p.r ∧ p.r ≤ m
-/
#guard_msgs in
#print ObeliskV3M.FortyFive.InClosedOutM

/--
info: 'ObeliskV3M.FortyFive.reflect_closed_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3M.FortyFive.reflect_closed_iff

/--
info: ObeliskV3M.FortyFive.reflect_closed_iff {Θ : Type} [Inhabited Θ] {m : ℝ} (hm : 0 < m) :
  (∀ (p : ObeliskV3.Pt ℝ Θ),
      ObeliskV3M.FortyFive.InClosedOutM m p → ObeliskV3M.FortyFive.InConeM m (ObeliskV3M.FortyFive.reflectM m p)) ↔
    m = 1
-/
#guard_msgs in
#check ObeliskV3M.FortyFive.reflect_closed_iff

/--
info: def ObeliskV3M.FortyFive.Kslice : ℝ → Set (ℝ × ℝ) :=
fun (k : ℝ) => {q : ℝ × ℝ | 0 ≤ q.2 ∧ |q.1| ≤ k * q.2}
-/
#guard_msgs in
#print ObeliskV3M.FortyFive.Kslice

/--
info: def ObeliskV3M.FortyFive.dualSlice : ℝ → Set (ℝ × ℝ) → Set (ℝ × ℝ) :=
fun (c : ℝ) (S : Set (ℝ × ℝ)) => {q : ℝ × ℝ | ∀ p ∈ S, 0 ≤ p.1 * q.1 + c * p.2 * q.2}
-/
#guard_msgs in
#print ObeliskV3M.FortyFive.dualSlice

/--
info: 'ObeliskV3M.FortyFive.inConeM_iff_slice' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3M.FortyFive.inConeM_iff_slice

/--
info: ObeliskV3M.FortyFive.inConeM_iff_slice {Θ : Type} (m : ℝ) (p : ObeliskV3.Pt ℝ Θ) (hr : 0 ≤ p.r) :
  ObeliskV3M.FortyFive.InConeM m p ↔ 0 ≤ p.h ∧ (p.r, ObeliskV3.D p.h) ∈ ObeliskV3M.FortyFive.Kslice m
-/
#guard_msgs in
#check ObeliskV3M.FortyFive.inConeM_iff_slice

/--
info: 'ObeliskV3M.FortyFive.dualSlice_K' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3M.FortyFive.dualSlice_K

/--
info: ObeliskV3M.FortyFive.dualSlice_K {k c : ℝ} (hk : 0 < k) (hc : 0 < c) :
  ObeliskV3M.FortyFive.dualSlice c (ObeliskV3M.FortyFive.Kslice k) = ObeliskV3M.FortyFive.Kslice (c / k)
-/
#guard_msgs in
#check ObeliskV3M.FortyFive.dualSlice_K

/--
info: 'ObeliskV3M.FortyFive.Kslice_inj' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3M.FortyFive.Kslice_inj

/--
info: ObeliskV3M.FortyFive.Kslice_inj {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
  (h : ObeliskV3M.FortyFive.Kslice a = ObeliskV3M.FortyFive.Kslice b) : a = b
-/
#guard_msgs in
#check ObeliskV3M.FortyFive.Kslice_inj

/--
info: 'ObeliskV3M.FortyFive.selfDual_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3M.FortyFive.selfDual_iff

/--
info: ObeliskV3M.FortyFive.selfDual_iff {k c : ℝ} (hk : 0 < k) (hc : 0 < c) :
  ObeliskV3M.FortyFive.dualSlice c (ObeliskV3M.FortyFive.Kslice k) = ObeliskV3M.FortyFive.Kslice k ↔ k ^ 2 = c
-/
#guard_msgs in
#check ObeliskV3M.FortyFive.selfDual_iff

/--
info: 'ObeliskV3M.FortyFive.metric_arms_equal_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3M.FortyFive.metric_arms_equal_iff

/--
info: ObeliskV3M.FortyFive.metric_arms_equal_iff {k c r D : ℝ} (hk : 0 < k) (hout : k * D < r) :
  √c * (r / k - D) = r - k * D ↔ k = √c
-/
#guard_msgs in
#check ObeliskV3M.FortyFive.metric_arms_equal_iff

/--
info: 'ObeliskV3M.FortyFive.metric_arms_all_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3M.FortyFive.metric_arms_all_iff

/--
info: ObeliskV3M.FortyFive.metric_arms_all_iff {k c : ℝ} (hk : 0 < k) :
  (∀ (r D : ℝ), 0 ≤ D → k * D < r → √c * (r / k - D) = r - k * D) ↔ k = √c
-/
#guard_msgs in
#check ObeliskV3M.FortyFive.metric_arms_all_iff

/--
info: def ObeliskV3M.FortyFive.mirror : ℝ → ℝ × ℝ → ℝ × ℝ :=
fun (k : ℝ) (q : ℝ × ℝ) => (k * q.2, q.1 / k)
-/
#guard_msgs in
#print ObeliskV3M.FortyFive.mirror

/--
info: 'ObeliskV3M.FortyFive.swapM_slice' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3M.FortyFive.swapM_slice

/--
info: ObeliskV3M.FortyFive.swapM_slice {Θ : Type} (m : ℝ) (p : ObeliskV3.Pt ℝ Θ) :
  ((ObeliskV3M.FortyFive.swapM m p).r, ObeliskV3.D (ObeliskV3M.FortyFive.swapM m p).h) =
    ObeliskV3M.FortyFive.mirror m (p.r, ObeliskV3.D p.h)
-/
#guard_msgs in
#check ObeliskV3M.FortyFive.swapM_slice

/--
info: def ObeliskV3M.FortyFive.Q : ℝ → ℝ × ℝ → ℝ :=
fun (c : ℝ) (q : ℝ × ℝ) => q.1 ^ 2 + c * q.2 ^ 2
-/
#guard_msgs in
#print ObeliskV3M.FortyFive.Q

/--
info: 'ObeliskV3M.FortyFive.sq_eq_iff_eq_sqrt' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3M.FortyFive.sq_eq_iff_eq_sqrt

/--
info: ObeliskV3M.FortyFive.sq_eq_iff_eq_sqrt {k c : ℝ} (hk : 0 < k) (hc : 0 ≤ c) : k ^ 2 = c ↔ k = √c
-/
#guard_msgs in
#check ObeliskV3M.FortyFive.sq_eq_iff_eq_sqrt

/--
info: 'ObeliskV3M.FortyFive.mirror_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3M.FortyFive.mirror_iff

/--
info: ObeliskV3M.FortyFive.mirror_iff {k c : ℝ} (hk : 0 < k) (hc : 0 < c) :
  (∀ (q : ℝ × ℝ), ObeliskV3M.FortyFive.Q c (ObeliskV3M.FortyFive.mirror k q) = ObeliskV3M.FortyFive.Q c q) ↔ k = √c
-/
#guard_msgs in
#check ObeliskV3M.FortyFive.mirror_iff

/--
info: 'ObeliskV3M.FortyFive.three_conditions' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3M.FortyFive.three_conditions

/--
info: ObeliskV3M.FortyFive.three_conditions {k c : ℝ} (hk : 0 < k) (hc : 0 < c) :
  [ObeliskV3M.FortyFive.dualSlice c (ObeliskV3M.FortyFive.Kslice k) = ObeliskV3M.FortyFive.Kslice k,
      ∀ (r D : ℝ), 0 ≤ D → k * D < r → √c * (r / k - D) = r - k * D,
      ∀ (q : ℝ × ℝ), ObeliskV3M.FortyFive.Q c (ObeliskV3M.FortyFive.mirror k q) = ObeliskV3M.FortyFive.Q c q,
      k ^ 2 = c].TFAE
-/
#guard_msgs in
#check ObeliskV3M.FortyFive.three_conditions

/--
info: 'ObeliskV3M.FortyFive.three_conditions_one' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3M.FortyFive.three_conditions_one

/--
info: ObeliskV3M.FortyFive.three_conditions_one {k : ℝ} (hk : 0 < k) :
  (ObeliskV3M.FortyFive.dualSlice 1 (ObeliskV3M.FortyFive.Kslice k) = ObeliskV3M.FortyFive.Kslice k ↔ k = 1) ∧
    ((∀ (r D : ℝ), 0 ≤ D → k * D < r → √1 * (r / k - D) = r - k * D) ↔ k = 1) ∧
      ((∀ (q : ℝ × ℝ), ObeliskV3M.FortyFive.Q 1 (ObeliskV3M.FortyFive.mirror k q) = ObeliskV3M.FortyFive.Q 1 q) ↔ k = 1)
-/
#guard_msgs in
#check ObeliskV3M.FortyFive.three_conditions_one

/--
info: 'ObeliskV3M.FortyFive.arctan_eq_quarter_pi_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3M.FortyFive.arctan_eq_quarter_pi_iff

/--
info: ObeliskV3M.FortyFive.arctan_eq_quarter_pi_iff (m : ℝ) : Real.arctan m = Real.pi / 4 ↔ m = 1
-/
#guard_msgs in
#check ObeliskV3M.FortyFive.arctan_eq_quarter_pi_iff

/-! ## `ObeliskV6/Analysis/V3/FourChannels.lean` -/

/--
info: def ObeliskV3M.FourChannels.chan.{u_1} : {V : Type u_1} →
  [inst : AddCommGroup V] → [inst_1 : Module ℝ V] → (V →ₗ[ℝ] V) → (V →ₗ[ℝ] V) → ℝ → ℝ → V →ₗ[ℝ] V :=
fun {V : Type u_1} [AddCommGroup V] [Module ℝ V] (S R : V →ₗ[ℝ] V) (ε η : ℝ) =>
  (1 / 4) • (LinearMap.id + ε • S + η • R + (ε * η) • S ∘ₗ R)
-/
#guard_msgs in
#print ObeliskV3M.FourChannels.chan

/--
info: 'ObeliskV3M.FourChannels.chan_apply' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3M.FourChannels.chan_apply

/--
info: ObeliskV3M.FourChannels.chan_apply.{u_1} {V : Type u_1} [AddCommGroup V] [Module ℝ V] (S R : V →ₗ[ℝ] V) (ε η : ℝ)
  (f : V) :
  (ObeliskV3M.FourChannels.chan S R ε η : V → V) f =
    (1 / 4) • (f + ε • (S : V → V) f + η • (R : V → V) f + (ε * η) • (S : V → V) ((R : V → V) f))
-/
#guard_msgs in
#check ObeliskV3M.FourChannels.chan_apply

/--
info: 'ObeliskV3M.FourChannels.chan_sum' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3M.FourChannels.chan_sum

/--
info: ObeliskV3M.FourChannels.chan_sum.{u_1} {V : Type u_1} [AddCommGroup V] [Module ℝ V] (S R : V →ₗ[ℝ] V) (f : V) :
  (ObeliskV3M.FourChannels.chan S R 1 1 : V → V) f + (ObeliskV3M.FourChannels.chan S R 1 (-1) : V → V) f +
        (ObeliskV3M.FourChannels.chan S R (-1) 1 : V → V) f +
      (ObeliskV3M.FourChannels.chan S R (-1) (-1) : V → V) f =
    f
-/
#guard_msgs in
#check ObeliskV3M.FourChannels.chan_sum

/--
info: 'ObeliskV3M.FourChannels.chan_first' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3M.FourChannels.chan_first

/--
info: ObeliskV3M.FourChannels.chan_first.{u_1} {V : Type u_1} [AddCommGroup V] [Module ℝ V] (S R : V →ₗ[ℝ] V)
  (hS : ∀ (x : V), (S : V → V) ((S : V → V) x) = x) (ε η : ℝ) (hε : ε * ε = 1) (f : V) :
  (S : V → V) ((ObeliskV3M.FourChannels.chan S R ε η : V → V) f) = ε • (ObeliskV3M.FourChannels.chan S R ε η : V → V) f
-/
#guard_msgs in
#check ObeliskV3M.FourChannels.chan_first

/--
info: 'ObeliskV3M.FourChannels.chan_second' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3M.FourChannels.chan_second

/--
info: ObeliskV3M.FourChannels.chan_second.{u_1} {V : Type u_1} [AddCommGroup V] [Module ℝ V] (S R : V →ₗ[ℝ] V)
  (hR : ∀ (x : V), (R : V → V) ((R : V → V) x) = x)
  (hSR : ∀ (x : V), (S : V → V) ((R : V → V) x) = (R : V → V) ((S : V → V) x)) (ε η : ℝ) (hη : η * η = 1) (f : V) :
  (R : V → V) ((ObeliskV3M.FourChannels.chan S R ε η : V → V) f) = η • (ObeliskV3M.FourChannels.chan S R ε η : V → V) f
-/
#guard_msgs in
#check ObeliskV3M.FourChannels.chan_second

/--
info: 'ObeliskV3M.FourChannels.chan_of_eigen' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3M.FourChannels.chan_of_eigen

/--
info: ObeliskV3M.FourChannels.chan_of_eigen.{u_1} {V : Type u_1} [AddCommGroup V] [Module ℝ V] (S R : V →ₗ[ℝ] V)
  (ε η ε' η' : ℝ) (f : V) (hSf : (S : V → V) f = ε' • f) (hRf : (R : V → V) f = η' • f) :
  (ObeliskV3M.FourChannels.chan S R ε η : V → V) f = ((1 + ε * ε') * (1 + η * η') / 4) • f
-/
#guard_msgs in
#check ObeliskV3M.FourChannels.chan_of_eigen

/--
info: 'ObeliskV3M.FourChannels.chan_self' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3M.FourChannels.chan_self

/--
info: ObeliskV3M.FourChannels.chan_self.{u_1} {V : Type u_1} [AddCommGroup V] [Module ℝ V] (S R : V →ₗ[ℝ] V) (ε η : ℝ)
  (hε : ε * ε = 1) (hη : η * η = 1) (f : V) (hSf : (S : V → V) f = ε • f) (hRf : (R : V → V) f = η • f) :
  (ObeliskV3M.FourChannels.chan S R ε η : V → V) f = f
-/
#guard_msgs in
#check ObeliskV3M.FourChannels.chan_self

/--
info: 'ObeliskV3M.FourChannels.chan_other' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3M.FourChannels.chan_other

/--
info: ObeliskV3M.FourChannels.chan_other.{u_1} {V : Type u_1} [AddCommGroup V] [Module ℝ V] (S R : V →ₗ[ℝ] V) (ε η ε' η' : ℝ)
  (f : V) (hSf : (S : V → V) f = ε' • f) (hRf : (R : V → V) f = η' • f) (h : ε * ε' = -1 ∨ η * η' = -1) :
  (ObeliskV3M.FourChannels.chan S R ε η : V → V) f = 0
-/
#guard_msgs in
#check ObeliskV3M.FourChannels.chan_other

/--
info: 'ObeliskV3M.FourChannels.chan_chan' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3M.FourChannels.chan_chan

/--
info: ObeliskV3M.FourChannels.chan_chan.{u_1} {V : Type u_1} [AddCommGroup V] [Module ℝ V] (S R : V →ₗ[ℝ] V)
  (hS : ∀ (x : V), (S : V → V) ((S : V → V) x) = x) (hR : ∀ (x : V), (R : V → V) ((R : V → V) x) = x)
  (hSR : ∀ (x : V), (S : V → V) ((R : V → V) x) = (R : V → V) ((S : V → V) x)) (ε η : ℝ) (hε : ε * ε = 1)
  (hη : η * η = 1) (f : V) :
  (ObeliskV3M.FourChannels.chan S R ε η : V → V) ((ObeliskV3M.FourChannels.chan S R ε η : V → V) f) =
    (ObeliskV3M.FourChannels.chan S R ε η : V → V) f
-/
#guard_msgs in
#check ObeliskV3M.FourChannels.chan_chan

/--
info: 'ObeliskV3M.FourChannels.chan_chan_other' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3M.FourChannels.chan_chan_other

/--
info: ObeliskV3M.FourChannels.chan_chan_other.{u_1} {V : Type u_1} [AddCommGroup V] [Module ℝ V] (S R : V →ₗ[ℝ] V)
  (hS : ∀ (x : V), (S : V → V) ((S : V → V) x) = x) (hR : ∀ (x : V), (R : V → V) ((R : V → V) x) = x)
  (hSR : ∀ (x : V), (S : V → V) ((R : V → V) x) = (R : V → V) ((S : V → V) x)) (ε η ε' η' : ℝ) (hε' : ε' * ε' = 1)
  (hη' : η' * η' = 1) (h : ε * ε' = -1 ∨ η * η' = -1) (f : V) :
  (ObeliskV3M.FourChannels.chan S R ε η : V → V) ((ObeliskV3M.FourChannels.chan S R ε' η' : V → V) f) = 0
-/
#guard_msgs in
#check ObeliskV3M.FourChannels.chan_chan_other

/--
info: 'ObeliskV3M.FourChannels.chan_unique' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3M.FourChannels.chan_unique

/--
info: ObeliskV3M.FourChannels.chan_unique.{u_1} {V : Type u_1} [AddCommGroup V] [Module ℝ V] (S R : V →ₗ[ℝ] V) (a b c d : V)
  (haS : (S : V → V) a = a) (haR : (R : V → V) a = a) (hbS : (S : V → V) b = b) (hbR : (R : V → V) b = -b)
  (hcS : (S : V → V) c = -c) (hcR : (R : V → V) c = c) (hdS : (S : V → V) d = -d) (hdR : (R : V → V) d = -d) :
  (ObeliskV3M.FourChannels.chan S R 1 1 : V → V) (a + b + c + d) = a ∧
    (ObeliskV3M.FourChannels.chan S R 1 (-1) : V → V) (a + b + c + d) = b ∧
      (ObeliskV3M.FourChannels.chan S R (-1) 1 : V → V) (a + b + c + d) = c ∧
        (ObeliskV3M.FourChannels.chan S R (-1) (-1) : V → V) (a + b + c + d) = d
-/
#guard_msgs in
#check ObeliskV3M.FourChannels.chan_unique

/--
info: 'ObeliskV3M.FourChannels.chan_commute' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3M.FourChannels.chan_commute

/--
info: ObeliskV3M.FourChannels.chan_commute.{u_1} {V : Type u_1} [AddCommGroup V] [Module ℝ V] (S R T : V →ₗ[ℝ] V)
  (hTS : ∀ (x : V), (T : V → V) ((S : V → V) x) = (S : V → V) ((T : V → V) x))
  (hTR : ∀ (x : V), (T : V → V) ((R : V → V) x) = (R : V → V) ((T : V → V) x)) (ε η : ℝ) (f : V) :
  (T : V → V) ((ObeliskV3M.FourChannels.chan S R ε η : V → V) f) =
    (ObeliskV3M.FourChannels.chan S R ε η : V → V) ((T : V → V) f)
-/
#guard_msgs in
#check ObeliskV3M.FourChannels.chan_commute

/--
info: 'ObeliskV3M.FourChannels.chan_iterate' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3M.FourChannels.chan_iterate

/--
info: ObeliskV3M.FourChannels.chan_iterate.{u_1} {V : Type u_1} [AddCommGroup V] [Module ℝ V] (S R T : V →ₗ[ℝ] V)
  (hTS : ∀ (x : V), (T : V → V) ((S : V → V) x) = (S : V → V) ((T : V → V) x))
  (hTR : ∀ (x : V), (T : V → V) ((R : V → V) x) = (R : V → V) ((T : V → V) x)) (ε η : ℝ) (n : ℕ) (f : V) :
  (⇑T : V → V)^[n] ((ObeliskV3M.FourChannels.chan S R ε η : V → V) f) =
    (ObeliskV3M.FourChannels.chan S R ε η : V → V) ((⇑T : V → V)^[n] f)
-/
#guard_msgs in
#check ObeliskV3M.FourChannels.chan_iterate

/--
info: 'ObeliskV3M.FourChannels.kept_stays' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3M.FourChannels.kept_stays

/--
info: ObeliskV3M.FourChannels.kept_stays.{u_2} {X : Type u_2} (g Φ : X → X) (h : ∀ (x : X), Φ (g x) = g (Φ x)) (x : X)
  (hx : g x = x) (T : ℕ) : g (Φ^[T] x) = Φ^[T] x
-/
#guard_msgs in
#check ObeliskV3M.FourChannels.kept_stays

/--
info: 'ObeliskV3M.FourChannels.channel_signs' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3M.FourChannels.channel_signs

/--
info: ObeliskV3M.FourChannels.channel_signs.{u_1} {V : Type u_1} [AddCommGroup V] [Module ℝ V] (F : V → ℝ) (S R : V →ₗ[ℝ] V)
  (hFS : ∀ (x : V), F ((S : V → V) x) = F x) (hFR : ∀ (x : V), F ((R : V → V) x) = F x) (x₀ a b c : V)
  (hxS : (S : V → V) x₀ = x₀) (hxR : (R : V → V) x₀ = x₀) (haS : (S : V → V) a = a) (haR : (R : V → V) a = -a)
  (hbS : (S : V → V) b = -b) (hbR : (R : V → V) b = b) (hcS : (S : V → V) c = -c) (hcR : (R : V → V) c = -c)
  (s t u : ℝ) :
  F (x₀ + s • a + t • b + u • c) = F (x₀ + s • a + -t • b + -u • c) ∧
    F (x₀ + s • a + t • b + u • c) = F (x₀ + -s • a + t • b + -u • c) ∧
      F (x₀ + s • a + t • b + u • c) = F (x₀ + -s • a + -t • b + u • c)
-/
#guard_msgs in
#check ObeliskV3M.FourChannels.channel_signs

/--
info: 'ObeliskV3M.FourChannels.pair_orders' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3M.FourChannels.pair_orders

/--
info: ObeliskV3M.FourChannels.pair_orders.{u_1} {V : Type u_1} [AddCommGroup V] [Module ℝ V] (F : V → ℝ) (σ₁ σ₂ : V →ₗ[ℝ] V)
  (hF₁ : ∀ (x : V), F ((σ₁ : V → V) x) = F x) (hF₂ : ∀ (x : V), F ((σ₂ : V → V) x) = F x) (x₀ a b : V)
  (hx₁ : (σ₁ : V → V) x₀ = x₀) (hx₂ : (σ₂ : V → V) x₀ = x₀) (ha₁ : (σ₁ : V → V) a = a) (hb₁ : (σ₁ : V → V) b = -b)
  (ha₂ : (σ₂ : V → V) a = -a) (hb₂ : (σ₂ : V → V) b = b) (j k : ℕ) (h : Odd j ∨ Odd k) :
  iteratedDeriv j (fun (s : ℝ) => iteratedDeriv k (fun (t : ℝ) => F (x₀ + s • a + t • b)) 0) 0 = 0
-/
#guard_msgs in
#check ObeliskV3M.FourChannels.pair_orders

/--
info: 'ObeliskV3M.FourChannels.counts_rule' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3M.FourChannels.counts_rule

/--
info: ObeliskV3M.FourChannels.counts_rule (a b c : ℕ) : Even (b + c) ∧ Even (a + c) ↔ a % 2 = b % 2 ∧ b % 2 = c % 2
-/
#guard_msgs in
#check ObeliskV3M.FourChannels.counts_rule

/--
info: 'ObeliskV3M.FourChannels.four_selection' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3M.FourChannels.four_selection

/--
info: ObeliskV3M.FourChannels.four_selection.{u_1} {E : Type u_1} [NormedAddCommGroup E] [NormedSpace ℝ E] (F : E → ℝ)
  (S R : E →L[ℝ] E) (hFS : ∀ (x : E), F ((S : E → E) x) = F x) (hFR : ∀ (x : E), F ((R : E → E) x) = F x) (x₀ : E)
  (hxS : (S : E → E) x₀ = x₀) (hxR : (R : E → E) x₀ = x₀) (k : ℕ) (hc : ContDiff ℝ (↑k : WithTop ℕ∞) F) (v : Fin k → E)
  (cs cr : Fin k → ℝ) (hvS : ∀ (i : Fin k), (S : E → E) (v i) = cs i • v i)
  (hvR : ∀ (i : Fin k), (R : E → E) (v i) = cr i • v i) (h : ∏ i : Fin k, cs i ≠ 1 ∨ ∏ i : Fin k, cr i ≠ 1) :
  (iteratedFDeriv ℝ k F x₀ : (Fin k → E) → ℝ) v = 0
-/
#guard_msgs in
#check ObeliskV3M.FourChannels.four_selection

/--
info: 'ObeliskV3M.FourChannels.futureGap_four_selection' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3M.FourChannels.futureGap_four_selection

/--
info: ObeliskV3M.FourChannels.futureGap_four_selection.{u_1} {E : Type u_1} [NormedAddCommGroup E] [NormedSpace ℝ E]
  (S R : E →L[ℝ] E) (Φ : E → E) (G : E → ℝ) (hΦS : ∀ (x : E), Φ ((S : E → E) x) = (S : E → E) (Φ x))
  (hΦR : ∀ (x : E), Φ ((R : E → E) x) = (R : E → E) (Φ x)) (hGS : ∀ (x : E), G ((S : E → E) x) = G x)
  (hGR : ∀ (x : E), G ((R : E → E) x) = G x) (T k : ℕ) (hΦc : ContDiff ℝ (↑k : WithTop ℕ∞) Φ)
  (hGc : ContDiff ℝ (↑k : WithTop ℕ∞) G) (x₀ : E) (hxS : (S : E → E) x₀ = x₀) (hxR : (R : E → E) x₀ = x₀)
  (v : Fin k → E) (cs cr : Fin k → ℝ) (hvS : ∀ (i : Fin k), (S : E → E) (v i) = cs i • v i)
  (hvR : ∀ (i : Fin k), (R : E → E) (v i) = cr i • v i) (h : ∏ i : Fin k, cs i ≠ 1 ∨ ∏ i : Fin k, cr i ≠ 1) :
  (iteratedFDeriv ℝ k (ObeliskV3M.GapSelection.futureGap Φ G T) x₀ : (Fin k → E) → ℝ) v = 0
-/
#guard_msgs in
#check ObeliskV3M.FourChannels.futureGap_four_selection

/--
info: def ObeliskV3M.FourChannels.S3 : ℝ × ℝ × ℝ →ₗ[ℝ] ℝ × ℝ × ℝ :=
{ toFun := fun (x : ℝ × ℝ × ℝ) => (x.1, -x.2.1, -x.2.2), map_add' := ObeliskV3M.FourChannels.S3._proof_1,
  map_smul' := ObeliskV3M.FourChannels.S3._proof_2 }
-/
#guard_msgs in
#print ObeliskV3M.FourChannels.S3

/--
info: def ObeliskV3M.FourChannels.R3 : ℝ × ℝ × ℝ →ₗ[ℝ] ℝ × ℝ × ℝ :=
{ toFun := fun (x : ℝ × ℝ × ℝ) => (-x.1, x.2.1, -x.2.2), map_add' := ObeliskV3M.FourChannels.R3._proof_1,
  map_smul' := ObeliskV3M.FourChannels.R3._proof_2 }
-/
#guard_msgs in
#print ObeliskV3M.FourChannels.R3

/--
info: 'ObeliskV3M.FourChannels.S3_S3' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3M.FourChannels.S3_S3

/--
info: ObeliskV3M.FourChannels.S3_S3 (x : ℝ × ℝ × ℝ) :
  (ObeliskV3M.FourChannels.S3 : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ) ((ObeliskV3M.FourChannels.S3 : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ) x) = x
-/
#guard_msgs in
#check ObeliskV3M.FourChannels.S3_S3

/--
info: 'ObeliskV3M.FourChannels.R3_R3' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3M.FourChannels.R3_R3

/--
info: ObeliskV3M.FourChannels.R3_R3 (x : ℝ × ℝ × ℝ) :
  (ObeliskV3M.FourChannels.R3 : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ) ((ObeliskV3M.FourChannels.R3 : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ) x) = x
-/
#guard_msgs in
#check ObeliskV3M.FourChannels.R3_R3

/--
info: 'ObeliskV3M.FourChannels.S3_R3' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3M.FourChannels.S3_R3

/--
info: ObeliskV3M.FourChannels.S3_R3 (x : ℝ × ℝ × ℝ) :
  (ObeliskV3M.FourChannels.S3 : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ) ((ObeliskV3M.FourChannels.R3 : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ) x) =
    (ObeliskV3M.FourChannels.R3 : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ) ((ObeliskV3M.FourChannels.S3 : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ) x)
-/
#guard_msgs in
#check ObeliskV3M.FourChannels.S3_R3

/--
info: 'ObeliskV3M.FourChannels.triple_shows' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3M.FourChannels.triple_shows

/--
info: ObeliskV3M.FourChannels.triple_shows :
  (∀ (x : ℝ × ℝ × ℝ),
      (fun (y : ℝ × ℝ × ℝ) => y.1 * y.2.1 * y.2.2) ((ObeliskV3M.FourChannels.S3 : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ) x) =
        x.1 * x.2.1 * x.2.2) ∧
    (∀ (x : ℝ × ℝ × ℝ),
        (fun (y : ℝ × ℝ × ℝ) => y.1 * y.2.1 * y.2.2) ((ObeliskV3M.FourChannels.R3 : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ) x) =
          x.1 * x.2.1 * x.2.2) ∧
      ∀ (s t u : ℝ),
        (fun (y : ℝ × ℝ × ℝ) => y.1 * y.2.1 * y.2.2) (s • (1, 0, 0) + t • (0, 1, 0) + u • (0, 0, 1)) = s * t * u
-/
#guard_msgs in
#check ObeliskV3M.FourChannels.triple_shows

/--
info: 'ObeliskV3M.FourChannels.two_make_third' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3M.FourChannels.two_make_third

/--
info: ObeliskV3M.FourChannels.two_make_third :
  (∀ (x : ℝ × ℝ × ℝ),
      (fun (y : ℝ × ℝ × ℝ) => (y.1, y.2.1, y.2.2 + y.1 * y.2.1))
          ((ObeliskV3M.FourChannels.S3 : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ) x) =
        (ObeliskV3M.FourChannels.S3 : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ)
          ((fun (y : ℝ × ℝ × ℝ) => (y.1, y.2.1, y.2.2 + y.1 * y.2.1)) x)) ∧
    (∀ (x : ℝ × ℝ × ℝ),
        (fun (y : ℝ × ℝ × ℝ) => (y.1, y.2.1, y.2.2 + y.1 * y.2.1))
            ((ObeliskV3M.FourChannels.R3 : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ) x) =
          (ObeliskV3M.FourChannels.R3 : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ)
            ((fun (y : ℝ × ℝ × ℝ) => (y.1, y.2.1, y.2.2 + y.1 * y.2.1)) x)) ∧
      (fun (y : ℝ × ℝ × ℝ) => (y.1, y.2.1, y.2.2 + y.1 * y.2.1)) (1, 1, 0) = (1, 1, 1)
-/
#guard_msgs in
#check ObeliskV3M.FourChannels.two_make_third

/--
info: 'ObeliskV3M.FourChannels.first_broken_shows' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3M.FourChannels.first_broken_shows

/--
info: ObeliskV3M.FourChannels.first_broken_shows :
  (∀ (x : ℝ × ℝ × ℝ), ((ObeliskV3M.FourChannels.R3 : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ) x).2.1 = x.2.1) ∧
    ∀ (t : ℝ), (t • (0, 1, 0)).2.1 = t
-/
#guard_msgs in
#check ObeliskV3M.FourChannels.first_broken_shows

/--
info: 'ObeliskV3M.FourChannels.second_broken_shows' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3M.FourChannels.second_broken_shows

/--
info: ObeliskV3M.FourChannels.second_broken_shows :
  (∀ (x : ℝ × ℝ × ℝ), ((ObeliskV3M.FourChannels.S3 : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ) x).1 = x.1) ∧
    ∀ (s : ℝ), (s • (1, 0, 0)).1 = s
-/
#guard_msgs in
#check ObeliskV3M.FourChannels.second_broken_shows

/--
info: 'ObeliskV3M.FourChannels.joint_only' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3M.FourChannels.joint_only

/--
info: ObeliskV3M.FourChannels.joint_only :
  (∀ (x : ℝ × ℝ × ℝ), ((ObeliskV3M.FourChannels.S3 : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ) x).2.2 = -x.2.2) ∧
    (∀ (x : ℝ × ℝ × ℝ), ((ObeliskV3M.FourChannels.R3 : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ) x).2.2 = -x.2.2) ∧
      (∀ (x : ℝ × ℝ × ℝ),
          ((ObeliskV3M.FourChannels.S3 : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ)
                  ((ObeliskV3M.FourChannels.R3 : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ) x)).2.2 =
            x.2.2) ∧
        ∀ (u : ℝ), (u • (0, 0, 1)).2.2 = u
-/
#guard_msgs in
#check ObeliskV3M.FourChannels.joint_only

/--
info: 'ObeliskV3M.FourChannels.one_channel_square' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3M.FourChannels.one_channel_square

/--
info: ObeliskV3M.FourChannels.one_channel_square (t : ℝ) :
  have F := fun (y : ℝ × ℝ × ℝ) => y.2.1 ^ 2;
  F ((ObeliskV3M.FourChannels.S3 : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ) (0, t, 0)) = F (0, t, 0) ∧
    F ((ObeliskV3M.FourChannels.R3 : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ) (0, t, 0)) = F (0, t, 0) ∧ F (0, 1, 0) = 1
-/
#guard_msgs in
#check ObeliskV3M.FourChannels.one_channel_square

/--
info: 'ObeliskV3M.FourChannels.ortho_eigenspaces' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3M.FourChannels.ortho_eigenspaces

/--
info: ObeliskV3M.FourChannels.ortho_eigenspaces.{u_1} {V : Type u_1} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  (S : V →ₗ[ℝ] V) (hS : ∀ (x y : V), inner ℝ ((S : V → V) x) y = inner ℝ x ((S : V → V) y)) {v w : V}
  (hv : (S : V → V) v = v) (hw : (S : V → V) w = -w) : inner ℝ v w = 0
-/
#guard_msgs in
#check ObeliskV3M.FourChannels.ortho_eigenspaces

/--
info: 'ObeliskV3M.FourChannels.chan_orthogonal' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3M.FourChannels.chan_orthogonal

/--
info: ObeliskV3M.FourChannels.chan_orthogonal.{u_1} {V : Type u_1} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  (S R : V →ₗ[ℝ] V) (hS2 : ∀ (x : V), (S : V → V) ((S : V → V) x) = x)
  (hR2 : ∀ (x : V), (R : V → V) ((R : V → V) x) = x)
  (hSR : ∀ (x : V), (S : V → V) ((R : V → V) x) = (R : V → V) ((S : V → V) x))
  (hSad : ∀ (x y : V), inner ℝ ((S : V → V) x) y = inner ℝ x ((S : V → V) y))
  (hRad : ∀ (x y : V), inner ℝ ((R : V → V) x) y = inner ℝ x ((R : V → V) y)) (ε η ε' η' : ℝ) (hε : ε * ε = 1)
  (hη : η * η = 1) (hε' : ε' * ε' = 1) (hη' : η' * η' = 1) (hdiff : ε ≠ ε' ∨ η ≠ η') (f g : V) :
  inner ℝ ((ObeliskV3M.FourChannels.chan S R ε η : V → V) f) ((ObeliskV3M.FourChannels.chan S R ε' η' : V → V) g) = 0
-/
#guard_msgs in
#check ObeliskV3M.FourChannels.chan_orthogonal

/--
info: def ObeliskV3M.FourChannels.stretch : ObeliskV3M.ConeMirror.Point → ℝ :=
fun (p : ObeliskV3M.ConeMirror.Point) => (1 - p.2) / ‖p.1‖
-/
#guard_msgs in
#print ObeliskV3M.FourChannels.stretch

/--
info: 'ObeliskV3M.FourChannels.stretch_pos' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3M.FourChannels.stretch_pos

/--
info: ObeliskV3M.FourChannels.stretch_pos {p : ObeliskV3M.ConeMirror.Point} (hp : p ∈ ObeliskV3M.MirrorMeasure.quarter) :
  0 < ObeliskV3M.FourChannels.stretch p
-/
#guard_msgs in
#check ObeliskV3M.FourChannels.stretch_pos

/--
info: 'ObeliskV3M.FourChannels.stretch_mirror' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3M.FourChannels.stretch_mirror

/--
info: ObeliskV3M.FourChannels.stretch_mirror {p : ObeliskV3M.ConeMirror.Point} (hp : p ∈ ObeliskV3M.MirrorMeasure.quarter) :
  ObeliskV3M.FourChannels.stretch p * ObeliskV3M.FourChannels.stretch (ObeliskV3M.ConeMirror.mirrorPt p) = 1
-/
#guard_msgs in
#check ObeliskV3M.FourChannels.stretch_mirror

/--
info: 'ObeliskV3M.FourChannels.half_density_preserves_square' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3M.FourChannels.half_density_preserves_square

/--
info: ObeliskV3M.FourChannels.half_density_preserves_square (f : ObeliskV3M.ConeMirror.Point → ℝ) :
  ∫ (p : ObeliskV3M.ConeMirror.Point) in ObeliskV3M.MirrorMeasure.quarter,
      (√(ObeliskV3M.FourChannels.stretch p) * f (ObeliskV3M.ConeMirror.mirrorPt p)) ^ 2 =
    ∫ (p : ObeliskV3M.ConeMirror.Point) in ObeliskV3M.MirrorMeasure.quarter, f p ^ 2
-/
#guard_msgs in
#check ObeliskV3M.FourChannels.half_density_preserves_square

/--
info: 'ObeliskV3M.FourChannels.mirrorPt_fixed_on_surface' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3M.FourChannels.mirrorPt_fixed_on_surface

/--
info: ObeliskV3M.FourChannels.mirrorPt_fixed_on_surface {p : ObeliskV3M.ConeMirror.Point} (hr : 0 < ‖p.1‖)
  (hs : ‖p.1‖ = 1 - p.2) : ObeliskV3M.ConeMirror.mirrorPt p = p
-/
#guard_msgs in
#check ObeliskV3M.FourChannels.mirrorPt_fixed_on_surface

/--
info: 'ObeliskV3M.FourChannels.weighted_odd_vanishes_on_surface' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3M.FourChannels.weighted_odd_vanishes_on_surface

/--
info: ObeliskV3M.FourChannels.weighted_odd_vanishes_on_surface (s : ℝ) (d : ObeliskV3M.ConeMirror.Point → ℝ)
  (hodd :
    ∀ p ∈ ObeliskV3M.MirrorMeasure.quarter,
      ObeliskV3M.FourChannels.stretch p ^ s * d (ObeliskV3M.ConeMirror.mirrorPt p) = -d p)
  {p : ObeliskV3M.ConeMirror.Point} (hp : p ∈ ObeliskV3M.MirrorMeasure.quarter) (hs : ‖p.1‖ = 1 - p.2) : d p = 0
-/
#guard_msgs in
#check ObeliskV3M.FourChannels.weighted_odd_vanishes_on_surface

/--
info: 'ObeliskV3M.FourChannels.surface_value_readout_blind' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3M.FourChannels.surface_value_readout_blind

/--
info: ObeliskV3M.FourChannels.surface_value_readout_blind.{u_1} {Y : Type u_1} (G : (ObeliskV3M.ConeMirror.Point → ℝ) → Y)
  (s : ℝ)
  (hG :
    ∀ (c c' : ObeliskV3M.ConeMirror.Point → ℝ),
      (∀ p ∈ ObeliskV3M.MirrorMeasure.quarter, ‖p.1‖ = 1 - p.2 → c p = c' p) → G c = G c')
  (c d : ObeliskV3M.ConeMirror.Point → ℝ)
  (hodd :
    ∀ p ∈ ObeliskV3M.MirrorMeasure.quarter,
      ObeliskV3M.FourChannels.stretch p ^ s * d (ObeliskV3M.ConeMirror.mirrorPt p) = -d p) :
  G (c + d) = G c
-/
#guard_msgs in
#check ObeliskV3M.FourChannels.surface_value_readout_blind

/--
info: 'ObeliskV3M.FourChannels.hidden_component_stays_hidden' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3M.FourChannels.hidden_component_stays_hidden

/--
info: ObeliskV3M.FourChannels.hidden_component_stays_hidden.{u_1} {n : Type u_1} [Fintype n] [DecidableEq n]
  (B G P : Matrix n n ℂ) (t : ℂ) (hB : B * P = 0) (hC : Commute G P) : B * NormedSpace.exp (t • G) * P = 0
-/
#guard_msgs in
#check ObeliskV3M.FourChannels.hidden_component_stays_hidden

/-! ## `ObeliskV6/Analysis/V3/GapSelection.lean` -/

/--
info: 'ObeliskV3M.GapSelection.iterate_comm' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3M.GapSelection.iterate_comm

/--
info: ObeliskV3M.GapSelection.iterate_comm.{u_1} {X : Type u_1} (σ Φ : X → X) (h : ∀ (x : X), Φ (σ x) = σ (Φ x)) (T : ℕ)
  (x : X) : Φ^[T] (σ x) = σ (Φ^[T] x)
-/
#guard_msgs in
#check ObeliskV3M.GapSelection.iterate_comm

/--
info: def ObeliskV3M.GapSelection.futureGap.{u_1} : {X : Type u_1} → (X → X) → (X → ℝ) → ℕ → X → ℝ :=
fun {X : Type u_1} (Φ : X → X) (G : X → ℝ) (T : ℕ) (x : X) => G (Φ^[T] x)
-/
#guard_msgs in
#print ObeliskV3M.GapSelection.futureGap

/--
info: def ObeliskV3M.GapSelection.rawChange.{u_1} : {X : Type u_1} → (X → X) → (X → ℝ) → ℕ → X → ℝ :=
fun {X : Type u_1} (Φ : X → X) (G : X → ℝ) (T : ℕ) (x : X) => G x - G (Φ^[T] x)
-/
#guard_msgs in
#print ObeliskV3M.GapSelection.rawChange

/--
info: 'ObeliskV3M.GapSelection.futureGap_blind' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3M.GapSelection.futureGap_blind

/--
info: ObeliskV3M.GapSelection.futureGap_blind.{u_1} {X : Type u_1} (σ Φ : X → X) (G : X → ℝ)
  (hΦ : ∀ (x : X), Φ (σ x) = σ (Φ x)) (hG : ∀ (x : X), G (σ x) = G x) (T : ℕ) (x : X) :
  ObeliskV3M.GapSelection.futureGap Φ G T (σ x) = ObeliskV3M.GapSelection.futureGap Φ G T x
-/
#guard_msgs in
#check ObeliskV3M.GapSelection.futureGap_blind

/--
info: 'ObeliskV3M.GapSelection.rawChange_blind' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3M.GapSelection.rawChange_blind

/--
info: ObeliskV3M.GapSelection.rawChange_blind.{u_1} {X : Type u_1} (σ Φ : X → X) (G : X → ℝ)
  (hΦ : ∀ (x : X), Φ (σ x) = σ (Φ x)) (hG : ∀ (x : X), G (σ x) = G x) (T : ℕ) (x : X) :
  ObeliskV3M.GapSelection.rawChange Φ G T (σ x) = ObeliskV3M.GapSelection.rawChange Φ G T x
-/
#guard_msgs in
#check ObeliskV3M.GapSelection.rawChange_blind

/--
info: 'ObeliskV3M.GapSelection.function_blind' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3M.GapSelection.function_blind

/--
info: ObeliskV3M.GapSelection.function_blind.{u_1} {X : Type u_1} (σ Φ : X → X) (G : X → ℝ)
  (hΦ : ∀ (x : X), Φ (σ x) = σ (Φ x)) (hG : ∀ (x : X), G (σ x) = G x) (n : ℝ → ℝ) (T : ℕ) (x : X) :
  n (ObeliskV3M.GapSelection.rawChange Φ G T (σ x)) = n (ObeliskV3M.GapSelection.rawChange Φ G T x)
-/
#guard_msgs in
#check ObeliskV3M.GapSelection.function_blind

/--
info: 'ObeliskV3M.GapSelection.split' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3M.GapSelection.split

/--
info: ObeliskV3M.GapSelection.split.{u_1} {X : Type u_1} [AddCommGroup X] [Module ℝ X] (σ : X →ₗ[ℝ] X)
  (hσ : ∀ (x : X), (σ : X → X) ((σ : X → X) x) = x) (δ : X) :
  (σ : X → X) ((1 / 2) • (δ + (σ : X → X) δ)) = (1 / 2) • (δ + (σ : X → X) δ) ∧
    (σ : X → X) ((1 / 2) • (δ - (σ : X → X) δ)) = -((1 / 2) • (δ - (σ : X → X) δ)) ∧
      (1 / 2) • (δ + (σ : X → X) δ) + (1 / 2) • (δ - (σ : X → X) δ) = δ
-/
#guard_msgs in
#check ObeliskV3M.GapSelection.split

/--
info: 'ObeliskV3M.GapSelection.mirror_law' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3M.GapSelection.mirror_law

/--
info: ObeliskV3M.GapSelection.mirror_law.{u_1} {X : Type u_1} [AddCommGroup X] [Module ℝ X] (F : X → ℝ) (σ : X →ₗ[ℝ] X)
  (hF : ∀ (x : X), F ((σ : X → X) x) = F x) (x₀ a b : X) (hx : (σ : X → X) x₀ = x₀) (ha : (σ : X → X) a = a)
  (hb : (σ : X → X) b = -b) (s t : ℝ) : F (x₀ + s • a + t • b) = F (x₀ + s • a + -t • b)
-/
#guard_msgs in
#check ObeliskV3M.GapSelection.mirror_law

/--
info: 'ObeliskV3M.GapSelection.sign_blind' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3M.GapSelection.sign_blind

/--
info: ObeliskV3M.GapSelection.sign_blind.{u_1} {X : Type u_1} [AddCommGroup X] [Module ℝ X] (F : X → ℝ) (σ : X →ₗ[ℝ] X)
  (hF : ∀ (x : X), F ((σ : X → X) x) = F x) (x₀ δ : X) (hx : (σ : X → X) x₀ = x₀) (hδ : (σ : X → X) δ = -δ) :
  F (x₀ + δ) = F (x₀ - δ)
-/
#guard_msgs in
#check ObeliskV3M.GapSelection.sign_blind

/--
info: 'ObeliskV3M.GapSelection.first_order_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3M.GapSelection.first_order_zero

/--
info: ObeliskV3M.GapSelection.first_order_zero.{u_1} {X : Type u_1} [AddCommGroup X] [Module ℝ X] (F : X → ℝ) (σ : X →ₗ[ℝ] X)
  (hF : ∀ (x : X), F ((σ : X → X) x) = F x) (x₀ b : X) (hx : (σ : X → X) x₀ = x₀) (hb : (σ : X → X) b = -b) (c : ℝ)
  (h : HasDerivAt (fun (t : ℝ) => F (x₀ + t • b)) c 0) : c = 0
-/
#guard_msgs in
#check ObeliskV3M.GapSelection.first_order_zero

/--
info: 'ObeliskV3M.GapSelection.odd_orders_vanish' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3M.GapSelection.odd_orders_vanish

/--
info: ObeliskV3M.GapSelection.odd_orders_vanish.{u_1} {X : Type u_1} [AddCommGroup X] [Module ℝ X] (F : X → ℝ) (σ : X →ₗ[ℝ] X)
  (hF : ∀ (x : X), F ((σ : X → X) x) = F x) (x₀ a b : X) (hx : (σ : X → X) x₀ = x₀) (ha : (σ : X → X) a = a)
  (hb : (σ : X → X) b = -b) (s : ℝ) (k : ℕ) (hk : Odd k) : iteratedDeriv k (fun (t : ℝ) => F (x₀ + s • a + t • b)) 0 = 0
-/
#guard_msgs in
#check ObeliskV3M.GapSelection.odd_orders_vanish

/--
info: 'ObeliskV3M.GapSelection.first_order_invisible' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3M.GapSelection.first_order_invisible

/--
info: ObeliskV3M.GapSelection.first_order_invisible.{u_1} {X : Type u_1} [AddCommGroup X] [Module ℝ X] (F : X → ℝ)
  (σ : X →ₗ[ℝ] X) (hF : ∀ (x : X), F ((σ : X → X) x) = F x) (x₀ b : X) (hx : (σ : X → X) x₀ = x₀)
  (hb : (σ : X → X) b = -b) : deriv (fun (t : ℝ) => F (x₀ + t • b)) 0 = 0
-/
#guard_msgs in
#check ObeliskV3M.GapSelection.first_order_invisible

/--
info: 'ObeliskV3M.GapSelection.mixed_vanish' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3M.GapSelection.mixed_vanish

/--
info: ObeliskV3M.GapSelection.mixed_vanish.{u_1} {X : Type u_1} [AddCommGroup X] [Module ℝ X] (F : X → ℝ) (σ : X →ₗ[ℝ] X)
  (hF : ∀ (x : X), F ((σ : X → X) x) = F x) (x₀ a b : X) (hx : (σ : X → X) x₀ = x₀) (ha : (σ : X → X) a = a)
  (hb : (σ : X → X) b = -b) (j k : ℕ) (hk : Odd k) :
  iteratedDeriv j (fun (s : ℝ) => iteratedDeriv k (fun (t : ℝ) => F (x₀ + s • a + t • b)) 0) 0 = 0
-/
#guard_msgs in
#check ObeliskV3M.GapSelection.mixed_vanish

/--
info: 'ObeliskV3M.GapSelection.cross_second_order_vanishes' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3M.GapSelection.cross_second_order_vanishes

/--
info: ObeliskV3M.GapSelection.cross_second_order_vanishes.{u_1} {X : Type u_1} [AddCommGroup X] [Module ℝ X] (F : X → ℝ)
  (σ : X →ₗ[ℝ] X) (hF : ∀ (x : X), F ((σ : X → X) x) = F x) (x₀ a b : X) (hx : (σ : X → X) x₀ = x₀)
  (ha : (σ : X → X) a = a) (hb : (σ : X → X) b = -b) :
  deriv (fun (s : ℝ) => deriv (fun (t : ℝ) => F (x₀ + s • a + t • b)) 0) 0 = 0
-/
#guard_msgs in
#check ObeliskV3M.GapSelection.cross_second_order_vanishes

/--
info: 'ObeliskV3M.GapSelection.multilinear_selection' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3M.GapSelection.multilinear_selection

/--
info: ObeliskV3M.GapSelection.multilinear_selection.{u_1, u_2, u_3, u_4} {𝕜 : Type u_1} {V : Type u_2} {W : Type u_3}
  {ι : Type u_4} [CommSemiring 𝕜] [AddCommMonoid V] [Module 𝕜 V] [AddCommMonoid W] [Module 𝕜 W] [Fintype ι]
  (M : (ι → V) →ₘₗ[𝕜] W) (g : V → V)
  (hM : ∀ (v : ι → V), ((M : (ι → V) → W) fun (i : ι) => g (v i)) = (M : (ι → V) → W) v) (v : ι → V) (c : ι → 𝕜)
  (hv : ∀ (i : ι), g (v i) = c i • v i) : (∏ i : ι, c i) • (M : (ι → V) → W) v = (M : (ι → V) → W) v
-/
#guard_msgs in
#check ObeliskV3M.GapSelection.multilinear_selection

/--
info: 'ObeliskV3M.GapSelection.multilinear_selection_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3M.GapSelection.multilinear_selection_zero

/--
info: ObeliskV3M.GapSelection.multilinear_selection_zero.{u_1, u_2, u_3, u_4} {𝕜 : Type u_1} {V : Type u_2} {W : Type u_3}
  {ι : Type u_4} [Field 𝕜] [AddCommGroup V] [Module 𝕜 V] [AddCommGroup W] [Module 𝕜 W] [Fintype ι]
  (M : (ι → V) →ₘₗ[𝕜] W) (g : V → V)
  (hM : ∀ (v : ι → V), ((M : (ι → V) → W) fun (i : ι) => g (v i)) = (M : (ι → V) → W) v) (v : ι → V) (c : ι → 𝕜)
  (hv : ∀ (i : ι), g (v i) = c i • v i) (hc : ∏ i : ι, c i ≠ 1) : (M : (ι → V) → W) v = 0
-/
#guard_msgs in
#check ObeliskV3M.GapSelection.multilinear_selection_zero

/--
info: 'ObeliskV3M.GapSelection.iteratedFDeriv_invariant' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3M.GapSelection.iteratedFDeriv_invariant

/--
info: ObeliskV3M.GapSelection.iteratedFDeriv_invariant.{u_1} {E : Type u_1} [NormedAddCommGroup E] [NormedSpace ℝ E]
  (F : E → ℝ) (g : E →L[ℝ] E) (hF : ∀ (x : E), F ((g : E → E) x) = F x) (x₀ : E) (hx : (g : E → E) x₀ = x₀) (k : ℕ)
  (hc : ContDiff ℝ (↑k : WithTop ℕ∞) F) (v : Fin k → E) :
  ((iteratedFDeriv ℝ k F x₀ : (Fin k → E) → ℝ) fun (i : Fin k) => (g : E → E) (v i)) =
    (iteratedFDeriv ℝ k F x₀ : (Fin k → E) → ℝ) v
-/
#guard_msgs in
#check ObeliskV3M.GapSelection.iteratedFDeriv_invariant

/--
info: 'ObeliskV3M.GapSelection.higher_order_selection' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3M.GapSelection.higher_order_selection

/--
info: ObeliskV3M.GapSelection.higher_order_selection.{u_1} {E : Type u_1} [NormedAddCommGroup E] [NormedSpace ℝ E] (F : E → ℝ)
  (g : E →L[ℝ] E) (hF : ∀ (x : E), F ((g : E → E) x) = F x) (x₀ : E) (hx : (g : E → E) x₀ = x₀) (k : ℕ)
  (hc : ContDiff ℝ (↑k : WithTop ℕ∞) F) (v : Fin k → E) (c : Fin k → ℝ)
  (hv : ∀ (i : Fin k), (g : E → E) (v i) = c i • v i) (hprod : ∏ i : Fin k, c i ≠ 1) :
  (iteratedFDeriv ℝ k F x₀ : (Fin k → E) → ℝ) v = 0
-/
#guard_msgs in
#check ObeliskV3M.GapSelection.higher_order_selection

/--
info: 'ObeliskV3M.GapSelection.parity_selection' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3M.GapSelection.parity_selection

/--
info: ObeliskV3M.GapSelection.parity_selection.{u_1} {E : Type u_1} [NormedAddCommGroup E] [NormedSpace ℝ E] (F : E → ℝ)
  (g : E →L[ℝ] E) (hF : ∀ (x : E), F ((g : E → E) x) = F x) (x₀ : E) (hx : (g : E → E) x₀ = x₀) (k : ℕ)
  (hc : ContDiff ℝ (↑k : WithTop ℕ∞) F) (v : Fin k → E) (c : Fin k → ℝ)
  (hv : ∀ (i : Fin k), (g : E → E) (v i) = c i • v i) (hprod : ∏ i : Fin k, c i = -1) :
  (iteratedFDeriv ℝ k F x₀ : (Fin k → E) → ℝ) v = 0
-/
#guard_msgs in
#check ObeliskV3M.GapSelection.parity_selection

/--
info: 'ObeliskV3M.GapSelection.contDiff_iterate' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3M.GapSelection.contDiff_iterate

/--
info: ObeliskV3M.GapSelection.contDiff_iterate.{u_1} {E : Type u_1} [NormedAddCommGroup E] [NormedSpace ℝ E] (Φ : E → E)
  (k : ℕ) (hΦ : ContDiff ℝ (↑k : WithTop ℕ∞) Φ) (T : ℕ) : ContDiff ℝ (↑k : WithTop ℕ∞) Φ^[T]
-/
#guard_msgs in
#check ObeliskV3M.GapSelection.contDiff_iterate

/--
info: 'ObeliskV3M.GapSelection.futureGap_parity_selection' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3M.GapSelection.futureGap_parity_selection

/--
info: ObeliskV3M.GapSelection.futureGap_parity_selection.{u_1} {E : Type u_1} [NormedAddCommGroup E] [NormedSpace ℝ E]
  (σ : E →L[ℝ] E) (Φ : E → E) (G : E → ℝ) (hΦ : ∀ (x : E), Φ ((σ : E → E) x) = (σ : E → E) (Φ x))
  (hG : ∀ (x : E), G ((σ : E → E) x) = G x) (T k : ℕ) (hΦc : ContDiff ℝ (↑k : WithTop ℕ∞) Φ)
  (hGc : ContDiff ℝ (↑k : WithTop ℕ∞) G) (x₀ : E) (hx : (σ : E → E) x₀ = x₀) (v : Fin k → E) (c : Fin k → ℝ)
  (hv : ∀ (i : Fin k), (σ : E → E) (v i) = c i • v i) (hprod : ∏ i : Fin k, c i = -1) :
  (iteratedFDeriv ℝ k (ObeliskV3M.GapSelection.futureGap Φ G T) x₀ : (Fin k → E) → ℝ) v = 0
-/
#guard_msgs in
#check ObeliskV3M.GapSelection.futureGap_parity_selection

/-! ## `ObeliskV6/Analysis/V3/GramChart.lean` -/

/--
info: def ObeliskV3M.GramChart.gram.{u_1, u_2} : {ι : Type u_1} →
  {α : Type u_2} → [inst : MeasurableSpace α] → MeasureTheory.Measure α → (ι → α → ℝ) → ι → ι → ℝ :=
fun {ι : Type u_1} {α : Type u_2} [MeasurableSpace α] (μ : MeasureTheory.Measure α) (φ : ι → α → ℝ) (i j : ι) =>
  (∫ (x : α), φ i x * φ j x ∂μ) / √((∫ (x : α), φ i x * φ i x ∂μ) * ∫ (x : α), φ j x * φ j x ∂μ)
-/
#guard_msgs in
#print ObeliskV3M.GramChart.gram

/--
info: 'ObeliskV3M.GramChart.integral_prod_modes' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3M.GramChart.integral_prod_modes

/--
info: ObeliskV3M.GramChart.integral_prod_modes.{u_1, u_2, u_3} {ι : Type u_1} {α : Type u_2} {β : Type u_3}
  [MeasurableSpace α] [MeasurableSpace β] (μ : MeasureTheory.Measure α) (ν : MeasureTheory.Measure β)
  [MeasureTheory.SigmaFinite μ] [MeasureTheory.SigmaFinite ν] (P : ι → α → ℝ) (A : ι → β → ℝ) (i j : ι) :
  ∫ (z : α × β), P i z.1 * A i z.2 * (P j z.1 * A j z.2) ∂μ.prod ν =
    (∫ (x : α), P i x * P j x ∂μ) * ∫ (y : β), A i y * A j y ∂ν
-/
#guard_msgs in
#check ObeliskV3M.GramChart.integral_prod_modes

/--
info: 'ObeliskV3M.GramChart.gram_prod' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3M.GramChart.gram_prod

/--
info: ObeliskV3M.GramChart.gram_prod.{u_1, u_2, u_3} {ι : Type u_1} {α : Type u_2} {β : Type u_3} [MeasurableSpace α]
  [MeasurableSpace β] (μ : MeasureTheory.Measure α) (ν : MeasureTheory.Measure β) [MeasureTheory.SigmaFinite μ]
  [MeasureTheory.SigmaFinite ν] (P : ι → α → ℝ) (A : ι → β → ℝ) (i j : ι) :
  ObeliskV3M.GramChart.gram (μ.prod ν) (fun (k : ι) (z : α × β) => P k z.1 * A k z.2) i j =
    ObeliskV3M.GramChart.gram μ P i j * ObeliskV3M.GramChart.gram ν A i j
-/
#guard_msgs in
#check ObeliskV3M.GramChart.gram_prod

/--
info: 'ObeliskV3M.GramChart.gram_prod_congr' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3M.GramChart.gram_prod_congr

/--
info: ObeliskV3M.GramChart.gram_prod_congr.{u_1, u_2, u_3} {ι : Type u_1} {α : Type u_2} {β : Type u_3} [MeasurableSpace α]
  [MeasurableSpace β] (μ : MeasureTheory.Measure α) (ν : MeasureTheory.Measure β) [MeasureTheory.SigmaFinite μ]
  [MeasureTheory.SigmaFinite ν] {μ' : MeasureTheory.Measure α} [MeasureTheory.SigmaFinite μ'] (P P' : ι → α → ℝ)
  (A : ι → β → ℝ) (i j : ι) (h : ObeliskV3M.GramChart.gram μ P i j = ObeliskV3M.GramChart.gram μ' P' i j) :
  ObeliskV3M.GramChart.gram (μ.prod ν) (fun (k : ι) (z : α × β) => P k z.1 * A k z.2) i j =
    ObeliskV3M.GramChart.gram (μ'.prod ν) (fun (k : ι) (z : α × β) => P' k z.1 * A k z.2) i j
-/
#guard_msgs in
#check ObeliskV3M.GramChart.gram_prod_congr

/--
info: @[reducible] def ObeliskV3M.GramChart.depthMeasure : ℝ → ℝ → (ℝ → ℝ) → MeasureTheory.Measure ℝ :=
fun (d₀ d₁ : ℝ) (w : ℝ → ℝ) =>
  (MeasureTheory.volume.restrict (Set.Icc d₀ d₁)).withDensity fun (x : ℝ) => (↑(w x).toNNReal : ENNReal)
-/
#guard_msgs in
#print ObeliskV3M.GramChart.depthMeasure

/--
info: @[reducible] def ObeliskV3M.GramChart.radialMeasure : ℝ → MeasureTheory.Measure ℝ :=
fun (c : ℝ) => (MeasureTheory.volume.restrict (Set.Icc 0 1)).withDensity fun (ρ : ℝ) => (↑(c * ρ).toNNReal : ENNReal)
-/
#guard_msgs in
#print ObeliskV3M.GramChart.radialMeasure

/--
info: @[reducible] def ObeliskV3M.GramChart.angleMeasure : MeasureTheory.Measure ℝ :=
MeasureTheory.volume.restrict (Set.Icc 0 (2 * Real.pi))
-/
#guard_msgs in
#print ObeliskV3M.GramChart.angleMeasure

/--
info: @[reducible] def ObeliskV3M.GramChart.coneMeasure : ℝ → ℝ → (ℝ → ℝ) → MeasureTheory.Measure ((ℝ × ℝ) × ℝ) :=
fun (d₀ d₁ : ℝ) (w : ℝ → ℝ) =>
  ((ObeliskV3M.GramChart.depthMeasure d₀ d₁ w).prod (ObeliskV3M.GramChart.radialMeasure 1)).prod
    ObeliskV3M.GramChart.angleMeasure
-/
#guard_msgs in
#print ObeliskV3M.GramChart.coneMeasure

/--
info: @[reducible] def ObeliskV3M.GramChart.chartMeasure : Set ℝ → ℝ → MeasureTheory.Measure ((ℝ × ℝ) × ℝ) :=
fun (S : Set ℝ) (R : ℝ) =>
  ((MeasureTheory.volume.restrict S).prod (ObeliskV3M.GramChart.radialMeasure (R ^ 2))).prod
    ObeliskV3M.GramChart.angleMeasure
-/
#guard_msgs in
#print ObeliskV3M.GramChart.chartMeasure

/--
info: def ObeliskV3M.GramChart.mode.{u_1} : {ι : Type u_1} → (ι → ℝ → ℝ) → (ι → ℝ → ℝ) → (ι → ℝ → ℝ) → ι → (ℝ × ℝ) × ℝ → ℝ :=
fun {ι : Type u_1} (g F A : ι → ℝ → ℝ) (k : ι) (x : (ℝ × ℝ) × ℝ) => g k x.1.1 * F k x.1.2 * A k x.2
-/
#guard_msgs in
#print ObeliskV3M.GramChart.mode

/--
info: 'ObeliskV3M.GramChart.integral_depthMeasure' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3M.GramChart.integral_depthMeasure

/--
info: ObeliskV3M.GramChart.integral_depthMeasure {d₀ d₁ : ℝ} {w : ℝ → ℝ} (hw_meas : Measurable w)
  (hw : ∀ x ∈ Set.Icc d₀ d₁, 0 ≤ w x) (f : ℝ → ℝ) :
  ∫ (x : ℝ), f x ∂ObeliskV3M.GramChart.depthMeasure d₀ d₁ w = ∫ (x : ℝ) in Set.Icc d₀ d₁, w x * f x
-/
#guard_msgs in
#check ObeliskV3M.GramChart.integral_depthMeasure

/--
info: 'ObeliskV3M.GramChart.integral_radialMeasure' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3M.GramChart.integral_radialMeasure

/--
info: ObeliskV3M.GramChart.integral_radialMeasure {c : ℝ} (hc : 0 ≤ c) (f : ℝ → ℝ) :
  ∫ (ρ : ℝ), f ρ ∂ObeliskV3M.GramChart.radialMeasure c = c * ∫ (ρ : ℝ) in Set.Icc 0 1, ρ * f ρ
-/
#guard_msgs in
#check ObeliskV3M.GramChart.integral_radialMeasure

/--
info: 'ObeliskV3M.GramChart.gram_radialMeasure_scale' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3M.GramChart.gram_radialMeasure_scale

/--
info: ObeliskV3M.GramChart.gram_radialMeasure_scale.{u_1} {ι : Type u_1} {c : ℝ} (hc : 0 < c) (F : ι → ℝ → ℝ) (i j : ι) :
  ObeliskV3M.GramChart.gram (ObeliskV3M.GramChart.radialMeasure c) F i j =
    ObeliskV3M.GramChart.gram (ObeliskV3M.GramChart.radialMeasure 1) F i j
-/
#guard_msgs in
#check ObeliskV3M.GramChart.gram_radialMeasure_scale

/--
info: 'ObeliskV3M.GramChart.depth_integral_chart' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3M.GramChart.depth_integral_chart

/--
info: ObeliskV3M.GramChart.depth_integral_chart.{u_1} {ι : Type u_1} {d₀ d₁ : ℝ} {W w : ℝ → ℝ}
  (hW : ∀ x ∈ Set.Icc d₀ d₁, HasDerivWithinAt W (w x) (Set.Icc d₀ d₁) x) (hinj : Set.InjOn W (Set.Icc d₀ d₁))
  (hw : ∀ x ∈ Set.Icc d₀ d₁, 0 ≤ w x) (g gt : ι → ℝ → ℝ) (hg : ∀ (k : ι), ∀ x ∈ Set.Icc d₀ d₁, gt k (W x) = g k x)
  (i j : ι) : ∫ (z : ℝ) in W '' Set.Icc d₀ d₁, gt i z * gt j z = ∫ (x : ℝ) in Set.Icc d₀ d₁, w x * (g i x * g j x)
-/
#guard_msgs in
#check ObeliskV3M.GramChart.depth_integral_chart

/--
info: 'ObeliskV3M.GramChart.gram_cone_eq_gram_chart' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3M.GramChart.gram_cone_eq_gram_chart

/--
info: ObeliskV3M.GramChart.gram_cone_eq_gram_chart.{u_1} {ι : Type u_1} {d₀ d₁ R : ℝ} (hR : R ≠ 0) {W w : ℝ → ℝ}
  (hw_meas : Measurable w) (hW : ∀ x ∈ Set.Icc d₀ d₁, HasDerivWithinAt W (w x) (Set.Icc d₀ d₁) x)
  (hinj : Set.InjOn W (Set.Icc d₀ d₁)) (hw : ∀ x ∈ Set.Icc d₀ d₁, 0 ≤ w x) (g gt F A : ι → ℝ → ℝ)
  (hg : ∀ (k : ι), ∀ x ∈ Set.Icc d₀ d₁, gt k (W x) = g k x) (i j : ι) :
  ObeliskV3M.GramChart.gram (ObeliskV3M.GramChart.coneMeasure d₀ d₁ w) (ObeliskV3M.GramChart.mode g F A) i j =
    ObeliskV3M.GramChart.gram (ObeliskV3M.GramChart.chartMeasure (W '' Set.Icc d₀ d₁) R)
      (ObeliskV3M.GramChart.mode gt F A) i j
-/
#guard_msgs in
#check ObeliskV3M.GramChart.gram_cone_eq_gram_chart

/--
info: 'ObeliskV3M.GramChart.gram_cone_eq_gram_chart_volume' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3M.GramChart.gram_cone_eq_gram_chart_volume

/--
info: ObeliskV3M.GramChart.gram_cone_eq_gram_chart_volume.{u_1} {ι : Type u_1} {d₀ d₁ R : ℝ} (hR : R ≠ 0)
  (g gt F A : ι → ℝ → ℝ) (hg : ∀ (k : ι), ∀ x ∈ Set.Icc d₀ d₁, gt k (x ^ 3 / 3) = g k x) (i j : ι) :
  ObeliskV3M.GramChart.gram (ObeliskV3M.GramChart.coneMeasure d₀ d₁ fun (x : ℝ) => x ^ 2)
      (ObeliskV3M.GramChart.mode g F A) i j =
    ObeliskV3M.GramChart.gram (ObeliskV3M.GramChart.chartMeasure ((fun (x : ℝ) => x ^ 3 / 3) '' Set.Icc d₀ d₁) R)
      (ObeliskV3M.GramChart.mode gt F A) i j
-/
#guard_msgs in
#check ObeliskV3M.GramChart.gram_cone_eq_gram_chart_volume

/--
info: 'ObeliskV3M.GramChart.gram_cone_eq_gram_chart_area' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3M.GramChart.gram_cone_eq_gram_chart_area

/--
info: ObeliskV3M.GramChart.gram_cone_eq_gram_chart_area.{u_1} {ι : Type u_1} {d₀ d₁ R : ℝ} (hR : R ≠ 0) (hd₀ : 0 ≤ d₀)
  (g gt F A : ι → ℝ → ℝ) (hg : ∀ (k : ι), ∀ x ∈ Set.Icc d₀ d₁, gt k (x ^ 2 / 2) = g k x) (i j : ι) :
  ObeliskV3M.GramChart.gram (ObeliskV3M.GramChart.coneMeasure d₀ d₁ fun (x : ℝ) => x) (ObeliskV3M.GramChart.mode g F A)
      i j =
    ObeliskV3M.GramChart.gram (ObeliskV3M.GramChart.chartMeasure ((fun (x : ℝ) => x ^ 2 / 2) '' Set.Icc d₀ d₁) R)
      (ObeliskV3M.GramChart.mode gt F A) i j
-/
#guard_msgs in
#check ObeliskV3M.GramChart.gram_cone_eq_gram_chart_area

/-! ## `ObeliskV6/Analysis/V3/HalfTurn.lean` -/

/--
info: def ObeliskV3M.HalfTurn.paired.{u_1} : {X : Type u_1} → (X → X) → X → X → Prop :=
fun {X : Type u_1} (σ : X → X) (x y : X) => y = x ∨ y = σ x
-/
#guard_msgs in
#print ObeliskV3M.HalfTurn.paired

/--
info: def ObeliskV3M.HalfTurn.pairing.{u_1} : {X : Type u_1} → (σ : X → X) → (∀ (x : X), σ (σ x) = x) → Setoid X :=
fun {X : Type u_1} (σ : X → X) (hσ : ∀ (x : X), σ (σ x) = x) => { r := ObeliskV3M.HalfTurn.paired σ, iseqv := ⋯ }
-/
#guard_msgs in
#print ObeliskV3M.HalfTurn.pairing

/--
info: def ObeliskV3M.HalfTurn.Collapsed.{u_1} : {X : Type u_1} → (σ : X → X) → (∀ (x : X), σ (σ x) = x) → Type u_1 :=
fun {X : Type u_1} (σ : X → X) (hσ : ∀ (x : X), σ (σ x) = x) => Quotient (ObeliskV3M.HalfTurn.pairing σ hσ)
-/
#guard_msgs in
#print ObeliskV3M.HalfTurn.Collapsed

/--
info: def ObeliskV3M.HalfTurn.collapse.{u_1} : {X : Type u_1} →
  (σ : X → X) → (hσ : ∀ (x : X), σ (σ x) = x) → X → ObeliskV3M.HalfTurn.Collapsed σ hσ :=
fun {X : Type u_1} (σ : X → X) (hσ : ∀ (x : X), σ (σ x) = x) (x : X) => ⟦x⟧
-/
#guard_msgs in
#print ObeliskV3M.HalfTurn.collapse

/--
info: 'ObeliskV3M.HalfTurn.collapse_eq_iff' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3M.HalfTurn.collapse_eq_iff

/--
info: ObeliskV3M.HalfTurn.collapse_eq_iff.{u_1} {X : Type u_1} (σ : X → X) (hσ : ∀ (x : X), σ (σ x) = x) (x y : X) :
  ObeliskV3M.HalfTurn.collapse σ hσ x = ObeliskV3M.HalfTurn.collapse σ hσ y ↔ y = x ∨ y = σ x
-/
#guard_msgs in
#check ObeliskV3M.HalfTurn.collapse_eq_iff

/--
info: 'ObeliskV3M.HalfTurn.collapse_image' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3M.HalfTurn.collapse_image

/--
info: ObeliskV3M.HalfTurn.collapse_image.{u_1} {X : Type u_1} (σ : X → X) (hσ : ∀ (x : X), σ (σ x) = x) (x : X) :
  ObeliskV3M.HalfTurn.collapse σ hσ (σ x) = ObeliskV3M.HalfTurn.collapse σ hσ x
-/
#guard_msgs in
#check ObeliskV3M.HalfTurn.collapse_image

/--
info: 'ObeliskV3M.HalfTurn.collapse_not_injective' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3M.HalfTurn.collapse_not_injective

/--
info: ObeliskV3M.HalfTurn.collapse_not_injective.{u_1} {X : Type u_1} (σ : X → X) (hσ : ∀ (x : X), σ (σ x) = x) (x : X)
  (hx : σ x ≠ x) : ¬Function.Injective (ObeliskV3M.HalfTurn.collapse σ hσ)
-/
#guard_msgs in
#check ObeliskV3M.HalfTurn.collapse_not_injective

/--
info: 'ObeliskV3M.HalfTurn.fibre_eq' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3M.HalfTurn.fibre_eq

/--
info: ObeliskV3M.HalfTurn.fibre_eq.{u_1} {X : Type u_1} (σ : X → X) (hσ : ∀ (x : X), σ (σ x) = x) (x : X) :
  {y : X | ObeliskV3M.HalfTurn.collapse σ hσ y = ObeliskV3M.HalfTurn.collapse σ hσ x} = {x, σ x}
-/
#guard_msgs in
#check ObeliskV3M.HalfTurn.fibre_eq

/--
info: 'ObeliskV3M.HalfTurn.fibre_two' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3M.HalfTurn.fibre_two

/--
info: ObeliskV3M.HalfTurn.fibre_two.{u_1} {X : Type u_1} (σ : X → X) (hσ : ∀ (x : X), σ (σ x) = x) (x : X) (hx : σ x ≠ x) :
  {y : X | ObeliskV3M.HalfTurn.collapse σ hσ y = ObeliskV3M.HalfTurn.collapse σ hσ x}.encard = 2
-/
#guard_msgs in
#check ObeliskV3M.HalfTurn.fibre_two

/--
info: 'ObeliskV3M.HalfTurn.fibre_one' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3M.HalfTurn.fibre_one

/--
info: ObeliskV3M.HalfTurn.fibre_one.{u_1} {X : Type u_1} (σ : X → X) (hσ : ∀ (x : X), σ (σ x) = x) (x : X) (hx : σ x = x) :
  {y : X | ObeliskV3M.HalfTurn.collapse σ hσ y = ObeliskV3M.HalfTurn.collapse σ hσ x} = {x}
-/
#guard_msgs in
#check ObeliskV3M.HalfTurn.fibre_one

/--
info: 'ObeliskV3M.HalfTurn.survives_iff' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3M.HalfTurn.survives_iff

/--
info: ObeliskV3M.HalfTurn.survives_iff.{u_1, u_2} {X : Type u_1} {Y : Type u_2} (σ : X → X) (hσ : ∀ (x : X), σ (σ x) = x)
  (F : X → Y) :
  (∀ (x : X), F (σ x) = F x) ↔
    ∃ (F' : ObeliskV3M.HalfTurn.Collapsed σ hσ → Y), ∀ (x : X), F x = F' (ObeliskV3M.HalfTurn.collapse σ hσ x)
-/
#guard_msgs in
#check ObeliskV3M.HalfTurn.survives_iff

/--
info: @[reducible] def ObeliskV3M.HalfTurn.Place : Type :=
ObeliskV3.Pt ℝ Real.Angle
-/
#guard_msgs in
#print ObeliskV3M.HalfTurn.Place

/--
info: def ObeliskV3M.HalfTurn.halfTurn : ObeliskV3M.HalfTurn.Place → ObeliskV3M.HalfTurn.Place :=
fun (p : ObeliskV3M.HalfTurn.Place) => { r := p.r, θ := p.θ + (↑Real.pi : Real.Angle), h := p.h }
-/
#guard_msgs in
#print ObeliskV3M.HalfTurn.halfTurn

/--
info: 'ObeliskV3M.HalfTurn.halfTurn_halfTurn' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3M.HalfTurn.halfTurn_halfTurn

/--
info: ObeliskV3M.HalfTurn.halfTurn_halfTurn (p : ObeliskV3M.HalfTurn.Place) :
  ObeliskV3M.HalfTurn.halfTurn (ObeliskV3M.HalfTurn.halfTurn p) = p
-/
#guard_msgs in
#check ObeliskV3M.HalfTurn.halfTurn_halfTurn

/--
info: 'ObeliskV3M.HalfTurn.halfTurn_keeps' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3M.HalfTurn.halfTurn_keeps

/--
info: ObeliskV3M.HalfTurn.halfTurn_keeps (p : ObeliskV3M.HalfTurn.Place) :
  (ObeliskV3M.HalfTurn.halfTurn p).r = p.r ∧
    (ObeliskV3M.HalfTurn.halfTurn p).h = p.h ∧
      ObeliskV3.departure (ObeliskV3M.HalfTurn.halfTurn p) = ObeliskV3.departure p ∧
        (ObeliskV3.IsCell (ObeliskV3M.HalfTurn.halfTurn p) ↔ ObeliskV3.IsCell p)
-/
#guard_msgs in
#check ObeliskV3M.HalfTurn.halfTurn_keeps

/--
info: def ObeliskV3M.HalfTurn.pos : ObeliskV3M.HalfTurn.Place → ℝ × ℝ × ℝ :=
fun (p : ObeliskV3M.HalfTurn.Place) => (p.r * p.θ.cos, p.r * p.θ.sin, p.h)
-/
#guard_msgs in
#print ObeliskV3M.HalfTurn.pos

/--
info: def ObeliskV3M.HalfTurn.flipE : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ :=
fun (q : ℝ × ℝ × ℝ) => (-q.1, -q.2.1, q.2.2)
-/
#guard_msgs in
#print ObeliskV3M.HalfTurn.flipE

/--
info: 'ObeliskV3M.HalfTurn.flipE_flipE' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3M.HalfTurn.flipE_flipE

/--
info: ObeliskV3M.HalfTurn.flipE_flipE (q : ℝ × ℝ × ℝ) : ObeliskV3M.HalfTurn.flipE (ObeliskV3M.HalfTurn.flipE q) = q
-/
#guard_msgs in
#check ObeliskV3M.HalfTurn.flipE_flipE

/--
info: 'ObeliskV3M.HalfTurn.pos_halfTurn' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3M.HalfTurn.pos_halfTurn

/--
info: ObeliskV3M.HalfTurn.pos_halfTurn (p : ObeliskV3M.HalfTurn.Place) :
  ObeliskV3M.HalfTurn.pos (ObeliskV3M.HalfTurn.halfTurn p) = ObeliskV3M.HalfTurn.flipE (ObeliskV3M.HalfTurn.pos p)
-/
#guard_msgs in
#check ObeliskV3M.HalfTurn.pos_halfTurn

/--
info: 'ObeliskV3M.HalfTurn.halfTurn_fixes_point_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3M.HalfTurn.halfTurn_fixes_point_iff

/--
info: ObeliskV3M.HalfTurn.halfTurn_fixes_point_iff (p : ObeliskV3M.HalfTurn.Place) :
  ObeliskV3M.HalfTurn.pos (ObeliskV3M.HalfTurn.halfTurn p) = ObeliskV3M.HalfTurn.pos p ↔ p.r = 0
-/
#guard_msgs in
#check ObeliskV3M.HalfTurn.halfTurn_fixes_point_iff

/--
info: 'ObeliskV3M.HalfTurn.cone_fibre_two' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3M.HalfTurn.cone_fibre_two

/--
info: ObeliskV3M.HalfTurn.cone_fibre_two (q : ℝ × ℝ × ℝ) (hq : q.1 ≠ 0 ∨ q.2.1 ≠ 0) :
  {y : ℝ × ℝ × ℝ |
        ObeliskV3M.HalfTurn.collapse ObeliskV3M.HalfTurn.flipE ObeliskV3M.HalfTurn.flipE_flipE y =
          ObeliskV3M.HalfTurn.collapse ObeliskV3M.HalfTurn.flipE ObeliskV3M.HalfTurn.flipE_flipE q}.encard =
    2
-/
#guard_msgs in
#check ObeliskV3M.HalfTurn.cone_fibre_two

/--
info: 'ObeliskV3M.HalfTurn.cone_fibre_one' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3M.HalfTurn.cone_fibre_one

/--
info: ObeliskV3M.HalfTurn.cone_fibre_one (q : ℝ × ℝ × ℝ) (hq : q.1 = 0 ∧ q.2.1 = 0) :
  {y : ℝ × ℝ × ℝ |
      ObeliskV3M.HalfTurn.collapse ObeliskV3M.HalfTurn.flipE ObeliskV3M.HalfTurn.flipE_flipE y =
        ObeliskV3M.HalfTurn.collapse ObeliskV3M.HalfTurn.flipE ObeliskV3M.HalfTurn.flipE_flipE q} =
    {q}
-/
#guard_msgs in
#check ObeliskV3M.HalfTurn.cone_fibre_one

/--
info: 'ObeliskV3M.HalfTurn.ring_by_ring' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3M.HalfTurn.ring_by_ring

/--
info: ObeliskV3M.HalfTurn.ring_by_ring.{u_1} {E : Type u_1} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (f : E → E)
  (hcomm : ∀ (g : E ≃ₗᵢ[ℝ] E) (v : E), f ((g : E → E) v) = (g : E → E) (f v)) (hnorm : ∀ (v : E), ‖f v‖ = ‖v‖) (v : E) :
  f v = v ∨ f v = -v
-/
#guard_msgs in
#check ObeliskV3M.HalfTurn.ring_by_ring

/--
info: def ObeliskV3M.HalfTurn.reading : Real.Angle → ObeliskV3M.HalfTurn.Place → ℝ :=
fun (φ : Real.Angle) (p : ObeliskV3M.HalfTurn.Place) => p.r * (p.θ - φ).cos
-/
#guard_msgs in
#print ObeliskV3M.HalfTurn.reading

/--
info: 'ObeliskV3M.HalfTurn.cos_sub_angle' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3M.HalfTurn.cos_sub_angle

/--
info: ObeliskV3M.HalfTurn.cos_sub_angle (a b : Real.Angle) : (a - b).cos = a.cos * b.cos + a.sin * b.sin
-/
#guard_msgs in
#check ObeliskV3M.HalfTurn.cos_sub_angle

/--
info: 'ObeliskV3M.HalfTurn.reading_eq_pos' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3M.HalfTurn.reading_eq_pos

/--
info: ObeliskV3M.HalfTurn.reading_eq_pos (φ : Real.Angle) (p : ObeliskV3M.HalfTurn.Place) :
  ObeliskV3M.HalfTurn.reading φ p = (ObeliskV3M.HalfTurn.pos p).1 * φ.cos + (ObeliskV3M.HalfTurn.pos p).2.1 * φ.sin
-/
#guard_msgs in
#check ObeliskV3M.HalfTurn.reading_eq_pos

/--
info: 'ObeliskV3M.HalfTurn.reading_halfTurn' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3M.HalfTurn.reading_halfTurn

/--
info: ObeliskV3M.HalfTurn.reading_halfTurn (φ : Real.Angle) (p : ObeliskV3M.HalfTurn.Place) :
  ObeliskV3M.HalfTurn.reading φ (ObeliskV3M.HalfTurn.halfTurn p) = -ObeliskV3M.HalfTurn.reading φ p ∧
    ObeliskV3M.HalfTurn.reading (φ + (↑Real.pi : Real.Angle)) p = -ObeliskV3M.HalfTurn.reading φ p ∧
      |ObeliskV3M.HalfTurn.reading φ (ObeliskV3M.HalfTurn.halfTurn p)| = |ObeliskV3M.HalfTurn.reading φ p|
-/
#guard_msgs in
#check ObeliskV3M.HalfTurn.reading_halfTurn

/--
info: def ObeliskV3M.HalfTurn.readingMoment.{u_1} : {ι : Type u_1} →
  [Fintype ι] → (ι → ℝ) → (ι → ObeliskV3M.HalfTurn.Place) → Real.Angle → ℕ → ℝ :=
fun {ι : Type u_1} [Fintype ι] (w : ι → ℝ) (pl : ι → ObeliskV3M.HalfTurn.Place) (φ : Real.Angle) (k : ℕ) =>
  ∑ i : ι, w i * ObeliskV3M.HalfTurn.reading φ (pl i) ^ k
-/
#guard_msgs in
#print ObeliskV3M.HalfTurn.readingMoment

/--
info: 'ObeliskV3M.HalfTurn.readingMoment_parity' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3M.HalfTurn.readingMoment_parity

/--
info: ObeliskV3M.HalfTurn.readingMoment_parity.{u_1} {ι : Type u_1} [Fintype ι] (w : ι → ℝ)
  (pl : ι → ObeliskV3M.HalfTurn.Place) (φ : Real.Angle) (k : ℕ) :
  ObeliskV3M.HalfTurn.readingMoment w (ObeliskV3M.HalfTurn.halfTurn ∘ pl) φ k =
      (-1) ^ k * ObeliskV3M.HalfTurn.readingMoment w pl φ k ∧
    ObeliskV3M.HalfTurn.readingMoment w pl (φ + (↑Real.pi : Real.Angle)) k =
      (-1) ^ k * ObeliskV3M.HalfTurn.readingMoment w pl φ k
-/
#guard_msgs in
#check ObeliskV3M.HalfTurn.readingMoment_parity

/--
info: 'ObeliskV3M.HalfTurn.signal_reverses_spread_kept' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3M.HalfTurn.signal_reverses_spread_kept

/--
info: ObeliskV3M.HalfTurn.signal_reverses_spread_kept.{u_1} {ι : Type u_1} [Fintype ι] (w : ι → ℝ)
  (pl : ι → ObeliskV3M.HalfTurn.Place) (φ : Real.Angle) :
  ObeliskV3M.HalfTurn.readingMoment w (ObeliskV3M.HalfTurn.halfTurn ∘ pl) φ 1 =
      -ObeliskV3M.HalfTurn.readingMoment w pl φ 1 ∧
    ObeliskV3M.HalfTurn.readingMoment w pl (φ + (↑Real.pi : Real.Angle)) 1 =
        -ObeliskV3M.HalfTurn.readingMoment w pl φ 1 ∧
      ObeliskV3M.HalfTurn.readingMoment w (ObeliskV3M.HalfTurn.halfTurn ∘ pl) φ 2 =
          ObeliskV3M.HalfTurn.readingMoment w pl φ 2 ∧
        ObeliskV3M.HalfTurn.readingMoment w pl (φ + (↑Real.pi : Real.Angle)) 2 =
          ObeliskV3M.HalfTurn.readingMoment w pl φ 2
-/
#guard_msgs in
#check ObeliskV3M.HalfTurn.signal_reverses_spread_kept

/--
info: def ObeliskV3M.HalfTurn.cosMoment.{u_1} : {ι : Type u_1} →
  [Fintype ι] → (ι → ℝ) → (ι → ObeliskV3M.HalfTurn.Place) → ℕ → ℝ :=
fun {ι : Type u_1} [Fintype ι] (w : ι → ℝ) (pl : ι → ObeliskV3M.HalfTurn.Place) (k : ℕ) =>
  ∑ i : ι, w i * (k • (pl i).θ).cos
-/
#guard_msgs in
#print ObeliskV3M.HalfTurn.cosMoment

/--
info: def ObeliskV3M.HalfTurn.sinMoment.{u_1} : {ι : Type u_1} →
  [Fintype ι] → (ι → ℝ) → (ι → ObeliskV3M.HalfTurn.Place) → ℕ → ℝ :=
fun {ι : Type u_1} [Fintype ι] (w : ι → ℝ) (pl : ι → ObeliskV3M.HalfTurn.Place) (k : ℕ) =>
  ∑ i : ι, w i * (k • (pl i).θ).sin
-/
#guard_msgs in
#print ObeliskV3M.HalfTurn.sinMoment

/--
info: 'ObeliskV3M.HalfTurn.nsmul_pi_cos_sin' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3M.HalfTurn.nsmul_pi_cos_sin

/--
info: ObeliskV3M.HalfTurn.nsmul_pi_cos_sin (k : ℕ) (a : Real.Angle) :
  (k • (a + (↑Real.pi : Real.Angle))).cos = (-1) ^ k * (k • a).cos ∧
    (k • (a + (↑Real.pi : Real.Angle))).sin = (-1) ^ k * (k • a).sin
-/
#guard_msgs in
#check ObeliskV3M.HalfTurn.nsmul_pi_cos_sin

/--
info: 'ObeliskV3M.HalfTurn.angularMoment_halfTurn' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3M.HalfTurn.angularMoment_halfTurn

/--
info: ObeliskV3M.HalfTurn.angularMoment_halfTurn.{u_1} {ι : Type u_1} [Fintype ι] (w : ι → ℝ)
  (pl : ι → ObeliskV3M.HalfTurn.Place) (k : ℕ) :
  ObeliskV3M.HalfTurn.cosMoment w (ObeliskV3M.HalfTurn.halfTurn ∘ pl) k =
      (-1) ^ k * ObeliskV3M.HalfTurn.cosMoment w pl k ∧
    ObeliskV3M.HalfTurn.sinMoment w (ObeliskV3M.HalfTurn.halfTurn ∘ pl) k =
      (-1) ^ k * ObeliskV3M.HalfTurn.sinMoment w pl k
-/
#guard_msgs in
#check ObeliskV3M.HalfTurn.angularMoment_halfTurn

/--
info: 'ObeliskV3M.HalfTurn.even_kept_odd_reversed' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3M.HalfTurn.even_kept_odd_reversed

/--
info: ObeliskV3M.HalfTurn.even_kept_odd_reversed.{u_1} {ι : Type u_1} [Fintype ι] (w : ι → ℝ)
  (pl : ι → ObeliskV3M.HalfTurn.Place) (k : ℕ) :
  (Even k →
      ObeliskV3M.HalfTurn.cosMoment w (ObeliskV3M.HalfTurn.halfTurn ∘ pl) k = ObeliskV3M.HalfTurn.cosMoment w pl k ∧
        ObeliskV3M.HalfTurn.sinMoment w (ObeliskV3M.HalfTurn.halfTurn ∘ pl) k = ObeliskV3M.HalfTurn.sinMoment w pl k) ∧
    (Odd k →
      ObeliskV3M.HalfTurn.cosMoment w (ObeliskV3M.HalfTurn.halfTurn ∘ pl) k = -ObeliskV3M.HalfTurn.cosMoment w pl k ∧
        ObeliskV3M.HalfTurn.sinMoment w (ObeliskV3M.HalfTurn.halfTurn ∘ pl) k = -ObeliskV3M.HalfTurn.sinMoment w pl k)
-/
#guard_msgs in
#check ObeliskV3M.HalfTurn.even_kept_odd_reversed

/--
info: 'ObeliskV3M.HalfTurn.odd_kept_iff_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3M.HalfTurn.odd_kept_iff_zero

/--
info: ObeliskV3M.HalfTurn.odd_kept_iff_zero.{u_1} {ι : Type u_1} [Fintype ι] (w : ι → ℝ) (pl : ι → ObeliskV3M.HalfTurn.Place)
  (k : ℕ) (hk : Odd k) :
  (ObeliskV3M.HalfTurn.cosMoment w (ObeliskV3M.HalfTurn.halfTurn ∘ pl) k = ObeliskV3M.HalfTurn.cosMoment w pl k ↔
      ObeliskV3M.HalfTurn.cosMoment w pl k = 0) ∧
    (ObeliskV3M.HalfTurn.sinMoment w (ObeliskV3M.HalfTurn.halfTurn ∘ pl) k = ObeliskV3M.HalfTurn.sinMoment w pl k ↔
      ObeliskV3M.HalfTurn.sinMoment w pl k = 0)
-/
#guard_msgs in
#check ObeliskV3M.HalfTurn.odd_kept_iff_zero

/--
info: def ObeliskV3M.HalfTurn.mixW.{u_1} : {ι : Type u_1} → (ι → ℝ) → ι ⊕ ι → ℝ :=
fun {ι : Type u_1} (w : ι → ℝ) => Sum.elim (fun (i : ι) => w i / 2) fun (i : ι) => w i / 2
-/
#guard_msgs in
#print ObeliskV3M.HalfTurn.mixW

/--
info: def ObeliskV3M.HalfTurn.mixPl.{u_1} : {ι : Type u_1} →
  (ι → ObeliskV3M.HalfTurn.Place) → ι ⊕ ι → ObeliskV3M.HalfTurn.Place :=
fun {ι : Type u_1} (pl : ι → ObeliskV3M.HalfTurn.Place) => Sum.elim pl (ObeliskV3M.HalfTurn.halfTurn ∘ pl)
-/
#guard_msgs in
#print ObeliskV3M.HalfTurn.mixPl

/--
info: 'ObeliskV3M.HalfTurn.mix_moments' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3M.HalfTurn.mix_moments

/--
info: ObeliskV3M.HalfTurn.mix_moments.{u_1} {ι : Type u_1} [Fintype ι] (w : ι → ℝ) (pl : ι → ObeliskV3M.HalfTurn.Place)
  (k : ℕ) :
  (ObeliskV3M.HalfTurn.cosMoment (ObeliskV3M.HalfTurn.mixW w) (ObeliskV3M.HalfTurn.mixPl pl) k =
      if Even k then ObeliskV3M.HalfTurn.cosMoment w pl k else 0) ∧
    ObeliskV3M.HalfTurn.sinMoment (ObeliskV3M.HalfTurn.mixW w) (ObeliskV3M.HalfTurn.mixPl pl) k =
      if Even k then ObeliskV3M.HalfTurn.sinMoment w pl k else 0
-/
#guard_msgs in
#check ObeliskV3M.HalfTurn.mix_moments

/--
info: 'ObeliskV3M.HalfTurn.mix_moments_eq_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3M.HalfTurn.mix_moments_eq_iff

/--
info: ObeliskV3M.HalfTurn.mix_moments_eq_iff.{u_1, u_2} {ι : Type u_1} [Fintype ι] {κ : Type u_2} [Fintype κ] (w : ι → ℝ)
  (pl : ι → ObeliskV3M.HalfTurn.Place) (w' : κ → ℝ) (pl' : κ → ObeliskV3M.HalfTurn.Place) :
  (∀ (k : ℕ),
      ObeliskV3M.HalfTurn.cosMoment (ObeliskV3M.HalfTurn.mixW w) (ObeliskV3M.HalfTurn.mixPl pl) k =
          ObeliskV3M.HalfTurn.cosMoment (ObeliskV3M.HalfTurn.mixW w') (ObeliskV3M.HalfTurn.mixPl pl') k ∧
        ObeliskV3M.HalfTurn.sinMoment (ObeliskV3M.HalfTurn.mixW w) (ObeliskV3M.HalfTurn.mixPl pl) k =
          ObeliskV3M.HalfTurn.sinMoment (ObeliskV3M.HalfTurn.mixW w') (ObeliskV3M.HalfTurn.mixPl pl') k) ↔
    ∀ (k : ℕ),
      Even k →
        ObeliskV3M.HalfTurn.cosMoment w pl k = ObeliskV3M.HalfTurn.cosMoment w' pl' k ∧
          ObeliskV3M.HalfTurn.sinMoment w pl k = ObeliskV3M.HalfTurn.sinMoment w' pl' k
-/
#guard_msgs in
#check ObeliskV3M.HalfTurn.mix_moments_eq_iff

/--
info: 'ObeliskV3M.HalfTurn.even_product_kept' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3M.HalfTurn.even_product_kept

/--
info: ObeliskV3M.HalfTurn.even_product_kept.{u_1} {ι : Type u_1} [Fintype ι] (w : ι → ℝ) (pl : ι → ObeliskV3M.HalfTurn.Place)
  (j k : ℕ) (hjk : Even (j + k)) :
  ObeliskV3M.HalfTurn.cosMoment w (ObeliskV3M.HalfTurn.halfTurn ∘ pl) j *
        ObeliskV3M.HalfTurn.cosMoment w (ObeliskV3M.HalfTurn.halfTurn ∘ pl) k =
      ObeliskV3M.HalfTurn.cosMoment w pl j * ObeliskV3M.HalfTurn.cosMoment w pl k ∧
    ObeliskV3M.HalfTurn.cosMoment w (ObeliskV3M.HalfTurn.halfTurn ∘ pl) j *
          ObeliskV3M.HalfTurn.sinMoment w (ObeliskV3M.HalfTurn.halfTurn ∘ pl) k =
        ObeliskV3M.HalfTurn.cosMoment w pl j * ObeliskV3M.HalfTurn.sinMoment w pl k ∧
      ObeliskV3M.HalfTurn.sinMoment w (ObeliskV3M.HalfTurn.halfTurn ∘ pl) j *
          ObeliskV3M.HalfTurn.sinMoment w (ObeliskV3M.HalfTurn.halfTurn ∘ pl) k =
        ObeliskV3M.HalfTurn.sinMoment w pl j * ObeliskV3M.HalfTurn.sinMoment w pl k
-/
#guard_msgs in
#check ObeliskV3M.HalfTurn.even_product_kept

/--
info: def ObeliskV3M.HalfTurn.halfTurnConfig.{u_1} : {ι : Type u_1} →
  (ι → ObeliskV3M.HalfTurn.Place) → ι → ObeliskV3M.HalfTurn.Place :=
fun {ι : Type u_1} (pl : ι → ObeliskV3M.HalfTurn.Place) => ObeliskV3M.HalfTurn.halfTurn ∘ pl
-/
#guard_msgs in
#print ObeliskV3M.HalfTurn.halfTurnConfig

/--
info: 'ObeliskV3M.HalfTurn.halfTurnConfig_involutive' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3M.HalfTurn.halfTurnConfig_involutive

/--
info: ObeliskV3M.HalfTurn.halfTurnConfig_involutive.{u_1} {ι : Type u_1} [Fintype ι] (pl : ι → ObeliskV3M.HalfTurn.Place) :
  ObeliskV3M.HalfTurn.halfTurnConfig (ObeliskV3M.HalfTurn.halfTurnConfig pl) = pl
-/
#guard_msgs in
#check ObeliskV3M.HalfTurn.halfTurnConfig_involutive

/--
info: 'ObeliskV3M.HalfTurn.evenMoments_survive' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3M.HalfTurn.evenMoments_survive

/--
info: ObeliskV3M.HalfTurn.evenMoments_survive.{u_1} {ι : Type u_1} [Fintype ι] (w : ι → ℝ) :
  ∃ (F : ObeliskV3M.HalfTurn.Collapsed ObeliskV3M.HalfTurn.halfTurnConfig ⋯ → ℕ → ℝ × ℝ),
    ∀ (pl : ι → ObeliskV3M.HalfTurn.Place),
      (fun (k : ℕ) => (ObeliskV3M.HalfTurn.cosMoment w pl (2 * k), ObeliskV3M.HalfTurn.sinMoment w pl (2 * k))) =
        F (ObeliskV3M.HalfTurn.collapse ObeliskV3M.HalfTurn.halfTurnConfig ⋯ pl)
-/
#guard_msgs in
#check ObeliskV3M.HalfTurn.evenMoments_survive

/--
info: 'ObeliskV3M.HalfTurn.oddMoment_survives_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3M.HalfTurn.oddMoment_survives_iff

/--
info: ObeliskV3M.HalfTurn.oddMoment_survives_iff.{u_1} {ι : Type u_1} [Fintype ι] (w : ι → ℝ) (k : ℕ) (hk : Odd k) :
  (∃ (F : ObeliskV3M.HalfTurn.Collapsed ObeliskV3M.HalfTurn.halfTurnConfig ⋯ → ℝ),
      ∀ (pl : ι → ObeliskV3M.HalfTurn.Place),
        ObeliskV3M.HalfTurn.cosMoment w pl k =
          F (ObeliskV3M.HalfTurn.collapse ObeliskV3M.HalfTurn.halfTurnConfig ⋯ pl)) ↔
    ∀ (pl : ι → ObeliskV3M.HalfTurn.Place), ObeliskV3M.HalfTurn.cosMoment w pl k = 0
-/
#guard_msgs in
#check ObeliskV3M.HalfTurn.oddMoment_survives_iff

/--
info: 'ObeliskV3M.HalfTurn.oddProducts_survive' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3M.HalfTurn.oddProducts_survive

/--
info: ObeliskV3M.HalfTurn.oddProducts_survive.{u_1} {ι : Type u_1} [Fintype ι] (w : ι → ℝ) :
  ∃ (F : ObeliskV3M.HalfTurn.Collapsed ObeliskV3M.HalfTurn.halfTurnConfig ⋯ → ℕ → ℕ → ℝ × ℝ × ℝ),
    ∀ (pl : ι → ObeliskV3M.HalfTurn.Place),
      (fun (j k : ℕ) =>
          (ObeliskV3M.HalfTurn.cosMoment w pl (2 * j + 1) * ObeliskV3M.HalfTurn.cosMoment w pl (2 * k + 1),
            ObeliskV3M.HalfTurn.cosMoment w pl (2 * j + 1) * ObeliskV3M.HalfTurn.sinMoment w pl (2 * k + 1),
            ObeliskV3M.HalfTurn.sinMoment w pl (2 * j + 1) * ObeliskV3M.HalfTurn.sinMoment w pl (2 * k + 1))) =
        F (ObeliskV3M.HalfTurn.collapse ObeliskV3M.HalfTurn.halfTurnConfig ⋯ pl)
-/
#guard_msgs in
#check ObeliskV3M.HalfTurn.oddProducts_survive

/--
info: 'ObeliskV3M.HalfTurn.odd_moments_common_sign' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3M.HalfTurn.odd_moments_common_sign

/--
info: ObeliskV3M.HalfTurn.odd_moments_common_sign.{u_1} {ι : Type u_1} [Fintype ι] (w : ι → ℝ)
  (pl pl' : ι → ObeliskV3M.HalfTurn.Place)
  (h :
    ObeliskV3M.HalfTurn.collapse ObeliskV3M.HalfTurn.halfTurnConfig ⋯ pl =
      ObeliskV3M.HalfTurn.collapse ObeliskV3M.HalfTurn.halfTurnConfig ⋯ pl') :
  ∃ (ε : ℝ),
    (ε = 1 ∨ ε = -1) ∧
      ∀ (k : ℕ),
        Odd k →
          ObeliskV3M.HalfTurn.cosMoment w pl' k = ε * ObeliskV3M.HalfTurn.cosMoment w pl k ∧
            ObeliskV3M.HalfTurn.sinMoment w pl' k = ε * ObeliskV3M.HalfTurn.sinMoment w pl k
-/
#guard_msgs in
#check ObeliskV3M.HalfTurn.odd_moments_common_sign

/--
info: def ObeliskV3M.HalfTurn.axialSpread.{u_1} : {ι : Type u_1} →
  [Fintype ι] → (ι → ℝ) → (ι → ObeliskV3M.HalfTurn.Place) → Real.Angle → ℝ :=
fun {ι : Type u_1} [Fintype ι] (w : ι → ℝ) (pl : ι → ObeliskV3M.HalfTurn.Place) (φ : Real.Angle) =>
  ∑ i : ι, w i * ((pl i).θ - φ).cos ^ 2
-/
#guard_msgs in
#print ObeliskV3M.HalfTurn.axialSpread

/--
info: 'ObeliskV3M.HalfTurn.axialSpread_symm' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3M.HalfTurn.axialSpread_symm

/--
info: ObeliskV3M.HalfTurn.axialSpread_symm.{u_1} {ι : Type u_1} [Fintype ι] (w : ι → ℝ) (pl : ι → ObeliskV3M.HalfTurn.Place)
  (φ : Real.Angle) :
  ObeliskV3M.HalfTurn.axialSpread w pl (φ + (↑Real.pi : Real.Angle)) = ObeliskV3M.HalfTurn.axialSpread w pl φ ∧
    ObeliskV3M.HalfTurn.axialSpread w (ObeliskV3M.HalfTurn.halfTurn ∘ pl) φ = ObeliskV3M.HalfTurn.axialSpread w pl φ
-/
#guard_msgs in
#check ObeliskV3M.HalfTurn.axialSpread_symm

/--
info: 'ObeliskV3M.HalfTurn.two_cos_sq_sub' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3M.HalfTurn.two_cos_sq_sub

/--
info: ObeliskV3M.HalfTurn.two_cos_sq_sub (a b : Real.Angle) :
  2 * (a - b).cos ^ 2 = 1 + (2 • a).cos * (2 • b).cos + (2 • a).sin * (2 • b).sin
-/
#guard_msgs in
#check ObeliskV3M.HalfTurn.two_cos_sq_sub

/--
info: 'ObeliskV3M.HalfTurn.axialSpread_formula' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3M.HalfTurn.axialSpread_formula

/--
info: ObeliskV3M.HalfTurn.axialSpread_formula.{u_1} {ι : Type u_1} [Fintype ι] (w : ι → ℝ)
  (pl : ι → ObeliskV3M.HalfTurn.Place) (φ : Real.Angle) :
  2 * ObeliskV3M.HalfTurn.axialSpread w pl φ =
    ∑ i : ι, w i + ObeliskV3M.HalfTurn.cosMoment w pl 2 * (2 • φ).cos +
      ObeliskV3M.HalfTurn.sinMoment w pl 2 * (2 • φ).sin
-/
#guard_msgs in
#check ObeliskV3M.HalfTurn.axialSpread_formula

/--
info: 'ObeliskV3M.HalfTurn.axialSpread_const' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3M.HalfTurn.axialSpread_const

/--
info: ObeliskV3M.HalfTurn.axialSpread_const.{u_1} {ι : Type u_1} [Fintype ι] (w : ι → ℝ) (pl : ι → ObeliskV3M.HalfTurn.Place)
  (hc : ObeliskV3M.HalfTurn.cosMoment w pl 2 = 0) (hs : ObeliskV3M.HalfTurn.sinMoment w pl 2 = 0) (φ ψ : Real.Angle) :
  ObeliskV3M.HalfTurn.axialSpread w pl φ = ObeliskV3M.HalfTurn.axialSpread w pl ψ
-/
#guard_msgs in
#check ObeliskV3M.HalfTurn.axialSpread_const

/--
info: 'ObeliskV3M.HalfTurn.angle_eq_of_cos_sin' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3M.HalfTurn.angle_eq_of_cos_sin

/--
info: ObeliskV3M.HalfTurn.angle_eq_of_cos_sin {a b : Real.Angle} (hc : a.cos = b.cos) (hs : a.sin = b.sin) : a = b
-/
#guard_msgs in
#check ObeliskV3M.HalfTurn.angle_eq_of_cos_sin

/--
info: 'ObeliskV3M.HalfTurn.axis_two_ends' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3M.HalfTurn.axis_two_ends

/--
info: ObeliskV3M.HalfTurn.axis_two_ends.{u_1} {ι : Type u_1} [Fintype ι] (w : ι → ℝ) (pl : ι → ObeliskV3M.HalfTurn.Place)
  (h : ObeliskV3M.HalfTurn.cosMoment w pl 2 ≠ 0 ∨ ObeliskV3M.HalfTurn.sinMoment w pl 2 ≠ 0) :
  ∃ (φ₀ : Real.Angle),
    (∀ (φ : Real.Angle), ObeliskV3M.HalfTurn.axialSpread w pl φ ≤ ObeliskV3M.HalfTurn.axialSpread w pl φ₀) ∧
      ∀ (φ : Real.Angle),
        ObeliskV3M.HalfTurn.axialSpread w pl φ = ObeliskV3M.HalfTurn.axialSpread w pl φ₀ ↔
          φ = φ₀ ∨ φ = φ₀ + (↑Real.pi : Real.Angle)
-/
#guard_msgs in
#check ObeliskV3M.HalfTurn.axis_two_ends

/--
info: 'ObeliskV3M.HalfTurn.circle_cosMoment_halfTurn' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3M.HalfTurn.circle_cosMoment_halfTurn

/--
info: ObeliskV3M.HalfTurn.circle_cosMoment_halfTurn (f : ℝ → ℝ) (hf : Function.Periodic f (2 * Real.pi)) (k : ℕ) :
  ∫ (x : ℝ) in 0..2 * Real.pi, f (x + Real.pi) * Real.cos ((↑k : ℝ) * x) =
    (-1) ^ k * ∫ (x : ℝ) in 0..2 * Real.pi, f x * Real.cos ((↑k : ℝ) * x)
-/
#guard_msgs in
#check ObeliskV3M.HalfTurn.circle_cosMoment_halfTurn

/--
info: def ObeliskV3M.HalfTurn.flipL : ℝ × ℝ × ℝ →L[ℝ] ℝ × ℝ × ℝ :=
(-ContinuousLinearMap.id ℝ ℝ).prodMap ((-ContinuousLinearMap.id ℝ ℝ).prodMap (ContinuousLinearMap.id ℝ ℝ))
-/
#guard_msgs in
#print ObeliskV3M.HalfTurn.flipL

/--
info: 'ObeliskV3M.HalfTurn.flipL_apply' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3M.HalfTurn.flipL_apply

/--
info: ObeliskV3M.HalfTurn.flipL_apply (q : ℝ × ℝ × ℝ) :
  (ObeliskV3M.HalfTurn.flipL : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ) q = ObeliskV3M.HalfTurn.flipE q
-/
#guard_msgs in
#check ObeliskV3M.HalfTurn.flipL_apply

/--
info: 'ObeliskV3M.HalfTurn.gradient_halfTurn' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3M.HalfTurn.gradient_halfTurn

/--
info: ObeliskV3M.HalfTurn.gradient_halfTurn (F : ℝ × ℝ × ℝ → ℝ) (F' : ℝ × ℝ × ℝ →L[ℝ] ℝ) (q : ℝ × ℝ × ℝ)
  (h : HasFDerivAt F F' (ObeliskV3M.HalfTurn.flipE q)) :
  HasFDerivAt (F ∘ ObeliskV3M.HalfTurn.flipE) (F' ∘SL ObeliskV3M.HalfTurn.flipL) q
-/
#guard_msgs in
#check ObeliskV3M.HalfTurn.gradient_halfTurn

/--
info: 'ObeliskV3M.HalfTurn.gradient_flat_reversed_height_kept' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3M.HalfTurn.gradient_flat_reversed_height_kept

/--
info: ObeliskV3M.HalfTurn.gradient_flat_reversed_height_kept (F' : ℝ × ℝ × ℝ →L[ℝ] ℝ) (v₁ v₂ t : ℝ) :
  (F' ∘SL ObeliskV3M.HalfTurn.flipL : ℝ × ℝ × ℝ → ℝ) (v₁, v₂, 0) = -(F' : ℝ × ℝ × ℝ → ℝ) (v₁, v₂, 0) ∧
    (F' ∘SL ObeliskV3M.HalfTurn.flipL : ℝ × ℝ × ℝ → ℝ) (0, 0, t) = (F' : ℝ × ℝ × ℝ → ℝ) (0, 0, t)
-/
#guard_msgs in
#check ObeliskV3M.HalfTurn.gradient_flat_reversed_height_kept

/--
info: 'ObeliskV3M.HalfTurn.pair_split' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3M.HalfTurn.pair_split

/--
info: ObeliskV3M.HalfTurn.pair_split (p q : ℝ) (hp : 0 ≤ p) (hq : 0 ≤ q) (hpq : 0 < p + q) :
  p.negMulLog + q.negMulLog = (p + q).negMulLog + (p + q) * Real.binEntropy (p / (p + q))
-/
#guard_msgs in
#check ObeliskV3M.HalfTurn.pair_split

/--
info: 'ObeliskV3M.HalfTurn.pair_erased_le_eq_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3M.HalfTurn.pair_erased_le_eq_iff

/--
info: ObeliskV3M.HalfTurn.pair_erased_le_eq_iff (p q : ℝ) (hpq : 0 < p + q) :
  (p + q) * Real.binEntropy (p / (p + q)) ≤ (p + q) * Real.log 2 ∧
    ((p + q) * Real.binEntropy (p / (p + q)) = (p + q) * Real.log 2 ↔ p = q)
-/
#guard_msgs in
#check ObeliskV3M.HalfTurn.pair_erased_le_eq_iff

/--
info: 'ObeliskV3M.HalfTurn.pair_erased_zero_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3M.HalfTurn.pair_erased_zero_iff

/--
info: ObeliskV3M.HalfTurn.pair_erased_zero_iff (p q : ℝ) (hpq : 0 < p + q) :
  (p + q) * Real.binEntropy (p / (p + q)) = 0 ↔ p = 0 ∨ q = 0
-/
#guard_msgs in
#check ObeliskV3M.HalfTurn.pair_erased_zero_iff

/--
info: 'ObeliskV3M.HalfTurn.pair_erased_tilt' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3M.HalfTurn.pair_erased_tilt

/--
info: ObeliskV3M.HalfTurn.pair_erased_tilt (p q : ℝ) (hpq : 0 < p + q) (s : ℝ) :
  p / (p + q) = (1 + (p - q) / (p + q)) / 2 ∧ Real.binEntropy ((1 + -s) / 2) = Real.binEntropy ((1 + s) / 2)
-/
#guard_msgs in
#check ObeliskV3M.HalfTurn.pair_erased_tilt

/-! ## `ObeliskV6/Analysis/V3/HilbertStructure.lean` -/

/--
info: def ObeliskV3M.HilbertStructure.nsq.{u_1} : {n : Type u_1} → [Fintype n] → (n → ℂ) → ℝ :=
fun {n : Type u_1} [Fintype n] (v : n → ℂ) => ∑ i : n, ‖v i‖ ^ 2
-/
#guard_msgs in
#print ObeliskV3M.HilbertStructure.nsq

/--
info: 'ObeliskV3M.HilbertStructure.star_dot_self' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3M.HilbertStructure.star_dot_self

/--
info: ObeliskV3M.HilbertStructure.star_dot_self.{u_1} {n : Type u_1} [Fintype n] (v : n → ℂ) :
  star v ⬝ᵥ v = (↑(ObeliskV3M.HilbertStructure.nsq v) : ℂ)
-/
#guard_msgs in
#check ObeliskV3M.HilbertStructure.star_dot_self

/--
info: 'ObeliskV3M.HilbertStructure.nsq_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3M.HilbertStructure.nsq_nonneg

/--
info: ObeliskV3M.HilbertStructure.nsq_nonneg.{u_1} {n : Type u_1} [Fintype n] (v : n → ℂ) :
  0 ≤ ObeliskV3M.HilbertStructure.nsq v
-/
#guard_msgs in
#check ObeliskV3M.HilbertStructure.nsq_nonneg

/--
info: 'ObeliskV3M.HilbertStructure.nsq_elim' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3M.HilbertStructure.nsq_elim

/--
info: ObeliskV3M.HilbertStructure.nsq_elim.{u_1, u_2} {T : Type u_1} {m : Type u_2} [Fintype T] [Fintype m] (x : T → ℂ)
  (a : m → ℂ) :
  ObeliskV3M.HilbertStructure.nsq (Sum.elim x a) = ObeliskV3M.HilbertStructure.nsq x + ObeliskV3M.HilbertStructure.nsq a
-/
#guard_msgs in
#check ObeliskV3M.HilbertStructure.nsq_elim

/--
info: 'ObeliskV3M.HilbertStructure.star_elim' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3M.HilbertStructure.star_elim

/--
info: ObeliskV3M.HilbertStructure.star_elim.{u_1, u_2} {T : Type u_1} {m : Type u_2} (x : T → ℂ) (a : m → ℂ) :
  star (Sum.elim x a) = Sum.elim (star x) (star a)
-/
#guard_msgs in
#check ObeliskV3M.HilbertStructure.star_elim

/--
info: 'ObeliskV3M.HilbertStructure.inner_mulVec' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3M.HilbertStructure.inner_mulVec

/--
info: ObeliskV3M.HilbertStructure.inner_mulVec.{u_1, u_2} {T : Type u_1} {m : Type u_2} [Fintype T] [Fintype m]
  (B : Matrix T m ℂ) (c e : m → ℂ) : star (B.mulVec c) ⬝ᵥ B.mulVec e = star c ⬝ᵥ (B.conjTranspose * B).mulVec e
-/
#guard_msgs in
#check ObeliskV3M.HilbertStructure.inner_mulVec

/--
info: 'ObeliskV3M.HilbertStructure.readout_decode' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3M.HilbertStructure.readout_decode

/--
info: ObeliskV3M.HilbertStructure.readout_decode.{u_1, u_2} {T : Type u_1} {m : Type u_2} [Fintype T] [Fintype m]
  (d : ObeliskV3M.PolarBridge.PolarData T m) (a : m → ℂ) (ha : d.Pc.mulVec a = a) :
  d.Q.conjTranspose.mulVec (d.Q.mulVec a) = a ∧ d.B.conjTranspose.mulVec (d.Q.mulVec a) = d.S.mulVec a
-/
#guard_msgs in
#check ObeliskV3M.HilbertStructure.readout_decode

/--
info: 'ObeliskV3M.HilbertStructure.sector_norms' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3M.HilbertStructure.sector_norms

/--
info: ObeliskV3M.HilbertStructure.sector_norms.{u_1, u_2} {T : Type u_1} {m : Type u_2} [Fintype T] [Fintype m]
  (Q : Matrix T m ℂ) (a : m → ℂ) (ha : (Q.conjTranspose * Q).mulVec a = a) :
  ObeliskV3M.HilbertStructure.nsq (Q.mulVec a) = ObeliskV3M.HilbertStructure.nsq a ∧
    ObeliskV3M.HilbertStructure.nsq (Sum.elim (Q.mulVec a) a) = 2 * ObeliskV3M.HilbertStructure.nsq a
-/
#guard_msgs in
#check ObeliskV3M.HilbertStructure.sector_norms

/--
info: 'ObeliskV3M.HilbertStructure.sector_ratio' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3M.HilbertStructure.sector_ratio

/--
info: ObeliskV3M.HilbertStructure.sector_ratio.{u_1, u_2} {T : Type u_1} {m : Type u_2} [Fintype T] [Fintype m]
  (Q : Matrix T m ℂ) (a : m → ℂ) (ha : (Q.conjTranspose * Q).mulVec a = a)
  (ha0 : ObeliskV3M.HilbertStructure.nsq a ≠ 0) :
  ObeliskV3M.HilbertStructure.nsq (Q.mulVec a) / ObeliskV3M.HilbertStructure.nsq (Sum.elim (Q.mulVec a) a) = 1 / 2
-/
#guard_msgs in
#check ObeliskV3M.HilbertStructure.sector_ratio

/--
info: 'ObeliskV3M.HilbertStructure.sector_cos' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3M.HilbertStructure.sector_cos

/--
info: ObeliskV3M.HilbertStructure.sector_cos.{u_1, u_2} {T : Type u_1} {m : Type u_2} [Fintype T] [Fintype m]
  (Q : Matrix T m ℂ) (a : m → ℂ) (ha : (Q.conjTranspose * Q).mulVec a = a)
  (ha0 : 0 < ObeliskV3M.HilbertStructure.nsq a) :
  (star (Sum.elim (Q.mulVec a) a) ⬝ᵥ Sum.elim 0 a).re /
      (√(ObeliskV3M.HilbertStructure.nsq (Sum.elim (Q.mulVec a) a)) *
        √(ObeliskV3M.HilbertStructure.nsq (Sum.elim 0 a))) =
    1 / √2
-/
#guard_msgs in
#check ObeliskV3M.HilbertStructure.sector_cos

/--
info: 'ObeliskV3M.HilbertStructure.whitened_quadratic' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3M.HilbertStructure.whitened_quadratic

/--
info: ObeliskV3M.HilbertStructure.whitened_quadratic.{u_3} {n : Type u_3} [Fintype n] (A Sp : Matrix n n ℂ) (a : n → ℂ) :
  star (Sp.mulVec a) ⬝ᵥ A.mulVec (Sp.mulVec a) = star a ⬝ᵥ (Sp.conjTranspose * A * Sp).mulVec a
-/
#guard_msgs in
#check ObeliskV3M.HilbertStructure.whitened_quadratic

/--
info: 'ObeliskV3M.HilbertStructure.whitened_psd' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3M.HilbertStructure.whitened_psd

/--
info: ObeliskV3M.HilbertStructure.whitened_psd.{u_3} {n : Type u_3} [Fintype n] {A : Matrix n n ℂ} (hA : A.PosSemidef)
  (Sp : Matrix n n ℂ) : (Sp.conjTranspose * A * Sp).PosSemidef
-/
#guard_msgs in
#check ObeliskV3M.HilbertStructure.whitened_psd

/--
info: 'ObeliskV3M.HilbertStructure.whitened_psd_herm' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3M.HilbertStructure.whitened_psd_herm

/--
info: ObeliskV3M.HilbertStructure.whitened_psd_herm.{u_3} {n : Type u_3} [Fintype n] {A : Matrix n n ℂ} (hA : A.PosSemidef)
  {Sp : Matrix n n ℂ} (hSp : Sp.conjTranspose = Sp) : (Sp * A * Sp).PosSemidef
-/
#guard_msgs in
#check ObeliskV3M.HilbertStructure.whitened_psd_herm

/--
info: def ObeliskV3M.HilbertStructure.risk : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ :=
fun (d D τsq E α : ℝ) => d * τsq + (1 - α) ^ 2 * E + α ^ 2 * (D - d) * τsq
-/
#guard_msgs in
#print ObeliskV3M.HilbertStructure.risk

/--
info: 'ObeliskV3M.HilbertStructure.hard_lt_full_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3M.HilbertStructure.hard_lt_full_iff

/--
info: ObeliskV3M.HilbertStructure.hard_lt_full_iff (d D τsq E : ℝ) :
  ObeliskV3M.HilbertStructure.risk d D τsq E 0 < ObeliskV3M.HilbertStructure.risk d D τsq E 1 ↔ E < (D - d) * τsq
-/
#guard_msgs in
#check ObeliskV3M.HilbertStructure.hard_lt_full_iff

/--
info: def ObeliskV3M.HilbertStructure.alphaStar : ℝ → ℝ → ℝ → ℝ → ℝ :=
fun (d D τsq E : ℝ) => E / (E + (D - d) * τsq)
-/
#guard_msgs in
#print ObeliskV3M.HilbertStructure.alphaStar

/--
info: 'ObeliskV3M.HilbertStructure.risk_sub_alphaStar' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3M.HilbertStructure.risk_sub_alphaStar

/--
info: ObeliskV3M.HilbertStructure.risk_sub_alphaStar {d D τsq E : ℝ} (hsum : E + (D - d) * τsq ≠ 0) (α : ℝ) :
  ObeliskV3M.HilbertStructure.risk d D τsq E α -
      ObeliskV3M.HilbertStructure.risk d D τsq E (ObeliskV3M.HilbertStructure.alphaStar d D τsq E) =
    (E + (D - d) * τsq) * (α - ObeliskV3M.HilbertStructure.alphaStar d D τsq E) ^ 2
-/
#guard_msgs in
#check ObeliskV3M.HilbertStructure.risk_sub_alphaStar

/--
info: 'ObeliskV3M.HilbertStructure.sum_pos' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3M.HilbertStructure.sum_pos

/--
info: ObeliskV3M.HilbertStructure.sum_pos {d D τsq E : ℝ} (hτ : 0 < τsq) (hE : 0 < E) (hDd : d < D) : 0 < E + (D - d) * τsq
-/
#guard_msgs in
#check ObeliskV3M.HilbertStructure.sum_pos

/--
info: 'ObeliskV3M.HilbertStructure.alphaStar_mem' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3M.HilbertStructure.alphaStar_mem

/--
info: ObeliskV3M.HilbertStructure.alphaStar_mem {d D τsq E : ℝ} (hτ : 0 < τsq) (hE : 0 < E) (hDd : d < D) :
  0 < ObeliskV3M.HilbertStructure.alphaStar d D τsq E ∧ ObeliskV3M.HilbertStructure.alphaStar d D τsq E < 1
-/
#guard_msgs in
#check ObeliskV3M.HilbertStructure.alphaStar_mem

/--
info: 'ObeliskV3M.HilbertStructure.alphaStar_optimal' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3M.HilbertStructure.alphaStar_optimal

/--
info: ObeliskV3M.HilbertStructure.alphaStar_optimal {d D τsq E : ℝ} (hτ : 0 < τsq) (hE : 0 < E) (hDd : d < D) (α : ℝ) :
  ObeliskV3M.HilbertStructure.risk d D τsq E (ObeliskV3M.HilbertStructure.alphaStar d D τsq E) ≤
    ObeliskV3M.HilbertStructure.risk d D τsq E α
-/
#guard_msgs in
#check ObeliskV3M.HilbertStructure.alphaStar_optimal

/--
info: 'ObeliskV3M.HilbertStructure.alphaStar_unique' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3M.HilbertStructure.alphaStar_unique

/--
info: ObeliskV3M.HilbertStructure.alphaStar_unique {d D τsq E : ℝ} (hτ : 0 < τsq) (hE : 0 < E) (hDd : d < D) (α : ℝ)
  (h :
    ObeliskV3M.HilbertStructure.risk d D τsq E α =
      ObeliskV3M.HilbertStructure.risk d D τsq E (ObeliskV3M.HilbertStructure.alphaStar d D τsq E)) :
  α = ObeliskV3M.HilbertStructure.alphaStar d D τsq E
-/
#guard_msgs in
#check ObeliskV3M.HilbertStructure.alphaStar_unique

/--
info: 'ObeliskV3M.HilbertStructure.alphaStar_strict' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3M.HilbertStructure.alphaStar_strict

/--
info: ObeliskV3M.HilbertStructure.alphaStar_strict {d D τsq E : ℝ} (hτ : 0 < τsq) (hE : 0 < E) (hDd : d < D) :
  ObeliskV3M.HilbertStructure.risk d D τsq E (ObeliskV3M.HilbertStructure.alphaStar d D τsq E) <
      ObeliskV3M.HilbertStructure.risk d D τsq E 0 ∧
    ObeliskV3M.HilbertStructure.risk d D τsq E (ObeliskV3M.HilbertStructure.alphaStar d D τsq E) <
      ObeliskV3M.HilbertStructure.risk d D τsq E 1
-/
#guard_msgs in
#check ObeliskV3M.HilbertStructure.alphaStar_strict

/-! ## `ObeliskV6/Analysis/V3/HysteresisRegulator.lean` -/

/--
info: def ObeliskV3M.HysteresisRegulator.jac : ℝ → ℝ → ℝ → Matrix (Fin 2) (Fin 2) ℝ :=
fun (a b k : ℝ) => !![-a, b; -k, 0]
-/
#guard_msgs in
#print ObeliskV3M.HysteresisRegulator.jac

/--
info: 'ObeliskV3M.HysteresisRegulator.equilibrium_unique' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3M.HysteresisRegulator.equilibrium_unique

/--
info: ObeliskV3M.HysteresisRegulator.equilibrium_unique (a b k d r y z : ℝ) (hb : b ≠ 0) (hk : k ≠ 0) :
  -a * y + b * z + d = 0 ∧ k * (r - y) = 0 ↔ y = r ∧ z = (a * r - d) / b
-/
#guard_msgs in
#check ObeliskV3M.HysteresisRegulator.equilibrium_unique

/--
info: 'ObeliskV3M.HysteresisRegulator.charpoly' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3M.HysteresisRegulator.charpoly

/--
info: ObeliskV3M.HysteresisRegulator.charpoly (a b k lam : ℝ) :
  (lam • 1 - ObeliskV3M.HysteresisRegulator.jac a b k).det = lam ^ 2 + a * lam + b * k
-/
#guard_msgs in
#check ObeliskV3M.HysteresisRegulator.charpoly

/--
info: 'ObeliskV3M.HysteresisRegulator.quad_root_neg_re' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3M.HysteresisRegulator.quad_root_neg_re

/--
info: ObeliskV3M.HysteresisRegulator.quad_root_neg_re (a q : ℝ) (ha : 0 < a) (hq : 0 < q) (z : ℂ)
  (hz : z ^ 2 + (↑a : ℂ) * z + (↑q : ℂ) = 0) : z.re < 0
-/
#guard_msgs in
#check ObeliskV3M.HysteresisRegulator.quad_root_neg_re

/--
info: 'ObeliskV3M.HysteresisRegulator.origin_patch_det' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3M.HysteresisRegulator.origin_patch_det

/--
info: ObeliskV3M.HysteresisRegulator.origin_patch_det (w : ℝ) : !![-1, w; w, -1].det = 1 - w ^ 2
-/
#guard_msgs in
#check ObeliskV3M.HysteresisRegulator.origin_patch_det

/--
info: 'ObeliskV3M.HysteresisRegulator.origin_patch_det_neg' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3M.HysteresisRegulator.origin_patch_det_neg

/--
info: ObeliskV3M.HysteresisRegulator.origin_patch_det_neg (w : ℝ) (hw : 1 < w) : !![-1, w; w, -1].det < 0
-/
#guard_msgs in
#check ObeliskV3M.HysteresisRegulator.origin_patch_det_neg

/-! ## `ObeliskV6/Analysis/V3/Landing.lean` -/

/--
info: @[reducible] def ObeliskV3M.Landing.W : Type → Type :=
fun (Θ : Type) => ObeliskV3.Pt ℝ Θ →₀ ℝ
-/
#guard_msgs in
#print ObeliskV3M.Landing.W

/--
info: def ObeliskV3M.Landing.IsCellWeighting : {Θ : Type} → ObeliskV3M.Landing.W Θ → Prop :=
fun {Θ : Type} (w : ObeliskV3M.Landing.W Θ) => ∀ p ∈ w.support, ObeliskV3.IsCell p
-/
#guard_msgs in
#print ObeliskV3M.Landing.IsCellWeighting

/--
info: def ObeliskV3M.Landing.landR : {Θ : Type} → ObeliskV3M.Landing.W Θ →ₗ[ℝ] ObeliskV3M.Landing.W Θ :=
fun {Θ : Type} => Finsupp.lmapDomain ℝ ℝ ObeliskV3.radialSetpoint
-/
#guard_msgs in
#print ObeliskV3M.Landing.landR

/--
info: def ObeliskV3M.Landing.landV : {Θ : Type} → ObeliskV3M.Landing.W Θ →ₗ[ℝ] ObeliskV3M.Landing.W Θ :=
fun {Θ : Type} => Finsupp.lmapDomain ℝ ℝ ObeliskV3.verticalSetpoint
-/
#guard_msgs in
#print ObeliskV3M.Landing.landV

/--
info: def ObeliskV3M.Landing.landBoth : {Θ : Type} →
  ObeliskV3M.Landing.W Θ →ₗ[ℝ] ObeliskV3M.Landing.W Θ × ObeliskV3M.Landing.W Θ :=
fun {Θ : Type} => ObeliskV3M.Landing.landR.prod ObeliskV3M.Landing.landV
-/
#guard_msgs in
#print ObeliskV3M.Landing.landBoth

/--
info: def ObeliskV3M.Landing.landPair : {Θ : Type} → ObeliskV3M.Landing.W Θ →ₗ[ℝ] ObeliskV3.Pt ℝ Θ × ObeliskV3.Pt ℝ Θ →₀ ℝ :=
fun {Θ : Type} =>
  Finsupp.lmapDomain ℝ ℝ fun (p : ObeliskV3.Pt ℝ Θ) => (ObeliskV3.radialSetpoint p, ObeliskV3.verticalSetpoint p)
-/
#guard_msgs in
#print ObeliskV3M.Landing.landPair

/--
info: 'ObeliskV3M.Landing.landR_apply' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3M.Landing.landR_apply

/--
info: ObeliskV3M.Landing.landR_apply {Θ : Type} (w : ObeliskV3M.Landing.W Θ) :
  (ObeliskV3M.Landing.landR : ObeliskV3M.Landing.W Θ → ObeliskV3M.Landing.W Θ) w =
    Finsupp.mapDomain ObeliskV3.radialSetpoint w
-/
#guard_msgs in
#check ObeliskV3M.Landing.landR_apply

/--
info: 'ObeliskV3M.Landing.landV_apply' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3M.Landing.landV_apply

/--
info: ObeliskV3M.Landing.landV_apply {Θ : Type} (w : ObeliskV3M.Landing.W Θ) :
  (ObeliskV3M.Landing.landV : ObeliskV3M.Landing.W Θ → ObeliskV3M.Landing.W Θ) w =
    Finsupp.mapDomain ObeliskV3.verticalSetpoint w
-/
#guard_msgs in
#check ObeliskV3M.Landing.landV_apply

/--
info: 'ObeliskV3M.Landing.landR_single' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3M.Landing.landR_single

/--
info: ObeliskV3M.Landing.landR_single {Θ : Type} (p : ObeliskV3.Pt ℝ Θ) (a : ℝ) :
  ((ObeliskV3M.Landing.landR : ObeliskV3M.Landing.W Θ → ObeliskV3M.Landing.W Θ) fun₀ | p => a) =
    fun₀ | ObeliskV3.radialSetpoint p => a
-/
#guard_msgs in
#check ObeliskV3M.Landing.landR_single

/--
info: 'ObeliskV3M.Landing.landV_single' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3M.Landing.landV_single

/--
info: ObeliskV3M.Landing.landV_single {Θ : Type} (p : ObeliskV3.Pt ℝ Θ) (a : ℝ) :
  ((ObeliskV3M.Landing.landV : ObeliskV3M.Landing.W Θ → ObeliskV3M.Landing.W Θ) fun₀ | p => a) =
    fun₀ | ObeliskV3.verticalSetpoint p => a
-/
#guard_msgs in
#check ObeliskV3M.Landing.landV_single

/--
info: 'ObeliskV3M.Landing.land_on_surface' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3M.Landing.land_on_surface

/--
info: ObeliskV3M.Landing.land_on_surface {Θ : Type} (w : ObeliskV3M.Landing.W Θ) (hw : ObeliskV3M.Landing.IsCellWeighting w) :
  (∀ x ∈ ((ObeliskV3M.Landing.landR : ObeliskV3M.Landing.W Θ → ObeliskV3M.Landing.W Θ) w).support,
      ObeliskV3.OnConicalSurface x) ∧
    ∀ x ∈ ((ObeliskV3M.Landing.landV : ObeliskV3M.Landing.W Θ → ObeliskV3M.Landing.W Θ) w).support,
      ObeliskV3.OnConicalSurface x
-/
#guard_msgs in
#check ObeliskV3M.Landing.land_on_surface

/--
info: 'ObeliskV3M.Landing.land_fixes_surface' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3M.Landing.land_fixes_surface

/--
info: ObeliskV3M.Landing.land_fixes_surface {Θ : Type} (w : ObeliskV3M.Landing.W Θ)
  (hw : ∀ p ∈ w.support, ObeliskV3.departure p = 0) :
  (ObeliskV3M.Landing.landR : ObeliskV3M.Landing.W Θ → ObeliskV3M.Landing.W Θ) w = w ∧
    (ObeliskV3M.Landing.landV : ObeliskV3M.Landing.W Θ → ObeliskV3M.Landing.W Θ) w = w
-/
#guard_msgs in
#check ObeliskV3M.Landing.land_fixes_surface

/--
info: def ObeliskV3M.Landing.angleProfile : {Θ : Type} → ObeliskV3M.Landing.W Θ → Θ →₀ ℝ :=
fun {Θ : Type} (w : ObeliskV3M.Landing.W Θ) => Finsupp.mapDomain ObeliskV3.Pt.θ w
-/
#guard_msgs in
#print ObeliskV3M.Landing.angleProfile

/--
info: def ObeliskV3M.Landing.heightProfile : {Θ : Type} → ObeliskV3M.Landing.W Θ → ℝ →₀ ℝ :=
fun {Θ : Type} (w : ObeliskV3M.Landing.W Θ) => Finsupp.mapDomain ObeliskV3.Pt.h w
-/
#guard_msgs in
#print ObeliskV3M.Landing.heightProfile

/--
info: def ObeliskV3M.Landing.radiusProfile : {Θ : Type} → ObeliskV3M.Landing.W Θ → ℝ →₀ ℝ :=
fun {Θ : Type} (w : ObeliskV3M.Landing.W Θ) => Finsupp.mapDomain ObeliskV3.Pt.r w
-/
#guard_msgs in
#print ObeliskV3M.Landing.radiusProfile

/--
info: def ObeliskV3M.Landing.mass : {Θ : Type} → ObeliskV3M.Landing.W Θ → ℝ :=
fun {Θ : Type} (w : ObeliskV3M.Landing.W Θ) => Finsupp.sum w fun (x : ObeliskV3.Pt ℝ Θ) (a : ℝ) => a
-/
#guard_msgs in
#print ObeliskV3M.Landing.mass

/--
info: def ObeliskV3M.Landing.angleHeight : {Θ : Type} → ObeliskV3M.Landing.W Θ →ₗ[ℝ] Θ × ℝ →₀ ℝ :=
fun {Θ : Type} => Finsupp.lmapDomain ℝ ℝ fun (p : ObeliskV3.Pt ℝ Θ) => (p.θ, p.h)
-/
#guard_msgs in
#print ObeliskV3M.Landing.angleHeight

/--
info: def ObeliskV3M.Landing.angleRadius : {Θ : Type} → ObeliskV3M.Landing.W Θ →ₗ[ℝ] Θ × ℝ →₀ ℝ :=
fun {Θ : Type} => Finsupp.lmapDomain ℝ ℝ fun (p : ObeliskV3.Pt ℝ Θ) => (p.θ, p.r)
-/
#guard_msgs in
#print ObeliskV3M.Landing.angleRadius

/--
info: 'ObeliskV3M.Landing.angleProfile_land' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3M.Landing.angleProfile_land

/--
info: ObeliskV3M.Landing.angleProfile_land {Θ : Type} (w : ObeliskV3M.Landing.W Θ) :
  ObeliskV3M.Landing.angleProfile ((ObeliskV3M.Landing.landR : ObeliskV3M.Landing.W Θ → ObeliskV3M.Landing.W Θ) w) =
      ObeliskV3M.Landing.angleProfile w ∧
    ObeliskV3M.Landing.angleProfile ((ObeliskV3M.Landing.landV : ObeliskV3M.Landing.W Θ → ObeliskV3M.Landing.W Θ) w) =
      ObeliskV3M.Landing.angleProfile w
-/
#guard_msgs in
#check ObeliskV3M.Landing.angleProfile_land

/--
info: 'ObeliskV3M.Landing.mass_land' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3M.Landing.mass_land

/--
info: ObeliskV3M.Landing.mass_land {Θ : Type} (w : ObeliskV3M.Landing.W Θ) :
  ObeliskV3M.Landing.mass ((ObeliskV3M.Landing.landR : ObeliskV3M.Landing.W Θ → ObeliskV3M.Landing.W Θ) w) =
      ObeliskV3M.Landing.mass w ∧
    ObeliskV3M.Landing.mass ((ObeliskV3M.Landing.landV : ObeliskV3M.Landing.W Θ → ObeliskV3M.Landing.W Θ) w) =
      ObeliskV3M.Landing.mass w
-/
#guard_msgs in
#check ObeliskV3M.Landing.mass_land

/--
info: 'ObeliskV3M.Landing.heightProfile_landR' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3M.Landing.heightProfile_landR

/--
info: ObeliskV3M.Landing.heightProfile_landR {Θ : Type} (w : ObeliskV3M.Landing.W Θ) :
  ObeliskV3M.Landing.heightProfile ((ObeliskV3M.Landing.landR : ObeliskV3M.Landing.W Θ → ObeliskV3M.Landing.W Θ) w) =
    ObeliskV3M.Landing.heightProfile w
-/
#guard_msgs in
#check ObeliskV3M.Landing.heightProfile_landR

/--
info: 'ObeliskV3M.Landing.profiles_landV' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3M.Landing.profiles_landV

/--
info: ObeliskV3M.Landing.profiles_landV {Θ : Type} (w : ObeliskV3M.Landing.W Θ) :
  ObeliskV3M.Landing.radiusProfile ((ObeliskV3M.Landing.landV : ObeliskV3M.Landing.W Θ → ObeliskV3M.Landing.W Θ) w) =
      ObeliskV3M.Landing.radiusProfile w ∧
    ObeliskV3M.Landing.heightProfile ((ObeliskV3M.Landing.landV : ObeliskV3M.Landing.W Θ → ObeliskV3M.Landing.W Θ) w) =
      Finsupp.mapDomain (fun (r : ℝ) => 1 - r) (ObeliskV3M.Landing.radiusProfile w)
-/
#guard_msgs in
#check ObeliskV3M.Landing.profiles_landV

/--
info: 'ObeliskV3M.Landing.setpoints_share_angle' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3M.Landing.setpoints_share_angle

/--
info: ObeliskV3M.Landing.setpoints_share_angle {Θ : Type} (p : ObeliskV3.Pt ℝ Θ) :
  (ObeliskV3.radialSetpoint p).θ = p.θ ∧ (ObeliskV3.verticalSetpoint p).θ = p.θ
-/
#guard_msgs in
#check ObeliskV3M.Landing.setpoints_share_angle

/--
info: 'ObeliskV3M.Landing.radialSetpoint_eq_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3M.Landing.radialSetpoint_eq_iff

/--
info: ObeliskV3M.Landing.radialSetpoint_eq_iff {Θ : Type} (p q : ObeliskV3.Pt ℝ Θ) :
  ObeliskV3.radialSetpoint p = ObeliskV3.radialSetpoint q ↔ p.θ = q.θ ∧ p.h = q.h
-/
#guard_msgs in
#check ObeliskV3M.Landing.radialSetpoint_eq_iff

/--
info: 'ObeliskV3M.Landing.verticalSetpoint_eq_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3M.Landing.verticalSetpoint_eq_iff

/--
info: ObeliskV3M.Landing.verticalSetpoint_eq_iff {Θ : Type} (p q : ObeliskV3.Pt ℝ Θ) :
  ObeliskV3.verticalSetpoint p = ObeliskV3.verticalSetpoint q ↔ p.r = q.r ∧ p.θ = q.θ
-/
#guard_msgs in
#check ObeliskV3M.Landing.verticalSetpoint_eq_iff

/--
info: 'ObeliskV3M.Landing.landR_forgets_departure' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3M.Landing.landR_forgets_departure

/--
info: ObeliskV3M.Landing.landR_forgets_departure {Θ : Type} (θ : Θ) :
  ObeliskV3.IsCell { r := 3 / 4, θ := θ, h := 1 / 2 } ∧
    ObeliskV3.IsCell { r := 1, θ := θ, h := 1 / 2 } ∧
      ObeliskV3.departure { r := 3 / 4, θ := θ, h := 1 / 2 } ≠ ObeliskV3.departure { r := 1, θ := θ, h := 1 / 2 } ∧
        ((ObeliskV3M.Landing.landR : ObeliskV3M.Landing.W Θ → ObeliskV3M.Landing.W Θ)
            fun₀ | { r := 3 / 4, θ := θ, h := 1 / 2 } => 1) =
          (ObeliskV3M.Landing.landR : ObeliskV3M.Landing.W Θ → ObeliskV3M.Landing.W Θ)
            fun₀ | { r := 1, θ := θ, h := 1 / 2 } => 1
-/
#guard_msgs in
#check ObeliskV3M.Landing.landR_forgets_departure

/--
info: 'ObeliskV3M.Landing.landV_forgets_height' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3M.Landing.landV_forgets_height

/--
info: ObeliskV3M.Landing.landV_forgets_height {Θ : Type} (θ : Θ) :
  ObeliskV3.IsCell { r := 3 / 4, θ := θ, h := 1 / 2 } ∧
    ObeliskV3.IsCell { r := 3 / 4, θ := θ, h := 3 / 4 } ∧
      ObeliskV3.departure { r := 3 / 4, θ := θ, h := 1 / 2 } ≠ ObeliskV3.departure { r := 3 / 4, θ := θ, h := 3 / 4 } ∧
        ((ObeliskV3M.Landing.landV : ObeliskV3M.Landing.W Θ → ObeliskV3M.Landing.W Θ)
            fun₀ | { r := 3 / 4, θ := θ, h := 1 / 2 } => 1) =
          (ObeliskV3M.Landing.landV : ObeliskV3M.Landing.W Θ → ObeliskV3M.Landing.W Θ)
            fun₀ | { r := 3 / 4, θ := θ, h := 3 / 4 } => 1
-/
#guard_msgs in
#check ObeliskV3M.Landing.landV_forgets_height

/--
info: 'ObeliskV3M.Landing.landR_eq_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3M.Landing.landR_eq_iff

/--
info: ObeliskV3M.Landing.landR_eq_iff {Θ : Type} (w w' : ObeliskV3M.Landing.W Θ) :
  (ObeliskV3M.Landing.landR : ObeliskV3M.Landing.W Θ → ObeliskV3M.Landing.W Θ) w =
      (ObeliskV3M.Landing.landR : ObeliskV3M.Landing.W Θ → ObeliskV3M.Landing.W Θ) w' ↔
    (ObeliskV3M.Landing.angleHeight : ObeliskV3M.Landing.W Θ → Θ × ℝ →₀ ℝ) w =
      (ObeliskV3M.Landing.angleHeight : ObeliskV3M.Landing.W Θ → Θ × ℝ →₀ ℝ) w'
-/
#guard_msgs in
#check ObeliskV3M.Landing.landR_eq_iff

/--
info: 'ObeliskV3M.Landing.landV_eq_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3M.Landing.landV_eq_iff

/--
info: ObeliskV3M.Landing.landV_eq_iff {Θ : Type} (w w' : ObeliskV3M.Landing.W Θ) :
  (ObeliskV3M.Landing.landV : ObeliskV3M.Landing.W Θ → ObeliskV3M.Landing.W Θ) w =
      (ObeliskV3M.Landing.landV : ObeliskV3M.Landing.W Θ → ObeliskV3M.Landing.W Θ) w' ↔
    (ObeliskV3M.Landing.angleRadius : ObeliskV3M.Landing.W Θ → Θ × ℝ →₀ ℝ) w =
      (ObeliskV3M.Landing.angleRadius : ObeliskV3M.Landing.W Θ → Θ × ℝ →₀ ℝ) w'
-/
#guard_msgs in
#check ObeliskV3M.Landing.landV_eq_iff

/--
info: 'ObeliskV3M.Landing.ker_landR' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3M.Landing.ker_landR

/--
info: ObeliskV3M.Landing.ker_landR {Θ : Type} : ObeliskV3M.Landing.landR.ker = ObeliskV3M.Landing.angleHeight.ker
-/
#guard_msgs in
#check ObeliskV3M.Landing.ker_landR

/--
info: 'ObeliskV3M.Landing.ker_landV' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3M.Landing.ker_landV

/--
info: ObeliskV3M.Landing.ker_landV {Θ : Type} : ObeliskV3M.Landing.landV.ker = ObeliskV3M.Landing.angleRadius.ker
-/
#guard_msgs in
#check ObeliskV3M.Landing.ker_landV

/--
info: 'ObeliskV3M.Landing.ker_landBoth' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3M.Landing.ker_landBoth

/--
info: ObeliskV3M.Landing.ker_landBoth {Θ : Type} :
  ObeliskV3M.Landing.landBoth.ker = ObeliskV3M.Landing.angleHeight.ker ⊓ ObeliskV3M.Landing.angleRadius.ker
-/
#guard_msgs in
#check ObeliskV3M.Landing.ker_landBoth

/--
info: 'ObeliskV3M.Landing.setpoint_pair_injective' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3M.Landing.setpoint_pair_injective

/--
info: ObeliskV3M.Landing.setpoint_pair_injective {Θ : Type} :
  Function.Injective fun (p : ObeliskV3.Pt ℝ Θ) => (ObeliskV3.radialSetpoint p, ObeliskV3.verticalSetpoint p)
-/
#guard_msgs in
#check ObeliskV3M.Landing.setpoint_pair_injective

/--
info: 'ObeliskV3M.Landing.ker_landPair' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3M.Landing.ker_landPair

/--
info: ObeliskV3M.Landing.ker_landPair {Θ : Type} : ObeliskV3M.Landing.landPair.ker = ⊥
-/
#guard_msgs in
#check ObeliskV3M.Landing.ker_landPair

/--
info: 'ObeliskV3M.Landing.landPair_projections' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3M.Landing.landPair_projections

/--
info: ObeliskV3M.Landing.landPair_projections {Θ : Type} (w : ObeliskV3M.Landing.W Θ) :
  Finsupp.mapDomain Prod.fst
        ((ObeliskV3M.Landing.landPair : ObeliskV3M.Landing.W Θ → ObeliskV3.Pt ℝ Θ × ObeliskV3.Pt ℝ Θ →₀ ℝ) w) =
      (ObeliskV3M.Landing.landR : ObeliskV3M.Landing.W Θ → ObeliskV3M.Landing.W Θ) w ∧
    Finsupp.mapDomain Prod.snd
        ((ObeliskV3M.Landing.landPair : ObeliskV3M.Landing.W Θ → ObeliskV3.Pt ℝ Θ × ObeliskV3.Pt ℝ Θ →₀ ℝ) w) =
      (ObeliskV3M.Landing.landV : ObeliskV3M.Landing.W Θ → ObeliskV3M.Landing.W Θ) w
-/
#guard_msgs in
#check ObeliskV3M.Landing.landPair_projections

/--
info: 'ObeliskV3M.Landing.landPair_same_angle' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3M.Landing.landPair_same_angle

/--
info: ObeliskV3M.Landing.landPair_same_angle {Θ : Type} (w : ObeliskV3M.Landing.W Θ)
  (x : ObeliskV3.Pt ℝ Θ × ObeliskV3.Pt ℝ Θ) :
  x ∈ ((ObeliskV3M.Landing.landPair : ObeliskV3M.Landing.W Θ → ObeliskV3.Pt ℝ Θ × ObeliskV3.Pt ℝ Θ →₀ ℝ) w).support →
    x.1.θ = x.2.θ
-/
#guard_msgs in
#check ObeliskV3M.Landing.landPair_same_angle

/--
info: def ObeliskV3M.Landing.rect : {Θ : Type} → ObeliskV3.Pt ℝ Θ → ObeliskV3.Pt ℝ Θ → ObeliskV3M.Landing.W Θ :=
fun {Θ : Type} (p q : ObeliskV3.Pt ℝ Θ) =>
  (((fun₀ | p => 1) + fun₀ | q => 1) - fun₀ | { r := p.r, θ := p.θ, h := q.h } => 1) -
    fun₀ | { r := q.r, θ := p.θ, h := p.h } => 1
-/
#guard_msgs in
#print ObeliskV3M.Landing.rect

/--
info: 'ObeliskV3M.Landing.rect_mem_ker' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3M.Landing.rect_mem_ker

/--
info: ObeliskV3M.Landing.rect_mem_ker {Θ : Type} (p q : ObeliskV3.Pt ℝ Θ) (hθ : p.θ = q.θ) :
  (ObeliskV3M.Landing.landR : ObeliskV3M.Landing.W Θ → ObeliskV3M.Landing.W Θ) (ObeliskV3M.Landing.rect p q) = 0 ∧
    (ObeliskV3M.Landing.landV : ObeliskV3M.Landing.W Θ → ObeliskV3M.Landing.W Θ) (ObeliskV3M.Landing.rect p q) = 0
-/
#guard_msgs in
#check ObeliskV3M.Landing.rect_mem_ker

/--
info: 'ObeliskV3M.Landing.rect_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3M.Landing.rect_ne_zero

/--
info: ObeliskV3M.Landing.rect_ne_zero {Θ : Type} (p q : ObeliskV3.Pt ℝ Θ) (hr : p.r ≠ q.r) (hh : p.h ≠ q.h) :
  ObeliskV3M.Landing.rect p q ≠ 0
-/
#guard_msgs in
#check ObeliskV3M.Landing.rect_ne_zero

/--
info: def ObeliskV3M.Landing.wA : {Θ : Type} → Θ → ObeliskV3M.Landing.W Θ :=
fun {Θ : Type} (θ : Θ) => (fun₀ | { r := 3 / 4, θ := θ, h := 1 / 2 } => 1) + fun₀ | { r := 1, θ := θ, h := 3 / 4 } => 1
-/
#guard_msgs in
#print ObeliskV3M.Landing.wA

/--
info: def ObeliskV3M.Landing.wB : {Θ : Type} → Θ → ObeliskV3M.Landing.W Θ :=
fun {Θ : Type} (θ : Θ) => (fun₀ | { r := 3 / 4, θ := θ, h := 3 / 4 } => 1) + fun₀ | { r := 1, θ := θ, h := 1 / 2 } => 1
-/
#guard_msgs in
#print ObeliskV3M.Landing.wB

/--
info: 'ObeliskV3M.Landing.unpaired_not_injective' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3M.Landing.unpaired_not_injective

/--
info: ObeliskV3M.Landing.unpaired_not_injective {Θ : Type} (θ : Θ) :
  ObeliskV3M.Landing.IsCellWeighting (ObeliskV3M.Landing.wA θ) ∧
    ObeliskV3M.Landing.IsCellWeighting (ObeliskV3M.Landing.wB θ) ∧
      ObeliskV3M.Landing.wA θ ≠ ObeliskV3M.Landing.wB θ ∧
        (ObeliskV3M.Landing.landR : ObeliskV3M.Landing.W Θ → ObeliskV3M.Landing.W Θ) (ObeliskV3M.Landing.wA θ) =
            (ObeliskV3M.Landing.landR : ObeliskV3M.Landing.W Θ → ObeliskV3M.Landing.W Θ) (ObeliskV3M.Landing.wB θ) ∧
          (ObeliskV3M.Landing.landV : ObeliskV3M.Landing.W Θ → ObeliskV3M.Landing.W Θ) (ObeliskV3M.Landing.wA θ) =
              (ObeliskV3M.Landing.landV : ObeliskV3M.Landing.W Θ → ObeliskV3M.Landing.W Θ) (ObeliskV3M.Landing.wB θ) ∧
            ObeliskV3M.Landing.wA θ - ObeliskV3M.Landing.wB θ =
              ObeliskV3M.Landing.rect { r := 3 / 4, θ := θ, h := 1 / 2 } { r := 1, θ := θ, h := 3 / 4 }
-/
#guard_msgs in
#check ObeliskV3M.Landing.unpaired_not_injective

/--
info: def ObeliskV3M.Landing.moment : {Θ : Type} → (ObeliskV3.Pt ℝ Θ → ℝ) → ObeliskV3M.Landing.W Θ → ℝ :=
fun {Θ : Type} (f : ObeliskV3.Pt ℝ Θ → ℝ) (w : ObeliskV3M.Landing.W Θ) =>
  Finsupp.sum w fun (p : ObeliskV3.Pt ℝ Θ) (a : ℝ) => a * f p
-/
#guard_msgs in
#print ObeliskV3M.Landing.moment

/--
info: 'ObeliskV3M.Landing.departure_moment' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3M.Landing.departure_moment

/--
info: ObeliskV3M.Landing.departure_moment {Θ : Type} (w : ObeliskV3M.Landing.W Θ) :
  ObeliskV3M.Landing.moment ObeliskV3.departure w =
    ObeliskV3M.Landing.moment ObeliskV3.Pt.h
        ((ObeliskV3M.Landing.landR : ObeliskV3M.Landing.W Θ → ObeliskV3M.Landing.W Θ) w) -
      ObeliskV3M.Landing.moment ObeliskV3.Pt.h
        ((ObeliskV3M.Landing.landV : ObeliskV3M.Landing.W Θ → ObeliskV3M.Landing.W Θ) w)
-/
#guard_msgs in
#check ObeliskV3M.Landing.departure_moment

/--
info: 'ObeliskV3M.Landing.departure_spread_lost' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3M.Landing.departure_spread_lost

/--
info: ObeliskV3M.Landing.departure_spread_lost {Θ : Type} (θ : Θ) :
  (ObeliskV3M.Landing.landR : ObeliskV3M.Landing.W Θ → ObeliskV3M.Landing.W Θ) (ObeliskV3M.Landing.wA θ) =
      (ObeliskV3M.Landing.landR : ObeliskV3M.Landing.W Θ → ObeliskV3M.Landing.W Θ) (ObeliskV3M.Landing.wB θ) ∧
    (ObeliskV3M.Landing.landV : ObeliskV3M.Landing.W Θ → ObeliskV3M.Landing.W Θ) (ObeliskV3M.Landing.wA θ) =
        (ObeliskV3M.Landing.landV : ObeliskV3M.Landing.W Θ → ObeliskV3M.Landing.W Θ) (ObeliskV3M.Landing.wB θ) ∧
      ObeliskV3M.Landing.moment ObeliskV3.departure (ObeliskV3M.Landing.wA θ) = 1 ∧
        ObeliskV3M.Landing.moment ObeliskV3.departure (ObeliskV3M.Landing.wB θ) = 1 ∧
          ObeliskV3M.Landing.moment (fun (p : ObeliskV3.Pt ℝ Θ) => ObeliskV3.departure p ^ 2)
                (ObeliskV3M.Landing.wA θ) =
              5 / 8 ∧
            ObeliskV3M.Landing.moment (fun (p : ObeliskV3.Pt ℝ Θ) => ObeliskV3.departure p ^ 2)
                (ObeliskV3M.Landing.wB θ) =
              1 / 2
-/
#guard_msgs in
#check ObeliskV3M.Landing.departure_spread_lost

/--
info: def ObeliskV3M.Landing.straddle : {Θ : Type} → ℝ → ObeliskV3M.Landing.W Θ → ℝ :=
fun {Θ : Type} (t : ℝ) (w : ObeliskV3M.Landing.W Θ) =>
  Finsupp.sum w fun (p : ObeliskV3.Pt ℝ Θ) (a : ℝ) => if ObeliskV3.pairB p ≤ t ∧ t < ObeliskV3.pairA p then a else 0
-/
#guard_msgs in
#print ObeliskV3M.Landing.straddle

/--
info: def ObeliskV3M.Landing.cumHeight : {Θ : Type} → ℝ → ObeliskV3M.Landing.W Θ → ℝ :=
fun {Θ : Type} (t : ℝ) (w : ObeliskV3M.Landing.W Θ) =>
  Finsupp.sum w fun (p : ObeliskV3.Pt ℝ Θ) (a : ℝ) => if p.h ≤ t then a else 0
-/
#guard_msgs in
#print ObeliskV3M.Landing.cumHeight

/--
info: 'ObeliskV3M.Landing.straddle_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3M.Landing.straddle_eq

/--
info: ObeliskV3M.Landing.straddle_eq {Θ : Type} (t : ℝ) (w : ObeliskV3M.Landing.W Θ)
  (hw : ObeliskV3M.Landing.IsCellWeighting w) :
  ObeliskV3M.Landing.straddle t w =
    ObeliskV3M.Landing.cumHeight t ((ObeliskV3M.Landing.landV : ObeliskV3M.Landing.W Θ → ObeliskV3M.Landing.W Θ) w) -
      ObeliskV3M.Landing.cumHeight t ((ObeliskV3M.Landing.landR : ObeliskV3M.Landing.W Θ → ObeliskV3M.Landing.W Θ) w)
-/
#guard_msgs in
#check ObeliskV3M.Landing.straddle_eq

/--
info: 'ObeliskV3M.Landing.straddle_top' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3M.Landing.straddle_top

/--
info: ObeliskV3M.Landing.straddle_top {Θ : Type} (t : ℝ) (ht : 1 ≤ t) (w : ObeliskV3M.Landing.W Θ)
  (hw : ObeliskV3M.Landing.IsCellWeighting w) :
  ObeliskV3M.Landing.cumHeight t ((ObeliskV3M.Landing.landV : ObeliskV3M.Landing.W Θ → ObeliskV3M.Landing.W Θ) w) -
      ObeliskV3M.Landing.cumHeight t ((ObeliskV3M.Landing.landR : ObeliskV3M.Landing.W Θ → ObeliskV3M.Landing.W Θ) w) =
    0
-/
#guard_msgs in
#check ObeliskV3M.Landing.straddle_top

/--
info: 'ObeliskV3M.Landing.running_total' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3M.Landing.running_total

/--
info: ObeliskV3M.Landing.running_total (N : ℕ) (e : ℕ → ℕ → ℝ) (he : ∀ (a b : ℕ), b ≤ a → e a b = 0) (k : ℕ) (hk : k < N) :
  (∑ a ∈ Finset.range N, ∑ b ∈ Finset.range N, if a ≤ k ∧ k < b then e a b else 0) =
    ∑ c ∈ Finset.range (k + 1), (∑ b ∈ Finset.range N, e c b - ∑ a ∈ Finset.range N, e a c)
-/
#guard_msgs in
#check ObeliskV3M.Landing.running_total

/--
info: 'ObeliskV3M.Landing.running_total_all' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3M.Landing.running_total_all

/--
info: ObeliskV3M.Landing.running_total_all (N : ℕ) (e : ℕ → ℕ → ℝ) :
  ∑ c ∈ Finset.range N, (∑ b ∈ Finset.range N, e c b - ∑ a ∈ Finset.range N, e a c) = 0
-/
#guard_msgs in
#check ObeliskV3M.Landing.running_total_all

/-! ## `ObeliskV6/Analysis/V3/MediatedAcquisition.lean` -/

/--
info: def ObeliskV3M.MediatedAcquisition.quadV : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ :=
fun (a₁ a₂ k₁₁ k₁₂ k₂₂ g₁ g₂ : ℝ) => -(a₁ * g₁ + a₂ * g₂) + (k₁₁ * g₁ ^ 2 + 2 * k₁₂ * g₁ * g₂ + k₂₂ * g₂ ^ 2)
-/
#guard_msgs in
#print ObeliskV3M.MediatedAcquisition.quadV

/--
info: 'ObeliskV3M.MediatedAcquisition.quadV_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3M.MediatedAcquisition.quadV_zero

/--
info: ObeliskV3M.MediatedAcquisition.quadV_zero (a₁ a₂ k₁₁ k₁₂ k₂₂ : ℝ) :
  ObeliskV3M.MediatedAcquisition.quadV a₁ a₂ k₁₁ k₁₂ k₂₂ 0 0 = 0
-/
#guard_msgs in
#check ObeliskV3M.MediatedAcquisition.quadV_zero

/--
info: 'ObeliskV3M.MediatedAcquisition.five_setting_K11' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3M.MediatedAcquisition.five_setting_K11

/--
info: ObeliskV3M.MediatedAcquisition.five_setting_K11 (a₁ a₂ k₁₁ k₁₂ k₂₂ h : ℝ) (hh : h ≠ 0) :
  2 *
        (ObeliskV3M.MediatedAcquisition.quadV a₁ a₂ k₁₁ k₁₂ k₂₂ h 0 -
          2 * ObeliskV3M.MediatedAcquisition.quadV a₁ a₂ k₁₁ k₁₂ k₂₂ (h / 2) 0) /
      h ^ 2 =
    k₁₁
-/
#guard_msgs in
#check ObeliskV3M.MediatedAcquisition.five_setting_K11

/--
info: 'ObeliskV3M.MediatedAcquisition.five_setting_a1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3M.MediatedAcquisition.five_setting_a1

/--
info: ObeliskV3M.MediatedAcquisition.five_setting_a1 (a₁ a₂ k₁₁ k₁₂ k₂₂ h : ℝ) (hh : h ≠ 0) :
  (ObeliskV3M.MediatedAcquisition.quadV a₁ a₂ k₁₁ k₁₂ k₂₂ h 0 -
        4 * ObeliskV3M.MediatedAcquisition.quadV a₁ a₂ k₁₁ k₁₂ k₂₂ (h / 2) 0) /
      h =
    a₁
-/
#guard_msgs in
#check ObeliskV3M.MediatedAcquisition.five_setting_a1

/--
info: 'ObeliskV3M.MediatedAcquisition.five_setting_K22' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3M.MediatedAcquisition.five_setting_K22

/--
info: ObeliskV3M.MediatedAcquisition.five_setting_K22 (a₁ a₂ k₁₁ k₁₂ k₂₂ h : ℝ) (hh : h ≠ 0) :
  2 *
        (ObeliskV3M.MediatedAcquisition.quadV a₁ a₂ k₁₁ k₁₂ k₂₂ 0 h -
          2 * ObeliskV3M.MediatedAcquisition.quadV a₁ a₂ k₁₁ k₁₂ k₂₂ 0 (h / 2)) /
      h ^ 2 =
    k₂₂
-/
#guard_msgs in
#check ObeliskV3M.MediatedAcquisition.five_setting_K22

/--
info: 'ObeliskV3M.MediatedAcquisition.five_setting_a2' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3M.MediatedAcquisition.five_setting_a2

/--
info: ObeliskV3M.MediatedAcquisition.five_setting_a2 (a₁ a₂ k₁₁ k₁₂ k₂₂ h : ℝ) (hh : h ≠ 0) :
  (ObeliskV3M.MediatedAcquisition.quadV a₁ a₂ k₁₁ k₁₂ k₂₂ 0 h -
        4 * ObeliskV3M.MediatedAcquisition.quadV a₁ a₂ k₁₁ k₁₂ k₂₂ 0 (h / 2)) /
      h =
    a₂
-/
#guard_msgs in
#check ObeliskV3M.MediatedAcquisition.five_setting_a2

/--
info: 'ObeliskV3M.MediatedAcquisition.five_setting_K12' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3M.MediatedAcquisition.five_setting_K12

/--
info: ObeliskV3M.MediatedAcquisition.five_setting_K12 (a₁ a₂ k₁₁ k₁₂ k₂₂ h : ℝ) (hh : h ≠ 0) :
  (ObeliskV3M.MediatedAcquisition.quadV a₁ a₂ k₁₁ k₁₂ k₂₂ h h -
          ObeliskV3M.MediatedAcquisition.quadV a₁ a₂ k₁₁ k₁₂ k₂₂ h 0 -
        ObeliskV3M.MediatedAcquisition.quadV a₁ a₂ k₁₁ k₁₂ k₂₂ 0 h) /
      (2 * h ^ 2) =
    k₁₂
-/
#guard_msgs in
#check ObeliskV3M.MediatedAcquisition.five_setting_K12

/--
info: 'ObeliskV3M.MediatedAcquisition.blank_removes_offset' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3M.MediatedAcquisition.blank_removes_offset

/--
info: ObeliskV3M.MediatedAcquisition.blank_removes_offset (v₀ a₁ a₂ k₁₁ k₁₂ k₂₂ g₁ g₂ : ℝ) :
  v₀ + ObeliskV3M.MediatedAcquisition.quadV a₁ a₂ k₁₁ k₁₂ k₂₂ g₁ g₂ -
      (v₀ + ObeliskV3M.MediatedAcquisition.quadV a₁ a₂ k₁₁ k₁₂ k₂₂ 0 0) =
    ObeliskV3M.MediatedAcquisition.quadV a₁ a₂ k₁₁ k₁₂ k₂₂ g₁ g₂
-/
#guard_msgs in
#check ObeliskV3M.MediatedAcquisition.blank_removes_offset

/--
info: 'ObeliskV3M.MediatedAcquisition.endpoint_invariant_gain_free' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3M.MediatedAcquisition.endpoint_invariant_gain_free

/--
info: ObeliskV3M.MediatedAcquisition.endpoint_invariant_gain_free (lam d1p d1m d2p d2m jpp jpm jmp jmm : ℝ) (hl : lam ≠ 0)
  (h1 : d1p ≠ 0) (h2 : d1m ≠ 0) (h3 : d2p ≠ 0) (h4 : d2m ≠ 0) (hpm : jpm ≠ 0) (hmp : jmp ≠ 0) :
  lam * d1p * jpp * d2p * (lam * d1m * jmm * d2m) / (lam * d1p * jpm * d2m * (lam * d1m * jmp * d2p)) =
    jpp * jmm / (jpm * jmp)
-/
#guard_msgs in
#check ObeliskV3M.MediatedAcquisition.endpoint_invariant_gain_free

/--
info: 'ObeliskV3M.MediatedAcquisition.pooled_invariant_gain_free' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3M.MediatedAcquisition.pooled_invariant_gain_free

/--
info: ObeliskV3M.MediatedAcquisition.pooled_invariant_gain_free (lam ep em jpp jpm jmm : ℝ) (hl : lam ≠ 0) (h1 : ep ≠ 0)
  (h2 : em ≠ 0) (hpm : jpm ≠ 0) :
  lam * ep * jpp * ep * (lam * em * jmm * em) / (lam * ep * jpm * em) ^ 2 = jpp * jmm / jpm ^ 2
-/
#guard_msgs in
#check ObeliskV3M.MediatedAcquisition.pooled_invariant_gain_free

/--
info: 'ObeliskV3M.MediatedAcquisition.pooling_failure' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3M.MediatedAcquisition.pooling_failure

/--
info: ObeliskV3M.MediatedAcquisition.pooling_failure :
  have J := 1 / 4;
  have Kpp := 1 * J * (1 / 2);
  have Kpm := 1 * J * 1;
  have Kmp := 1 / 2 * J * (1 / 2);
  have Kmm := 1 / 2 * J * 1;
  Kpp = 1 / 8 ∧
    Kmm = 1 / 8 ∧ (Kpm + Kmp) / 2 = 5 / 32 ∧ Kpp * Kmm / (Kpm * Kmp) = 1 ∧ Kpp * Kmm / ((Kpm + Kmp) / 2) ^ 2 = 16 / 25
-/
#guard_msgs in
#check ObeliskV3M.MediatedAcquisition.pooling_failure

/--
info: 'ObeliskV3M.MediatedAcquisition.quadratic_form_blind_to_antisymmetric' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3M.MediatedAcquisition.quadratic_form_blind_to_antisymmetric

/--
info: ObeliskV3M.MediatedAcquisition.quadratic_form_blind_to_antisymmetric (kpp kpm kmp kmm δ g₁ g₂ : ℝ) :
  g₁ * (kpp * g₁ + (kpm + δ) * g₂) + g₂ * ((kmp - δ) * g₁ + kmm * g₂) =
    g₁ * (kpp * g₁ + kpm * g₂) + g₂ * (kmp * g₁ + kmm * g₂)
-/
#guard_msgs in
#check ObeliskV3M.MediatedAcquisition.quadratic_form_blind_to_antisymmetric

/--
info: 'ObeliskV3M.MediatedAcquisition.sign_table_eig_even' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3M.MediatedAcquisition.sign_table_eig_even

/--
info: ObeliskV3M.MediatedAcquisition.sign_table_eig_even (t : ℝ) :
  (1 + t) / 4 * 1 + (1 - t) / 4 * 1 = 1 / 2 * 1 ∧ (1 - t) / 4 * 1 + (1 + t) / 4 * 1 = 1 / 2 * 1
-/
#guard_msgs in
#check ObeliskV3M.MediatedAcquisition.sign_table_eig_even

/--
info: 'ObeliskV3M.MediatedAcquisition.sign_table_eig_odd' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3M.MediatedAcquisition.sign_table_eig_odd

/--
info: ObeliskV3M.MediatedAcquisition.sign_table_eig_odd (t : ℝ) :
  (1 + t) / 4 * 1 + (1 - t) / 4 * -1 = t / 2 * 1 ∧ (1 - t) / 4 * 1 + (1 + t) / 4 * -1 = t / 2 * -1
-/
#guard_msgs in
#check ObeliskV3M.MediatedAcquisition.sign_table_eig_odd

/--
info: 'ObeliskV3M.MediatedAcquisition.sign_table_indefinite' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3M.MediatedAcquisition.sign_table_indefinite

/--
info: ObeliskV3M.MediatedAcquisition.sign_table_indefinite (lam η₁ η₂ t : ℝ) (hl : 0 < lam) (h1 : 0 < η₁) (h2 : 0 < η₂)
  (ht1 : -1 < t) (ht0 : t < 0) :
  have kpp := lam * η₁ * ((1 + t) / 4) * η₁;
  have kpm := lam * η₁ * ((1 - t) / 4) * η₂;
  have kmm := lam * η₂ * ((1 + t) / 4) * η₂;
  (0 < kpp ∧ 0 < kpm ∧ 0 < kmm) ∧
    kpp * (1 / η₁) ^ 2 + 2 * kpm * (1 / η₁) * -(1 / η₂) + kmm * (1 / η₂) ^ 2 < 0 ∧
      0 < kpp * (1 / η₁) ^ 2 + 2 * kpm * (1 / η₁) * (1 / η₂) + kmm * (1 / η₂) ^ 2
-/
#guard_msgs in
#check ObeliskV3M.MediatedAcquisition.sign_table_indefinite

/--
info: 'ObeliskV3M.MediatedAcquisition.two_site_inverse' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3M.MediatedAcquisition.two_site_inverse

/--
info: ObeliskV3M.MediatedAcquisition.two_site_inverse (k c : ℝ) (h : k ^ 2 - c ^ 2 ≠ 0) :
  (k * k + -c * c) / (k ^ 2 - c ^ 2) = 1 ∧
    (k * c + -c * k) / (k ^ 2 - c ^ 2) = 0 ∧
      (-c * k + k * c) / (k ^ 2 - c ^ 2) = 0 ∧ (-c * c + k * k) / (k ^ 2 - c ^ 2) = 1
-/
#guard_msgs in
#check ObeliskV3M.MediatedAcquisition.two_site_inverse

/--
info: 'ObeliskV3M.MediatedAcquisition.mean_coactivity_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3M.MediatedAcquisition.mean_coactivity_ne_zero

/--
info: ObeliskV3M.MediatedAcquisition.mean_coactivity_ne_zero (β k c : ℝ) (hβ : 0 < β) (hkc : c ^ 2 < k ^ 2) (hc : c ≠ 0) :
  β⁻¹ * (c / (k ^ 2 - c ^ 2)) ≠ 0
-/
#guard_msgs in
#check ObeliskV3M.MediatedAcquisition.mean_coactivity_ne_zero

/--
info: def ObeliskV3M.MediatedAcquisition.form4 : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ :=
fun (q₁₁ q₂₂ q₃₃ q₄₄ q₁₂ q₁₃ q₂₃ q₁₄ q₂₄ q₃₄ x₁ x₂ x₃ x₄ : ℝ) =>
  q₁₁ * x₁ ^ 2 + q₂₂ * x₂ ^ 2 + q₃₃ * x₃ ^ 2 + q₄₄ * x₄ ^ 2 +
    2 * (q₁₂ * x₁ * x₂ + q₁₃ * x₁ * x₃ + q₂₃ * x₂ * x₃ + q₁₄ * x₁ * x₄ + q₂₄ * x₂ * x₄ + q₃₄ * x₃ * x₄)
-/
#guard_msgs in
#print ObeliskV3M.MediatedAcquisition.form4

/--
info: 'ObeliskV3M.MediatedAcquisition.eliminate_one_hidden' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3M.MediatedAcquisition.eliminate_one_hidden

/--
info: ObeliskV3M.MediatedAcquisition.eliminate_one_hidden (q₁₁ q₂₂ q₃₃ q₄₄ q₁₂ q₁₃ q₂₃ q₁₄ q₂₄ q₃₄ x₁ x₂ x₃ x₄ : ℝ)
  (h : q₄₄ ≠ 0) :
  ObeliskV3M.MediatedAcquisition.form4 q₁₁ q₂₂ q₃₃ q₄₄ q₁₂ q₁₃ q₂₃ q₁₄ q₂₄ q₃₄ x₁ x₂ x₃ x₄ =
    (q₁₁ - q₁₄ ^ 2 / q₄₄) * x₁ ^ 2 + (q₂₂ - q₂₄ ^ 2 / q₄₄) * x₂ ^ 2 + (q₃₃ - q₃₄ ^ 2 / q₄₄) * x₃ ^ 2 +
        2 *
          ((q₁₂ - q₁₄ * q₂₄ / q₄₄) * x₁ * x₂ + (q₁₃ - q₁₄ * q₃₄ / q₄₄) * x₁ * x₃ + (q₂₃ - q₂₄ * q₃₄ / q₄₄) * x₂ * x₃) +
      q₄₄ * (x₄ + (q₁₄ * x₁ + q₂₄ * x₂ + q₃₄ * x₃) / q₄₄) ^ 2
-/
#guard_msgs in
#check ObeliskV3M.MediatedAcquisition.eliminate_one_hidden

/--
info: def ObeliskV3M.MediatedAcquisition.exForm : ℝ → ℝ → ℝ → ℝ → ℝ :=
fun (x₁ x₂ x₃ x₄ : ℝ) =>
  ObeliskV3M.MediatedAcquisition.form4 2 2 2 2 (1 / 50) (-(3 / 10)) (-(3 / 10)) (-(1 / 2)) (-(1 / 2)) 0 x₁ x₂ x₃ x₄
-/
#guard_msgs in
#print ObeliskV3M.MediatedAcquisition.exForm

/--
info: 'ObeliskV3M.MediatedAcquisition.exForm_ldl' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3M.MediatedAcquisition.exForm_ldl

/--
info: ObeliskV3M.MediatedAcquisition.exForm_ldl (x₁ x₂ x₃ x₄ : ℝ) :
  ObeliskV3M.MediatedAcquisition.exForm x₁ x₂ x₃ x₄ =
    2 * (x₁ + 1 / 100 * x₂ - 3 / 20 * x₃ - 1 / 4 * x₄) ^ 2 + 9999 / 5000 * (x₂ - 15 / 101 * x₃ - 25 / 101 * x₄) ^ 2 +
        193 / 101 * (x₃ - 15 / 193 * x₄) ^ 2 +
      336 / 193 * x₄ ^ 2
-/
#guard_msgs in
#check ObeliskV3M.MediatedAcquisition.exForm_ldl

/--
info: 'ObeliskV3M.MediatedAcquisition.hidden_example_pos_def' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3M.MediatedAcquisition.hidden_example_pos_def

/--
info: ObeliskV3M.MediatedAcquisition.hidden_example_pos_def (x₁ x₂ x₃ x₄ : ℝ) (hx : ¬(x₁ = 0 ∧ x₂ = 0 ∧ x₃ = 0 ∧ x₄ = 0)) :
  0 < ObeliskV3M.MediatedAcquisition.exForm x₁ x₂ x₃ x₄
-/
#guard_msgs in
#check ObeliskV3M.MediatedAcquisition.hidden_example_pos_def

/--
info: 'ObeliskV3M.MediatedAcquisition.hidden_example_signs' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3M.MediatedAcquisition.hidden_example_signs

/--
info: ObeliskV3M.MediatedAcquisition.hidden_example_signs :
  -(1 / 50) * (3 / 10) * (3 / 10) < 0 ∧
    -(1 / 50 - -(1 / 2) * -(1 / 2) / 2) = 21 / 200 ∧
      -(-(3 / 10) - -(1 / 2) * 0 / 2) = 3 / 10 ∧ 0 < 21 / 200 * (3 / 10) * (3 / 10)
-/
#guard_msgs in
#check ObeliskV3M.MediatedAcquisition.hidden_example_signs

/--
info: def ObeliskV3M.MediatedAcquisition.sCoord : {Θ : Type} → ObeliskV3.Pt ℝ Θ → ℝ :=
fun {Θ : Type} (p : ObeliskV3.Pt ℝ Θ) => -Real.log (ObeliskV3.D p.h)
-/
#guard_msgs in
#print ObeliskV3M.MediatedAcquisition.sCoord

/--
info: def ObeliskV3M.MediatedAcquisition.ellCoord : {Θ : Type} → ObeliskV3.Pt ℝ Θ → ℝ :=
fun {Θ : Type} (p : ObeliskV3.Pt ℝ Θ) => Real.log (p.r / ObeliskV3.D p.h)
-/
#guard_msgs in
#print ObeliskV3M.MediatedAcquisition.ellCoord

/--
info: 'ObeliskV3M.MediatedAcquisition.D_contract' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3M.MediatedAcquisition.D_contract

/--
info: ObeliskV3M.MediatedAcquisition.D_contract (c h : ℝ) : ObeliskV3.D (1 - c * (1 - h)) = c * ObeliskV3.D h
-/
#guard_msgs in
#check ObeliskV3M.MediatedAcquisition.D_contract

/--
info: 'ObeliskV3M.MediatedAcquisition.s_contract' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3M.MediatedAcquisition.s_contract

/--
info: ObeliskV3M.MediatedAcquisition.s_contract {Θ : Type} (c : ℝ) (p : ObeliskV3.Pt ℝ Θ) (hc : 0 < c) (hh : p.h < 1) :
  ObeliskV3M.MediatedAcquisition.sCoord (ObeliskV3.contract c p) = ObeliskV3M.MediatedAcquisition.sCoord p - Real.log c
-/
#guard_msgs in
#check ObeliskV3M.MediatedAcquisition.s_contract

/--
info: 'ObeliskV3M.MediatedAcquisition.ell_contract' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3M.MediatedAcquisition.ell_contract

/--
info: ObeliskV3M.MediatedAcquisition.ell_contract {Θ : Type} (c : ℝ) (p : ObeliskV3.Pt ℝ Θ) (hc : 0 < c) :
  ObeliskV3M.MediatedAcquisition.ellCoord (ObeliskV3.contract c p) = ObeliskV3M.MediatedAcquisition.ellCoord p
-/
#guard_msgs in
#check ObeliskV3M.MediatedAcquisition.ell_contract

/--
info: 'ObeliskV3M.MediatedAcquisition.s_swap' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3M.MediatedAcquisition.s_swap

/--
info: ObeliskV3M.MediatedAcquisition.s_swap {Θ : Type} (p : ObeliskV3.Pt ℝ Θ) (hr : 0 < p.r) (hh : p.h < 1) :
  ObeliskV3M.MediatedAcquisition.sCoord (ObeliskV3.swap p) =
    ObeliskV3M.MediatedAcquisition.sCoord p - ObeliskV3M.MediatedAcquisition.ellCoord p
-/
#guard_msgs in
#check ObeliskV3M.MediatedAcquisition.s_swap

/--
info: 'ObeliskV3M.MediatedAcquisition.ell_swap' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3M.MediatedAcquisition.ell_swap

/--
info: ObeliskV3M.MediatedAcquisition.ell_swap {Θ : Type} (p : ObeliskV3.Pt ℝ Θ) (hr : 0 < p.r) (hh : p.h < 1) :
  ObeliskV3M.MediatedAcquisition.ellCoord (ObeliskV3.swap p) = -ObeliskV3M.MediatedAcquisition.ellCoord p
-/
#guard_msgs in
#check ObeliskV3M.MediatedAcquisition.ell_swap

/--
info: 'ObeliskV3M.MediatedAcquisition.swap_contract_comm' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3M.MediatedAcquisition.swap_contract_comm

/--
info: ObeliskV3M.MediatedAcquisition.swap_contract_comm {Θ : Type} (c : ℝ) (p : ObeliskV3.Pt ℝ Θ) :
  ObeliskV3.swap (ObeliskV3.contract c p) = ObeliskV3.contract c (ObeliskV3.swap p)
-/
#guard_msgs in
#check ObeliskV3M.MediatedAcquisition.swap_contract_comm

/--
info: 'ObeliskV3M.MediatedAcquisition.swap_contract_swap' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3M.MediatedAcquisition.swap_contract_swap

/--
info: ObeliskV3M.MediatedAcquisition.swap_contract_swap {Θ : Type} (c : ℝ) (p : ObeliskV3.Pt ℝ Θ) :
  ObeliskV3.swap (ObeliskV3.contract c (ObeliskV3.swap p)) = ObeliskV3.contract c p
-/
#guard_msgs in
#check ObeliskV3M.MediatedAcquisition.swap_contract_swap

/--
info: 'ObeliskV3M.MediatedAcquisition.cocycle_flat_ordered' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ObeliskV3M.MediatedAcquisition.cocycle_flat_ordered

/--
info: ObeliskV3M.MediatedAcquisition.cocycle_flat_ordered {G ι : Type} [Group G] [Preorder ι] (U : ι → ι → G) (o : ι)
  (ho : ∀ (x : ι), o ≤ x) (hU : ∀ (a b c : ι), b ≤ c → c ≤ a → U a b = U a c * U c b) (a b : ι) (hab : b ≤ a) :
  U a b = U a o * (U b o)⁻¹
-/
#guard_msgs in
#check ObeliskV3M.MediatedAcquisition.cocycle_flat_ordered

/--
info: 'ObeliskV3M.MediatedAcquisition.cocycle_flat' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ObeliskV3M.MediatedAcquisition.cocycle_flat

/--
info: ObeliskV3M.MediatedAcquisition.cocycle_flat {G ι : Type} [Group G] (U : ι → ι → G)
  (hU : ∀ (a b c : ι), U a b = U a c * U c b) (o a b : ι) : U a b = U a o * (U b o)⁻¹
-/
#guard_msgs in
#check ObeliskV3M.MediatedAcquisition.cocycle_flat

/--
info: 'ObeliskV3M.MediatedAcquisition.cocycle_loop' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ObeliskV3M.MediatedAcquisition.cocycle_loop

/--
info: ObeliskV3M.MediatedAcquisition.cocycle_loop {G ι : Type} [Group G] (U : ι → ι → G)
  (hU : ∀ (a b c : ι), U a b = U a c * U c b) (a b c : ι) : U a b * U b c * U c a = 1
-/
#guard_msgs in
#check ObeliskV3M.MediatedAcquisition.cocycle_loop

/--
info: 'ObeliskV3M.MediatedAcquisition.decoder_forces_injective' does not depend on any axioms
-/
#guard_msgs in
#print axioms ObeliskV3M.MediatedAcquisition.decoder_forces_injective

/--
info: ObeliskV3M.MediatedAcquisition.decoder_forces_injective {X Z M : Type} (C : X → Z) (Mf : X → M) (dec : Z × M → X)
  (hdec : ∀ (x : X), dec (C x, Mf x) = x) : Function.Injective fun (x : X) => (C x, Mf x)
-/
#guard_msgs in
#check ObeliskV3M.MediatedAcquisition.decoder_forces_injective

/--
info: 'ObeliskV3M.MediatedAcquisition.fibre_card_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3M.MediatedAcquisition.fibre_card_le

/--
info: ObeliskV3M.MediatedAcquisition.fibre_card_le {X Z M : Type} [Fintype X] [Fintype M] [DecidableEq Z] (C : X → Z)
  (Mf : X → M) (hinj : Function.Injective fun (x : X) => (C x, Mf x)) (z : Z) : {x : X | C x = z}.card ≤ Fintype.card M
-/
#guard_msgs in
#check ObeliskV3M.MediatedAcquisition.fibre_card_le

/--
info: 'ObeliskV3M.MediatedAcquisition.gibbs_lyapunov_defect' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3M.MediatedAcquisition.gibbs_lyapunov_defect

/--
info: ObeliskV3M.MediatedAcquisition.gibbs_lyapunov_defect {n : Type} [Fintype n] [DecidableEq n] (K H : Matrix n n ℂ)
  (hK : IsUnit K.det) (τ : ℂ) :
  (K + Complex.I • H) * τ • K⁻¹ + τ • K⁻¹ * (K - Complex.I • H) = (2 * τ) • 1 + (Complex.I * τ) • (H * K⁻¹ - K⁻¹ * H)
-/
#guard_msgs in
#check ObeliskV3M.MediatedAcquisition.gibbs_lyapunov_defect

/--
info: 'ObeliskV3M.MediatedAcquisition.gibbs_solves_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3M.MediatedAcquisition.gibbs_solves_iff

/--
info: ObeliskV3M.MediatedAcquisition.gibbs_solves_iff {n : Type} [Fintype n] [DecidableEq n] (K H : Matrix n n ℂ)
  (hK : IsUnit K.det) (τ : ℂ) (hτ : τ ≠ 0) :
  (K + Complex.I • H) * τ • K⁻¹ + τ • K⁻¹ * (K - Complex.I • H) = (2 * τ) • 1 ↔ H * K⁻¹ = K⁻¹ * H
-/
#guard_msgs in
#check ObeliskV3M.MediatedAcquisition.gibbs_solves_iff

/--
info: 'ObeliskV3M.MediatedAcquisition.posdef_generator_eigenvalue_re' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3M.MediatedAcquisition.posdef_generator_eigenvalue_re

/--
info: ObeliskV3M.MediatedAcquisition.posdef_generator_eigenvalue_re {n : Type} [Fintype n] (K H : Matrix n n ℂ)
  (hK : K.PosDef) (hH : H.IsHermitian) {v : n → ℂ} {μ : ℂ} (hv : v ≠ 0) (heig : (K + Complex.I • H).mulVec v = μ • v) :
  (↑μ.re : ℂ) = star v ⬝ᵥ K.mulVec v / star v ⬝ᵥ v ∧ 0 < μ.re
-/
#guard_msgs in
#check ObeliskV3M.MediatedAcquisition.posdef_generator_eigenvalue_re

/--
info: 'ObeliskV3M.MediatedAcquisition.stationary_coupling_rearrangement' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3M.MediatedAcquisition.stationary_coupling_rearrangement

/--
info: ObeliskV3M.MediatedAcquisition.stationary_coupling_rearrangement {n : Type} [Fintype n] [DecidableEq n]
  (K H C D : Matrix n n ℂ) :
  (K + Complex.I • H) * C + C * (K - Complex.I • H) = D ↔ K * C + C * K = D - Complex.I • (H * C - C * H)
-/
#guard_msgs in
#check ObeliskV3M.MediatedAcquisition.stationary_coupling_rearrangement

/--
info: 'ObeliskV3M.MediatedAcquisition.coupling_entries_from_diagonal_covariance' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3M.MediatedAcquisition.coupling_entries_from_diagonal_covariance

/--
info: ObeliskV3M.MediatedAcquisition.coupling_entries_from_diagonal_covariance {n : Type} [Fintype n] [DecidableEq n]
  (K : Matrix n n ℂ) (s : n → ℝ) (hs : ∀ (i : n), 0 < s i) (i j : n) :
  ((K * Matrix.diagonal fun (k : n) => (↑(s k) : ℂ)) + (Matrix.diagonal fun (k : n) => (↑(s k) : ℂ)) * K) i j /
      (↑(s i + s j) : ℂ) =
    K i j
-/
#guard_msgs in
#check ObeliskV3M.MediatedAcquisition.coupling_entries_from_diagonal_covariance

/--
info: 'ObeliskV3M.MediatedAcquisition.coupling_unique_for_diagonal_covariance' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3M.MediatedAcquisition.coupling_unique_for_diagonal_covariance

/--
info: ObeliskV3M.MediatedAcquisition.coupling_unique_for_diagonal_covariance {n : Type} [Fintype n] [DecidableEq n]
  (K₁ K₂ : Matrix n n ℂ) (s : n → ℝ) (hs : ∀ (i : n), 0 < s i)
  (h :
    (K₁ * Matrix.diagonal fun (k : n) => (↑(s k) : ℂ)) + (Matrix.diagonal fun (k : n) => (↑(s k) : ℂ)) * K₁ =
      (K₂ * Matrix.diagonal fun (k : n) => (↑(s k) : ℂ)) + (Matrix.diagonal fun (k : n) => (↑(s k) : ℂ)) * K₂) :
  K₁ = K₂
-/
#guard_msgs in
#check ObeliskV3M.MediatedAcquisition.coupling_unique_for_diagonal_covariance

/--
info: def ObeliskV3M.MediatedAcquisition.witnessCov : Matrix (Fin 2) (Fin 2) ℚ :=
!![1, 0; 0, 2]
-/
#guard_msgs in
#print ObeliskV3M.MediatedAcquisition.witnessCov

/--
info: def ObeliskV3M.MediatedAcquisition.witnessCoupling : Matrix (Fin 2) (Fin 2) ℚ :=
!![1, 1 / 2; 1 / 2, 1]
-/
#guard_msgs in
#print ObeliskV3M.MediatedAcquisition.witnessCoupling

/--
info: def ObeliskV3M.MediatedAcquisition.witnessHamiltonian : Matrix (Fin 2) (Fin 2) ℚ :=
!![0, 1; 1, 0]
-/
#guard_msgs in
#print ObeliskV3M.MediatedAcquisition.witnessHamiltonian

/--
info: 'ObeliskV3M.MediatedAcquisition.witness_hamiltonian_does_not_commute' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3M.MediatedAcquisition.witness_hamiltonian_does_not_commute

/--
info: ObeliskV3M.MediatedAcquisition.witness_hamiltonian_does_not_commute :
  (ObeliskV3M.MediatedAcquisition.witnessHamiltonian * ObeliskV3M.MediatedAcquisition.witnessCov) 0 1 ≠
    (ObeliskV3M.MediatedAcquisition.witnessCov * ObeliskV3M.MediatedAcquisition.witnessHamiltonian) 0 1
-/
#guard_msgs in
#check ObeliskV3M.MediatedAcquisition.witness_hamiltonian_does_not_commute

/--
info: 'ObeliskV3M.MediatedAcquisition.witness_naive_inverse_is_not_the_coupling' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3M.MediatedAcquisition.witness_naive_inverse_is_not_the_coupling

/--
info: ObeliskV3M.MediatedAcquisition.witness_naive_inverse_is_not_the_coupling :
  ObeliskV3M.MediatedAcquisition.witnessCoupling 1 1 ≠ 1 / 2
-/
#guard_msgs in
#check ObeliskV3M.MediatedAcquisition.witness_naive_inverse_is_not_the_coupling

/--
info: 'ObeliskV3M.MediatedAcquisition.witness_sylvester_recovers_the_coupling' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3M.MediatedAcquisition.witness_sylvester_recovers_the_coupling

/--
info: ObeliskV3M.MediatedAcquisition.witness_sylvester_recovers_the_coupling :
  (ObeliskV3M.MediatedAcquisition.witnessCoupling * ObeliskV3M.MediatedAcquisition.witnessCov +
          ObeliskV3M.MediatedAcquisition.witnessCov * ObeliskV3M.MediatedAcquisition.witnessCoupling)
        0 1 /
      (1 + 2) =
    ObeliskV3M.MediatedAcquisition.witnessCoupling 0 1
-/
#guard_msgs in
#check ObeliskV3M.MediatedAcquisition.witness_sylvester_recovers_the_coupling

/-! ## `ObeliskV6/Analysis/V3/MirrorMeasure.lean` -/

/--
info: def ObeliskV3M.MirrorMeasure.quarter : Set ObeliskV3M.ConeMirror.Point :=
{p : ObeliskV3M.ConeMirror.Point | 0 < ‖p.1‖ ∧ p.2 < 1}
-/
#guard_msgs in
#print ObeliskV3M.MirrorMeasure.quarter

/--
info: 'ObeliskV3M.MirrorMeasure.isOpen_quarter' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3M.MirrorMeasure.isOpen_quarter

/--
info: ObeliskV3M.MirrorMeasure.isOpen_quarter : IsOpen ObeliskV3M.MirrorMeasure.quarter
-/
#guard_msgs in
#check ObeliskV3M.MirrorMeasure.isOpen_quarter

/--
info: 'ObeliskV3M.MirrorMeasure.measurableSet_quarter' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3M.MirrorMeasure.measurableSet_quarter

/--
info: ObeliskV3M.MirrorMeasure.measurableSet_quarter : MeasurableSet ObeliskV3M.MirrorMeasure.quarter
-/
#guard_msgs in
#check ObeliskV3M.MirrorMeasure.measurableSet_quarter

/--
info: 'ObeliskV3M.MirrorMeasure.mirrorPt_apply' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3M.MirrorMeasure.mirrorPt_apply

/--
info: ObeliskV3M.MirrorMeasure.mirrorPt_apply (p : ObeliskV3M.ConeMirror.Point) :
  ObeliskV3M.ConeMirror.mirrorPt p = (((1 - p.2) / ‖p.1‖) • p.1, 1 - ‖p.1‖)
-/
#guard_msgs in
#check ObeliskV3M.MirrorMeasure.mirrorPt_apply

/--
info: 'ObeliskV3M.MirrorMeasure.mapsTo_mirrorPt_quarter' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3M.MirrorMeasure.mapsTo_mirrorPt_quarter

/--
info: ObeliskV3M.MirrorMeasure.mapsTo_mirrorPt_quarter :
  Set.MapsTo ObeliskV3M.ConeMirror.mirrorPt ObeliskV3M.MirrorMeasure.quarter ObeliskV3M.MirrorMeasure.quarter
-/
#guard_msgs in
#check ObeliskV3M.MirrorMeasure.mapsTo_mirrorPt_quarter

/--
info: 'ObeliskV3M.MirrorMeasure.injOn_mirrorPt_quarter' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3M.MirrorMeasure.injOn_mirrorPt_quarter

/--
info: ObeliskV3M.MirrorMeasure.injOn_mirrorPt_quarter :
  Set.InjOn ObeliskV3M.ConeMirror.mirrorPt ObeliskV3M.MirrorMeasure.quarter
-/
#guard_msgs in
#check ObeliskV3M.MirrorMeasure.injOn_mirrorPt_quarter

/--
info: 'ObeliskV3M.MirrorMeasure.image_mirrorPt_quarter' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3M.MirrorMeasure.image_mirrorPt_quarter

/--
info: ObeliskV3M.MirrorMeasure.image_mirrorPt_quarter :
  ObeliskV3M.ConeMirror.mirrorPt '' ObeliskV3M.MirrorMeasure.quarter = ObeliskV3M.MirrorMeasure.quarter
-/
#guard_msgs in
#check ObeliskV3M.MirrorMeasure.image_mirrorPt_quarter

/--
info: def ObeliskV3M.MirrorMeasure.mirrorDeriv : ObeliskV3M.ConeMirror.Point →
  ObeliskV3M.ConeMirror.Point →L[ℝ] ObeliskV3M.ConeMirror.Point :=
fun (p : ObeliskV3M.ConeMirror.Point) =>
  (((1 - p.2) / ‖p.1‖) • ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin 2)) ℝ +
        (-((1 - p.2) / ‖p.1‖ ^ 3) •
                (innerSL ℝ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) p.1 ∘SL
                  ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin 2)) ℝ -
              ‖p.1‖⁻¹ • ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin 2)) ℝ).smulRight
          p.1).prod
    (-(‖p.1‖⁻¹ •
        (innerSL ℝ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) p.1 ∘SL
          ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin 2)) ℝ))
-/
#guard_msgs in
#print ObeliskV3M.MirrorMeasure.mirrorDeriv

/--
info: 'ObeliskV3M.MirrorMeasure.hasFDerivAt_mirrorPt' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3M.MirrorMeasure.hasFDerivAt_mirrorPt

/--
info: ObeliskV3M.MirrorMeasure.hasFDerivAt_mirrorPt {p : ObeliskV3M.ConeMirror.Point} (hr : 0 < ‖p.1‖) :
  HasFDerivAt ObeliskV3M.ConeMirror.mirrorPt (ObeliskV3M.MirrorMeasure.mirrorDeriv p) p
-/
#guard_msgs in
#check ObeliskV3M.MirrorMeasure.hasFDerivAt_mirrorPt

/--
info: def ObeliskV3M.MirrorMeasure.basisPoint : Module.Basis (Fin 2 ⊕ Unit) ℝ ObeliskV3M.ConeMirror.Point :=
(EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.prod (Module.Basis.singleton Unit ℝ)
-/
#guard_msgs in
#print ObeliskV3M.MirrorMeasure.basisPoint

/--
info: def ObeliskV3M.MirrorMeasure.basisIndex : Fin 2 ⊕ Unit ≃ Fin 3 :=
((Equiv.refl (Fin 2)).sumCongr (Equiv.equivPUnit (Fin 1)).symm).trans finSumFinEquiv
-/
#guard_msgs in
#print ObeliskV3M.MirrorMeasure.basisIndex

/--
info: 'ObeliskV3M.MirrorMeasure.det_mirrorDeriv' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3M.MirrorMeasure.det_mirrorDeriv

/--
info: ObeliskV3M.MirrorMeasure.det_mirrorDeriv {p : ObeliskV3M.ConeMirror.Point} (hr : 0 < ‖p.1‖) :
  (ObeliskV3M.MirrorMeasure.mirrorDeriv p).det = -((1 - p.2) / ‖p.1‖)
-/
#guard_msgs in
#check ObeliskV3M.MirrorMeasure.det_mirrorDeriv

/--
info: 'ObeliskV3M.MirrorMeasure.abs_det_mirrorDeriv' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3M.MirrorMeasure.abs_det_mirrorDeriv

/--
info: ObeliskV3M.MirrorMeasure.abs_det_mirrorDeriv {p : ObeliskV3M.ConeMirror.Point}
  (hp : p ∈ ObeliskV3M.MirrorMeasure.quarter) : |(ObeliskV3M.MirrorMeasure.mirrorDeriv p).det| = (1 - p.2) / ‖p.1‖
-/
#guard_msgs in
#check ObeliskV3M.MirrorMeasure.abs_det_mirrorDeriv

/--
info: 'ObeliskV3M.MirrorMeasure.integral_mirror_quarter' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3M.MirrorMeasure.integral_mirror_quarter

/--
info: ObeliskV3M.MirrorMeasure.integral_mirror_quarter (f : ObeliskV3M.ConeMirror.Point → ℝ) :
  ∫ (p : ObeliskV3M.ConeMirror.Point) in ObeliskV3M.MirrorMeasure.quarter,
      (1 - p.2) / ‖p.1‖ * f (ObeliskV3M.ConeMirror.mirrorPt p) =
    ∫ (p : ObeliskV3M.ConeMirror.Point) in ObeliskV3M.MirrorMeasure.quarter, f p
-/
#guard_msgs in
#check ObeliskV3M.MirrorMeasure.integral_mirror_quarter

/--
info: 'ObeliskV3M.MirrorMeasure.integrableOn_mirror_quarter' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3M.MirrorMeasure.integrableOn_mirror_quarter

/--
info: ObeliskV3M.MirrorMeasure.integrableOn_mirror_quarter (f : ObeliskV3M.ConeMirror.Point → ℝ) :
  MeasureTheory.IntegrableOn
      (fun (p : ObeliskV3M.ConeMirror.Point) => (1 - p.2) / ‖p.1‖ * f (ObeliskV3M.ConeMirror.mirrorPt p))
      ObeliskV3M.MirrorMeasure.quarter MeasureTheory.volume ↔
    MeasureTheory.IntegrableOn f ObeliskV3M.MirrorMeasure.quarter MeasureTheory.volume
-/
#guard_msgs in
#check ObeliskV3M.MirrorMeasure.integrableOn_mirror_quarter

/-! ## `ObeliskV6/Analysis/V3/NonGaussianPorts.lean` -/

/--
info: 'ObeliskV3M.NonGaussianPorts.robbins_pointwise' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3M.NonGaussianPorts.robbins_pointwise

/--
info: ObeliskV3M.NonGaussianPorts.robbins_pointwise (q : ℝ) (n : ℕ) :
  q * (Real.exp (-q) * q ^ n / (↑n.factorial : ℝ)) =
    ((↑n : ℝ) + 1) * (Real.exp (-q) * q ^ (n + 1) / (↑(n + 1).factorial : ℝ))
-/
#guard_msgs in
#check ObeliskV3M.NonGaussianPorts.robbins_pointwise

/--
info: 'ObeliskV3M.NonGaussianPorts.robbins_finite' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3M.NonGaussianPorts.robbins_finite

/--
info: ObeliskV3M.NonGaussianPorts.robbins_finite.{u_1} {ι : Type u_1} (s : Finset ι) (w q : ι → ℝ) (n : ℕ) :
  ∑ i ∈ s, w i * (q i * (Real.exp (-q i) * q i ^ n / (↑n.factorial : ℝ))) =
    ((↑n : ℝ) + 1) * ∑ i ∈ s, w i * (Real.exp (-q i) * q i ^ (n + 1) / (↑(n + 1).factorial : ℝ))
-/
#guard_msgs in
#check ObeliskV3M.NonGaussianPorts.robbins_finite

/--
info: 'ObeliskV3M.NonGaussianPorts.same_port_counts_sufficient' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3M.NonGaussianPorts.same_port_counts_sufficient

/--
info: ObeliskV3M.NonGaussianPorts.same_port_counts_sufficient (q a₁ a₂ : ℝ) (n₁ n₂ : ℕ) :
  Real.exp (-(a₁ * q)) * (a₁ * q) ^ n₁ * (Real.exp (-(a₂ * q)) * (a₂ * q) ^ n₂) =
    a₁ ^ n₁ * a₂ ^ n₂ * (Real.exp (-((a₁ + a₂) * q)) * q ^ (n₁ + n₂))
-/
#guard_msgs in
#check ObeliskV3M.NonGaussianPorts.same_port_counts_sufficient

/--
info: 'ObeliskV3M.NonGaussianPorts.mixture_silence' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3M.NonGaussianPorts.mixture_silence

/--
info: ObeliskV3M.NonGaussianPorts.mixture_silence.{u_1, u_2} {k : Type u_1} {ι : Type u_2} [Fintype k] (s : Finset ι)
  (w : ι → ℝ) (hw : ∀ i ∈ s, 0 ≤ w i) (m : ι → k → ℂ) (C : ι → Matrix k k ℂ) (hC : ∀ i ∈ s, (C i).PosSemidef)
  (b : k → ℂ) (h0 : star b ⬝ᵥ (∑ i ∈ s, (↑(w i) : ℂ) • (Matrix.vecMulVec (m i) (star (m i)) + C i)).mulVec b = 0)
  (i : ι) : i ∈ s → 0 < w i → star b ⬝ᵥ m i = 0 ∧ (C i).mulVec b = 0
-/
#guard_msgs in
#check ObeliskV3M.NonGaussianPorts.mixture_silence

/--
info: 'ObeliskV3M.NonGaussianPorts.noclick_port_mean' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3M.NonGaussianPorts.noclick_port_mean

/--
info: ObeliskV3M.NonGaussianPorts.noclick_port_mean.{u_1, u_2} {n : Type u_1} {p : Type u_2} [Fintype n] [Fintype p]
  [DecidableEq p] (H : Matrix p n ℝ) (P : Matrix n n ℝ) (μ : n → ℝ) (hS : IsUnit (1 + H * P * H.transpose).det) :
  H.mulVec (μ - (P * H.transpose * (1 + H * P * H.transpose)⁻¹).mulVec (H.mulVec μ)) =
    (1 + H * P * H.transpose)⁻¹.mulVec (H.mulVec μ)
-/
#guard_msgs in
#check ObeliskV3M.NonGaussianPorts.noclick_port_mean

/--
info: def ObeliskV3M.NonGaussianPorts.Splus : List (ℤ × ℤ × ℤ) :=
[(1, 1, 1), (1, -1, -1), (-1, 1, -1), (-1, -1, 1)]
-/
#guard_msgs in
#print ObeliskV3M.NonGaussianPorts.Splus

/--
info: def ObeliskV3M.NonGaussianPorts.Sminus : List (ℤ × ℤ × ℤ) :=
[(-1, -1, -1), (-1, 1, 1), (1, -1, 1), (1, 1, -1)]
-/
#guard_msgs in
#print ObeliskV3M.NonGaussianPorts.Sminus

/--
info: 'ObeliskV3M.NonGaussianPorts.sminus_eq_neg' does not depend on any axioms
-/
#guard_msgs in
#print axioms ObeliskV3M.NonGaussianPorts.sminus_eq_neg

/--
info: ObeliskV3M.NonGaussianPorts.sminus_eq_neg :
  ObeliskV3M.NonGaussianPorts.Sminus = List.map (fun (x : ℤ × ℤ × ℤ) => -x) ObeliskV3M.NonGaussianPorts.Splus
-/
#guard_msgs in
#check ObeliskV3M.NonGaussianPorts.sminus_eq_neg

/--
info: 'ObeliskV3M.NonGaussianPorts.splus_parity' does not depend on any axioms
-/
#guard_msgs in
#print axioms ObeliskV3M.NonGaussianPorts.splus_parity

/--
info: ObeliskV3M.NonGaussianPorts.splus_parity (x : ℤ × ℤ × ℤ) :
  x ∈ ObeliskV3M.NonGaussianPorts.Splus → x.1 * x.2.1 * x.2.2 = 1
-/
#guard_msgs in
#check ObeliskV3M.NonGaussianPorts.splus_parity

/--
info: 'ObeliskV3M.NonGaussianPorts.sminus_parity' does not depend on any axioms
-/
#guard_msgs in
#print axioms ObeliskV3M.NonGaussianPorts.sminus_parity

/--
info: ObeliskV3M.NonGaussianPorts.sminus_parity (x : ℤ × ℤ × ℤ) :
  x ∈ ObeliskV3M.NonGaussianPorts.Sminus → x.1 * x.2.1 * x.2.2 = -1
-/
#guard_msgs in
#check ObeliskV3M.NonGaussianPorts.sminus_parity

/--
info: 'ObeliskV3M.NonGaussianPorts.parity_partition' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3M.NonGaussianPorts.parity_partition

/--
info: ObeliskV3M.NonGaussianPorts.parity_partition :
  (ObeliskV3M.NonGaussianPorts.Splus ++ ObeliskV3M.NonGaussianPorts.Sminus).Perm
    [(1, 1, 1), (1, 1, -1), (1, -1, 1), (1, -1, -1), (-1, 1, 1), (-1, 1, -1), (-1, -1, 1), (-1, -1, -1)]
-/
#guard_msgs in
#check ObeliskV3M.NonGaussianPorts.parity_partition

/--
info: 'ObeliskV3M.NonGaussianPorts.even_statistic_blind' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3M.NonGaussianPorts.even_statistic_blind

/--
info: ObeliskV3M.NonGaussianPorts.even_statistic_blind (F : ℤ × ℤ × ℤ → ℝ) (hF : ∀ (x : ℤ × ℤ × ℤ), F (-x) = F x) :
  (List.map F ObeliskV3M.NonGaussianPorts.Splus).sum = (List.map F ObeliskV3M.NonGaussianPorts.Sminus).sum
-/
#guard_msgs in
#check ObeliskV3M.NonGaussianPorts.even_statistic_blind

/--
info: 'ObeliskV3M.NonGaussianPorts.pair_products_equal' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3M.NonGaussianPorts.pair_products_equal

/--
info: ObeliskV3M.NonGaussianPorts.pair_products_equal :
  (List.map (fun (x : ℤ × ℤ × ℤ) => (x.1 * x.2.1, x.2.1 * x.2.2)) ObeliskV3M.NonGaussianPorts.Splus).Perm
    (List.map (fun (x : ℤ × ℤ × ℤ) => (x.1 * x.2.1, x.2.1 * x.2.2)) ObeliskV3M.NonGaussianPorts.Sminus)
-/
#guard_msgs in
#check ObeliskV3M.NonGaussianPorts.pair_products_equal

/--
info: 'ObeliskV3M.NonGaussianPorts.separation_is_top_walsh' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3M.NonGaussianPorts.separation_is_top_walsh

/--
info: ObeliskV3M.NonGaussianPorts.separation_is_top_walsh (Q : ℤ × ℤ × ℤ → ℝ) :
  (List.map Q ObeliskV3M.NonGaussianPorts.Splus).sum - (List.map Q ObeliskV3M.NonGaussianPorts.Sminus).sum =
    Q (1, 1, 1) - Q (1, 1, -1) - Q (1, -1, 1) + Q (1, -1, -1) - Q (-1, 1, 1) + Q (-1, 1, -1) + Q (-1, -1, 1) -
      Q (-1, -1, -1)
-/
#guard_msgs in
#check ObeliskV3M.NonGaussianPorts.separation_is_top_walsh

/--
info: 'ObeliskV3M.NonGaussianPorts.linear_moments' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3M.NonGaussianPorts.linear_moments

/--
info: ObeliskV3M.NonGaussianPorts.linear_moments (c₁ c₂ c₃ : ℝ) :
  have L := fun (x : ℤ × ℤ × ℤ) => c₁ * (↑x.1 : ℝ) + c₂ * (↑x.2.1 : ℝ) + c₃ * (↑x.2.2 : ℝ);
  (List.map L ObeliskV3M.NonGaussianPorts.Splus).sum = 0 ∧
    (List.map L ObeliskV3M.NonGaussianPorts.Sminus).sum = 0 ∧
      (List.map (fun (x : ℤ × ℤ × ℤ) => L x ^ 2) ObeliskV3M.NonGaussianPorts.Splus).sum =
          (List.map (fun (x : ℤ × ℤ × ℤ) => L x ^ 2) ObeliskV3M.NonGaussianPorts.Sminus).sum ∧
        (List.map (fun (x : ℤ × ℤ × ℤ) => L x ^ 3) ObeliskV3M.NonGaussianPorts.Splus).sum = 24 * c₁ * c₂ * c₃ ∧
          (List.map (fun (x : ℤ × ℤ × ℤ) => L x ^ 3) ObeliskV3M.NonGaussianPorts.Sminus).sum = -24 * c₁ * c₂ * c₃
-/
#guard_msgs in
#check ObeliskV3M.NonGaussianPorts.linear_moments

/--
info: 'ObeliskV3M.NonGaussianPorts.triple_port_product' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3M.NonGaussianPorts.triple_port_product

/--
info: ObeliskV3M.NonGaussianPorts.triple_port_product (amp : ℝ) :
  (List.map (fun (x : ℤ × ℤ × ℤ) => amp * (↑x.1 : ℝ) * (amp * (↑x.2.1 : ℝ)) * (amp * (↑x.2.2 : ℝ)))
          ObeliskV3M.NonGaussianPorts.Splus).sum =
      4 * amp ^ 3 ∧
    (List.map (fun (x : ℤ × ℤ × ℤ) => amp * (↑x.1 : ℝ) * (amp * (↑x.2.1 : ℝ)) * (amp * (↑x.2.2 : ℝ)))
          ObeliskV3M.NonGaussianPorts.Sminus).sum =
      -4 * amp ^ 3
-/
#guard_msgs in
#check ObeliskV3M.NonGaussianPorts.triple_port_product

/--
info: 'ObeliskV3M.NonGaussianPorts.trace_reduction_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3M.NonGaussianPorts.trace_reduction_le

/--
info: ObeliskV3M.NonGaussianPorts.trace_reduction_le.{u_1} {ι : Type u_1} (s : Finset ι) (wt lam : ι → ℝ) (L c : ℝ)
  (hwt : ∀ i ∈ s, 0 ≤ wt i) (hsum : ∑ i ∈ s, wt i = 1) (hl0 : ∀ i ∈ s, 0 ≤ lam i) (hlL : ∀ i ∈ s, lam i ≤ L)
  (hc : 0 < c) : (∑ i ∈ s, wt i * lam i ^ 2) / (∑ i ∈ s, wt i * lam i + c) ≤ L ^ 2 / (L + c)
-/
#guard_msgs in
#check ObeliskV3M.NonGaussianPorts.trace_reduction_le

/--
info: 'ObeliskV3M.NonGaussianPorts.zeta_schedules' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3M.NonGaussianPorts.zeta_schedules

/--
info: ObeliskV3M.NonGaussianPorts.zeta_schedules (p ν ζ : ℝ) (hp : 0 < p) (hν : 0 < ν) (hζ0 : 0 ≤ ζ) (hζ1 : ζ ≤ 1) :
  have v₁ := p * ν / (ν + (1 - ζ) * p);
  v₁ * ν / (ν + ζ * v₁) = p * ν / (ν + p)
-/
#guard_msgs in
#check ObeliskV3M.NonGaussianPorts.zeta_schedules

/--
info: 'ObeliskV3M.NonGaussianPorts.zeta_star_foc' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3M.NonGaussianPorts.zeta_star_foc

/--
info: ObeliskV3M.NonGaussianPorts.zeta_star_foc (p pp ν w : ℝ) (hp : 0 < p) (hpp : 0 < pp) (hw : 0 < w) :
  have z := (w * pp * (ν + p) - p * ν) / ((1 + w) * p * pp);
  w * pp * (ν + (1 - z) * p) = p * (ν + z * pp)
-/
#guard_msgs in
#check ObeliskV3M.NonGaussianPorts.zeta_star_foc

/--
info: 'ObeliskV3M.NonGaussianPorts.helstrom_ge_quarter' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3M.NonGaussianPorts.helstrom_ge_quarter

/--
info: ObeliskV3M.NonGaussianPorts.helstrom_ge_quarter (F : ℝ) (h0 : 0 ≤ F) (h1 : F ≤ 1) : F / 4 ≤ (1 - √(1 - F)) / 2
-/
#guard_msgs in
#check ObeliskV3M.NonGaussianPorts.helstrom_ge_quarter

/--
info: 'ObeliskV3M.NonGaussianPorts.ring_cancel' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3M.NonGaussianPorts.ring_cancel

/--
info: ObeliskV3M.NonGaussianPorts.ring_cancel (x : ℂ) (K : ℕ) (hK : x ^ K = 1) (hx : x ≠ 1) : ∑ j ∈ Finset.range K, x ^ j = 0
-/
#guard_msgs in
#check ObeliskV3M.NonGaussianPorts.ring_cancel

/--
info: 'ObeliskV3M.NonGaussianPorts.ring_phase_moment_vanishes' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3M.NonGaussianPorts.ring_phase_moment_vanishes

/--
info: ObeliskV3M.NonGaussianPorts.ring_phase_moment_vanishes (K d : ℕ) (hK : K ≠ 0) (hd : ¬K ∣ d) :
  ∑ j ∈ Finset.range K, (Complex.exp (2 * (↑Real.pi : ℂ) * Complex.I / (↑K : ℂ)) ^ j) ^ d = 0
-/
#guard_msgs in
#check ObeliskV3M.NonGaussianPorts.ring_phase_moment_vanishes

/--
info: 'ObeliskV3M.NonGaussianPorts.merge_second_moment' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3M.NonGaussianPorts.merge_second_moment

/--
info: ObeliskV3M.NonGaussianPorts.merge_second_moment.{u_1} {n : Type u_1} (w₁ w₂ : ℝ) (hW : w₁ + w₂ ≠ 0) (μ₁ μ₂ : n → ℝ)
  (P₁ P₂ : Matrix n n ℝ) :
  have W := w₁ + w₂;
  have μ := (1 / W) • (w₁ • μ₁ + w₂ • μ₂);
  have P := (1 / W) • (w₁ • (P₁ + Matrix.vecMulVec (μ₁ - μ) (μ₁ - μ)) + w₂ • (P₂ + Matrix.vecMulVec (μ₂ - μ) (μ₂ - μ)));
  w₁ • (P₁ + Matrix.vecMulVec μ₁ μ₁) + w₂ • (P₂ + Matrix.vecMulVec μ₂ μ₂) = W • (P + Matrix.vecMulVec μ μ)
-/
#guard_msgs in
#check ObeliskV3M.NonGaussianPorts.merge_second_moment

/--
info: 'ObeliskV3M.NonGaussianPorts.runnalls_trace' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3M.NonGaussianPorts.runnalls_trace

/--
info: ObeliskV3M.NonGaussianPorts.runnalls_trace.{u_1} {n : Type u_1} [Fintype n] [DecidableEq n] (P X₁ X₂ : Matrix n n ℝ)
  (w₁ w₂ : ℝ) (hP : IsUnit P.det) (h : w₁ • X₁ + w₂ • X₂ = (w₁ + w₂) • P) :
  (P⁻¹ * (w₁ • X₁ + w₂ • X₂)).trace = (w₁ + w₂) * (↑(Fintype.card n) : ℝ)
-/
#guard_msgs in
#check ObeliskV3M.NonGaussianPorts.runnalls_trace

/--
info: 'ObeliskV3M.NonGaussianPorts.posterior_mean_cubic' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3M.NonGaussianPorts.posterior_mean_cubic

/--
info: ObeliskV3M.NonGaussianPorts.posterior_mean_cubic (ν : ℝ) :
  (List.map (fun (x : ℤ × ℤ × ℤ) => (↑x.1 : ℝ) / (1 + ν) * ((↑x.2.1 : ℝ) / (1 + ν)) * ((↑x.2.2 : ℝ) / (1 + ν)))
          ObeliskV3M.NonGaussianPorts.Splus).sum =
      4 * (1 / (1 + ν)) ^ 3 ∧
    (List.map (fun (x : ℤ × ℤ × ℤ) => (↑x.1 : ℝ) / (1 + ν) * ((↑x.2.1 : ℝ) / (1 + ν)) * ((↑x.2.2 : ℝ) / (1 + ν)))
          ObeliskV3M.NonGaussianPorts.Sminus).sum =
      -4 * (1 / (1 + ν)) ^ 3
-/
#guard_msgs in
#check ObeliskV3M.NonGaussianPorts.posterior_mean_cubic

/--
info: 'ObeliskV3M.NonGaussianPorts.native_triple_product_perm' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3M.NonGaussianPorts.native_triple_product_perm

/--
info: ObeliskV3M.NonGaussianPorts.native_triple_product_perm (M : Fin 3 → Fin 3 → ℝ) :
  have y := fun (x : ℤ × ℤ × ℤ) (j : Fin 3) => M j 0 * (↑x.1 : ℝ) + M j 1 * (↑x.2.1 : ℝ) + M j 2 * (↑x.2.2 : ℝ);
  have perm :=
    M 0 0 * M 1 1 * M 2 2 + M 0 0 * M 1 2 * M 2 1 + M 0 1 * M 1 0 * M 2 2 + M 0 1 * M 1 2 * M 2 0 +
        M 0 2 * M 1 0 * M 2 1 +
      M 0 2 * M 1 1 * M 2 0;
  (List.map (fun (x : ℤ × ℤ × ℤ) => y x 0 * y x 1 * y x 2) ObeliskV3M.NonGaussianPorts.Splus).sum = 4 * perm ∧
    (List.map (fun (x : ℤ × ℤ × ℤ) => y x 0 * y x 1 * y x 2) ObeliskV3M.NonGaussianPorts.Sminus).sum = -4 * perm
-/
#guard_msgs in
#check ObeliskV3M.NonGaussianPorts.native_triple_product_perm

/--
info: def ObeliskV3M.NonGaussianPorts.Pce : Matrix (Fin 4) (Fin 4) ℚ :=
!![2, 0, 0, 0; 0, 1, 0, 0; 0, 0, 1, 3; 0, 0, 3, 10]
-/
#guard_msgs in
#print ObeliskV3M.NonGaussianPorts.Pce

/--
info: 'ObeliskV3M.NonGaussianPorts.counterexample_blocks' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3M.NonGaussianPorts.counterexample_blocks

/--
info: ObeliskV3M.NonGaussianPorts.counterexample_blocks :
  ObeliskV3M.NonGaussianPorts.Pce 0 0 = 2 ∧
    ObeliskV3M.NonGaussianPorts.Pce 0 2 = 0 ∧
      ObeliskV3M.NonGaussianPorts.Pce 2 2 = 1 ∧
        (ObeliskV3M.NonGaussianPorts.Pce * ObeliskV3M.NonGaussianPorts.Pce) 0 0 = 4 ∧
          (ObeliskV3M.NonGaussianPorts.Pce * ObeliskV3M.NonGaussianPorts.Pce) 0 2 = 0 ∧
            (ObeliskV3M.NonGaussianPorts.Pce * ObeliskV3M.NonGaussianPorts.Pce) 2 2 = 10
-/
#guard_msgs in
#check ObeliskV3M.NonGaussianPorts.counterexample_blocks

/--
info: 'ObeliskV3M.NonGaussianPorts.declared_port_eig_quotient' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3M.NonGaussianPorts.declared_port_eig_quotient

/--
info: ObeliskV3M.NonGaussianPorts.declared_port_eig_quotient (v₁ v₂ : ℝ) (h : v₁ ^ 2 + v₂ ^ 2 = 1) : 2 * v₁ ^ 2 + v₂ ^ 2 ≤ 2
-/
#guard_msgs in
#check ObeliskV3M.NonGaussianPorts.declared_port_eig_quotient

/--
info: 'ObeliskV3M.NonGaussianPorts.declared_port_trace_quotient' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3M.NonGaussianPorts.declared_port_trace_quotient

/--
info: ObeliskV3M.NonGaussianPorts.declared_port_trace_quotient (v₁ v₂ : ℝ) (h : v₁ ^ 2 + v₂ ^ 2 = 1) :
  (4 * v₁ ^ 2 + 10 * v₂ ^ 2) / (3 * v₁ ^ 2 + 2 * v₂ ^ 2) ≤ 5 ∧
    (4 * 0 ^ 2 + 10 * 1 ^ 2) / (3 * 0 ^ 2 + 2 * 1 ^ 2) = 5 ∧ (4 * 1 ^ 2 + 10 * 0 ^ 2) / (3 * 1 ^ 2 + 2 * 0 ^ 2) = 4 / 3
-/
#guard_msgs in
#check ObeliskV3M.NonGaussianPorts.declared_port_trace_quotient

/--
info: 'ObeliskV3M.NonGaussianPorts.predictive_merge_commutes' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3M.NonGaussianPorts.predictive_merge_commutes

/--
info: ObeliskV3M.NonGaussianPorts.predictive_merge_commutes (w₁ w₂ a₁ a₂ d₁ d₂ ν : ℝ) (hW : w₁ + w₂ ≠ 0) :
  have d := (w₁ * d₁ + w₂ * d₂) / (w₁ + w₂);
  (w₁ * (a₁ + (d₁ - d) ^ 2) + w₂ * (a₂ + (d₂ - d) ^ 2)) / (w₁ + w₂) + ν =
    (w₁ * (a₁ + ν + (d₁ - d) ^ 2) + w₂ * (a₂ + ν + (d₂ - d) ^ 2)) / (w₁ + w₂)
-/
#guard_msgs in
#check ObeliskV3M.NonGaussianPorts.predictive_merge_commutes

/-! ## `ObeliskV6/Analysis/V3/PolarBridge.lean` -/

/--
info: 'ObeliskV3M.PolarBridge.PolarData.Pc_herm' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3M.PolarBridge.PolarData.Pc_herm

/--
info: ObeliskV3M.PolarBridge.PolarData.Pc_herm.{u_1, u_2} {T : Type u_1} {m : Type u_2} [Fintype T] [Fintype m]
  (d : ObeliskV3M.PolarBridge.PolarData T m) : d.Pc.conjTranspose = d.Pc
-/
#guard_msgs in
#check ObeliskV3M.PolarBridge.PolarData.Pc_herm

/--
info: 'ObeliskV3M.PolarBridge.PolarData.Q_mul_Pc' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3M.PolarBridge.PolarData.Q_mul_Pc

/--
info: ObeliskV3M.PolarBridge.PolarData.Q_mul_Pc.{u_1, u_2} {T : Type u_1} {m : Type u_2} [Fintype T] [Fintype m]
  (d : ObeliskV3M.PolarBridge.PolarData T m) : d.Q * d.Pc = d.Q
-/
#guard_msgs in
#check ObeliskV3M.PolarBridge.PolarData.Q_mul_Pc

/--
info: 'ObeliskV3M.PolarBridge.PolarData.Pc_mul_QH' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3M.PolarBridge.PolarData.Pc_mul_QH

/--
info: ObeliskV3M.PolarBridge.PolarData.Pc_mul_QH.{u_1, u_2} {T : Type u_1} {m : Type u_2} [Fintype T] [Fintype m]
  (d : ObeliskV3M.PolarBridge.PolarData T m) : d.Pc * d.Q.conjTranspose = d.Q.conjTranspose
-/
#guard_msgs in
#check ObeliskV3M.PolarBridge.PolarData.Pc_mul_QH

/--
info: 'ObeliskV3M.PolarBridge.PolarData.S_mul_Pc' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3M.PolarBridge.PolarData.S_mul_Pc

/--
info: ObeliskV3M.PolarBridge.PolarData.S_mul_Pc.{u_1, u_2} {T : Type u_1} {m : Type u_2} [Fintype T] [Fintype m]
  (d : ObeliskV3M.PolarBridge.PolarData T m) : d.S * d.Pc = d.S
-/
#guard_msgs in
#check ObeliskV3M.PolarBridge.PolarData.S_mul_Pc

/--
info: 'ObeliskV3M.PolarBridge.PolarData.BH_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3M.PolarBridge.PolarData.BH_eq

/--
info: ObeliskV3M.PolarBridge.PolarData.BH_eq.{u_1, u_2} {T : Type u_1} {m : Type u_2} [Fintype T] [Fintype m]
  (d : ObeliskV3M.PolarBridge.PolarData T m) : d.B.conjTranspose = d.S * d.Q.conjTranspose
-/
#guard_msgs in
#check ObeliskV3M.PolarBridge.PolarData.BH_eq

/--
info: 'ObeliskV3M.PolarBridge.PolarData.B_mul_Pc' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3M.PolarBridge.PolarData.B_mul_Pc

/--
info: ObeliskV3M.PolarBridge.PolarData.B_mul_Pc.{u_1, u_2} {T : Type u_1} {m : Type u_2} [Fintype T] [Fintype m]
  (d : ObeliskV3M.PolarBridge.PolarData T m) : d.B * d.Pc = d.B
-/
#guard_msgs in
#check ObeliskV3M.PolarBridge.PolarData.B_mul_Pc

/--
info: 'ObeliskV3M.PolarBridge.PolarData.BH_mul_Q' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3M.PolarBridge.PolarData.BH_mul_Q

/--
info: ObeliskV3M.PolarBridge.PolarData.BH_mul_Q.{u_1, u_2} {T : Type u_1} {m : Type u_2} [Fintype T] [Fintype m]
  (d : ObeliskV3M.PolarBridge.PolarData T m) : d.B.conjTranspose * d.Q = d.S
-/
#guard_msgs in
#check ObeliskV3M.PolarBridge.PolarData.BH_mul_Q

/--
info: 'ObeliskV3M.PolarBridge.PolarData.Pi_mul_Q' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3M.PolarBridge.PolarData.Pi_mul_Q

/--
info: ObeliskV3M.PolarBridge.PolarData.Pi_mul_Q.{u_1, u_2} {T : Type u_1} {m : Type u_2} [Fintype T] [Fintype m]
  (d : ObeliskV3M.PolarBridge.PolarData T m) : d.Pi * d.Q = d.Q
-/
#guard_msgs in
#check ObeliskV3M.PolarBridge.PolarData.Pi_mul_Q

/--
info: 'ObeliskV3M.PolarBridge.PolarData.QH_mul_Pi' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3M.PolarBridge.PolarData.QH_mul_Pi

/--
info: ObeliskV3M.PolarBridge.PolarData.QH_mul_Pi.{u_1, u_2} {T : Type u_1} {m : Type u_2} [Fintype T] [Fintype m]
  (d : ObeliskV3M.PolarBridge.PolarData T m) : d.Q.conjTranspose * d.Pi = d.Q.conjTranspose
-/
#guard_msgs in
#check ObeliskV3M.PolarBridge.PolarData.QH_mul_Pi

/--
info: def ObeliskV3M.PolarBridge.PolarData.W.{u_1, u_2} : {T : Type u_1} →
  {m : Type u_2} →
    [inst : Fintype T] → [inst_1 : Fintype m] → ObeliskV3M.PolarBridge.PolarData T m → Matrix (T ⊕ m) m ℂ :=
fun {T : Type u_1} {m : Type u_2} [Fintype T] [Fintype m] (d : ObeliskV3M.PolarBridge.PolarData T m) =>
  (↑√2 : ℂ)⁻¹ • d.Q.fromRows d.Pc
-/
#guard_msgs in
#print ObeliskV3M.PolarBridge.PolarData.W

/--
info: def ObeliskV3M.PolarBridge.PolarData.K.{u_1, u_2} : {T : Type u_1} →
  {m : Type u_2} →
    [inst : Fintype T] → [inst_1 : Fintype m] → ObeliskV3M.PolarBridge.PolarData T m → Matrix (T ⊕ m) (T ⊕ m) ℂ :=
fun {T : Type u_1} {m : Type u_2} [Fintype T] [Fintype m] (d : ObeliskV3M.PolarBridge.PolarData T m) =>
  Matrix.fromBlocks 0 d.B d.B.conjTranspose 0
-/
#guard_msgs in
#print ObeliskV3M.PolarBridge.PolarData.K

/--
info: 'ObeliskV3M.PolarBridge.PolarData.K_mul_W' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3M.PolarBridge.PolarData.K_mul_W

/--
info: ObeliskV3M.PolarBridge.PolarData.K_mul_W.{u_1, u_2} {T : Type u_1} {m : Type u_2} [Fintype T] [Fintype m]
  (d : ObeliskV3M.PolarBridge.PolarData T m) : d.K * d.W = d.W * d.S
-/
#guard_msgs in
#check ObeliskV3M.PolarBridge.PolarData.K_mul_W

/--
info: def ObeliskV3M.PolarBridge.PolarData.KH.{u_1, u_2} : {T : Type u_1} →
  {m : Type u_2} →
    [inst : Fintype T] →
      [inst_1 : Fintype m] → ObeliskV3M.PolarBridge.PolarData T m → Matrix m m ℂ → Matrix (T ⊕ m) (T ⊕ m) ℂ :=
fun {T : Type u_1} {m : Type u_2} [Fintype T] [Fintype m] (d : ObeliskV3M.PolarBridge.PolarData T m)
    (H : Matrix m m ℂ) =>
  Matrix.fromBlocks (d.Q * (H - d.S) * d.Q.conjTranspose) d.B d.B.conjTranspose (H - d.S)
-/
#guard_msgs in
#print ObeliskV3M.PolarBridge.PolarData.KH

/--
info: 'ObeliskV3M.PolarBridge.PolarData.KH_mul_W' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3M.PolarBridge.PolarData.KH_mul_W

/--
info: ObeliskV3M.PolarBridge.PolarData.KH_mul_W.{u_1, u_2} {T : Type u_1} {m : Type u_2} [Fintype T] [Fintype m]
  (d : ObeliskV3M.PolarBridge.PolarData T m) (H : Matrix m m ℂ) (hHP : H * d.Pc = H) (hPH : d.Pc * H = H) :
  d.KH H * d.W = d.W * H
-/
#guard_msgs in
#check ObeliskV3M.PolarBridge.PolarData.KH_mul_W

/--
info: def ObeliskV3M.PolarBridge.PolarData.R.{u_1, u_2} : {T : Type u_1} →
  {m : Type u_2} →
    [inst : Fintype T] → [inst_1 : Fintype m] → ObeliskV3M.PolarBridge.PolarData T m → Matrix (T ⊕ m) (T ⊕ m) ℂ :=
fun {T : Type u_1} {m : Type u_2} [Fintype T] [Fintype m] (d : ObeliskV3M.PolarBridge.PolarData T m) =>
  Matrix.fromBlocks 0 d.Q d.Q.conjTranspose 0
-/
#guard_msgs in
#print ObeliskV3M.PolarBridge.PolarData.R

/--
info: def ObeliskV3M.PolarBridge.PolarData.Pfull.{u_1, u_2} : {T : Type u_1} →
  {m : Type u_2} →
    [inst : Fintype T] → [inst_1 : Fintype m] → ObeliskV3M.PolarBridge.PolarData T m → Matrix (T ⊕ m) (T ⊕ m) ℂ :=
fun {T : Type u_1} {m : Type u_2} [Fintype T] [Fintype m] (d : ObeliskV3M.PolarBridge.PolarData T m) =>
  Matrix.fromBlocks d.Pi 0 0 d.Pc
-/
#guard_msgs in
#print ObeliskV3M.PolarBridge.PolarData.Pfull

/--
info: 'ObeliskV3M.PolarBridge.PolarData.R_sq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3M.PolarBridge.PolarData.R_sq

/--
info: ObeliskV3M.PolarBridge.PolarData.R_sq.{u_1, u_2} {T : Type u_1} {m : Type u_2} [Fintype T] [Fintype m]
  (d : ObeliskV3M.PolarBridge.PolarData T m) : d.R * d.R = d.Pfull
-/
#guard_msgs in
#check ObeliskV3M.PolarBridge.PolarData.R_sq

/--
info: 'ObeliskV3M.PolarBridge.PolarData.R_mul_Pfull' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3M.PolarBridge.PolarData.R_mul_Pfull

/--
info: ObeliskV3M.PolarBridge.PolarData.R_mul_Pfull.{u_1, u_2} {T : Type u_1} {m : Type u_2} [Fintype T] [Fintype m]
  (d : ObeliskV3M.PolarBridge.PolarData T m) : d.R * d.Pfull = d.R
-/
#guard_msgs in
#check ObeliskV3M.PolarBridge.PolarData.R_mul_Pfull

/--
info: 'ObeliskV3M.PolarBridge.PolarData.Pfull_mul_R' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3M.PolarBridge.PolarData.Pfull_mul_R

/--
info: ObeliskV3M.PolarBridge.PolarData.Pfull_mul_R.{u_1, u_2} {T : Type u_1} {m : Type u_2} [Fintype T] [Fintype m]
  (d : ObeliskV3M.PolarBridge.PolarData T m) : d.Pfull * d.R = d.R
-/
#guard_msgs in
#check ObeliskV3M.PolarBridge.PolarData.Pfull_mul_R

/--
info: 'ObeliskV3M.PolarBridge.PolarData.R_cube' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3M.PolarBridge.PolarData.R_cube

/--
info: ObeliskV3M.PolarBridge.PolarData.R_cube.{u_1, u_2} {T : Type u_1} {m : Type u_2} [Fintype T] [Fintype m]
  (d : ObeliskV3M.PolarBridge.PolarData T m) : d.R * d.R * d.R = d.R
-/
#guard_msgs in
#check ObeliskV3M.PolarBridge.PolarData.R_cube

/--
info: 'ObeliskV3M.PolarBridge.PolarData.Pfull_idem' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3M.PolarBridge.PolarData.Pfull_idem

/--
info: ObeliskV3M.PolarBridge.PolarData.Pfull_idem.{u_1, u_2} {T : Type u_1} {m : Type u_2} [Fintype T] [Fintype m]
  (d : ObeliskV3M.PolarBridge.PolarData T m) : d.Pfull * d.Pfull = d.Pfull
-/
#guard_msgs in
#check ObeliskV3M.PolarBridge.PolarData.Pfull_idem

/--
info: def ObeliskV3M.PolarBridge.PolarData.N.{u_1, u_2} : {T : Type u_1} →
  {m : Type u_2} →
    [inst : Fintype T] → [inst_1 : Fintype m] → ObeliskV3M.PolarBridge.PolarData T m → Matrix (T ⊕ m) (T ⊕ m) ℂ :=
fun {T : Type u_1} {m : Type u_2} [Fintype T] [Fintype m] (d : ObeliskV3M.PolarBridge.PolarData T m) => (↑√2 : ℂ) • d.R
-/
#guard_msgs in
#print ObeliskV3M.PolarBridge.PolarData.N

/--
info: def ObeliskV3M.PolarBridge.PolarData.eta.{u_1, u_2} : {T : Type u_1} →
  {m : Type u_2} →
    [inst : Fintype T] →
      [inst_1 : Fintype m] →
        ObeliskV3M.PolarBridge.PolarData T m → [DecidableEq T] → [DecidableEq m] → Matrix (T ⊕ m) (T ⊕ m) ℂ :=
fun {T : Type u_1} {m : Type u_2} [Fintype T] [Fintype m] (d : ObeliskV3M.PolarBridge.PolarData T m) [DecidableEq T]
    [DecidableEq m] =>
  2 • d.Pfull - 1
-/
#guard_msgs in
#print ObeliskV3M.PolarBridge.PolarData.eta

/--
info: 'ObeliskV3M.PolarBridge.PolarData.sqrt_two_mul_self' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3M.PolarBridge.PolarData.sqrt_two_mul_self

/--
info: ObeliskV3M.PolarBridge.PolarData.sqrt_two_mul_self : (↑√2 : ℂ) * (↑√2 : ℂ) = 2
-/
#guard_msgs in
#check ObeliskV3M.PolarBridge.PolarData.sqrt_two_mul_self

/--
info: 'ObeliskV3M.PolarBridge.PolarData.N_sq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3M.PolarBridge.PolarData.N_sq

/--
info: ObeliskV3M.PolarBridge.PolarData.N_sq.{u_1, u_2} {T : Type u_1} {m : Type u_2} [Fintype T] [Fintype m]
  (d : ObeliskV3M.PolarBridge.PolarData T m) [DecidableEq T] [DecidableEq m] : d.N * d.N = 1 + d.eta
-/
#guard_msgs in
#check ObeliskV3M.PolarBridge.PolarData.N_sq

/--
info: 'ObeliskV3M.PolarBridge.PolarData.N_mul_eta' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3M.PolarBridge.PolarData.N_mul_eta

/--
info: ObeliskV3M.PolarBridge.PolarData.N_mul_eta.{u_1, u_2} {T : Type u_1} {m : Type u_2} [Fintype T] [Fintype m]
  (d : ObeliskV3M.PolarBridge.PolarData T m) [DecidableEq T] [DecidableEq m] : d.N * d.eta = d.N
-/
#guard_msgs in
#check ObeliskV3M.PolarBridge.PolarData.N_mul_eta

/--
info: 'ObeliskV3M.PolarBridge.PolarData.eta_mul_N' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3M.PolarBridge.PolarData.eta_mul_N

/--
info: ObeliskV3M.PolarBridge.PolarData.eta_mul_N.{u_1, u_2} {T : Type u_1} {m : Type u_2} [Fintype T] [Fintype m]
  (d : ObeliskV3M.PolarBridge.PolarData T m) [DecidableEq T] [DecidableEq m] : d.eta * d.N = d.N
-/
#guard_msgs in
#check ObeliskV3M.PolarBridge.PolarData.eta_mul_N

/--
info: 'ObeliskV3M.PolarBridge.PolarData.eta_sq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3M.PolarBridge.PolarData.eta_sq

/--
info: ObeliskV3M.PolarBridge.PolarData.eta_sq.{u_1, u_2} {T : Type u_1} {m : Type u_2} [Fintype T] [Fintype m]
  (d : ObeliskV3M.PolarBridge.PolarData T m) [DecidableEq T] [DecidableEq m] : d.eta * d.eta = 1
-/
#guard_msgs in
#check ObeliskV3M.PolarBridge.PolarData.eta_sq

/--
info: def ObeliskV3M.PolarBridge.PolarData.Xu.{u_1, u_2} : {T : Type u_1} →
  {m : Type u_2} →
    [inst : Fintype T] →
      [inst_1 : Fintype m] → ObeliskV3M.PolarBridge.PolarData T m → Matrix m m ℂ → Matrix (T ⊕ m) (T ⊕ m) ℂ :=
fun {T : Type u_1} {m : Type u_2} [Fintype T] [Fintype m] (d : ObeliskV3M.PolarBridge.PolarData T m)
    (u : Matrix m m ℂ) =>
  Matrix.fromBlocks (d.Q * u * d.Q.conjTranspose) 0 0 u
-/
#guard_msgs in
#print ObeliskV3M.PolarBridge.PolarData.Xu

/--
info: 'ObeliskV3M.PolarBridge.PolarData.R_comm_Xu' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3M.PolarBridge.PolarData.R_comm_Xu

/--
info: ObeliskV3M.PolarBridge.PolarData.R_comm_Xu.{u_1, u_2} {T : Type u_1} {m : Type u_2} [Fintype T] [Fintype m]
  (d : ObeliskV3M.PolarBridge.PolarData T m) [DecidableEq T] [DecidableEq m] (u : Matrix m m ℂ) (hPu : d.Pc * u = u)
  (huP : u * d.Pc = u) : d.R * d.Xu u = d.Xu u * d.R
-/
#guard_msgs in
#check ObeliskV3M.PolarBridge.PolarData.R_comm_Xu

/--
info: def ObeliskV3M.PolarBridge.PolarData.KM.{u_1, u_2} : {T : Type u_1} →
  {m : Type u_2} →
    [inst : Fintype T] →
      [inst_1 : Fintype m] → ObeliskV3M.PolarBridge.PolarData T m → Matrix m m ℂ → Matrix (T ⊕ m) (T ⊕ m) ℂ :=
fun {T : Type u_1} {m : Type u_2} [Fintype T] [Fintype m] (d : ObeliskV3M.PolarBridge.PolarData T m)
    (M : Matrix m m ℂ) =>
  Matrix.fromBlocks 0 (d.Q * M) (d.Q * M).conjTranspose 0
-/
#guard_msgs in
#print ObeliskV3M.PolarBridge.PolarData.KM

/--
info: 'ObeliskV3M.PolarBridge.PolarData.R_comm_KM' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3M.PolarBridge.PolarData.R_comm_KM

/--
info: ObeliskV3M.PolarBridge.PolarData.R_comm_KM.{u_1, u_2} {T : Type u_1} {m : Type u_2} [Fintype T] [Fintype m]
  (d : ObeliskV3M.PolarBridge.PolarData T m) [DecidableEq T] [DecidableEq m] (M : Matrix m m ℂ)
  (hM : M.conjTranspose = M) (hPM : d.Pc * M = M * d.Pc) : d.R * d.KM M = d.KM M * d.R
-/
#guard_msgs in
#check ObeliskV3M.PolarBridge.PolarData.R_comm_KM

/--
info: 'ObeliskV3M.PolarBridge.PolarData.R_comm_KH' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3M.PolarBridge.PolarData.R_comm_KH

/--
info: ObeliskV3M.PolarBridge.PolarData.R_comm_KH.{u_1, u_2} {T : Type u_1} {m : Type u_2} [Fintype T] [Fintype m]
  (d : ObeliskV3M.PolarBridge.PolarData T m) [DecidableEq T] [DecidableEq m] (H : Matrix m m ℂ) (hHP : H * d.Pc = H)
  (hPH : d.Pc * H = H) : d.R * d.KH H = d.KH H * d.R
-/
#guard_msgs in
#check ObeliskV3M.PolarBridge.PolarData.R_comm_KH

/--
info: 'ObeliskV3M.PolarBridge.PolarData.pairing_defect' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3M.PolarBridge.PolarData.pairing_defect

/--
info: ObeliskV3M.PolarBridge.PolarData.pairing_defect.{u_1, u_2} {T : Type u_1} {m : Type u_2} [Fintype T] [Fintype m]
  (d : ObeliskV3M.PolarBridge.PolarData T m) (x : T → ℂ) (a : m → ℂ) (ha : d.Pc.mulVec a = a)
  (hunit : star x ⬝ᵥ x + star a ⬝ᵥ a = 1) :
  star (x - d.Q.mulVec a) ⬝ᵥ (x - d.Q.mulVec a) = 1 - 2 * (↑(star a ⬝ᵥ d.Q.conjTranspose.mulVec x).re : ℂ)
-/
#guard_msgs in
#check ObeliskV3M.PolarBridge.PolarData.pairing_defect

/--
info: 'ObeliskV3M.PolarBridge.gated_cell_in_ker' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3M.PolarBridge.gated_cell_in_ker

/--
info: ObeliskV3M.PolarBridge.gated_cell_in_ker.{u_1, u_2} {T : Type u_1} {m : Type u_2} [Fintype T] [Fintype m]
  [DecidableEq m] (B : Matrix T m ℂ) (α : m → ℂ) (Y : Matrix m m ℂ)
  (hY : ∀ (v : m → ℂ), ((B * Matrix.diagonal α).conjTranspose * (B * Matrix.diagonal α)).mulVec v = 0 → Y.mulVec v = 0)
  (i : m) (hi : α i = 0) :
  (B * Matrix.diagonal α).mulVec (Pi.single i 1) = 0 ∧
    (B * Matrix.diagonal α * Y).mulVec (Pi.single i 1) = 0 ∧
      (Matrix.fromBlocks 0 (B * Matrix.diagonal α * Y) (B * Matrix.diagonal α * Y).conjTranspose 0).mulVec
          (Sum.elim 0 (Pi.single i 1)) =
        0
-/
#guard_msgs in
#check ObeliskV3M.PolarBridge.gated_cell_in_ker

/-! ## `ObeliskV6/Analysis/V3/Polarity.lean` -/

/--
info: def ObeliskV3M.Polarity.coneOver.{u_2} : (E : Type u_2) → [NormedAddCommGroup E] → Set (E × ℝ) :=
fun (E : Type u_2) [NormedAddCommGroup E] => {p : E × ℝ | 0 ≤ p.2 ∧ p.2 ≤ 1 ∧ ‖p.1‖ ≤ 1 - p.2}
-/
#guard_msgs in
#print ObeliskV3M.Polarity.coneOver

/--
info: 'ObeliskV3M.Polarity.cone_eq_coneOver' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3M.Polarity.cone_eq_coneOver

/--
info: ObeliskV3M.Polarity.cone_eq_coneOver :
  ObeliskV3M.ConeMirror.cone = ObeliskV3M.Polarity.coneOver (EuclideanSpace ℝ (Fin 2))
-/
#guard_msgs in
#check ObeliskV3M.Polarity.cone_eq_coneOver

/--
info: def ObeliskV3M.Polarity.flip.{u_1} : {E : Type u_1} → [NormedAddCommGroup E] → E × ℝ → E × ℝ :=
fun {E : Type u_1} [NormedAddCommGroup E] (p : E × ℝ) => (-p.1, p.2)
-/
#guard_msgs in
#print ObeliskV3M.Polarity.flip

/--
info: 'ObeliskV3M.Polarity.flip_flip' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3M.Polarity.flip_flip

/--
info: ObeliskV3M.Polarity.flip_flip.{u_1} {E : Type u_1} [NormedAddCommGroup E] (p : E × ℝ) :
  ObeliskV3M.Polarity.flip (ObeliskV3M.Polarity.flip p) = p
-/
#guard_msgs in
#check ObeliskV3M.Polarity.flip_flip

/--
info: 'ObeliskV3M.Polarity.flip_mem_cone' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3M.Polarity.flip_mem_cone

/--
info: ObeliskV3M.Polarity.flip_mem_cone.{u_1} {E : Type u_1} [NormedAddCommGroup E] (p : E × ℝ) :
  ObeliskV3M.Polarity.flip p ∈ ObeliskV3M.Polarity.coneOver E ↔ p ∈ ObeliskV3M.Polarity.coneOver E
-/
#guard_msgs in
#check ObeliskV3M.Polarity.flip_mem_cone

/--
info: 'ObeliskV3M.Polarity.neg_eq_self_iff_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3M.Polarity.neg_eq_self_iff_zero

/--
info: ObeliskV3M.Polarity.neg_eq_self_iff_zero.{u_1} {E : Type u_1} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (v : E) :
  -v = v ↔ v = 0
-/
#guard_msgs in
#check ObeliskV3M.Polarity.neg_eq_self_iff_zero

/--
info: 'ObeliskV3M.Polarity.flip_eq_self_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3M.Polarity.flip_eq_self_iff

/--
info: ObeliskV3M.Polarity.flip_eq_self_iff.{u_1} {E : Type u_1} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (p : E × ℝ) :
  ObeliskV3M.Polarity.flip p = p ↔ p.1 = 0
-/
#guard_msgs in
#check ObeliskV3M.Polarity.flip_eq_self_iff

/--
info: def ObeliskV3M.Polarity.turn.{u_1} : {E : Type u_1} →
  [inst : NormedAddCommGroup E] → [inst_1 : InnerProductSpace ℝ E] → (E ≃ₗᵢ[ℝ] E) → E × ℝ → E × ℝ :=
fun {E : Type u_1} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (g : E ≃ₗᵢ[ℝ] E) (p : E × ℝ) => ((g : E → E) p.1, p.2)
-/
#guard_msgs in
#print ObeliskV3M.Polarity.turn

/--
info: 'ObeliskV3M.Polarity.turn_mem_cone' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3M.Polarity.turn_mem_cone

/--
info: ObeliskV3M.Polarity.turn_mem_cone.{u_1} {E : Type u_1} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (g : E ≃ₗᵢ[ℝ] E)
  (p : E × ℝ) : ObeliskV3M.Polarity.turn g p ∈ ObeliskV3M.Polarity.coneOver E ↔ p ∈ ObeliskV3M.Polarity.coneOver E
-/
#guard_msgs in
#check ObeliskV3M.Polarity.turn_mem_cone

/--
info: 'ObeliskV3M.Polarity.turn_flip' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3M.Polarity.turn_flip

/--
info: ObeliskV3M.Polarity.turn_flip.{u_1} {E : Type u_1} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (g : E ≃ₗᵢ[ℝ] E)
  (p : E × ℝ) :
  ObeliskV3M.Polarity.turn g (ObeliskV3M.Polarity.flip p) = ObeliskV3M.Polarity.flip (ObeliskV3M.Polarity.turn g p)
-/
#guard_msgs in
#check ObeliskV3M.Polarity.turn_flip

/--
info: 'ObeliskV3M.Polarity.turn_neg' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3M.Polarity.turn_neg

/--
info: ObeliskV3M.Polarity.turn_neg.{u_1} {E : Type u_1} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (p : E × ℝ) :
  ObeliskV3M.Polarity.turn (LinearIsometryEquiv.neg ℝ) p = ObeliskV3M.Polarity.flip p
-/
#guard_msgs in
#check ObeliskV3M.Polarity.turn_neg

/--
info: def ObeliskV3M.Polarity.reading.{u_1} : {E : Type u_1} →
  [inst : NormedAddCommGroup E] → [InnerProductSpace ℝ E] → E → E × ℝ → ℝ :=
fun {E : Type u_1} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (u : E) (p : E × ℝ) => inner ℝ p.1 u
-/
#guard_msgs in
#print ObeliskV3M.Polarity.reading

/--
info: 'ObeliskV3M.Polarity.reading_neg_pole' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3M.Polarity.reading_neg_pole

/--
info: ObeliskV3M.Polarity.reading_neg_pole.{u_1} {E : Type u_1} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (u : E)
  (p : E × ℝ) : ObeliskV3M.Polarity.reading (-u) p = -ObeliskV3M.Polarity.reading u p
-/
#guard_msgs in
#check ObeliskV3M.Polarity.reading_neg_pole

/--
info: 'ObeliskV3M.Polarity.reading_flip' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3M.Polarity.reading_flip

/--
info: ObeliskV3M.Polarity.reading_flip.{u_1} {E : Type u_1} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (u : E)
  (p : E × ℝ) : ObeliskV3M.Polarity.reading u (ObeliskV3M.Polarity.flip p) = -ObeliskV3M.Polarity.reading u p
-/
#guard_msgs in
#check ObeliskV3M.Polarity.reading_flip

/--
info: 'ObeliskV3M.Polarity.reading_turn' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3M.Polarity.reading_turn

/--
info: ObeliskV3M.Polarity.reading_turn.{u_1} {E : Type u_1} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (g : E ≃ₗᵢ[ℝ] E)
  (u : E) (p : E × ℝ) :
  ObeliskV3M.Polarity.reading ((g : E → E) u) (ObeliskV3M.Polarity.turn g p) = ObeliskV3M.Polarity.reading u p
-/
#guard_msgs in
#check ObeliskV3M.Polarity.reading_turn

/-! ## `ObeliskV6/Analysis/V3/ReciprocalObserver.lean` -/

/--
info: 'ObeliskV3M.ReciprocalObserver.write_back' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3M.ReciprocalObserver.write_back

/--
info: ObeliskV3M.ReciprocalObserver.write_back.{u_1, u_2, u_3, u_4} {T : Type u_1} {m : Type u_2} {p : Type u_3}
  {R : Type u_4} [Fintype m] [Fintype p] [CommRing R] (B Q : Matrix T m R) (S : Matrix m m R) (M : Matrix p m R)
  (hB : B = Q * S) (η : R) (v : p → R) :
  Q.mulVec (η • S.mulVec (M.transpose.mulVec v)) = η • B.mulVec (M.transpose.mulVec v)
-/
#guard_msgs in
#check ObeliskV3M.ReciprocalObserver.write_back

/--
info: 'ObeliskV3M.ReciprocalObserver.re_mulVec_ofReal' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3M.ReciprocalObserver.re_mulVec_ofReal

/--
info: ObeliskV3M.ReciprocalObserver.re_mulVec_ofReal.{u_1, u_2} {m : Type u_1} {n : Type u_2} [Fintype n] (S : Matrix m n ℝ)
  (a : n → ℂ) (i : m) : ((S.map Complex.ofReal).mulVec a i).re = S.mulVec (fun (j : n) => (a j).re) i
-/
#guard_msgs in
#check ObeliskV3M.ReciprocalObserver.re_mulVec_ofReal

/--
info: 'ObeliskV3M.ReciprocalObserver.im_add_ofReal' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3M.ReciprocalObserver.im_add_ofReal

/--
info: ObeliskV3M.ReciprocalObserver.im_add_ofReal.{u_1} {n : Type u_1} (a : n → ℂ) (δ : n → ℝ) (j : n) :
  (a j + (↑(δ j) : ℂ)).im = (a j).im
-/
#guard_msgs in
#check ObeliskV3M.ReciprocalObserver.im_add_ofReal

/--
info: def ObeliskV3M.ReciprocalObserver.objective.{u_1, u_2} : {E : Type u_1} →
  {F : Type u_2} →
    [inst : NormedAddCommGroup E] →
      [inst_1 : InnerProductSpace ℝ E] →
        [inst_2 : NormedAddCommGroup F] →
          [inst_3 : InnerProductSpace ℝ F] → ℝ → (E →L[ℝ] F) → (F →L[ℝ] F) → F → E → E → E → E → ℝ :=
fun {E : Type u_1} {F : Type u_2} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] (η : ℝ) (A : E →L[ℝ] F) (Rinv : F →L[ℝ] F) (y : F) (p₀ q₀ p q : E) =>
  (‖p - p₀‖ ^ 2 + ‖q - q₀‖ ^ 2) / (2 * η) + 1 / 2 * inner ℝ (y - (A : E → F) p) ((Rinv : F → F) (y - (A : E → F) p))
-/
#guard_msgs in
#print ObeliskV3M.ReciprocalObserver.objective

/--
info: 'ObeliskV3M.ReciprocalObserver.objective_expand' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3M.ReciprocalObserver.objective_expand

/--
info: ObeliskV3M.ReciprocalObserver.objective_expand.{u_1, u_2} {E : Type u_1} {F : Type u_2} [NormedAddCommGroup E]
  [InnerProductSpace ℝ E] [CompleteSpace E] [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F] {η : ℝ}
  (hη : η ≠ 0) (A : E →L[ℝ] F) (R Rinv : F →L[ℝ] F)
  (hsym : ∀ (u w : F), inner ℝ ((Rinv : F → F) u) w = inner ℝ u ((Rinv : F → F) w))
  (hinv : ∀ (w : F), (Rinv : F → F) ((R : F → F) w) = w) (y : F) (p₀ q₀ : E) (v : F)
  (hv :
    (R : F → F) v + η • (A : E → F) (((ContinuousLinearMap.adjoint : (E →L[ℝ] F) → F →L[ℝ] E) A : F → E) v) =
      y - (A : E → F) p₀)
  (d e : E) :
  ObeliskV3M.ReciprocalObserver.objective η A Rinv y p₀ q₀
      (p₀ + η • ((ContinuousLinearMap.adjoint : (E →L[ℝ] F) → F →L[ℝ] E) A : F → E) v + d) (q₀ + e) =
    ObeliskV3M.ReciprocalObserver.objective η A Rinv y p₀ q₀
          (p₀ + η • ((ContinuousLinearMap.adjoint : (E →L[ℝ] F) → F →L[ℝ] E) A : F → E) v) q₀ +
        (‖d‖ ^ 2 + ‖e‖ ^ 2) / (2 * η) +
      1 / 2 * inner ℝ ((A : E → F) d) ((Rinv : F → F) ((A : E → F) d))
-/
#guard_msgs in
#check ObeliskV3M.ReciprocalObserver.objective_expand

/--
info: 'ObeliskV3M.ReciprocalObserver.objective_min' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3M.ReciprocalObserver.objective_min

/--
info: ObeliskV3M.ReciprocalObserver.objective_min.{u_1, u_2} {E : Type u_1} {F : Type u_2} [NormedAddCommGroup E]
  [InnerProductSpace ℝ E] [CompleteSpace E] [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F] {η : ℝ}
  (hη : 0 < η) (A : E →L[ℝ] F) (R Rinv : F →L[ℝ] F)
  (hsym : ∀ (u w : F), inner ℝ ((Rinv : F → F) u) w = inner ℝ u ((Rinv : F → F) w))
  (hinv : ∀ (w : F), (Rinv : F → F) ((R : F → F) w) = w) (hpos : ∀ (w : F), 0 ≤ inner ℝ w ((Rinv : F → F) w)) (y : F)
  (p₀ q₀ : E) (v : F)
  (hv :
    (R : F → F) v + η • (A : E → F) (((ContinuousLinearMap.adjoint : (E →L[ℝ] F) → F →L[ℝ] E) A : F → E) v) =
      y - (A : E → F) p₀)
  (p q : E) :
  ObeliskV3M.ReciprocalObserver.objective η A Rinv y p₀ q₀
        (p₀ + η • ((ContinuousLinearMap.adjoint : (E →L[ℝ] F) → F →L[ℝ] E) A : F → E) v) q₀ ≤
      ObeliskV3M.ReciprocalObserver.objective η A Rinv y p₀ q₀ p q ∧
    (ObeliskV3M.ReciprocalObserver.objective η A Rinv y p₀ q₀ p q =
        ObeliskV3M.ReciprocalObserver.objective η A Rinv y p₀ q₀
          (p₀ + η • ((ContinuousLinearMap.adjoint : (E →L[ℝ] F) → F →L[ℝ] E) A : F → E) v) q₀ →
      p = p₀ + η • ((ContinuousLinearMap.adjoint : (E →L[ℝ] F) → F →L[ℝ] E) A : F → E) v ∧ q = q₀)
-/
#guard_msgs in
#check ObeliskV3M.ReciprocalObserver.objective_min

/--
info: 'ObeliskV3M.ReciprocalObserver.reciprocal_error_identity' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3M.ReciprocalObserver.reciprocal_error_identity

/--
info: ObeliskV3M.ReciprocalObserver.reciprocal_error_identity.{u_1, u_2} {E : Type u_1} {F : Type u_2} [NormedAddCommGroup E]
  [InnerProductSpace ℝ E] [CompleteSpace E] [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F] (η : ℝ)
  (A : E →L[ℝ] F) (R : F →L[ℝ] F) (y : F) (p₀ pstar : E) (hy : y = (A : E → F) pstar) (v : F)
  (hv :
    (R : F → F) v + η • (A : E → F) (((ContinuousLinearMap.adjoint : (E →L[ℝ] F) → F →L[ℝ] E) A : F → E) v) =
      y - (A : E → F) p₀) :
  ‖p₀ - pstar‖ ^ 2 =
    ‖p₀ + η • ((ContinuousLinearMap.adjoint : (E →L[ℝ] F) → F →L[ℝ] E) A : F → E) v - pstar‖ ^ 2 +
        2 * η * inner ℝ ((R : F → F) v) v +
      η ^ 2 * ‖((ContinuousLinearMap.adjoint : (E →L[ℝ] F) → F →L[ℝ] E) A : F → E) v‖ ^ 2
-/
#guard_msgs in
#check ObeliskV3M.ReciprocalObserver.reciprocal_error_identity

/--
info: 'ObeliskV3M.ReciprocalObserver.reciprocal_contracts' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3M.ReciprocalObserver.reciprocal_contracts

/--
info: ObeliskV3M.ReciprocalObserver.reciprocal_contracts.{u_1, u_2} {E : Type u_1} {F : Type u_2} [NormedAddCommGroup E]
  [InnerProductSpace ℝ E] [CompleteSpace E] [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F] {η : ℝ}
  (hη : 0 ≤ η) (A : E →L[ℝ] F) (R : F →L[ℝ] F) (y : F) (p₀ pstar : E) (hy : y = (A : E → F) pstar) (v : F)
  (hR : 0 ≤ inner ℝ ((R : F → F) v) v)
  (hv :
    (R : F → F) v + η • (A : E → F) (((ContinuousLinearMap.adjoint : (E →L[ℝ] F) → F →L[ℝ] E) A : F → E) v) =
      y - (A : E → F) p₀) :
  ‖p₀ + η • ((ContinuousLinearMap.adjoint : (E →L[ℝ] F) → F →L[ℝ] E) A : F → E) v - pstar‖ ≤ ‖p₀ - pstar‖
-/
#guard_msgs in
#check ObeliskV3M.ReciprocalObserver.reciprocal_contracts

/--
info: 'ObeliskV3M.ReciprocalObserver.gradient_step_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3M.ReciprocalObserver.gradient_step_bound

/--
info: ObeliskV3M.ReciprocalObserver.gradient_step_bound.{u_1, u_2} {E : Type u_1} {F : Type u_2} [NormedAddCommGroup E]
  [InnerProductSpace ℝ E] [CompleteSpace E] [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F] (η : ℝ)
  (A : E →L[ℝ] F) (e : E) :
  ‖e - η • ((ContinuousLinearMap.adjoint : (E →L[ℝ] F) → F →L[ℝ] E) A : F → E) ((A : E → F) e)‖ ^ 2 ≤
    ‖e‖ ^ 2 - η * (2 - η * ‖A‖ ^ 2) * ‖(A : E → F) e‖ ^ 2
-/
#guard_msgs in
#check ObeliskV3M.ReciprocalObserver.gradient_step_bound

/--
info: 'ObeliskV3M.ReciprocalObserver.gradient_step_contracts' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3M.ReciprocalObserver.gradient_step_contracts

/--
info: ObeliskV3M.ReciprocalObserver.gradient_step_contracts.{u_1, u_2} {E : Type u_1} {F : Type u_2} [NormedAddCommGroup E]
  [InnerProductSpace ℝ E] [CompleteSpace E] [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F] {η : ℝ}
  (hη : 0 < η) (A : E →L[ℝ] F) (hηA : η < 2 / ‖A‖ ^ 2) (e : E) :
  ‖e - η • ((ContinuousLinearMap.adjoint : (E →L[ℝ] F) → F →L[ℝ] E) A : F → E) ((A : E → F) e)‖ ≤ ‖e‖
-/
#guard_msgs in
#check ObeliskV3M.ReciprocalObserver.gradient_step_contracts

/--
info: def ObeliskV3M.ReciprocalObserver.evenPart.{u_3} : {n : Type u_3} → [Fintype n] → Matrix n n ℝ → (n → ℝ) → n → ℝ :=
fun {n : Type u_3} [Fintype n] (σ : Matrix n n ℝ) (v : n → ℝ) => 2⁻¹ • (v + σ.mulVec v)
-/
#guard_msgs in
#print ObeliskV3M.ReciprocalObserver.evenPart

/--
info: def ObeliskV3M.ReciprocalObserver.oddPart.{u_3} : {n : Type u_3} → [Fintype n] → Matrix n n ℝ → (n → ℝ) → n → ℝ :=
fun {n : Type u_3} [Fintype n] (σ : Matrix n n ℝ) (v : n → ℝ) => 2⁻¹ • (v - σ.mulVec v)
-/
#guard_msgs in
#print ObeliskV3M.ReciprocalObserver.oddPart

/--
info: 'ObeliskV3M.ReciprocalObserver.even_odd_decomp' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3M.ReciprocalObserver.even_odd_decomp

/--
info: ObeliskV3M.ReciprocalObserver.even_odd_decomp.{u_3} {n : Type u_3} [Fintype n] (σ : Matrix n n ℝ) (v : n → ℝ) :
  ObeliskV3M.ReciprocalObserver.evenPart σ v + ObeliskV3M.ReciprocalObserver.oddPart σ v = v
-/
#guard_msgs in
#check ObeliskV3M.ReciprocalObserver.even_odd_decomp

/--
info: 'ObeliskV3M.ReciprocalObserver.odd_part_is_odd' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3M.ReciprocalObserver.odd_part_is_odd

/--
info: ObeliskV3M.ReciprocalObserver.odd_part_is_odd.{u_3} {n : Type u_3} [Fintype n] [DecidableEq n] (σ : Matrix n n ℝ)
  (hσ : σ * σ = 1) (v : n → ℝ) :
  σ.mulVec (ObeliskV3M.ReciprocalObserver.oddPart σ v) = -ObeliskV3M.ReciprocalObserver.oddPart σ v
-/
#guard_msgs in
#check ObeliskV3M.ReciprocalObserver.odd_part_is_odd

/--
info: 'ObeliskV3M.ReciprocalObserver.even_sensor_kills_odd' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3M.ReciprocalObserver.even_sensor_kills_odd

/--
info: ObeliskV3M.ReciprocalObserver.even_sensor_kills_odd.{u_3} {n : Type u_3} [Fintype n] (σ : Matrix n n ℝ) (s v : n → ℝ)
  (hs : Matrix.vecMul s σ = s) (hv : σ.mulVec v = -v) : s ⬝ᵥ v = 0
-/
#guard_msgs in
#check ObeliskV3M.ReciprocalObserver.even_sensor_kills_odd

/--
info: 'ObeliskV3M.ReciprocalObserver.odd_invariant' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3M.ReciprocalObserver.odd_invariant

/--
info: ObeliskV3M.ReciprocalObserver.odd_invariant.{u_3} {n : Type u_3} [Fintype n] (σ K : Matrix n n ℝ) (hK : σ * K = K * σ)
  (v : n → ℝ) (hv : σ.mulVec v = -v) : σ.mulVec (K.mulVec v) = -K.mulVec v
-/
#guard_msgs in
#check ObeliskV3M.ReciprocalObserver.odd_invariant

/--
info: 'ObeliskV3M.ReciprocalObserver.evolution_commutes' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3M.ReciprocalObserver.evolution_commutes

/--
info: ObeliskV3M.ReciprocalObserver.evolution_commutes.{u_3} {n : Type u_3} [Fintype n] [DecidableEq n] (σ K : Matrix n n ℝ)
  (hK : σ * K = K * σ) (t : ℕ) : σ * K ^ t = K ^ t * σ
-/
#guard_msgs in
#check ObeliskV3M.ReciprocalObserver.evolution_commutes

/--
info: 'ObeliskV3M.ReciprocalObserver.odd_component_invisible' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3M.ReciprocalObserver.odd_component_invisible

/--
info: ObeliskV3M.ReciprocalObserver.odd_component_invisible.{u_3} {n : Type u_3} [Fintype n] [DecidableEq n]
  (σ K : Matrix n n ℝ) (hσ : σ * σ = 1) (hK : σ * K = K * σ) (s : n → ℝ) (hs : Matrix.vecMul s σ = s) (v : n → ℝ)
  (t : ℕ) :
  σ.mulVec ((K ^ t).mulVec (ObeliskV3M.ReciprocalObserver.oddPart σ v)) =
      -(K ^ t).mulVec (ObeliskV3M.ReciprocalObserver.oddPart σ v) ∧
    s ⬝ᵥ (K ^ t).mulVec (ObeliskV3M.ReciprocalObserver.oddPart σ v) = 0 ∧
      s ⬝ᵥ (K ^ t).mulVec v = s ⬝ᵥ (K ^ t).mulVec (ObeliskV3M.ReciprocalObserver.evenPart σ v)
-/
#guard_msgs in
#check ObeliskV3M.ReciprocalObserver.odd_component_invisible

/-! ## `ObeliskV6/Analysis/V3/ReferentialComputation.lean` -/

/--
info: def ObeliskV3M.ReferentialComputation.dualEncode.{u_1} : {d : Type u_1} → (d → ℂ) → (d → ℂ) → ℝ → ℝ → d → ℂ :=
fun {d : Type u_1} (fe ff : d → ℂ) (x c : ℝ) => (↑x : ℂ) • fe + (↑c : ℂ) • ff
-/
#guard_msgs in
#print ObeliskV3M.ReferentialComputation.dualEncode

/--
info: def ObeliskV3M.ReferentialComputation.sumDir.{u_1} : {d : Type u_1} → (d → ℂ) → (d → ℂ) → ℝ → d → ℂ :=
fun {d : Type u_1} (be bf : d → ℂ) (σ : ℝ) => be + (↑σ : ℂ) • bf
-/
#guard_msgs in
#print ObeliskV3M.ReferentialComputation.sumDir

/--
info: def ObeliskV3M.ReferentialComputation.diffDir.{u_1} : {d : Type u_1} → (d → ℂ) → (d → ℂ) → ℝ → d → ℂ :=
fun {d : Type u_1} (be bf : d → ℂ) (σ : ℝ) => be - (↑σ : ℂ) • bf
-/
#guard_msgs in
#print ObeliskV3M.ReferentialComputation.diffDir

/--
info: 'ObeliskV3M.ReferentialComputation.sum_diff_orthogonal' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3M.ReferentialComputation.sum_diff_orthogonal

/--
info: ObeliskV3M.ReferentialComputation.sum_diff_orthogonal.{u_1} {d : Type u_1} [Fintype d] [DecidableEq d] (be bf : d → ℂ)
  (σ : ℝ) (hnorm : star be ⬝ᵥ be = star bf ⬝ᵥ bf) (hsym : star be ⬝ᵥ bf = star bf ⬝ᵥ be) (hσ : σ * σ = 1) :
  star (ObeliskV3M.ReferentialComputation.sumDir be bf σ) ⬝ᵥ ObeliskV3M.ReferentialComputation.diffDir be bf σ = 0
-/
#guard_msgs in
#check ObeliskV3M.ReferentialComputation.sum_diff_orthogonal

/--
info: 'ObeliskV3M.ReferentialComputation.dual_encode_ports' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3M.ReferentialComputation.dual_encode_ports

/--
info: ObeliskV3M.ReferentialComputation.dual_encode_ports.{u_1} {d : Type u_1} [Fintype d] [DecidableEq d]
  (be bf fe ff : d → ℂ) (hee : star be ⬝ᵥ fe = 1) (hfe : star bf ⬝ᵥ fe = 0) (hef : star be ⬝ᵥ ff = 0)
  (hff : star bf ⬝ᵥ ff = 1) (x c : ℝ) :
  star be ⬝ᵥ ObeliskV3M.ReferentialComputation.dualEncode fe ff x c = (↑x : ℂ) ∧
    star bf ⬝ᵥ ObeliskV3M.ReferentialComputation.dualEncode fe ff x c = (↑c : ℂ)
-/
#guard_msgs in
#check ObeliskV3M.ReferentialComputation.dual_encode_ports

/--
info: 'ObeliskV3M.ReferentialComputation.encode_sum_proj' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3M.ReferentialComputation.encode_sum_proj

/--
info: ObeliskV3M.ReferentialComputation.encode_sum_proj.{u_1} {d : Type u_1} [Fintype d] [DecidableEq d] (be bf fe ff : d → ℂ)
  (σ x c : ℝ) (hee : star be ⬝ᵥ fe = 1) (hfe : star bf ⬝ᵥ fe = 0) (hef : star be ⬝ᵥ ff = 0) (hff : star bf ⬝ᵥ ff = 1) :
  star (ObeliskV3M.ReferentialComputation.sumDir be bf σ) ⬝ᵥ ObeliskV3M.ReferentialComputation.dualEncode fe ff x c =
    (↑(x + σ * c) : ℂ)
-/
#guard_msgs in
#check ObeliskV3M.ReferentialComputation.encode_sum_proj

/--
info: 'ObeliskV3M.ReferentialComputation.encode_diff_proj' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3M.ReferentialComputation.encode_diff_proj

/--
info: ObeliskV3M.ReferentialComputation.encode_diff_proj.{u_1} {d : Type u_1} [Fintype d] [DecidableEq d]
  (be bf fe ff : d → ℂ) (σ x c : ℝ) (hee : star be ⬝ᵥ fe = 1) (hfe : star bf ⬝ᵥ fe = 0) (hef : star be ⬝ᵥ ff = 0)
  (hff : star bf ⬝ᵥ ff = 1) :
  star (ObeliskV3M.ReferentialComputation.diffDir be bf σ) ⬝ᵥ ObeliskV3M.ReferentialComputation.dualEncode fe ff x c =
    (↑(x - σ * c) : ℂ)
-/
#guard_msgs in
#check ObeliskV3M.ReferentialComputation.encode_diff_proj

/--
info: 'ObeliskV3M.ReferentialComputation.agree_kills_viol' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3M.ReferentialComputation.agree_kills_viol

/--
info: ObeliskV3M.ReferentialComputation.agree_kills_viol.{u_1} {d : Type u_1} [Fintype d] [DecidableEq d]
  (be bf fe ff : d → ℂ) (σ x : ℝ) (hσ : σ * σ = 1) (hee : star be ⬝ᵥ fe = 1) (hfe : star bf ⬝ᵥ fe = 0)
  (hef : star be ⬝ᵥ ff = 0) (hff : star bf ⬝ᵥ ff = 1) :
  star (ObeliskV3M.ReferentialComputation.diffDir be bf σ) ⬝ᵥ
        ObeliskV3M.ReferentialComputation.dualEncode fe ff x (σ * x) =
      0 ∧
    star (ObeliskV3M.ReferentialComputation.sumDir be bf σ) ⬝ᵥ
        ObeliskV3M.ReferentialComputation.dualEncode fe ff x (σ * x) =
      (↑(2 * x) : ℂ)
-/
#guard_msgs in
#check ObeliskV3M.ReferentialComputation.agree_kills_viol

/--
info: 'ObeliskV3M.ReferentialComputation.viol_kills_agree' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3M.ReferentialComputation.viol_kills_agree

/--
info: ObeliskV3M.ReferentialComputation.viol_kills_agree.{u_1} {d : Type u_1} [Fintype d] [DecidableEq d]
  (be bf fe ff : d → ℂ) (σ x : ℝ) (hσ : σ * σ = 1) (hee : star be ⬝ᵥ fe = 1) (hfe : star bf ⬝ᵥ fe = 0)
  (hef : star be ⬝ᵥ ff = 0) (hff : star bf ⬝ᵥ ff = 1) :
  star (ObeliskV3M.ReferentialComputation.sumDir be bf σ) ⬝ᵥ
        ObeliskV3M.ReferentialComputation.dualEncode fe ff x (-(σ * x)) =
      0 ∧
    star (ObeliskV3M.ReferentialComputation.diffDir be bf σ) ⬝ᵥ
        ObeliskV3M.ReferentialComputation.dualEncode fe ff x (-(σ * x)) =
      (↑(2 * x) : ℂ)
-/
#guard_msgs in
#check ObeliskV3M.ReferentialComputation.viol_kills_agree

/--
info: 'ObeliskV3M.ReferentialComputation.weighted_effect_identities' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3M.ReferentialComputation.weighted_effect_identities

/--
info: ObeliskV3M.ReferentialComputation.weighted_effect_identities (σ x c : ℝ) (hσ : σ * σ = 1) (hx : x * x = 1)
  (hc : c * c = 1) :
  (x + σ * c) ^ 2 / 4 = (1 + σ * x * c) / 2 ∧
    (x - σ * c) ^ 2 / 4 = (1 - σ * x * c) / 2 ∧ (x + σ * c) ^ 2 / 4 + (x - σ * c) ^ 2 / 4 = 1
-/
#guard_msgs in
#check ObeliskV3M.ReferentialComputation.weighted_effect_identities

/--
info: 'ObeliskV3M.ReferentialComputation.unitary_preserves_inner' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3M.ReferentialComputation.unitary_preserves_inner

/--
info: ObeliskV3M.ReferentialComputation.unitary_preserves_inner.{u_1} {d : Type u_1} [Fintype d] [DecidableEq d]
  (U : Matrix d d ℂ) (hU : U.conjTranspose * U = 1) (u v : d → ℂ) : star (U.mulVec u) ⬝ᵥ U.mulVec v = star u ⬝ᵥ v
-/
#guard_msgs in
#check ObeliskV3M.ReferentialComputation.unitary_preserves_inner

/--
info: 'ObeliskV3M.ReferentialComputation.evolved_agree_kills_viol' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3M.ReferentialComputation.evolved_agree_kills_viol

/--
info: ObeliskV3M.ReferentialComputation.evolved_agree_kills_viol.{u_1} {d : Type u_1} [Fintype d] [DecidableEq d]
  (U : Matrix d d ℂ) (hU : U.conjTranspose * U = 1) (be bf fe ff : d → ℂ) (σ x : ℝ) (hσ : σ * σ = 1)
  (hee : star be ⬝ᵥ fe = 1) (hfe : star bf ⬝ᵥ fe = 0) (hef : star be ⬝ᵥ ff = 0) (hff : star bf ⬝ᵥ ff = 1) :
  star (U.mulVec (ObeliskV3M.ReferentialComputation.diffDir be bf σ)) ⬝ᵥ
      U.mulVec (ObeliskV3M.ReferentialComputation.dualEncode fe ff x (σ * x)) =
    0
-/
#guard_msgs in
#check ObeliskV3M.ReferentialComputation.evolved_agree_kills_viol

/--
info: 'ObeliskV3M.ReferentialComputation.evolved_viol_kills_agree' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3M.ReferentialComputation.evolved_viol_kills_agree

/--
info: ObeliskV3M.ReferentialComputation.evolved_viol_kills_agree.{u_1} {d : Type u_1} [Fintype d] [DecidableEq d]
  (U : Matrix d d ℂ) (hU : U.conjTranspose * U = 1) (be bf fe ff : d → ℂ) (σ x : ℝ) (hσ : σ * σ = 1)
  (hee : star be ⬝ᵥ fe = 1) (hfe : star bf ⬝ᵥ fe = 0) (hef : star be ⬝ᵥ ff = 0) (hff : star bf ⬝ᵥ ff = 1) :
  star (U.mulVec (ObeliskV3M.ReferentialComputation.sumDir be bf σ)) ⬝ᵥ
      U.mulVec (ObeliskV3M.ReferentialComputation.dualEncode fe ff x (-(σ * x))) =
    0
-/
#guard_msgs in
#check ObeliskV3M.ReferentialComputation.evolved_viol_kills_agree

/--
info: def ObeliskV3M.ReferentialComputation.recordMatrix.{u_1} : {d : Type u_1} → (d → ℂ) → (d → ℂ) → ℝ → ℝ → Matrix d d ℂ :=
fun {d : Type u_1} (fe ff : d → ℂ) (x c : ℝ) =>
  Matrix.vecMulVec (ObeliskV3M.ReferentialComputation.dualEncode fe ff x c)
    (star (ObeliskV3M.ReferentialComputation.dualEncode fe ff x c))
-/
#guard_msgs in
#print ObeliskV3M.ReferentialComputation.recordMatrix

/--
info: def ObeliskV3M.ReferentialComputation.agreeMixture.{u_1} : {d : Type u_1} → (d → ℂ) → (d → ℂ) → ℝ → Matrix d d ℂ :=
fun {d : Type u_1} (fe ff : d → ℂ) (σ : ℝ) =>
  (1 / 2) •
    (ObeliskV3M.ReferentialComputation.recordMatrix fe ff 1 σ +
      ObeliskV3M.ReferentialComputation.recordMatrix fe ff (-1) (-σ))
-/
#guard_msgs in
#print ObeliskV3M.ReferentialComputation.agreeMixture

/--
info: def ObeliskV3M.ReferentialComputation.disagreeMixture.{u_1} : {d : Type u_1} → (d → ℂ) → (d → ℂ) → ℝ → Matrix d d ℂ :=
fun {d : Type u_1} (fe ff : d → ℂ) (σ : ℝ) =>
  (1 / 2) •
    (ObeliskV3M.ReferentialComputation.recordMatrix fe ff 1 (-σ) +
      ObeliskV3M.ReferentialComputation.recordMatrix fe ff (-1) σ)
-/
#guard_msgs in
#print ObeliskV3M.ReferentialComputation.disagreeMixture

/--
info: 'ObeliskV3M.ReferentialComputation.alice_bob_zero_mean' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3M.ReferentialComputation.alice_bob_zero_mean

/--
info: ObeliskV3M.ReferentialComputation.alice_bob_zero_mean.{u_1} {d : Type u_1} [Fintype d] [DecidableEq d] (fe ff : d → ℂ)
  (σ : ℝ) :
  ObeliskV3M.ReferentialComputation.dualEncode fe ff 1 σ +
        ObeliskV3M.ReferentialComputation.dualEncode fe ff (-1) (-σ) =
      0 ∧
    ObeliskV3M.ReferentialComputation.dualEncode fe ff 1 (-σ) +
        ObeliskV3M.ReferentialComputation.dualEncode fe ff (-1) σ =
      0
-/
#guard_msgs in
#check ObeliskV3M.ReferentialComputation.alice_bob_zero_mean

/--
info: 'ObeliskV3M.ReferentialComputation.alice_bob_equal_marginals' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3M.ReferentialComputation.alice_bob_equal_marginals

/--
info: ObeliskV3M.ReferentialComputation.alice_bob_equal_marginals.{u_1} {d : Type u_1} [Fintype d] [DecidableEq d]
  (be bf fe ff : d → ℂ) (σ : ℝ) (hσ : σ * σ = 1) (hee : star be ⬝ᵥ fe = 1) (hfe : star bf ⬝ᵥ fe = 0)
  (hef : star be ⬝ᵥ ff = 0) (hff : star bf ⬝ᵥ ff = 1) :
  star be ⬝ᵥ (ObeliskV3M.ReferentialComputation.agreeMixture fe ff σ).mulVec be = 1 ∧
    star be ⬝ᵥ (ObeliskV3M.ReferentialComputation.disagreeMixture fe ff σ).mulVec be = 1 ∧
      star bf ⬝ᵥ (ObeliskV3M.ReferentialComputation.agreeMixture fe ff σ).mulVec bf = 1 ∧
        star bf ⬝ᵥ (ObeliskV3M.ReferentialComputation.disagreeMixture fe ff σ).mulVec bf = 1
-/
#guard_msgs in
#check ObeliskV3M.ReferentialComputation.alice_bob_equal_marginals

/--
info: 'ObeliskV3M.ReferentialComputation.alice_bob_opposite_coactivity' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3M.ReferentialComputation.alice_bob_opposite_coactivity

/--
info: ObeliskV3M.ReferentialComputation.alice_bob_opposite_coactivity.{u_1} {d : Type u_1} [Fintype d] [DecidableEq d]
  (be bf fe ff : d → ℂ) (σ : ℝ) (hee : star be ⬝ᵥ fe = 1) (hfe : star bf ⬝ᵥ fe = 0) (hef : star be ⬝ᵥ ff = 0)
  (hff : star bf ⬝ᵥ ff = 1) :
  star be ⬝ᵥ (ObeliskV3M.ReferentialComputation.agreeMixture fe ff σ).mulVec bf = (↑σ : ℂ) ∧
    star be ⬝ᵥ (ObeliskV3M.ReferentialComputation.disagreeMixture fe ff σ).mulVec bf = -(↑σ : ℂ)
-/
#guard_msgs in
#check ObeliskV3M.ReferentialComputation.alice_bob_opposite_coactivity

/--
info: 'ObeliskV3M.ReferentialComputation.alice_bob_viol_port_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3M.ReferentialComputation.alice_bob_viol_port_zero

/--
info: ObeliskV3M.ReferentialComputation.alice_bob_viol_port_zero.{u_1} {d : Type u_1} [Fintype d] [DecidableEq d]
  (be bf fe ff : d → ℂ) (σ : ℝ) (hσ : σ * σ = 1) (hee : star be ⬝ᵥ fe = 1) (hfe : star bf ⬝ᵥ fe = 0)
  (hef : star be ⬝ᵥ ff = 0) (hff : star bf ⬝ᵥ ff = 1) :
  star (ObeliskV3M.ReferentialComputation.diffDir be bf σ) ⬝ᵥ
      (ObeliskV3M.ReferentialComputation.agreeMixture fe ff σ).mulVec
        (ObeliskV3M.ReferentialComputation.diffDir be bf σ) =
    0
-/
#guard_msgs in
#check ObeliskV3M.ReferentialComputation.alice_bob_viol_port_zero

/--
info: 'ObeliskV3M.ReferentialComputation.alice_bob_agree_port_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3M.ReferentialComputation.alice_bob_agree_port_zero

/--
info: ObeliskV3M.ReferentialComputation.alice_bob_agree_port_zero.{u_1} {d : Type u_1} [Fintype d] [DecidableEq d]
  (be bf fe ff : d → ℂ) (σ : ℝ) (hσ : σ * σ = 1) (hee : star be ⬝ᵥ fe = 1) (hfe : star bf ⬝ᵥ fe = 0)
  (hef : star be ⬝ᵥ ff = 0) (hff : star bf ⬝ᵥ ff = 1) :
  star (ObeliskV3M.ReferentialComputation.sumDir be bf σ) ⬝ᵥ
      (ObeliskV3M.ReferentialComputation.disagreeMixture fe ff σ).mulVec
        (ObeliskV3M.ReferentialComputation.sumDir be bf σ) =
    0
-/
#guard_msgs in
#check ObeliskV3M.ReferentialComputation.alice_bob_agree_port_zero

/--
info: 'ObeliskV3M.ReferentialComputation.linear_mode_sum_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3M.ReferentialComputation.linear_mode_sum_zero

/--
info: ObeliskV3M.ReferentialComputation.linear_mode_sum_zero.{u_1} {d : Type u_1} [Fintype d] [DecidableEq d] (fe ff : d → ℂ)
  (L : (d → ℂ) →ₗ[ℂ] ℂ) (σ : ℝ) :
  (L : (d → ℂ) → ℂ) (ObeliskV3M.ReferentialComputation.dualEncode fe ff 1 σ) +
      (L : (d → ℂ) → ℂ) (ObeliskV3M.ReferentialComputation.dualEncode fe ff (-1) (-σ)) =
    0
-/
#guard_msgs in
#check ObeliskV3M.ReferentialComputation.linear_mode_sum_zero

/--
info: 'ObeliskV3M.ReferentialComputation.linear_mode_agreement_no_go' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3M.ReferentialComputation.linear_mode_agreement_no_go

/--
info: ObeliskV3M.ReferentialComputation.linear_mode_agreement_no_go.{u_1} {d : Type u_1} [Fintype d] [DecidableEq d]
  (fe ff : d → ℂ) (L : (d → ℂ) →ₗ[ℂ] ℂ) (σ : ℝ) (v : ℂ) (hv : v ≠ 0) :
  ¬((L : (d → ℂ) → ℂ) (ObeliskV3M.ReferentialComputation.dualEncode fe ff 1 σ) = v ∧
      (L : (d → ℂ) → ℂ) (ObeliskV3M.ReferentialComputation.dualEncode fe ff (-1) (-σ)) = v)
-/
#guard_msgs in
#check ObeliskV3M.ReferentialComputation.linear_mode_agreement_no_go

/--
info: 'ObeliskV3M.ReferentialComputation.heisenberg_pullback_trace' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3M.ReferentialComputation.heisenberg_pullback_trace

/--
info: ObeliskV3M.ReferentialComputation.heisenberg_pullback_trace.{u_1, u_2} {d : Type u_1} {d' : Type u_2} [Fintype d]
  [Fintype d'] [DecidableEq d] [DecidableEq d'] (T : Matrix d' d ℂ) (F : Matrix d' d' ℂ) (R : Matrix d d ℂ) :
  (F * (T * R * T.conjTranspose)).trace = (T.conjTranspose * F * T * R).trace
-/
#guard_msgs in
#check ObeliskV3M.ReferentialComputation.heisenberg_pullback_trace

/--
info: 'ObeliskV3M.ReferentialComputation.pullback_exact_preserves_question' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3M.ReferentialComputation.pullback_exact_preserves_question

/--
info: ObeliskV3M.ReferentialComputation.pullback_exact_preserves_question.{u_1, u_2} {d : Type u_1} {d' : Type u_2}
  [Fintype d] [Fintype d'] [DecidableEq d] [DecidableEq d'] (T : Matrix d' d ℂ) (F : Matrix d' d' ℂ) (E : Matrix d d ℂ)
  (hPull : T.conjTranspose * F * T = E) (R : Matrix d d ℂ) : (F * (T * R * T.conjTranspose)).trace = (E * R).trace
-/
#guard_msgs in
#check ObeliskV3M.ReferentialComputation.pullback_exact_preserves_question

/--
info: def ObeliskV3M.ReferentialComputation.calibratedEncode.{u_1} : {d : Type u_1} → (d → ℂ) → (d → ℂ) → ℂ → ℝ → ℝ → d → ℂ :=
fun {d : Type u_1} (fe ff : d → ℂ) (we : ℂ) (x c : ℝ) => ((↑x : ℂ) * we) • fe + (↑c : ℂ) • ff
-/
#guard_msgs in
#print ObeliskV3M.ReferentialComputation.calibratedEncode

/--
info: 'ObeliskV3M.ReferentialComputation.fixed_port_blind_at_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3M.ReferentialComputation.fixed_port_blind_at_zero

/--
info: ObeliskV3M.ReferentialComputation.fixed_port_blind_at_zero.{u_1} {d : Type u_1} [Fintype d] [DecidableEq d]
  (bf fe ff : d → ℂ) (we : ℂ) (x c : ℝ) (hfe : star bf ⬝ᵥ fe = 0) (hff : star bf ⬝ᵥ ff = 1) :
  star bf ⬝ᵥ ObeliskV3M.ReferentialComputation.calibratedEncode fe ff we x c = (↑c : ℂ)
-/
#guard_msgs in
#check ObeliskV3M.ReferentialComputation.fixed_port_blind_at_zero

/--
info: 'ObeliskV3M.ReferentialComputation.fixed_port_interference_after_evolve' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3M.ReferentialComputation.fixed_port_interference_after_evolve

/--
info: ObeliskV3M.ReferentialComputation.fixed_port_interference_after_evolve.{u_1} {d : Type u_1} [Fintype d] [DecidableEq d]
  (X : Matrix d d ℂ) (bf fe ff : d → ℂ) (σ x c : ℝ) (hfe_ne : star bf ⬝ᵥ X.mulVec fe ≠ 0) :
  have αfe := star bf ⬝ᵥ X.mulVec fe;
  have αff := star bf ⬝ᵥ X.mulVec ff;
  have we := (↑σ : ℂ) * αff / αfe;
  star bf ⬝ᵥ X.mulVec (ObeliskV3M.ReferentialComputation.calibratedEncode fe ff we x c) = αff * (↑(σ * x + c) : ℂ)
-/
#guard_msgs in
#check ObeliskV3M.ReferentialComputation.fixed_port_interference_after_evolve

/--
info: def ObeliskV3M.ReferentialComputation.ruleRotation : ℝ → Matrix (Fin 2) (Fin 2) ℂ :=
fun (θ : ℝ) => (↑(Real.cos θ) : ℂ) • 1 + (↑(Real.sin θ) : ℂ) • !![0, 1; -1, 0]
-/
#guard_msgs in
#print ObeliskV3M.ReferentialComputation.ruleRotation

/--
info: 'ObeliskV3M.ReferentialComputation.sin_mul_sign' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3M.ReferentialComputation.sin_mul_sign

/--
info: ObeliskV3M.ReferentialComputation.sin_mul_sign (θ₀ σ : ℝ) (hσ : σ * σ = 1) : Real.sin (σ * θ₀) = σ * Real.sin θ₀
-/
#guard_msgs in
#check ObeliskV3M.ReferentialComputation.sin_mul_sign

/--
info: 'ObeliskV3M.ReferentialComputation.rule_rotation_call_amplitude' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3M.ReferentialComputation.rule_rotation_call_amplitude

/--
info: ObeliskV3M.ReferentialComputation.rule_rotation_call_amplitude (θ : ℝ) :
  ObeliskV3M.ReferentialComputation.ruleRotation θ 1 0 = -(↑(Real.sin θ) : ℂ)
-/
#guard_msgs in
#check ObeliskV3M.ReferentialComputation.rule_rotation_call_amplitude

/--
info: 'ObeliskV3M.ReferentialComputation.rule_rotation_tracks_rule_sign' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3M.ReferentialComputation.rule_rotation_tracks_rule_sign

/--
info: ObeliskV3M.ReferentialComputation.rule_rotation_tracks_rule_sign (θ₀ σ : ℝ) (hσ : σ * σ = 1) :
  ObeliskV3M.ReferentialComputation.ruleRotation (σ * θ₀) 1 0 = (↑(-σ * Real.sin θ₀) : ℂ)
-/
#guard_msgs in
#check ObeliskV3M.ReferentialComputation.rule_rotation_tracks_rule_sign

/-! ## `ObeliskV6/Analysis/V3/ShannonCells.lean` -/

/--
info: def ObeliskV3M.ShannonCells.kappa : (ℕ → ℕ → ℝ) → ℕ → ℕ → ℝ :=
fun (s : ℕ → ℕ → ℝ) (i j : ℕ) => s i (j - 1) + s (i + 1) j - s (i + 1) (j - 1) - s i j
-/
#guard_msgs in
#print ObeliskV3M.ShannonCells.kappa

/--
info: def ObeliskV3M.ShannonCells.block : (ℕ → ℕ → ℝ) → ℕ → ℕ → ℝ :=
fun (s : ℕ → ℕ → ℝ) (start stop : ℕ) => if start < stop then s start (stop - 1) else 0
-/
#guard_msgs in
#print ObeliskV3M.ShannonCells.block

/--
info: 'ObeliskV3M.ShannonCells.sum_shift' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3M.ShannonCells.sum_shift

/--
info: ObeliskV3M.ShannonCells.sum_shift (f : ℕ → ℝ) (n : ℕ) :
  ∑ i ∈ Finset.range n, f (i + 1) = ∑ j ∈ Finset.range (n + 1), f j - f 0
-/
#guard_msgs in
#check ObeliskV3M.ShannonCells.sum_shift

/--
info: 'ObeliskV3M.ShannonCells.column_sum' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3M.ShannonCells.column_sum

/--
info: ObeliskV3M.ShannonCells.column_sum (s : ℕ → ℕ → ℝ) (empty : ∀ (k : ℕ), s (k + 1) k = 0) {n : ℕ} (hn : 0 < n) :
  ∑ i ∈ Finset.range n, ObeliskV3M.ShannonCells.kappa s i n = s 0 (n - 1) + s n n - s 0 n
-/
#guard_msgs in
#check ObeliskV3M.ShannonCells.column_sum

/--
info: 'ObeliskV3M.ShannonCells.cells_from_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3M.ShannonCells.cells_from_zero

/--
info: ObeliskV3M.ShannonCells.cells_from_zero (s : ℕ → ℕ → ℝ) (empty : ∀ (k : ℕ), s (k + 1) k = 0) (n : ℕ) :
  ∑ j ∈ Finset.range n, ∑ i ∈ Finset.range j, ObeliskV3M.ShannonCells.kappa s i j =
    ∑ j ∈ Finset.range n, s j j - ObeliskV3M.ShannonCells.block s 0 n
-/
#guard_msgs in
#check ObeliskV3M.ShannonCells.cells_from_zero

/--
info: 'ObeliskV3M.ShannonCells.kappa_shift' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3M.ShannonCells.kappa_shift

/--
info: ObeliskV3M.ShannonCells.kappa_shift (s : ℕ → ℕ → ℝ) (L i j : ℕ) (hj : 0 < j) :
  ObeliskV3M.ShannonCells.kappa (fun (a b : ℕ) => s (L + a) (L + b)) i j =
    ObeliskV3M.ShannonCells.kappa s (L + i) (L + j)
-/
#guard_msgs in
#check ObeliskV3M.ShannonCells.kappa_shift

/--
info: 'ObeliskV3M.ShannonCells.cells_in_window' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3M.ShannonCells.cells_in_window

/--
info: ObeliskV3M.ShannonCells.cells_in_window (s : ℕ → ℕ → ℝ) (empty : ∀ (k : ℕ), s (k + 1) k = 0) (L n : ℕ) :
  ∑ j ∈ Finset.range n, ∑ i ∈ Finset.range j, ObeliskV3M.ShannonCells.kappa s (L + i) (L + j) =
    ∑ j ∈ Finset.range n, s (L + j) (L + j) - ObeliskV3M.ShannonCells.block s L (L + n)
-/
#guard_msgs in
#check ObeliskV3M.ShannonCells.cells_in_window

/--
info: def ObeliskV3M.ShannonCells.diagSum : (ℕ → ℕ → ℝ) → ℕ → ℕ → ℝ :=
fun (s : ℕ → ℕ → ℝ) (start len : ℕ) => ∑ j ∈ Finset.range len, s (start + j) (start + j)
-/
#guard_msgs in
#print ObeliskV3M.ShannonCells.diagSum

/--
info: 'ObeliskV3M.ShannonCells.diagSum_append' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3M.ShannonCells.diagSum_append

/--
info: ObeliskV3M.ShannonCells.diagSum_append (s : ℕ → ℕ → ℝ) (start m n : ℕ) :
  ObeliskV3M.ShannonCells.diagSum s start (m + n) =
    ObeliskV3M.ShannonCells.diagSum s start m + ObeliskV3M.ShannonCells.diagSum s (start + m) n
-/
#guard_msgs in
#check ObeliskV3M.ShannonCells.diagSum_append

/--
info: 'ObeliskV3M.ShannonCells.diagSum_four_cancel' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3M.ShannonCells.diagSum_four_cancel

/--
info: ObeliskV3M.ShannonCells.diagSum_four_cancel (s : ℕ → ℕ → ℝ) (L a b c : ℕ) :
  ObeliskV3M.ShannonCells.diagSum s L (a + b + c) - ObeliskV3M.ShannonCells.diagSum s L (a + b) -
        ObeliskV3M.ShannonCells.diagSum s (L + a) (b + c) +
      ObeliskV3M.ShannonCells.diagSum s (L + a) b =
    0
-/
#guard_msgs in
#check ObeliskV3M.ShannonCells.diagSum_four_cancel

/--
info: 'ObeliskV3M.ShannonCells.four_window_blocks' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3M.ShannonCells.four_window_blocks

/--
info: ObeliskV3M.ShannonCells.four_window_blocks (s : ℕ → ℕ → ℝ) (empty : ∀ (k : ℕ), s (k + 1) k = 0) (L a b c : ℕ) :
  ∑ j ∈ Finset.range (a + b + c), ∑ i ∈ Finset.range j, ObeliskV3M.ShannonCells.kappa s (L + i) (L + j) -
          ∑ j ∈ Finset.range (a + b), ∑ i ∈ Finset.range j, ObeliskV3M.ShannonCells.kappa s (L + i) (L + j) -
        ∑ j ∈ Finset.range (b + c), ∑ i ∈ Finset.range j, ObeliskV3M.ShannonCells.kappa s (L + a + i) (L + a + j) +
      ∑ j ∈ Finset.range b, ∑ i ∈ Finset.range j, ObeliskV3M.ShannonCells.kappa s (L + a + i) (L + a + j) =
    ObeliskV3M.ShannonCells.block s L (L + a + b) + ObeliskV3M.ShannonCells.block s (L + a) (L + a + b + c) -
        ObeliskV3M.ShannonCells.block s (L + a) (L + a + b) -
      ObeliskV3M.ShannonCells.block s L (L + a + b + c)
-/
#guard_msgs in
#check ObeliskV3M.ShannonCells.four_window_blocks

/-! ## `ObeliskV6/Analysis/V3/StokesMatrix.lean` -/

/--
info: def ObeliskV3M.StokesMatrix.stokesJ : ℝ → ℝ → ℝ → ℝ → Matrix (Fin 2) (Fin 2) ℂ :=
fun (S0 S1 S2 S3 : ℝ) =>
  !![((↑S0 : ℂ) + (↑S3 : ℂ)) / 2, ((↑S1 : ℂ) - (↑S2 : ℂ) * Complex.I) / 2;
    ((↑S1 : ℂ) + (↑S2 : ℂ) * Complex.I) / 2, ((↑S0 : ℂ) - (↑S3 : ℂ)) / 2]
-/
#guard_msgs in
#print ObeliskV3M.StokesMatrix.stokesJ

/--
info: def ObeliskV3M.StokesMatrix.rad : ℝ → ℝ → ℝ → ℝ :=
fun (S1 S2 S3 : ℝ) => √(S1 ^ 2 + S2 ^ 2 + S3 ^ 2)
-/
#guard_msgs in
#print ObeliskV3M.StokesMatrix.rad

/--
info: def ObeliskV3M.StokesMatrix.pauliX : Matrix (Fin 2) (Fin 2) ℂ :=
!![0, 1; 1, 0]
-/
#guard_msgs in
#print ObeliskV3M.StokesMatrix.pauliX

/--
info: def ObeliskV3M.StokesMatrix.pauliY : Matrix (Fin 2) (Fin 2) ℂ :=
!![0, -Complex.I; Complex.I, 0]
-/
#guard_msgs in
#print ObeliskV3M.StokesMatrix.pauliY

/--
info: def ObeliskV3M.StokesMatrix.pauliZ : Matrix (Fin 2) (Fin 2) ℂ :=
!![1, 0; 0, -1]
-/
#guard_msgs in
#print ObeliskV3M.StokesMatrix.pauliZ

/--
info: def ObeliskV3M.StokesMatrix.rho : ObeliskV3.Bloch ℝ → Matrix (Fin 2) (Fin 2) ℂ :=
fun (v : ObeliskV3.Bloch ℝ) =>
  (1 / 2) •
    (1 + (↑v.x : ℂ) • ObeliskV3M.StokesMatrix.pauliX + (↑v.y : ℂ) • ObeliskV3M.StokesMatrix.pauliY +
      (↑v.z : ℂ) • ObeliskV3M.StokesMatrix.pauliZ)
-/
#guard_msgs in
#print ObeliskV3M.StokesMatrix.rho

/--
info: 'ObeliskV3M.StokesMatrix.rho_eq_stokesJ' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3M.StokesMatrix.rho_eq_stokesJ

/--
info: ObeliskV3M.StokesMatrix.rho_eq_stokesJ (v : ObeliskV3.Bloch ℝ) :
  ObeliskV3M.StokesMatrix.rho v = ObeliskV3M.StokesMatrix.stokesJ 1 v.x v.y v.z
-/
#guard_msgs in
#check ObeliskV3M.StokesMatrix.rho_eq_stokesJ

/--
info: 'ObeliskV3M.StokesMatrix.stokesJ_isHermitian' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3M.StokesMatrix.stokesJ_isHermitian

/--
info: ObeliskV3M.StokesMatrix.stokesJ_isHermitian (S0 S1 S2 S3 : ℝ) :
  (ObeliskV3M.StokesMatrix.stokesJ S0 S1 S2 S3).IsHermitian
-/
#guard_msgs in
#check ObeliskV3M.StokesMatrix.stokesJ_isHermitian

/--
info: 'ObeliskV3M.StokesMatrix.stokesJ_trace' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3M.StokesMatrix.stokesJ_trace

/--
info: ObeliskV3M.StokesMatrix.stokesJ_trace (S0 S1 S2 S3 : ℝ) :
  (ObeliskV3M.StokesMatrix.stokesJ S0 S1 S2 S3).trace = (↑S0 : ℂ)
-/
#guard_msgs in
#check ObeliskV3M.StokesMatrix.stokesJ_trace

/--
info: 'ObeliskV3M.StokesMatrix.stokesJ_det' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3M.StokesMatrix.stokesJ_det

/--
info: ObeliskV3M.StokesMatrix.stokesJ_det (S0 S1 S2 S3 : ℝ) :
  (ObeliskV3M.StokesMatrix.stokesJ S0 S1 S2 S3).det = (↑((S0 ^ 2 - (S1 ^ 2 + S2 ^ 2 + S3 ^ 2)) / 4) : ℂ)
-/
#guard_msgs in
#check ObeliskV3M.StokesMatrix.stokesJ_det

/--
info: 'ObeliskV3M.StokesMatrix.rho_hermitian_trace_det' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3M.StokesMatrix.rho_hermitian_trace_det

/--
info: ObeliskV3M.StokesMatrix.rho_hermitian_trace_det (v : ObeliskV3.Bloch ℝ) :
  (ObeliskV3M.StokesMatrix.rho v).IsHermitian ∧
    (ObeliskV3M.StokesMatrix.rho v).trace = 1 ∧ (ObeliskV3M.StokesMatrix.rho v).det = (↑((1 - v.sqNorm) / 4) : ℂ)
-/
#guard_msgs in
#check ObeliskV3M.StokesMatrix.rho_hermitian_trace_det

/--
info: def ObeliskV3M.StokesMatrix.stokesQ : ℝ → ℝ → ℝ → ℝ → ℂ → ℂ → ℝ :=
fun (S0 S1 S2 S3 : ℝ) (u0 u1 : ℂ) =>
  (S0 * ((Complex.normSq : ℂ → ℝ) u0 + (Complex.normSq : ℂ → ℝ) u1) + S1 * (2 * ((starRingEnd ℂ : ℂ → ℂ) u0 * u1).re) +
        S2 * (2 * ((starRingEnd ℂ : ℂ → ℂ) u0 * u1).im) +
      S3 * ((Complex.normSq : ℂ → ℝ) u0 - (Complex.normSq : ℂ → ℝ) u1)) /
    2
-/
#guard_msgs in
#print ObeliskV3M.StokesMatrix.stokesQ

/--
info: 'ObeliskV3M.StokesMatrix.stokesJ_quad' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3M.StokesMatrix.stokesJ_quad

/--
info: ObeliskV3M.StokesMatrix.stokesJ_quad (S0 S1 S2 S3 : ℝ) (u : Fin 2 → ℂ) :
  star u ⬝ᵥ (ObeliskV3M.StokesMatrix.stokesJ S0 S1 S2 S3).mulVec u =
    (↑(ObeliskV3M.StokesMatrix.stokesQ S0 S1 S2 S3 (u 0) (u 1)) : ℂ)
-/
#guard_msgs in
#check ObeliskV3M.StokesMatrix.stokesJ_quad

/--
info: 'ObeliskV3M.StokesMatrix.stokesJ_eigen_min' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3M.StokesMatrix.stokesJ_eigen_min

/--
info: ObeliskV3M.StokesMatrix.stokesJ_eigen_min (S0 S1 S2 S3 : ℝ) :
  ∃ (v : Fin 2 → ℂ),
    v ≠ 0 ∧
      (ObeliskV3M.StokesMatrix.stokesJ S0 S1 S2 S3).mulVec v =
        (↑((S0 - ObeliskV3M.StokesMatrix.rad S1 S2 S3) / 2) : ℂ) • v
-/
#guard_msgs in
#check ObeliskV3M.StokesMatrix.stokesJ_eigen_min

/--
info: 'ObeliskV3M.StokesMatrix.stokesJ_eigen_max' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3M.StokesMatrix.stokesJ_eigen_max

/--
info: ObeliskV3M.StokesMatrix.stokesJ_eigen_max (S0 S1 S2 S3 : ℝ) :
  ∃ (v : Fin 2 → ℂ),
    v ≠ 0 ∧
      (ObeliskV3M.StokesMatrix.stokesJ S0 S1 S2 S3).mulVec v =
        (↑((S0 + ObeliskV3M.StokesMatrix.rad S1 S2 S3) / 2) : ℂ) • v
-/
#guard_msgs in
#check ObeliskV3M.StokesMatrix.stokesJ_eigen_max

/--
info: 'ObeliskV3M.StokesMatrix.stokesQ_isLeast' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3M.StokesMatrix.stokesQ_isLeast

/--
info: ObeliskV3M.StokesMatrix.stokesQ_isLeast (S0 S1 S2 S3 : ℝ) :
  IsLeast
    {q : ℝ |
      ∃ (u0 : ℂ) (u1 : ℂ),
        (Complex.normSq : ℂ → ℝ) u0 + (Complex.normSq : ℂ → ℝ) u1 = 1 ∧
          q = ObeliskV3M.StokesMatrix.stokesQ S0 S1 S2 S3 u0 u1}
    ((S0 - ObeliskV3M.StokesMatrix.rad S1 S2 S3) / 2)
-/
#guard_msgs in
#check ObeliskV3M.StokesMatrix.stokesQ_isLeast

/--
info: 'ObeliskV3M.StokesMatrix.stokesQ_isGreatest' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3M.StokesMatrix.stokesQ_isGreatest

/--
info: ObeliskV3M.StokesMatrix.stokesQ_isGreatest (S0 S1 S2 S3 : ℝ) :
  IsGreatest
    {q : ℝ |
      ∃ (u0 : ℂ) (u1 : ℂ),
        (Complex.normSq : ℂ → ℝ) u0 + (Complex.normSq : ℂ → ℝ) u1 = 1 ∧
          q = ObeliskV3M.StokesMatrix.stokesQ S0 S1 S2 S3 u0 u1}
    ((S0 + ObeliskV3M.StokesMatrix.rad S1 S2 S3) / 2)
-/
#guard_msgs in
#check ObeliskV3M.StokesMatrix.stokesQ_isGreatest

/--
info: 'ObeliskV3M.StokesMatrix.stokesJ_sq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3M.StokesMatrix.stokesJ_sq

/--
info: ObeliskV3M.StokesMatrix.stokesJ_sq (S0 S1 S2 S3 : ℝ) :
  ObeliskV3M.StokesMatrix.stokesJ S0 S1 S2 S3 * ObeliskV3M.StokesMatrix.stokesJ S0 S1 S2 S3 =
    (↑S0 : ℂ) • ObeliskV3M.StokesMatrix.stokesJ S0 S1 S2 S3 -
      (↑((S0 ^ 2 - ObeliskV3M.StokesMatrix.rad S1 S2 S3 ^ 2) / 4) : ℂ) • 1
-/
#guard_msgs in
#check ObeliskV3M.StokesMatrix.stokesJ_sq

/--
info: 'ObeliskV3M.StokesMatrix.stokesJ_eigenvalue' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3M.StokesMatrix.stokesJ_eigenvalue

/--
info: ObeliskV3M.StokesMatrix.stokesJ_eigenvalue {S0 S1 S2 S3 : ℝ} {μ : ℂ} {v : Fin 2 → ℂ} (hv : v ≠ 0)
  (he : (ObeliskV3M.StokesMatrix.stokesJ S0 S1 S2 S3).mulVec v = μ • v) :
  μ = (↑((S0 + ObeliskV3M.StokesMatrix.rad S1 S2 S3) / 2) : ℂ) ∨
    μ = (↑((S0 - ObeliskV3M.StokesMatrix.rad S1 S2 S3) / 2) : ℂ)
-/
#guard_msgs in
#check ObeliskV3M.StokesMatrix.stokesJ_eigenvalue

/--
info: 'ObeliskV3M.StokesMatrix.stokesJ_posSemidef_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3M.StokesMatrix.stokesJ_posSemidef_iff

/--
info: ObeliskV3M.StokesMatrix.stokesJ_posSemidef_iff (S0 S1 S2 S3 : ℝ) :
  (ObeliskV3M.StokesMatrix.stokesJ S0 S1 S2 S3).PosSemidef ↔ ObeliskV3M.StokesMatrix.rad S1 S2 S3 ≤ S0
-/
#guard_msgs in
#check ObeliskV3M.StokesMatrix.stokesJ_posSemidef_iff

/--
info: 'ObeliskV3M.StokesMatrix.stokesJ_posSemidef_iff_cone' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3M.StokesMatrix.stokesJ_posSemidef_iff_cone

/--
info: ObeliskV3M.StokesMatrix.stokesJ_posSemidef_iff_cone (S0 S1 S2 S3 : ℝ) :
  (ObeliskV3M.StokesMatrix.stokesJ S0 S1 S2 S3).PosSemidef ↔ 0 ≤ S0 ∧ S1 ^ 2 + S2 ^ 2 + S3 ^ 2 ≤ S0 ^ 2
-/
#guard_msgs in
#check ObeliskV3M.StokesMatrix.stokesJ_posSemidef_iff_cone

/--
info: 'ObeliskV3M.StokesMatrix.stokesJ_posDef_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3M.StokesMatrix.stokesJ_posDef_iff

/--
info: ObeliskV3M.StokesMatrix.stokesJ_posDef_iff (S0 S1 S2 S3 : ℝ) :
  (ObeliskV3M.StokesMatrix.stokesJ S0 S1 S2 S3).PosDef ↔ ObeliskV3M.StokesMatrix.rad S1 S2 S3 < S0
-/
#guard_msgs in
#check ObeliskV3M.StokesMatrix.stokesJ_posDef_iff

/--
info: 'ObeliskV3M.StokesMatrix.rho_posSemidef_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3M.StokesMatrix.rho_posSemidef_iff

/--
info: ObeliskV3M.StokesMatrix.rho_posSemidef_iff (v : ObeliskV3.Bloch ℝ) :
  (ObeliskV3M.StokesMatrix.rho v).PosSemidef ↔ v.sqNorm ≤ 1
-/
#guard_msgs in
#check ObeliskV3M.StokesMatrix.rho_posSemidef_iff

/--
info: 'ObeliskV3M.StokesMatrix.rho_posDef_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3M.StokesMatrix.rho_posDef_iff

/--
info: ObeliskV3M.StokesMatrix.rho_posDef_iff (v : ObeliskV3.Bloch ℝ) : (ObeliskV3M.StokesMatrix.rho v).PosDef ↔ v.sqNorm < 1
-/
#guard_msgs in
#check ObeliskV3M.StokesMatrix.rho_posDef_iff

/--
info: 'ObeliskV3M.StokesMatrix.stokesJ_inj' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3M.StokesMatrix.stokesJ_inj

/--
info: ObeliskV3M.StokesMatrix.stokesJ_inj {S0 S1 S2 S3 T0 T1 T2 T3 : ℝ}
  (h : ObeliskV3M.StokesMatrix.stokesJ S0 S1 S2 S3 = ObeliskV3M.StokesMatrix.stokesJ T0 T1 T2 T3) :
  S0 = T0 ∧ S1 = T1 ∧ S2 = T2 ∧ S3 = T3
-/
#guard_msgs in
#check ObeliskV3M.StokesMatrix.stokesJ_inj

/--
info: 'ObeliskV3M.StokesMatrix.hermitian_eq_stokesJ' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3M.StokesMatrix.hermitian_eq_stokesJ

/--
info: ObeliskV3M.StokesMatrix.hermitian_eq_stokesJ {M : Matrix (Fin 2) (Fin 2) ℂ} (hM : M.IsHermitian) :
  M = ObeliskV3M.StokesMatrix.stokesJ (M 0 0 + M 1 1).re (2 * (M 1 0).re) (2 * (M 1 0).im) (M 0 0 - M 1 1).re
-/
#guard_msgs in
#check ObeliskV3M.StokesMatrix.hermitian_eq_stokesJ

/--
info: 'ObeliskV3M.StokesMatrix.hermitian_trace_one_eq_rho' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3M.StokesMatrix.hermitian_trace_one_eq_rho

/--
info: ObeliskV3M.StokesMatrix.hermitian_trace_one_eq_rho {M : Matrix (Fin 2) (Fin 2) ℂ} (hM : M.IsHermitian)
  (ht : M.trace = 1) :
  M = ObeliskV3M.StokesMatrix.rho { x := 2 * (M 1 0).re, y := 2 * (M 1 0).im, z := (M 0 0 - M 1 1).re } ∧
    ∀ (v : ObeliskV3.Bloch ℝ),
      M = ObeliskV3M.StokesMatrix.rho v → v = { x := 2 * (M 1 0).re, y := 2 * (M 1 0).im, z := (M 0 0 - M 1 1).re }
-/
#guard_msgs in
#check ObeliskV3M.StokesMatrix.hermitian_trace_one_eq_rho

/--
info: 'ObeliskV3M.StokesMatrix.rho_inj' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3M.StokesMatrix.rho_inj

/--
info: ObeliskV3M.StokesMatrix.rho_inj {v w : ObeliskV3.Bloch ℝ}
  (h : ObeliskV3M.StokesMatrix.rho v = ObeliskV3M.StokesMatrix.rho w) : v = w
-/
#guard_msgs in
#check ObeliskV3M.StokesMatrix.rho_inj

/--
info: 'ObeliskV3M.StokesMatrix.boundary_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3M.StokesMatrix.boundary_iff

/--
info: ObeliskV3M.StokesMatrix.boundary_iff (S0 S1 S2 S3 : ℝ) :
  ObeliskV3M.StokesMatrix.rad S1 S2 S3 = S0 ∧ 0 < S0 ↔
    (ObeliskV3M.StokesMatrix.stokesJ S0 S1 S2 S3).PosSemidef ∧
      (ObeliskV3M.StokesMatrix.stokesJ S0 S1 S2 S3).det = 0 ∧ ObeliskV3M.StokesMatrix.stokesJ S0 S1 S2 S3 ≠ 0
-/
#guard_msgs in
#check ObeliskV3M.StokesMatrix.boundary_iff

/--
info: def ObeliskV3M.StokesMatrix.pairStokes : ℂ → ℂ → ℝ × ℝ × ℝ × ℝ :=
fun (a b : ℂ) =>
  ((Complex.normSq : ℂ → ℝ) a + (Complex.normSq : ℂ → ℝ) b, 2 * ((starRingEnd ℂ : ℂ → ℂ) a * b).re,
    2 * ((starRingEnd ℂ : ℂ → ℂ) a * b).im, (Complex.normSq : ℂ → ℝ) a - (Complex.normSq : ℂ → ℝ) b)
-/
#guard_msgs in
#print ObeliskV3M.StokesMatrix.pairStokes

/--
info: 'ObeliskV3M.StokesMatrix.pair_outer_on_cone' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3M.StokesMatrix.pair_outer_on_cone

/--
info: ObeliskV3M.StokesMatrix.pair_outer_on_cone (a b : ℂ) :
  Matrix.vecMulVec ![a, b] (star ![a, b]) =
      ObeliskV3M.StokesMatrix.stokesJ (ObeliskV3M.StokesMatrix.pairStokes a b).1
        (ObeliskV3M.StokesMatrix.pairStokes a b).2.1 (ObeliskV3M.StokesMatrix.pairStokes a b).2.2.1
        (ObeliskV3M.StokesMatrix.pairStokes a b).2.2.2 ∧
    (ObeliskV3M.StokesMatrix.pairStokes a b).2.1 ^ 2 + (ObeliskV3M.StokesMatrix.pairStokes a b).2.2.1 ^ 2 +
        (ObeliskV3M.StokesMatrix.pairStokes a b).2.2.2 ^ 2 =
      (ObeliskV3M.StokesMatrix.pairStokes a b).1 ^ 2
-/
#guard_msgs in
#check ObeliskV3M.StokesMatrix.pair_outer_on_cone

/--
info: 'ObeliskV3M.StokesMatrix.boundary_iff_rankOne' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3M.StokesMatrix.boundary_iff_rankOne

/--
info: ObeliskV3M.StokesMatrix.boundary_iff_rankOne (S0 S1 S2 S3 : ℝ) :
  ObeliskV3M.StokesMatrix.rad S1 S2 S3 = S0 ∧ 0 < S0 ↔
    ∃ (v : Fin 2 → ℂ), v ≠ 0 ∧ ObeliskV3M.StokesMatrix.stokesJ S0 S1 S2 S3 = Matrix.vecMulVec v (star v)
-/
#guard_msgs in
#check ObeliskV3M.StokesMatrix.boundary_iff_rankOne

/--
info: 'ObeliskV3M.StokesMatrix.rho_pure_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3M.StokesMatrix.rho_pure_iff

/--
info: ObeliskV3M.StokesMatrix.rho_pure_iff (v : ObeliskV3.Bloch ℝ) :
  (v.sqNorm = 1 ↔ ∃ (w : Fin 2 → ℂ), w ≠ 0 ∧ ObeliskV3M.StokesMatrix.rho v = Matrix.vecMulVec w (star w)) ∧
    (v.sqNorm = 1 ↔ ObeliskV3M.StokesMatrix.rho v * ObeliskV3M.StokesMatrix.rho v = ObeliskV3M.StokesMatrix.rho v)
-/
#guard_msgs in
#check ObeliskV3M.StokesMatrix.rho_pure_iff

/--
info: 'ObeliskV3M.StokesMatrix.pauli_expectations' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3M.StokesMatrix.pauli_expectations

/--
info: ObeliskV3M.StokesMatrix.pauli_expectations (v : ObeliskV3.Bloch ℝ) :
  (ObeliskV3M.StokesMatrix.rho v * ObeliskV3M.StokesMatrix.pauliX).trace = (↑v.x : ℂ) ∧
    (ObeliskV3M.StokesMatrix.rho v * ObeliskV3M.StokesMatrix.pauliY).trace = (↑v.y : ℂ) ∧
      (ObeliskV3M.StokesMatrix.rho v * ObeliskV3M.StokesMatrix.pauliZ).trace = (↑v.z : ℂ)
-/
#guard_msgs in
#check ObeliskV3M.StokesMatrix.pauli_expectations

/--
info: 'ObeliskV3M.StokesMatrix.two_trace_sq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3M.StokesMatrix.two_trace_sq

/--
info: ObeliskV3M.StokesMatrix.two_trace_sq (v : ObeliskV3.Bloch ℝ) :
  2 * (ObeliskV3M.StokesMatrix.rho v * ObeliskV3M.StokesMatrix.rho v).trace = (↑v.purityTwice : ℂ)
-/
#guard_msgs in
#check ObeliskV3M.StokesMatrix.two_trace_sq

/--
info: 'ObeliskV3M.StokesMatrix.four_normSq_offDiag' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3M.StokesMatrix.four_normSq_offDiag

/--
info: ObeliskV3M.StokesMatrix.four_normSq_offDiag (v : ObeliskV3.Bloch ℝ) :
  4 * (Complex.normSq : ℂ → ℝ) (ObeliskV3M.StokesMatrix.rho v 0 1) = v.transverseSq
-/
#guard_msgs in
#check ObeliskV3M.StokesMatrix.four_normSq_offDiag

/--
info: 'ObeliskV3M.StokesMatrix.dephase_matrix' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3M.StokesMatrix.dephase_matrix

/--
info: ObeliskV3M.StokesMatrix.dephase_matrix (v : ObeliskV3.Bloch ℝ) :
  (1 / 2) •
      (ObeliskV3M.StokesMatrix.rho v +
        ObeliskV3M.StokesMatrix.pauliZ * ObeliskV3M.StokesMatrix.rho v * ObeliskV3M.StokesMatrix.pauliZ) =
    ObeliskV3M.StokesMatrix.rho v.dephase
-/
#guard_msgs in
#check ObeliskV3M.StokesMatrix.dephase_matrix

/--
info: 'ObeliskV3M.StokesMatrix.partialDephase_matrix' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3M.StokesMatrix.partialDephase_matrix

/--
info: ObeliskV3M.StokesMatrix.partialDephase_matrix (η : ℝ) (v : ObeliskV3.Bloch ℝ) :
  (↑((1 + η) / 2) : ℂ) • ObeliskV3M.StokesMatrix.rho v +
      (↑((1 - η) / 2) : ℂ) •
        (ObeliskV3M.StokesMatrix.pauliZ * ObeliskV3M.StokesMatrix.rho v * ObeliskV3M.StokesMatrix.pauliZ) =
    ObeliskV3M.StokesMatrix.rho (ObeliskV3.Bloch.partialDephase η v)
-/
#guard_msgs in
#check ObeliskV3M.StokesMatrix.partialDephase_matrix

/--
info: def ObeliskV3M.StokesMatrix.zPhase : ℝ → Matrix (Fin 2) (Fin 2) ℂ :=
fun (α : ℝ) => !![Complex.exp ((↑(-(α / 2)) : ℂ) * Complex.I), 0; 0, Complex.exp ((↑(α / 2) : ℂ) * Complex.I)]
-/
#guard_msgs in
#print ObeliskV3M.StokesMatrix.zPhase

/--
info: 'ObeliskV3M.StokesMatrix.zPhase_unitary' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3M.StokesMatrix.zPhase_unitary

/--
info: ObeliskV3M.StokesMatrix.zPhase_unitary (α : ℝ) :
  ObeliskV3M.StokesMatrix.zPhase α * (ObeliskV3M.StokesMatrix.zPhase α).conjTranspose = 1
-/
#guard_msgs in
#check ObeliskV3M.StokesMatrix.zPhase_unitary

/--
info: 'ObeliskV3M.StokesMatrix.zRot_matrix' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3M.StokesMatrix.zRot_matrix

/--
info: ObeliskV3M.StokesMatrix.zRot_matrix (α : ℝ) (v : ObeliskV3.Bloch ℝ) :
  ObeliskV3M.StokesMatrix.zPhase α * ObeliskV3M.StokesMatrix.rho v * (ObeliskV3M.StokesMatrix.zPhase α).conjTranspose =
    ObeliskV3M.StokesMatrix.rho (ObeliskV3.Bloch.zRot (Real.cos α) (Real.sin α) v)
-/
#guard_msgs in
#check ObeliskV3M.StokesMatrix.zRot_matrix

/--
info: 'ObeliskV3M.StokesMatrix.scale_matrix' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3M.StokesMatrix.scale_matrix

/--
info: ObeliskV3M.StokesMatrix.scale_matrix (c : ℝ) (v : ObeliskV3.Bloch ℝ) :
  (↑c : ℂ) • ObeliskV3M.StokesMatrix.rho v + (↑(1 - c) : ℂ) • (1 / 2) • 1 =
    ObeliskV3M.StokesMatrix.rho (ObeliskV3.Bloch.scale c v)
-/
#guard_msgs in
#check ObeliskV3M.StokesMatrix.scale_matrix

/--
info: 'ObeliskV3M.StokesMatrix.diagonal_matrix' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3M.StokesMatrix.diagonal_matrix

/--
info: ObeliskV3M.StokesMatrix.diagonal_matrix (t : ℝ) :
  !![(↑((1 + t) / 2) : ℂ), 0; 0, (↑((1 - t) / 2) : ℂ)] = ObeliskV3M.StokesMatrix.rho (ObeliskV3.Bloch.diagonal t)
-/
#guard_msgs in
#check ObeliskV3M.StokesMatrix.diagonal_matrix

/--
info: def ObeliskV3M.StokesMatrix.projN : ℝ → ℝ → ℝ → Matrix (Fin 2) (Fin 2) ℂ :=
fun (n1 n2 n3 : ℝ) => ObeliskV3M.StokesMatrix.stokesJ 1 n1 n2 n3
-/
#guard_msgs in
#print ObeliskV3M.StokesMatrix.projN

/--
info: 'ObeliskV3M.StokesMatrix.projN_idem_trace' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3M.StokesMatrix.projN_idem_trace

/--
info: ObeliskV3M.StokesMatrix.projN_idem_trace {n1 n2 n3 : ℝ} (h : n1 ^ 2 + n2 ^ 2 + n3 ^ 2 = 1) (S0 S1 S2 S3 : ℝ) :
  ObeliskV3M.StokesMatrix.projN n1 n2 n3 * ObeliskV3M.StokesMatrix.projN n1 n2 n3 =
      ObeliskV3M.StokesMatrix.projN n1 n2 n3 ∧
    (ObeliskV3M.StokesMatrix.stokesJ S0 S1 S2 S3 * ObeliskV3M.StokesMatrix.projN n1 n2 n3).trace =
      (↑((S0 + (S1 * n1 + S2 * n2 + S3 * n3)) / 2) : ℂ)
-/
#guard_msgs in
#check ObeliskV3M.StokesMatrix.projN_idem_trace

/--
info: 'ObeliskV3M.StokesMatrix.dephaseAxis' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3M.StokesMatrix.dephaseAxis

/--
info: ObeliskV3M.StokesMatrix.dephaseAxis {n1 n2 n3 : ℝ} (h : n1 ^ 2 + n2 ^ 2 + n3 ^ 2 = 1) (S0 S1 S2 S3 : ℝ) :
  ObeliskV3M.StokesMatrix.projN n1 n2 n3 * ObeliskV3M.StokesMatrix.stokesJ S0 S1 S2 S3 *
        ObeliskV3M.StokesMatrix.projN n1 n2 n3 +
      ObeliskV3M.StokesMatrix.projN (-n1) (-n2) (-n3) * ObeliskV3M.StokesMatrix.stokesJ S0 S1 S2 S3 *
        ObeliskV3M.StokesMatrix.projN (-n1) (-n2) (-n3) =
    ObeliskV3M.StokesMatrix.stokesJ S0 ((S1 * n1 + S2 * n2 + S3 * n3) * n1) ((S1 * n1 + S2 * n2 + S3 * n3) * n2)
      ((S1 * n1 + S2 * n2 + S3 * n3) * n3)
-/
#guard_msgs in
#check ObeliskV3M.StokesMatrix.dephaseAxis

/--
info: 'ObeliskV3M.StokesMatrix.represents_cell_density' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3M.StokesMatrix.represents_cell_density

/--
info: ObeliskV3M.StokesMatrix.represents_cell_density (v : ObeliskV3.Bloch ℝ) (p : ObeliskV3.Pt ℝ ℝ) (hp : ObeliskV3.IsCell p)
  (hv : ObeliskV3.Represents v p) :
  (ObeliskV3M.StokesMatrix.rho v).PosSemidef ∧
    (ObeliskV3M.StokesMatrix.rho v).trace = 1 ∧
      (ObeliskV3M.StokesMatrix.rho v).det = (↑((1 - p.r ^ 2) / 4) : ℂ) ∧
        (∀ (μ : ℂ) (w : Fin 2 → ℂ),
            w ≠ 0 →
              (ObeliskV3M.StokesMatrix.rho v).mulVec w = μ • w →
                μ = (↑((1 + p.r) / 2) : ℂ) ∨ μ = (↑((1 - p.r) / 2) : ℂ)) ∧
          (∃ (w : Fin 2 → ℂ), w ≠ 0 ∧ (ObeliskV3M.StokesMatrix.rho v).mulVec w = (↑((1 + p.r) / 2) : ℂ) • w) ∧
            ∃ (w : Fin 2 → ℂ), w ≠ 0 ∧ (ObeliskV3M.StokesMatrix.rho v).mulVec w = (↑((1 - p.r) / 2) : ℂ) • w
-/
#guard_msgs in
#check ObeliskV3M.StokesMatrix.represents_cell_density

/--
info: def ObeliskV3M.StokesMatrix.h2 : ℝ → ℝ :=
fun (p : ℝ) => Real.binEntropy p / Real.log 2
-/
#guard_msgs in
#print ObeliskV3M.StokesMatrix.h2

/--
info: def ObeliskV3M.StokesMatrix.shadowH : ℝ → ℝ :=
fun (c : ℝ) => ObeliskV3M.StokesMatrix.h2 ((1 + c) / 2)
-/
#guard_msgs in
#print ObeliskV3M.StokesMatrix.shadowH

/--
info: def ObeliskV3M.StokesMatrix.blochNorm : ObeliskV3.Bloch ℝ → ℝ :=
fun (v : ObeliskV3.Bloch ℝ) => √v.sqNorm
-/
#guard_msgs in
#print ObeliskV3M.StokesMatrix.blochNorm

/--
info: 'ObeliskV3M.StokesMatrix.shadow_entropy' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3M.StokesMatrix.shadow_entropy

/--
info: ObeliskV3M.StokesMatrix.shadow_entropy {n v : ObeliskV3.Bloch ℝ} (hn : n.sqNorm = 1) (hv : v.sqNorm ≤ 1) :
  0 ≤ ObeliskV3M.StokesMatrix.shadowH (ObeliskV3M.StokesMatrix.blochNorm v) ∧
    ObeliskV3M.StokesMatrix.shadowH (ObeliskV3M.StokesMatrix.blochNorm v) ≤ ObeliskV3M.StokesMatrix.shadowH (n.dot v) ∧
      ObeliskV3M.StokesMatrix.shadowH (n.dot v) ≤ 1
-/
#guard_msgs in
#check ObeliskV3M.StokesMatrix.shadow_entropy

/--
info: 'ObeliskV3M.StokesMatrix.shadow_gap_zero_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3M.StokesMatrix.shadow_gap_zero_iff

/--
info: ObeliskV3M.StokesMatrix.shadow_gap_zero_iff {n v : ObeliskV3.Bloch ℝ} (hn : n.sqNorm = 1) (hv : v.sqNorm ≤ 1) :
  ObeliskV3M.StokesMatrix.shadowH (n.dot v) - ObeliskV3M.StokesMatrix.shadowH (ObeliskV3M.StokesMatrix.blochNorm v) =
      0 ↔
    v = ObeliskV3.Bloch.scale (n.dot v) n
-/
#guard_msgs in
#check ObeliskV3M.StokesMatrix.shadow_gap_zero_iff

/--
info: 'ObeliskV3M.StokesMatrix.shadow_gap_one_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3M.StokesMatrix.shadow_gap_one_iff

/--
info: ObeliskV3M.StokesMatrix.shadow_gap_one_iff {n v : ObeliskV3.Bloch ℝ} (hn : n.sqNorm = 1) (hv : v.sqNorm ≤ 1) :
  ObeliskV3M.StokesMatrix.shadowH (n.dot v) - ObeliskV3M.StokesMatrix.shadowH (ObeliskV3M.StokesMatrix.blochNorm v) =
      1 ↔
    v.sqNorm = 1 ∧ n.dot v = 0
-/
#guard_msgs in
#check ObeliskV3M.StokesMatrix.shadow_gap_one_iff

/-! ## `ObeliskV6/Analysis/V3/TheoremR1AndAdjoint.lean` -/

/--
info: 'ObeliskV3M.TheoremR1AndAdjoint.involution_min_hidden_dim_lower' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3M.TheoremR1AndAdjoint.involution_min_hidden_dim_lower

/--
info: ObeliskV3M.TheoremR1AndAdjoint.involution_min_hidden_dim_lower.{u_1, u_2, u_3} {k : Type u_1} {E : Type u_2}
  {H : Type u_3} [Field k] [AddCommGroup E] [Module k E] [Module.Finite k E] [AddCommGroup H] [Module k H]
  [Module.Finite k H] (R : Module.End k (E × H)) (hR : R * R = 1) :
  let Q := LinearMap.fst k E H ∘ₗ R ∘ₗ LinearMap.inl k E H;
  Module.finrank k ↥(1 - Q ^ 2).range ≤ Module.finrank k H
-/
#guard_msgs in
#check ObeliskV3M.TheoremR1AndAdjoint.involution_min_hidden_dim_lower

/--
info: 'ObeliskV3M.TheoremR1AndAdjoint.involution_min_hidden_dim_attainment' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3M.TheoremR1AndAdjoint.involution_min_hidden_dim_attainment

/--
info: ObeliskV3M.TheoremR1AndAdjoint.involution_min_hidden_dim_attainment.{u_1, u_2} {k : Type u_1} {E : Type u_2} [Field k]
  [AddCommGroup E] [Module k E] (Q : Module.End k E) :
  ∃ (R : Module.End k (E × ↥(1 - Q ^ 2).range)),
    R * R = 1 ∧ LinearMap.fst k E ↥(1 - Q ^ 2).range ∘ₗ R ∘ₗ LinearMap.inl k E ↥(1 - Q ^ 2).range = Q
-/
#guard_msgs in
#check ObeliskV3M.TheoremR1AndAdjoint.involution_min_hidden_dim_attainment

/--
info: 'ObeliskV3M.TheoremR1AndAdjoint.trace_mul_hermitian_star' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3M.TheoremR1AndAdjoint.trace_mul_hermitian_star

/--
info: ObeliskV3M.TheoremR1AndAdjoint.trace_mul_hermitian_star.{u_1} {n : Type u_1} [Fintype n] [DecidableEq n]
  (M H : Matrix n n ℂ) (hM : M.conjTranspose = M) (hH : H.conjTranspose = H) : star (M * H).trace = (M * H).trace
-/
#guard_msgs in
#check ObeliskV3M.TheoremR1AndAdjoint.trace_mul_hermitian_star

/--
info: 'ObeliskV3M.TheoremR1AndAdjoint.acquisition_derivative_adjoint_identity' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3M.TheoremR1AndAdjoint.acquisition_derivative_adjoint_identity

/--
info: ObeliskV3M.TheoremR1AndAdjoint.acquisition_derivative_adjoint_identity.{u_1} {n : Type u_1} [Fintype n] [DecidableEq n]
  (K H T C C' Y : Matrix n n ℂ) (s : ℂ) (hK : K.conjTranspose = K) (hH : H.conjTranspose = H) (hC : C.conjTranspose = C)
  (hY : Y.conjTranspose = Y) (hStat : (K + Complex.I • H) * C + C * (K + Complex.I • H).conjTranspose = s • 1)
  (hAdj : (K + Complex.I • H).conjTranspose * Y + Y * (K + Complex.I • H) = T)
  (hDiff : (K + Complex.I • H) * C' + C' * (K + Complex.I • H).conjTranspose = T * C + C * T) :
  (T * C').trace = s * (Y * Y).trace + 2 * (Y * K * Y * C).trace
-/
#guard_msgs in
#check ObeliskV3M.TheoremR1AndAdjoint.acquisition_derivative_adjoint_identity

/--
info: 'ObeliskV3M.TheoremR1AndAdjoint.trace_hermitian_sq_re' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3M.TheoremR1AndAdjoint.trace_hermitian_sq_re

/--
info: ObeliskV3M.TheoremR1AndAdjoint.trace_hermitian_sq_re.{u_1} {n : Type u_1} [Fintype n] [DecidableEq n] (Y : Matrix n n ℂ)
  (hY : Y.conjTranspose = Y) : (Y * Y).trace.re = ∑ i : n, ∑ j : n, ((Y i j).re ^ 2 + (Y i j).im ^ 2)
-/
#guard_msgs in
#check ObeliskV3M.TheoremR1AndAdjoint.trace_hermitian_sq_re

/--
info: 'ObeliskV3M.TheoremR1AndAdjoint.trace_hermitian_sq_re_pos' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3M.TheoremR1AndAdjoint.trace_hermitian_sq_re_pos

/--
info: ObeliskV3M.TheoremR1AndAdjoint.trace_hermitian_sq_re_pos.{u_1} {n : Type u_1} [Fintype n] [DecidableEq n]
  (Y : Matrix n n ℂ) (hY : Y.conjTranspose = Y) (hYne : Y ≠ 0) : 0 < (Y * Y).trace.re
-/
#guard_msgs in
#check ObeliskV3M.TheoremR1AndAdjoint.trace_hermitian_sq_re_pos

/--
info: 'ObeliskV3M.TheoremR1AndAdjoint.trace_mul_conjTranspose_re_nonneg' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3M.TheoremR1AndAdjoint.trace_mul_conjTranspose_re_nonneg

/--
info: ObeliskV3M.TheoremR1AndAdjoint.trace_mul_conjTranspose_re_nonneg.{u_1} {n : Type u_1} [Fintype n] [DecidableEq n]
  (M : Matrix n n ℂ) : 0 ≤ (M * M.conjTranspose).trace.re
-/
#guard_msgs in
#check ObeliskV3M.TheoremR1AndAdjoint.trace_mul_conjTranspose_re_nonneg

/--
info: 'ObeliskV3M.TheoremR1AndAdjoint.acquisition_derivative_pos' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3M.TheoremR1AndAdjoint.acquisition_derivative_pos

/--
info: ObeliskV3M.TheoremR1AndAdjoint.acquisition_derivative_pos.{u_1} {n : Type u_1} [Fintype n] [DecidableEq n]
  (B₁ B₂ H T C' Y : Matrix n n ℂ) (r : ℝ) (hr : 0 < r) (hH : H.conjTranspose = H) (hY : Y.conjTranspose = Y)
  (hTne : T ≠ 0)
  (hStat :
    (B₁ * B₁.conjTranspose + Complex.I • H) * (B₂ * B₂.conjTranspose) +
        B₂ * B₂.conjTranspose * (B₁ * B₁.conjTranspose + Complex.I • H).conjTranspose =
      (↑r : ℂ) • 1)
  (hAdj : (B₁ * B₁.conjTranspose + Complex.I • H).conjTranspose * Y + Y * (B₁ * B₁.conjTranspose + Complex.I • H) = T)
  (hDiff :
    (B₁ * B₁.conjTranspose + Complex.I • H) * C' + C' * (B₁ * B₁.conjTranspose + Complex.I • H).conjTranspose =
      T * (B₂ * B₂.conjTranspose) + B₂ * B₂.conjTranspose * T) :
  0 < (T * C').trace.re
-/
#guard_msgs in
#check ObeliskV3M.TheoremR1AndAdjoint.acquisition_derivative_pos

/--
info: def ObeliskV3M.TheoremR1AndAdjoint.anchoredGaugeP2 : ℝ → ℝ :=
fun (g : ℝ) => (15 - 10 * g ^ 2 + 3 * g ^ 4) / 8
-/
#guard_msgs in
#print ObeliskV3M.TheoremR1AndAdjoint.anchoredGaugeP2

/--
info: 'ObeliskV3M.TheoremR1AndAdjoint.anchored_gauge_poly_id' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3M.TheoremR1AndAdjoint.anchored_gauge_poly_id

/--
info: ObeliskV3M.TheoremR1AndAdjoint.anchored_gauge_poly_id (g : ℝ) :
  1 - g * ObeliskV3M.TheoremR1AndAdjoint.anchoredGaugeP2 g = (1 - g) ^ 3 * (3 * g ^ 2 + 9 * g + 8) / 8
-/
#guard_msgs in
#check ObeliskV3M.TheoremR1AndAdjoint.anchored_gauge_poly_id

/--
info: 'ObeliskV3M.TheoremR1AndAdjoint.anchored_gauge_poly_bounds' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3M.TheoremR1AndAdjoint.anchored_gauge_poly_bounds

/--
info: ObeliskV3M.TheoremR1AndAdjoint.anchored_gauge_poly_bounds (g : ℝ) (hg0 : 0 ≤ g) (hg1 : g ≤ 1) :
  0 ≤ 1 - g * ObeliskV3M.TheoremR1AndAdjoint.anchoredGaugeP2 g ∧
    1 - g * ObeliskV3M.TheoremR1AndAdjoint.anchoredGaugeP2 g ≤ (1 - g ^ 2) ^ 3
-/
#guard_msgs in
#check ObeliskV3M.TheoremR1AndAdjoint.anchored_gauge_poly_bounds

/--
info: 'ObeliskV3M.TheoremR1AndAdjoint.anchored_gauge_thresholds' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3M.TheoremR1AndAdjoint.anchored_gauge_thresholds

/--
info: ObeliskV3M.TheoremR1AndAdjoint.anchored_gauge_thresholds :
  1 / 20 - (21 / 100 - 8 * (37 / 200) / 9) = 1 / 225 ∧ 1 / 20 - (21 / 100 - 8 * (73 / 400) / 9) = 1 / 450
-/
#guard_msgs in
#check ObeliskV3M.TheoremR1AndAdjoint.anchored_gauge_thresholds

/--
info: 'ObeliskV3M.TheoremR1AndAdjoint.middle_factor_lyap_S_sq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3M.TheoremR1AndAdjoint.middle_factor_lyap_S_sq

/--
info: ObeliskV3M.TheoremR1AndAdjoint.middle_factor_lyap_S_sq.{u_1} {n : Type u_1} [Fintype n] [DecidableEq n]
  (K H T S : Matrix n n ℂ) (hK : K.conjTranspose = K) (hH : H.conjTranspose = H)
  (hS : (K + Complex.I • H) * S + S * (K + Complex.I • H).conjTranspose = T) :
  (K + Complex.I • H) * (S * S) + S * S * (K + Complex.I • H).conjTranspose = T * S + S * T - 2 • (S * K * S)
-/
#guard_msgs in
#check ObeliskV3M.TheoremR1AndAdjoint.middle_factor_lyap_S_sq

/--
info: 'ObeliskV3M.TheoremR1AndAdjoint.middle_factor_lyap_diff_S' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3M.TheoremR1AndAdjoint.middle_factor_lyap_diff_S

/--
info: ObeliskV3M.TheoremR1AndAdjoint.middle_factor_lyap_diff_S.{u_1} {n : Type u_1} [Fintype n] [DecidableEq n]
  (K H T S S' : Matrix n n ℂ) (hK : K.conjTranspose = K) (hH : H.conjTranspose = H)
  (hS : (K + Complex.I • H) * S + S * (K + Complex.I • H).conjTranspose = T)
  (hS' : (K + Complex.I • H) * S' + S' * (K + Complex.I • H).conjTranspose = T * S + S * T) :
  (K + Complex.I • H) * (S' - S * S) + (S' - S * S) * (K + Complex.I • H).conjTranspose = 2 • (S * K * S)
-/
#guard_msgs in
#check ObeliskV3M.TheoremR1AndAdjoint.middle_factor_lyap_diff_S

/--
info: 'ObeliskV3M.TheoremR1AndAdjoint.middle_factor_CDC_identity' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3M.TheoremR1AndAdjoint.middle_factor_CDC_identity

/--
info: ObeliskV3M.TheoremR1AndAdjoint.middle_factor_CDC_identity.{u_1} {R : Type u_1} [Ring R] [Algebra ℂ R] (S P : R)
  (g : ℂ) :
  have C := 1 + (2 * g) • S;
  have C' := 2 • S + (2 * g) • (S * S + 2 • P);
  C - C * C + g • C' = (4 * g ^ 2) • (P - (1 / 2) • (S * S))
-/
#guard_msgs in
#check ObeliskV3M.TheoremR1AndAdjoint.middle_factor_CDC_identity

/--
info: 'ObeliskV3M.TheoremR1AndAdjoint.middle_factor_c_le_quarter_g' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3M.TheoremR1AndAdjoint.middle_factor_c_le_quarter_g

/--
info: ObeliskV3M.TheoremR1AndAdjoint.middle_factor_c_le_quarter_g (g : ℝ) (hg0 : 0 ≤ g) (hg45 : g ≤ 4 / 5) :
  (1 - √(1 - g ^ 2)) / 2 ≤ g / 4
-/
#guard_msgs in
#check ObeliskV3M.TheoremR1AndAdjoint.middle_factor_c_le_quarter_g

/--
info: 'ObeliskV3M.TheoremR1AndAdjoint.middle_factor_c_le_quarter' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3M.TheoremR1AndAdjoint.middle_factor_c_le_quarter

/--
info: ObeliskV3M.TheoremR1AndAdjoint.middle_factor_c_le_quarter (g : ℝ) (hg : g ^ 2 ≤ 3 / 4) : (1 - √(1 - g ^ 2)) / 2 ≤ 1 / 4
-/
#guard_msgs in
#check ObeliskV3M.TheoremR1AndAdjoint.middle_factor_c_le_quarter

/--
info: 'ObeliskV3M.TheoremR1AndAdjoint.middle_factor_c_lt_half_sq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3M.TheoremR1AndAdjoint.middle_factor_c_lt_half_sq

/--
info: ObeliskV3M.TheoremR1AndAdjoint.middle_factor_c_lt_half_sq (g : ℝ) (hg0 : 0 < g) (hg1 : g < 1) :
  (1 - √(1 - g ^ 2)) / 2 < g ^ 2 / 2
-/
#guard_msgs in
#check ObeliskV3M.TheoremR1AndAdjoint.middle_factor_c_lt_half_sq

/--
info: 'ObeliskV3M.TheoremR1AndAdjoint.middle_factor_energy_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3M.TheoremR1AndAdjoint.middle_factor_energy_nonneg

/--
info: ObeliskV3M.TheoremR1AndAdjoint.middle_factor_energy_nonneg.{u_1} {E : Type u_1} [NormedAddCommGroup E]
  [InnerProductSpace ℝ E] (v w : E) (hv : ‖v‖ = 1) (g π : ℝ) (hg : g ^ 2 ≤ 1) (hπ : π ≤ 1) :
  have c := (1 - √(1 - g ^ 2)) / 2;
  0 ≤ ‖w‖ ^ 2 - (1 - c) * (2 * inner ℝ v w - 1) - g ^ 2 / 4 * π
-/
#guard_msgs in
#check ObeliskV3M.TheoremR1AndAdjoint.middle_factor_energy_nonneg

/--
info: 'ObeliskV3M.TheoremR1AndAdjoint.middle_factor_rayleigh_identity' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3M.TheoremR1AndAdjoint.middle_factor_rayleigh_identity

/--
info: ObeliskV3M.TheoremR1AndAdjoint.middle_factor_rayleigh_identity.{u_1} {E : Type u_1} [NormedAddCommGroup E]
  [InnerProductSpace ℝ E] (v rv : E) (hv : ‖v‖ = 1) (lam g π : ℝ)
  (heig : ‖v + rv‖ ^ 2 = (1 + lam) * (2 * inner ℝ v (v + rv) - 1) + g ^ 2 / 4 * π) :
  have delta := 1 + 2 * inner ℝ v rv;
  delta = 2 * inner ℝ v (v + rv) - 1 ∧ lam * delta = ‖rv‖ ^ 2 - g ^ 2 / 4 * π
-/
#guard_msgs in
#check ObeliskV3M.TheoremR1AndAdjoint.middle_factor_rayleigh_identity

/-! ## `ObeliskV6/Analysis/V3/TotalsAndPairings.lean` -/

/--
info: def ObeliskV3M.TotalsAndPairings.rowTot.{u_1, u_2} : {ι : Type u_1} →
  {κ : Type u_2} → [Fintype κ] → (ι → κ → ℝ) → ι → ℝ :=
fun {ι : Type u_1} {κ : Type u_2} [Fintype κ] (T : ι → κ → ℝ) (i : ι) => ∑ j : κ, T i j
-/
#guard_msgs in
#print ObeliskV3M.TotalsAndPairings.rowTot

/--
info: def ObeliskV3M.TotalsAndPairings.colTot.{u_1, u_2} : {ι : Type u_1} →
  {κ : Type u_2} → [Fintype ι] → (ι → κ → ℝ) → κ → ℝ :=
fun {ι : Type u_1} {κ : Type u_2} [Fintype ι] (T : ι → κ → ℝ) (j : κ) => ∑ i : ι, T i j
-/
#guard_msgs in
#print ObeliskV3M.TotalsAndPairings.colTot

/--
info: def ObeliskV3M.TotalsAndPairings.mass.{u_1, u_2} : {ι : Type u_1} →
  {κ : Type u_2} → [Fintype ι] → [Fintype κ] → (ι → κ → ℝ) → ℝ :=
fun {ι : Type u_1} {κ : Type u_2} [Fintype ι] [Fintype κ] (T : ι → κ → ℝ) => ∑ i : ι, ∑ j : κ, T i j
-/
#guard_msgs in
#print ObeliskV3M.TotalsAndPairings.mass

/--
info: def ObeliskV3M.TotalsAndPairings.ZeroTotals.{u_1, u_2} : {ι : Type u_1} →
  {κ : Type u_2} → [Fintype ι] → [Fintype κ] → (ι → κ → ℝ) → Prop :=
fun {ι : Type u_1} {κ : Type u_2} [Fintype ι] [Fintype κ] (T : ι → κ → ℝ) =>
  (∀ (i : ι), ObeliskV3M.TotalsAndPairings.rowTot T i = 0) ∧ ∀ (j : κ), ObeliskV3M.TotalsAndPairings.colTot T j = 0
-/
#guard_msgs in
#print ObeliskV3M.TotalsAndPairings.ZeroTotals

/--
info: 'ObeliskV3M.TotalsAndPairings.sum_rowTot' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3M.TotalsAndPairings.sum_rowTot

/--
info: ObeliskV3M.TotalsAndPairings.sum_rowTot.{u_1, u_2} {ι : Type u_1} {κ : Type u_2} [Fintype ι] [Fintype κ]
  (T : ι → κ → ℝ) : ∑ i : ι, ObeliskV3M.TotalsAndPairings.rowTot T i = ObeliskV3M.TotalsAndPairings.mass T
-/
#guard_msgs in
#check ObeliskV3M.TotalsAndPairings.sum_rowTot

/--
info: 'ObeliskV3M.TotalsAndPairings.sum_colTot' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3M.TotalsAndPairings.sum_colTot

/--
info: ObeliskV3M.TotalsAndPairings.sum_colTot.{u_1, u_2} {ι : Type u_1} {κ : Type u_2} [Fintype ι] [Fintype κ]
  (T : ι → κ → ℝ) : ∑ j : κ, ObeliskV3M.TotalsAndPairings.colTot T j = ObeliskV3M.TotalsAndPairings.mass T
-/
#guard_msgs in
#check ObeliskV3M.TotalsAndPairings.sum_colTot

/--
info: def ObeliskV3M.TotalsAndPairings.totals.{u_1, u_2} : {ι : Type u_1} →
  {κ : Type u_2} → [Fintype ι] → [Fintype κ] → (ι → κ → ℝ) →ₗ[ℝ] (ι → ℝ) × (κ → ℝ) :=
fun {ι : Type u_1} {κ : Type u_2} [Fintype ι] [Fintype κ] =>
  { toFun := fun (T : ι → κ → ℝ) => (ObeliskV3M.TotalsAndPairings.rowTot T, ObeliskV3M.TotalsAndPairings.colTot T),
    map_add' := ⋯, map_smul' := ⋯ }
-/
#guard_msgs in
#print ObeliskV3M.TotalsAndPairings.totals

/--
info: 'ObeliskV3M.TotalsAndPairings.totals_apply' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3M.TotalsAndPairings.totals_apply

/--
info: ObeliskV3M.TotalsAndPairings.totals_apply.{u_1, u_2} {ι : Type u_1} {κ : Type u_2} [Fintype ι] [Fintype κ]
  (T : ι → κ → ℝ) :
  (ObeliskV3M.TotalsAndPairings.totals : (ι → κ → ℝ) → (ι → ℝ) × (κ → ℝ)) T =
    (ObeliskV3M.TotalsAndPairings.rowTot T, ObeliskV3M.TotalsAndPairings.colTot T)
-/
#guard_msgs in
#check ObeliskV3M.TotalsAndPairings.totals_apply

/--
info: 'ObeliskV3M.TotalsAndPairings.mem_ker_totals' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3M.TotalsAndPairings.mem_ker_totals

/--
info: ObeliskV3M.TotalsAndPairings.mem_ker_totals.{u_1, u_2} {ι : Type u_1} {κ : Type u_2} [Fintype ι] [Fintype κ]
  (T : ι → κ → ℝ) : T ∈ ObeliskV3M.TotalsAndPairings.totals.ker ↔ ObeliskV3M.TotalsAndPairings.ZeroTotals T
-/
#guard_msgs in
#check ObeliskV3M.TotalsAndPairings.mem_ker_totals

/--
info: def ObeliskV3M.TotalsAndPairings.square.{u_1, u_2} : {ι : Type u_1} →
  {κ : Type u_2} → [DecidableEq ι] → [DecidableEq κ] → ι → ι → κ → κ → ι → κ → ℝ :=
fun {ι : Type u_1} {κ : Type u_2} [DecidableEq ι] [DecidableEq κ] (i i' : ι) (j j' : κ) (x : ι) (y : κ) =>
  ((if x = i then 1 else 0) - if x = i' then 1 else 0) * ((if y = j then 1 else 0) - if y = j' then 1 else 0)
-/
#guard_msgs in
#print ObeliskV3M.TotalsAndPairings.square

/--
info: 'ObeliskV3M.TotalsAndPairings.square_corners' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3M.TotalsAndPairings.square_corners

/--
info: ObeliskV3M.TotalsAndPairings.square_corners.{u_1, u_2} {ι : Type u_1} {κ : Type u_2} [DecidableEq ι] [DecidableEq κ]
  {i i' : ι} {j j' : κ} (hi : i ≠ i') (hj : j ≠ j') :
  ObeliskV3M.TotalsAndPairings.square i i' j j' i j = 1 ∧
    ObeliskV3M.TotalsAndPairings.square i i' j j' i j' = -1 ∧
      ObeliskV3M.TotalsAndPairings.square i i' j j' i' j = -1 ∧ ObeliskV3M.TotalsAndPairings.square i i' j j' i' j' = 1
-/
#guard_msgs in
#check ObeliskV3M.TotalsAndPairings.square_corners

/--
info: 'ObeliskV3M.TotalsAndPairings.square_eq_zero_of_row' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3M.TotalsAndPairings.square_eq_zero_of_row

/--
info: ObeliskV3M.TotalsAndPairings.square_eq_zero_of_row.{u_1, u_2} {ι : Type u_1} {κ : Type u_2} [DecidableEq ι]
  [DecidableEq κ] {i i' x : ι} (j j' : κ) (hx : x ≠ i) (hx' : x ≠ i') (y : κ) :
  ObeliskV3M.TotalsAndPairings.square i i' j j' x y = 0
-/
#guard_msgs in
#check ObeliskV3M.TotalsAndPairings.square_eq_zero_of_row

/--
info: 'ObeliskV3M.TotalsAndPairings.square_eq_zero_of_col' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3M.TotalsAndPairings.square_eq_zero_of_col

/--
info: ObeliskV3M.TotalsAndPairings.square_eq_zero_of_col.{u_1, u_2} {ι : Type u_1} {κ : Type u_2} [DecidableEq ι]
  [DecidableEq κ] (i i' : ι) {j j' y : κ} (hy : y ≠ j) (hy' : y ≠ j') (x : ι) :
  ObeliskV3M.TotalsAndPairings.square i i' j j' x y = 0
-/
#guard_msgs in
#check ObeliskV3M.TotalsAndPairings.square_eq_zero_of_col

/--
info: 'ObeliskV3M.TotalsAndPairings.square_zeroTotals' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3M.TotalsAndPairings.square_zeroTotals

/--
info: ObeliskV3M.TotalsAndPairings.square_zeroTotals.{u_1, u_2} {ι : Type u_1} {κ : Type u_2} [Fintype ι] [Fintype κ]
  [DecidableEq ι] [DecidableEq κ] (i i' : ι) (j j' : κ) :
  ObeliskV3M.TotalsAndPairings.ZeroTotals (ObeliskV3M.TotalsAndPairings.square i i' j j')
-/
#guard_msgs in
#check ObeliskV3M.TotalsAndPairings.square_zeroTotals

/--
info: 'ObeliskV3M.TotalsAndPairings.sum_smul_square' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3M.TotalsAndPairings.sum_smul_square

/--
info: ObeliskV3M.TotalsAndPairings.sum_smul_square.{u_1, u_2} {ι : Type u_1} {κ : Type u_2} [Fintype ι] [Fintype κ]
  [DecidableEq ι] [DecidableEq κ] (T : ι → κ → ℝ) (i₀ : ι) (j₀ : κ) :
  ∑ i : ι, ∑ j : κ, T i j • ObeliskV3M.TotalsAndPairings.square i i₀ j j₀ = fun (x : ι) (y : κ) =>
    ((T x y - if y = j₀ then ObeliskV3M.TotalsAndPairings.rowTot T x else 0) -
        if x = i₀ then ObeliskV3M.TotalsAndPairings.colTot T y else 0) +
      if x = i₀ ∧ y = j₀ then ObeliskV3M.TotalsAndPairings.mass T else 0
-/
#guard_msgs in
#check ObeliskV3M.TotalsAndPairings.sum_smul_square

/--
info: 'ObeliskV3M.TotalsAndPairings.eq_sum_squares' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3M.TotalsAndPairings.eq_sum_squares

/--
info: ObeliskV3M.TotalsAndPairings.eq_sum_squares.{u_1, u_2} {ι : Type u_1} {κ : Type u_2} [Fintype ι] [Fintype κ]
  [DecidableEq ι] [DecidableEq κ] {T : ι → κ → ℝ} (hT : ObeliskV3M.TotalsAndPairings.ZeroTotals T) (i₀ : ι) (j₀ : κ) :
  T = ∑ i : ι, ∑ j : κ, T i j • ObeliskV3M.TotalsAndPairings.square i i₀ j j₀
-/
#guard_msgs in
#check ObeliskV3M.TotalsAndPairings.eq_sum_squares

/--
info: def ObeliskV3M.TotalsAndPairings.squares.{u_1, u_2} : {ι : Type u_1} →
  {κ : Type u_2} → [DecidableEq ι] → [DecidableEq κ] → Set (ι → κ → ℝ) :=
fun {ι : Type u_1} {κ : Type u_2} [DecidableEq ι] [DecidableEq κ] =>
  {S : ι → κ → ℝ | ∃ (i : ι) (i' : ι) (j : κ) (j' : κ), S = ObeliskV3M.TotalsAndPairings.square i i' j j'}
-/
#guard_msgs in
#print ObeliskV3M.TotalsAndPairings.squares

/--
info: 'ObeliskV3M.TotalsAndPairings.ker_totals_eq_span_squares' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3M.TotalsAndPairings.ker_totals_eq_span_squares

/--
info: ObeliskV3M.TotalsAndPairings.ker_totals_eq_span_squares.{u_1, u_2} {ι : Type u_1} {κ : Type u_2} [Fintype ι] [Fintype κ]
  [DecidableEq ι] [DecidableEq κ] :
  ObeliskV3M.TotalsAndPairings.totals.ker = Submodule.span ℝ ObeliskV3M.TotalsAndPairings.squares
-/
#guard_msgs in
#check ObeliskV3M.TotalsAndPairings.ker_totals_eq_span_squares

/--
info: def ObeliskV3M.TotalsAndPairings.cornerSquare.{u_1, u_2} : {ι : Type u_1} →
  {κ : Type u_2} →
    [DecidableEq ι] → [DecidableEq κ] → (i₀ : ι) → (j₀ : κ) → { i : ι // i ≠ i₀ } × { j : κ // j ≠ j₀ } → ι → κ → ℝ :=
fun {ι : Type u_1} {κ : Type u_2} [DecidableEq ι] [DecidableEq κ] (i₀ : ι) (j₀ : κ)
    (q : { i : ι // i ≠ i₀ } × { j : κ // j ≠ j₀ }) =>
  ObeliskV3M.TotalsAndPairings.square (↑q.1 : ι) i₀ (↑q.2 : κ) j₀
-/
#guard_msgs in
#print ObeliskV3M.TotalsAndPairings.cornerSquare

/--
info: 'ObeliskV3M.TotalsAndPairings.cornerSquare_apply_off' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3M.TotalsAndPairings.cornerSquare_apply_off

/--
info: ObeliskV3M.TotalsAndPairings.cornerSquare_apply_off.{u_1, u_2} {ι : Type u_1} {κ : Type u_2} [DecidableEq ι]
  [DecidableEq κ] (i₀ : ι) (j₀ : κ) (q : { i : ι // i ≠ i₀ } × { j : κ // j ≠ j₀ }) (x : ι) (y : κ) (hx : x ≠ i₀)
  (hy : y ≠ j₀) :
  ObeliskV3M.TotalsAndPairings.cornerSquare i₀ j₀ q x y = if x = (↑q.1 : ι) ∧ y = (↑q.2 : κ) then 1 else 0
-/
#guard_msgs in
#check ObeliskV3M.TotalsAndPairings.cornerSquare_apply_off

/--
info: 'ObeliskV3M.TotalsAndPairings.cornerSquare_linearIndependent' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3M.TotalsAndPairings.cornerSquare_linearIndependent

/--
info: ObeliskV3M.TotalsAndPairings.cornerSquare_linearIndependent.{u_1, u_2} {ι : Type u_1} {κ : Type u_2} [Fintype ι]
  [Fintype κ] [DecidableEq ι] [DecidableEq κ] (i₀ : ι) (j₀ : κ) :
  LinearIndependent ℝ (ObeliskV3M.TotalsAndPairings.cornerSquare i₀ j₀)
-/
#guard_msgs in
#check ObeliskV3M.TotalsAndPairings.cornerSquare_linearIndependent

/--
info: 'ObeliskV3M.TotalsAndPairings.ker_totals_eq_span_cornerSquare' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3M.TotalsAndPairings.ker_totals_eq_span_cornerSquare

/--
info: ObeliskV3M.TotalsAndPairings.ker_totals_eq_span_cornerSquare.{u_1, u_2} {ι : Type u_1} {κ : Type u_2} [Fintype ι]
  [Fintype κ] [DecidableEq ι] [DecidableEq κ] (i₀ : ι) (j₀ : κ) :
  ObeliskV3M.TotalsAndPairings.totals.ker =
    Submodule.span ℝ (Set.range (ObeliskV3M.TotalsAndPairings.cornerSquare i₀ j₀))
-/
#guard_msgs in
#check ObeliskV3M.TotalsAndPairings.ker_totals_eq_span_cornerSquare

/--
info: 'ObeliskV3M.TotalsAndPairings.finrank_ker_totals' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3M.TotalsAndPairings.finrank_ker_totals

/--
info: ObeliskV3M.TotalsAndPairings.finrank_ker_totals.{u_1, u_2} {ι : Type u_1} {κ : Type u_2} [Fintype ι] [Fintype κ]
  [DecidableEq ι] [DecidableEq κ] [Nonempty ι] [Nonempty κ] :
  Module.finrank ℝ ↥ObeliskV3M.TotalsAndPairings.totals.ker = (Fintype.card ι - 1) * (Fintype.card κ - 1)
-/
#guard_msgs in
#check ObeliskV3M.TotalsAndPairings.finrank_ker_totals

/--
info: 'ObeliskV3M.TotalsAndPairings.finrank_range_totals' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3M.TotalsAndPairings.finrank_range_totals

/--
info: ObeliskV3M.TotalsAndPairings.finrank_range_totals.{u_1, u_2} {ι : Type u_1} {κ : Type u_2} [Fintype ι] [Fintype κ]
  [DecidableEq ι] [DecidableEq κ] [Nonempty ι] [Nonempty κ] :
  Module.finrank ℝ ↥ObeliskV3M.TotalsAndPairings.totals.range = Fintype.card ι + Fintype.card κ - 1
-/
#guard_msgs in
#check ObeliskV3M.TotalsAndPairings.finrank_range_totals

/--
info: def ObeliskV3M.TotalsAndPairings.fillTable.{u_1, u_2} : {ι : Type u_1} →
  {κ : Type u_2} → [Fintype ι] → [DecidableEq ι] → [DecidableEq κ] → ι → κ → (ι → ℝ) → (κ → ℝ) → ι → κ → ℝ :=
fun {ι : Type u_1} {κ : Type u_2} [Fintype ι] [DecidableEq ι] [DecidableEq κ] (i₀ : ι) (j₀ : κ) (r : ι → ℝ) (c : κ → ℝ)
    (x : ι) (y : κ) =>
  (if y = j₀ then r x else 0) + if x = i₀ then c y - if y = j₀ then ∑ i : ι, r i else 0 else 0
-/
#guard_msgs in
#print ObeliskV3M.TotalsAndPairings.fillTable

/--
info: 'ObeliskV3M.TotalsAndPairings.totals_fillTable' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3M.TotalsAndPairings.totals_fillTable

/--
info: ObeliskV3M.TotalsAndPairings.totals_fillTable.{u_1, u_2} {ι : Type u_1} {κ : Type u_2} [Fintype ι] [Fintype κ]
  [DecidableEq ι] [DecidableEq κ] (i₀ : ι) (j₀ : κ) {r : ι → ℝ} {c : κ → ℝ} (h : ∑ i : ι, r i = ∑ j : κ, c j) :
  (ObeliskV3M.TotalsAndPairings.totals : (ι → κ → ℝ) → (ι → ℝ) × (κ → ℝ))
      (ObeliskV3M.TotalsAndPairings.fillTable i₀ j₀ r c) =
    (r, c)
-/
#guard_msgs in
#check ObeliskV3M.TotalsAndPairings.totals_fillTable

/--
info: 'ObeliskV3M.TotalsAndPairings.range_totals' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3M.TotalsAndPairings.range_totals

/--
info: ObeliskV3M.TotalsAndPairings.range_totals.{u_1, u_2} {ι : Type u_1} {κ : Type u_2} [Fintype ι] [Fintype κ]
  [DecidableEq ι] [DecidableEq κ] [Nonempty ι] [Nonempty κ] (r : ι → ℝ) (c : κ → ℝ) :
  (r, c) ∈ ObeliskV3M.TotalsAndPairings.totals.range ↔ ∑ i : ι, r i = ∑ j : κ, c j
-/
#guard_msgs in
#check ObeliskV3M.TotalsAndPairings.range_totals

/--
info: 'ObeliskV3M.TotalsAndPairings.totals_injective_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3M.TotalsAndPairings.totals_injective_iff

/--
info: ObeliskV3M.TotalsAndPairings.totals_injective_iff.{u_1, u_2} {ι : Type u_1} {κ : Type u_2} [Fintype ι] [Fintype κ]
  [DecidableEq ι] [DecidableEq κ] :
  Function.Injective (⇑ObeliskV3M.TotalsAndPairings.totals : (ι → κ → ℝ) → (ι → ℝ) × (κ → ℝ)) ↔
    Fintype.card ι ≤ 1 ∨ Fintype.card κ ≤ 1
-/
#guard_msgs in
#check ObeliskV3M.TotalsAndPairings.totals_injective_iff

/--
info: @[reducible] def ObeliskV3M.TotalsAndPairings.TriCell : ℕ → Type :=
fun (n : ℕ) => { q : Fin n × Fin n // q.2 ≤ q.1 }
-/
#guard_msgs in
#print ObeliskV3M.TotalsAndPairings.TriCell

/--
info: def ObeliskV3M.TotalsAndPairings.extend : (n : ℕ) →
  (ObeliskV3M.TotalsAndPairings.TriCell n → ℝ) →ₗ[ℝ] Fin n → Fin n → ℝ :=
fun (n : ℕ) =>
  {
    toFun := fun (T : ObeliskV3M.TotalsAndPairings.TriCell n → ℝ) (i j : Fin n) =>
      if h : j ≤ i then T ⟨(i, j), h⟩ else 0,
    map_add' := ⋯, map_smul' := ⋯ }
-/
#guard_msgs in
#print ObeliskV3M.TotalsAndPairings.extend

/--
info: def ObeliskV3M.TotalsAndPairings.triTotals : (n : ℕ) →
  (ObeliskV3M.TotalsAndPairings.TriCell n → ℝ) →ₗ[ℝ] (Fin n → ℝ) × (Fin n → ℝ) :=
fun (n : ℕ) => ObeliskV3M.TotalsAndPairings.totals ∘ₗ ObeliskV3M.TotalsAndPairings.extend n
-/
#guard_msgs in
#print ObeliskV3M.TotalsAndPairings.triTotals

/--
info: 'ObeliskV3M.TotalsAndPairings.triTotals_fst' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3M.TotalsAndPairings.triTotals_fst

/--
info: ObeliskV3M.TotalsAndPairings.triTotals_fst (n : ℕ) (T : ObeliskV3M.TotalsAndPairings.TriCell n → ℝ) (i : Fin n) :
  ((ObeliskV3M.TotalsAndPairings.triTotals n : (ObeliskV3M.TotalsAndPairings.TriCell n → ℝ) → (Fin n → ℝ) × (Fin n → ℝ))
          T).1
      i =
    ∑ j : Fin n, if h : j ≤ i then T ⟨(i, j), h⟩ else 0
-/
#guard_msgs in
#check ObeliskV3M.TotalsAndPairings.triTotals_fst

/--
info: 'ObeliskV3M.TotalsAndPairings.triTotals_snd' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3M.TotalsAndPairings.triTotals_snd

/--
info: ObeliskV3M.TotalsAndPairings.triTotals_snd (n : ℕ) (T : ObeliskV3M.TotalsAndPairings.TriCell n → ℝ) (j : Fin n) :
  ((ObeliskV3M.TotalsAndPairings.triTotals n : (ObeliskV3M.TotalsAndPairings.TriCell n → ℝ) → (Fin n → ℝ) × (Fin n → ℝ))
          T).2
      j =
    ∑ i : Fin n, if h : j ≤ i then T ⟨(i, j), h⟩ else 0
-/
#guard_msgs in
#check ObeliskV3M.TotalsAndPairings.triTotals_snd

/--
info: def ObeliskV3M.TotalsAndPairings.restrict : (n : ℕ) →
  (Fin n → Fin n → ℝ) → ObeliskV3M.TotalsAndPairings.TriCell n → ℝ :=
fun (n : ℕ) (R : Fin n → Fin n → ℝ) (q : ObeliskV3M.TotalsAndPairings.TriCell n) =>
  R (↑q : Fin n × Fin n).1 (↑q : Fin n × Fin n).2
-/
#guard_msgs in
#print ObeliskV3M.TotalsAndPairings.restrict

/--
info: 'ObeliskV3M.TotalsAndPairings.extend_restrict' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3M.TotalsAndPairings.extend_restrict

/--
info: ObeliskV3M.TotalsAndPairings.extend_restrict (n : ℕ) {R : Fin n → Fin n → ℝ} (hR : ∀ (i j : Fin n), i < j → R i j = 0) :
  (ObeliskV3M.TotalsAndPairings.extend n : (ObeliskV3M.TotalsAndPairings.TriCell n → ℝ) → Fin n → Fin n → ℝ)
      (ObeliskV3M.TotalsAndPairings.restrict n R) =
    R
-/
#guard_msgs in
#check ObeliskV3M.TotalsAndPairings.extend_restrict

/--
info: 'ObeliskV3M.TotalsAndPairings.range_triTotals' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3M.TotalsAndPairings.range_triTotals

/--
info: ObeliskV3M.TotalsAndPairings.range_triTotals (n : ℕ) (hn : 0 < n) (r c : Fin n → ℝ) :
  (r, c) ∈ (ObeliskV3M.TotalsAndPairings.triTotals n).range ↔ ∑ i : Fin n, r i = ∑ j : Fin n, c j
-/
#guard_msgs in
#check ObeliskV3M.TotalsAndPairings.range_triTotals

/--
info: def ObeliskV3M.TotalsAndPairings.sumDiff : (n : ℕ) → (Fin n → ℝ) × (Fin n → ℝ) →ₗ[ℝ] ℝ :=
fun (n : ℕ) =>
  { toFun := fun (p : (Fin n → ℝ) × (Fin n → ℝ)) => ∑ i : Fin n, p.1 i - ∑ j : Fin n, p.2 j, map_add' := ⋯,
    map_smul' := ⋯ }
-/
#guard_msgs in
#print ObeliskV3M.TotalsAndPairings.sumDiff

/--
info: 'ObeliskV3M.TotalsAndPairings.finrank_range_triTotals' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3M.TotalsAndPairings.finrank_range_triTotals

/--
info: ObeliskV3M.TotalsAndPairings.finrank_range_triTotals (n : ℕ) (hn : 0 < n) :
  Module.finrank ℝ ↥(ObeliskV3M.TotalsAndPairings.triTotals n).range = 2 * n - 1
-/
#guard_msgs in
#check ObeliskV3M.TotalsAndPairings.finrank_range_triTotals

/--
info: 'ObeliskV3M.TotalsAndPairings.two_mul_card_triCell' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3M.TotalsAndPairings.two_mul_card_triCell

/--
info: ObeliskV3M.TotalsAndPairings.two_mul_card_triCell (n : ℕ) :
  2 * Fintype.card (ObeliskV3M.TotalsAndPairings.TriCell n) = n * (n + 1)
-/
#guard_msgs in
#check ObeliskV3M.TotalsAndPairings.two_mul_card_triCell

/--
info: 'ObeliskV3M.TotalsAndPairings.two_mul_finrank_ker_triTotals' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3M.TotalsAndPairings.two_mul_finrank_ker_triTotals

/--
info: ObeliskV3M.TotalsAndPairings.two_mul_finrank_ker_triTotals (n : ℕ) (hn : 0 < n) :
  2 * Module.finrank ℝ ↥(ObeliskV3M.TotalsAndPairings.triTotals n).ker = (n - 1) * (n - 2)
-/
#guard_msgs in
#check ObeliskV3M.TotalsAndPairings.two_mul_finrank_ker_triTotals

/--
info: 'ObeliskV3M.TotalsAndPairings.finrank_ker_triTotals' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3M.TotalsAndPairings.finrank_ker_triTotals

/--
info: ObeliskV3M.TotalsAndPairings.finrank_ker_triTotals (n : ℕ) (hn : 0 < n) :
  Module.finrank ℝ ↥(ObeliskV3M.TotalsAndPairings.triTotals n).ker = (n - 1) * (n - 2) / 2
-/
#guard_msgs in
#check ObeliskV3M.TotalsAndPairings.finrank_ker_triTotals

/--
info: def ObeliskV3M.TotalsAndPairings.prod.{u_1, u_2} : {ι : Type u_1} → {κ : Type u_2} → (ι → ℝ) → (κ → ℝ) → ι → κ → ℝ :=
fun {ι : Type u_1} {κ : Type u_2} (a : ι → ℝ) (b : κ → ℝ) (x : ι) (y : κ) => a x * b y
-/
#guard_msgs in
#print ObeliskV3M.TotalsAndPairings.prod

/--
info: def ObeliskV3M.TotalsAndPairings.IsProduct.{u_1, u_2} : {ι : Type u_1} → {κ : Type u_2} → (ι → κ → ℝ) → Prop :=
fun {ι : Type u_1} {κ : Type u_2} (T : ι → κ → ℝ) =>
  ∃ (a : ι → ℝ) (b : κ → ℝ), T = ObeliskV3M.TotalsAndPairings.prod a b
-/
#guard_msgs in
#print ObeliskV3M.TotalsAndPairings.IsProduct

/--
info: def ObeliskV3M.TotalsAndPairings.indep.{u_1, u_2} : {ι : Type u_1} →
  {κ : Type u_2} → [Fintype ι] → [Fintype κ] → (ι → κ → ℝ) → ι → κ → ℝ :=
fun {ι : Type u_1} {κ : Type u_2} [Fintype ι] [Fintype κ] (T : ι → κ → ℝ) (x : ι) (y : κ) =>
  ObeliskV3M.TotalsAndPairings.rowTot T x * ObeliskV3M.TotalsAndPairings.colTot T y /
    ObeliskV3M.TotalsAndPairings.mass T
-/
#guard_msgs in
#print ObeliskV3M.TotalsAndPairings.indep

/--
info: 'ObeliskV3M.TotalsAndPairings.rowTot_prod' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3M.TotalsAndPairings.rowTot_prod

/--
info: ObeliskV3M.TotalsAndPairings.rowTot_prod.{u_1, u_2} {ι : Type u_1} {κ : Type u_2} [Fintype κ] (a : ι → ℝ) (b : κ → ℝ)
  (x : ι) : ObeliskV3M.TotalsAndPairings.rowTot (ObeliskV3M.TotalsAndPairings.prod a b) x = a x * ∑ j : κ, b j
-/
#guard_msgs in
#check ObeliskV3M.TotalsAndPairings.rowTot_prod

/--
info: 'ObeliskV3M.TotalsAndPairings.colTot_prod' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3M.TotalsAndPairings.colTot_prod

/--
info: ObeliskV3M.TotalsAndPairings.colTot_prod.{u_1, u_2} {ι : Type u_1} {κ : Type u_2} [Fintype ι] (a : ι → ℝ) (b : κ → ℝ)
  (y : κ) : ObeliskV3M.TotalsAndPairings.colTot (ObeliskV3M.TotalsAndPairings.prod a b) y = (∑ i : ι, a i) * b y
-/
#guard_msgs in
#check ObeliskV3M.TotalsAndPairings.colTot_prod

/--
info: 'ObeliskV3M.TotalsAndPairings.indep_isProduct' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3M.TotalsAndPairings.indep_isProduct

/--
info: ObeliskV3M.TotalsAndPairings.indep_isProduct.{u_1, u_2} {ι : Type u_1} {κ : Type u_2} [Fintype ι] [Fintype κ]
  (T : ι → κ → ℝ) : ObeliskV3M.TotalsAndPairings.IsProduct (ObeliskV3M.TotalsAndPairings.indep T)
-/
#guard_msgs in
#check ObeliskV3M.TotalsAndPairings.indep_isProduct

/--
info: 'ObeliskV3M.TotalsAndPairings.rowTot_indep' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3M.TotalsAndPairings.rowTot_indep

/--
info: ObeliskV3M.TotalsAndPairings.rowTot_indep.{u_1, u_2} {ι : Type u_1} {κ : Type u_2} [Fintype ι] [Fintype κ]
  {T : ι → κ → ℝ} (hm : ObeliskV3M.TotalsAndPairings.mass T ≠ 0) :
  ObeliskV3M.TotalsAndPairings.rowTot (ObeliskV3M.TotalsAndPairings.indep T) = ObeliskV3M.TotalsAndPairings.rowTot T
-/
#guard_msgs in
#check ObeliskV3M.TotalsAndPairings.rowTot_indep

/--
info: 'ObeliskV3M.TotalsAndPairings.colTot_indep' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3M.TotalsAndPairings.colTot_indep

/--
info: ObeliskV3M.TotalsAndPairings.colTot_indep.{u_1, u_2} {ι : Type u_1} {κ : Type u_2} [Fintype ι] [Fintype κ]
  {T : ι → κ → ℝ} (hm : ObeliskV3M.TotalsAndPairings.mass T ≠ 0) :
  ObeliskV3M.TotalsAndPairings.colTot (ObeliskV3M.TotalsAndPairings.indep T) = ObeliskV3M.TotalsAndPairings.colTot T
-/
#guard_msgs in
#check ObeliskV3M.TotalsAndPairings.colTot_indep

/--
info: 'ObeliskV3M.TotalsAndPairings.indep_congr' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3M.TotalsAndPairings.indep_congr

/--
info: ObeliskV3M.TotalsAndPairings.indep_congr.{u_1, u_2} {ι : Type u_1} {κ : Type u_2} [Fintype ι] [Fintype κ]
  {T U : ι → κ → ℝ} (hr : ObeliskV3M.TotalsAndPairings.rowTot T = ObeliskV3M.TotalsAndPairings.rowTot U)
  (hc : ObeliskV3M.TotalsAndPairings.colTot T = ObeliskV3M.TotalsAndPairings.colTot U) :
  ObeliskV3M.TotalsAndPairings.indep T = ObeliskV3M.TotalsAndPairings.indep U
-/
#guard_msgs in
#check ObeliskV3M.TotalsAndPairings.indep_congr

/--
info: 'ObeliskV3M.TotalsAndPairings.indep_eq_self_of_isProduct' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3M.TotalsAndPairings.indep_eq_self_of_isProduct

/--
info: ObeliskV3M.TotalsAndPairings.indep_eq_self_of_isProduct.{u_1, u_2} {ι : Type u_1} {κ : Type u_2} [Fintype ι] [Fintype κ]
  {T : ι → κ → ℝ} (hT : ObeliskV3M.TotalsAndPairings.IsProduct T) (hm : ObeliskV3M.TotalsAndPairings.mass T ≠ 0) :
  ObeliskV3M.TotalsAndPairings.indep T = T
-/
#guard_msgs in
#check ObeliskV3M.TotalsAndPairings.indep_eq_self_of_isProduct

/--
info: 'ObeliskV3M.TotalsAndPairings.existsUnique_product' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3M.TotalsAndPairings.existsUnique_product

/--
info: ObeliskV3M.TotalsAndPairings.existsUnique_product.{u_1, u_2} {ι : Type u_1} {κ : Type u_2} [Fintype ι] [Fintype κ]
  (r : ι → ℝ) (c : κ → ℝ) {s : ℝ} (hr : ∑ i : ι, r i = s) (hc : ∑ j : κ, c j = s) (hs : s ≠ 0) :
  ∃! T : ι → κ → ℝ,
    ObeliskV3M.TotalsAndPairings.rowTot T = r ∧
      ObeliskV3M.TotalsAndPairings.colTot T = c ∧ ObeliskV3M.TotalsAndPairings.IsProduct T
-/
#guard_msgs in
#check ObeliskV3M.TotalsAndPairings.existsUnique_product

/--
info: 'ObeliskV3M.TotalsAndPairings.prod_unique_of_unit_totals' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3M.TotalsAndPairings.prod_unique_of_unit_totals

/--
info: ObeliskV3M.TotalsAndPairings.prod_unique_of_unit_totals.{u_1, u_2} {ι : Type u_1} {κ : Type u_2} [Fintype ι] [Fintype κ]
  (r : ι → ℝ) (c : κ → ℝ) (hr : ∑ i : ι, r i = 1) (hc : ∑ j : κ, c j = 1) :
  ObeliskV3M.TotalsAndPairings.rowTot (ObeliskV3M.TotalsAndPairings.prod r c) = r ∧
    ObeliskV3M.TotalsAndPairings.colTot (ObeliskV3M.TotalsAndPairings.prod r c) = c ∧
      (∀ (U : ι → κ → ℝ),
          ObeliskV3M.TotalsAndPairings.rowTot U = r →
            ObeliskV3M.TotalsAndPairings.colTot U = c →
              ObeliskV3M.TotalsAndPairings.IsProduct U → U = ObeliskV3M.TotalsAndPairings.prod r c) ∧
        ((∀ (i : ι), 0 ≤ r i) → (∀ (j : κ), 0 ≤ c j) → ∀ (x : ι) (y : κ), 0 ≤ ObeliskV3M.TotalsAndPairings.prod r c x y)
-/
#guard_msgs in
#check ObeliskV3M.TotalsAndPairings.prod_unique_of_unit_totals

/--
info: 'ObeliskV3M.TotalsAndPairings.indep_eq_prod_of_mass_one' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3M.TotalsAndPairings.indep_eq_prod_of_mass_one

/--
info: ObeliskV3M.TotalsAndPairings.indep_eq_prod_of_mass_one.{u_1, u_2} {ι : Type u_1} {κ : Type u_2} [Fintype ι] [Fintype κ]
  {T : ι → κ → ℝ} (h : ObeliskV3M.TotalsAndPairings.mass T = 1) :
  ObeliskV3M.TotalsAndPairings.indep T =
    ObeliskV3M.TotalsAndPairings.prod (ObeliskV3M.TotalsAndPairings.rowTot T) (ObeliskV3M.TotalsAndPairings.colTot T)
-/
#guard_msgs in
#check ObeliskV3M.TotalsAndPairings.indep_eq_prod_of_mass_one

/--
info: def ObeliskV3M.TotalsAndPairings.remainder.{u_1, u_2} : {ι : Type u_1} →
  {κ : Type u_2} → [Fintype ι] → [Fintype κ] → (ι → κ → ℝ) → ι → κ → ℝ :=
fun {ι : Type u_1} {κ : Type u_2} [Fintype ι] [Fintype κ] (T : ι → κ → ℝ) => T - ObeliskV3M.TotalsAndPairings.indep T
-/
#guard_msgs in
#print ObeliskV3M.TotalsAndPairings.remainder

/--
info: 'ObeliskV3M.TotalsAndPairings.split' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3M.TotalsAndPairings.split

/--
info: ObeliskV3M.TotalsAndPairings.split.{u_1, u_2} {ι : Type u_1} {κ : Type u_2} [Fintype ι] [Fintype κ] (T : ι → κ → ℝ) :
  T = ObeliskV3M.TotalsAndPairings.indep T + ObeliskV3M.TotalsAndPairings.remainder T
-/
#guard_msgs in
#check ObeliskV3M.TotalsAndPairings.split

/--
info: 'ObeliskV3M.TotalsAndPairings.remainder_zeroTotals' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3M.TotalsAndPairings.remainder_zeroTotals

/--
info: ObeliskV3M.TotalsAndPairings.remainder_zeroTotals.{u_1, u_2} {ι : Type u_1} {κ : Type u_2} [Fintype ι] [Fintype κ]
  {T : ι → κ → ℝ} (hm : ObeliskV3M.TotalsAndPairings.mass T ≠ 0) :
  ObeliskV3M.TotalsAndPairings.ZeroTotals (ObeliskV3M.TotalsAndPairings.remainder T)
-/
#guard_msgs in
#check ObeliskV3M.TotalsAndPairings.remainder_zeroTotals

/--
info: 'ObeliskV3M.TotalsAndPairings.remainder_mem_span_squares' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3M.TotalsAndPairings.remainder_mem_span_squares

/--
info: ObeliskV3M.TotalsAndPairings.remainder_mem_span_squares.{u_1, u_2} {ι : Type u_1} {κ : Type u_2} [Fintype ι] [Fintype κ]
  [DecidableEq ι] [DecidableEq κ] {T : ι → κ → ℝ} (hm : ObeliskV3M.TotalsAndPairings.mass T ≠ 0) :
  ObeliskV3M.TotalsAndPairings.remainder T ∈ Submodule.span ℝ ObeliskV3M.TotalsAndPairings.squares
-/
#guard_msgs in
#check ObeliskV3M.TotalsAndPairings.remainder_mem_span_squares

/--
info: 'ObeliskV3M.TotalsAndPairings.split_unique' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3M.TotalsAndPairings.split_unique

/--
info: ObeliskV3M.TotalsAndPairings.split_unique.{u_1, u_2} {ι : Type u_1} {κ : Type u_2} [Fintype ι] [Fintype κ]
  {T P R : ι → κ → ℝ} (hm : ObeliskV3M.TotalsAndPairings.mass T ≠ 0) (hP : ObeliskV3M.TotalsAndPairings.IsProduct P)
  (hR : ObeliskV3M.TotalsAndPairings.ZeroTotals R) (hT : T = P + R) :
  P = ObeliskV3M.TotalsAndPairings.indep T ∧ R = ObeliskV3M.TotalsAndPairings.remainder T
-/
#guard_msgs in
#check ObeliskV3M.TotalsAndPairings.split_unique

/--
info: 'ObeliskV3M.TotalsAndPairings.remainder_eq_zero_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3M.TotalsAndPairings.remainder_eq_zero_iff

/--
info: ObeliskV3M.TotalsAndPairings.remainder_eq_zero_iff.{u_1, u_2} {ι : Type u_1} {κ : Type u_2} [Fintype ι] [Fintype κ]
  {T : ι → κ → ℝ} (hm : ObeliskV3M.TotalsAndPairings.mass T ≠ 0) :
  ObeliskV3M.TotalsAndPairings.remainder T = 0 ↔ ObeliskV3M.TotalsAndPairings.IsProduct T
-/
#guard_msgs in
#check ObeliskV3M.TotalsAndPairings.remainder_eq_zero_iff

/--
info: def ObeliskV3M.TotalsAndPairings.outBack.{u_1, u_2} : {ι : Type u_1} →
  {κ : Type u_2} → [Fintype ι] → [Fintype κ] → (ι → κ → ℝ) → ι → κ → ℝ :=
fun {ι : Type u_1} {κ : Type u_2} [Fintype ι] [Fintype κ] (T : ι → κ → ℝ) => ObeliskV3M.TotalsAndPairings.indep T
-/
#guard_msgs in
#print ObeliskV3M.TotalsAndPairings.outBack

/--
info: 'ObeliskV3M.TotalsAndPairings.indep_eq_zero_of_mass_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3M.TotalsAndPairings.indep_eq_zero_of_mass_eq_zero

/--
info: ObeliskV3M.TotalsAndPairings.indep_eq_zero_of_mass_eq_zero.{u_1, u_2} {ι : Type u_1} {κ : Type u_2} [Fintype ι]
  [Fintype κ] {T : ι → κ → ℝ} (hm : ObeliskV3M.TotalsAndPairings.mass T = 0) : ObeliskV3M.TotalsAndPairings.indep T = 0
-/
#guard_msgs in
#check ObeliskV3M.TotalsAndPairings.indep_eq_zero_of_mass_eq_zero

/--
info: 'ObeliskV3M.TotalsAndPairings.outBack_outBack' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3M.TotalsAndPairings.outBack_outBack

/--
info: ObeliskV3M.TotalsAndPairings.outBack_outBack.{u_1, u_2} {ι : Type u_1} {κ : Type u_2} [Fintype ι] [Fintype κ]
  (T : ι → κ → ℝ) :
  ObeliskV3M.TotalsAndPairings.outBack (ObeliskV3M.TotalsAndPairings.outBack T) = ObeliskV3M.TotalsAndPairings.outBack T
-/
#guard_msgs in
#check ObeliskV3M.TotalsAndPairings.outBack_outBack

/--
info: 'ObeliskV3M.TotalsAndPairings.totals_outBack' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3M.TotalsAndPairings.totals_outBack

/--
info: ObeliskV3M.TotalsAndPairings.totals_outBack.{u_1, u_2} {ι : Type u_1} {κ : Type u_2} [Fintype ι] [Fintype κ]
  {T : ι → κ → ℝ} (hm : ObeliskV3M.TotalsAndPairings.mass T ≠ 0) :
  (ObeliskV3M.TotalsAndPairings.totals : (ι → κ → ℝ) → (ι → ℝ) × (κ → ℝ)) (ObeliskV3M.TotalsAndPairings.outBack T) =
    (ObeliskV3M.TotalsAndPairings.totals : (ι → κ → ℝ) → (ι → ℝ) × (κ → ℝ)) T
-/
#guard_msgs in
#check ObeliskV3M.TotalsAndPairings.totals_outBack

/--
info: 'ObeliskV3M.TotalsAndPairings.outBack_congr' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3M.TotalsAndPairings.outBack_congr

/--
info: ObeliskV3M.TotalsAndPairings.outBack_congr.{u_1, u_2} {ι : Type u_1} {κ : Type u_2} [Fintype ι] [Fintype κ]
  {T U : ι → κ → ℝ}
  (h :
    (ObeliskV3M.TotalsAndPairings.totals : (ι → κ → ℝ) → (ι → ℝ) × (κ → ℝ)) T =
      (ObeliskV3M.TotalsAndPairings.totals : (ι → κ → ℝ) → (ι → ℝ) × (κ → ℝ)) U) :
  ObeliskV3M.TotalsAndPairings.outBack T = ObeliskV3M.TotalsAndPairings.outBack U
-/
#guard_msgs in
#check ObeliskV3M.TotalsAndPairings.outBack_congr

/--
info: 'ObeliskV3M.TotalsAndPairings.outBack_eq_self_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3M.TotalsAndPairings.outBack_eq_self_iff

/--
info: ObeliskV3M.TotalsAndPairings.outBack_eq_self_iff.{u_1, u_2} {ι : Type u_1} {κ : Type u_2} [Fintype ι] [Fintype κ]
  {T : ι → κ → ℝ} (hm : ObeliskV3M.TotalsAndPairings.mass T ≠ 0) :
  ObeliskV3M.TotalsAndPairings.outBack T = T ↔ ObeliskV3M.TotalsAndPairings.IsProduct T
-/
#guard_msgs in
#check ObeliskV3M.TotalsAndPairings.outBack_eq_self_iff

/--
info: def ObeliskV3M.TotalsAndPairings.sharedInfo.{u_1, u_2} : {ι : Type u_1} →
  {κ : Type u_2} → [Fintype ι] → [Fintype κ] → (ι → κ → ℝ) → ℝ :=
fun {ι : Type u_1} {κ : Type u_2} [Fintype ι] [Fintype κ] (T : ι → κ → ℝ) =>
  ∑ x : ι, ∑ y : κ, T x y * Real.log (T x y / ObeliskV3M.TotalsAndPairings.indep T x y)
-/
#guard_msgs in
#print ObeliskV3M.TotalsAndPairings.sharedInfo

/--
info: 'ObeliskV3M.TotalsAndPairings.indep_pos' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3M.TotalsAndPairings.indep_pos

/--
info: ObeliskV3M.TotalsAndPairings.indep_pos.{u_1, u_2} {ι : Type u_1} {κ : Type u_2} [Fintype ι] [Fintype κ] [Nonempty ι]
  [Nonempty κ] {T : ι → κ → ℝ} (hT : ∀ (x : ι) (y : κ), 0 < T x y) (x : ι) (y : κ) :
  0 < ObeliskV3M.TotalsAndPairings.indep T x y
-/
#guard_msgs in
#check ObeliskV3M.TotalsAndPairings.indep_pos

/--
info: 'ObeliskV3M.TotalsAndPairings.mass_pos' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3M.TotalsAndPairings.mass_pos

/--
info: ObeliskV3M.TotalsAndPairings.mass_pos.{u_1, u_2} {ι : Type u_1} {κ : Type u_2} [Fintype ι] [Fintype κ] [Nonempty ι]
  [Nonempty κ] {T : ι → κ → ℝ} (hT : ∀ (x : ι) (y : κ), 0 < T x y) : 0 < ObeliskV3M.TotalsAndPairings.mass T
-/
#guard_msgs in
#check ObeliskV3M.TotalsAndPairings.mass_pos

/--
info: 'ObeliskV3M.TotalsAndPairings.mass_indep' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3M.TotalsAndPairings.mass_indep

/--
info: ObeliskV3M.TotalsAndPairings.mass_indep.{u_1, u_2} {ι : Type u_1} {κ : Type u_2} [Fintype ι] [Fintype κ] {T : ι → κ → ℝ}
  (hm : ObeliskV3M.TotalsAndPairings.mass T ≠ 0) :
  ObeliskV3M.TotalsAndPairings.mass (ObeliskV3M.TotalsAndPairings.indep T) = ObeliskV3M.TotalsAndPairings.mass T
-/
#guard_msgs in
#check ObeliskV3M.TotalsAndPairings.mass_indep

/--
info: 'ObeliskV3M.TotalsAndPairings.term_ge' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3M.TotalsAndPairings.term_ge

/--
info: ObeliskV3M.TotalsAndPairings.term_ge {s t : ℝ} (hs : 0 < s) (ht : 0 < t) : s - t ≤ s * Real.log (s / t)
-/
#guard_msgs in
#check ObeliskV3M.TotalsAndPairings.term_ge

/--
info: 'ObeliskV3M.TotalsAndPairings.term_gt' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3M.TotalsAndPairings.term_gt

/--
info: ObeliskV3M.TotalsAndPairings.term_gt {s t : ℝ} (hs : 0 < s) (ht : 0 < t) (hne : s ≠ t) : s - t < s * Real.log (s / t)
-/
#guard_msgs in
#check ObeliskV3M.TotalsAndPairings.term_gt

/--
info: 'ObeliskV3M.TotalsAndPairings.sharedInfo_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3M.TotalsAndPairings.sharedInfo_nonneg

/--
info: ObeliskV3M.TotalsAndPairings.sharedInfo_nonneg.{u_1, u_2} {ι : Type u_1} {κ : Type u_2} [Fintype ι] [Fintype κ]
  [Nonempty ι] [Nonempty κ] {T : ι → κ → ℝ} (hT : ∀ (x : ι) (y : κ), 0 < T x y) :
  0 ≤ ObeliskV3M.TotalsAndPairings.sharedInfo T
-/
#guard_msgs in
#check ObeliskV3M.TotalsAndPairings.sharedInfo_nonneg

/--
info: 'ObeliskV3M.TotalsAndPairings.sharedInfo_eq_zero_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3M.TotalsAndPairings.sharedInfo_eq_zero_iff

/--
info: ObeliskV3M.TotalsAndPairings.sharedInfo_eq_zero_iff.{u_1, u_2} {ι : Type u_1} {κ : Type u_2} [Fintype ι] [Fintype κ]
  [Nonempty ι] [Nonempty κ] {T : ι → κ → ℝ} (hT : ∀ (x : ι) (y : κ), 0 < T x y) :
  ObeliskV3M.TotalsAndPairings.sharedInfo T = 0 ↔ ObeliskV3M.TotalsAndPairings.IsProduct T
-/
#guard_msgs in
#check ObeliskV3M.TotalsAndPairings.sharedInfo_eq_zero_iff

/--
info: @[instance_reducible] def ObeliskV3M.TotalsAndPairings.ptDecEq : (Θ : Type) → DecidableEq (ObeliskV3.Pt ℝ Θ) :=
fun (Θ : Type) => Classical.decEq (ObeliskV3.Pt ℝ Θ)
-/
#guard_msgs in
#print ObeliskV3M.TotalsAndPairings.ptDecEq

/--
info: def ObeliskV3M.TotalsAndPairings.cell.{u_1, u_2} : {ι : Type u_1} →
  {κ : Type u_2} → {Θ : Type} → (ι → ℝ) → (κ → ℝ) → Θ → ι → κ → ObeliskV3.Pt ℝ Θ :=
fun {ι : Type u_1} {κ : Type u_2} {Θ : Type} (hA : ι → ℝ) (hB : κ → ℝ) (θ : Θ) (i : ι) (j : κ) =>
  ObeliskV3.ofPair (hA i) (hB j) θ
-/
#guard_msgs in
#print ObeliskV3M.TotalsAndPairings.cell

/--
info: 'ObeliskV3M.TotalsAndPairings.cell_pair' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3M.TotalsAndPairings.cell_pair

/--
info: ObeliskV3M.TotalsAndPairings.cell_pair.{u_1, u_2} {ι : Type u_1} {κ : Type u_2} {Θ : Type} (hA : ι → ℝ) (hB : κ → ℝ)
  (θ : Θ) (i : ι) (j : κ) :
  ObeliskV3.pairA (ObeliskV3M.TotalsAndPairings.cell hA hB θ i j) = hA i ∧
    ObeliskV3.pairB (ObeliskV3M.TotalsAndPairings.cell hA hB θ i j) = hB j ∧
      (ObeliskV3M.TotalsAndPairings.cell hA hB θ i j).θ = θ ∧
        ObeliskV3.departure (ObeliskV3M.TotalsAndPairings.cell hA hB θ i j) = hA i - hB j
-/
#guard_msgs in
#check ObeliskV3M.TotalsAndPairings.cell_pair

/--
info: 'ObeliskV3M.TotalsAndPairings.cell_injective' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3M.TotalsAndPairings.cell_injective

/--
info: ObeliskV3M.TotalsAndPairings.cell_injective.{u_1, u_2} {ι : Type u_1} {κ : Type u_2} {Θ : Type} {hA : ι → ℝ}
  {hB : κ → ℝ} (hAi : Function.Injective hA) (hBi : Function.Injective hB) (θ : Θ) :
  Function.Injective fun (q : ι × κ) => ObeliskV3M.TotalsAndPairings.cell hA hB θ q.1 q.2
-/
#guard_msgs in
#check ObeliskV3M.TotalsAndPairings.cell_injective

/--
info: 'ObeliskV3M.TotalsAndPairings.cell_setpoints_on_gamma0' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3M.TotalsAndPairings.cell_setpoints_on_gamma0

/--
info: ObeliskV3M.TotalsAndPairings.cell_setpoints_on_gamma0.{u_1, u_2} {ι : Type u_1} {κ : Type u_2} {Θ : Type} (hA : ι → ℝ)
  (hB : κ → ℝ) (θ : Θ) (i : ι) (j : κ) (h : ObeliskV3.InPairRange (hA i) (hB j)) :
  ObeliskV3.InCellDomain (ObeliskV3M.TotalsAndPairings.cell hA hB θ i j) ∧
    ObeliskV3.InGamma0 (ObeliskV3.radialSetpoint (ObeliskV3M.TotalsAndPairings.cell hA hB θ i j)) ∧
      ObeliskV3.InGamma0 (ObeliskV3.verticalSetpoint (ObeliskV3M.TotalsAndPairings.cell hA hB θ i j))
-/
#guard_msgs in
#check ObeliskV3M.TotalsAndPairings.cell_setpoints_on_gamma0

/--
info: 'ObeliskV3M.TotalsAndPairings.cell_inCellDomain_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3M.TotalsAndPairings.cell_inCellDomain_iff

/--
info: ObeliskV3M.TotalsAndPairings.cell_inCellDomain_iff.{u_1, u_2} {ι : Type u_1} {κ : Type u_2} {Θ : Type} (hA : ι → ℝ)
  (hB : κ → ℝ) (θ : Θ) (i : ι) (j : κ) :
  ObeliskV3.InCellDomain (ObeliskV3M.TotalsAndPairings.cell hA hB θ i j) ↔ ObeliskV3.InPairRange (hA i) (hB j)
-/
#guard_msgs in
#check ObeliskV3M.TotalsAndPairings.cell_inCellDomain_iff

/--
info: 'ObeliskV3M.TotalsAndPairings.all_cells_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3M.TotalsAndPairings.all_cells_iff

/--
info: ObeliskV3M.TotalsAndPairings.all_cells_iff.{u_1, u_2} {ι : Type u_1} {κ : Type u_2} {Θ : Type} (hA : ι → ℝ) (hB : κ → ℝ)
  (θ : Θ) :
  (∀ (i : ι) (j : κ), ObeliskV3.InCellDomain (ObeliskV3M.TotalsAndPairings.cell hA hB θ i j)) ↔
    ∀ (i : ι) (j : κ), 0 ≤ hB j ∧ hB j ≤ hA i ∧ hA i < 1
-/
#guard_msgs in
#check ObeliskV3M.TotalsAndPairings.all_cells_iff

/--
info: 'ObeliskV3M.TotalsAndPairings.radialSetpoint_cell' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3M.TotalsAndPairings.radialSetpoint_cell

/--
info: ObeliskV3M.TotalsAndPairings.radialSetpoint_cell.{u_1, u_2} {ι : Type u_1} {κ : Type u_2} {Θ : Type} (hA : ι → ℝ)
  (hB : κ → ℝ) (θ : Θ) (i : ι) (j : κ) :
  ObeliskV3.radialSetpoint (ObeliskV3M.TotalsAndPairings.cell hA hB θ i j) = { r := 1 - hA i, θ := θ, h := hA i }
-/
#guard_msgs in
#check ObeliskV3M.TotalsAndPairings.radialSetpoint_cell

/--
info: 'ObeliskV3M.TotalsAndPairings.verticalSetpoint_cell' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3M.TotalsAndPairings.verticalSetpoint_cell

/--
info: ObeliskV3M.TotalsAndPairings.verticalSetpoint_cell.{u_1, u_2} {ι : Type u_1} {κ : Type u_2} {Θ : Type} (hA : ι → ℝ)
  (hB : κ → ℝ) (θ : Θ) (i : ι) (j : κ) :
  ObeliskV3.verticalSetpoint (ObeliskV3M.TotalsAndPairings.cell hA hB θ i j) = { r := 1 - hB j, θ := θ, h := hB j }
-/
#guard_msgs in
#check ObeliskV3M.TotalsAndPairings.verticalSetpoint_cell

/--
info: def ObeliskV3M.TotalsAndPairings.radialLanding.{u_1, u_2} : {ι : Type u_1} →
  {κ : Type u_2} →
    [Fintype ι] → [Fintype κ] → {Θ : Type} → (ι → ℝ) → (κ → ℝ) → Θ → (ι → κ → ℝ) → ObeliskV3.Pt ℝ Θ → ℝ :=
fun {ι : Type u_1} {κ : Type u_2} [Fintype ι] [Fintype κ] {Θ : Type} (hA : ι → ℝ) (hB : κ → ℝ) (θ : Θ) (T : ι → κ → ℝ)
    (p : ObeliskV3.Pt ℝ Θ) =>
  ∑ i : ι, ∑ j : κ, if ObeliskV3.radialSetpoint (ObeliskV3M.TotalsAndPairings.cell hA hB θ i j) = p then T i j else 0
-/
#guard_msgs in
#print ObeliskV3M.TotalsAndPairings.radialLanding

/--
info: def ObeliskV3M.TotalsAndPairings.verticalLanding.{u_1, u_2} : {ι : Type u_1} →
  {κ : Type u_2} →
    [Fintype ι] → [Fintype κ] → {Θ : Type} → (ι → ℝ) → (κ → ℝ) → Θ → (ι → κ → ℝ) → ObeliskV3.Pt ℝ Θ → ℝ :=
fun {ι : Type u_1} {κ : Type u_2} [Fintype ι] [Fintype κ] {Θ : Type} (hA : ι → ℝ) (hB : κ → ℝ) (θ : Θ) (T : ι → κ → ℝ)
    (p : ObeliskV3.Pt ℝ Θ) =>
  ∑ i : ι, ∑ j : κ, if ObeliskV3.verticalSetpoint (ObeliskV3M.TotalsAndPairings.cell hA hB θ i j) = p then T i j else 0
-/
#guard_msgs in
#print ObeliskV3M.TotalsAndPairings.verticalLanding

/--
info: 'ObeliskV3M.TotalsAndPairings.radialLanding_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3M.TotalsAndPairings.radialLanding_eq

/--
info: ObeliskV3M.TotalsAndPairings.radialLanding_eq.{u_1, u_2} {ι : Type u_1} {κ : Type u_2} [Fintype ι] [Fintype κ]
  {Θ : Type} (hA : ι → ℝ) (hB : κ → ℝ) (θ : Θ) (T : ι → κ → ℝ) (p : ObeliskV3.Pt ℝ Θ) :
  ObeliskV3M.TotalsAndPairings.radialLanding hA hB θ T p =
    ∑ i : ι, if { r := 1 - hA i, θ := θ, h := hA i } = p then ObeliskV3M.TotalsAndPairings.rowTot T i else 0
-/
#guard_msgs in
#check ObeliskV3M.TotalsAndPairings.radialLanding_eq

/--
info: 'ObeliskV3M.TotalsAndPairings.verticalLanding_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3M.TotalsAndPairings.verticalLanding_eq

/--
info: ObeliskV3M.TotalsAndPairings.verticalLanding_eq.{u_1, u_2} {ι : Type u_1} {κ : Type u_2} [Fintype ι] [Fintype κ]
  {Θ : Type} (hA : ι → ℝ) (hB : κ → ℝ) (θ : Θ) (T : ι → κ → ℝ) (p : ObeliskV3.Pt ℝ Θ) :
  ObeliskV3M.TotalsAndPairings.verticalLanding hA hB θ T p =
    ∑ j : κ, if { r := 1 - hB j, θ := θ, h := hB j } = p then ObeliskV3M.TotalsAndPairings.colTot T j else 0
-/
#guard_msgs in
#check ObeliskV3M.TotalsAndPairings.verticalLanding_eq

/--
info: 'ObeliskV3M.TotalsAndPairings.radialLanding_at_row' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3M.TotalsAndPairings.radialLanding_at_row

/--
info: ObeliskV3M.TotalsAndPairings.radialLanding_at_row.{u_1, u_2} {ι : Type u_1} {κ : Type u_2} [Fintype ι] [Fintype κ]
  {Θ : Type} {hA : ι → ℝ} (hAi : Function.Injective hA) (hB : κ → ℝ) (θ : Θ) (T : ι → κ → ℝ) (i : ι) :
  ObeliskV3M.TotalsAndPairings.radialLanding hA hB θ T { r := 1 - hA i, θ := θ, h := hA i } =
    ObeliskV3M.TotalsAndPairings.rowTot T i
-/
#guard_msgs in
#check ObeliskV3M.TotalsAndPairings.radialLanding_at_row

/--
info: 'ObeliskV3M.TotalsAndPairings.landings_eq_of_totals_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3M.TotalsAndPairings.landings_eq_of_totals_eq

/--
info: ObeliskV3M.TotalsAndPairings.landings_eq_of_totals_eq.{u_1, u_2} {ι : Type u_1} {κ : Type u_2} [Fintype ι] [Fintype κ]
  {Θ : Type} (hA : ι → ℝ) (hB : κ → ℝ) (θ : Θ) {T U : ι → κ → ℝ}
  (h :
    (ObeliskV3M.TotalsAndPairings.totals : (ι → κ → ℝ) → (ι → ℝ) × (κ → ℝ)) T =
      (ObeliskV3M.TotalsAndPairings.totals : (ι → κ → ℝ) → (ι → ℝ) × (κ → ℝ)) U) :
  ObeliskV3M.TotalsAndPairings.radialLanding hA hB θ T = ObeliskV3M.TotalsAndPairings.radialLanding hA hB θ U ∧
    ObeliskV3M.TotalsAndPairings.verticalLanding hA hB θ T = ObeliskV3M.TotalsAndPairings.verticalLanding hA hB θ U
-/
#guard_msgs in
#check ObeliskV3M.TotalsAndPairings.landings_eq_of_totals_eq

/--
info: 'ObeliskV3M.TotalsAndPairings.exists_other_density_same_landings' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3M.TotalsAndPairings.exists_other_density_same_landings

/--
info: ObeliskV3M.TotalsAndPairings.exists_other_density_same_landings.{u_1, u_2} {ι : Type u_1} {κ : Type u_2} [Fintype ι]
  [Fintype κ] {Θ : Type} [DecidableEq ι] [DecidableEq κ] (hA : ι → ℝ) (hB : κ → ℝ) (θ : Θ) {T : ι → κ → ℝ}
  (hT : ∀ (x : ι) (y : κ), 0 ≤ T x y) (hsupp : ∀ (x : ι) (y : κ), ¬ObeliskV3.InPairRange (hA x) (hB y) → T x y = 0)
  {i i' : ι} {j j' : κ} (hi : i ≠ i') (hj : j ≠ j')
  (hcells : ∀ (x : ι), x = i ∨ x = i' → ∀ (y : κ), y = j ∨ y = j' → ObeliskV3.InPairRange (hA x) (hB y))
  (h1 : 0 < T i j') (h2 : 0 < T i' j) :
  ∃ (U : ι → κ → ℝ),
    (∀ (x : ι) (y : κ), 0 ≤ U x y) ∧
      (∀ (x : ι) (y : κ), ¬ObeliskV3.InPairRange (hA x) (hB y) → U x y = 0) ∧
        U i j ≠ T i j ∧
          ObeliskV3M.TotalsAndPairings.mass U = ObeliskV3M.TotalsAndPairings.mass T ∧
            ObeliskV3M.TotalsAndPairings.indep U = ObeliskV3M.TotalsAndPairings.indep T ∧
              ObeliskV3M.TotalsAndPairings.radialLanding hA hB θ U =
                  ObeliskV3M.TotalsAndPairings.radialLanding hA hB θ T ∧
                ObeliskV3M.TotalsAndPairings.verticalLanding hA hB θ U =
                  ObeliskV3M.TotalsAndPairings.verticalLanding hA hB θ T
-/
#guard_msgs in
#check ObeliskV3M.TotalsAndPairings.exists_other_density_same_landings

/-! ## `ObeliskV6/Analysis/V3/TransportAndInstruments.lean` -/

/--
info: def ObeliskV3M.TransportAndInstruments.r2 : ℂ :=
(↑√2 : ℂ)⁻¹
-/
#guard_msgs in
#print ObeliskV3M.TransportAndInstruments.r2

/--
info: 'ObeliskV3M.TransportAndInstruments.star_r2' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3M.TransportAndInstruments.star_r2

/--
info: ObeliskV3M.TransportAndInstruments.star_r2 :
  star ObeliskV3M.TransportAndInstruments.r2 = ObeliskV3M.TransportAndInstruments.r2
-/
#guard_msgs in
#check ObeliskV3M.TransportAndInstruments.star_r2

/--
info: 'ObeliskV3M.TransportAndInstruments.r2_mul_r2' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3M.TransportAndInstruments.r2_mul_r2

/--
info: ObeliskV3M.TransportAndInstruments.r2_mul_r2 :
  ObeliskV3M.TransportAndInstruments.r2 * ObeliskV3M.TransportAndInstruments.r2 = 1 / 2
-/
#guard_msgs in
#check ObeliskV3M.TransportAndInstruments.r2_mul_r2

/--
info: 'ObeliskV3M.TransportAndInstruments.fromRows_add'' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3M.TransportAndInstruments.fromRows_add'

/--
info: ObeliskV3M.TransportAndInstruments.fromRows_add'.{u_1, u_2, u_3} {m₁ : Type u_1} {m₂ : Type u_2} {n : Type u_3}
  (A₁ B₁ : Matrix m₁ n ℂ) (A₂ B₂ : Matrix m₂ n ℂ) : A₁.fromRows A₂ + B₁.fromRows B₂ = (A₁ + B₁).fromRows (A₂ + B₂)
-/
#guard_msgs in
#check ObeliskV3M.TransportAndInstruments.fromRows_add'

/--
info: 'ObeliskV3M.TransportAndInstruments.fromRows_smul'' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3M.TransportAndInstruments.fromRows_smul'

/--
info: ObeliskV3M.TransportAndInstruments.fromRows_smul'.{u_1, u_2, u_3} {m₁ : Type u_1} {m₂ : Type u_2} {n : Type u_3} (c : ℂ)
  (A₁ : Matrix m₁ n ℂ) (A₂ : Matrix m₂ n ℂ) : c • A₁.fromRows A₂ = (c • A₁).fromRows (c • A₂)
-/
#guard_msgs in
#check ObeliskV3M.TransportAndInstruments.fromRows_smul'

/--
info: def ObeliskV3M.TransportAndInstruments.pairW.{u_1, u_2} : {T : Type u_1} →
  {m : Type u_2} → [DecidableEq m] → Matrix T m ℂ → Matrix (T ⊕ m) m ℂ :=
fun {T : Type u_1} {m : Type u_2} [DecidableEq m] (Q : Matrix T m ℂ) =>
  ObeliskV3M.TransportAndInstruments.r2 • Q.fromRows 1
-/
#guard_msgs in
#print ObeliskV3M.TransportAndInstruments.pairW

/--
info: 'ObeliskV3M.TransportAndInstruments.pairW_conjTranspose' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3M.TransportAndInstruments.pairW_conjTranspose

/--
info: ObeliskV3M.TransportAndInstruments.pairW_conjTranspose.{u_1, u_2} {T : Type u_1} {m : Type u_2} [DecidableEq m]
  (Q : Matrix T m ℂ) :
  (ObeliskV3M.TransportAndInstruments.pairW Q).conjTranspose =
    ObeliskV3M.TransportAndInstruments.r2 • Q.conjTranspose.fromCols 1
-/
#guard_msgs in
#check ObeliskV3M.TransportAndInstruments.pairW_conjTranspose

/--
info: 'ObeliskV3M.TransportAndInstruments.pairW_isometry' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3M.TransportAndInstruments.pairW_isometry

/--
info: ObeliskV3M.TransportAndInstruments.pairW_isometry.{u_1, u_2} {T : Type u_1} {m : Type u_2} [Fintype T] [Fintype m]
  [DecidableEq m] (Q : Matrix T m ℂ) (hQ : Q.conjTranspose * Q = 1) :
  (ObeliskV3M.TransportAndInstruments.pairW Q).conjTranspose * ObeliskV3M.TransportAndInstruments.pairW Q = 1
-/
#guard_msgs in
#check ObeliskV3M.TransportAndInstruments.pairW_isometry

/--
info: 'ObeliskV3M.TransportAndInstruments.pairW_eq_W' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3M.TransportAndInstruments.pairW_eq_W

/--
info: ObeliskV3M.TransportAndInstruments.pairW_eq_W.{u_1, u_2} {T : Type u_1} {m : Type u_2} [Fintype T] [Fintype m]
  [DecidableEq m] (d : ObeliskV3M.PolarBridge.PolarData T m) (h : d.Pc = 1) :
  ObeliskV3M.TransportAndInstruments.pairW d.Q = d.W
-/
#guard_msgs in
#check ObeliskV3M.TransportAndInstruments.pairW_eq_W

/--
info: def ObeliskV3M.TransportAndInstruments.connection.{u_1, u_2} : {T : Type u_1} →
  {m : Type u_2} → [Fintype T] → [Fintype m] → Matrix T m ℂ → Matrix T m ℂ → Matrix T T ℂ :=
fun {T : Type u_1} {m : Type u_2} [Fintype T] [Fintype m] (Q Q' : Matrix T m ℂ) =>
  Complex.I • (Q' * Q.conjTranspose) - Complex.I • (Q * Q'.conjTranspose) -
    Complex.I • (Q * (Q.conjTranspose * Q') * Q.conjTranspose)
-/
#guard_msgs in
#print ObeliskV3M.TransportAndInstruments.connection

/--
info: 'ObeliskV3M.TransportAndInstruments.connection_herm' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3M.TransportAndInstruments.connection_herm

/--
info: ObeliskV3M.TransportAndInstruments.connection_herm.{u_1, u_2} {T : Type u_1} {m : Type u_2} [Fintype T] [Fintype m]
  (Q Q' : Matrix T m ℂ) (hQ' : Q'.conjTranspose * Q + Q.conjTranspose * Q' = 0) :
  (ObeliskV3M.TransportAndInstruments.connection Q Q').conjTranspose =
    ObeliskV3M.TransportAndInstruments.connection Q Q'
-/
#guard_msgs in
#check ObeliskV3M.TransportAndInstruments.connection_herm

/--
info: 'ObeliskV3M.TransportAndInstruments.connection_mul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3M.TransportAndInstruments.connection_mul

/--
info: ObeliskV3M.TransportAndInstruments.connection_mul.{u_1, u_2} {T : Type u_1} {m : Type u_2} [Fintype T] [Fintype m]
  [DecidableEq m] (Q Q' : Matrix T m ℂ) (hQ : Q.conjTranspose * Q = 1)
  (hQ' : Q'.conjTranspose * Q + Q.conjTranspose * Q' = 0) :
  ObeliskV3M.TransportAndInstruments.connection Q Q' * Q = Complex.I • Q'
-/
#guard_msgs in
#check ObeliskV3M.TransportAndInstruments.connection_mul

/--
info: def ObeliskV3M.TransportAndInstruments.pairW'.{u_1, u_2} : {T : Type u_1} →
  {m : Type u_2} → Matrix T m ℂ → Matrix (T ⊕ m) m ℂ :=
fun {T : Type u_1} {m : Type u_2} (Q' : Matrix T m ℂ) => ObeliskV3M.TransportAndInstruments.r2 • Q'.fromRows 0
-/
#guard_msgs in
#print ObeliskV3M.TransportAndInstruments.pairW'

/--
info: def ObeliskV3M.TransportAndInstruments.Kmove.{u_1, u_2} : {T : Type u_1} →
  {m : Type u_2} →
    [Fintype T] → [Fintype m] → Matrix T m ℂ → Matrix T m ℂ → Matrix m m ℂ → Matrix m m ℂ → Matrix (T ⊕ m) (T ⊕ m) ℂ :=
fun {T : Type u_1} {m : Type u_2} [Fintype T] [Fintype m] (Q Q' : Matrix T m ℂ) (S H : Matrix m m ℂ) =>
  Matrix.fromBlocks (Q * (H - S) * Q.conjTranspose + ObeliskV3M.TransportAndInstruments.connection Q Q') (Q * S)
    (Q * S).conjTranspose (H - S)
-/
#guard_msgs in
#print ObeliskV3M.TransportAndInstruments.Kmove

/--
info: 'ObeliskV3M.TransportAndInstruments.Kmove_mul_W' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3M.TransportAndInstruments.Kmove_mul_W

/--
info: ObeliskV3M.TransportAndInstruments.Kmove_mul_W.{u_1, u_2} {T : Type u_1} {m : Type u_2} [Fintype T] [Fintype m]
  [DecidableEq m] (Q Q' : Matrix T m ℂ) (S H : Matrix m m ℂ) (hQ : Q.conjTranspose * Q = 1)
  (hQ' : Q'.conjTranspose * Q + Q.conjTranspose * Q' = 0) (hS : S.conjTranspose = S) :
  ObeliskV3M.TransportAndInstruments.Kmove Q Q' S H * ObeliskV3M.TransportAndInstruments.pairW Q =
    ObeliskV3M.TransportAndInstruments.pairW Q * H + Complex.I • ObeliskV3M.TransportAndInstruments.pairW' Q'
-/
#guard_msgs in
#check ObeliskV3M.TransportAndInstruments.Kmove_mul_W

/--
info: 'ObeliskV3M.TransportAndInstruments.Kmove_mulVec' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3M.TransportAndInstruments.Kmove_mulVec

/--
info: ObeliskV3M.TransportAndInstruments.Kmove_mulVec.{u_1, u_2} {T : Type u_1} {m : Type u_2} [Fintype T] [Fintype m]
  [DecidableEq m] (Q Q' : Matrix T m ℂ) (S H : Matrix m m ℂ) (hQ : Q.conjTranspose * Q = 1)
  (hQ' : Q'.conjTranspose * Q + Q.conjTranspose * Q' = 0) (hS : S.conjTranspose = S) (a a' : m → ℂ)
  (ha : Complex.I • a' = H.mulVec a) :
  Complex.I •
      ((ObeliskV3M.TransportAndInstruments.pairW' Q').mulVec a +
        (ObeliskV3M.TransportAndInstruments.pairW Q).mulVec a') =
    (ObeliskV3M.TransportAndInstruments.Kmove Q Q' S H).mulVec ((ObeliskV3M.TransportAndInstruments.pairW Q).mulVec a)
-/
#guard_msgs in
#check ObeliskV3M.TransportAndInstruments.Kmove_mulVec

/--
info: 'ObeliskV3M.TransportAndInstruments.Kmove_herm' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3M.TransportAndInstruments.Kmove_herm

/--
info: ObeliskV3M.TransportAndInstruments.Kmove_herm.{u_1, u_2} {T : Type u_1} {m : Type u_2} [Fintype T] [Fintype m]
  (Q Q' : Matrix T m ℂ) (S H : Matrix m m ℂ) (hQ' : Q'.conjTranspose * Q + Q.conjTranspose * Q' = 0)
  (hS : S.conjTranspose = S) (hH : H.conjTranspose = H) :
  (ObeliskV3M.TransportAndInstruments.Kmove Q Q' S H).conjTranspose = ObeliskV3M.TransportAndInstruments.Kmove Q Q' S H
-/
#guard_msgs in
#check ObeliskV3M.TransportAndInstruments.Kmove_herm

/--
info: 'ObeliskV3M.TransportAndInstruments.Kmove_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3M.TransportAndInstruments.Kmove_zero

/--
info: ObeliskV3M.TransportAndInstruments.Kmove_zero.{u_1, u_2} {T : Type u_1} {m : Type u_2} [Fintype T] [Fintype m]
  (d : ObeliskV3M.PolarBridge.PolarData T m) (H : Matrix m m ℂ) :
  ObeliskV3M.TransportAndInstruments.Kmove d.Q 0 d.S H = d.KH H
-/
#guard_msgs in
#check ObeliskV3M.TransportAndInstruments.Kmove_zero

/--
info: 'ObeliskV3M.TransportAndInstruments.isometry_sandwich' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3M.TransportAndInstruments.isometry_sandwich

/--
info: ObeliskV3M.TransportAndInstruments.isometry_sandwich.{u_3, u_4} {n : Type u_3} {k : Type u_4} [Fintype n] [Fintype k]
  [DecidableEq k] (W : Matrix n k ℂ) (hW : W.conjTranspose * W = 1) (X : Matrix k k ℂ) :
  W.conjTranspose * (W * X * W.conjTranspose) * W = X
-/
#guard_msgs in
#check ObeliskV3M.TransportAndInstruments.isometry_sandwich

/--
info: 'ObeliskV3M.TransportAndInstruments.support_sandwich' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3M.TransportAndInstruments.support_sandwich

/--
info: ObeliskV3M.TransportAndInstruments.support_sandwich.{u_3, u_4} {n : Type u_3} {k : Type u_4} [Fintype n] [Fintype k]
  [DecidableEq k] (W : Matrix n k ℂ) (P : Matrix k k ℂ) (hW : W.conjTranspose * W = P) (X : Matrix k k ℂ) :
  W.conjTranspose * (W * X * W.conjTranspose) * W = P * X * P
-/
#guard_msgs in
#check ObeliskV3M.TransportAndInstruments.support_sandwich

/--
info: def ObeliskV3M.TransportAndInstruments.kraus.{u_3, u_4, u_5} : {ι : Type u_3} →
  {k₁ : Type u_4} →
    {k₂ : Type u_5} → [Fintype ι] → [Fintype k₁] → (ι → Matrix k₂ k₁ ℂ) → Matrix k₁ k₁ ℂ → Matrix k₂ k₂ ℂ :=
fun {ι : Type u_3} {k₁ : Type u_4} {k₂ : Type u_5} [Fintype ι] [Fintype k₁] (M : ι → Matrix k₂ k₁ ℂ)
    (ρ : Matrix k₁ k₁ ℂ) =>
  ∑ α : ι, M α * ρ * (M α).conjTranspose
-/
#guard_msgs in
#print ObeliskV3M.TransportAndInstruments.kraus

/--
info: 'ObeliskV3M.TransportAndInstruments.kraus_lift' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3M.TransportAndInstruments.kraus_lift

/--
info: ObeliskV3M.TransportAndInstruments.kraus_lift.{u_3, u_4, u_5, u_6, u_7} {ι : Type u_3} {k₁ : Type u_4} {k₂ : Type u_5}
  {n₁ : Type u_6} {n₂ : Type u_7} [Fintype ι] [Fintype k₁] [Fintype k₂] [Fintype n₁] [DecidableEq k₁]
  (W₁ : Matrix n₁ k₁ ℂ) (W₂ : Matrix n₂ k₂ ℂ) (hW₁ : W₁.conjTranspose * W₁ = 1) (M : ι → Matrix k₂ k₁ ℂ)
  (ρ : Matrix k₁ k₁ ℂ) :
  ObeliskV3M.TransportAndInstruments.kraus (fun (α : ι) => W₂ * M α * W₁.conjTranspose) (W₁ * ρ * W₁.conjTranspose) =
    W₂ * ObeliskV3M.TransportAndInstruments.kraus M ρ * W₂.conjTranspose
-/
#guard_msgs in
#check ObeliskV3M.TransportAndInstruments.kraus_lift

/--
info: 'ObeliskV3M.TransportAndInstruments.kraus_lift_same' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3M.TransportAndInstruments.kraus_lift_same

/--
info: ObeliskV3M.TransportAndInstruments.kraus_lift_same.{u_3, u_4, u_6} {ι : Type u_3} {k₁ : Type u_4} {n₁ : Type u_6}
  [Fintype ι] [Fintype k₁] [Fintype n₁] [DecidableEq k₁] (W : Matrix n₁ k₁ ℂ) (hW : W.conjTranspose * W = 1)
  (M : ι → Matrix k₁ k₁ ℂ) (ρ : Matrix k₁ k₁ ℂ) :
  ObeliskV3M.TransportAndInstruments.kraus (fun (α : ι) => W * M α * W.conjTranspose) (W * ρ * W.conjTranspose) =
    W * ObeliskV3M.TransportAndInstruments.kraus M ρ * W.conjTranspose
-/
#guard_msgs in
#check ObeliskV3M.TransportAndInstruments.kraus_lift_same

/--
info: 'ObeliskV3M.TransportAndInstruments.trace_conj_isometry' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3M.TransportAndInstruments.trace_conj_isometry

/--
info: ObeliskV3M.TransportAndInstruments.trace_conj_isometry.{u_4, u_6} {k₁ : Type u_4} {n₁ : Type u_6} [Fintype k₁]
  [Fintype n₁] [DecidableEq k₁] (W : Matrix n₁ k₁ ℂ) (hW : W.conjTranspose * W = 1) (X : Matrix k₁ k₁ ℂ) :
  (W * X * W.conjTranspose).trace = X.trace
-/
#guard_msgs in
#check ObeliskV3M.TransportAndInstruments.trace_conj_isometry

/--
info: 'ObeliskV3M.TransportAndInstruments.trace_conj_support' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3M.TransportAndInstruments.trace_conj_support

/--
info: ObeliskV3M.TransportAndInstruments.trace_conj_support.{u_4, u_6} {k₁ : Type u_4} {n₁ : Type u_6} [Fintype k₁]
  [Fintype n₁] [DecidableEq k₁] (W : Matrix n₁ k₁ ℂ) (P : Matrix k₁ k₁ ℂ) (hW : W.conjTranspose * W = P)
  (X : Matrix k₁ k₁ ℂ) : (W * X * W.conjTranspose).trace = (X * P).trace
-/
#guard_msgs in
#check ObeliskV3M.TransportAndInstruments.trace_conj_support

/--
info: def ObeliskV3M.TransportAndInstruments.codeProj.{u_4, u_6} : {k₁ : Type u_4} →
  {n₁ : Type u_6} → [Fintype k₁] → Matrix n₁ k₁ ℂ → Matrix n₁ n₁ ℂ :=
fun {k₁ : Type u_4} {n₁ : Type u_6} [Fintype k₁] (W : Matrix n₁ k₁ ℂ) => W * W.conjTranspose
-/
#guard_msgs in
#print ObeliskV3M.TransportAndInstruments.codeProj

/--
info: 'ObeliskV3M.TransportAndInstruments.codeProj_herm' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3M.TransportAndInstruments.codeProj_herm

/--
info: ObeliskV3M.TransportAndInstruments.codeProj_herm.{u_4, u_6} {k₁ : Type u_4} {n₁ : Type u_6} [Fintype k₁]
  (W : Matrix n₁ k₁ ℂ) :
  (ObeliskV3M.TransportAndInstruments.codeProj W).conjTranspose = ObeliskV3M.TransportAndInstruments.codeProj W
-/
#guard_msgs in
#check ObeliskV3M.TransportAndInstruments.codeProj_herm

/--
info: 'ObeliskV3M.TransportAndInstruments.codeProj_idem' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3M.TransportAndInstruments.codeProj_idem

/--
info: ObeliskV3M.TransportAndInstruments.codeProj_idem.{u_4, u_6} {k₁ : Type u_4} {n₁ : Type u_6} [Fintype k₁] [Fintype n₁]
  [DecidableEq k₁] (W : Matrix n₁ k₁ ℂ) (hW : W.conjTranspose * W = 1) :
  ObeliskV3M.TransportAndInstruments.codeProj W * ObeliskV3M.TransportAndInstruments.codeProj W =
    ObeliskV3M.TransportAndInstruments.codeProj W
-/
#guard_msgs in
#check ObeliskV3M.TransportAndInstruments.codeProj_idem

/--
info: 'ObeliskV3M.TransportAndInstruments.codeProj_idem_support' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3M.TransportAndInstruments.codeProj_idem_support

/--
info: ObeliskV3M.TransportAndInstruments.codeProj_idem_support.{u_4, u_6} {k₁ : Type u_4} {n₁ : Type u_6} [Fintype k₁]
  [Fintype n₁] [DecidableEq k₁] (W : Matrix n₁ k₁ ℂ) (P : Matrix k₁ k₁ ℂ) (hW : W.conjTranspose * W = P)
  (hact : W * P = W) :
  ObeliskV3M.TransportAndInstruments.codeProj W * ObeliskV3M.TransportAndInstruments.codeProj W =
    ObeliskV3M.TransportAndInstruments.codeProj W
-/
#guard_msgs in
#check ObeliskV3M.TransportAndInstruments.codeProj_idem_support

/--
info: def ObeliskV3M.TransportAndInstruments.postState.{u_3, u_4, u_6} : {ι : Type u_3} →
  {k₁ : Type u_4} →
    {n₁ : Type u_6} →
      [Fintype ι] → [Fintype k₁] → Matrix n₁ k₁ ℂ → (ι → Matrix k₁ k₁ ℂ) → Matrix k₁ k₁ ℂ → Matrix n₁ n₁ ℂ :=
fun {ι : Type u_3} {k₁ : Type u_4} {n₁ : Type u_6} [Fintype ι] [Fintype k₁] (W : Matrix n₁ k₁ ℂ)
    (M : ι → Matrix k₁ k₁ ℂ) (ρ : Matrix k₁ k₁ ℂ) =>
  W * (ObeliskV3M.TransportAndInstruments.kraus M ρ).trace⁻¹ • ObeliskV3M.TransportAndInstruments.kraus M ρ *
    W.conjTranspose
-/
#guard_msgs in
#print ObeliskV3M.TransportAndInstruments.postState

/--
info: 'ObeliskV3M.TransportAndInstruments.post_decode' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3M.TransportAndInstruments.post_decode

/--
info: ObeliskV3M.TransportAndInstruments.post_decode.{u_3, u_4, u_6} {ι : Type u_3} {k₁ : Type u_4} {n₁ : Type u_6}
  [Fintype ι] [Fintype k₁] [Fintype n₁] [DecidableEq k₁] (W : Matrix n₁ k₁ ℂ) (hW : W.conjTranspose * W = 1)
  (M : ι → Matrix k₁ k₁ ℂ) (ρ : Matrix k₁ k₁ ℂ) :
  W.conjTranspose * ObeliskV3M.TransportAndInstruments.postState W M ρ * W =
    (ObeliskV3M.TransportAndInstruments.kraus M ρ).trace⁻¹ • ObeliskV3M.TransportAndInstruments.kraus M ρ
-/
#guard_msgs in
#check ObeliskV3M.TransportAndInstruments.post_decode

/--
info: 'ObeliskV3M.TransportAndInstruments.post_in_code' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3M.TransportAndInstruments.post_in_code

/--
info: ObeliskV3M.TransportAndInstruments.post_in_code.{u_3, u_4, u_6} {ι : Type u_3} {k₁ : Type u_4} {n₁ : Type u_6}
  [Fintype ι] [Fintype k₁] [Fintype n₁] [DecidableEq k₁] (W : Matrix n₁ k₁ ℂ) (hW : W.conjTranspose * W = 1)
  (M : ι → Matrix k₁ k₁ ℂ) (ρ : Matrix k₁ k₁ ℂ) :
  ObeliskV3M.TransportAndInstruments.codeProj W * ObeliskV3M.TransportAndInstruments.postState W M ρ *
      ObeliskV3M.TransportAndInstruments.codeProj W =
    ObeliskV3M.TransportAndInstruments.postState W M ρ
-/
#guard_msgs in
#check ObeliskV3M.TransportAndInstruments.post_in_code

/--
info: 'ObeliskV3M.TransportAndInstruments.post_trace' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3M.TransportAndInstruments.post_trace

/--
info: ObeliskV3M.TransportAndInstruments.post_trace.{u_3, u_4, u_6} {ι : Type u_3} {k₁ : Type u_4} {n₁ : Type u_6} [Fintype ι]
  [Fintype k₁] [Fintype n₁] [DecidableEq k₁] (W : Matrix n₁ k₁ ℂ) (hW : W.conjTranspose * W = 1)
  (M : ι → Matrix k₁ k₁ ℂ) (ρ : Matrix k₁ k₁ ℂ) (hp : (ObeliskV3M.TransportAndInstruments.kraus M ρ).trace ≠ 0) :
  (ObeliskV3M.TransportAndInstruments.postState W M ρ).trace = 1
-/
#guard_msgs in
#check ObeliskV3M.TransportAndInstruments.post_trace

/--
info: 'ObeliskV3M.TransportAndInstruments.kraus_posSemidef' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3M.TransportAndInstruments.kraus_posSemidef

/--
info: ObeliskV3M.TransportAndInstruments.kraus_posSemidef.{u_3, u_4, u_5} {ι : Type u_3} {k₁ : Type u_4} {k₂ : Type u_5}
  [Fintype ι] [Fintype k₁] [Fintype k₂] (M : ι → Matrix k₂ k₁ ℂ) {ρ : Matrix k₁ k₁ ℂ} (hρ : ρ.PosSemidef) :
  (ObeliskV3M.TransportAndInstruments.kraus M ρ).PosSemidef
-/
#guard_msgs in
#check ObeliskV3M.TransportAndInstruments.kraus_posSemidef

/--
info: 'ObeliskV3M.TransportAndInstruments.kraus_lift_complete' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3M.TransportAndInstruments.kraus_lift_complete

/--
info: ObeliskV3M.TransportAndInstruments.kraus_lift_complete.{u_3, u_4, u_6} {ι : Type u_3} {k₁ : Type u_4} {n₁ : Type u_6}
  [Fintype ι] [Fintype k₁] [Fintype n₁] [DecidableEq k₁] (W : Matrix n₁ k₁ ℂ) (hW : W.conjTranspose * W = 1)
  (M : ι → Matrix k₁ k₁ ℂ) (hM : ∑ α : ι, (M α).conjTranspose * M α = 1) :
  ∑ α : ι, (W * M α * W.conjTranspose).conjTranspose * (W * M α * W.conjTranspose) =
    ObeliskV3M.TransportAndInstruments.codeProj W
-/
#guard_msgs in
#check ObeliskV3M.TransportAndInstruments.kraus_lift_complete

/--
info: 'ObeliskV3M.TransportAndInstruments.kraus_trace' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3M.TransportAndInstruments.kraus_trace

/--
info: ObeliskV3M.TransportAndInstruments.kraus_trace.{u_3, u_4, u_5} {ι : Type u_3} {k₁ : Type u_4} {k₂ : Type u_5}
  [Fintype ι] [Fintype k₁] [Fintype k₂] [DecidableEq k₁] (M : ι → Matrix k₂ k₁ ℂ)
  (hM : ∑ α : ι, (M α).conjTranspose * M α = 1) (ρ : Matrix k₁ k₁ ℂ) :
  (ObeliskV3M.TransportAndInstruments.kraus M ρ).trace = ρ.trace
-/
#guard_msgs in
#check ObeliskV3M.TransportAndInstruments.kraus_trace

/--
info: def ObeliskV3M.TransportAndInstruments.channelLift.{u_4, u_5, u_6, u_7} : {k₁ : Type u_4} →
  {k₂ : Type u_5} →
    {n₁ : Type u_6} →
      {n₂ : Type u_7} →
        [Fintype k₂] →
          [Fintype n₁] →
            Matrix n₁ k₁ ℂ → Matrix n₂ k₂ ℂ → (Matrix k₁ k₁ ℂ → Matrix k₂ k₂ ℂ) → Matrix n₁ n₁ ℂ → Matrix n₂ n₂ ℂ :=
fun {k₁ : Type u_4} {k₂ : Type u_5} {n₁ : Type u_6} {n₂ : Type u_7} [Fintype k₂] [Fintype n₁] (W₁ : Matrix n₁ k₁ ℂ)
    (W₂ : Matrix n₂ k₂ ℂ) (E : Matrix k₁ k₁ ℂ → Matrix k₂ k₂ ℂ) (Ω : Matrix n₁ n₁ ℂ) =>
  W₂ * E (W₁.conjTranspose * Ω * W₁) * W₂.conjTranspose
-/
#guard_msgs in
#print ObeliskV3M.TransportAndInstruments.channelLift

/--
info: 'ObeliskV3M.TransportAndInstruments.channelLift_encode' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3M.TransportAndInstruments.channelLift_encode

/--
info: ObeliskV3M.TransportAndInstruments.channelLift_encode.{u_4, u_5, u_6, u_7} {k₁ : Type u_4} {k₂ : Type u_5}
  {n₁ : Type u_6} {n₂ : Type u_7} [Fintype k₁] [Fintype k₂] [Fintype n₁] [DecidableEq k₁] (W₁ : Matrix n₁ k₁ ℂ)
  (W₂ : Matrix n₂ k₂ ℂ) (hW₁ : W₁.conjTranspose * W₁ = 1) (E : Matrix k₁ k₁ ℂ → Matrix k₂ k₂ ℂ) (ρ : Matrix k₁ k₁ ℂ) :
  ObeliskV3M.TransportAndInstruments.channelLift W₁ W₂ E (W₁ * ρ * W₁.conjTranspose) = W₂ * E ρ * W₂.conjTranspose
-/
#guard_msgs in
#check ObeliskV3M.TransportAndInstruments.channelLift_encode

/--
info: 'ObeliskV3M.TransportAndInstruments.channelLift_decode' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3M.TransportAndInstruments.channelLift_decode

/--
info: ObeliskV3M.TransportAndInstruments.channelLift_decode.{u_4, u_5, u_6, u_7} {k₁ : Type u_4} {k₂ : Type u_5}
  {n₁ : Type u_6} {n₂ : Type u_7} [Fintype k₁] [Fintype k₂] [Fintype n₁] [Fintype n₂] [DecidableEq k₁] [DecidableEq k₂]
  (W₁ : Matrix n₁ k₁ ℂ) (W₂ : Matrix n₂ k₂ ℂ) (hW₁ : W₁.conjTranspose * W₁ = 1) (hW₂ : W₂.conjTranspose * W₂ = 1)
  (E : Matrix k₁ k₁ ℂ → Matrix k₂ k₂ ℂ) (ρ : Matrix k₁ k₁ ℂ) :
  W₂.conjTranspose * ObeliskV3M.TransportAndInstruments.channelLift W₁ W₂ E (W₁ * ρ * W₁.conjTranspose) * W₂ = E ρ
-/
#guard_msgs in
#check ObeliskV3M.TransportAndInstruments.channelLift_decode

/--
info: 'ObeliskV3M.TransportAndInstruments.channelLift_kraus' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3M.TransportAndInstruments.channelLift_kraus

/--
info: ObeliskV3M.TransportAndInstruments.channelLift_kraus.{u_3, u_4, u_5, u_6, u_7} {ι : Type u_3} {k₁ : Type u_4}
  {k₂ : Type u_5} {n₁ : Type u_6} {n₂ : Type u_7} [Fintype ι] [Fintype k₁] [Fintype k₂] [Fintype n₁] [DecidableEq k₁]
  (W₁ : Matrix n₁ k₁ ℂ) (W₂ : Matrix n₂ k₂ ℂ) (hW₁ : W₁.conjTranspose * W₁ = 1) (M : ι → Matrix k₂ k₁ ℂ)
  (ρ : Matrix k₁ k₁ ℂ) :
  ObeliskV3M.TransportAndInstruments.channelLift W₁ W₂ (ObeliskV3M.TransportAndInstruments.kraus M)
      (W₁ * ρ * W₁.conjTranspose) =
    ObeliskV3M.TransportAndInstruments.kraus (fun (α : ι) => W₂ * M α * W₁.conjTranspose) (W₁ * ρ * W₁.conjTranspose)
-/
#guard_msgs in
#check ObeliskV3M.TransportAndInstruments.channelLift_kraus

/--
info: 'ObeliskV3M.TransportAndInstruments.pairState_blocks' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3M.TransportAndInstruments.pairState_blocks

/--
info: ObeliskV3M.TransportAndInstruments.pairState_blocks.{u_1, u_2} {T : Type u_1} {m : Type u_2} [Fintype m] [DecidableEq m]
  (Q : Matrix T m ℂ) (R : Matrix m m ℂ) :
  ObeliskV3M.TransportAndInstruments.pairW Q * R * (ObeliskV3M.TransportAndInstruments.pairW Q).conjTranspose =
    Matrix.fromBlocks ((1 / 2) • (Q * R * Q.conjTranspose)) ((1 / 2) • (Q * R)) ((1 / 2) • (R * Q.conjTranspose))
      ((1 / 2) • R)
-/
#guard_msgs in
#check ObeliskV3M.TransportAndInstruments.pairState_blocks

/--
info: 'ObeliskV3M.TransportAndInstruments.interior_trace' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3M.TransportAndInstruments.interior_trace

/--
info: ObeliskV3M.TransportAndInstruments.interior_trace.{u_1, u_2} {T : Type u_1} {m : Type u_2} [Fintype T] [Fintype m]
  [DecidableEq m] (Q : Matrix T m ℂ) (hQ : Q.conjTranspose * Q = 1) (η : ℂ) (ρ : Matrix m m ℂ) :
  (ObeliskV3M.TransportAndInstruments.pairW Q * η • ρ *
          (ObeliskV3M.TransportAndInstruments.pairW Q).conjTranspose).toBlocks₁₁.trace =
    η / 2 * ρ.trace
-/
#guard_msgs in
#check ObeliskV3M.TransportAndInstruments.interior_trace

/--
info: 'ObeliskV3M.TransportAndInstruments.exterior_trace' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3M.TransportAndInstruments.exterior_trace

/--
info: ObeliskV3M.TransportAndInstruments.exterior_trace.{u_1, u_2} {T : Type u_1} {m : Type u_2} [Fintype m] [DecidableEq m]
  (Q : Matrix T m ℂ) (η : ℂ) (ρ : Matrix m m ℂ) :
  (ObeliskV3M.TransportAndInstruments.pairW Q * η • ρ *
          (ObeliskV3M.TransportAndInstruments.pairW Q).conjTranspose).toBlocks₂₂.trace =
    η / 2 * ρ.trace
-/
#guard_msgs in
#check ObeliskV3M.TransportAndInstruments.exterior_trace

/--
info: 'ObeliskV3M.TransportAndInstruments.trace_eq_blocks' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3M.TransportAndInstruments.trace_eq_blocks

/--
info: ObeliskV3M.TransportAndInstruments.trace_eq_blocks.{u_1, u_2} {T : Type u_1} {m : Type u_2} [Fintype T] [Fintype m]
  (Ω : Matrix (T ⊕ m) (T ⊕ m) ℂ) : Ω.trace = Ω.toBlocks₁₁.trace + Ω.toBlocks₂₂.trace
-/
#guard_msgs in
#check ObeliskV3M.TransportAndInstruments.trace_eq_blocks

/--
info: 'ObeliskV3M.TransportAndInstruments.joint_trace' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3M.TransportAndInstruments.joint_trace

/--
info: ObeliskV3M.TransportAndInstruments.joint_trace.{u_1, u_2} {T : Type u_1} {m : Type u_2} [Fintype T] [Fintype m]
  [DecidableEq m] (Q : Matrix T m ℂ) (hQ : Q.conjTranspose * Q = 1) (η : ℂ) (ρ : Matrix m m ℂ) :
  (ObeliskV3M.TransportAndInstruments.pairW Q * η • ρ *
        (ObeliskV3M.TransportAndInstruments.pairW Q).conjTranspose).trace =
    η * ρ.trace
-/
#guard_msgs in
#check ObeliskV3M.TransportAndInstruments.joint_trace

/--
info: def ObeliskV3M.TransportAndInstruments.effect.{u_4} : {k : Type u_4} → (k → ℂ) → Matrix k k ℂ :=
fun {k : Type u_4} (v : k → ℂ) => Matrix.vecMulVec v (star v)
-/
#guard_msgs in
#print ObeliskV3M.TransportAndInstruments.effect

/--
info: 'ObeliskV3M.TransportAndInstruments.effect_posSemidef' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3M.TransportAndInstruments.effect_posSemidef

/--
info: ObeliskV3M.TransportAndInstruments.effect_posSemidef.{u_4} {k : Type u_4} [Fintype k] (v : k → ℂ) :
  (ObeliskV3M.TransportAndInstruments.effect v).PosSemidef
-/
#guard_msgs in
#check ObeliskV3M.TransportAndInstruments.effect_posSemidef

/--
info: 'ObeliskV3M.TransportAndInstruments.trace_mul_effect' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3M.TransportAndInstruments.trace_mul_effect

/--
info: ObeliskV3M.TransportAndInstruments.trace_mul_effect.{u_4} {k : Type u_4} [Fintype k] (ρ : Matrix k k ℂ) (v : k → ℂ) :
  (ρ * ObeliskV3M.TransportAndInstruments.effect v).trace = star v ⬝ᵥ ρ.mulVec v
-/
#guard_msgs in
#check ObeliskV3M.TransportAndInstruments.trace_mul_effect

/--
info: 'ObeliskV3M.TransportAndInstruments.effect_prob_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3M.TransportAndInstruments.effect_prob_nonneg

/--
info: ObeliskV3M.TransportAndInstruments.effect_prob_nonneg.{u_4} {k : Type u_4} [Fintype k] {ρ : Matrix k k ℂ}
  (hρ : ρ.PosSemidef) (v : k → ℂ) : 0 ≤ (ρ * ObeliskV3M.TransportAndInstruments.effect v).trace
-/
#guard_msgs in
#check ObeliskV3M.TransportAndInstruments.effect_prob_nonneg

/--
info: 'ObeliskV3M.TransportAndInstruments.parseval_effects_sum' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3M.TransportAndInstruments.parseval_effects_sum

/--
info: ObeliskV3M.TransportAndInstruments.parseval_effects_sum.{u_3, u_4} {ι : Type u_3} {k : Type u_4} [Fintype ι]
  [DecidableEq k] (V : Matrix ι k ℂ) (hV : V.conjTranspose * V = 1) :
  ∑ i : ι, ObeliskV3M.TransportAndInstruments.effect (star (V i)) = 1
-/
#guard_msgs in
#check ObeliskV3M.TransportAndInstruments.parseval_effects_sum

/--
info: 'ObeliskV3M.TransportAndInstruments.parseval_probs_sum' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3M.TransportAndInstruments.parseval_probs_sum

/--
info: ObeliskV3M.TransportAndInstruments.parseval_probs_sum.{u_3, u_4} {ι : Type u_3} {k : Type u_4} [Fintype ι] [Fintype k]
  [DecidableEq k] (v : ι → k → ℂ) (hv : ∑ i : ι, ObeliskV3M.TransportAndInstruments.effect (v i) = 1)
  (ρ : Matrix k k ℂ) : ∑ i : ι, (ρ * ObeliskV3M.TransportAndInstruments.effect (v i)).trace = ρ.trace
-/
#guard_msgs in
#check ObeliskV3M.TransportAndInstruments.parseval_probs_sum

/--
info: 'ObeliskV3M.TransportAndInstruments.cell_effects_sum' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3M.TransportAndInstruments.cell_effects_sum

/--
info: ObeliskV3M.TransportAndInstruments.cell_effects_sum.{u_4} {k : Type u_4} [Fintype k] [DecidableEq k] (P : Matrix k k ℂ)
  (hH : P.conjTranspose = P) (hI : P * P = P) :
  ∑ i : k, ObeliskV3M.TransportAndInstruments.effect (P.mulVec (Pi.single i 1)) = P
-/
#guard_msgs in
#check ObeliskV3M.TransportAndInstruments.cell_effects_sum

/--
info: 'ObeliskV3M.TransportAndInstruments.cell_probs_sum' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3M.TransportAndInstruments.cell_probs_sum

/--
info: ObeliskV3M.TransportAndInstruments.cell_probs_sum.{u_4} {k : Type u_4} [Fintype k] [DecidableEq k] (P : Matrix k k ℂ)
  (hH : P.conjTranspose = P) (hI : P * P = P) (ρ : Matrix k k ℂ) (hρ : ρ * P = ρ) :
  ∑ i : k, (ρ * ObeliskV3M.TransportAndInstruments.effect (P.mulVec (Pi.single i 1))).trace = ρ.trace
-/
#guard_msgs in
#check ObeliskV3M.TransportAndInstruments.cell_probs_sum

/--
info: def ObeliskV3M.TransportAndInstruments.stochKraus.{u_3, u_4} : {o : Type u_3} →
  {n : Type u_4} → [DecidableEq o] → [DecidableEq n] → Matrix o n ℝ → o × n → Matrix o n ℂ :=
fun {o : Type u_3} {n : Type u_4} [DecidableEq o] [DecidableEq n] (Tm : Matrix o n ℝ) (x : o × n) =>
  (↑√(Tm x.1 x.2) : ℂ) • Matrix.single x.1 x.2 1
-/
#guard_msgs in
#print ObeliskV3M.TransportAndInstruments.stochKraus

/--
info: 'ObeliskV3M.TransportAndInstruments.stochKraus_conjTranspose' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3M.TransportAndInstruments.stochKraus_conjTranspose

/--
info: ObeliskV3M.TransportAndInstruments.stochKraus_conjTranspose.{u_3, u_4} {o : Type u_3} {n : Type u_4} [DecidableEq o]
  [DecidableEq n] (Tm : Matrix o n ℝ) (x : o × n) :
  (ObeliskV3M.TransportAndInstruments.stochKraus Tm x).conjTranspose = (↑√(Tm x.1 x.2) : ℂ) • Matrix.single x.2 x.1 1
-/
#guard_msgs in
#check ObeliskV3M.TransportAndInstruments.stochKraus_conjTranspose

/--
info: 'ObeliskV3M.TransportAndInstruments.sqrt_mul_self_complex' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3M.TransportAndInstruments.sqrt_mul_self_complex

/--
info: ObeliskV3M.TransportAndInstruments.sqrt_mul_self_complex {t : ℝ} (ht : 0 ≤ t) : (↑√t : ℂ) * (↑√t : ℂ) = (↑t : ℂ)
-/
#guard_msgs in
#check ObeliskV3M.TransportAndInstruments.sqrt_mul_self_complex

/--
info: 'ObeliskV3M.TransportAndInstruments.stochKraus_complete' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3M.TransportAndInstruments.stochKraus_complete

/--
info: ObeliskV3M.TransportAndInstruments.stochKraus_complete.{u_3, u_4} {o : Type u_3} {n : Type u_4} [Fintype o] [Fintype n]
  [DecidableEq o] [DecidableEq n] (Tm : Matrix o n ℝ) (hT : ∀ (i : o) (j : n), 0 ≤ Tm i j)
  (hcol : ∀ (j : n), ∑ i : o, Tm i j = 1) :
  ∑ x : o × n,
      (ObeliskV3M.TransportAndInstruments.stochKraus Tm x).conjTranspose *
        ObeliskV3M.TransportAndInstruments.stochKraus Tm x =
    1
-/
#guard_msgs in
#check ObeliskV3M.TransportAndInstruments.stochKraus_complete

/--
info: 'ObeliskV3M.TransportAndInstruments.stochKraus_diagonal' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3M.TransportAndInstruments.stochKraus_diagonal

/--
info: ObeliskV3M.TransportAndInstruments.stochKraus_diagonal.{u_3, u_4} {o : Type u_3} {n : Type u_4} [Fintype o] [Fintype n]
  [DecidableEq o] [DecidableEq n] (Tm : Matrix o n ℝ) (hT : ∀ (i : o) (j : n), 0 ≤ Tm i j) (p : n → ℝ) :
  ObeliskV3M.TransportAndInstruments.kraus (ObeliskV3M.TransportAndInstruments.stochKraus Tm)
      (Matrix.diagonal fun (j : n) => (↑(p j) : ℂ)) =
    Matrix.diagonal fun (i : o) => (↑(Tm.mulVec p i) : ℂ)
-/
#guard_msgs in
#check ObeliskV3M.TransportAndInstruments.stochKraus_diagonal

/--
info: 'ObeliskV3M.TransportAndInstruments.transfer_gram' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3M.TransportAndInstruments.transfer_gram

/--
info: ObeliskV3M.TransportAndInstruments.transfer_gram.{u_3, u_4, u_5} {n : Type u_3} {k₁ : Type u_4} {k₂ : Type u_5}
  [Fintype n] [Fintype k₂] [DecidableEq n] [DecidableEq k₁] [DecidableEq k₂] (Fo : Matrix n k₁ ℂ) (Fn : Matrix n k₂ ℂ)
  (ho : Fo.conjTranspose * Fo = 1) (hn : Fn.conjTranspose * Fn = 1) :
  1 - (Fn.conjTranspose * Fo).conjTranspose * (Fn.conjTranspose * Fo) =
    ((1 - Fn * Fn.conjTranspose) * Fo).conjTranspose * ((1 - Fn * Fn.conjTranspose) * Fo)
-/
#guard_msgs in
#check ObeliskV3M.TransportAndInstruments.transfer_gram

/--
info: 'ObeliskV3M.TransportAndInstruments.transfer_contraction' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3M.TransportAndInstruments.transfer_contraction

/--
info: ObeliskV3M.TransportAndInstruments.transfer_contraction.{u_3, u_4, u_5} {n : Type u_3} {k₁ : Type u_4} {k₂ : Type u_5}
  [Fintype n] [Fintype k₁] [Fintype k₂] [DecidableEq n] [DecidableEq k₁] [DecidableEq k₂] (Fo : Matrix n k₁ ℂ)
  (Fn : Matrix n k₂ ℂ) (ho : Fo.conjTranspose * Fo = 1) (hn : Fn.conjTranspose * Fn = 1) :
  (1 - (Fn.conjTranspose * Fo).conjTranspose * (Fn.conjTranspose * Fo)).PosSemidef
-/
#guard_msgs in
#check ObeliskV3M.TransportAndInstruments.transfer_contraction

/--
info: 'ObeliskV3M.TransportAndInstruments.transfer_contraction_on_support' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3M.TransportAndInstruments.transfer_contraction_on_support

/--
info: ObeliskV3M.TransportAndInstruments.transfer_contraction_on_support.{u_3, u_4, u_5} {n : Type u_3} {k₁ : Type u_4}
  {k₂ : Type u_5} [Fintype n] [Fintype k₁] [Fintype k₂] [DecidableEq n] [DecidableEq k₁] [DecidableEq k₂]
  (Fo : Matrix n k₁ ℂ) (Fn : Matrix n k₂ ℂ) (Po : Matrix k₁ k₁ ℂ) (Pn : Matrix k₂ k₂ ℂ)
  (ho : Fo.conjTranspose * Fo = Po) (hn : Fn.conjTranspose * Fn = Pn) (hactn : Fn * Pn = Fn) :
  (Po - (Fn.conjTranspose * Fo).conjTranspose * (Fn.conjTranspose * Fo)).PosSemidef
-/
#guard_msgs in
#check ObeliskV3M.TransportAndInstruments.transfer_contraction_on_support

/--
info: 'ObeliskV3M.TransportAndInstruments.retained_add_erasure' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3M.TransportAndInstruments.retained_add_erasure

/--
info: ObeliskV3M.TransportAndInstruments.retained_add_erasure.{u_4, u_5} {k₁ : Type u_4} {k₂ : Type u_5} [Fintype k₁]
  [Fintype k₂] [DecidableEq k₁] (Tm : Matrix k₂ k₁ ℂ) (ρ : Matrix k₁ k₁ ℂ) :
  (Tm * ρ * Tm.conjTranspose).trace + ((1 - Tm.conjTranspose * Tm) * ρ).trace = ρ.trace
-/
#guard_msgs in
#check ObeliskV3M.TransportAndInstruments.retained_add_erasure

/--
info: 'ObeliskV3M.TransportAndInstruments.erasure_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3M.TransportAndInstruments.erasure_nonneg

/--
info: ObeliskV3M.TransportAndInstruments.erasure_nonneg.{u_3, u_4, u_5} {n : Type u_3} {k₁ : Type u_4} {k₂ : Type u_5}
  [Fintype n] [Fintype k₁] [Fintype k₂] [DecidableEq n] [DecidableEq k₁] [DecidableEq k₂] (Fo : Matrix n k₁ ℂ)
  (Fn : Matrix n k₂ ℂ) (ho : Fo.conjTranspose * Fo = 1) (hn : Fn.conjTranspose * Fn = 1) {ρ : Matrix k₁ k₁ ℂ}
  (hρ : ρ.PosSemidef) : 0 ≤ ((1 - (Fn.conjTranspose * Fo).conjTranspose * (Fn.conjTranspose * Fo)) * ρ).trace
-/
#guard_msgs in
#check ObeliskV3M.TransportAndInstruments.erasure_nonneg

/--
info: 'ObeliskV3M.TransportAndInstruments.retained_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3M.TransportAndInstruments.retained_le

/--
info: ObeliskV3M.TransportAndInstruments.retained_le.{u_3, u_4, u_5} {n : Type u_3} {k₁ : Type u_4} {k₂ : Type u_5}
  [Fintype n] [Fintype k₁] [Fintype k₂] [DecidableEq n] [DecidableEq k₁] [DecidableEq k₂] (Fo : Matrix n k₁ ℂ)
  (Fn : Matrix n k₂ ℂ) (ho : Fo.conjTranspose * Fo = 1) (hn : Fn.conjTranspose * Fn = 1) {ρ : Matrix k₁ k₁ ℂ}
  (hρ : ρ.PosSemidef) : (Fn.conjTranspose * Fo * ρ * (Fn.conjTranspose * Fo).conjTranspose).trace ≤ ρ.trace
-/
#guard_msgs in
#check ObeliskV3M.TransportAndInstruments.retained_le

/--
info: 'ObeliskV3M.TransportAndInstruments.transfer_self' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV3M.TransportAndInstruments.transfer_self

/--
info: ObeliskV3M.TransportAndInstruments.transfer_self.{u_3, u_4} {n : Type u_3} {k₁ : Type u_4} [Fintype n] [Fintype k₁]
  [DecidableEq k₁] (Fo : Matrix n k₁ ℂ) (ho : Fo.conjTranspose * Fo = 1) :
  1 - (Fo.conjTranspose * Fo).conjTranspose * (Fo.conjTranspose * Fo) = 0
-/
#guard_msgs in
#check ObeliskV3M.TransportAndInstruments.transfer_self
