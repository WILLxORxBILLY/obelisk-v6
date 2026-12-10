import ObeliskV6.Analysis.Bethe

/-! # Guard entries for `ObeliskV6.Analysis.Bethe`. See `Guardrails.lean` for the rules. -/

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
