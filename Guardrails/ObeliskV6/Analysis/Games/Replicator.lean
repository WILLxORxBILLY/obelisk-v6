import ObeliskV6.Analysis.Games.Replicator

/-! # Guard entries for `ObeliskV6.Analysis.Games.Replicator`. See `Guardrails.lean` for the rules. -/

set_option pp.funBinderTypes true
set_option pp.coercions.types true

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
