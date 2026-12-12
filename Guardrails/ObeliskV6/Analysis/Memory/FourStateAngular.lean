import ObeliskV6.Analysis.Memory.FourStateAngular

/-! # Guard entries for `ObeliskV6.Analysis.Memory.FourStateAngular`. See `Guardrails.lean` for the rules. -/

set_option pp.funBinderTypes true
set_option pp.coercions.types true

/-! ## ObeliskV6.Analysis.Memory.FourStateAngular — `ObeliskV6/Analysis/Memory/FourStateAngular.lean` -/

/--
info: 'ObeliskV6.Analysis.Memory.FourStateAngular.matching' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Memory.FourStateAngular.matching

/--
info: ObeliskV6.Analysis.Memory.FourStateAngular.matching (θ φ : ℤ → ℝ) (ht : ∀ (i : ℤ), θ (i + 4) = θ i + 2 * Real.pi)
  (hp : ∀ (i : ℤ), φ (i + 4) = φ i + 2 * Real.pi) (htg : ∀ (i : ℤ), θ (i + 1) - θ i ≤ 5 * Real.pi / 9)
  (hpg : ∀ (i : ℤ), φ (i + 1) - φ i ≤ 5 * Real.pi / 9) :
  ∃ (k : ℤ),
    have e := fun (i : Fin 4) => θ (↑(↑i : ℕ) : ℤ) + φ (k - (↑(↑i : ℕ) : ℤ)) - Real.pi / 6;
    |∑ i : Fin 4, e i| ≤ Real.pi ∧ ∀ (i j : Fin 4), e i - e j ≤ 2 * Real.pi / 9
-/
#guard_msgs in
#check ObeliskV6.Analysis.Memory.FourStateAngular.matching

/--
info: 'ObeliskV6.Analysis.Memory.FourStateAngular.eight_cosines' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Memory.FourStateAngular.eight_cosines

/--
info: ObeliskV6.Analysis.Memory.FourStateAngular.eight_cosines (x y : Fin 4 → ℝ) (hx : ∀ (i : Fin 4), |x i| ≤ Real.pi / 2)
  (hy : ∀ (i : Fin 4), |y i| ≤ Real.pi / 2) (hsum : ∑ i : Fin 4, (x i + y i) = 2 * Real.pi) :
  ∏ i : Fin 4, Real.cos (x i) * Real.cos (y i) ≤ 1 / 16
-/
#guard_msgs in
#check ObeliskV6.Analysis.Memory.FourStateAngular.eight_cosines

/--
info: 'ObeliskV6.Analysis.Memory.FourStateAngular.incidence_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Memory.FourStateAngular.incidence_bound

/--
info: ObeliskV6.Analysis.Memory.FourStateAngular.incidence_bound (r p x y : Fin 4 → ℝ) (σ : Equiv.Perm (Fin 4))
  (hr : ∀ (i : Fin 4), 0 ≤ r i) (hp : ∀ (i : Fin 4), 0 ≤ p i) (hx : ∀ (i : Fin 4), |x i| ≤ Real.pi / 2)
  (hy : ∀ (i : Fin 4), |y i| ≤ Real.pi / 2) (hsum : ∑ i : Fin 4, (x i + y i) = 2 * Real.pi)
  (h₁ : ∀ (i : Fin 4), r i * p i * Real.cos (x i) = 1)
  (h₂ : ∀ (i : Fin 4), r ((σ : Fin 4 → Fin 4) i) * p i * Real.cos (y i) = 1) : 4 ≤ ∏ i : Fin 4, r i * p i
-/
#guard_msgs in
#check ObeliskV6.Analysis.Memory.FourStateAngular.incidence_bound

/--
info: def ObeliskV6.Analysis.Memory.FourStateAngular.gain : ℝ → ℝ :=
fun (x : ℝ) => max (Real.cos (x - Real.pi / 6)) (Real.cos (x + Real.pi / 6))
-/
#guard_msgs in
#print ObeliskV6.Analysis.Memory.FourStateAngular.gain

/--
info: 'ObeliskV6.Analysis.Memory.FourStateAngular.gain_neg' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Memory.FourStateAngular.gain_neg

/--
info: ObeliskV6.Analysis.Memory.FourStateAngular.gain_neg (x : ℝ) :
  ObeliskV6.Analysis.Memory.FourStateAngular.gain (-x) = ObeliskV6.Analysis.Memory.FourStateAngular.gain x
-/
#guard_msgs in
#check ObeliskV6.Analysis.Memory.FourStateAngular.gain_neg

/--
info: 'ObeliskV6.Analysis.Memory.FourStateAngular.angular_product' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Memory.FourStateAngular.angular_product

/--
info: ObeliskV6.Analysis.Memory.FourStateAngular.angular_product (e : Fin 4 → ℝ) (hs : |∑ i : Fin 4, e i| ≤ Real.pi)
  (hd : ∀ (i j : Fin 4), e i - e j ≤ 2 * Real.pi / 9) :
  (∀ (i : Fin 4), 0 ≤ ObeliskV6.Analysis.Memory.FourStateAngular.gain (e i)) ∧
    9 / 16 ≤ ∏ i : Fin 4, ObeliskV6.Analysis.Memory.FourStateAngular.gain (e i)
-/
#guard_msgs in
#check ObeliskV6.Analysis.Memory.FourStateAngular.angular_product

/--
info: 'ObeliskV6.Analysis.Memory.FourStateAngular.matched_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Memory.FourStateAngular.matched_bound

/--
info: ObeliskV6.Analysis.Memory.FourStateAngular.matched_bound {a : ℝ} (ha : 0 ≤ a) (w e : Fin 4 → ℝ)
  (hw : ∀ (i : Fin 4), 0 ≤ w i) (hprod : 4 ≤ ∏ i : Fin 4, w i) (hs : |∑ i : Fin 4, e i| ≤ Real.pi)
  (hd : ∀ (i j : Fin 4), e i - e j ≤ 2 * Real.pi / 9)
  (htest : ∀ (i : Fin 4), a * w i * ObeliskV6.Analysis.Memory.FourStateAngular.gain (e i) ≤ 1) : 3 * a ^ 2 ≤ 2
-/
#guard_msgs in
#check ObeliskV6.Analysis.Memory.FourStateAngular.matched_bound

/--
info: 'ObeliskV6.Analysis.Memory.FourStateAngular.angular_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Memory.FourStateAngular.angular_bound

/--
info: ObeliskV6.Analysis.Memory.FourStateAngular.angular_bound {a : ℝ} (ha : 0 ≤ a) (θ φ : ℤ → ℝ) (r p x y : Fin 4 → ℝ)
  (σ : Equiv.Perm (Fin 4)) (ht : ∀ (i : ℤ), θ (i + 4) = θ i + 2 * Real.pi)
  (hp : ∀ (i : ℤ), φ (i + 4) = φ i + 2 * Real.pi) (hθ : ∀ (i : ℤ), θ (i + 1) - θ i ≤ 5 * Real.pi / 9)
  (hφ : ∀ (i : ℤ), φ (i + 1) - φ i ≤ 5 * Real.pi / 9) (hr : ∀ (i : Fin 4), 0 ≤ r i) (hp₀ : ∀ (i : Fin 4), 0 ≤ p i)
  (hx : ∀ (i : Fin 4), |x i| ≤ Real.pi / 2) (hy : ∀ (i : Fin 4), |y i| ≤ Real.pi / 2)
  (hsum : ∑ i : Fin 4, (x i + y i) = 2 * Real.pi) (h₁ : ∀ (i : Fin 4), r i * p i * Real.cos (x i) = 1)
  (h₂ : ∀ (i : Fin 4), r ((σ : Fin 4 → Fin 4) i) * p i * Real.cos (y i) = 1)
  (tests :
    ∀ (i : Fin 4) (j : ℤ),
      have s := θ (↑(↑i : ℕ) : ℤ) + φ j;
      have b := a * (r i * p (↑j : Fin 4));
      b * Real.cos s ≤ 1 ∧ b * Real.cos (s - Real.pi / 3) ≤ 1) :
  3 * a ^ 2 ≤ 2
-/
#guard_msgs in
#check ObeliskV6.Analysis.Memory.FourStateAngular.angular_bound
