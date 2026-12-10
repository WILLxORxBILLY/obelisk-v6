import ObeliskV6.Analysis.BetheCycle

/-! # Guard entries for `ObeliskV6.Analysis.BetheCycle`. See `Guardrails.lean` for the rules. -/

set_option pp.funBinderTypes true
set_option pp.coercions.types true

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
