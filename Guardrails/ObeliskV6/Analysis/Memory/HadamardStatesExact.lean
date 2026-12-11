import ObeliskV6.Analysis.Memory.HadamardStatesExact

/-! # Guard entries for `ObeliskV6.Analysis.Memory.HadamardStatesExact`. See `Guardrails.lean` for the rules. -/

set_option pp.funBinderTypes true
set_option pp.coercions.types true

/-! ## ObeliskV6.Analysis.Memory.HadamardStatesExact — `ObeliskV6/Analysis/Memory/HadamardStatesExact.lean` -/

/--
info: 'ObeliskV6.Analysis.Memory.HadamardStatesExact.holds_succ' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Memory.HadamardStatesExact.holds_succ

/--
info: ObeliskV6.Analysis.Memory.HadamardStatesExact.holds_succ {n k : ℕ} (hn : 1 ≤ n) {V : Fin k → Fin n → ℝ}
  (hV : ObeliskV6.Analysis.Memory.HadamardStates.HoldsFull V) :
  ∃ (V' : Fin (k + 1) → Fin n → ℝ), ObeliskV6.Analysis.Memory.HadamardStates.HoldsFull V'
-/
#guard_msgs in
#check ObeliskV6.Analysis.Memory.HadamardStatesExact.holds_succ

/--
info: 'ObeliskV6.Analysis.Memory.HadamardStatesExact.holds_mono' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Memory.HadamardStatesExact.holds_mono

/--
info: ObeliskV6.Analysis.Memory.HadamardStatesExact.holds_mono {n k k' : ℕ} (hn : 1 ≤ n) (hk : k ≤ k') {V : Fin k → Fin n → ℝ}
  (hV : ObeliskV6.Analysis.Memory.HadamardStates.HoldsFull V) :
  ∃ (V' : Fin k' → Fin n → ℝ), ObeliskV6.Analysis.Memory.HadamardStates.HoldsFull V'
-/
#guard_msgs in
#check ObeliskV6.Analysis.Memory.HadamardStatesExact.holds_mono

/--
info: 'ObeliskV6.Analysis.Memory.HadamardStatesExact.holds_dropLast' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Memory.HadamardStatesExact.holds_dropLast

/--
info: ObeliskV6.Analysis.Memory.HadamardStatesExact.holds_dropLast {n k : ℕ} {V : Fin k → Fin (n + 1) → ℝ}
  (hV : ObeliskV6.Analysis.Memory.HadamardStates.HoldsFull V) :
  ObeliskV6.Analysis.Memory.HadamardStates.HoldsFull fun (j : Fin k) (m : Fin n) => V j m.castSucc
-/
#guard_msgs in
#check ObeliskV6.Analysis.Memory.HadamardStatesExact.holds_dropLast

/--
info: 'ObeliskV6.Analysis.Memory.HadamardStatesExact.not_holds_of_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Memory.HadamardStatesExact.not_holds_of_le

/--
info: ObeliskV6.Analysis.Memory.HadamardStatesExact.not_holds_of_le {n k : ℕ} (hn : 1 ≤ n) (hk : k ≤ n)
  (V : Fin k → Fin n → ℝ) : ¬ObeliskV6.Analysis.Memory.HadamardStates.HoldsFull V
-/
#guard_msgs in
#check ObeliskV6.Analysis.Memory.HadamardStatesExact.not_holds_of_le

/--
info: 'ObeliskV6.Analysis.Memory.HadamardStatesExact.holds_iff_of_two' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Memory.HadamardStatesExact.holds_iff_of_two

/--
info: ObeliskV6.Analysis.Memory.HadamardStatesExact.holds_iff_of_two {n : ℕ} (hn : 1 ≤ n)
  (hup : ∃ (V : Fin (n + 2) → Fin n → ℝ), ObeliskV6.Analysis.Memory.HadamardStates.HoldsFull V)
  (hlow : ∀ (V : Fin (n + 1) → Fin n → ℝ), ¬ObeliskV6.Analysis.Memory.HadamardStates.HoldsFull V) (k : ℕ) :
  (∃ (V : Fin k → Fin n → ℝ), ObeliskV6.Analysis.Memory.HadamardStates.HoldsFull V) ↔ n + 2 ≤ k
-/
#guard_msgs in
#check ObeliskV6.Analysis.Memory.HadamardStatesExact.holds_iff_of_two

/--
info: 'ObeliskV6.Analysis.Memory.HadamardStatesExact.holds_iff_of_hadamard' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Memory.HadamardStatesExact.holds_iff_of_hadamard

/--
info: ObeliskV6.Analysis.Memory.HadamardStatesExact.holds_iff_of_hadamard {n : ℕ} (hn : 1 ≤ n)
  (H : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) (hH : ObeliskV6.Analysis.Memory.HadamardStates.IsHadamard H) (k : ℕ) :
  (∃ (V : Fin k → Fin n → ℝ), ObeliskV6.Analysis.Memory.HadamardStates.HoldsFull V) ↔ n + 1 ≤ k
-/
#guard_msgs in
#check ObeliskV6.Analysis.Memory.HadamardStatesExact.holds_iff_of_hadamard

/--
info: 'ObeliskV6.Analysis.Memory.HadamardStatesExact.exact_zero_mod_four' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Memory.HadamardStatesExact.exact_zero_mod_four

/--
info: ObeliskV6.Analysis.Memory.HadamardStatesExact.exact_zero_mod_four (t : ℕ) (ht : 1 ≤ t)
  (H : Matrix (Fin (4 * t)) (Fin (4 * t)) ℝ) (hH : ObeliskV6.Analysis.Memory.HadamardStates.IsHadamard H) (k : ℕ) :
  (∃ (V : Fin k → Fin (4 * t) → ℝ), ObeliskV6.Analysis.Memory.HadamardStates.HoldsFull V) ↔ 4 * t + 2 ≤ k
-/
#guard_msgs in
#check ObeliskV6.Analysis.Memory.HadamardStatesExact.exact_zero_mod_four

/--
info: 'ObeliskV6.Analysis.Memory.HadamardStatesExact.exact_one_mod_four' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Memory.HadamardStatesExact.exact_one_mod_four

/--
info: ObeliskV6.Analysis.Memory.HadamardStatesExact.exact_one_mod_four (t : ℕ) (ht : 1 ≤ t)
  (H : Matrix (Fin (4 * t)) (Fin (4 * t)) ℝ) (hH : ObeliskV6.Analysis.Memory.HadamardStates.IsHadamard H) (k : ℕ) :
  (∃ (V : Fin k → Fin (4 * t + 1) → ℝ), ObeliskV6.Analysis.Memory.HadamardStates.HoldsFull V) ↔ 4 * t + 3 ≤ k
-/
#guard_msgs in
#check ObeliskV6.Analysis.Memory.HadamardStatesExact.exact_one_mod_four

/--
info: 'ObeliskV6.Analysis.Memory.HadamardStatesExact.exact_two_mod_four' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Memory.HadamardStatesExact.exact_two_mod_four

/--
info: ObeliskV6.Analysis.Memory.HadamardStatesExact.exact_two_mod_four (t : ℕ)
  (H : Matrix (Fin (4 * t + 4)) (Fin (4 * t + 4)) ℝ) (hH : ObeliskV6.Analysis.Memory.HadamardStates.IsHadamard H)
  (k : ℕ) : (∃ (V : Fin k → Fin (4 * t + 2) → ℝ), ObeliskV6.Analysis.Memory.HadamardStates.HoldsFull V) ↔ 4 * t + 4 ≤ k
-/
#guard_msgs in
#check ObeliskV6.Analysis.Memory.HadamardStatesExact.exact_two_mod_four
