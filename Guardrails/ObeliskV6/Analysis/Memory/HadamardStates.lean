import ObeliskV6.Analysis.Memory.HadamardStates

/-! # Guard entries for `ObeliskV6.Analysis.Memory.HadamardStates`. See `Guardrails.lean` for the rules. -/

set_option pp.funBinderTypes true
set_option pp.coercions.types true

/-! ## ObeliskV6.Analysis.Memory.HadamardStates — `ObeliskV6/Analysis/Memory/HadamardStates.lean` -/

/--
info: def ObeliskV6.Analysis.Memory.HadamardStates.HoldsFull : {n k : ℕ} → (Fin k → Fin n → ℝ) → Prop :=
fun {n k : ℕ} (V : Fin k → Fin n → ℝ) =>
  (∀ (j : Fin k) (i : Fin n), |V j i| ≤ 1) ∧
    ∀ (i : Fin n) (s : ℝ),
      s = 1 ∨ s = -1 →
        ∃ (w : Fin k → ℝ),
          (∀ (j : Fin k), 0 ≤ w j) ∧
            ∑ j : Fin k, w j = 1 ∧ ∀ (m : Fin n), ∑ j : Fin k, w j * V j m = if m = i then s else 0
-/
#guard_msgs in
#print ObeliskV6.Analysis.Memory.HadamardStates.HoldsFull

/--
info: def ObeliskV6.Analysis.Memory.HadamardStates.IsHadamard : {m : ℕ} → Matrix (Fin m) (Fin m) ℝ → Prop :=
fun {m : ℕ} (H : Matrix (Fin m) (Fin m) ℝ) => (∀ (i j : Fin m), H i j = 1 ∨ H i j = -1) ∧ H * H.transpose = (↑m : ℝ) • 1
-/
#guard_msgs in
#print ObeliskV6.Analysis.Memory.HadamardStates.IsHadamard

/--
info: 'ObeliskV6.Analysis.Memory.HadamardStates.transpose_mul_self' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Memory.HadamardStates.transpose_mul_self

/--
info: ObeliskV6.Analysis.Memory.HadamardStates.transpose_mul_self {m : ℕ} {H : Matrix (Fin m) (Fin m) ℝ}
  (hH : ObeliskV6.Analysis.Memory.HadamardStates.IsHadamard H) : H.transpose * H = (↑m : ℝ) • 1
-/
#guard_msgs in
#check ObeliskV6.Analysis.Memory.HadamardStates.transpose_mul_self

/--
info: 'ObeliskV6.Analysis.Memory.HadamardStates.holds_of_hadamard' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Memory.HadamardStates.holds_of_hadamard

/--
info: ObeliskV6.Analysis.Memory.HadamardStates.holds_of_hadamard {n : ℕ} {H : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
  (hH : ObeliskV6.Analysis.Memory.HadamardStates.IsHadamard H) :
  ObeliskV6.Analysis.Memory.HadamardStates.HoldsFull fun (j : Fin (n + 1)) (k : Fin n) => H j 0 * H j k.succ
-/
#guard_msgs in
#check ObeliskV6.Analysis.Memory.HadamardStates.holds_of_hadamard

/--
info: def ObeliskV6.Analysis.Memory.HadamardStates.resp : {n k : ℕ} →
  (Fin k → Fin n → ℝ) → (Fin k → ℝ) →ₗ[ℝ] (Fin n → ℝ) × ℝ :=
fun {n k : ℕ} (V : Fin k → Fin n → ℝ) =>
  { toFun := fun (w : Fin k → ℝ) => (fun (m : Fin n) => ∑ j : Fin k, w j * V j m, ∑ j : Fin k, w j), map_add' := ⋯,
    map_smul' := ⋯ }
-/
#guard_msgs in
#print ObeliskV6.Analysis.Memory.HadamardStates.resp

/--
info: 'ObeliskV6.Analysis.Memory.HadamardStates.resp_apply' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Memory.HadamardStates.resp_apply

/--
info: ObeliskV6.Analysis.Memory.HadamardStates.resp_apply {n k : ℕ} (V : Fin k → Fin n → ℝ) (w : Fin k → ℝ) :
  (ObeliskV6.Analysis.Memory.HadamardStates.resp V : (Fin k → ℝ) → (Fin n → ℝ) × ℝ) w =
    (fun (m : Fin n) => ∑ j : Fin k, w j * V j m, ∑ j : Fin k, w j)
-/
#guard_msgs in
#check ObeliskV6.Analysis.Memory.HadamardStates.resp_apply

/--
info: 'ObeliskV6.Analysis.Memory.HadamardStates.hadamard_of_holds' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Memory.HadamardStates.hadamard_of_holds

/--
info: ObeliskV6.Analysis.Memory.HadamardStates.hadamard_of_holds {n : ℕ} {V : Fin (n + 1) → Fin n → ℝ}
  (hV : ObeliskV6.Analysis.Memory.HadamardStates.HoldsFull V) :
  ∃ (H : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ), ObeliskV6.Analysis.Memory.HadamardStates.IsHadamard H
-/
#guard_msgs in
#check ObeliskV6.Analysis.Memory.HadamardStates.hadamard_of_holds

/--
info: 'ObeliskV6.Analysis.Memory.HadamardStates.states_iff_hadamard' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Memory.HadamardStates.states_iff_hadamard

/--
info: ObeliskV6.Analysis.Memory.HadamardStates.states_iff_hadamard (n : ℕ) :
  (∃ (V : Fin (n + 1) → Fin n → ℝ), ObeliskV6.Analysis.Memory.HadamardStates.HoldsFull V) ↔
    ∃ (H : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ), ObeliskV6.Analysis.Memory.HadamardStates.IsHadamard H
-/
#guard_msgs in
#check ObeliskV6.Analysis.Memory.HadamardStates.states_iff_hadamard

/--
info: 'ObeliskV6.Analysis.Memory.HadamardStates.no_hadamard_odd' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Memory.HadamardStates.no_hadamard_odd

/--
info: ObeliskV6.Analysis.Memory.HadamardStates.no_hadamard_odd (r : ℕ) (hr : 1 ≤ r)
  (H : Matrix (Fin (2 * r + 1)) (Fin (2 * r + 1)) ℝ) : ¬ObeliskV6.Analysis.Memory.HadamardStates.IsHadamard H
-/
#guard_msgs in
#check ObeliskV6.Analysis.Memory.HadamardStates.no_hadamard_odd

/--
info: 'ObeliskV6.Analysis.Memory.HadamardStates.even_needs_more' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Memory.HadamardStates.even_needs_more

/--
info: ObeliskV6.Analysis.Memory.HadamardStates.even_needs_more (r : ℕ) (hr : 1 ≤ r) (V : Fin (2 * r + 1) → Fin (2 * r) → ℝ) :
  ¬ObeliskV6.Analysis.Memory.HadamardStates.HoldsFull V
-/
#guard_msgs in
#check ObeliskV6.Analysis.Memory.HadamardStates.even_needs_more
