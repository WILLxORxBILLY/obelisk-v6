import ObeliskV6.Analysis.Memory.HadamardRounding

/-! # Guard entries for `ObeliskV6.Analysis.Memory.HadamardRounding`. See `Guardrails.lean` for the rules. -/

set_option pp.funBinderTypes true
set_option pp.coercions.types true

/-! ## ObeliskV6.Analysis.Memory.HadamardRounding — `ObeliskV6/Analysis/Memory/HadamardRounding.lean` -/

/--
info: def ObeliskV6.Analysis.Memory.HadamardRounding.HoldsAt : {n k : ℕ} → ℝ → (Fin k → Fin n → ℝ) → Prop :=
fun {n k : ℕ} (l : ℝ) (V : Fin k → Fin n → ℝ) =>
  (∀ (j : Fin k) (i : Fin n), |V j i| ≤ 1) ∧
    ∀ (i : Fin n) (s : ℝ),
      s = 1 ∨ s = -1 →
        ∃ (w : Fin k → ℝ),
          (∀ (j : Fin k), 0 ≤ w j) ∧
            ∑ j : Fin k, w j = 1 ∧ ∀ (m : Fin n), ∑ j : Fin k, w j * V j m = if m = i then s * l else 0
-/
#guard_msgs in
#print ObeliskV6.Analysis.Memory.HadamardRounding.HoldsAt

/--
info: 'ObeliskV6.Analysis.Memory.HadamardRounding.holdsAt_one_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Memory.HadamardRounding.holdsAt_one_iff

/--
info: ObeliskV6.Analysis.Memory.HadamardRounding.holdsAt_one_iff {n k : ℕ} (V : Fin k → Fin n → ℝ) :
  ObeliskV6.Analysis.Memory.HadamardRounding.HoldsAt 1 V ↔ ObeliskV6.Analysis.Memory.HadamardStates.HoldsFull V
-/
#guard_msgs in
#check ObeliskV6.Analysis.Memory.HadamardRounding.holdsAt_one_iff

/--
info: def ObeliskV6.Analysis.Memory.HadamardRounding.signMatrix : {n : ℕ} →
  (Fin (n + 1) → Fin n → ℝ) → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
fun {n : ℕ} (V : Fin (n + 1) → Fin n → ℝ) =>
  (Matrix.of : (Fin (n + 1) → Fin (n + 1) → ℝ) → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) fun (j c : Fin (n + 1)) =>
    Fin.cons 1 (fun (k : Fin n) => (V j k).sign) c
-/
#guard_msgs in
#print ObeliskV6.Analysis.Memory.HadamardRounding.signMatrix

/--
info: 'ObeliskV6.Analysis.Memory.HadamardRounding.mem_hull_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Memory.HadamardRounding.mem_hull_iff

/--
info: ObeliskV6.Analysis.Memory.HadamardRounding.mem_hull_iff.{u_1, u_2} {ι : Type u_1} {E : Type u_2} [Fintype ι]
  [AddCommGroup E] [Module ℝ E] (v : ι → E) (x : E) :
  x ∈ (convexHull ℝ : Set E → Set E) (Set.range v) ↔
    ∃ (w : ι → ℝ), (∀ (i : ι), 0 ≤ w i) ∧ ∑ i : ι, w i = 1 ∧ ∑ i : ι, w i • v i = x
-/
#guard_msgs in
#check ObeliskV6.Analysis.Memory.HadamardRounding.mem_hull_iff

/--
info: def ObeliskV6.Analysis.Memory.HadamardRounding.HullBetween : {n k : ℕ} → ℝ → (Fin k → Fin n → ℝ) → Prop :=
fun {n k : ℕ} (l : ℝ) (V : Fin k → Fin n → ℝ) =>
  (∀ (x : Fin n → ℝ), ∑ i : Fin n, |x i| ≤ l → x ∈ (convexHull ℝ : Set (Fin n → ℝ) → Set (Fin n → ℝ)) (Set.range V)) ∧
    (convexHull ℝ : Set (Fin n → ℝ) → Set (Fin n → ℝ)) (Set.range V) ⊆ {x : Fin n → ℝ | ∀ (i : Fin n), |x i| ≤ 1}
-/
#guard_msgs in
#print ObeliskV6.Analysis.Memory.HadamardRounding.HullBetween

/--
info: 'ObeliskV6.Analysis.Memory.HadamardRounding.holdsAt_of_hull' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Memory.HadamardRounding.holdsAt_of_hull

/--
info: ObeliskV6.Analysis.Memory.HadamardRounding.holdsAt_of_hull {n k : ℕ} {l : ℝ} (hl : 0 ≤ l) {V : Fin k → Fin n → ℝ}
  (h : ObeliskV6.Analysis.Memory.HadamardRounding.HullBetween l V) :
  ObeliskV6.Analysis.Memory.HadamardRounding.HoldsAt l V
-/
#guard_msgs in
#check ObeliskV6.Analysis.Memory.HadamardRounding.holdsAt_of_hull

/--
info: 'ObeliskV6.Analysis.Memory.HadamardRounding.int_sum_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Memory.HadamardRounding.int_sum_zero

/--
info: ObeliskV6.Analysis.Memory.HadamardRounding.int_sum_zero {m : ℕ} (n l ε : ℝ) (α r : Fin m → ℝ) (c : Fin m → ℤ)
  (hl : 0 < l) (hn : 0 ≤ n) (hα : ∀ (j : Fin m), (n + l) * α j = l + r j) (hr : ∀ (j : Fin m), 0 ≤ r j)
  (hrs : ∑ j : Fin m, r j ≤ ε) (hc : ∀ (j : Fin m), |c j| ≤ 1) (hE : |∑ j : Fin m, α j * (↑(c j) : ℝ)| ≤ ε)
  (hε : (n + l + 1) * ε < l) : ∑ j : Fin m, c j = 0
-/
#guard_msgs in
#check ObeliskV6.Analysis.Memory.HadamardRounding.int_sum_zero

/--
info: def ObeliskV6.Analysis.Memory.HadamardRounding.sg : ℝ → ℤ :=
fun (x : ℝ) => if 0 < x then 1 else -1
-/
#guard_msgs in
#print ObeliskV6.Analysis.Memory.HadamardRounding.sg

/--
info: 'ObeliskV6.Analysis.Memory.HadamardRounding.sign_eq_sg' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Memory.HadamardRounding.sign_eq_sg

/--
info: ObeliskV6.Analysis.Memory.HadamardRounding.sign_eq_sg {x : ℝ} (hx : x ≠ 0) :
  x.sign = (↑(ObeliskV6.Analysis.Memory.HadamardRounding.sg x) : ℝ)
-/
#guard_msgs in
#check ObeliskV6.Analysis.Memory.HadamardRounding.sign_eq_sg

/--
info: 'ObeliskV6.Analysis.Memory.HadamardRounding.sg_abs' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Memory.HadamardRounding.sg_abs

/--
info: ObeliskV6.Analysis.Memory.HadamardRounding.sg_abs (x : ℝ) : |ObeliskV6.Analysis.Memory.HadamardRounding.sg x| ≤ 1
-/
#guard_msgs in
#check ObeliskV6.Analysis.Memory.HadamardRounding.sg_abs

/--
info: 'ObeliskV6.Analysis.Memory.HadamardRounding.sg_sq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Memory.HadamardRounding.sg_sq

/--
info: ObeliskV6.Analysis.Memory.HadamardRounding.sg_sq (x : ℝ) :
  (↑(ObeliskV6.Analysis.Memory.HadamardRounding.sg x) : ℝ) * (↑(ObeliskV6.Analysis.Memory.HadamardRounding.sg x) : ℝ) =
    1
-/
#guard_msgs in
#check ObeliskV6.Analysis.Memory.HadamardRounding.sg_sq

/--
info: 'ObeliskV6.Analysis.Memory.HadamardRounding.sg_mul_self' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Memory.HadamardRounding.sg_mul_self

/--
info: ObeliskV6.Analysis.Memory.HadamardRounding.sg_mul_self {x : ℝ} (hx : x ≠ 0) :
  (↑(ObeliskV6.Analysis.Memory.HadamardRounding.sg x) : ℝ) * x = |x|
-/
#guard_msgs in
#check ObeliskV6.Analysis.Memory.HadamardRounding.sg_mul_self

/--
info: 'ObeliskV6.Analysis.Memory.HadamardRounding.rounding' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Memory.HadamardRounding.rounding

/--
info: ObeliskV6.Analysis.Memory.HadamardRounding.rounding {n : ℕ} (hn : 1 ≤ n) {l : ℝ} (hl : 1 - 1 / ((↑n : ℝ) + 1) ^ 2 ≤ l)
  {V : Fin (n + 1) → Fin n → ℝ} (hV : ObeliskV6.Analysis.Memory.HadamardRounding.HoldsAt l V) :
  (∀ (j : Fin (n + 1)) (k : Fin n), V j k ≠ 0) ∧
    (ObeliskV6.Analysis.Memory.HadamardRounding.signMatrix V).transpose *
        ObeliskV6.Analysis.Memory.HadamardRounding.signMatrix V =
      (↑(n + 1) : ℝ) • 1
-/
#guard_msgs in
#check ObeliskV6.Analysis.Memory.HadamardRounding.rounding

/--
info: 'ObeliskV6.Analysis.Memory.HadamardRounding.rounding_isHadamard' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Memory.HadamardRounding.rounding_isHadamard

/--
info: ObeliskV6.Analysis.Memory.HadamardRounding.rounding_isHadamard {n : ℕ} (hn : 1 ≤ n) {l : ℝ}
  (hl : 1 - 1 / ((↑n : ℝ) + 1) ^ 2 ≤ l) {V : Fin (n + 1) → Fin n → ℝ}
  (hV : ObeliskV6.Analysis.Memory.HadamardRounding.HoldsAt l V) :
  ObeliskV6.Analysis.Memory.HadamardStates.IsHadamard (ObeliskV6.Analysis.Memory.HadamardRounding.signMatrix V)
-/
#guard_msgs in
#check ObeliskV6.Analysis.Memory.HadamardRounding.rounding_isHadamard

/--
info: 'ObeliskV6.Analysis.Memory.HadamardRounding.rounding_hull' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Memory.HadamardRounding.rounding_hull

/--
info: ObeliskV6.Analysis.Memory.HadamardRounding.rounding_hull {n : ℕ} (hn : 1 ≤ n) {l : ℝ}
  (hl : 1 - 1 / ((↑n : ℝ) + 1) ^ 2 ≤ l) {V : Fin (n + 1) → Fin n → ℝ}
  (hV : ObeliskV6.Analysis.Memory.HadamardRounding.HullBetween l V) :
  (∀ (j : Fin (n + 1)) (k : Fin n), V j k ≠ 0) ∧
    (ObeliskV6.Analysis.Memory.HadamardRounding.signMatrix V).transpose *
        ObeliskV6.Analysis.Memory.HadamardRounding.signMatrix V =
      (↑(n + 1) : ℝ) • 1
-/
#guard_msgs in
#check ObeliskV6.Analysis.Memory.HadamardRounding.rounding_hull

/--
info: 'ObeliskV6.Analysis.Memory.HadamardRounding.no_odd_near_full' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Memory.HadamardRounding.no_odd_near_full

/--
info: ObeliskV6.Analysis.Memory.HadamardRounding.no_odd_near_full (t : ℕ) (ht : 1 ≤ t) {l : ℝ}
  (hl : 1 - 1 / ((↑(2 * t) : ℝ) + 1) ^ 2 ≤ l) (V : Fin (2 * t + 1) → Fin (2 * t) → ℝ) :
  ¬ObeliskV6.Analysis.Memory.HadamardRounding.HoldsAt l V
-/
#guard_msgs in
#check ObeliskV6.Analysis.Memory.HadamardRounding.no_odd_near_full
