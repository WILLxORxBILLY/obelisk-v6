import ObeliskV6.Analysis.Memory.MemoryKinds

/-! # Guard entries for `ObeliskV6.Analysis.Memory.MemoryKinds`. See `Guardrails.lean` for the rules. -/

set_option pp.funBinderTypes true
set_option pp.coercions.types true

/-! ## ObeliskV6.Analysis.Memory.MemoryKinds — `ObeliskV6/Analysis/Memory/MemoryKinds.lean` -/

/--
info: 'ObeliskV6.Analysis.Memory.MemoryKinds.bits_needed' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Memory.MemoryKinds.bits_needed

/--
info: ObeliskV6.Analysis.Memory.MemoryKinds.bits_needed (n b : ℕ) (f : Fin n → Fin (2 ^ b)) (hf : Function.Injective f) :
  n ≤ 2 ^ b
-/
#guard_msgs in
#check ObeliskV6.Analysis.Memory.MemoryKinds.bits_needed

/--
info: 'ObeliskV6.Analysis.Memory.MemoryKinds.support_one' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Memory.MemoryKinds.support_one

/--
info: ObeliskV6.Analysis.Memory.MemoryKinds.support_one {k : ℕ} (p f : Fin k → ℝ) (hp : ∀ (x : Fin k), 0 ≤ p x)
  (hs : ∑ x : Fin k, p x = 1) (hf : ∀ (x : Fin k), f x ≤ 1) (h : ∑ x : Fin k, p x * f x = 1) (x : Fin k)
  (hx : 0 < p x) : f x = 1
-/
#guard_msgs in
#check ObeliskV6.Analysis.Memory.MemoryKinds.support_one

/--
info: 'ObeliskV6.Analysis.Memory.MemoryKinds.support_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Memory.MemoryKinds.support_zero

/--
info: ObeliskV6.Analysis.Memory.MemoryKinds.support_zero {k : ℕ} (p f : Fin k → ℝ) (hp : ∀ (x : Fin k), 0 ≤ p x)
  (hf : ∀ (x : Fin k), 0 ≤ f x) (h : ∑ x : Fin k, p x * f x = 0) (x : Fin k) (hx : 0 < p x) : f x = 0
-/
#guard_msgs in
#check ObeliskV6.Analysis.Memory.MemoryKinds.support_zero

/--
info: 'ObeliskV6.Analysis.Memory.MemoryKinds.classical_ge' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Memory.MemoryKinds.classical_ge

/--
info: ObeliskV6.Analysis.Memory.MemoryKinds.classical_ge {k : ℕ} (n : ℕ) (P : Fin n → Fin k → ℝ)
  (hp : ∀ (i : Fin n) (x : Fin k), 0 ≤ P i x) (hs : ∀ (i : Fin n), ∑ x : Fin k, P i x = 1)
  (hsep :
    ∀ (i j : Fin n),
      i ≠ j →
        ∃ (f : Fin k → ℝ),
          (∀ (x : Fin k), 0 ≤ f x ∧ f x ≤ 1) ∧ ∑ x : Fin k, P i x * f x = 1 ∧ ∑ x : Fin k, P j x * f x = 0) :
  n ≤ k
-/
#guard_msgs in
#check ObeliskV6.Analysis.Memory.MemoryKinds.classical_ge

/--
info: 'ObeliskV6.Analysis.Memory.MemoryKinds.quantum_ge' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Memory.MemoryKinds.quantum_ge

/--
info: ObeliskV6.Analysis.Memory.MemoryKinds.quantum_ge {d n : ℕ} (ρ : Fin n → Matrix (Fin d) (Fin d) ℂ)
  (hH : ∀ (i : Fin n), (ρ i).IsHermitian) (hne : ∀ (i : Fin n), ρ i ≠ 0)
  (horth : ∀ (i j : Fin n), i ≠ j → ρ i * ρ j = 0) : n ≤ d
-/
#guard_msgs in
#check ObeliskV6.Analysis.Memory.MemoryKinds.quantum_ge

/--
info: def ObeliskV6.Analysis.Memory.MemoryKinds.approval : Obelisk.Readings.Dynamics.Interface.Component (Fin 2 × Fin 3)
  (Fin 4) Bool :=
{ allowed := fun (x : Fin 2 × Fin 3) (x_1 : Fin 4) => true,
  upd := fun (s : Fin 2 × Fin 3) (a : Fin 4) =>
    match a with
    | 0 => (0, s.2)
    | 1 => (1, s.2)
    | 2 => (s.1, if s.1 = 0 then 1 else 2)
    | 3 => (s.1, 0),
  out := fun (s : Fin 2 × Fin 3) => (↑s.2 : ℕ) == (↑s.1 : ℕ) + 1 }
-/
#guard_msgs in
#print ObeliskV6.Analysis.Memory.MemoryKinds.approval

/--
info: def ObeliskV6.Analysis.Memory.MemoryKinds.tests : List (List (Fin 4)) :=
[[], [0], [1], [2], [2, 0]]
-/
#guard_msgs in
#print ObeliskV6.Analysis.Memory.MemoryKinds.tests

/--
info: 'ObeliskV6.Analysis.Memory.MemoryKinds.separated' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Memory.MemoryKinds.separated

/--
info: ObeliskV6.Analysis.Memory.MemoryKinds.separated (s t : Fin 2 × Fin 3) :
  s ≠ t →
    ∃ w ∈ ObeliskV6.Analysis.Memory.MemoryKinds.tests,
      ObeliskV6.Analysis.Memory.MemoryKinds.approval.out (ObeliskV6.Analysis.Memory.MemoryKinds.approval.run s w) ≠
        ObeliskV6.Analysis.Memory.MemoryKinds.approval.out (ObeliskV6.Analysis.Memory.MemoryKinds.approval.run t w)
-/
#guard_msgs in
#check ObeliskV6.Analysis.Memory.MemoryKinds.separated

/--
info: 'ObeliskV6.Analysis.Memory.MemoryKinds.approval_index' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Memory.MemoryKinds.approval_index

/--
info: ObeliskV6.Analysis.Memory.MemoryKinds.approval_index (s t : Fin 2 × Fin 3)
  (h : ObeliskV6.Analysis.Memory.MemoryKinds.approval.Equiv s t) : s = t
-/
#guard_msgs in
#check ObeliskV6.Analysis.Memory.MemoryKinds.approval_index

/--
info: 'ObeliskV6.Analysis.Memory.MemoryKinds.approval_bits' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Memory.MemoryKinds.approval_bits

/--
info: ObeliskV6.Analysis.Memory.MemoryKinds.approval_bits (b : ℕ) (h : 6 ≤ 2 ^ b) : 3 ≤ b
-/
#guard_msgs in
#check ObeliskV6.Analysis.Memory.MemoryKinds.approval_bits

/--
info: 'ObeliskV6.Analysis.Memory.MemoryKinds.boolean_fails' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Memory.MemoryKinds.boolean_fails

/--
info: ObeliskV6.Analysis.Memory.MemoryKinds.boolean_fails :
  ObeliskV6.Analysis.Memory.MemoryKinds.approval.out (0, 2) =
      ObeliskV6.Analysis.Memory.MemoryKinds.approval.out (0, 0) ∧
    ObeliskV6.Analysis.Memory.MemoryKinds.approval.out (ObeliskV6.Analysis.Memory.MemoryKinds.approval.run (0, 2) [1]) ≠
      ObeliskV6.Analysis.Memory.MemoryKinds.approval.out (ObeliskV6.Analysis.Memory.MemoryKinds.approval.run (0, 0) [1])
-/
#guard_msgs in
#check ObeliskV6.Analysis.Memory.MemoryKinds.boolean_fails

/--
info: def ObeliskV6.Analysis.Memory.MemoryKinds.f : Fin 2 × Fin 3 → List (Fin 4) → ℚ :=
fun (s : Fin 2 × Fin 3) (w : List (Fin 4)) =>
  if
      ObeliskV6.Analysis.Memory.MemoryKinds.approval.out (ObeliskV6.Analysis.Memory.MemoryKinds.approval.run s w) =
        true then
    1
  else 0
-/
#guard_msgs in
#print ObeliskV6.Analysis.Memory.MemoryKinds.f

/--
info: 'ObeliskV6.Analysis.Memory.MemoryKinds.hankel_relation' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Memory.MemoryKinds.hankel_relation

/--
info: ObeliskV6.Analysis.Memory.MemoryKinds.hankel_relation (w : List (Fin 4)) :
  2 * ObeliskV6.Analysis.Memory.MemoryKinds.f (0, 0) w - ObeliskV6.Analysis.Memory.MemoryKinds.f (0, 1) w -
            ObeliskV6.Analysis.Memory.MemoryKinds.f (0, 2) w -
          2 * ObeliskV6.Analysis.Memory.MemoryKinds.f (1, 0) w +
        ObeliskV6.Analysis.Memory.MemoryKinds.f (1, 1) w +
      ObeliskV6.Analysis.Memory.MemoryKinds.f (1, 2) w =
    0
-/
#guard_msgs in
#check ObeliskV6.Analysis.Memory.MemoryKinds.hankel_relation

/--
info: 'ObeliskV6.Analysis.Memory.MemoryKinds.hankel_rank_five' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Memory.MemoryKinds.hankel_rank_five

/--
info: ObeliskV6.Analysis.Memory.MemoryKinds.hankel_rank_five (c : Fin 2 × Fin 3 → ℚ)
  (h : ∀ (w : List (Fin 4)), ∑ s : Fin 2 × Fin 3, c s * ObeliskV6.Analysis.Memory.MemoryKinds.f s w = 0) :
  ∃ (l : ℚ), c (0, 0) = 2 * l ∧ c (0, 1) = -l ∧ c (0, 2) = -l ∧ c (1, 0) = -2 * l ∧ c (1, 1) = l ∧ c (1, 2) = l
-/
#guard_msgs in
#check ObeliskV6.Analysis.Memory.MemoryKinds.hankel_rank_five
