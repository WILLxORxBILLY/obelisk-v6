import ObeliskV6.Analysis.Memory.HadamardStatesZeroMod4

/-! # Guard entries for `ObeliskV6.Analysis.Memory.HadamardStatesZeroMod4`. See `Guardrails.lean` for the rules. -/

set_option pp.funBinderTypes true
set_option pp.coercions.types true

/-! ## ObeliskV6.Analysis.Memory.HadamardStatesZeroMod4 — `ObeliskV6/Analysis/Memory/HadamardStatesZeroMod4.lean` -/

/--
info: def ObeliskV6.Analysis.Memory.HadamardStatesZeroMod4.addAxis : {n k : ℕ} →
  (Fin k → Fin n → ℝ) → Fin (k + 2) → Fin (n + 1) → ℝ :=
fun {n k : ℕ} (V : Fin k → Fin n → ℝ) =>
  Fin.snoc (Fin.snoc (fun (j : Fin k) => Fin.cons 0 (V j)) (Fin.cons 1 0)) (Fin.cons (-1) 0)
-/
#guard_msgs in
#print ObeliskV6.Analysis.Memory.HadamardStatesZeroMod4.addAxis

/--
info: 'ObeliskV6.Analysis.Memory.HadamardStatesZeroMod4.sum_two' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Memory.HadamardStatesZeroMod4.sum_two

/--
info: ObeliskV6.Analysis.Memory.HadamardStatesZeroMod4.sum_two {k : ℕ} (f : Fin (k + 2) → ℝ) :
  ∑ j : Fin (k + 2), f j = ∑ j : Fin k, f j.castSucc.castSucc + f (Fin.last k).castSucc + f (Fin.last (k + 1))
-/
#guard_msgs in
#check ObeliskV6.Analysis.Memory.HadamardStatesZeroMod4.sum_two

/--
info: 'ObeliskV6.Analysis.Memory.HadamardStatesZeroMod4.holds_addAxis' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Memory.HadamardStatesZeroMod4.holds_addAxis

/--
info: ObeliskV6.Analysis.Memory.HadamardStatesZeroMod4.holds_addAxis {n k : ℕ} {V : Fin k → Fin n → ℝ}
  (hV : ObeliskV6.Analysis.Memory.HadamardStates.HoldsFull V) :
  ObeliskV6.Analysis.Memory.HadamardStates.HoldsFull (ObeliskV6.Analysis.Memory.HadamardStatesZeroMod4.addAxis V)
-/
#guard_msgs in
#check ObeliskV6.Analysis.Memory.HadamardStatesZeroMod4.holds_addAxis

/--
info: 'ObeliskV6.Analysis.Memory.HadamardStatesZeroMod4.holds_of_hadamard_addAxis' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Memory.HadamardStatesZeroMod4.holds_of_hadamard_addAxis

/--
info: ObeliskV6.Analysis.Memory.HadamardStatesZeroMod4.holds_of_hadamard_addAxis {r : ℕ}
  {H : Matrix (Fin (r + 1)) (Fin (r + 1)) ℝ} (hH : ObeliskV6.Analysis.Memory.HadamardStates.IsHadamard H) :
  ObeliskV6.Analysis.Memory.HadamardStates.HoldsFull
    (ObeliskV6.Analysis.Memory.HadamardStatesZeroMod4.addAxis fun (j : Fin (r + 1)) (k : Fin r) => H j 0 * H j k.succ)
-/
#guard_msgs in
#check ObeliskV6.Analysis.Memory.HadamardStatesZeroMod4.holds_of_hadamard_addAxis

/--
info: 'ObeliskV6.Analysis.Memory.HadamardStatesZeroMod4.even_needs_more'' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Memory.HadamardStatesZeroMod4.even_needs_more'

/--
info: ObeliskV6.Analysis.Memory.HadamardStatesZeroMod4.even_needs_more' {n : ℕ} (he : Even n) (h2 : 2 ≤ n)
  (V : Fin (n + 1) → Fin n → ℝ) : ¬ObeliskV6.Analysis.Memory.HadamardStates.HoldsFull V
-/
#guard_msgs in
#check ObeliskV6.Analysis.Memory.HadamardStatesZeroMod4.even_needs_more'

/--
info: 'ObeliskV6.Analysis.Memory.HadamardStatesZeroMod4.zero_mod_four' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Memory.HadamardStatesZeroMod4.zero_mod_four

/--
info: ObeliskV6.Analysis.Memory.HadamardStatesZeroMod4.zero_mod_four (t : ℕ) (ht : 1 ≤ t)
  (H : Matrix (Fin (4 * t)) (Fin (4 * t)) ℝ) (hH : ObeliskV6.Analysis.Memory.HadamardStates.IsHadamard H) :
  (∃ (V : Fin (4 * t + 2) → Fin (4 * t) → ℝ), ObeliskV6.Analysis.Memory.HadamardStates.HoldsFull V) ∧
    ∀ (V : Fin (4 * t + 1) → Fin (4 * t) → ℝ), ¬ObeliskV6.Analysis.Memory.HadamardStates.HoldsFull V
-/
#guard_msgs in
#check ObeliskV6.Analysis.Memory.HadamardStatesZeroMod4.zero_mod_four

/--
info: def ObeliskV6.Analysis.Memory.HadamardStatesZeroMod4.pairUp : {n k : ℕ} →
  (Fin (k + 1) → Fin n → ℝ) → Fin (k + 4) → Fin (n + 2) → ℝ :=
fun {n k : ℕ} (V : Fin (k + 1) → Fin n → ℝ) =>
  have pt := fun (a b : ℝ) (y : Fin n → ℝ) => Fin.cons a (Fin.cons b y);
  have w := V (Fin.last k);
  Fin.snoc
    (Fin.snoc (Fin.snoc (Fin.snoc (fun (j : Fin k) => pt 0 0 (V j.castSucc)) (pt 1 (-1) (-w))) (pt (-1) (-1) w))
      (pt 1 1 w))
    (pt (-1) 1 (-w))
-/
#guard_msgs in
#print ObeliskV6.Analysis.Memory.HadamardStatesZeroMod4.pairUp

/--
info: 'ObeliskV6.Analysis.Memory.HadamardStatesZeroMod4.sum_four' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Memory.HadamardStatesZeroMod4.sum_four

/--
info: ObeliskV6.Analysis.Memory.HadamardStatesZeroMod4.sum_four {k : ℕ} (f : Fin (k + 4) → ℝ) :
  ∑ j : Fin (k + 4), f j =
    ∑ j : Fin k, f j.castSucc.castSucc.castSucc.castSucc + f (Fin.last k).castSucc.castSucc.castSucc +
          f (Fin.last (k + 1)).castSucc.castSucc +
        f (Fin.last (k + 2)).castSucc +
      f (Fin.last (k + 3))
-/
#guard_msgs in
#check ObeliskV6.Analysis.Memory.HadamardStatesZeroMod4.sum_four

/--
info: def ObeliskV6.Analysis.Memory.HadamardStatesZeroMod4.w4 : {k : ℕ} → (Fin k → ℝ) → ℝ → ℝ → ℝ → ℝ → Fin (k + 4) → ℝ :=
fun {k : ℕ} (f : Fin k → ℝ) (a b c d : ℝ) => Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc f a) b) c) d
-/
#guard_msgs in
#print ObeliskV6.Analysis.Memory.HadamardStatesZeroMod4.w4

/--
info: 'ObeliskV6.Analysis.Memory.HadamardStatesZeroMod4.holds_pairUp' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Memory.HadamardStatesZeroMod4.holds_pairUp

/--
info: ObeliskV6.Analysis.Memory.HadamardStatesZeroMod4.holds_pairUp {n k : ℕ} {V : Fin (k + 1) → Fin n → ℝ}
  (hV : ObeliskV6.Analysis.Memory.HadamardStates.HoldsFull V) :
  ObeliskV6.Analysis.Memory.HadamardStates.HoldsFull (ObeliskV6.Analysis.Memory.HadamardStatesZeroMod4.pairUp V)
-/
#guard_msgs in
#check ObeliskV6.Analysis.Memory.HadamardStatesZeroMod4.holds_pairUp

/--
info: 'ObeliskV6.Analysis.Memory.HadamardStatesZeroMod4.holds_of_hadamard_pairUp' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Memory.HadamardStatesZeroMod4.holds_of_hadamard_pairUp

/--
info: ObeliskV6.Analysis.Memory.HadamardStatesZeroMod4.holds_of_hadamard_pairUp {m : ℕ}
  {H : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ} (hH : ObeliskV6.Analysis.Memory.HadamardStates.IsHadamard H) :
  ObeliskV6.Analysis.Memory.HadamardStates.HoldsFull
    (ObeliskV6.Analysis.Memory.HadamardStatesZeroMod4.pairUp fun (j : Fin (m + 1)) (k : Fin m) => H j 0 * H j k.succ)
-/
#guard_msgs in
#check ObeliskV6.Analysis.Memory.HadamardStatesZeroMod4.holds_of_hadamard_pairUp

/--
info: 'ObeliskV6.Analysis.Memory.HadamardStatesZeroMod4.no_hadamard_two_mod_four' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Memory.HadamardStatesZeroMod4.no_hadamard_two_mod_four

/--
info: ObeliskV6.Analysis.Memory.HadamardStatesZeroMod4.no_hadamard_two_mod_four (r : ℕ) (hr : 1 ≤ r)
  (H : Matrix (Fin (4 * r + 2)) (Fin (4 * r + 2)) ℝ) : ¬ObeliskV6.Analysis.Memory.HadamardStates.IsHadamard H
-/
#guard_msgs in
#check ObeliskV6.Analysis.Memory.HadamardStatesZeroMod4.no_hadamard_two_mod_four

/--
info: 'ObeliskV6.Analysis.Memory.HadamardStatesZeroMod4.one_mod_four' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Memory.HadamardStatesZeroMod4.one_mod_four

/--
info: ObeliskV6.Analysis.Memory.HadamardStatesZeroMod4.one_mod_four (t : ℕ) (ht : 1 ≤ t)
  (H : Matrix (Fin (4 * t)) (Fin (4 * t)) ℝ) (hH : ObeliskV6.Analysis.Memory.HadamardStates.IsHadamard H) :
  (∃ (V : Fin (4 * t + 3) → Fin (4 * t + 1) → ℝ), ObeliskV6.Analysis.Memory.HadamardStates.HoldsFull V) ∧
    ∀ (V : Fin (4 * t + 2) → Fin (4 * t + 1) → ℝ), ¬ObeliskV6.Analysis.Memory.HadamardStates.HoldsFull V
-/
#guard_msgs in
#check ObeliskV6.Analysis.Memory.HadamardStatesZeroMod4.one_mod_four
