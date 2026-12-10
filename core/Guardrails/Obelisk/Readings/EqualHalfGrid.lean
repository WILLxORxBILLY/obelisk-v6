import Obelisk.Readings.EqualHalfGrid

/-! # Guard entries for `Obelisk.Readings.EqualHalfGrid`. See `Guardrails.lean` for the rules. -/

set_option pp.funBinderTypes true
set_option pp.coercions.types true

/-! ## `Obelisk/Readings/EqualHalfGrid.lean` -/

/--
info: def Obelisk.EqualHalfGrid.q : Nat → Rat :=
fun (i : Nat) => 1 / (2 * (↑i : Rat) + 1)
-/
#guard_msgs in
#print Obelisk.EqualHalfGrid.q

/--
info: 'Obelisk.EqualHalfGrid.q_diff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.EqualHalfGrid.q_diff

/--
info: Obelisk.EqualHalfGrid.q_diff (i : Nat) :
  (Obelisk.EqualHalfGrid.q (i + 1) - Obelisk.EqualHalfGrid.q i) * ((2 * (↑i : Rat) + 1) * (2 * (↑i : Rat) + 3)) = -2
-/
#guard_msgs in
#check Obelisk.EqualHalfGrid.q_diff

/--
info: 'Obelisk.EqualHalfGrid.strict_slope' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.EqualHalfGrid.strict_slope

/--
info: Obelisk.EqualHalfGrid.strict_slope {i j : Nat} (h : i < j) :
  Obelisk.EqualHalfGrid.q (i + 1) - Obelisk.EqualHalfGrid.q i <
    Obelisk.EqualHalfGrid.q (j + 1) - Obelisk.EqualHalfGrid.q j
-/
#guard_msgs in
#check Obelisk.EqualHalfGrid.strict_slope

/--
info: def Obelisk.EqualHalfGrid.atGrid : (n : Nat) → Nat → Fin (n + 1) :=
fun (n k : Nat) => ⟨min (k - 1) n, ⋯⟩
-/
#guard_msgs in
#print Obelisk.EqualHalfGrid.atGrid

/--
info: def Obelisk.EqualHalfGrid.g : {n : Nat} → Obelisk.FoldPattern n → Nat → Nat → Rat :=
fun {n : Nat} (f : Obelisk.FoldPattern n) (i j : Nat) =>
  f (Obelisk.EqualHalfGrid.atGrid n i) (Obelisk.EqualHalfGrid.atGrid n j)
-/
#guard_msgs in
#print Obelisk.EqualHalfGrid.g

/--
info: def Obelisk.EqualHalfGrid.w : Nat → Rat :=
fun (i : Nat) => Obelisk.EqualHalfGrid.q (i - 1)
-/
#guard_msgs in
#print Obelisk.EqualHalfGrid.w

/--
info: def Obelisk.EqualHalfGrid.t : Nat → Rat :=
fun (i : Nat) => Obelisk.EqualHalfGrid.w (i + 1) - Obelisk.EqualHalfGrid.w i
-/
#guard_msgs in
#print Obelisk.EqualHalfGrid.t

/--
info: def Obelisk.EqualHalfGrid.x : {n : Nat} → Obelisk.FoldPattern n → Nat → Nat → Rat :=
fun {n : Nat} (f : Obelisk.FoldPattern n) (i j : Nat) =>
  Obelisk.EqualHalfGrid.g f (i + 1) (j + 1) - Obelisk.EqualHalfGrid.g f i (j + 1) -
      Obelisk.EqualHalfGrid.g f (i + 1) j +
    Obelisk.EqualHalfGrid.g f i j
-/
#guard_msgs in
#print Obelisk.EqualHalfGrid.x

/--
info: def Obelisk.EqualHalfGrid.d : {n : Nat} → Obelisk.FoldPattern n → Nat → Rat :=
fun {n : Nat} (f : Obelisk.FoldPattern n) (i : Nat) =>
  Obelisk.EqualHalfGrid.g f i (i + 1) - Obelisk.EqualHalfGrid.g f i i
-/
#guard_msgs in
#print Obelisk.EqualHalfGrid.d

/--
info: 'Obelisk.EqualHalfGrid.atNext' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.EqualHalfGrid.atNext

/--
info: Obelisk.EqualHalfGrid.atNext {n i : Nat} (hi : 1 ≤ i) (hb : i ≤ n + 1) :
  Obelisk.foldNext (Obelisk.EqualHalfGrid.atGrid n i) = Obelisk.EqualHalfGrid.atGrid n (i + 1)
-/
#guard_msgs in
#check Obelisk.EqualHalfGrid.atNext

/--
info: 'Obelisk.EqualHalfGrid.atPrev' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.EqualHalfGrid.atPrev

/--
info: Obelisk.EqualHalfGrid.atPrev {n i : Nat} (hi : 1 ≤ i) (hb : i ≤ n + 1) :
  Obelisk.foldPrev (Obelisk.EqualHalfGrid.atGrid n i) = Obelisk.EqualHalfGrid.atGrid n (i - 1)
-/
#guard_msgs in
#check Obelisk.EqualHalfGrid.atPrev

/--
info: 'Obelisk.EqualHalfGrid.atQ' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.EqualHalfGrid.atQ

/--
info: Obelisk.EqualHalfGrid.atQ {n i : Nat} (hb : i ≤ n + 1) :
  Obelisk.foldQ (Obelisk.EqualHalfGrid.atGrid n i) = Obelisk.EqualHalfGrid.w i
-/
#guard_msgs in
#check Obelisk.EqualHalfGrid.atQ

/--
info: 'Obelisk.EqualHalfGrid.row' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.EqualHalfGrid.row

/--
info: Obelisk.EqualHalfGrid.row {n : Nat} {f : Obelisk.FoldPattern n} (s : ∀ (i j : Fin (n + 1)), f i j = f j i)
  (c : ∀ (i j : Fin (n + 1)), Obelisk.foldRowAction f i j = Obelisk.foldRowAction f j i) {i j : Nat} (hil : 1 ≤ i)
  (hib : i ≤ n + 1) (hjl : 1 ≤ j) (hjb : j ≤ n + 1) :
  Obelisk.EqualHalfGrid.w i * (Obelisk.EqualHalfGrid.g f (i + 1) j - Obelisk.EqualHalfGrid.g f (i - 1) j) =
    Obelisk.EqualHalfGrid.w j * (Obelisk.EqualHalfGrid.g f i (j + 1) - Obelisk.EqualHalfGrid.g f i (j - 1))
-/
#guard_msgs in
#check Obelisk.EqualHalfGrid.row

/--
info: 'Obelisk.EqualHalfGrid.face' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.EqualHalfGrid.face

/--
info: Obelisk.EqualHalfGrid.face {n : Nat} {f : Obelisk.FoldPattern n} (s : ∀ (i j : Fin (n + 1)), f i j = f j i)
  (c : ∀ (i j : Fin (n + 1)), Obelisk.foldRowAction f i j = Obelisk.foldRowAction f j i) {i j : Nat} (hil : 1 ≤ i)
  (hib : i ≤ n) (hjl : 1 ≤ j) (hjb : j ≤ n) :
  (Obelisk.EqualHalfGrid.t i - Obelisk.EqualHalfGrid.t j) * Obelisk.EqualHalfGrid.x f i j +
            Obelisk.EqualHalfGrid.w (i + 1) * Obelisk.EqualHalfGrid.x f (i + 1) j -
          Obelisk.EqualHalfGrid.w i * Obelisk.EqualHalfGrid.x f (i - 1) j -
        Obelisk.EqualHalfGrid.w (j + 1) * Obelisk.EqualHalfGrid.x f i (j + 1) +
      Obelisk.EqualHalfGrid.w j * Obelisk.EqualHalfGrid.x f i (j - 1) =
    0
-/
#guard_msgs in
#check Obelisk.EqualHalfGrid.face

/--
info: 'Obelisk.EqualHalfGrid.g_symm' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.EqualHalfGrid.g_symm

/--
info: Obelisk.EqualHalfGrid.g_symm {n : Nat} {f : Obelisk.FoldPattern n} (s : ∀ (i j : Fin (n + 1)), f i j = f j i)
  (i j : Nat) : Obelisk.EqualHalfGrid.g f i j = Obelisk.EqualHalfGrid.g f j i
-/
#guard_msgs in
#check Obelisk.EqualHalfGrid.g_symm

/--
info: 'Obelisk.EqualHalfGrid.diag' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.EqualHalfGrid.diag

/--
info: Obelisk.EqualHalfGrid.diag {n : Nat} {f : Obelisk.FoldPattern n}
  (e : ∀ (i : Fin (n + 1)), f (Obelisk.foldNext i) i + f i (Obelisk.foldPrev i) = 2 * f i i)
  (s : ∀ (i j : Fin (n + 1)), f i j = f j i) {i : Nat} (hil : 1 ≤ i) (hib : i ≤ n + 1) :
  Obelisk.EqualHalfGrid.g f i i - Obelisk.EqualHalfGrid.g f (i - 1) i = Obelisk.EqualHalfGrid.d f i
-/
#guard_msgs in
#check Obelisk.EqualHalfGrid.diag

/--
info: 'Obelisk.EqualHalfGrid.xdiag' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.EqualHalfGrid.xdiag

/--
info: Obelisk.EqualHalfGrid.xdiag {n : Nat} {f : Obelisk.FoldPattern n}
  (e : ∀ (i : Fin (n + 1)), f (Obelisk.foldNext i) i + f i (Obelisk.foldPrev i) = 2 * f i i)
  (s : ∀ (i j : Fin (n + 1)), f i j = f j i) {i : Nat} (hib : i ≤ n) :
  Obelisk.EqualHalfGrid.x f i i = Obelisk.EqualHalfGrid.d f (i + 1) - Obelisk.EqualHalfGrid.d f i
-/
#guard_msgs in
#check Obelisk.EqualHalfGrid.xdiag

/--
info: 'Obelisk.EqualHalfGrid.adj' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.EqualHalfGrid.adj

/--
info: Obelisk.EqualHalfGrid.adj {n : Nat} {f : Obelisk.FoldPattern n}
  (e : ∀ (i : Fin (n + 1)), f (Obelisk.foldNext i) i + f i (Obelisk.foldPrev i) = 2 * f i i)
  (s : ∀ (i j : Fin (n + 1)), f i j = f j i)
  (c : ∀ (i j : Fin (n + 1)), Obelisk.foldRowAction f i j = Obelisk.foldRowAction f j i) {i : Nat} (hil : 1 ≤ i)
  (hib : i ≤ n) :
  Obelisk.EqualHalfGrid.w i * Obelisk.EqualHalfGrid.x f (i - 1) i +
      Obelisk.EqualHalfGrid.w (i + 1) * Obelisk.EqualHalfGrid.x f i (i + 1) =
    Obelisk.EqualHalfGrid.t i * (Obelisk.EqualHalfGrid.d f i + Obelisk.EqualHalfGrid.d f (i + 1))
-/
#guard_msgs in
#check Obelisk.EqualHalfGrid.adj

/--
info: def Obelisk.EqualHalfGrid.sum : Nat → (Nat → Rat) → Rat :=
fun (x : Nat) (x_1 : Nat → Rat) =>
  Nat.brecOn (motive := fun (x : Nat) => (Nat → Rat) → Rat) x Obelisk.EqualHalfGrid.sum._f x_1
-/
#guard_msgs in
#print Obelisk.EqualHalfGrid.sum

/--
info: 'Obelisk.EqualHalfGrid.sum_congr' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.EqualHalfGrid.sum_congr

/--
info: Obelisk.EqualHalfGrid.sum_congr {n : Nat} {a b : Nat → Rat} (h : ∀ (i : Nat), 1 ≤ i → i ≤ n → a i = b i) :
  Obelisk.EqualHalfGrid.sum n a = Obelisk.EqualHalfGrid.sum n b
-/
#guard_msgs in
#check Obelisk.EqualHalfGrid.sum_congr

/--
info: 'Obelisk.EqualHalfGrid.sum_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.EqualHalfGrid.sum_zero

/--
info: Obelisk.EqualHalfGrid.sum_zero (n : Nat) : (Obelisk.EqualHalfGrid.sum n fun (x : Nat) => 0) = 0
-/
#guard_msgs in
#check Obelisk.EqualHalfGrid.sum_zero

/--
info: 'Obelisk.EqualHalfGrid.sum_add' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.EqualHalfGrid.sum_add

/--
info: Obelisk.EqualHalfGrid.sum_add (n : Nat) (a b : Nat → Rat) :
  (Obelisk.EqualHalfGrid.sum n fun (i : Nat) => a i + b i) =
    Obelisk.EqualHalfGrid.sum n a + Obelisk.EqualHalfGrid.sum n b
-/
#guard_msgs in
#check Obelisk.EqualHalfGrid.sum_add

/--
info: 'Obelisk.EqualHalfGrid.sum_swap' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.EqualHalfGrid.sum_swap

/--
info: Obelisk.EqualHalfGrid.sum_swap (n m : Nat) (v : Nat → Nat → Rat) :
  (Obelisk.EqualHalfGrid.sum n fun (i : Nat) => Obelisk.EqualHalfGrid.sum m (v i)) =
    Obelisk.EqualHalfGrid.sum m fun (j : Nat) => Obelisk.EqualHalfGrid.sum n fun (i : Nat) => v i j
-/
#guard_msgs in
#check Obelisk.EqualHalfGrid.sum_swap

/--
info: 'Obelisk.EqualHalfGrid.telescope' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.EqualHalfGrid.telescope

/--
info: Obelisk.EqualHalfGrid.telescope (n : Nat) (a : Nat → Rat) :
  (Obelisk.EqualHalfGrid.sum n fun (i : Nat) => a i - a (i - 1)) = a n - a 0
-/
#guard_msgs in
#check Obelisk.EqualHalfGrid.telescope

/--
info: 'Obelisk.EqualHalfGrid.skew' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.EqualHalfGrid.skew

/--
info: Obelisk.EqualHalfGrid.skew (n : Nat) (a v : Nat → Rat) (h0 : v 0 = 0) (hn : v (n + 1) = 0) :
  (Obelisk.EqualHalfGrid.sum n fun (i : Nat) => v i * (a (i + 1) * v (i + 1) - a i * v (i - 1))) = 0
-/
#guard_msgs in
#check Obelisk.EqualHalfGrid.skew

/--
info: 'Obelisk.EqualHalfGrid.sum_neg' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.EqualHalfGrid.sum_neg

/--
info: Obelisk.EqualHalfGrid.sum_neg (n : Nat) (a : Nat → Rat) :
  (Obelisk.EqualHalfGrid.sum n fun (i : Nat) => -a i) = -Obelisk.EqualHalfGrid.sum n a
-/
#guard_msgs in
#check Obelisk.EqualHalfGrid.sum_neg

/--
info: 'Obelisk.EqualHalfGrid.sum_nonpos' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.EqualHalfGrid.sum_nonpos

/--
info: Obelisk.EqualHalfGrid.sum_nonpos {n : Nat} {a : Nat → Rat} (h : ∀ (i : Nat), 1 ≤ i → i ≤ n → a i ≤ 0) :
  Obelisk.EqualHalfGrid.sum n a ≤ 0
-/
#guard_msgs in
#check Obelisk.EqualHalfGrid.sum_nonpos

/--
info: 'Obelisk.EqualHalfGrid.sum_nonpos_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.EqualHalfGrid.sum_nonpos_eq

/--
info: Obelisk.EqualHalfGrid.sum_nonpos_eq {n : Nat} {a : Nat → Rat} (h : ∀ (i : Nat), 1 ≤ i → i ≤ n → a i ≤ 0)
  (h0 : Obelisk.EqualHalfGrid.sum n a = 0) {i : Nat} (hil : 1 ≤ i) (hib : i ≤ n) : a i = 0
-/
#guard_msgs in
#check Obelisk.EqualHalfGrid.sum_nonpos_eq

/--
info: 'Obelisk.EqualHalfGrid.sum_single' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.EqualHalfGrid.sum_single

/--
info: Obelisk.EqualHalfGrid.sum_single {n k : Nat} (a : Rat) (hk : 1 ≤ k) :
  (Obelisk.EqualHalfGrid.sum n fun (i : Nat) => if i = k then a else 0) = if k ≤ n then a else 0
-/
#guard_msgs in
#check Obelisk.EqualHalfGrid.sum_single

/--
info: def Obelisk.EqualHalfGrid.y : {n : Nat} → Obelisk.FoldPattern n → Nat → Nat → Rat :=
fun {n : Nat} (f : Obelisk.FoldPattern n) (i j : Nat) => if i < j then Obelisk.EqualHalfGrid.x f i j else 0
-/
#guard_msgs in
#print Obelisk.EqualHalfGrid.y

/--
info: 'Obelisk.EqualHalfGrid.x_halo' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.EqualHalfGrid.x_halo

/--
info: Obelisk.EqualHalfGrid.x_halo {n : Nat} (f : Obelisk.FoldPattern n) (i j : Nat) (h : i = 0 ∨ n < i ∨ j = 0 ∨ n < j) :
  Obelisk.EqualHalfGrid.x f i j = 0
-/
#guard_msgs in
#check Obelisk.EqualHalfGrid.x_halo

/--
info: 'Obelisk.EqualHalfGrid.y_halo' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.EqualHalfGrid.y_halo

/--
info: Obelisk.EqualHalfGrid.y_halo {n : Nat} (f : Obelisk.FoldPattern n) (i j : Nat) (h : i = 0 ∨ n < i ∨ j = 0 ∨ n < j) :
  Obelisk.EqualHalfGrid.y f i j = 0
-/
#guard_msgs in
#check Obelisk.EqualHalfGrid.y_halo

/--
info: def Obelisk.EqualHalfGrid.B : {n : Nat} → Obelisk.FoldPattern n → Nat → Rat :=
fun {n : Nat} (f : Obelisk.FoldPattern n) (i : Nat) =>
  Obelisk.EqualHalfGrid.w (i + 1) * Obelisk.EqualHalfGrid.y f i (i + 1)
-/
#guard_msgs in
#print Obelisk.EqualHalfGrid.B

/--
info: def Obelisk.EqualHalfGrid.E : {n : Nat} → Obelisk.FoldPattern n → Nat → Nat → Rat :=
fun {n : Nat} (f : Obelisk.FoldPattern n) (i j : Nat) =>
  (Obelisk.EqualHalfGrid.t i - Obelisk.EqualHalfGrid.t j) * Obelisk.EqualHalfGrid.y f i j *
    Obelisk.EqualHalfGrid.y f i j
-/
#guard_msgs in
#print Obelisk.EqualHalfGrid.E

/--
info: def Obelisk.EqualHalfGrid.Ai : {n : Nat} → Obelisk.FoldPattern n → Nat → Nat → Rat :=
fun {n : Nat} (f : Obelisk.FoldPattern n) (i j : Nat) =>
  Obelisk.EqualHalfGrid.y f i j *
    (Obelisk.EqualHalfGrid.w (i + 1) * Obelisk.EqualHalfGrid.y f (i + 1) j -
      Obelisk.EqualHalfGrid.w i * Obelisk.EqualHalfGrid.y f (i - 1) j)
-/
#guard_msgs in
#print Obelisk.EqualHalfGrid.Ai

/--
info: def Obelisk.EqualHalfGrid.Aj : {n : Nat} → Obelisk.FoldPattern n → Nat → Nat → Rat :=
fun {n : Nat} (f : Obelisk.FoldPattern n) (i j : Nat) =>
  Obelisk.EqualHalfGrid.y f i j *
    (Obelisk.EqualHalfGrid.w (j + 1) * Obelisk.EqualHalfGrid.y f i (j + 1) -
      Obelisk.EqualHalfGrid.w j * Obelisk.EqualHalfGrid.y f i (j - 1))
-/
#guard_msgs in
#print Obelisk.EqualHalfGrid.Aj

/--
info: def Obelisk.EqualHalfGrid.border : {n : Nat} → Obelisk.FoldPattern n → Nat → Rat :=
fun {n : Nat} (f : Obelisk.FoldPattern n) (i : Nat) =>
  Obelisk.EqualHalfGrid.B f i * (Obelisk.EqualHalfGrid.d f (i + 2) - Obelisk.EqualHalfGrid.d f i)
-/
#guard_msgs in
#print Obelisk.EqualHalfGrid.border

/--
info: 'Obelisk.EqualHalfGrid.local_energy' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.EqualHalfGrid.local_energy

/--
info: Obelisk.EqualHalfGrid.local_energy {n : Nat} {f : Obelisk.FoldPattern n}
  (e : ∀ (i : Fin (n + 1)), f (Obelisk.foldNext i) i + f i (Obelisk.foldPrev i) = 2 * f i i)
  (s : ∀ (i j : Fin (n + 1)), f i j = f j i)
  (c : ∀ (i j : Fin (n + 1)), Obelisk.foldRowAction f i j = Obelisk.foldRowAction f j i) {i j : Nat} (hil : 1 ≤ i)
  (hib : i ≤ n) (hjl : 1 ≤ j) (hjb : j ≤ n) :
  (Obelisk.EqualHalfGrid.E f i j + Obelisk.EqualHalfGrid.Ai f i j + -Obelisk.EqualHalfGrid.Aj f i j +
      if j = i + 1 then Obelisk.EqualHalfGrid.border f i else 0) =
    0
-/
#guard_msgs in
#check Obelisk.EqualHalfGrid.local_energy

/--
info: def Obelisk.EqualHalfGrid.rect : Nat → (Nat → Nat → Rat) → Rat :=
fun (n : Nat) (v : Nat → Nat → Rat) => Obelisk.EqualHalfGrid.sum n fun (i : Nat) => Obelisk.EqualHalfGrid.sum n (v i)
-/
#guard_msgs in
#print Obelisk.EqualHalfGrid.rect

/--
info: 'Obelisk.EqualHalfGrid.rect_add' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.EqualHalfGrid.rect_add

/--
info: Obelisk.EqualHalfGrid.rect_add (n : Nat) (a b : Nat → Nat → Rat) :
  (Obelisk.EqualHalfGrid.rect n fun (i j : Nat) => a i j + b i j) =
    Obelisk.EqualHalfGrid.rect n a + Obelisk.EqualHalfGrid.rect n b
-/
#guard_msgs in
#check Obelisk.EqualHalfGrid.rect_add

/--
info: 'Obelisk.EqualHalfGrid.rect_neg' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.EqualHalfGrid.rect_neg

/--
info: Obelisk.EqualHalfGrid.rect_neg (n : Nat) (a : Nat → Nat → Rat) :
  (Obelisk.EqualHalfGrid.rect n fun (i j : Nat) => -a i j) = -Obelisk.EqualHalfGrid.rect n a
-/
#guard_msgs in
#check Obelisk.EqualHalfGrid.rect_neg

/--
info: 'Obelisk.EqualHalfGrid.rect_local' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.EqualHalfGrid.rect_local

/--
info: Obelisk.EqualHalfGrid.rect_local {n : Nat} {f : Obelisk.FoldPattern n}
  (e : ∀ (i : Fin (n + 1)), f (Obelisk.foldNext i) i + f i (Obelisk.foldPrev i) = 2 * f i i)
  (s : ∀ (i j : Fin (n + 1)), f i j = f j i)
  (c : ∀ (i j : Fin (n + 1)), Obelisk.foldRowAction f i j = Obelisk.foldRowAction f j i) :
  Obelisk.EqualHalfGrid.rect n (Obelisk.EqualHalfGrid.E f) +
      Obelisk.EqualHalfGrid.sum n (Obelisk.EqualHalfGrid.border f) =
    0
-/
#guard_msgs in
#check Obelisk.EqualHalfGrid.rect_local

/--
info: 'Obelisk.EqualHalfGrid.d_ends' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.EqualHalfGrid.d_ends

/--
info: Obelisk.EqualHalfGrid.d_ends {n : Nat} {f : Obelisk.FoldPattern n}
  (e : ∀ (i : Fin (n + 1)), f (Obelisk.foldNext i) i + f i (Obelisk.foldPrev i) = 2 * f i i)
  (s : ∀ (i j : Fin (n + 1)), f i j = f j i) : Obelisk.EqualHalfGrid.d f 1 = 0 ∧ Obelisk.EqualHalfGrid.d f (n + 1) = 0
-/
#guard_msgs in
#check Obelisk.EqualHalfGrid.d_ends

/--
info: def Obelisk.EqualHalfGrid.D : {n : Nat} → Obelisk.FoldPattern n → Nat → Rat :=
fun {n : Nat} (f : Obelisk.FoldPattern n) (i : Nat) =>
  (Obelisk.EqualHalfGrid.t (i - 1) - Obelisk.EqualHalfGrid.t i) * Obelisk.EqualHalfGrid.d f i *
    Obelisk.EqualHalfGrid.d f i
-/
#guard_msgs in
#print Obelisk.EqualHalfGrid.D

/--
info: 'Obelisk.EqualHalfGrid.border_sum' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.EqualHalfGrid.border_sum

/--
info: Obelisk.EqualHalfGrid.border_sum {n : Nat} {f : Obelisk.FoldPattern n}
  (e : ∀ (i : Fin (n + 1)), f (Obelisk.foldNext i) i + f i (Obelisk.foldPrev i) = 2 * f i i)
  (s : ∀ (i j : Fin (n + 1)), f i j = f j i)
  (c : ∀ (i j : Fin (n + 1)), Obelisk.foldRowAction f i j = Obelisk.foldRowAction f j i) :
  Obelisk.EqualHalfGrid.sum n (Obelisk.EqualHalfGrid.border f) = Obelisk.EqualHalfGrid.sum n (Obelisk.EqualHalfGrid.D f)
-/
#guard_msgs in
#check Obelisk.EqualHalfGrid.border_sum

/--
info: 'Obelisk.EqualHalfGrid.t_strict' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.EqualHalfGrid.t_strict

/--
info: Obelisk.EqualHalfGrid.t_strict {i j : Nat} (hil : 1 ≤ i) (h : i < j) :
  Obelisk.EqualHalfGrid.t i < Obelisk.EqualHalfGrid.t j
-/
#guard_msgs in
#check Obelisk.EqualHalfGrid.t_strict

/--
info: 'Obelisk.EqualHalfGrid.energy_nonpos' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.EqualHalfGrid.energy_nonpos

/--
info: Obelisk.EqualHalfGrid.energy_nonpos {a v : Rat} (ha : a ≤ 0) : a * v * v ≤ 0
-/
#guard_msgs in
#check Obelisk.EqualHalfGrid.energy_nonpos

/--
info: 'Obelisk.EqualHalfGrid.energy_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.EqualHalfGrid.energy_zero

/--
info: Obelisk.EqualHalfGrid.energy_zero {a v : Rat} (ha : a < 0) (h : a * v * v = 0) : v = 0
-/
#guard_msgs in
#check Obelisk.EqualHalfGrid.energy_zero

/--
info: 'Obelisk.EqualHalfGrid.E_nonpos' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.EqualHalfGrid.E_nonpos

/--
info: Obelisk.EqualHalfGrid.E_nonpos {n : Nat} (f : Obelisk.FoldPattern n) {i j : Nat} (hil : 1 ≤ i) :
  Obelisk.EqualHalfGrid.E f i j ≤ 0
-/
#guard_msgs in
#check Obelisk.EqualHalfGrid.E_nonpos

/--
info: 'Obelisk.EqualHalfGrid.D_nonpos' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.EqualHalfGrid.D_nonpos

/--
info: Obelisk.EqualHalfGrid.D_nonpos {n : Nat} {f : Obelisk.FoldPattern n} (h1 : Obelisk.EqualHalfGrid.d f 1 = 0) {i : Nat}
  (hil : 1 ≤ i) : Obelisk.EqualHalfGrid.D f i ≤ 0
-/
#guard_msgs in
#check Obelisk.EqualHalfGrid.D_nonpos

/--
info: 'Obelisk.EqualHalfGrid.zero_fields' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.EqualHalfGrid.zero_fields

/--
info: Obelisk.EqualHalfGrid.zero_fields {n : Nat} {f : Obelisk.FoldPattern n}
  (e : ∀ (i : Fin (n + 1)), f (Obelisk.foldNext i) i + f i (Obelisk.foldPrev i) = 2 * f i i)
  (s : ∀ (i j : Fin (n + 1)), f i j = f j i)
  (c : ∀ (i j : Fin (n + 1)), Obelisk.foldRowAction f i j = Obelisk.foldRowAction f j i) :
  (∀ (i j : Nat), 1 ≤ i → i < j → j ≤ n → Obelisk.EqualHalfGrid.x f i j = 0) ∧
    ∀ (i : Nat), 1 ≤ i → i ≤ n → Obelisk.EqualHalfGrid.d f i = 0
-/
#guard_msgs in
#check Obelisk.EqualHalfGrid.zero_fields

/--
info: 'Obelisk.EqualHalfGrid.first_constant' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.EqualHalfGrid.first_constant

/--
info: Obelisk.EqualHalfGrid.first_constant {n : Nat} {f : Obelisk.FoldPattern n}
  (e : ∀ (i : Fin (n + 1)), f (Obelisk.foldNext i) i + f i (Obelisk.foldPrev i) = 2 * f i i)
  (s : ∀ (i j : Fin (n + 1)), f i j = f j i)
  (c : ∀ (i j : Fin (n + 1)), Obelisk.foldRowAction f i j = Obelisk.foldRowAction f j i) (j : Fin (n + 1)) :
  f 0 j = f 0 0
-/
#guard_msgs in
#check Obelisk.EqualHalfGrid.first_constant

/--
info: 'Obelisk.equalHalfFoldKernel' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.equalHalfFoldKernel

/--
info: Obelisk.equalHalfFoldKernel (n : Nat) (hn : 1 ≤ n) (f : Obelisk.FoldPattern n)
  (symm : ∀ (i j : Fin (n + 1)), f i j = f j i)
  (safe : ∀ (i j : Fin (n + 1)), j ≤ i → (Obelisk.foldHeatRows f i j).fst = (Obelisk.foldHeatRows f i j).snd) :
  ∃ (c : Rat), ∀ (i j : Fin (n + 1)), f i j = c
-/
#guard_msgs in
#check Obelisk.equalHalfFoldKernel
