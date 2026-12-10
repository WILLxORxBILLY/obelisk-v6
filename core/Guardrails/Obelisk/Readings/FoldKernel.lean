import Obelisk.Readings.FoldKernel

/-! # Guard entries for `Obelisk.Readings.FoldKernel`. See `Guardrails.lean` for the rules. -/

set_option pp.funBinderTypes true
set_option pp.coercions.types true

/-! ## `Obelisk/Readings/FoldKernel.lean` -/

/--
info: def Obelisk.foldNext : {n : Nat} → Fin (n + 1) → Fin (n + 1) :=
fun {n : Nat} (i : Fin (n + 1)) => ⟨min ((↑i : Nat) + 1) n, ⋯⟩
-/
#guard_msgs in
#print Obelisk.foldNext

/--
info: def Obelisk.foldPrev : {n : Nat} → Fin (n + 1) → Fin (n + 1) :=
fun {n : Nat} (i : Fin (n + 1)) => ⟨(↑i : Nat) - 1, ⋯⟩
-/
#guard_msgs in
#print Obelisk.foldPrev

/--
info: def Obelisk.foldQ : {n : Nat} → Fin (n + 1) → Rat :=
fun {n : Nat} (i : Fin (n + 1)) => 1 / (2 * (↑(↑i : Nat) : Rat) + 1)
-/
#guard_msgs in
#print Obelisk.foldQ

/--
info: @[reducible] def Obelisk.FoldPattern : Nat → Type :=
fun (n : Nat) => Fin (n + 1) → Fin (n + 1) → Rat
-/
#guard_msgs in
#print Obelisk.FoldPattern

/--
info: def Obelisk.foldHeatRows : {n : Nat} → Obelisk.FoldPattern n → Fin (n + 1) → Fin (n + 1) → Rat × Rat :=
fun {n : Nat} (f : Obelisk.FoldPattern n) (i j : Fin (n + 1)) =>
  have a := f i j;
  have u := f (Obelisk.foldNext i) j - a;
  have d := f (Obelisk.foldPrev i) j - a;
  have v := f i (Obelisk.foldNext j) - a;
  have w := f i (Obelisk.foldPrev j) - a;
  if i = j then (2 * ((1 + Obelisk.foldQ i) * u + w), 2 * (u + (1 - Obelisk.foldQ j) * w))
  else
    ((1 + Obelisk.foldQ i) * u + (1 - Obelisk.foldQ i) * d + v + w,
      u + d + (1 + Obelisk.foldQ j) * v + (1 - Obelisk.foldQ j) * w)
-/
#guard_msgs in
#print Obelisk.foldHeatRows

/--
info: 'Obelisk.fold_hidden_zero_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.fold_hidden_zero_iff

/--
info: Obelisk.fold_hidden_zero_iff (u v w : Rat) : u - (w * u + (1 - w) * v) = 0 ∧ v - (w * u + (1 - w) * v) = 0 ↔ u = v
-/
#guard_msgs in
#check Obelisk.fold_hidden_zero_iff

/--
info: def Obelisk.foldRowAction : {n : Nat} → Obelisk.FoldPattern n → Fin (n + 1) → Fin (n + 1) → Rat :=
fun {n : Nat} (f : Obelisk.FoldPattern n) (i j : Fin (n + 1)) =>
  Obelisk.foldQ i * (f (Obelisk.foldNext i) j - f (Obelisk.foldPrev i) j)
-/
#guard_msgs in
#print Obelisk.foldRowAction

/--
info: 'Obelisk.fold_kernel_reduction' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.fold_kernel_reduction

/--
info: Obelisk.fold_kernel_reduction {n : Nat} (f : Obelisk.FoldPattern n) (symm : ∀ (i j : Fin (n + 1)), f i j = f j i) :
  (∀ (i j : Fin (n + 1)), j ≤ i → (Obelisk.foldHeatRows f i j).fst = (Obelisk.foldHeatRows f i j).snd) ↔
    (∀ (i j : Fin (n + 1)), Obelisk.foldRowAction f i j = Obelisk.foldRowAction f j i) ∧
      ∀ (i : Fin (n + 1)), f (Obelisk.foldNext i) i + f i (Obelisk.foldPrev i) = 2 * f i i
-/
#guard_msgs in
#check Obelisk.fold_kernel_reduction

/--
info: def Obelisk.foldBesselRow : {n : Nat} → (Fin (n + 1) → Rat) → Nat → Fin (n + 1) → Rat :=
fun {n : Nat} (g : Fin (n + 1) → Rat) (x : Nat) =>
  Nat.brecOn (motive := fun (x : Nat) => Fin (n + 1) → Rat) x (Obelisk.foldBesselRow._f g)
-/
#guard_msgs in
#print Obelisk.foldBesselRow

/--
info: 'Obelisk.fold_safe_bessel_rows' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.fold_safe_bessel_rows

/--
info: Obelisk.fold_safe_bessel_rows {n : Nat} (f : Obelisk.FoldPattern n) (symm : ∀ (i j : Fin (n + 1)), f i j = f j i)
  (safe : ∀ (i j : Fin (n + 1)), j ≤ i → (Obelisk.foldHeatRows f i j).fst = (Obelisk.foldHeatRows f i j).snd)
  (k : Nat) : k ≤ n + 1 → ∀ (j : Fin (n + 1)), Obelisk.foldBesselRow (f 0) k j = f ⟨min k n, ⋯⟩ j
-/
#guard_msgs in
#check Obelisk.fold_safe_bessel_rows

/--
info: def Obelisk.equalHalfFoldKernelConjecture : Prop :=
∀ (n : Nat),
  1 ≤ n →
    ∀ (f : Obelisk.FoldPattern n),
      (∀ (i j : Fin (n + 1)), f i j = f j i) →
        (∀ (i j : Fin (n + 1)), j ≤ i → (Obelisk.foldHeatRows f i j).fst = (Obelisk.foldHeatRows f i j).snd) →
          ∃ (c : Rat), ∀ (i j : Fin (n + 1)), f i j = c
-/
#guard_msgs in
#print Obelisk.equalHalfFoldKernelConjecture

/--
info: 'Obelisk.fold_conjecture_iff_first_row' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.fold_conjecture_iff_first_row

/--
info: Obelisk.fold_conjecture_iff_first_row :
  Obelisk.equalHalfFoldKernelConjecture ↔
    ∀ (n : Nat),
      1 ≤ n →
        ∀ (f : Obelisk.FoldPattern n),
          (∀ (i j : Fin (n + 1)), f i j = f j i) →
            (∀ (i j : Fin (n + 1)), Obelisk.foldRowAction f i j = Obelisk.foldRowAction f j i) →
              (∀ (i : Fin (n + 1)), f (Obelisk.foldNext i) i + f i (Obelisk.foldPrev i) = 2 * f i i) →
                ∃ (c : Rat), ∀ (j : Fin (n + 1)), f 0 j = c
-/
#guard_msgs in
#check Obelisk.fold_conjecture_iff_first_row
