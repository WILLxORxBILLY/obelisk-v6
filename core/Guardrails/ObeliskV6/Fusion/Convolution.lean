import ObeliskV6.Fusion.Convolution

/-! # Guard entries for `ObeliskV6.Fusion.Convolution`. See `Guardrails.lean` for the rules. -/

set_option pp.funBinderTypes true
set_option pp.coercions.types true

/-! ## Fusion: a constant element under convolution is not a unit (Lemma 7) — `ObeliskV6/Fusion/Convolution.lean` -/

/--
info: equations:
@[backward_defeq] theorem ObeliskV6.Fusion.Convolution.S.eq_1 : ∀ {α : Type} [inst : Add α] [inst_1 : Zero α]
  (x : Nat → α), ObeliskV6.Fusion.Convolution.S 0 x = 0
@[backward_defeq] theorem ObeliskV6.Fusion.Convolution.S.eq_2 : ∀ {α : Type} [inst : Add α] [inst_1 : Zero α]
  (x : Nat → α) (n : Nat), ObeliskV6.Fusion.Convolution.S n.succ x = ObeliskV6.Fusion.Convolution.S n x + x n
-/
#guard_msgs in
#print equations ObeliskV6.Fusion.Convolution.S

/--
info: def ObeliskV6.Fusion.Convolution.conv : {α : Type} →
  [Add α] → [Zero α] → [Mul α] → (Nat → Nat → Nat) → Nat → (Nat → α) → (Nat → α) → Nat → α :=
fun {α : Type} [Add α] [Zero α] [Mul α] (op : Nat → Nat → Nat) (n : Nat) (f g : Nat → α) (k : Nat) =>
  ObeliskV6.Fusion.Convolution.S n fun (i : Nat) => f (op k i) * g i
-/
#guard_msgs in
#print ObeliskV6.Fusion.Convolution.conv

/--
info: def ObeliskV6.Fusion.Convolution.delta : {α : Type} → [Zero α] → [One α] → Nat → Nat → α :=
fun {α : Type} [Zero α] [One α] (h i : Nat) => if i = h then 1 else 0
-/
#guard_msgs in
#print ObeliskV6.Fusion.Convolution.delta

/--
info: def ObeliskV6.Fusion.Convolution.C : Nat → Int :=
fun (x : Nat) => 1
-/
#guard_msgs in
#print ObeliskV6.Fusion.Convolution.C

/--
info: def ObeliskV6.Fusion.Convolution.zmod : Nat → Nat → Nat → Nat :=
fun (n k i : Nat) => (k + n - i) % n
-/
#guard_msgs in
#print ObeliskV6.Fusion.Convolution.zmod

/--
info: def ObeliskV6.Fusion.Convolution.z2cube : Nat → Nat → Nat :=
fun (k i : Nat) => k ^^^ i
-/
#guard_msgs in
#print ObeliskV6.Fusion.Convolution.z2cube

/--
info: 'ObeliskV6.Fusion.Convolution.C_absorbs' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Fusion.Convolution.C_absorbs

/--
info: ObeliskV6.Fusion.Convolution.C_absorbs (op : Nat → Nat → Nat) (n h : Nat) (hh : h < n) (k : Nat) :
  ObeliskV6.Fusion.Convolution.conv op n ObeliskV6.Fusion.Convolution.C (ObeliskV6.Fusion.Convolution.delta h) k =
    ObeliskV6.Fusion.Convolution.C k
-/
#guard_msgs in
#check ObeliskV6.Fusion.Convolution.C_absorbs

/--
info: 'ObeliskV6.Fusion.Convolution.C_sq' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Fusion.Convolution.C_sq

/--
info: ObeliskV6.Fusion.Convolution.C_sq (op : Nat → Nat → Nat) (n k : Nat) :
  ObeliskV6.Fusion.Convolution.conv op n ObeliskV6.Fusion.Convolution.C ObeliskV6.Fusion.Convolution.C k =
    (↑n : Int) * ObeliskV6.Fusion.Convolution.C k
-/
#guard_msgs in
#check ObeliskV6.Fusion.Convolution.C_sq

/--
info: 'ObeliskV6.Fusion.Convolution.C_annihilates' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Fusion.Convolution.C_annihilates

/--
info: ObeliskV6.Fusion.Convolution.C_annihilates (op : Nat → Nat → Nat) (n : Nat) (hn : 0 < n) (k : Nat) :
  ObeliskV6.Fusion.Convolution.conv op n ObeliskV6.Fusion.Convolution.C
      (fun (i : Nat) => ObeliskV6.Fusion.Convolution.C i - (↑n : Int) * ObeliskV6.Fusion.Convolution.delta 0 i) k =
    0
-/
#guard_msgs in
#check ObeliskV6.Fusion.Convolution.C_annihilates

/--
info: 'ObeliskV6.Fusion.Convolution.factors_nonzero' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ObeliskV6.Fusion.Convolution.factors_nonzero

/--
info: ObeliskV6.Fusion.Convolution.factors_nonzero (n : Nat) (_hn : 1 < n) :
  ObeliskV6.Fusion.Convolution.C 1 ≠ 0 ∧
    ObeliskV6.Fusion.Convolution.C 1 - (↑n : Int) * ObeliskV6.Fusion.Convolution.delta 0 1 ≠ 0
-/
#guard_msgs in
#check ObeliskV6.Fusion.Convolution.factors_nonzero

/--
info: 'ObeliskV6.Fusion.Convolution.no_inverse' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Fusion.Convolution.no_inverse

/--
info: ObeliskV6.Fusion.Convolution.no_inverse {α : Type} [Add α] [Zero α] [Mul α] [One α] (h10 : 1 ≠ 0) (op : Nat → Nat → Nat)
  (n : Nat) (hn : 1 < n) (c : α) :
  ¬∃ (u : Nat → α),
      ∀ (k : Nat),
        k < n → ObeliskV6.Fusion.Convolution.conv op n (fun (x : Nat) => c) u k = ObeliskV6.Fusion.Convolution.delta 0 k
-/
#guard_msgs in
#check ObeliskV6.Fusion.Convolution.no_inverse

/--
info: 'ObeliskV6.Fusion.Convolution.C_no_inverse' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Fusion.Convolution.C_no_inverse

/--
info: ObeliskV6.Fusion.Convolution.C_no_inverse (op : Nat → Nat → Nat) (n : Nat) (hn : 1 < n) :
  ¬∃ (u : Nat → Int),
      ∀ (k : Nat),
        k < n →
          ObeliskV6.Fusion.Convolution.conv op n ObeliskV6.Fusion.Convolution.C u k =
            ObeliskV6.Fusion.Convolution.delta 0 k
-/
#guard_msgs in
#check ObeliskV6.Fusion.Convolution.C_no_inverse

/--
info: 'ObeliskV6.Fusion.Convolution.trivial_H_invertible' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ObeliskV6.Fusion.Convolution.trivial_H_invertible

/--
info: ObeliskV6.Fusion.Convolution.trivial_H_invertible (op : Nat → Nat → Nat) :
  ObeliskV6.Fusion.Convolution.C 0 = ObeliskV6.Fusion.Convolution.delta 0 0 ∧
    ObeliskV6.Fusion.Convolution.conv op 1 ObeliskV6.Fusion.Convolution.C ObeliskV6.Fusion.Convolution.C 0 =
      ObeliskV6.Fusion.Convolution.delta 0 0
-/
#guard_msgs in
#check ObeliskV6.Fusion.Convolution.trivial_H_invertible

/--
info: 'ObeliskV6.Fusion.Convolution.delta0_unit' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Fusion.Convolution.delta0_unit

/--
info: ObeliskV6.Fusion.Convolution.delta0_unit (op : Nat → Nat → Nat) (n : Nat) (hn : 0 < n) (f : Nat → Int) (k : Nat) :
  ObeliskV6.Fusion.Convolution.conv op n f (ObeliskV6.Fusion.Convolution.delta 0) k = f (op k 0)
-/
#guard_msgs in
#check ObeliskV6.Fusion.Convolution.delta0_unit

/--
info: 'ObeliskV6.Fusion.Convolution.zmod_unit' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ObeliskV6.Fusion.Convolution.zmod_unit

/--
info: ObeliskV6.Fusion.Convolution.zmod_unit (n k : Nat) (hk : k < n) : ObeliskV6.Fusion.Convolution.zmod n k 0 = k
-/
#guard_msgs in
#check ObeliskV6.Fusion.Convolution.zmod_unit

/--
info: 'ObeliskV6.Fusion.Convolution.z2cube_unit' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ObeliskV6.Fusion.Convolution.z2cube_unit

/--
info: ObeliskV6.Fusion.Convolution.z2cube_unit :
  ((List.range 8).all fun (k : Nat) => ObeliskV6.Fusion.Convolution.z2cube k 0 == k) = true
-/
#guard_msgs in
#check ObeliskV6.Fusion.Convolution.z2cube_unit

/--
info: 'ObeliskV6.Fusion.Convolution.rule_n2' does not depend on any axioms
-/
#guard_msgs in
#print axioms ObeliskV6.Fusion.Convolution.rule_n2

/--
info: ObeliskV6.Fusion.Convolution.rule_n2 :
  ObeliskV6.Fusion.Convolution.conv (ObeliskV6.Fusion.Convolution.zmod 2) 2 ObeliskV6.Fusion.Convolution.C
        ObeliskV6.Fusion.Convolution.C 0 =
      2 * ObeliskV6.Fusion.Convolution.C 0 ∧
    ObeliskV6.Fusion.Convolution.conv (ObeliskV6.Fusion.Convolution.zmod 2) 2 ObeliskV6.Fusion.Convolution.C
        ObeliskV6.Fusion.Convolution.C 1 =
      2 * ObeliskV6.Fusion.Convolution.C 1
-/
#guard_msgs in
#check ObeliskV6.Fusion.Convolution.rule_n2

/--
info: 'ObeliskV6.Fusion.Convolution.small_cases' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Fusion.Convolution.small_cases

/--
info: ObeliskV6.Fusion.Convolution.small_cases :
  ([2, 3, 4].all fun (n : Nat) =>
      (List.range n).all fun (k : Nat) =>
        ObeliskV6.Fusion.Convolution.conv (ObeliskV6.Fusion.Convolution.zmod n) n ObeliskV6.Fusion.Convolution.C
              ObeliskV6.Fusion.Convolution.C k ==
            (↑n : Int) &&
          ObeliskV6.Fusion.Convolution.conv (ObeliskV6.Fusion.Convolution.zmod n) n ObeliskV6.Fusion.Convolution.C
              (fun (i : Nat) => ObeliskV6.Fusion.Convolution.C i - (↑n : Int) * ObeliskV6.Fusion.Convolution.delta 0 i)
              k ==
            0) =
    true
-/
#guard_msgs in
#check ObeliskV6.Fusion.Convolution.small_cases

/--
info: 'ObeliskV6.Fusion.Convolution.T3_square' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Fusion.Convolution.T3_square

/--
info: ObeliskV6.Fusion.Convolution.T3_square (k : Nat) :
  ObeliskV6.Fusion.Convolution.conv ObeliskV6.Fusion.Convolution.z2cube 8 ObeliskV6.Fusion.Convolution.C
      ObeliskV6.Fusion.Convolution.C k =
    8 * ObeliskV6.Fusion.Convolution.C k
-/
#guard_msgs in
#check ObeliskV6.Fusion.Convolution.T3_square

/--
info: 'ObeliskV6.Fusion.Convolution.T3_no_inverse' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Fusion.Convolution.T3_no_inverse

/--
info: ObeliskV6.Fusion.Convolution.T3_no_inverse :
  ¬∃ (u : Nat → Int),
      ∀ (k : Nat),
        k < 8 →
          ObeliskV6.Fusion.Convolution.conv ObeliskV6.Fusion.Convolution.z2cube 8 ObeliskV6.Fusion.Convolution.C u k =
            ObeliskV6.Fusion.Convolution.delta 0 k
-/
#guard_msgs in
#check ObeliskV6.Fusion.Convolution.T3_no_inverse

/-! ## `ObeliskV6/Fusion/Convolution.lean` -/

/--
info: def ObeliskV6.Fusion.Convolution.S : {α : Type} → [Add α] → [Zero α] → Nat → (Nat → α) → α :=
fun {α : Type} [Add α] [Zero α] (x : Nat) (x_1 : Nat → α) =>
  Nat.brecOn (motive := fun (x : Nat) => (Nat → α) → α) x ObeliskV6.Fusion.Convolution.S._f x_1
-/
#guard_msgs in
#print ObeliskV6.Fusion.Convolution.S

/--
info: 'ObeliskV6.Fusion.Convolution.S_pick' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Fusion.Convolution.S_pick

/--
info: ObeliskV6.Fusion.Convolution.S_pick (g : Nat → Int) (h n : Nat) :
  (ObeliskV6.Fusion.Convolution.S n fun (i : Nat) => g i * ObeliskV6.Fusion.Convolution.delta h i) =
    if h < n then g h else 0
-/
#guard_msgs in
#check ObeliskV6.Fusion.Convolution.S_pick

/--
info: 'ObeliskV6.Fusion.Convolution.S_delta' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Fusion.Convolution.S_delta

/--
info: ObeliskV6.Fusion.Convolution.S_delta (h n : Nat) (hh : h < n) :
  ObeliskV6.Fusion.Convolution.S n (ObeliskV6.Fusion.Convolution.delta h) = 1
-/
#guard_msgs in
#check ObeliskV6.Fusion.Convolution.S_delta

/--
info: 'ObeliskV6.Fusion.Convolution.S_const' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Fusion.Convolution.S_const

/--
info: ObeliskV6.Fusion.Convolution.S_const (n : Nat) : (ObeliskV6.Fusion.Convolution.S n fun (x : Nat) => 1) = (↑n : Int)
-/
#guard_msgs in
#check ObeliskV6.Fusion.Convolution.S_const

/--
info: 'ObeliskV6.Fusion.Convolution.S_lin' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Fusion.Convolution.S_lin

/--
info: ObeliskV6.Fusion.Convolution.S_lin (a b : Nat → Int) (c : Int) (m : Nat) :
  (ObeliskV6.Fusion.Convolution.S m fun (i : Nat) => a i - c * b i) =
    ObeliskV6.Fusion.Convolution.S m a - c * ObeliskV6.Fusion.Convolution.S m b
-/
#guard_msgs in
#check ObeliskV6.Fusion.Convolution.S_lin
