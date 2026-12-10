import Obelisk.Readings.SealedJordan

/-! # Guard entries for `Obelisk.Readings.SealedJordan`. See `Guardrails.lean` for the rules. -/

set_option pp.funBinderTypes true
set_option pp.coercions.types true

/-! ## `Obelisk/Readings/SealedJordan.lean` -/

/--
info: def Obelisk.SealedJordan.mode : {α : Type} →
  [inst : Lean.Grind.Field α] → {V : Type} → Obelisk.SealedJordan.Data α V → V → V → α :=
fun {α : Type} [Lean.Grind.Field α] {V : Type} (D : Obelisk.SealedJordan.Data α V) (a x : V) => D.form a (D.mul x x)
-/
#guard_msgs in
#print Obelisk.SealedJordan.mode

/--
info: def Obelisk.SealedJordan.line : {α : Type} →
  [inst : Lean.Grind.Field α] → {V : Type} → Obelisk.SealedJordan.Data α V → V → V → α → V :=
fun {α : Type} [Lean.Grind.Field α] {V : Type} (D : Obelisk.SealedJordan.Data α V) (x h : V) (s : α) =>
  D.add x (D.smul s h)
-/
#guard_msgs in
#print Obelisk.SealedJordan.line

/--
info: 'Obelisk.SealedJordan.form_add_right' does not depend on any axioms
-/
#guard_msgs in
#print axioms Obelisk.SealedJordan.form_add_right

/--
info: Obelisk.SealedJordan.form_add_right {α : Type} [Lean.Grind.Field α] {V : Type} (D : Obelisk.SealedJordan.Data α V)
  (x y z : V) : D.form x (D.add y z) = D.form x y + D.form x z
-/
#guard_msgs in
#check Obelisk.SealedJordan.form_add_right

/--
info: 'Obelisk.SealedJordan.form_smul_right' does not depend on any axioms
-/
#guard_msgs in
#print axioms Obelisk.SealedJordan.form_smul_right

/--
info: Obelisk.SealedJordan.form_smul_right {α : Type} [Lean.Grind.Field α] {V : Type} (D : Obelisk.SealedJordan.Data α V)
  (c : α) (x z : V) : D.form x (D.smul c z) = c * D.form x z
-/
#guard_msgs in
#check Obelisk.SealedJordan.form_smul_right

/--
info: 'Obelisk.SealedJordan.mul_add_right' does not depend on any axioms
-/
#guard_msgs in
#print axioms Obelisk.SealedJordan.mul_add_right

/--
info: Obelisk.SealedJordan.mul_add_right {α : Type} [Lean.Grind.Field α] {V : Type} (D : Obelisk.SealedJordan.Data α V)
  (x y z : V) : D.mul x (D.add y z) = D.add (D.mul x y) (D.mul x z)
-/
#guard_msgs in
#check Obelisk.SealedJordan.mul_add_right

/--
info: 'Obelisk.SealedJordan.mul_smul_right' does not depend on any axioms
-/
#guard_msgs in
#print axioms Obelisk.SealedJordan.mul_smul_right

/--
info: Obelisk.SealedJordan.mul_smul_right {α : Type} [Lean.Grind.Field α] {V : Type} (D : Obelisk.SealedJordan.Data α V)
  (c : α) (x z : V) : D.mul x (D.smul c z) = D.smul c (D.mul x z)
-/
#guard_msgs in
#check Obelisk.SealedJordan.mul_smul_right

/--
info: 'Obelisk.SealedJordan.expand' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.SealedJordan.expand

/--
info: Obelisk.SealedJordan.expand {α : Type} [Lean.Grind.Field α] {V : Type} (D : Obelisk.SealedJordan.Data α V) (a x h : V)
  (s : α) :
  Obelisk.SealedJordan.mode D a (Obelisk.SealedJordan.line D x h s) =
    Obelisk.SealedJordan.mode D a x + s * (2 * D.form (D.mul a x) h) + s * s * D.form a (D.mul h h)
-/
#guard_msgs in
#check Obelisk.SealedJordan.expand

/--
info: 'Obelisk.SealedJordan.second' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.SealedJordan.second

/--
info: Obelisk.SealedJordan.second {α : Type} [Lean.Grind.Field α] {V : Type} (D : Obelisk.SealedJordan.Data α V) (a x h : V) :
  (Obelisk.SealedApex.secondPart fun (s : α) => Obelisk.SealedJordan.mode D a (Obelisk.SealedJordan.line D x h s)) =
    2 * D.form a (D.mul h h)
-/
#guard_msgs in
#check Obelisk.SealedJordan.second

/--
info: def Obelisk.SealedJordan.squares : {α : Type} →
  [inst : Lean.Grind.Field α] → {V : Type} → Obelisk.SealedJordan.Data α V → List (α × V) → V :=
fun {α : Type} [Lean.Grind.Field α] {V : Type} (D : Obelisk.SealedJordan.Data α V) (x : List (α × V)) =>
  List.brecOn x (Obelisk.SealedJordan.squares._f D)
-/
#guard_msgs in
#print Obelisk.SealedJordan.squares

/--
info: def Obelisk.SealedJordan.laplacian : {α : Type} →
  [inst : Lean.Grind.Field α] → {V : Type} → Obelisk.SealedJordan.Data α V → V → V → List (α × V) → α :=
fun {α : Type} [Lean.Grind.Field α] {V : Type} (D : Obelisk.SealedJordan.Data α V) (a x : V) (x_1 : List (α × V)) =>
  List.brecOn x_1 (Obelisk.SealedJordan.laplacian._f D a x)
-/
#guard_msgs in
#print Obelisk.SealedJordan.laplacian

/--
info: 'Obelisk.SealedJordan.laplacian_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.SealedJordan.laplacian_eq

/--
info: Obelisk.SealedJordan.laplacian_eq {α : Type} [Lean.Grind.Field α] {V : Type} (D : Obelisk.SealedJordan.Data α V)
  (a x : V) (L : List (α × V)) :
  Obelisk.SealedJordan.laplacian D a x L = 2 * D.form a (Obelisk.SealedJordan.squares D L)
-/
#guard_msgs in
#check Obelisk.SealedJordan.laplacian_eq

/--
info: 'Obelisk.SealedJordan.harmonic' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.SealedJordan.harmonic

/--
info: Obelisk.SealedJordan.harmonic {α : Type} [Lean.Grind.Field α] {V : Type} (D : Obelisk.SealedJordan.Data α V) (a x : V)
  (L : List (α × V)) (κ : α) (casimir : Obelisk.SealedJordan.squares D L = D.smul κ D.e)
  (traceless : D.form a D.e = 0) : Obelisk.SealedJordan.laplacian D a x L = 0
-/
#guard_msgs in
#check Obelisk.SealedJordan.harmonic

/--
info: def Obelisk.SealedJordan.law : {α : Type} →
  [inst : Lean.Grind.Field α] → {V : Type} → Obelisk.SealedJordan.Data α V → α → α → V → V :=
fun {α : Type} [Lean.Grind.Field α] {V : Type} (D : Obelisk.SealedJordan.Data α V) (r s : α) (y : V) =>
  D.add (D.smul s y) (D.smul ((1 - s) * D.form y D.e / r) D.e)
-/
#guard_msgs in
#print Obelisk.SealedJordan.law

/--
info: 'Obelisk.SealedJordan.law_flux' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.SealedJordan.law_flux

/--
info: Obelisk.SealedJordan.law_flux {α : Type} [Lean.Grind.Field α] {V : Type} (D : Obelisk.SealedJordan.Data α V) (r s : α)
  (a x c : V) :
  D.form (Obelisk.SealedJordan.law D r s (D.smul 2 (D.mul a x))) c =
    2 * s * D.form a (D.mul x c) + 2 * (1 - s) / r * D.form a x * D.form D.e c
-/
#guard_msgs in
#check Obelisk.SealedJordan.law_flux

/--
info: 'Obelisk.SealedJordan.gradient' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.SealedJordan.gradient

/--
info: Obelisk.SealedJordan.gradient {α : Type} [Lean.Grind.Field α] {V : Type} (D : Obelisk.SealedJordan.Data α V)
  [Lean.Grind.IsCharP α 0] (a x h : V) :
  (Obelisk.SealedApex.linearPart fun (s : α) => Obelisk.SealedJordan.mode D a (Obelisk.SealedJordan.line D x h s)) =
    2 * D.form (D.mul a x) h
-/
#guard_msgs in
#check Obelisk.SealedJordan.gradient

/--
info: 'Obelisk.SealedJordan.flux' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.SealedJordan.flux

/--
info: Obelisk.SealedJordan.flux {α : Type} [Lean.Grind.Field α] {V : Type} (D : Obelisk.SealedJordan.Data α V)
  [Lean.Grind.IsCharP α 0] (a x c : V) :
  (Obelisk.SealedApex.linearPart fun (s : α) => Obelisk.SealedJordan.mode D a (Obelisk.SealedJordan.line D x c s)) =
    2 * D.form a (D.mul x c)
-/
#guard_msgs in
#check Obelisk.SealedJordan.flux

/--
info: 'Obelisk.SealedJordan.sealed_of_zero_product' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.SealedJordan.sealed_of_zero_product

/--
info: Obelisk.SealedJordan.sealed_of_zero_product {α : Type} [Lean.Grind.Field α] {V : Type}
  (D : Obelisk.SealedJordan.Data α V) [Lean.Grind.IsCharP α 0] (a x c : V) (h : D.mul x c = D.smul 0 c) :
  (Obelisk.SealedApex.linearPart fun (s : α) => Obelisk.SealedJordan.mode D a (Obelisk.SealedJordan.line D x c s)) = 0
-/
#guard_msgs in
#check Obelisk.SealedJordan.sealed_of_zero_product

/--
info: 'Obelisk.SealedJordan.only_unit_law_seals' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.SealedJordan.only_unit_law_seals

/--
info: Obelisk.SealedJordan.only_unit_law_seals {α : Type} [Lean.Grind.Field α] {V : Type} (D : Obelisk.SealedJordan.Data α V)
  [Lean.Grind.IsCharP α 0] (r s : α) (a x c : V) (hr : r ≠ 0) (hxc : D.mul x c = D.smul 0 c) (hax : D.form a x ≠ 0)
  (hec : D.form D.e c ≠ 0) : D.form (Obelisk.SealedJordan.law D r s (D.smul 2 (D.mul a x))) c = 0 ↔ s = 1
-/
#guard_msgs in
#check Obelisk.SealedJordan.only_unit_law_seals

/--
info: def Obelisk.SealedJordan.spin3 : {α : Type} → [inst : Lean.Grind.Field α] → Obelisk.SealedJordan.Data α (α × α × α) :=
fun {α : Type} [Lean.Grind.Field α] =>
  {
    add := fun (x x_1 : α × α × α) =>
      match x with
      | (a, b, c) =>
        match x_1 with
        | (a', b', c') => (a + a', b + b', c + c'),
    smul := fun (k : α) (x : α × α × α) =>
      match x with
      | (a, b, c) => (k * a, k * b, k * c),
    mul := fun (x x_1 : α × α × α) =>
      match x with
      | (a, b, c) =>
        match x_1 with
        | (a', b', c') => (a * a' + b * b' + c * c', a * b' + a' * b, a * c' + a' * c),
    form := fun (x x_1 : α × α × α) =>
      match x with
      | (a, b, c) =>
        match x_1 with
        | (a', b', c') => 2 * (a * a' + b * b' + c * c'),
    e := (1, 0, 0), form_add := ⋯, form_smul := ⋯, form_comm := ⋯, mul_comm := ⋯, mul_add := ⋯, mul_smul := ⋯,
    form_assoc := ⋯, mul_e := ⋯ }
-/
#guard_msgs in
#print Obelisk.SealedJordan.spin3

/--
info: 'Obelisk.SealedJordan.spin3_mode' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.SealedJordan.spin3_mode

/--
info: Obelisk.SealedJordan.spin3_mode {α : Type} [Lean.Grind.Field α] (t x y : α) :
  Obelisk.SealedJordan.mode Obelisk.SealedJordan.spin3 (0, 1, 0) (t, x, y) = 4 * Obelisk.SealedApex.mode x y t
-/
#guard_msgs in
#check Obelisk.SealedJordan.spin3_mode

/--
info: 'Obelisk.SealedJordan.spin3_casimir' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.SealedJordan.spin3_casimir

/--
info: Obelisk.SealedJordan.spin3_casimir {α : Type} [Lean.Grind.Field α] :
  Obelisk.SealedJordan.squares Obelisk.SealedJordan.spin3 [(1 / 2, 1, 0, 0), (1 / 2, 0, 1, 0), (1 / 2, 0, 0, 1)] =
    Obelisk.SealedJordan.spin3.smul (3 / 2) Obelisk.SealedJordan.spin3.e
-/
#guard_msgs in
#check Obelisk.SealedJordan.spin3_casimir

/--
info: 'Obelisk.SealedJordan.spin3_wall_pair' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.SealedJordan.spin3_wall_pair

/--
info: Obelisk.SealedJordan.spin3_wall_pair {α : Type} [Lean.Grind.Field α] (t x y : α) (wall : t * t = x * x + y * y) :
  Obelisk.SealedJordan.spin3.form (t, x, y) (t, -x, -y) = 0 ∧
    Obelisk.SealedJordan.spin3.mul (t, x, y) (t, -x, -y) = Obelisk.SealedJordan.spin3.smul 0 (t, -x, -y)
-/
#guard_msgs in
#check Obelisk.SealedJordan.spin3_wall_pair

/--
info: 'Obelisk.SealedJordan.spin3_harmonic' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.SealedJordan.spin3_harmonic

/--
info: Obelisk.SealedJordan.spin3_harmonic {α : Type} [Lean.Grind.Field α] (a₁ a₂ : α) (p : α × α × α) :
  Obelisk.SealedJordan.laplacian Obelisk.SealedJordan.spin3 (0, a₁, a₂) p
      [(1 / 2, 1, 0, 0), (1 / 2, 0, 1, 0), (1 / 2, 0, 0, 1)] =
    0
-/
#guard_msgs in
#check Obelisk.SealedJordan.spin3_harmonic

/--
info: 'Obelisk.SealedJordan.spin3_sealed' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.SealedJordan.spin3_sealed

/--
info: Obelisk.SealedJordan.spin3_sealed {α : Type} [Lean.Grind.Field α] [Lean.Grind.IsCharP α 0] (a₁ a₂ t x y : α)
  (wall : t * t = x * x + y * y) :
  (Obelisk.SealedApex.linearPart fun (s : α) =>
      Obelisk.SealedJordan.mode Obelisk.SealedJordan.spin3 (0, a₁, a₂)
        (Obelisk.SealedJordan.line Obelisk.SealedJordan.spin3 (t, x, y) (t, -x, -y) s)) =
    0
-/
#guard_msgs in
#check Obelisk.SealedJordan.spin3_sealed

/--
info: def Obelisk.SealedJordan.Lorentz.dot : {α : Type} → [Lean.Grind.Field α] → List α → List α → α :=
fun {α : Type} [Lean.Grind.Field α] (x x_1 : List α) =>
  List.brecOn (motive := fun (x : List α) => List α → α) x Obelisk.SealedJordan.Lorentz.dot._f x_1
-/
#guard_msgs in
#print Obelisk.SealedJordan.Lorentz.dot

/--
info: def Obelisk.SealedJordan.Lorentz.bump : {α : Type} → [Lean.Grind.Field α] → List α → Nat → α → List α :=
fun {α : Type} [Lean.Grind.Field α] (x : List α) (x_1 : Nat) (x_2 : α) =>
  List.brecOn (motive := fun (x : List α) => Nat → α → List α) x Obelisk.SealedJordan.Lorentz.bump._f x_1 x_2
-/
#guard_msgs in
#print Obelisk.SealedJordan.Lorentz.bump

/--
info: def Obelisk.SealedJordan.Lorentz.sumTo : {α : Type} → [Lean.Grind.Field α] → Nat → (Nat → α) → α :=
fun {α : Type} [Lean.Grind.Field α] (x : Nat) (x_1 : Nat → α) =>
  Nat.brecOn (motive := fun (x : Nat) => (Nat → α) → α) x Obelisk.SealedJordan.Lorentz.sumTo._f x_1
-/
#guard_msgs in
#print Obelisk.SealedJordan.Lorentz.sumTo

/--
info: def Obelisk.SealedJordan.Lorentz.unit : {α : Type} → [Lean.Grind.Field α] → Nat → Nat → List α :=
fun {α : Type} [Lean.Grind.Field α] (x x_1 : Nat) =>
  Nat.brecOn (motive := fun (x : Nat) => Nat → List α) x Obelisk.SealedJordan.Lorentz.unit._f x_1
-/
#guard_msgs in
#print Obelisk.SealedJordan.Lorentz.unit

/--
info: def Obelisk.SealedJordan.Lorentz.mode : {α : Type} → [Lean.Grind.Field α] → List α → α → List α → α :=
fun {α : Type} [Lean.Grind.Field α] (a : List α) (t : α) (v : List α) => t * Obelisk.SealedJordan.Lorentz.dot a v
-/
#guard_msgs in
#print Obelisk.SealedJordan.Lorentz.mode

/--
info: def Obelisk.SealedJordan.Lorentz.wall : {α : Type} → [Lean.Grind.Field α] → α → α → List α → α :=
fun {α : Type} [Lean.Grind.Field α] (k t : α) (v : List α) => Obelisk.SealedJordan.Lorentz.dot v v - k * k * t * t
-/
#guard_msgs in
#print Obelisk.SealedJordan.Lorentz.wall

/--
info: def Obelisk.SealedJordan.Lorentz.flux : {α : Type} →
  [Lean.Grind.Field α] → (α → List α → α) → (α → List α → α) → α → List α → α :=
fun {α : Type} [Lean.Grind.Field α] (p q : α → List α → α) (t : α) (v : List α) =>
  ((Obelisk.SealedApex.linearPart fun (s : α) => p (t + s) v) *
      Obelisk.SealedApex.linearPart fun (s : α) => q (t + s) v) +
    Obelisk.SealedJordan.Lorentz.sumTo v.length fun (i : Nat) =>
      (Obelisk.SealedApex.linearPart fun (s : α) => p t (Obelisk.SealedJordan.Lorentz.bump v i s)) *
        Obelisk.SealedApex.linearPart fun (s : α) => q t (Obelisk.SealedJordan.Lorentz.bump v i s)
-/
#guard_msgs in
#print Obelisk.SealedJordan.Lorentz.flux

/--
info: def Obelisk.SealedJordan.Lorentz.entry : {α : Type} → [Lean.Grind.Field α] → List α → List α → Nat → α :=
fun {α : Type} [Lean.Grind.Field α] (x x_1 : List α) (x_2 : Nat) =>
  List.brecOn (motive := fun (x : List α) => List α → Nat → α) x Obelisk.SealedJordan.Lorentz.entry._f x_1 x_2
-/
#guard_msgs in
#print Obelisk.SealedJordan.Lorentz.entry

/--
info: 'Obelisk.SealedJordan.Lorentz.dot_nil' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms Obelisk.SealedJordan.Lorentz.dot_nil

/--
info: Obelisk.SealedJordan.Lorentz.dot_nil {α : Type} [Lean.Grind.Field α] (a : List α) :
  Obelisk.SealedJordan.Lorentz.dot a [] = 0
-/
#guard_msgs in
#check Obelisk.SealedJordan.Lorentz.dot_nil

/--
info: 'Obelisk.SealedJordan.Lorentz.dot_bump' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.SealedJordan.Lorentz.dot_bump

/--
info: Obelisk.SealedJordan.Lorentz.dot_bump {α : Type} [Lean.Grind.Field α] (a v : List α) (i : Nat) (s : α) :
  Obelisk.SealedJordan.Lorentz.dot a (Obelisk.SealedJordan.Lorentz.bump v i s) =
    Obelisk.SealedJordan.Lorentz.dot a v + s * Obelisk.SealedJordan.Lorentz.entry a v i
-/
#guard_msgs in
#check Obelisk.SealedJordan.Lorentz.dot_bump

/--
info: 'Obelisk.SealedJordan.Lorentz.second_depth' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.SealedJordan.Lorentz.second_depth

/--
info: Obelisk.SealedJordan.Lorentz.second_depth {α : Type} [Lean.Grind.Field α] (a v : List α) (t : α) :
  (Obelisk.SealedApex.secondPart fun (s : α) => Obelisk.SealedJordan.Lorentz.mode a (t + s) v) = 0
-/
#guard_msgs in
#check Obelisk.SealedJordan.Lorentz.second_depth

/--
info: 'Obelisk.SealedJordan.Lorentz.second_horizontal' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.SealedJordan.Lorentz.second_horizontal

/--
info: Obelisk.SealedJordan.Lorentz.second_horizontal {α : Type} [Lean.Grind.Field α] (a v : List α) (t : α) (i : Nat) :
  (Obelisk.SealedApex.secondPart fun (s : α) =>
      Obelisk.SealedJordan.Lorentz.mode a t (Obelisk.SealedJordan.Lorentz.bump v i s)) =
    0
-/
#guard_msgs in
#check Obelisk.SealedJordan.Lorentz.second_horizontal

/--
info: 'Obelisk.SealedJordan.Lorentz.length_unit' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms Obelisk.SealedJordan.Lorentz.length_unit

/--
info: Obelisk.SealedJordan.Lorentz.length_unit {α : Type} [Lean.Grind.Field α] (n j : Nat) :
  (Obelisk.SealedJordan.Lorentz.unit n j).length = n
-/
#guard_msgs in
#check Obelisk.SealedJordan.Lorentz.length_unit

/--
info: 'Obelisk.SealedJordan.Lorentz.dot_zeros' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.SealedJordan.Lorentz.dot_zeros

/--
info: Obelisk.SealedJordan.Lorentz.dot_zeros {α : Type} [Lean.Grind.Field α] (a : List α) (n : Nat) :
  Obelisk.SealedJordan.Lorentz.dot a (List.replicate n 0) = 0
-/
#guard_msgs in
#check Obelisk.SealedJordan.Lorentz.dot_zeros

/--
info: 'Obelisk.SealedJordan.Lorentz.dot_unit' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.SealedJordan.Lorentz.dot_unit

/--
info: Obelisk.SealedJordan.Lorentz.dot_unit {α : Type} [Lean.Grind.Field α] (a : List α) (n j : Nat) (hj : j < n) :
  Obelisk.SealedJordan.Lorentz.dot a (Obelisk.SealedJordan.Lorentz.unit n j) = a.getD j 0
-/
#guard_msgs in
#check Obelisk.SealedJordan.Lorentz.dot_unit

/--
info: 'Obelisk.SealedJordan.Lorentz.dot_unit_self' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.SealedJordan.Lorentz.dot_unit_self

/--
info: Obelisk.SealedJordan.Lorentz.dot_unit_self {α : Type} [Lean.Grind.Field α] (n j : Nat) (hj : j < n) :
  Obelisk.SealedJordan.Lorentz.dot (Obelisk.SealedJordan.Lorentz.unit n j) (Obelisk.SealedJordan.Lorentz.unit n j) = 1
-/
#guard_msgs in
#check Obelisk.SealedJordan.Lorentz.dot_unit_self

/--
info: 'Obelisk.SealedJordan.Lorentz.index_of_entry' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms Obelisk.SealedJordan.Lorentz.index_of_entry

/--
info: Obelisk.SealedJordan.Lorentz.index_of_entry {α : Type} [Lean.Grind.Field α] (a : List α) (j : Nat)
  (hj : a.getD j 0 ≠ 0) : j < a.length
-/
#guard_msgs in
#check Obelisk.SealedJordan.Lorentz.index_of_entry

/--
info: 'Obelisk.SealedJordan.Lorentz.dot_scale' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.SealedJordan.Lorentz.dot_scale

/--
info: Obelisk.SealedJordan.Lorentz.dot_scale {α : Type} [Lean.Grind.Field α] (a v : List α) (c : α) :
  Obelisk.SealedJordan.Lorentz.dot a (List.map (fun (x : α) => c * x) v) = c * Obelisk.SealedJordan.Lorentz.dot a v
-/
#guard_msgs in
#check Obelisk.SealedJordan.Lorentz.dot_scale

/--
info: 'Obelisk.SealedJordan.Lorentz.dot_comm' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.SealedJordan.Lorentz.dot_comm

/--
info: Obelisk.SealedJordan.Lorentz.dot_comm {α : Type} [Lean.Grind.Field α] (a v : List α) :
  Obelisk.SealedJordan.Lorentz.dot a v = Obelisk.SealedJordan.Lorentz.dot v a
-/
#guard_msgs in
#check Obelisk.SealedJordan.Lorentz.dot_comm

/--
info: 'Obelisk.SealedJordan.Lorentz.horizontal_sum' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.SealedJordan.Lorentz.horizontal_sum

/--
info: Obelisk.SealedJordan.Lorentz.horizontal_sum {α : Type} [Lean.Grind.Field α] [Lean.Grind.IsCharP α 0] (a v : List α)
  (k t : α) :
  (Obelisk.SealedJordan.Lorentz.sumTo v.length fun (i : Nat) =>
      (Obelisk.SealedApex.linearPart fun (s : α) =>
          Obelisk.SealedJordan.Lorentz.mode a t (Obelisk.SealedJordan.Lorentz.bump v i s)) *
        Obelisk.SealedApex.linearPart fun (s : α) =>
          Obelisk.SealedJordan.Lorentz.wall k t (Obelisk.SealedJordan.Lorentz.bump v i s)) =
    2 * t * Obelisk.SealedJordan.Lorentz.dot a v
-/
#guard_msgs in
#check Obelisk.SealedJordan.Lorentz.horizontal_sum

/--
info: 'Obelisk.SealedJordan.Lorentz.flux_value' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.SealedJordan.Lorentz.flux_value

/--
info: Obelisk.SealedJordan.Lorentz.flux_value {α : Type} [Lean.Grind.Field α] [Lean.Grind.IsCharP α 0] (a v : List α)
  (k t : α) :
  Obelisk.SealedJordan.Lorentz.flux (Obelisk.SealedJordan.Lorentz.mode a) (Obelisk.SealedJordan.Lorentz.wall k) t v =
    2 * t * Obelisk.SealedJordan.Lorentz.dot a v * (1 - k * k)
-/
#guard_msgs in
#check Obelisk.SealedJordan.Lorentz.flux_value

/--
info: 'Obelisk.SealedJordan.Lorentz.three_dimensions' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.SealedJordan.Lorentz.three_dimensions

/--
info: Obelisk.SealedJordan.Lorentz.three_dimensions {α : Type} [Lean.Grind.Field α] [Lean.Grind.IsCharP α 0] (k x y z : α) :
  Obelisk.SealedJordan.Lorentz.flux (Obelisk.SealedJordan.Lorentz.mode [1, 0]) (Obelisk.SealedJordan.Lorentz.wall k) z
      [x, y] =
    Obelisk.SealedApex.flux k x y z
-/
#guard_msgs in
#check Obelisk.SealedJordan.Lorentz.three_dimensions

/--
info: 'Obelisk.SealedJordan.Lorentz.sealed_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.SealedJordan.Lorentz.sealed_iff

/--
info: Obelisk.SealedJordan.Lorentz.sealed_iff {α : Type} [Lean.Grind.Field α] [Lean.Grind.IsCharP α 0] [LE α] [LT α]
  [Std.IsLinearOrder α] [Std.LawfulOrderLT α] [Lean.Grind.OrderedRing α] (a : List α) (j : Nat) (hj : a.getD j 0 ≠ 0)
  (k : α) (hk : 0 < k) :
  (∀ (t : α) (v : List α),
      v.length = a.length →
        0 < t →
          Obelisk.SealedJordan.Lorentz.wall k t v = 0 →
            Obelisk.SealedJordan.Lorentz.flux (Obelisk.SealedJordan.Lorentz.mode a)
                (Obelisk.SealedJordan.Lorentz.wall k) t v =
              0) ↔
    k * k = 1
-/
#guard_msgs in
#check Obelisk.SealedJordan.Lorentz.sealed_iff

/--
info: def Obelisk.SealedJordan.Sym.msum : {α : Type} → [Lean.Grind.Field α] → Nat → (Nat → α) → α :=
fun {α : Type} [Lean.Grind.Field α] (x : Nat) (x_1 : Nat → α) =>
  Nat.brecOn (motive := fun (x : Nat) => (Nat → α) → α) x Obelisk.SealedJordan.Sym.msum._f x_1
-/
#guard_msgs in
#print Obelisk.SealedJordan.Sym.msum

/--
info: 'Obelisk.SealedJordan.Sym.msum_add' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.SealedJordan.Sym.msum_add

/--
info: Obelisk.SealedJordan.Sym.msum_add {α : Type} [Lean.Grind.Field α] (n : Nat) (f g : Nat → α) :
  (Obelisk.SealedJordan.Sym.msum n fun (k : Nat) => f k + g k) =
    Obelisk.SealedJordan.Sym.msum n f + Obelisk.SealedJordan.Sym.msum n g
-/
#guard_msgs in
#check Obelisk.SealedJordan.Sym.msum_add

/--
info: 'Obelisk.SealedJordan.Sym.msum_single' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.SealedJordan.Sym.msum_single

/--
info: Obelisk.SealedJordan.Sym.msum_single {α : Type} [Lean.Grind.Field α] (n m : Nat) (c : α) :
  (Obelisk.SealedJordan.Sym.msum n fun (k : Nat) => if k = m then c else 0) = if m < n then c else 0
-/
#guard_msgs in
#check Obelisk.SealedJordan.Sym.msum_single

/--
info: def Obelisk.SealedJordan.Sym.mmul : {α : Type} →
  [Lean.Grind.Field α] → Nat → (Nat → Nat → α) → (Nat → Nat → α) → Nat → Nat → α :=
fun {α : Type} [Lean.Grind.Field α] (n : Nat) (X Y : Nat → Nat → α) (i j : Nat) =>
  Obelisk.SealedJordan.Sym.msum n fun (k : Nat) => X i k * Y k j
-/
#guard_msgs in
#print Obelisk.SealedJordan.Sym.mmul

/--
info: def Obelisk.SealedJordan.Sym.jmul : {α : Type} →
  [Lean.Grind.Field α] → Nat → (Nat → Nat → α) → (Nat → Nat → α) → Nat → Nat → α :=
fun {α : Type} [Lean.Grind.Field α] (n : Nat) (X Y : Nat → Nat → α) (i j : Nat) =>
  (Obelisk.SealedJordan.Sym.mmul n X Y i j + Obelisk.SealedJordan.Sym.mmul n Y X i j) / 2
-/
#guard_msgs in
#print Obelisk.SealedJordan.Sym.jmul

/--
info: def Obelisk.SealedJordan.Sym.E : {α : Type} → [Lean.Grind.Field α] → Nat → Nat → Nat → Nat → α :=
fun {α : Type} [Lean.Grind.Field α] (p q k l : Nat) => if k = p ∧ l = q then 1 else 0
-/
#guard_msgs in
#print Obelisk.SealedJordan.Sym.E

/--
info: 'Obelisk.SealedJordan.Sym.mmul_E' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.SealedJordan.Sym.mmul_E

/--
info: Obelisk.SealedJordan.Sym.mmul_E {α : Type} [Lean.Grind.Field α] (n p q u v k l : Nat) :
  Obelisk.SealedJordan.Sym.mmul n (Obelisk.SealedJordan.Sym.E p q) (Obelisk.SealedJordan.Sym.E u v) k l =
    if k = p ∧ l = v ∧ q = u ∧ q < n then 1 else 0
-/
#guard_msgs in
#check Obelisk.SealedJordan.Sym.mmul_E

/--
info: 'Obelisk.SealedJordan.Sym.msum_congr' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.SealedJordan.Sym.msum_congr

/--
info: Obelisk.SealedJordan.Sym.msum_congr {α : Type} [Lean.Grind.Field α] (n : Nat) (f g : Nat → α)
  (h : ∀ (i : Nat), i < n → f i = g i) : Obelisk.SealedJordan.Sym.msum n f = Obelisk.SealedJordan.Sym.msum n g
-/
#guard_msgs in
#check Obelisk.SealedJordan.Sym.msum_congr

/--
info: def Obelisk.SealedJordan.Sym.num : {α : Type} → [Lean.Grind.Field α] → Nat → α :=
fun {α : Type} [Lean.Grind.Field α] (x : Nat) => Nat.brecOn x Obelisk.SealedJordan.Sym.num._f
-/
#guard_msgs in
#print Obelisk.SealedJordan.Sym.num

/--
info: 'Obelisk.SealedJordan.Sym.msum_const' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.SealedJordan.Sym.msum_const

/--
info: Obelisk.SealedJordan.Sym.msum_const {α : Type} [Lean.Grind.Field α] (n : Nat) (c : α) :
  (Obelisk.SealedJordan.Sym.msum n fun (x : Nat) => c) = Obelisk.SealedJordan.Sym.num n * c
-/
#guard_msgs in
#check Obelisk.SealedJordan.Sym.msum_const

/--
info: 'Obelisk.SealedJordan.Sym.msum_smul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.SealedJordan.Sym.msum_smul

/--
info: Obelisk.SealedJordan.Sym.msum_smul {α : Type} [Lean.Grind.Field α] (n : Nat) (c : α) (f : Nat → α) :
  (Obelisk.SealedJordan.Sym.msum n fun (k : Nat) => c * f k) = c * Obelisk.SealedJordan.Sym.msum n f
-/
#guard_msgs in
#check Obelisk.SealedJordan.Sym.msum_smul

/--
info: def Obelisk.SealedJordan.Sym.B : {α : Type} → [Lean.Grind.Field α] → Nat → Nat → Nat → Nat → α :=
fun {α : Type} [Lean.Grind.Field α] (p q k l : Nat) =>
  Obelisk.SealedJordan.Sym.E p q k l + Obelisk.SealedJordan.Sym.E q p k l
-/
#guard_msgs in
#print Obelisk.SealedJordan.Sym.B

/--
info: 'Obelisk.SealedJordan.Sym.jmul_self' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.SealedJordan.Sym.jmul_self

/--
info: Obelisk.SealedJordan.Sym.jmul_self {α : Type} [Lean.Grind.Field α] [Lean.Grind.IsCharP α 0] (n : Nat)
  (X : Nat → Nat → α) (k l : Nat) : Obelisk.SealedJordan.Sym.jmul n X X k l = Obelisk.SealedJordan.Sym.mmul n X X k l
-/
#guard_msgs in
#check Obelisk.SealedJordan.Sym.jmul_self

/--
info: 'Obelisk.SealedJordan.Sym.diag_square' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.SealedJordan.Sym.diag_square

/--
info: Obelisk.SealedJordan.Sym.diag_square {α : Type} [Lean.Grind.Field α] [Lean.Grind.IsCharP α 0] (n i k l : Nat)
  (hi : i < n) :
  Obelisk.SealedJordan.Sym.jmul n (Obelisk.SealedJordan.Sym.E i i) (Obelisk.SealedJordan.Sym.E i i) k l =
    Obelisk.SealedJordan.Sym.E i i k l
-/
#guard_msgs in
#check Obelisk.SealedJordan.Sym.diag_square

/--
info: 'Obelisk.SealedJordan.Sym.off_square' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.SealedJordan.Sym.off_square

/--
info: Obelisk.SealedJordan.Sym.off_square {α : Type} [Lean.Grind.Field α] [Lean.Grind.IsCharP α 0] (n i j k l : Nat)
  (hi : i < n) (hj : j < n) (hij : i ≠ j) :
  Obelisk.SealedJordan.Sym.jmul n (Obelisk.SealedJordan.Sym.B i j) (Obelisk.SealedJordan.Sym.B i j) k l =
    Obelisk.SealedJordan.Sym.E i i k l + Obelisk.SealedJordan.Sym.E j j k l
-/
#guard_msgs in
#check Obelisk.SealedJordan.Sym.off_square

/--
info: 'Obelisk.SealedJordan.Sym.diag_sum' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.SealedJordan.Sym.diag_sum

/--
info: Obelisk.SealedJordan.Sym.diag_sum {α : Type} [Lean.Grind.Field α] (n k l : Nat) :
  (Obelisk.SealedJordan.Sym.msum n fun (i : Nat) => Obelisk.SealedJordan.Sym.E i i k l) = if k = l ∧ k < n then 1 else 0
-/
#guard_msgs in
#check Obelisk.SealedJordan.Sym.diag_sum

/--
info: 'Obelisk.SealedJordan.Sym.pair_sum' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.SealedJordan.Sym.pair_sum

/--
info: Obelisk.SealedJordan.Sym.pair_sum {α : Type} [Lean.Grind.Field α] (n k l : Nat) :
  (Obelisk.SealedJordan.Sym.msum n fun (j : Nat) =>
      Obelisk.SealedJordan.Sym.msum j fun (i : Nat) =>
        Obelisk.SealedJordan.Sym.E i i k l + Obelisk.SealedJordan.Sym.E j j k l) =
    Obelisk.SealedJordan.Sym.num (n - 1) * if k = l ∧ k < n then 1 else 0
-/
#guard_msgs in
#check Obelisk.SealedJordan.Sym.pair_sum

/--
info: 'Obelisk.SealedJordan.Sym.off_sum' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.SealedJordan.Sym.off_sum

/--
info: Obelisk.SealedJordan.Sym.off_sum {α : Type} [Lean.Grind.Field α] [Lean.Grind.IsCharP α 0] (n j k l : Nat) (hj : j < n) :
  (Obelisk.SealedJordan.Sym.msum j fun (i : Nat) =>
      1 / 2 * Obelisk.SealedJordan.Sym.jmul n (Obelisk.SealedJordan.Sym.B i j) (Obelisk.SealedJordan.Sym.B i j) k l) =
    1 / 2 *
      Obelisk.SealedJordan.Sym.msum j fun (i : Nat) =>
        Obelisk.SealedJordan.Sym.E i i k l + Obelisk.SealedJordan.Sym.E j j k l
-/
#guard_msgs in
#check Obelisk.SealedJordan.Sym.off_sum

/--
info: def Obelisk.SealedJordan.Sym.tr : {α : Type} → [Lean.Grind.Field α] → Nat → (Nat → Nat → α) → α :=
fun {α : Type} [Lean.Grind.Field α] (n : Nat) (X : Nat → Nat → α) =>
  Obelisk.SealedJordan.Sym.msum n fun (k : Nat) => X k k
-/
#guard_msgs in
#print Obelisk.SealedJordan.Sym.tr

/--
info: 'Obelisk.SealedJordan.Sym.tr_E' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.SealedJordan.Sym.tr_E

/--
info: Obelisk.SealedJordan.Sym.tr_E {α : Type} [Lean.Grind.Field α] (n i : Nat) (hi : i < n) :
  Obelisk.SealedJordan.Sym.tr n (Obelisk.SealedJordan.Sym.E i i) = 1
-/
#guard_msgs in
#check Obelisk.SealedJordan.Sym.tr_E

/--
info: 'Obelisk.SealedJordan.Sym.norms' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.SealedJordan.Sym.norms

/--
info: Obelisk.SealedJordan.Sym.norms {α : Type} [Lean.Grind.Field α] [Lean.Grind.IsCharP α 0] (n i j : Nat) (hi : i < n)
  (hj : j < n) (hij : i ≠ j) :
  Obelisk.SealedJordan.Sym.tr n
        (Obelisk.SealedJordan.Sym.jmul n (Obelisk.SealedJordan.Sym.E i i) (Obelisk.SealedJordan.Sym.E i i)) =
      1 ∧
    Obelisk.SealedJordan.Sym.tr n
        (Obelisk.SealedJordan.Sym.jmul n (Obelisk.SealedJordan.Sym.B i j) (Obelisk.SealedJordan.Sym.B i j)) =
      2
-/
#guard_msgs in
#check Obelisk.SealedJordan.Sym.norms

/--
info: 'Obelisk.SealedJordan.Sym.casimir' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.SealedJordan.Sym.casimir

/--
info: Obelisk.SealedJordan.Sym.casimir {α : Type} [Lean.Grind.Field α] [Lean.Grind.IsCharP α 0] (n k l : Nat) :
  ((Obelisk.SealedJordan.Sym.msum n fun (i : Nat) =>
        Obelisk.SealedJordan.Sym.jmul n (Obelisk.SealedJordan.Sym.E i i) (Obelisk.SealedJordan.Sym.E i i) k l) +
      Obelisk.SealedJordan.Sym.msum n fun (j : Nat) =>
        Obelisk.SealedJordan.Sym.msum j fun (i : Nat) =>
          1 / 2 *
            Obelisk.SealedJordan.Sym.jmul n (Obelisk.SealedJordan.Sym.B i j) (Obelisk.SealedJordan.Sym.B i j) k l) =
    if k = l ∧ k < n then (Obelisk.SealedJordan.Sym.num n + 1) / 2 else 0
-/
#guard_msgs in
#check Obelisk.SealedJordan.Sym.casimir

/-! ## Obelisk.Readings.SealedJordan — `Obelisk/Readings/SealedJordan.lean` -/

/--
info: structure Obelisk.SealedJordan.Data (α V : Type) [Lean.Grind.Field α] : Type
number of parameters: 3
fields:
  Obelisk.SealedJordan.Data.add : V → V → V
  Obelisk.SealedJordan.Data.smul : α → V → V
  Obelisk.SealedJordan.Data.mul : V → V → V
  Obelisk.SealedJordan.Data.form : V → V → α
  Obelisk.SealedJordan.Data.e : V
  Obelisk.SealedJordan.Data.form_add : ∀ (x y z : V), self.form (self.add x y) z = self.form x z + self.form y z
  Obelisk.SealedJordan.Data.form_smul : ∀ (c : α) (x z : V), self.form (self.smul c x) z = c * self.form x z
  Obelisk.SealedJordan.Data.form_comm : ∀ (x y : V), self.form x y = self.form y x
  Obelisk.SealedJordan.Data.mul_comm : ∀ (x y : V), self.mul x y = self.mul y x
  Obelisk.SealedJordan.Data.mul_add : ∀ (x y z : V), self.mul (self.add x y) z = self.add (self.mul x z) (self.mul y z)
  Obelisk.SealedJordan.Data.mul_smul : ∀ (c : α) (x z : V), self.mul (self.smul c x) z = self.smul c (self.mul x z)
  Obelisk.SealedJordan.Data.form_assoc : ∀ (x y z : V), self.form (self.mul x y) z = self.form x (self.mul y z)
  Obelisk.SealedJordan.Data.mul_e : ∀ (x : V), self.mul self.e x = x
constructor:
  Obelisk.SealedJordan.Data.mk {α V : Type} [Lean.Grind.Field α] (add : V → V → V) (smul : α → V → V) (mul : V → V → V)
    (form : V → V → α) (e : V) (form_add : ∀ (x y z : V), form (add x y) z = form x z + form y z)
    (form_smul : ∀ (c : α) (x z : V), form (smul c x) z = c * form x z) (form_comm : ∀ (x y : V), form x y = form y x)
    (mul_comm : ∀ (x y : V), mul x y = mul y x) (mul_add : ∀ (x y z : V), mul (add x y) z = add (mul x z) (mul y z))
    (mul_smul : ∀ (c : α) (x z : V), mul (smul c x) z = smul c (mul x z))
    (form_assoc : ∀ (x y z : V), form (mul x y) z = form x (mul y z)) (mul_e : ∀ (x : V), mul e x = x) :
    Obelisk.SealedJordan.Data α V
-/
#guard_msgs in
#print Obelisk.SealedJordan.Data
