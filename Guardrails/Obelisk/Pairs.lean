import Obelisk.Pairs

/-! # Guard entries for `Obelisk.Pairs`. See `Guardrails.lean` for the rules. -/

set_option pp.funBinderTypes true
set_option pp.coercions.types true

/-! ## Two setpoints name one cell; endpoint totals lose the pairing — `Obelisk/Pairs.lean` -/

/--
info: def Obelisk.pairX : {α Θ : Type} → [Lean.Grind.CommRing α] → Obelisk.Pt α Θ → α :=
fun {α Θ : Type} [Lean.Grind.CommRing α] (p : Obelisk.Pt α Θ) => 1 - p.h
-/
#guard_msgs in
#print Obelisk.pairX

/--
info: def Obelisk.pairY : {α Θ : Type} → Obelisk.Pt α Θ → α :=
fun {α Θ : Type} (p : Obelisk.Pt α Θ) => p.r
-/
#guard_msgs in
#print Obelisk.pairY

/--
info: def Obelisk.ofPair : {α Θ : Type} → [Lean.Grind.CommRing α] → α → α → Θ → Obelisk.Pt α Θ :=
fun {α Θ : Type} [Lean.Grind.CommRing α] (x y : α) (θ : Θ) => { r := y, θ := θ, h := 1 - x }
-/
#guard_msgs in
#print Obelisk.ofPair

/--
info: 'Obelisk.ofPair_pair' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.ofPair_pair

/--
info: Obelisk.ofPair_pair {α Θ : Type} [Lean.Grind.CommRing α] (p : Obelisk.Pt α Θ) :
  Obelisk.ofPair (Obelisk.pairX p) (Obelisk.pairY p) p.θ = p
-/
#guard_msgs in
#check Obelisk.ofPair_pair

/--
info: 'Obelisk.pair_ofPair' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.pair_ofPair

/--
info: Obelisk.pair_ofPair {α Θ : Type} [Lean.Grind.CommRing α] (x y : α) (θ : Θ) :
  Obelisk.pairX (Obelisk.ofPair x y θ) = x ∧ Obelisk.pairY (Obelisk.ofPair x y θ) = y ∧ (Obelisk.ofPair x y θ).θ = θ
-/
#guard_msgs in
#check Obelisk.pair_ofPair

/--
info: 'Obelisk.pair_injective' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.pair_injective

/--
info: Obelisk.pair_injective {α Θ : Type} [Lean.Grind.CommRing α] (p q : Obelisk.Pt α Θ)
  (hx : Obelisk.pairX p = Obelisk.pairX q) (hy : Obelisk.pairY p = Obelisk.pairY q) (hθ : p.θ = q.θ) : p = q
-/
#guard_msgs in
#check Obelisk.pair_injective

/--
info: 'Obelisk.setpoints_ofPair' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.setpoints_ofPair

/--
info: Obelisk.setpoints_ofPair {α Θ : Type} [Lean.Grind.CommRing α] (x y : α) (θ : Θ) :
  Obelisk.radialSetpoint (Obelisk.ofPair x y θ) = Obelisk.ofPair x x θ ∧
    Obelisk.verticalSetpoint (Obelisk.ofPair x y θ) = Obelisk.ofPair y y θ
-/
#guard_msgs in
#check Obelisk.setpoints_ofPair

/--
info: 'Obelisk.setpoints_coincide_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.setpoints_coincide_iff

/--
info: Obelisk.setpoints_coincide_iff {α Θ : Type} [Lean.Grind.CommRing α] (p : Obelisk.Pt α Θ) :
  Obelisk.radialSetpoint p = Obelisk.verticalSetpoint p ↔ Obelisk.pairX p = Obelisk.pairY p
-/
#guard_msgs in
#check Obelisk.setpoints_coincide_iff

/--
info: 'Obelisk.departure_eq_pair' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.departure_eq_pair

/--
info: Obelisk.departure_eq_pair {α Θ : Type} [Lean.Grind.CommRing α] (p : Obelisk.Pt α Θ) :
  Obelisk.departure p = Obelisk.pairY p - Obelisk.pairX p
-/
#guard_msgs in
#check Obelisk.departure_eq_pair

/--
info: 'Obelisk.isCell_ofPair_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.isCell_ofPair_iff

/--
info: Obelisk.isCell_ofPair_iff {α Θ : Type} [Lean.Grind.CommRing α] [LE α] [LT α] [Std.IsLinearOrder α] [Std.LawfulOrderLT α]
  [Lean.Grind.OrderedRing α] (x y : α) (θ : Θ) : Obelisk.IsCell (Obelisk.ofPair x y θ) ↔ 0 < x ∧ x ≤ y ∧ y ≤ 1
-/
#guard_msgs in
#check Obelisk.isCell_ofPair_iff

/--
info: 'Obelisk.crossed_cells_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.crossed_cells_iff

/--
info: Obelisk.crossed_cells_iff {α Θ : Type} [Lean.Grind.CommRing α] [LE α] [LT α] [Std.IsLinearOrder α] [Std.LawfulOrderLT α]
  [Lean.Grind.OrderedRing α] (x y u v : α) (θ : Θ) (hp : Obelisk.IsCell (Obelisk.ofPair x y θ))
  (hq : Obelisk.IsCell (Obelisk.ofPair u v θ)) :
  Obelisk.IsCell (Obelisk.ofPair x v θ) ∧ Obelisk.IsCell (Obelisk.ofPair u y θ) ↔ x ≤ v ∧ u ≤ y
-/
#guard_msgs in
#check Obelisk.crossed_cells_iff

/--
info: 'Obelisk.one_anchor_pairings_admissible' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.one_anchor_pairings_admissible

/--
info: Obelisk.one_anchor_pairings_admissible {α Θ : Type} [Lean.Grind.CommRing α] [LE α] [LT α] [Std.IsLinearOrder α]
  [Std.LawfulOrderLT α] [Lean.Grind.OrderedRing α] (l a : α) (θ : Θ) (hl : 0 < l) (h9 : 9 * l ≤ 1) (h3a : 3 * l ≤ a)
  (ha : a ≤ 1) :
  (Obelisk.IsCell (Obelisk.ofPair l (9 * l) θ) ∧ Obelisk.IsCell (Obelisk.ofPair (3 * l) a θ)) ∧
    Obelisk.IsCell (Obelisk.ofPair l a θ) ∧ Obelisk.IsCell (Obelisk.ofPair (3 * l) (9 * l) θ)
-/
#guard_msgs in
#check Obelisk.one_anchor_pairings_admissible

/--
info: @[reducible] def Obelisk.Table : Type :=
List (Nat × Nat × Rat)
-/
#guard_msgs in
#print Obelisk.Table

/--
info: def Obelisk.radialTotal : Obelisk.Table → Nat → Rat :=
fun (s : Obelisk.Table) (k : Nat) =>
  List.foldr (fun (e : Nat × Nat × Rat) (acc : Rat) => (if e.fst = k then e.snd.snd else 0) + acc) 0 s
-/
#guard_msgs in
#print Obelisk.radialTotal

/--
info: def Obelisk.verticalTotal : Obelisk.Table → Nat → Rat :=
fun (s : Obelisk.Table) (k : Nat) =>
  List.foldr (fun (e : Nat × Nat × Rat) (acc : Rat) => (if e.snd.fst = k then e.snd.snd else 0) + acc) 0 s
-/
#guard_msgs in
#print Obelisk.verticalTotal

/--
info: def Obelisk.coincidentMass : Obelisk.Table → Rat :=
fun (s : Obelisk.Table) =>
  List.foldr (fun (e : Nat × Nat × Rat) (acc : Rat) => (if e.fst = e.snd.fst then e.snd.snd else 0) + acc) 0 s
-/
#guard_msgs in
#print Obelisk.coincidentMass

/--
info: 'Obelisk.swapped_pairs_same_totals' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.swapped_pairs_same_totals

/--
info: Obelisk.swapped_pairs_same_totals (i i' j j' k : Nat) (m : Rat) :
  Obelisk.radialTotal [(i, j, m), (i', j', m)] k = Obelisk.radialTotal [(i, j', m), (i', j, m)] k ∧
    Obelisk.verticalTotal [(i, j, m), (i', j', m)] k = Obelisk.verticalTotal [(i, j', m), (i', j, m)] k
-/
#guard_msgs in
#check Obelisk.swapped_pairs_same_totals

/--
info: def Obelisk.prepI : Obelisk.Table :=
[(1, 2, 1 / 2), (2, 3, 1 / 2)]
-/
#guard_msgs in
#print Obelisk.prepI

/--
info: def Obelisk.prepII : Obelisk.Table :=
[(1, 3, 1 / 2), (2, 2, 1 / 2)]
-/
#guard_msgs in
#print Obelisk.prepII

/--
info: 'Obelisk.table_same_totals' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.table_same_totals

/--
info: Obelisk.table_same_totals (k : Nat) :
  Obelisk.radialTotal Obelisk.prepI k = Obelisk.radialTotal Obelisk.prepII k ∧
    Obelisk.verticalTotal Obelisk.prepI k = Obelisk.verticalTotal Obelisk.prepII k
-/
#guard_msgs in
#check Obelisk.table_same_totals

/--
info: 'Obelisk.table_coincident_mass' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.table_coincident_mass

/--
info: Obelisk.table_coincident_mass : Obelisk.coincidentMass Obelisk.prepI = 0 ∧ Obelisk.coincidentMass Obelisk.prepII = 1 / 2
-/
#guard_msgs in
#check Obelisk.table_coincident_mass

/--
info: equations:
@[backward_defeq] theorem Obelisk.sumTo.eq_1 : ∀ (f : Nat → Rat), Obelisk.sumTo 0 f = 0
@[backward_defeq] theorem Obelisk.sumTo.eq_2 : ∀ (f : Nat → Rat) (n_2 : Nat),
  Obelisk.sumTo n_2.succ f = Obelisk.sumTo n_2 f + f n_2
-/
#guard_msgs in
#print equations Obelisk.sumTo

/--
info: 'Obelisk.sumTo_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.sumTo_zero

/--
info: Obelisk.sumTo_zero (n : Nat) (f : Nat → Rat) (h : ∀ (i : Nat), i < n → f i = 0) : Obelisk.sumTo n f = 0
-/
#guard_msgs in
#check Obelisk.sumTo_zero

/--
info: 'Obelisk.sumTo_sub' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.sumTo_sub

/--
info: Obelisk.sumTo_sub (n : Nat) (f g : Nat → Rat) :
  Obelisk.sumTo n f - Obelisk.sumTo n g = Obelisk.sumTo n fun (i : Nat) => f i - g i
-/
#guard_msgs in
#check Obelisk.sumTo_sub

/--
info: 'Obelisk.sumTo_single' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.sumTo_single

/--
info: Obelisk.sumTo_single (n j : Nat) (f : Nat → Rat) (hj : j < n) (h : ∀ (i : Nat), i < n → i ≠ j → f i = 0) :
  Obelisk.sumTo n f = f j
-/
#guard_msgs in
#check Obelisk.sumTo_single

/--
info: def Obelisk.ofTable : Obelisk.Table → Nat → Nat → Rat :=
fun (s : Obelisk.Table) (x y : Nat) =>
  List.foldr (fun (e : Nat × Nat × Rat) (acc : Rat) => (if e.fst = x ∧ e.snd.fst = y then e.snd.snd else 0) + acc) 0 s
-/
#guard_msgs in
#print Obelisk.ofTable
