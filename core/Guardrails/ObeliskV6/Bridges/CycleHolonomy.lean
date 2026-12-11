import ObeliskV6.Bridges.CycleHolonomy

/-! # Guard entries for `ObeliskV6.Bridges.CycleHolonomy`. See `Guardrails.lean` for the rules. -/

set_option pp.funBinderTypes true
set_option pp.coercions.types true

/-! ## ObeliskV6.Bridges.CycleHolonomy — `core/ObeliskV6/Bridges/CycleHolonomy.lean` -/

/--
info: def ObeliskV6.Bridges.CycleHolonomy.holN : {α : Type} →
  [Lean.Grind.Field α] →
    (Nat → Obelisk.ExteriorField.Port α) → Nat → Obelisk.ExteriorField.Port α → Obelisk.ExteriorField.Port α :=
fun {α : Type} [Lean.Grind.Field α] (P : Nat → Obelisk.ExteriorField.Port α) (x : Nat) =>
  Nat.brecOn (motive := fun (x : Nat) => Obelisk.ExteriorField.Port α → Obelisk.ExteriorField.Port α) x
    (ObeliskV6.Bridges.CycleHolonomy.holN._f P)
-/
#guard_msgs in
#print ObeliskV6.Bridges.CycleHolonomy.holN

/--
info: def ObeliskV6.Bridges.CycleHolonomy.rho : {α : Type} →
  [Lean.Grind.Field α] → (Nat → Obelisk.ExteriorField.Port α) → Nat → α :=
fun {α : Type} [Lean.Grind.Field α] (P : Nat → Obelisk.ExteriorField.Port α) (i : Nat) =>
  Obelisk.ExteriorField.bracket (P i) (P (i + 1)) / Obelisk.ExteriorField.bracket (P (i + 2)) (P (i + 1))
-/
#guard_msgs in
#print ObeliskV6.Bridges.CycleHolonomy.rho

/--
info: def ObeliskV6.Bridges.CycleHolonomy.prodTo : {α : Type} → [Lean.Grind.Field α] → (Nat → α) → Nat → α :=
fun {α : Type} [Lean.Grind.Field α] (f : Nat → α) (x : Nat) =>
  Nat.brecOn x (ObeliskV6.Bridges.CycleHolonomy.prodTo._f f)
-/
#guard_msgs in
#print ObeliskV6.Bridges.CycleHolonomy.prodTo

/--
info: 'ObeliskV6.Bridges.CycleHolonomy.transport_smul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.CycleHolonomy.transport_smul

/--
info: ObeliskV6.Bridges.CycleHolonomy.transport_smul {α : Type} [Lean.Grind.Field α] (x s y : Obelisk.ExteriorField.Port α)
  (k : α) (v : Obelisk.ExteriorField.Port α) :
  ObeliskV6.Bridges.PortTransport.transport x s y (ObeliskV6.Bridges.PortTransport.smulP k v) =
    ObeliskV6.Bridges.PortTransport.smulP k (ObeliskV6.Bridges.PortTransport.transport x s y v)
-/
#guard_msgs in
#check ObeliskV6.Bridges.CycleHolonomy.transport_smul

/--
info: 'ObeliskV6.Bridges.CycleHolonomy.smul_smul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.CycleHolonomy.smul_smul

/--
info: ObeliskV6.Bridges.CycleHolonomy.smul_smul {α : Type} [Lean.Grind.Field α] (k l : α) (v : Obelisk.ExteriorField.Port α) :
  ObeliskV6.Bridges.PortTransport.smulP k (ObeliskV6.Bridges.PortTransport.smulP l v) =
    ObeliskV6.Bridges.PortTransport.smulP (k * l) v
-/
#guard_msgs in
#check ObeliskV6.Bridges.CycleHolonomy.smul_smul

/--
info: 'ObeliskV6.Bridges.CycleHolonomy.bracket_swap_ne' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.CycleHolonomy.bracket_swap_ne

/--
info: ObeliskV6.Bridges.CycleHolonomy.bracket_swap_ne {α : Type} [Lean.Grind.Field α] (p q : Obelisk.ExteriorField.Port α)
  (h : Obelisk.ExteriorField.bracket p q ≠ 0) : Obelisk.ExteriorField.bracket q p ≠ 0
-/
#guard_msgs in
#check ObeliskV6.Bridges.CycleHolonomy.bracket_swap_ne

/--
info: 'ObeliskV6.Bridges.CycleHolonomy.two_corners' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.CycleHolonomy.two_corners

/--
info: ObeliskV6.Bridges.CycleHolonomy.two_corners {α : Type} [Lean.Grind.Field α] (x s y z : Obelisk.ExteriorField.Port α)
  (hxs : Obelisk.ExteriorField.bracket x s ≠ 0) (hsy : Obelisk.ExteriorField.bracket s y ≠ 0) (k : α) :
  ObeliskV6.Bridges.PortTransport.transport s y z
        (ObeliskV6.Bridges.PortTransport.transport x s y (ObeliskV6.Bridges.PortTransport.smulP k x)) =
      ObeliskV6.Bridges.PortTransport.smulP
        (k * (Obelisk.ExteriorField.bracket x s / Obelisk.ExteriorField.bracket y s)) y ∧
    ObeliskV6.Bridges.PortTransport.transport s y z
        (ObeliskV6.Bridges.PortTransport.transport x s y (ObeliskV6.Bridges.PortTransport.smulP k s)) =
      ObeliskV6.Bridges.PortTransport.smulP
        (k * (Obelisk.ExteriorField.bracket s y / Obelisk.ExteriorField.bracket z y)) z
-/
#guard_msgs in
#check ObeliskV6.Bridges.CycleHolonomy.two_corners

/--
info: 'ObeliskV6.Bridges.CycleHolonomy.holN_two' does not depend on any axioms
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.CycleHolonomy.holN_two

/--
info: ObeliskV6.Bridges.CycleHolonomy.holN_two {α : Type} [Lean.Grind.Field α] (P : Nat → Obelisk.ExteriorField.Port α)
  (n : Nat) (v : Obelisk.ExteriorField.Port α) :
  ObeliskV6.Bridges.CycleHolonomy.holN P (n + 2) v =
    ObeliskV6.Bridges.PortTransport.transport (P (n + 1)) (P (n + 2)) (P (n + 3))
      (ObeliskV6.Bridges.PortTransport.transport (P n) (P (n + 1)) (P (n + 2))
        (ObeliskV6.Bridges.CycleHolonomy.holN P n v))
-/
#guard_msgs in
#check ObeliskV6.Bridges.CycleHolonomy.holN_two

/--
info: 'ObeliskV6.Bridges.CycleHolonomy.holN_even' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.CycleHolonomy.holN_even

/--
info: ObeliskV6.Bridges.CycleHolonomy.holN_even {α : Type} [Lean.Grind.Field α] (P : Nat → Obelisk.ExteriorField.Port α)
  (hP : ∀ (i : Nat), Obelisk.ExteriorField.bracket (P i) (P (i + 1)) ≠ 0) (m : Nat) :
  ObeliskV6.Bridges.CycleHolonomy.holN P (2 * m) (P 0) =
      ObeliskV6.Bridges.PortTransport.smulP
        (ObeliskV6.Bridges.CycleHolonomy.prodTo (fun (j : Nat) => ObeliskV6.Bridges.CycleHolonomy.rho P (2 * j)) m)
        (P (2 * m)) ∧
    ObeliskV6.Bridges.CycleHolonomy.holN P (2 * m) (P 1) =
      ObeliskV6.Bridges.PortTransport.smulP
        (ObeliskV6.Bridges.CycleHolonomy.prodTo (fun (j : Nat) => ObeliskV6.Bridges.CycleHolonomy.rho P (2 * j + 1)) m)
        (P (2 * m + 1))
-/
#guard_msgs in
#check ObeliskV6.Bridges.CycleHolonomy.holN_even

/--
info: 'ObeliskV6.Bridges.CycleHolonomy.holN_odd' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.CycleHolonomy.holN_odd

/--
info: ObeliskV6.Bridges.CycleHolonomy.holN_odd {α : Type} [Lean.Grind.Field α] (P : Nat → Obelisk.ExteriorField.Port α)
  (hP : ∀ (i : Nat), Obelisk.ExteriorField.bracket (P i) (P (i + 1)) ≠ 0) (m : Nat) :
  ObeliskV6.Bridges.CycleHolonomy.holN P (2 * m + 1) (P 0) =
      ObeliskV6.Bridges.PortTransport.smulP
        (ObeliskV6.Bridges.CycleHolonomy.prodTo (fun (j : Nat) => ObeliskV6.Bridges.CycleHolonomy.rho P (2 * j))
          (m + 1))
        (P (2 * m + 2)) ∧
    ObeliskV6.Bridges.CycleHolonomy.holN P (2 * m + 1) (P 1) =
      ObeliskV6.Bridges.PortTransport.smulP
        (ObeliskV6.Bridges.CycleHolonomy.prodTo (fun (j : Nat) => ObeliskV6.Bridges.CycleHolonomy.rho P (2 * j + 1)) m)
        (P (2 * m + 1))
-/
#guard_msgs in
#check ObeliskV6.Bridges.CycleHolonomy.holN_odd

/--
info: 'ObeliskV6.Bridges.CycleHolonomy.holN_bracket' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.CycleHolonomy.holN_bracket

/--
info: ObeliskV6.Bridges.CycleHolonomy.holN_bracket {α : Type} [Lean.Grind.Field α] (P : Nat → Obelisk.ExteriorField.Port α)
  (hP : ∀ (i : Nat), Obelisk.ExteriorField.bracket (P i) (P (i + 1)) ≠ 0) (n : Nat)
  (v w : Obelisk.ExteriorField.Port α) :
  Obelisk.ExteriorField.bracket (ObeliskV6.Bridges.CycleHolonomy.holN P n v)
      (ObeliskV6.Bridges.CycleHolonomy.holN P n w) =
    Obelisk.ExteriorField.bracket v w
-/
#guard_msgs in
#check ObeliskV6.Bridges.CycleHolonomy.holN_bracket

/--
info: 'ObeliskV6.Bridges.CycleHolonomy.bracket_smul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.CycleHolonomy.bracket_smul

/--
info: ObeliskV6.Bridges.CycleHolonomy.bracket_smul {α : Type} [Lean.Grind.Field α] (k l : α)
  (p q : Obelisk.ExteriorField.Port α) :
  Obelisk.ExteriorField.bracket (ObeliskV6.Bridges.PortTransport.smulP k p)
      (ObeliskV6.Bridges.PortTransport.smulP l q) =
    k * l * Obelisk.ExteriorField.bracket p q
-/
#guard_msgs in
#check ObeliskV6.Bridges.CycleHolonomy.bracket_smul

/--
info: 'ObeliskV6.Bridges.CycleHolonomy.odd_cycle' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.CycleHolonomy.odd_cycle

/--
info: ObeliskV6.Bridges.CycleHolonomy.odd_cycle {α : Type} [Lean.Grind.Field α] (P : Nat → Obelisk.ExteriorField.Port α)
  (hP : ∀ (i : Nat), Obelisk.ExteriorField.bracket (P i) (P (i + 1)) ≠ 0) (m : Nat)
  (hper : ∀ (i : Nat), P (i + (2 * m + 1)) = P i) :
  ∃ (c : α),
    ∃ (d : α),
      ObeliskV6.Bridges.CycleHolonomy.holN P (2 * m + 1) (P 0) = ObeliskV6.Bridges.PortTransport.smulP c (P 1) ∧
        ObeliskV6.Bridges.CycleHolonomy.holN P (2 * m + 1) (P 1) = ObeliskV6.Bridges.PortTransport.smulP d (P 0) ∧
          c * d = -1
-/
#guard_msgs in
#check ObeliskV6.Bridges.CycleHolonomy.odd_cycle

/--
info: 'ObeliskV6.Bridges.CycleHolonomy.even_cycle' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.CycleHolonomy.even_cycle

/--
info: ObeliskV6.Bridges.CycleHolonomy.even_cycle {α : Type} [Lean.Grind.Field α] (P : Nat → Obelisk.ExteriorField.Port α)
  (hP : ∀ (i : Nat), Obelisk.ExteriorField.bracket (P i) (P (i + 1)) ≠ 0) (m : Nat)
  (hper : ∀ (i : Nat), P (i + 2 * m) = P i) :
  ObeliskV6.Bridges.CycleHolonomy.holN P (2 * m) (P 0) =
      ObeliskV6.Bridges.PortTransport.smulP
        (ObeliskV6.Bridges.CycleHolonomy.prodTo (fun (j : Nat) => ObeliskV6.Bridges.CycleHolonomy.rho P (2 * j)) m)
        (P 0) ∧
    ObeliskV6.Bridges.CycleHolonomy.holN P (2 * m) (P 1) =
        ObeliskV6.Bridges.PortTransport.smulP
          (ObeliskV6.Bridges.CycleHolonomy.prodTo (fun (j : Nat) => ObeliskV6.Bridges.CycleHolonomy.rho P (2 * j + 1))
            m)
          (P 1) ∧
      ObeliskV6.Bridges.CycleHolonomy.prodTo (fun (j : Nat) => ObeliskV6.Bridges.CycleHolonomy.rho P (2 * j)) m *
          ObeliskV6.Bridges.CycleHolonomy.prodTo (fun (j : Nat) => ObeliskV6.Bridges.CycleHolonomy.rho P (2 * j + 1))
            m =
        1
-/
#guard_msgs in
#check ObeliskV6.Bridges.CycleHolonomy.even_cycle

/--
info: def ObeliskV6.Bridges.CycleHolonomy.cyc3 : {α : Type} →
  Obelisk.ExteriorField.Port α →
    Obelisk.ExteriorField.Port α → Obelisk.ExteriorField.Port α → Nat → Obelisk.ExteriorField.Port α :=
fun {α : Type} (a b c : Obelisk.ExteriorField.Port α) (i : Nat) => if i % 3 = 0 then a else if i % 3 = 1 then b else c
-/
#guard_msgs in
#print ObeliskV6.Bridges.CycleHolonomy.cyc3

/--
info: def ObeliskV6.Bridges.CycleHolonomy.cyc4 : {α : Type} →
  Obelisk.ExteriorField.Port α →
    Obelisk.ExteriorField.Port α →
      Obelisk.ExteriorField.Port α → Obelisk.ExteriorField.Port α → Nat → Obelisk.ExteriorField.Port α :=
fun {α : Type} (a b c d : Obelisk.ExteriorField.Port α) (i : Nat) =>
  if i % 4 = 0 then a else if i % 4 = 1 then b else if i % 4 = 2 then c else d
-/
#guard_msgs in
#print ObeliskV6.Bridges.CycleHolonomy.cyc4

/--
info: 'ObeliskV6.Bridges.CycleHolonomy.triangle_is_cycle' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.CycleHolonomy.triangle_is_cycle

/--
info: ObeliskV6.Bridges.CycleHolonomy.triangle_is_cycle {α : Type} [Lean.Grind.Field α]
  (a b c v : Obelisk.ExteriorField.Port α) :
  ObeliskV6.Bridges.CycleHolonomy.holN (ObeliskV6.Bridges.CycleHolonomy.cyc3 a b c) 3 v =
    ObeliskV6.Bridges.PortTransport.triangleHol a b c v
-/
#guard_msgs in
#check ObeliskV6.Bridges.CycleHolonomy.triangle_is_cycle

/--
info: 'ObeliskV6.Bridges.CycleHolonomy.square_is_cycle' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.CycleHolonomy.square_is_cycle

/--
info: ObeliskV6.Bridges.CycleHolonomy.square_is_cycle {α : Type} [Lean.Grind.Field α]
  (a b c d v : Obelisk.ExteriorField.Port α) :
  ObeliskV6.Bridges.CycleHolonomy.holN (ObeliskV6.Bridges.CycleHolonomy.cyc4 a b c d) 4 v =
    ObeliskV6.Bridges.PortTransport.squareHol a b c d v
-/
#guard_msgs in
#check ObeliskV6.Bridges.CycleHolonomy.square_is_cycle
