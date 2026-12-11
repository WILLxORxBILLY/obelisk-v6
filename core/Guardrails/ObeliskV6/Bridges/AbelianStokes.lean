import ObeliskV6.Bridges.AbelianStokes

/-! # Guard entries for `ObeliskV6.Bridges.AbelianStokes`. See `Guardrails.lean` for the rules. -/

set_option pp.funBinderTypes true
set_option pp.coercions.types true

/-! ## ObeliskV6.Bridges.AbelianStokes — `core/ObeliskV6/Bridges/AbelianStokes.lean` -/

/--
info: def ObeliskV6.Bridges.AbelianStokes.boost : {α : Type} →
  [Lean.Grind.Field α] →
    Obelisk.ExteriorField.Port α →
      Obelisk.ExteriorField.Port α → α → Obelisk.ExteriorField.Port α → Obelisk.ExteriorField.Port α :=
fun {α : Type} [Lean.Grind.Field α] (a b : Obelisk.ExteriorField.Port α) (c : α) (v : Obelisk.ExteriorField.Port α) =>
  ObeliskV6.Bridges.PortTransport.addP
    (ObeliskV6.Bridges.PortTransport.smulP (c * (Obelisk.ExteriorField.bracket v b / Obelisk.ExteriorField.bracket a b))
      a)
    (ObeliskV6.Bridges.PortTransport.smulP
      (c⁻¹ * (Obelisk.ExteriorField.bracket a v / Obelisk.ExteriorField.bracket a b)) b)
-/
#guard_msgs in
#print ObeliskV6.Bridges.AbelianStokes.boost

/--
info: 'ObeliskV6.Bridges.AbelianStokes.decompose' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.AbelianStokes.decompose

/--
info: ObeliskV6.Bridges.AbelianStokes.decompose {α : Type} [Lean.Grind.Field α] (a b v : Obelisk.ExteriorField.Port α)
  (hab : Obelisk.ExteriorField.bracket a b ≠ 0) :
  v =
    ObeliskV6.Bridges.PortTransport.addP
      (ObeliskV6.Bridges.PortTransport.smulP (Obelisk.ExteriorField.bracket v b / Obelisk.ExteriorField.bracket a b) a)
      (ObeliskV6.Bridges.PortTransport.smulP (Obelisk.ExteriorField.bracket a v / Obelisk.ExteriorField.bracket a b) b)
-/
#guard_msgs in
#check ObeliskV6.Bridges.AbelianStokes.decompose

/--
info: 'ObeliskV6.Bridges.AbelianStokes.boost_ports' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.AbelianStokes.boost_ports

/--
info: ObeliskV6.Bridges.AbelianStokes.boost_ports {α : Type} [Lean.Grind.Field α] (a b : Obelisk.ExteriorField.Port α) (c : α)
  (hab : Obelisk.ExteriorField.bracket a b ≠ 0) (hc : c ≠ 0) :
  ObeliskV6.Bridges.AbelianStokes.boost a b c a = ObeliskV6.Bridges.PortTransport.smulP c a ∧
    ObeliskV6.Bridges.AbelianStokes.boost a b c b = ObeliskV6.Bridges.PortTransport.smulP c⁻¹ b
-/
#guard_msgs in
#check ObeliskV6.Bridges.AbelianStokes.boost_ports

/--
info: 'ObeliskV6.Bridges.AbelianStokes.boost_one' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.AbelianStokes.boost_one

/--
info: ObeliskV6.Bridges.AbelianStokes.boost_one {α : Type} [Lean.Grind.Field α] (a b v : Obelisk.ExteriorField.Port α)
  (hab : Obelisk.ExteriorField.bracket a b ≠ 0) : ObeliskV6.Bridges.AbelianStokes.boost a b 1 v = v
-/
#guard_msgs in
#check ObeliskV6.Bridges.AbelianStokes.boost_one

/--
info: 'ObeliskV6.Bridges.AbelianStokes.boost_mul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.AbelianStokes.boost_mul

/--
info: ObeliskV6.Bridges.AbelianStokes.boost_mul {α : Type} [Lean.Grind.Field α] (a b : Obelisk.ExteriorField.Port α) (c d : α)
  (hab : Obelisk.ExteriorField.bracket a b ≠ 0) (hc : c ≠ 0) (hd : d ≠ 0) (v : Obelisk.ExteriorField.Port α) :
  ObeliskV6.Bridges.AbelianStokes.boost a b c (ObeliskV6.Bridges.AbelianStokes.boost a b d v) =
    ObeliskV6.Bridges.AbelianStokes.boost a b (c * d) v
-/
#guard_msgs in
#check ObeliskV6.Bridges.AbelianStokes.boost_mul

/--
info: 'ObeliskV6.Bridges.AbelianStokes.transport_add' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.AbelianStokes.transport_add

/--
info: ObeliskV6.Bridges.AbelianStokes.transport_add {α : Type} [Lean.Grind.Field α]
  (x s y v w : Obelisk.ExteriorField.Port α) :
  ObeliskV6.Bridges.PortTransport.transport x s y (ObeliskV6.Bridges.PortTransport.addP v w) =
    ObeliskV6.Bridges.PortTransport.addP (ObeliskV6.Bridges.PortTransport.transport x s y v)
      (ObeliskV6.Bridges.PortTransport.transport x s y w)
-/
#guard_msgs in
#check ObeliskV6.Bridges.AbelianStokes.transport_add

/--
info: 'ObeliskV6.Bridges.AbelianStokes.holN_linear' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.AbelianStokes.holN_linear

/--
info: ObeliskV6.Bridges.AbelianStokes.holN_linear {α : Type} [Lean.Grind.Field α] (P : Nat → Obelisk.ExteriorField.Port α)
  (n : Nat) (k l : α) (v w : Obelisk.ExteriorField.Port α) :
  ObeliskV6.Bridges.CycleHolonomy.holN P n
      (ObeliskV6.Bridges.PortTransport.addP (ObeliskV6.Bridges.PortTransport.smulP k v)
        (ObeliskV6.Bridges.PortTransport.smulP l w)) =
    ObeliskV6.Bridges.PortTransport.addP
      (ObeliskV6.Bridges.PortTransport.smulP k (ObeliskV6.Bridges.CycleHolonomy.holN P n v))
      (ObeliskV6.Bridges.PortTransport.smulP l (ObeliskV6.Bridges.CycleHolonomy.holN P n w))
-/
#guard_msgs in
#check ObeliskV6.Bridges.AbelianStokes.holN_linear

/--
info: 'ObeliskV6.Bridges.AbelianStokes.even_cycle_is_boost' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.AbelianStokes.even_cycle_is_boost

/--
info: ObeliskV6.Bridges.AbelianStokes.even_cycle_is_boost {α : Type} [Lean.Grind.Field α]
  (P : Nat → Obelisk.ExteriorField.Port α) (hP : ∀ (i : Nat), Obelisk.ExteriorField.bracket (P i) (P (i + 1)) ≠ 0)
  (m : Nat) (hper : ∀ (i : Nat), P (i + 2 * m) = P i) (v : Obelisk.ExteriorField.Port α) :
  ObeliskV6.Bridges.CycleHolonomy.holN P (2 * m) v =
    ObeliskV6.Bridges.AbelianStokes.boost (P 0) (P 1)
      (ObeliskV6.Bridges.CycleHolonomy.prodTo (fun (j : Nat) => ObeliskV6.Bridges.CycleHolonomy.rho P (2 * j)) m) v
-/
#guard_msgs in
#check ObeliskV6.Bridges.AbelianStokes.even_cycle_is_boost

/--
info: 'ObeliskV6.Bridges.AbelianStokes.curvature_adds' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.AbelianStokes.curvature_adds

/--
info: ObeliskV6.Bridges.AbelianStokes.curvature_adds {α : Type} [Lean.Grind.Field α] (a b : Obelisk.ExteriorField.Port α)
  (c c' : α) (hab : Obelisk.ExteriorField.bracket a b ≠ 0) (hc : c ≠ 0) (hc' : c' ≠ 0)
  (H H' : Obelisk.ExteriorField.Port α → Obelisk.ExteriorField.Port α)
  (hH : ∀ (v : Obelisk.ExteriorField.Port α), H v = ObeliskV6.Bridges.AbelianStokes.boost a b c v)
  (hH' : ∀ (v : Obelisk.ExteriorField.Port α), H' v = ObeliskV6.Bridges.AbelianStokes.boost a b c' v)
  (v : Obelisk.ExteriorField.Port α) : H (H' v) = ObeliskV6.Bridges.AbelianStokes.boost a b (c * c') v
-/
#guard_msgs in
#check ObeliskV6.Bridges.AbelianStokes.curvature_adds
