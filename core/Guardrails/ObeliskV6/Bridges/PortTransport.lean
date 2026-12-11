import ObeliskV6.Bridges.PortTransport

/-! # Guard entries for `ObeliskV6.Bridges.PortTransport`. See `Guardrails.lean` for the rules. -/

set_option pp.funBinderTypes true
set_option pp.coercions.types true

/-! ## ObeliskV6.Bridges.PortTransport — `core/ObeliskV6/Bridges/PortTransport.lean` -/

/--
info: def ObeliskV6.Bridges.PortTransport.smulP : {α : Type} →
  [Lean.Grind.Field α] → α → Obelisk.ExteriorField.Port α → Obelisk.ExteriorField.Port α :=
fun {α : Type} [Lean.Grind.Field α] (k : α) (p : Obelisk.ExteriorField.Port α) => { u := k * p.u, v := k * p.v }
-/
#guard_msgs in
#print ObeliskV6.Bridges.PortTransport.smulP

/--
info: def ObeliskV6.Bridges.PortTransport.addP : {α : Type} →
  [Lean.Grind.Field α] → Obelisk.ExteriorField.Port α → Obelisk.ExteriorField.Port α → Obelisk.ExteriorField.Port α :=
fun {α : Type} [Lean.Grind.Field α] (p q : Obelisk.ExteriorField.Port α) => { u := p.u + q.u, v := p.v + q.v }
-/
#guard_msgs in
#print ObeliskV6.Bridges.PortTransport.addP

/--
info: def ObeliskV6.Bridges.PortTransport.negP : {α : Type} →
  [Lean.Grind.Field α] → Obelisk.ExteriorField.Port α → Obelisk.ExteriorField.Port α :=
fun {α : Type} [Lean.Grind.Field α] (p : Obelisk.ExteriorField.Port α) => { u := -p.u, v := -p.v }
-/
#guard_msgs in
#print ObeliskV6.Bridges.PortTransport.negP

/--
info: def ObeliskV6.Bridges.PortTransport.transport : {α : Type} →
  [Lean.Grind.Field α] →
    Obelisk.ExteriorField.Port α →
      Obelisk.ExteriorField.Port α →
        Obelisk.ExteriorField.Port α → Obelisk.ExteriorField.Port α → Obelisk.ExteriorField.Port α :=
fun {α : Type} [Lean.Grind.Field α] (x s y v : Obelisk.ExteriorField.Port α) =>
  ObeliskV6.Bridges.PortTransport.addP
    (ObeliskV6.Bridges.PortTransport.smulP (Obelisk.ExteriorField.bracket v s / Obelisk.ExteriorField.bracket y s) y)
    (ObeliskV6.Bridges.PortTransport.smulP (Obelisk.ExteriorField.bracket x v / Obelisk.ExteriorField.bracket x s) s)
-/
#guard_msgs in
#print ObeliskV6.Bridges.PortTransport.transport

/--
info: 'ObeliskV6.Bridges.PortTransport.transport_shared' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.PortTransport.transport_shared

/--
info: ObeliskV6.Bridges.PortTransport.transport_shared {α : Type} [Lean.Grind.Field α] (x s y : Obelisk.ExteriorField.Port α)
  (hx : Obelisk.ExteriorField.bracket x s ≠ 0) : ObeliskV6.Bridges.PortTransport.transport x s y s = s
-/
#guard_msgs in
#check ObeliskV6.Bridges.PortTransport.transport_shared

/--
info: 'ObeliskV6.Bridges.PortTransport.transport_port' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.PortTransport.transport_port

/--
info: ObeliskV6.Bridges.PortTransport.transport_port {α : Type} [Lean.Grind.Field α] (x s y : Obelisk.ExteriorField.Port α) :
  ObeliskV6.Bridges.PortTransport.transport x s y x =
    ObeliskV6.Bridges.PortTransport.smulP (Obelisk.ExteriorField.bracket x s / Obelisk.ExteriorField.bracket y s) y
-/
#guard_msgs in
#check ObeliskV6.Bridges.PortTransport.transport_port

/--
info: 'ObeliskV6.Bridges.PortTransport.transport_bracket' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.PortTransport.transport_bracket

/--
info: ObeliskV6.Bridges.PortTransport.transport_bracket {α : Type} [Lean.Grind.Field α] (x s y : Obelisk.ExteriorField.Port α)
  (hx : Obelisk.ExteriorField.bracket x s ≠ 0) (hy : Obelisk.ExteriorField.bracket y s ≠ 0)
  (v w : Obelisk.ExteriorField.Port α) :
  Obelisk.ExteriorField.bracket (ObeliskV6.Bridges.PortTransport.transport x s y v)
      (ObeliskV6.Bridges.PortTransport.transport x s y w) =
    Obelisk.ExteriorField.bracket v w
-/
#guard_msgs in
#check ObeliskV6.Bridges.PortTransport.transport_bracket

/--
info: 'ObeliskV6.Bridges.PortTransport.transport_forced' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.PortTransport.transport_forced

/--
info: ObeliskV6.Bridges.PortTransport.transport_forced {α : Type} [Lean.Grind.Field α] (x s y : Obelisk.ExteriorField.Port α)
  (l : α)
  (hb :
    Obelisk.ExteriorField.bracket (ObeliskV6.Bridges.PortTransport.smulP l y) s = Obelisk.ExteriorField.bracket x s) :
  l * Obelisk.ExteriorField.bracket y s = Obelisk.ExteriorField.bracket x s
-/
#guard_msgs in
#check ObeliskV6.Bridges.PortTransport.transport_forced

/--
info: 'ObeliskV6.Bridges.PortTransport.transport_trans' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.PortTransport.transport_trans

/--
info: ObeliskV6.Bridges.PortTransport.transport_trans {α : Type} [Lean.Grind.Field α] (p s q r : Obelisk.ExteriorField.Port α)
  (hp : Obelisk.ExteriorField.bracket p s ≠ 0) (hq : Obelisk.ExteriorField.bracket q s ≠ 0)
  (hr : Obelisk.ExteriorField.bracket r s ≠ 0) (v : Obelisk.ExteriorField.Port α) :
  ObeliskV6.Bridges.PortTransport.transport q s r (ObeliskV6.Bridges.PortTransport.transport p s q v) =
    ObeliskV6.Bridges.PortTransport.transport p s r v
-/
#guard_msgs in
#check ObeliskV6.Bridges.PortTransport.transport_trans

/--
info: 'ObeliskV6.Bridges.PortTransport.transport_self' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.PortTransport.transport_self

/--
info: ObeliskV6.Bridges.PortTransport.transport_self {α : Type} [Lean.Grind.Field α] (p s : Obelisk.ExteriorField.Port α)
  (hp : Obelisk.ExteriorField.bracket p s ≠ 0) (v : Obelisk.ExteriorField.Port α) :
  ObeliskV6.Bridges.PortTransport.transport p s p v = v
-/
#guard_msgs in
#check ObeliskV6.Bridges.PortTransport.transport_self

/--
info: 'ObeliskV6.Bridges.PortTransport.star_flat' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.PortTransport.star_flat

/--
info: ObeliskV6.Bridges.PortTransport.star_flat {α : Type} [Lean.Grind.Field α] (b c d s : Obelisk.ExteriorField.Port α)
  (hb : Obelisk.ExteriorField.bracket b s ≠ 0) (hc : Obelisk.ExteriorField.bracket c s ≠ 0)
  (hd : Obelisk.ExteriorField.bracket d s ≠ 0) (v : Obelisk.ExteriorField.Port α) :
  ObeliskV6.Bridges.PortTransport.transport d s b
      (ObeliskV6.Bridges.PortTransport.transport c s d (ObeliskV6.Bridges.PortTransport.transport b s c v)) =
    v
-/
#guard_msgs in
#check ObeliskV6.Bridges.PortTransport.star_flat

/--
info: def ObeliskV6.Bridges.PortTransport.triangleHol : {α : Type} →
  [Lean.Grind.Field α] →
    Obelisk.ExteriorField.Port α →
      Obelisk.ExteriorField.Port α →
        Obelisk.ExteriorField.Port α → Obelisk.ExteriorField.Port α → Obelisk.ExteriorField.Port α :=
fun {α : Type} [Lean.Grind.Field α] (a b c v : Obelisk.ExteriorField.Port α) =>
  ObeliskV6.Bridges.PortTransport.transport c a b
    (ObeliskV6.Bridges.PortTransport.transport b c a (ObeliskV6.Bridges.PortTransport.transport a b c v))
-/
#guard_msgs in
#print ObeliskV6.Bridges.PortTransport.triangleHol

/--
info: 'ObeliskV6.Bridges.PortTransport.triangle_sq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.PortTransport.triangle_sq

/--
info: ObeliskV6.Bridges.PortTransport.triangle_sq {α : Type} [Lean.Grind.Field α] (a b c : Obelisk.ExteriorField.Port α)
  (hab : Obelisk.ExteriorField.bracket a b ≠ 0) (hbc : Obelisk.ExteriorField.bracket b c ≠ 0)
  (hca : Obelisk.ExteriorField.bracket c a ≠ 0) (v : Obelisk.ExteriorField.Port α) :
  ObeliskV6.Bridges.PortTransport.triangleHol a b c (ObeliskV6.Bridges.PortTransport.triangleHol a b c v) =
    ObeliskV6.Bridges.PortTransport.negP v
-/
#guard_msgs in
#check ObeliskV6.Bridges.PortTransport.triangle_sq

/--
info: 'ObeliskV6.Bridges.PortTransport.triangle_flips' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.PortTransport.triangle_flips

/--
info: ObeliskV6.Bridges.PortTransport.triangle_flips {α : Type} [Lean.Grind.Field α] (a b c : Obelisk.ExteriorField.Port α)
  (hab : Obelisk.ExteriorField.bracket a b ≠ 0) (hbc : Obelisk.ExteriorField.bracket b c ≠ 0)
  (hca : Obelisk.ExteriorField.bracket c a ≠ 0) :
  Obelisk.ExteriorField.bracket (ObeliskV6.Bridges.PortTransport.triangleHol a b c a) b = 0 ∧
    Obelisk.ExteriorField.bracket (ObeliskV6.Bridges.PortTransport.triangleHol a b c b) a = 0
-/
#guard_msgs in
#check ObeliskV6.Bridges.PortTransport.triangle_flips

/--
info: 'ObeliskV6.Bridges.PortTransport.triangle_curved' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.PortTransport.triangle_curved

/--
info: ObeliskV6.Bridges.PortTransport.triangle_curved {α : Type} [Lean.Grind.Field α] (a b c : Obelisk.ExteriorField.Port α)
  (hab : Obelisk.ExteriorField.bracket a b ≠ 0) (hbc : Obelisk.ExteriorField.bracket b c ≠ 0)
  (hca : Obelisk.ExteriorField.bracket c a ≠ 0) :
  ObeliskV6.Bridges.PortTransport.triangleHol a b c a ≠ a ∧
    ObeliskV6.Bridges.PortTransport.triangleHol a b c a ≠ ObeliskV6.Bridges.PortTransport.negP a
-/
#guard_msgs in
#check ObeliskV6.Bridges.PortTransport.triangle_curved

/--
info: def ObeliskV6.Bridges.PortTransport.trace2 : {α : Type} →
  [Lean.Grind.Field α] → (Obelisk.ExteriorField.Port α → Obelisk.ExteriorField.Port α) → α :=
fun {α : Type} [Lean.Grind.Field α] (H : Obelisk.ExteriorField.Port α → Obelisk.ExteriorField.Port α) =>
  Obelisk.ExteriorField.bracket (H { u := 1, v := 0 }) { u := 0, v := 1 } +
    Obelisk.ExteriorField.bracket { u := 1, v := 0 } (H { u := 0, v := 1 })
-/
#guard_msgs in
#print ObeliskV6.Bridges.PortTransport.trace2

/--
info: def ObeliskV6.Bridges.PortTransport.squareHol : {α : Type} →
  [Lean.Grind.Field α] →
    Obelisk.ExteriorField.Port α →
      Obelisk.ExteriorField.Port α →
        Obelisk.ExteriorField.Port α →
          Obelisk.ExteriorField.Port α → Obelisk.ExteriorField.Port α → Obelisk.ExteriorField.Port α :=
fun {α : Type} [Lean.Grind.Field α] (a b c d v : Obelisk.ExteriorField.Port α) =>
  ObeliskV6.Bridges.PortTransport.transport d a b
    (ObeliskV6.Bridges.PortTransport.transport c d a
      (ObeliskV6.Bridges.PortTransport.transport b c d (ObeliskV6.Bridges.PortTransport.transport a b c v)))
-/
#guard_msgs in
#print ObeliskV6.Bridges.PortTransport.squareHol

/--
info: 'ObeliskV6.Bridges.PortTransport.square_trace' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.PortTransport.square_trace

/--
info: ObeliskV6.Bridges.PortTransport.square_trace {α : Type} [Lean.Grind.Field α] (a b c d : Obelisk.ExteriorField.Port α)
  (hab : Obelisk.ExteriorField.bracket a b ≠ 0) (hbc : Obelisk.ExteriorField.bracket b c ≠ 0)
  (hcd : Obelisk.ExteriorField.bracket c d ≠ 0) (hda : Obelisk.ExteriorField.bracket d a ≠ 0) :
  ObeliskV6.Bridges.PortTransport.trace2 (ObeliskV6.Bridges.PortTransport.squareHol a b c d) *
      (Obelisk.ExteriorField.bracket a b * Obelisk.ExteriorField.bracket c d *
        (Obelisk.ExteriorField.bracket a d * Obelisk.ExteriorField.bracket b c)) =
    -(Obelisk.ExteriorField.bracket a b * Obelisk.ExteriorField.bracket c d *
          (Obelisk.ExteriorField.bracket a b * Obelisk.ExteriorField.bracket c d) +
        Obelisk.ExteriorField.bracket a d * Obelisk.ExteriorField.bracket b c *
          (Obelisk.ExteriorField.bracket a d * Obelisk.ExteriorField.bracket b c))
-/
#guard_msgs in
#check ObeliskV6.Bridges.PortTransport.square_trace

/--
info: 'ObeliskV6.Bridges.PortTransport.square_flat' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.PortTransport.square_flat

/--
info: ObeliskV6.Bridges.PortTransport.square_flat {α : Type} [Lean.Grind.Field α] (a b c d : Obelisk.ExteriorField.Port α)
  (hab : Obelisk.ExteriorField.bracket a b ≠ 0) (hbc : Obelisk.ExteriorField.bracket b c ≠ 0)
  (hcd : Obelisk.ExteriorField.bracket c d ≠ 0) (hda : Obelisk.ExteriorField.bracket d a ≠ 0)
  (hx :
    Obelisk.ExteriorField.bracket a b * Obelisk.ExteriorField.bracket c d =
      Obelisk.ExteriorField.bracket a d * Obelisk.ExteriorField.bracket b c)
  (v : Obelisk.ExteriorField.Port α) :
  ObeliskV6.Bridges.PortTransport.squareHol a b c d v = ObeliskV6.Bridges.PortTransport.negP v
-/
#guard_msgs in
#check ObeliskV6.Bridges.PortTransport.square_flat

/--
info: 'ObeliskV6.Bridges.PortTransport.star_triangle_games' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.PortTransport.star_triangle_games

/--
info: ObeliskV6.Bridges.PortTransport.star_triangle_games {α : Type} [Lean.Grind.Field α]
  (a b c d s : Obelisk.ExteriorField.Port α) (hb : Obelisk.ExteriorField.bracket b s ≠ 0)
  (hc : Obelisk.ExteriorField.bracket c s ≠ 0) (hd : Obelisk.ExteriorField.bracket d s ≠ 0)
  (hab : Obelisk.ExteriorField.bracket a b ≠ 0) (hbc : Obelisk.ExteriorField.bracket b c ≠ 0)
  (hca : Obelisk.ExteriorField.bracket c a ≠ 0) :
  (∀ (v : Obelisk.ExteriorField.Port α),
      ObeliskV6.Bridges.PortTransport.transport d s b
          (ObeliskV6.Bridges.PortTransport.transport c s d (ObeliskV6.Bridges.PortTransport.transport b s c v)) =
        v) ∧
    Obelisk.Games.triple (Obelisk.Games.el { p := s, q := b }) (Obelisk.Games.el { p := s, q := c })
          (Obelisk.Games.el { p := s, q := d }) =
        0 ∧
      (∀ (v : Obelisk.ExteriorField.Port α),
          ObeliskV6.Bridges.PortTransport.triangleHol a b c (ObeliskV6.Bridges.PortTransport.triangleHol a b c v) =
            ObeliskV6.Bridges.PortTransport.negP v) ∧
        Obelisk.Games.triple (Obelisk.Games.el { p := a, q := b }) (Obelisk.Games.el { p := b, q := c })
            (Obelisk.Games.el { p := c, q := a }) =
          -8 *
            (Obelisk.ExteriorField.bracket a b * Obelisk.ExteriorField.bracket b c * Obelisk.ExteriorField.bracket c a)
-/
#guard_msgs in
#check ObeliskV6.Bridges.PortTransport.star_triangle_games

/--
info: 'ObeliskV6.Bridges.PortTransport.square_flat_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.PortTransport.square_flat_iff

/--
info: ObeliskV6.Bridges.PortTransport.square_flat_iff {α : Type} [Lean.Grind.Field α] (a b c d : Obelisk.ExteriorField.Port α)
  (hab : Obelisk.ExteriorField.bracket a b ≠ 0) (hbc : Obelisk.ExteriorField.bracket b c ≠ 0)
  (hcd : Obelisk.ExteriorField.bracket c d ≠ 0) (hda : Obelisk.ExteriorField.bracket d a ≠ 0) :
  (∀ (v : Obelisk.ExteriorField.Port α),
      ObeliskV6.Bridges.PortTransport.squareHol a b c d v = ObeliskV6.Bridges.PortTransport.negP v) ↔
    Obelisk.ExteriorField.bracket a b * Obelisk.ExteriorField.bracket c d =
      Obelisk.ExteriorField.bracket a d * Obelisk.ExteriorField.bracket b c
-/
#guard_msgs in
#check ObeliskV6.Bridges.PortTransport.square_flat_iff
