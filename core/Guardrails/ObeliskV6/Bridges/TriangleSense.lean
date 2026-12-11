import ObeliskV6.Bridges.TriangleSense

/-! # Guard entries for `ObeliskV6.Bridges.TriangleSense`. See `Guardrails.lean` for the rules. -/

set_option pp.funBinderTypes true
set_option pp.coercions.types true

/-! ## ObeliskV6.Bridges.TriangleSense — `core/ObeliskV6/Bridges/TriangleSense.lean` -/

/--
info: def ObeliskV6.Bridges.TriangleSense.act : {α : Type} →
  [Lean.Grind.Field α] → Obelisk.Games.TL α → Obelisk.ExteriorField.Port α → Obelisk.ExteriorField.Port α :=
fun {α : Type} [Lean.Grind.Field α] (A : Obelisk.Games.TL α) (v : Obelisk.ExteriorField.Port α) =>
  { u := A.a * v.u + A.b * v.v, v := A.c * v.u - A.a * v.v }
-/
#guard_msgs in
#print ObeliskV6.Bridges.TriangleSense.act

/--
info: def ObeliskV6.Bridges.TriangleSense.refl : {α : Type} →
  [Lean.Grind.Field α] →
    Obelisk.ExteriorField.Port α →
      Obelisk.ExteriorField.Port α → Obelisk.ExteriorField.Port α → Obelisk.ExteriorField.Port α :=
fun {α : Type} [Lean.Grind.Field α] (p q v : Obelisk.ExteriorField.Port α) =>
  ObeliskV6.Bridges.PortTransport.smulP (Obelisk.ExteriorField.bracket p q)⁻¹
    (ObeliskV6.Bridges.TriangleSense.act (Obelisk.Games.el { p := p, q := q }) v)
-/
#guard_msgs in
#print ObeliskV6.Bridges.TriangleSense.refl

/--
info: 'ObeliskV6.Bridges.TriangleSense.refl_sq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.TriangleSense.refl_sq

/--
info: ObeliskV6.Bridges.TriangleSense.refl_sq {α : Type} [Lean.Grind.Field α] (p q : Obelisk.ExteriorField.Port α)
  (h : Obelisk.ExteriorField.bracket p q ≠ 0) (v : Obelisk.ExteriorField.Port α) :
  ObeliskV6.Bridges.TriangleSense.refl p q (ObeliskV6.Bridges.TriangleSense.refl p q v) = v
-/
#guard_msgs in
#check ObeliskV6.Bridges.TriangleSense.refl_sq

/--
info: 'ObeliskV6.Bridges.TriangleSense.transport_sq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.TriangleSense.transport_sq

/--
info: ObeliskV6.Bridges.TriangleSense.transport_sq {α : Type} [Lean.Grind.Field α] (a b c : Obelisk.ExteriorField.Port α)
  (hab : Obelisk.ExteriorField.bracket a b ≠ 0) (hbc : Obelisk.ExteriorField.bracket b c ≠ 0)
  (v : Obelisk.ExteriorField.Port α) :
  ObeliskV6.Bridges.PortTransport.transport a b c (ObeliskV6.Bridges.PortTransport.transport a b c v) =
    ObeliskV6.Bridges.PortTransport.negP
      (ObeliskV6.Bridges.TriangleSense.refl b c (ObeliskV6.Bridges.TriangleSense.refl a b v))
-/
#guard_msgs in
#check ObeliskV6.Bridges.TriangleSense.transport_sq

/--
info: 'ObeliskV6.Bridges.TriangleSense.triangle_span' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.TriangleSense.triangle_span

/--
info: ObeliskV6.Bridges.TriangleSense.triangle_span {α : Type} [Lean.Grind.Field α] (a b c : Obelisk.ExteriorField.Port α)
  (hab : Obelisk.ExteriorField.bracket a b ≠ 0) (hbc : Obelisk.ExteriorField.bracket b c ≠ 0)
  (hca : Obelisk.ExteriorField.bracket c a ≠ 0) (v : Obelisk.ExteriorField.Port α) :
  ObeliskV6.Bridges.PortTransport.addP (ObeliskV6.Bridges.PortTransport.triangleHol a b c v)
      (ObeliskV6.Bridges.PortTransport.triangleHol a b c v) =
    ObeliskV6.Bridges.PortTransport.addP
      (ObeliskV6.Bridges.PortTransport.addP (ObeliskV6.Bridges.TriangleSense.refl a b v)
        (ObeliskV6.Bridges.TriangleSense.refl a b v))
      (ObeliskV6.Bridges.PortTransport.addP (ObeliskV6.Bridges.TriangleSense.refl b c v)
        (ObeliskV6.Bridges.TriangleSense.refl c a v))
-/
#guard_msgs in
#check ObeliskV6.Bridges.TriangleSense.triangle_span

/--
info: 'ObeliskV6.Bridges.TriangleSense.triangle_sense' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.TriangleSense.triangle_sense

/--
info: ObeliskV6.Bridges.TriangleSense.triangle_sense {α : Type} [Lean.Grind.Field α] (a b c : Obelisk.ExteriorField.Port α)
  (hab : Obelisk.ExteriorField.bracket a b ≠ 0) (hbc : Obelisk.ExteriorField.bracket b c ≠ 0)
  (hca : Obelisk.ExteriorField.bracket c a ≠ 0) :
  Obelisk.Games.triple (Obelisk.Games.el { p := a, q := b }) (Obelisk.Games.el { p := b, q := c })
        (Obelisk.Games.el { p := c, q := a }) *
      Obelisk.ExteriorField.bracket a (ObeliskV6.Bridges.PortTransport.triangleHol a b c a) =
    -8 *
      (Obelisk.ExteriorField.bracket a b * Obelisk.ExteriorField.bracket c a *
        (Obelisk.ExteriorField.bracket a b * Obelisk.ExteriorField.bracket c a))
-/
#guard_msgs in
#check ObeliskV6.Bridges.TriangleSense.triangle_sense
