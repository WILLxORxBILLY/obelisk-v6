import ObeliskV6.Bridges.CutHolonomy

/-! # Guard entries for `ObeliskV6.Bridges.CutHolonomy`. See `Guardrails.lean` for the rules. -/

set_option pp.funBinderTypes true
set_option pp.coercions.types true

/-! ## ObeliskV6.Bridges.CutHolonomy — `core/ObeliskV6/Bridges/CutHolonomy.lean` -/

/--
info: 'ObeliskV6.Bridges.CutHolonomy.cross_scale' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.CutHolonomy.cross_scale

/--
info: ObeliskV6.Bridges.CutHolonomy.cross_scale {α : Type} [Lean.Grind.CommRing α] (a b c d : Obelisk.ExteriorField.Port α)
  (l m n r : α) :
  Obelisk.ExteriorField.bracket { u := l * a.u, v := l * a.v } { u := m * b.u, v := m * b.v } *
        Obelisk.ExteriorField.bracket { u := n * c.u, v := n * c.v } { u := r * d.u, v := r * d.v } *
      (Obelisk.ExteriorField.bracket a d * Obelisk.ExteriorField.bracket b c) =
    Obelisk.ExteriorField.bracket a b * Obelisk.ExteriorField.bracket c d *
      (Obelisk.ExteriorField.bracket { u := l * a.u, v := l * a.v } { u := r * d.u, v := r * d.v } *
        Obelisk.ExteriorField.bracket { u := m * b.u, v := m * b.v } { u := n * c.u, v := n * c.v })
-/
#guard_msgs in
#check ObeliskV6.Bridges.CutHolonomy.cross_scale

/--
info: 'ObeliskV6.Bridges.CutHolonomy.hol_commutes_scale' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.CutHolonomy.hol_commutes_scale

/--
info: ObeliskV6.Bridges.CutHolonomy.hol_commutes_scale (g Q : ObeliskV6.Forms.Hermitian.MC) (k : Rat) :
  ObeliskV6.Bridges.LorentzCone.lorentz g (ObeliskV6.Forms.Hermitian.smulM (ObeliskV6.Forms.Hermitian.rq k) Q) =
    ObeliskV6.Forms.Hermitian.smulM (ObeliskV6.Forms.Hermitian.rq k) (ObeliskV6.Bridges.LorentzCone.lorentz g Q)
-/
#guard_msgs in
#check ObeliskV6.Bridges.CutHolonomy.hol_commutes_scale
