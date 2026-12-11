import ObeliskV6.Bridges.PortStabiliser

/-! # Guard entries for `ObeliskV6.Bridges.PortStabiliser`. See `Guardrails.lean` for the rules. -/

set_option pp.funBinderTypes true
set_option pp.coercions.types true

/-! ## ObeliskV6.Bridges.PortStabiliser — `core/ObeliskV6/Bridges/PortStabiliser.lean` -/

/--
info: def ObeliskV6.Bridges.PortStabiliser.app : {α : Type} →
  [Lean.Grind.Field α] →
    ObeliskV6.Forms.HarmonicQuadruple.M2 α → Obelisk.ExteriorField.Port α → Obelisk.ExteriorField.Port α :=
fun {α : Type} [Lean.Grind.Field α] (M : ObeliskV6.Forms.HarmonicQuadruple.M2 α) (v : Obelisk.ExteriorField.Port α) =>
  { u := M.a * v.u + M.b * v.v, v := M.c * v.u + M.d * v.v }
-/
#guard_msgs in
#print ObeliskV6.Bridges.PortStabiliser.app

/--
info: def ObeliskV6.Bridges.PortStabiliser.Keeps : {α : Type} →
  [Lean.Grind.Field α] → ObeliskV6.Forms.HarmonicQuadruple.M2 α → Obelisk.ExteriorField.Port α → Prop :=
fun {α : Type} [Lean.Grind.Field α] (M : ObeliskV6.Forms.HarmonicQuadruple.M2 α) (p : Obelisk.ExteriorField.Port α) =>
  Obelisk.ExteriorField.bracket (ObeliskV6.Bridges.PortStabiliser.app M p) p = 0
-/
#guard_msgs in
#print ObeliskV6.Bridges.PortStabiliser.Keeps

/--
info: def ObeliskV6.Bridges.PortStabiliser.Carries : {α : Type} →
  [Lean.Grind.Field α] →
    ObeliskV6.Forms.HarmonicQuadruple.M2 α → Obelisk.ExteriorField.Port α → Obelisk.ExteriorField.Port α → Prop :=
fun {α : Type} [Lean.Grind.Field α] (M : ObeliskV6.Forms.HarmonicQuadruple.M2 α) (p q : Obelisk.ExteriorField.Port α) =>
  Obelisk.ExteriorField.bracket (ObeliskV6.Bridges.PortStabiliser.app M p) q = 0
-/
#guard_msgs in
#print ObeliskV6.Bridges.PortStabiliser.Carries

/--
info: 'ObeliskV6.Bridges.PortStabiliser.app_mul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.PortStabiliser.app_mul

/--
info: ObeliskV6.Bridges.PortStabiliser.app_mul {α : Type} [Lean.Grind.Field α] (M N : ObeliskV6.Forms.HarmonicQuadruple.M2 α)
  (v : Obelisk.ExteriorField.Port α) :
  ObeliskV6.Bridges.PortStabiliser.app (M.mul N) v =
    ObeliskV6.Bridges.PortStabiliser.app M (ObeliskV6.Bridges.PortStabiliser.app N v)
-/
#guard_msgs in
#check ObeliskV6.Bridges.PortStabiliser.app_mul

/--
info: 'ObeliskV6.Bridges.PortStabiliser.compose_keeps' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.PortStabiliser.compose_keeps

/--
info: ObeliskV6.Bridges.PortStabiliser.compose_keeps {α : Type} [Lean.Grind.Field α]
  (M N : ObeliskV6.Forms.HarmonicQuadruple.M2 α) (p q r : Obelisk.ExteriorField.Port α) (hq : q.u ≠ 0 ∨ q.v ≠ 0)
  (hN : ObeliskV6.Bridges.PortStabiliser.Carries N p q) (hM : ObeliskV6.Bridges.PortStabiliser.Carries M q r) :
  ObeliskV6.Bridges.PortStabiliser.Carries (M.mul N) p r
-/
#guard_msgs in
#check ObeliskV6.Bridges.PortStabiliser.compose_keeps

/--
info: 'ObeliskV6.Bridges.PortStabiliser.three_fixed_scalar' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.PortStabiliser.three_fixed_scalar

/--
info: ObeliskV6.Bridges.PortStabiliser.three_fixed_scalar {α : Type} [Lean.Grind.Field α]
  (M : ObeliskV6.Forms.HarmonicQuadruple.M2 α) (a b c : Obelisk.ExteriorField.Port α)
  (hab : Obelisk.ExteriorField.bracket a b ≠ 0) (hbc : Obelisk.ExteriorField.bracket b c ≠ 0)
  (hca : Obelisk.ExteriorField.bracket c a ≠ 0) (ha : ObeliskV6.Bridges.PortStabiliser.Keeps M a)
  (hb : ObeliskV6.Bridges.PortStabiliser.Keeps M b) (hc : ObeliskV6.Bridges.PortStabiliser.Keeps M c) :
  M.b = 0 ∧ M.c = 0 ∧ M.a = M.d
-/
#guard_msgs in
#check ObeliskV6.Bridges.PortStabiliser.three_fixed_scalar

/--
info: 'ObeliskV6.Bridges.PortStabiliser.two_fixed_diagonal' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.PortStabiliser.two_fixed_diagonal

/--
info: ObeliskV6.Bridges.PortStabiliser.two_fixed_diagonal {α : Type} [Lean.Grind.Field α]
  (M : ObeliskV6.Forms.HarmonicQuadruple.M2 α) (a b : Obelisk.ExteriorField.Port α)
  (hab : Obelisk.ExteriorField.bracket a b ≠ 0) (ha : ObeliskV6.Bridges.PortStabiliser.Keeps M a)
  (hb : ObeliskV6.Bridges.PortStabiliser.Keeps M b) :
  ∃ (x : α),
    ∃ (y : α),
      ∀ (v : Obelisk.ExteriorField.Port α),
        ObeliskV6.Bridges.PortStabiliser.app M v =
          {
            u :=
              x * (Obelisk.ExteriorField.bracket v b / Obelisk.ExteriorField.bracket a b) * a.u +
                y * (Obelisk.ExteriorField.bracket a v / Obelisk.ExteriorField.bracket a b) * b.u,
            v :=
              x * (Obelisk.ExteriorField.bracket v b / Obelisk.ExteriorField.bracket a b) * a.v +
                y * (Obelisk.ExteriorField.bracket a v / Obelisk.ExteriorField.bracket a b) * b.v }
-/
#guard_msgs in
#check ObeliskV6.Bridges.PortStabiliser.two_fixed_diagonal

/--
info: 'ObeliskV6.Bridges.PortStabiliser.one_fixed_parabolic' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.PortStabiliser.one_fixed_parabolic

/--
info: ObeliskV6.Bridges.PortStabiliser.one_fixed_parabolic {α : Type} [Lean.Grind.Field α] :
  ObeliskV6.Bridges.PortStabiliser.Keeps { a := 1, b := 1, c := 0, d := 1 } { u := 1, v := 0 } ∧
    ∀ (p : Obelisk.ExteriorField.Port α),
      ObeliskV6.Bridges.PortStabiliser.Keeps { a := 1, b := 1, c := 0, d := 1 } p → p.v = 0
-/
#guard_msgs in
#check ObeliskV6.Bridges.PortStabiliser.one_fixed_parabolic

/--
info: 'ObeliskV6.Bridges.PortStabiliser.cycle_three_scalar' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.PortStabiliser.cycle_three_scalar

/--
info: ObeliskV6.Bridges.PortStabiliser.cycle_three_scalar {α : Type} [Lean.Grind.Field α]
  (M : ObeliskV6.Forms.HarmonicQuadruple.M2 α) (a b c : Obelisk.ExteriorField.Port α)
  (hab : Obelisk.ExteriorField.bracket a b ≠ 0) (hbc : Obelisk.ExteriorField.bracket b c ≠ 0)
  (hca : Obelisk.ExteriorField.bracket c a ≠ 0) (ha0 : a.u ≠ 0 ∨ a.v ≠ 0) (hb0 : b.u ≠ 0 ∨ b.v ≠ 0)
  (hc0 : c.u ≠ 0 ∨ c.v ≠ 0) (h1 : ObeliskV6.Bridges.PortStabiliser.Carries M a b)
  (h2 : ObeliskV6.Bridges.PortStabiliser.Carries M b c) (h3 : ObeliskV6.Bridges.PortStabiliser.Carries M c a) :
  have M3 := M.mul (M.mul M);
  M3.b = 0 ∧ M3.c = 0 ∧ M3.a = M3.d
-/
#guard_msgs in
#check ObeliskV6.Bridges.PortStabiliser.cycle_three_scalar

/--
info: 'ObeliskV6.Bridges.PortStabiliser.swap_three_scalar' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.PortStabiliser.swap_three_scalar

/--
info: ObeliskV6.Bridges.PortStabiliser.swap_three_scalar {α : Type} [Lean.Grind.Field α]
  (M : ObeliskV6.Forms.HarmonicQuadruple.M2 α) (a b c : Obelisk.ExteriorField.Port α)
  (hab : Obelisk.ExteriorField.bracket a b ≠ 0) (hbc : Obelisk.ExteriorField.bracket b c ≠ 0)
  (hca : Obelisk.ExteriorField.bracket c a ≠ 0) (ha0 : a.u ≠ 0 ∨ a.v ≠ 0) (hb0 : b.u ≠ 0 ∨ b.v ≠ 0)
  (hc0 : c.u ≠ 0 ∨ c.v ≠ 0) (h1 : ObeliskV6.Bridges.PortStabiliser.Carries M a b)
  (h2 : ObeliskV6.Bridges.PortStabiliser.Carries M b a) (h3 : ObeliskV6.Bridges.PortStabiliser.Keeps M c) :
  have M2' := M.mul M;
  M2'.b = 0 ∧ M2'.c = 0 ∧ M2'.a = M2'.d
-/
#guard_msgs in
#check ObeliskV6.Bridges.PortStabiliser.swap_three_scalar
