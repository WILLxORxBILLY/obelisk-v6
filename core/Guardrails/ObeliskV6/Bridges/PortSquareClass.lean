import ObeliskV6.Bridges.PortSquareClass

/-! # Guard entries for `ObeliskV6.Bridges.PortSquareClass`. See `Guardrails.lean` for the rules. -/

set_option pp.funBinderTypes true
set_option pp.coercions.types true

/-! ## ObeliskV6.Bridges.PortSquareClass — `core/ObeliskV6/Bridges/PortSquareClass.lean` -/

/--
info: def ObeliskV6.Bridges.PortSquareClass.tracelessPart : {α : Type} →
  [Lean.Grind.Field α] → ObeliskV6.Forms.HarmonicQuadruple.M2 α → ObeliskV6.Forms.SquareClass.T α :=
fun {α : Type} [Lean.Grind.Field α] (M : ObeliskV6.Forms.HarmonicQuadruple.M2 α) =>
  { a := (M.a - M.d) * 2⁻¹, b := M.b, c := M.c }
-/
#guard_msgs in
#print ObeliskV6.Bridges.PortSquareClass.tracelessPart

/--
info: def ObeliskV6.Bridges.PortSquareClass.Vanishes : {α : Type} →
  [Lean.Grind.Field α] → ObeliskV6.Forms.SquareClass.T α → Prop :=
fun {α : Type} [Lean.Grind.Field α] (A : ObeliskV6.Forms.SquareClass.T α) => A.a = 0 ∧ A.b = 0 ∧ A.c = 0
-/
#guard_msgs in
#print ObeliskV6.Bridges.PortSquareClass.Vanishes

/--
info: 'ObeliskV6.Bridges.PortSquareClass.keeps_iff_isPort' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.PortSquareClass.keeps_iff_isPort

/--
info: ObeliskV6.Bridges.PortSquareClass.keeps_iff_isPort {α : Type} [Lean.Grind.Field α]
  (M : ObeliskV6.Forms.HarmonicQuadruple.M2 α) (p : Obelisk.ExteriorField.Port α) (h2 : 2 ≠ 0)
  (hp : p.u ≠ 0 ∨ p.v ≠ 0) :
  ObeliskV6.Bridges.PortStabiliser.Keeps M p ↔
    ObeliskV6.Forms.SquareClass.IsPort (ObeliskV6.Bridges.PortSquareClass.tracelessPart M) p.u p.v
-/
#guard_msgs in
#check ObeliskV6.Bridges.PortSquareClass.keeps_iff_isPort

/--
info: 'ObeliskV6.Bridges.PortSquareClass.sq_disc' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.PortSquareClass.sq_disc

/--
info: ObeliskV6.Bridges.PortSquareClass.sq_disc {α : Type} [Lean.Grind.Field α] (M : ObeliskV6.Forms.HarmonicQuadruple.M2 α)
  (h2 : 2 ≠ 0) :
  (ObeliskV6.Bridges.PortSquareClass.tracelessPart M).sq * 4 = (M.a + M.d) * (M.a + M.d) - 4 * (M.a * M.d - M.b * M.c)
-/
#guard_msgs in
#check ObeliskV6.Bridges.PortSquareClass.sq_disc

/--
info: 'ObeliskV6.Bridges.PortSquareClass.no_kept_line' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.PortSquareClass.no_kept_line

/--
info: ObeliskV6.Bridges.PortSquareClass.no_kept_line {α : Type} [Lean.Grind.Field α]
  (M : ObeliskV6.Forms.HarmonicQuadruple.M2 α) (h2 : 2 ≠ 0)
  (hs : ¬ObeliskV6.Forms.SquareClass.IsSquare (ObeliskV6.Bridges.PortSquareClass.tracelessPart M).sq)
  (p : Obelisk.ExteriorField.Port α) (hp : p.u ≠ 0 ∨ p.v ≠ 0) : ¬ObeliskV6.Bridges.PortStabiliser.Keeps M p
-/
#guard_msgs in
#check ObeliskV6.Bridges.PortSquareClass.no_kept_line

/--
info: 'ObeliskV6.Bridges.PortSquareClass.one_kept_line' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.PortSquareClass.one_kept_line

/--
info: ObeliskV6.Bridges.PortSquareClass.one_kept_line {α : Type} [Lean.Grind.Field α]
  (M : ObeliskV6.Forms.HarmonicQuadruple.M2 α) (h2 : 2 ≠ 0)
  (hz : (ObeliskV6.Bridges.PortSquareClass.tracelessPart M).sq = 0)
  (hn : ¬ObeliskV6.Bridges.PortSquareClass.Vanishes (ObeliskV6.Bridges.PortSquareClass.tracelessPart M)) :
  ∃ (p : Obelisk.ExteriorField.Port α),
    (p.u ≠ 0 ∨ p.v ≠ 0) ∧
      ObeliskV6.Bridges.PortStabiliser.Keeps M p ∧
        ∀ (q : Obelisk.ExteriorField.Port α),
          q.u ≠ 0 ∨ q.v ≠ 0 → ObeliskV6.Bridges.PortStabiliser.Keeps M q → Obelisk.ExteriorField.bracket p q = 0
-/
#guard_msgs in
#check ObeliskV6.Bridges.PortSquareClass.one_kept_line

/--
info: 'ObeliskV6.Bridges.PortSquareClass.two_kept_lines' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.PortSquareClass.two_kept_lines

/--
info: ObeliskV6.Bridges.PortSquareClass.two_kept_lines {α : Type} [Lean.Grind.Field α]
  (M : ObeliskV6.Forms.HarmonicQuadruple.M2 α) (h2 : 2 ≠ 0) (s : α)
  (hs : (ObeliskV6.Bridges.PortSquareClass.tracelessPart M).sq = s * s) (hs0 : s ≠ 0) :
  ∃ (p : Obelisk.ExteriorField.Port α),
    ∃ (q : Obelisk.ExteriorField.Port α),
      (p.u ≠ 0 ∨ p.v ≠ 0) ∧
        (q.u ≠ 0 ∨ q.v ≠ 0) ∧
          ObeliskV6.Bridges.PortStabiliser.Keeps M p ∧
            ObeliskV6.Bridges.PortStabiliser.Keeps M q ∧
              Obelisk.ExteriorField.bracket p q ≠ 0 ∧
                ∀ (r : Obelisk.ExteriorField.Port α),
                  r.u ≠ 0 ∨ r.v ≠ 0 →
                    ObeliskV6.Bridges.PortStabiliser.Keeps M r →
                      Obelisk.ExteriorField.bracket p r = 0 ∨ Obelisk.ExteriorField.bracket q r = 0
-/
#guard_msgs in
#check ObeliskV6.Bridges.PortSquareClass.two_kept_lines

/--
info: 'ObeliskV6.Bridges.PortSquareClass.rat_hasPort' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.PortSquareClass.rat_hasPort

/--
info: ObeliskV6.Bridges.PortSquareClass.rat_hasPort (M : ObeliskV6.Forms.HarmonicQuadruple.M2 Rat) :
  ObeliskV6.Forms.PortDecide.hasPort (ObeliskV6.Bridges.PortSquareClass.tracelessPart M) = true ↔
    ∃ (p : Obelisk.ExteriorField.Port Rat), (p.u ≠ 0 ∨ p.v ≠ 0) ∧ ObeliskV6.Bridges.PortStabiliser.Keeps M p
-/
#guard_msgs in
#check ObeliskV6.Bridges.PortSquareClass.rat_hasPort
