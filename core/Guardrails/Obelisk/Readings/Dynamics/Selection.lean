import Obelisk.Readings.Dynamics.Selection

/-! # Guard entries for `Obelisk.Readings.Dynamics.Selection`. See `Guardrails.lean` for the rules. -/

set_option pp.funBinderTypes true
set_option pp.coercions.types true

/-! ## Obelisk.Readings.Dynamics.Selection — `core/Obelisk/Readings/Dynamics/Selection.lean` -/

/--
info: def Obelisk.Readings.Dynamics.Selection.selF : Rat → Rat → Rat → Rat → Rat → Rat → Rat × Rat :=
fun (a b c d x y : Rat) => (x * (a * x + b * y), y * (c * x + d * y))
-/
#guard_msgs in
#print Obelisk.Readings.Dynamics.Selection.selF

/--
info: 'Obelisk.Readings.Dynamics.Selection.selection_wedge' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.Dynamics.Selection.selection_wedge

/--
info: Obelisk.Readings.Dynamics.Selection.selection_wedge (a b c d x y : Rat) :
  (Obelisk.Readings.Dynamics.Selection.selF a b c d x y).fst * y -
      (Obelisk.Readings.Dynamics.Selection.selF a b c d x y).snd * x =
    Obelisk.Games.cubicC (a - c) (b - d) x y
-/
#guard_msgs in
#check Obelisk.Readings.Dynamics.Selection.selection_wedge

/--
info: def Obelisk.Readings.Dynamics.Selection.f1 : Rat → Rat → Rat → Rat :=
fun (a b s : Rat) => a * s + b * (1 - s)
-/
#guard_msgs in
#print Obelisk.Readings.Dynamics.Selection.f1

/--
info: def Obelisk.Readings.Dynamics.Selection.f2 : Rat → Rat → Rat → Rat :=
fun (c d s : Rat) => c * s + d * (1 - s)
-/
#guard_msgs in
#print Obelisk.Readings.Dynamics.Selection.f2

/--
info: def Obelisk.Readings.Dynamics.Selection.fbar : Rat → Rat → Rat → Rat → Rat → Rat :=
fun (a b c d s : Rat) =>
  s * Obelisk.Readings.Dynamics.Selection.f1 a b s + (1 - s) * Obelisk.Readings.Dynamics.Selection.f2 c d s
-/
#guard_msgs in
#print Obelisk.Readings.Dynamics.Selection.fbar

/--
info: def Obelisk.Readings.Dynamics.Selection.sel : Rat → Rat → Rat → Rat → Rat → Rat :=
fun (a b c d s : Rat) =>
  s * Obelisk.Readings.Dynamics.Selection.f1 a b s * (Obelisk.Readings.Dynamics.Selection.fbar a b c d s)⁻¹
-/
#guard_msgs in
#print Obelisk.Readings.Dynamics.Selection.sel

/--
info: 'Obelisk.Readings.Dynamics.Selection.step_identity' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.Dynamics.Selection.step_identity

/--
info: Obelisk.Readings.Dynamics.Selection.step_identity (a b c d s sstar : Rat)
  (hrest : b - d + (a - c - (b - d)) * sstar = 0) :
  s * Obelisk.Readings.Dynamics.Selection.f1 a b s - sstar * Obelisk.Readings.Dynamics.Selection.fbar a b c d s =
    (s - sstar) * (Obelisk.Readings.Dynamics.Selection.fbar a b c d s + (a - c - (b - d)) * s * (1 - s))
-/
#guard_msgs in
#check Obelisk.Readings.Dynamics.Selection.step_identity

/--
info: 'Obelisk.Readings.Dynamics.Selection.sel_sub' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.Dynamics.Selection.sel_sub

/--
info: Obelisk.Readings.Dynamics.Selection.sel_sub (a b c d s sstar : Rat)
  (hf : Obelisk.Readings.Dynamics.Selection.fbar a b c d s ≠ 0) (hrest : b - d + (a - c - (b - d)) * sstar = 0) :
  Obelisk.Readings.Dynamics.Selection.sel a b c d s - sstar =
    (s - sstar) * (Obelisk.Readings.Dynamics.Selection.fbar a b c d s + (a - c - (b - d)) * s * (1 - s)) *
      (Obelisk.Readings.Dynamics.Selection.fbar a b c d s)⁻¹
-/
#guard_msgs in
#check Obelisk.Readings.Dynamics.Selection.sel_sub

/--
info: 'Obelisk.Readings.Dynamics.Selection.sel_rest' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.Dynamics.Selection.sel_rest

/--
info: Obelisk.Readings.Dynamics.Selection.sel_rest (a b c d sstar : Rat)
  (hf : Obelisk.Readings.Dynamics.Selection.fbar a b c d sstar ≠ 0) (hrest : b - d + (a - c - (b - d)) * sstar = 0) :
  Obelisk.Readings.Dynamics.Selection.sel a b c d sstar = sstar
-/
#guard_msgs in
#check Obelisk.Readings.Dynamics.Selection.sel_rest

/--
info: 'Obelisk.Readings.Dynamics.Selection.overshoot' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.Dynamics.Selection.overshoot

/--
info: Obelisk.Readings.Dynamics.Selection.overshoot (a b c d s sstar : Rat)
  (hf : 0 < Obelisk.Readings.Dynamics.Selection.fbar a b c d s) (hrest : b - d + (a - c - (b - d)) * sstar = 0)
  (hneg : Obelisk.Readings.Dynamics.Selection.fbar a b c d s + (a - c - (b - d)) * s * (1 - s) < 0) (hs : s ≠ sstar) :
  (Obelisk.Readings.Dynamics.Selection.sel a b c d s - sstar) * (s - sstar) < 0
-/
#guard_msgs in
#check Obelisk.Readings.Dynamics.Selection.overshoot

/--
info: 'Obelisk.Readings.Dynamics.Selection.no_order_preserving_root' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.Dynamics.Selection.no_order_preserving_root

/--
info: Obelisk.Readings.Dynamics.Selection.no_order_preserving_root (a b c d s sstar : Rat)
  (hf : 0 < Obelisk.Readings.Dynamics.Selection.fbar a b c d s)
  (hfs : Obelisk.Readings.Dynamics.Selection.fbar a b c d sstar ≠ 0) (hrest : b - d + (a - c - (b - d)) * sstar = 0)
  (hneg : Obelisk.Readings.Dynamics.Selection.fbar a b c d s + (a - c - (b - d)) * s * (1 - s) < 0) (hs : s ≠ sstar) :
  ¬∃ (g : Rat → Rat),
      (∀ (x y : Rat), x ≤ y → g x ≤ g y) ∧ ∀ (x : Rat), g (g x) = Obelisk.Readings.Dynamics.Selection.sel a b c d x
-/
#guard_msgs in
#check Obelisk.Readings.Dynamics.Selection.no_order_preserving_root

/--
info: 'Obelisk.Readings.Dynamics.Selection.hawk_dove_witness' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.Dynamics.Selection.hawk_dove_witness

/--
info: Obelisk.Readings.Dynamics.Selection.hawk_dove_witness :
  ¬∃ (g : Rat → Rat),
      (∀ (x y : Rat), x ≤ y → g x ≤ g y) ∧
        ∀ (x : Rat), g (g x) = Obelisk.Readings.Dynamics.Selection.sel (-1 / 4) 1 1 (-1 / 4) x
-/
#guard_msgs in
#check Obelisk.Readings.Dynamics.Selection.hawk_dove_witness
