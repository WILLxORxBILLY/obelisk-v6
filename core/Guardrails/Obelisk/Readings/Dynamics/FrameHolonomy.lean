import Obelisk.Readings.Dynamics.FrameHolonomy

/-! # Guard entries for `Obelisk.Readings.Dynamics.FrameHolonomy`. See `Guardrails.lean` for the rules. -/

set_option pp.funBinderTypes true
set_option pp.coercions.types true

/-! ## Obelisk.Readings.Dynamics.FrameHolonomy — `core/Obelisk/Readings/Dynamics/FrameHolonomy.lean` -/

/--
info: structure Obelisk.Readings.Dynamics.FrameHolonomy.Frame : Type
number of parameters: 0
fields:
  Obelisk.Readings.Dynamics.FrameHolonomy.Frame.s : Rat
  Obelisk.Readings.Dynamics.FrameHolonomy.Frame.flip : Bool
constructor:
  Obelisk.Readings.Dynamics.FrameHolonomy.Frame.mk (s : Rat) (flip : Bool) :
    Obelisk.Readings.Dynamics.FrameHolonomy.Frame
-/
#guard_msgs in
#print Obelisk.Readings.Dynamics.FrameHolonomy.Frame

/--
info: def Obelisk.Readings.Dynamics.FrameHolonomy.Frame.sign : Obelisk.Readings.Dynamics.FrameHolonomy.Frame → Rat :=
fun (g : Obelisk.Readings.Dynamics.FrameHolonomy.Frame) => if g.flip = true then -1 else 1
-/
#guard_msgs in
#print Obelisk.Readings.Dynamics.FrameHolonomy.Frame.sign

/--
info: def Obelisk.Readings.Dynamics.FrameHolonomy.Frame.act : Obelisk.Readings.Dynamics.FrameHolonomy.Frame → Rat → Rat :=
fun (g : Obelisk.Readings.Dynamics.FrameHolonomy.Frame) (t : Rat) => g.sign * t + g.s
-/
#guard_msgs in
#print Obelisk.Readings.Dynamics.FrameHolonomy.Frame.act

/--
info: def Obelisk.Readings.Dynamics.FrameHolonomy.Frame.comp : Obelisk.Readings.Dynamics.FrameHolonomy.Frame →
  Obelisk.Readings.Dynamics.FrameHolonomy.Frame → Obelisk.Readings.Dynamics.FrameHolonomy.Frame :=
fun (g h : Obelisk.Readings.Dynamics.FrameHolonomy.Frame) => { s := g.s + g.sign * h.s, flip := g.flip != h.flip }
-/
#guard_msgs in
#print Obelisk.Readings.Dynamics.FrameHolonomy.Frame.comp

/--
info: 'Obelisk.Readings.Dynamics.FrameHolonomy.comp_act' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.Dynamics.FrameHolonomy.comp_act

/--
info: Obelisk.Readings.Dynamics.FrameHolonomy.comp_act (g h : Obelisk.Readings.Dynamics.FrameHolonomy.Frame) (t : Rat) :
  (g.comp h).act t = g.act (h.act t)
-/
#guard_msgs in
#check Obelisk.Readings.Dynamics.FrameHolonomy.comp_act

/--
info: def Obelisk.Readings.Dynamics.FrameHolonomy.recal : Rat →
  Obelisk.Readings.Dynamics.FrameHolonomy.Frame → Obelisk.Readings.Dynamics.FrameHolonomy.Frame :=
fun (a : Rat) (g : Obelisk.Readings.Dynamics.FrameHolonomy.Frame) => { s := g.s + (1 - g.sign) * a, flip := g.flip }
-/
#guard_msgs in
#print Obelisk.Readings.Dynamics.FrameHolonomy.recal

/--
info: 'Obelisk.Readings.Dynamics.FrameHolonomy.recalibrate' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.Dynamics.FrameHolonomy.recalibrate

/--
info: Obelisk.Readings.Dynamics.FrameHolonomy.recalibrate (a : Rat) (g : Obelisk.Readings.Dynamics.FrameHolonomy.Frame)
  (t : Rat) : (Obelisk.Readings.Dynamics.FrameHolonomy.recal a g).act (t + a) = g.act t + a
-/
#guard_msgs in
#check Obelisk.Readings.Dynamics.FrameHolonomy.recalibrate

/--
info: 'Obelisk.Readings.Dynamics.FrameHolonomy.two_reflections' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.Dynamics.FrameHolonomy.two_reflections

/--
info: Obelisk.Readings.Dynamics.FrameHolonomy.two_reflections (s u : Rat) :
  { s := s, flip := true }.comp { s := u, flip := true } = { s := s - u, flip := false }
-/
#guard_msgs in
#check Obelisk.Readings.Dynamics.FrameHolonomy.two_reflections

/--
info: 'Obelisk.Readings.Dynamics.FrameHolonomy.fixes_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.Dynamics.FrameHolonomy.fixes_iff

/--
info: Obelisk.Readings.Dynamics.FrameHolonomy.fixes_iff (g : Obelisk.Readings.Dynamics.FrameHolonomy.Frame) (t : Rat) :
  g.act t = t ↔ g.flip = false ∧ g.s = 0 ∨ g.flip = true ∧ t = g.s / 2
-/
#guard_msgs in
#check Obelisk.Readings.Dynamics.FrameHolonomy.fixes_iff

/--
info: 'Obelisk.Readings.Dynamics.FrameHolonomy.binary_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.Dynamics.FrameHolonomy.binary_iff

/--
info: Obelisk.Readings.Dynamics.FrameHolonomy.binary_iff (hs : List Obelisk.Readings.Dynamics.FrameHolonomy.Frame) :
  (∃ (t : Rat), ∀ (g : Obelisk.Readings.Dynamics.FrameHolonomy.Frame), g ∈ hs → g.act t = t) ↔
    (∀ (g : Obelisk.Readings.Dynamics.FrameHolonomy.Frame), g ∈ hs → g.flip = false → g.s = 0) ∧
      ∀ (g : Obelisk.Readings.Dynamics.FrameHolonomy.Frame),
        g ∈ hs →
          ∀ (h : Obelisk.Readings.Dynamics.FrameHolonomy.Frame),
            h ∈ hs → g.flip = true → h.flip = true → (g.comp h).s = 0
-/
#guard_msgs in
#check Obelisk.Readings.Dynamics.FrameHolonomy.binary_iff
