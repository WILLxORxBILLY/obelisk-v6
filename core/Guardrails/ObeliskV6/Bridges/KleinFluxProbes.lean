import ObeliskV6.Bridges.KleinFluxProbes

/-! # Guard entries for `ObeliskV6.Bridges.KleinFluxProbes`. See `Guardrails.lean` for the rules. -/

set_option pp.funBinderTypes true
set_option pp.coercions.types true

/-! ## ObeliskV6.Bridges.KleinFluxProbes — `core/ObeliskV6/Bridges/KleinFluxProbes.lean` -/

/--
info: @[reducible] def ObeliskV6.Bridges.KleinFluxProbes.Co : Type :=
ObeliskV6.Cocycles.Z2xZ2.G → ObeliskV6.Cocycles.Z2xZ2.G → ObeliskV6.Cocycles.Z2xZ2.G → Int
-/
#guard_msgs in
#print ObeliskV6.Bridges.KleinFluxProbes.Co

/--
info: def ObeliskV6.Bridges.KleinFluxProbes.F : ObeliskV6.Cocycles.Z2xZ2.G → ObeliskV6.Bridges.KleinFluxProbes.Co :=
fun (g : ObeliskV6.Cocycles.Z2xZ2.G) =>
  ObeliskV6.Cocycles.Z2xZ2.slant
    (fun (a b c d : ObeliskV6.Cocycles.Z2xZ2.G) =>
      ObeliskV6.Bridges.MirrorTwoCategory.pt (ObeliskV6.Bridges.MirrorExtension.iota a)
        (ObeliskV6.Bridges.MirrorExtension.iota b) (ObeliskV6.Bridges.MirrorExtension.iota c)
        (ObeliskV6.Bridges.MirrorExtension.iota d))
    g
-/
#guard_msgs in
#print ObeliskV6.Bridges.KleinFluxProbes.F

/--
info: def ObeliskV6.Bridges.KleinFluxProbes.probe : ObeliskV6.Bridges.KleinFluxProbes.Co → ObeliskV6.Cocycles.Z2xZ2.G → Int :=
fun (f : ObeliskV6.Bridges.KleinFluxProbes.Co) (k : ObeliskV6.Cocycles.Z2xZ2.G) =>
  (f k ObeliskV6.Cocycles.Z2xZ2.zero k + f k k k) % 2
-/
#guard_msgs in
#print ObeliskV6.Bridges.KleinFluxProbes.probe

/--
info: def ObeliskV6.Bridges.KleinFluxProbes.decode : ObeliskV6.Bridges.KleinFluxProbes.Co → ObeliskV6.Cocycles.Z2xZ2.G :=
fun (f : ObeliskV6.Bridges.KleinFluxProbes.Co) =>
  (ObeliskV6.Bridges.KleinFluxProbes.probe f (false, true) == 1,
    ObeliskV6.Bridges.KleinFluxProbes.probe f (true, false) == 1)
-/
#guard_msgs in
#print ObeliskV6.Bridges.KleinFluxProbes.decode

/--
info: def ObeliskV6.Bridges.KleinFluxProbes.same : ObeliskV6.Bridges.KleinFluxProbes.Co →
  ObeliskV6.Bridges.KleinFluxProbes.Co → Prop :=
fun (f h : ObeliskV6.Bridges.KleinFluxProbes.Co) =>
  ∃ (B : ObeliskV6.Cocycles.Z2xZ2.G → ObeliskV6.Cocycles.Z2xZ2.G → Rat),
    ∀ (a b c : ObeliskV6.Cocycles.Z2xZ2.G),
      ∃ (n : Int),
        (↑(f a b c - h a b c) : Rat) / 2 -
            (B b c - B (ObeliskV6.Cocycles.Z2xZ2.add a b) c + B a (ObeliskV6.Cocycles.Z2xZ2.add b c) - B a b) =
          (↑n : Rat)
-/
#guard_msgs in
#print ObeliskV6.Bridges.KleinFluxProbes.same

/--
info: 'ObeliskV6.Bridges.KleinFluxProbes.cocycle' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.KleinFluxProbes.cocycle

/--
info: ObeliskV6.Bridges.KleinFluxProbes.cocycle (g a b c d : ObeliskV6.Cocycles.Z2xZ2.G) :
  (ObeliskV6.Bridges.KleinFluxProbes.F g b c d -
              ObeliskV6.Bridges.KleinFluxProbes.F g (ObeliskV6.Cocycles.Z2xZ2.add a b) c d +
            ObeliskV6.Bridges.KleinFluxProbes.F g a (ObeliskV6.Cocycles.Z2xZ2.add b c) d -
          ObeliskV6.Bridges.KleinFluxProbes.F g a b (ObeliskV6.Cocycles.Z2xZ2.add c d) +
        ObeliskV6.Bridges.KleinFluxProbes.F g a b c) %
      2 =
    0
-/
#guard_msgs in
#check ObeliskV6.Bridges.KleinFluxProbes.cocycle

/--
info: 'ObeliskV6.Bridges.KleinFluxProbes.probe_invariant' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.KleinFluxProbes.probe_invariant

/--
info: ObeliskV6.Bridges.KleinFluxProbes.probe_invariant {f h : ObeliskV6.Bridges.KleinFluxProbes.Co}
  (e : ObeliskV6.Bridges.KleinFluxProbes.same f h) (k : ObeliskV6.Cocycles.Z2xZ2.G) :
  ObeliskV6.Bridges.KleinFluxProbes.probe f k = ObeliskV6.Bridges.KleinFluxProbes.probe h k
-/
#guard_msgs in
#check ObeliskV6.Bridges.KleinFluxProbes.probe_invariant

/--
info: 'ObeliskV6.Bridges.KleinFluxProbes.decode_flux' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.KleinFluxProbes.decode_flux

/--
info: ObeliskV6.Bridges.KleinFluxProbes.decode_flux (g : ObeliskV6.Cocycles.Z2xZ2.G) :
  ObeliskV6.Bridges.KleinFluxProbes.decode (ObeliskV6.Bridges.KleinFluxProbes.F g) = g
-/
#guard_msgs in
#check ObeliskV6.Bridges.KleinFluxProbes.decode_flux

/--
info: 'ObeliskV6.Bridges.KleinFluxProbes.injective_classes' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.KleinFluxProbes.injective_classes

/--
info: ObeliskV6.Bridges.KleinFluxProbes.injective_classes {g h : ObeliskV6.Cocycles.Z2xZ2.G}
  (e :
    ObeliskV6.Bridges.KleinFluxProbes.same (ObeliskV6.Bridges.KleinFluxProbes.F g)
      (ObeliskV6.Bridges.KleinFluxProbes.F h)) :
  g = h
-/
#guard_msgs in
#check ObeliskV6.Bridges.KleinFluxProbes.injective_classes

/--
info: 'ObeliskV6.Bridges.KleinFluxProbes.additive' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.KleinFluxProbes.additive

/--
info: ObeliskV6.Bridges.KleinFluxProbes.additive (g h : ObeliskV6.Cocycles.Z2xZ2.G) :
  ObeliskV6.Bridges.KleinFluxProbes.same (ObeliskV6.Bridges.KleinFluxProbes.F (ObeliskV6.Cocycles.Z2xZ2.add g h))
    fun (a b c : ObeliskV6.Cocycles.Z2xZ2.G) =>
    ObeliskV6.Bridges.KleinFluxProbes.F g a b c + ObeliskV6.Bridges.KleinFluxProbes.F h a b c
-/
#guard_msgs in
#check ObeliskV6.Bridges.KleinFluxProbes.additive
