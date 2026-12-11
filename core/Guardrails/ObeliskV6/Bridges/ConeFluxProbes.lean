import ObeliskV6.Bridges.ConeFluxProbes

/-! # Guard entries for `ObeliskV6.Bridges.ConeFluxProbes`. See `Guardrails.lean` for the rules. -/

set_option pp.funBinderTypes true
set_option pp.coercions.types true

/-! ## ObeliskV6.Bridges.ConeFluxProbes — `core/ObeliskV6/Bridges/ConeFluxProbes.lean` -/

/--
info: def ObeliskV6.Bridges.ConeFluxProbes.axis : Bool → ObeliskV6.Cocycles.Z2xZ2.G :=
fun (b : Bool) => (!b, b)
-/
#guard_msgs in
#print ObeliskV6.Bridges.ConeFluxProbes.axis

/--
info: 'ObeliskV6.Bridges.ConeFluxProbes.probe_reorders' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.ConeFluxProbes.probe_reorders

/--
info: ObeliskV6.Bridges.ConeFluxProbes.probe_reorders (g : ObeliskV6.Cocycles.Z2xZ2.G) (b s t : Bool) :
  ObeliskV6.Bridges.QuaternionClass.mul (ObeliskV6.Bridges.ConeBoundaryGroup.toQ (s, g))
      (ObeliskV6.Bridges.ConeBoundaryGroup.toQ (t, ObeliskV6.Bridges.ConeFluxProbes.axis b)) =
    ObeliskV6.Bridges.QuaternionClass.mul
      (ObeliskV6.Bridges.ConeBoundaryGroup.toQ
        (ObeliskV6.Bridges.KleinFluxProbes.probe (ObeliskV6.Bridges.KleinFluxProbes.F g)
              (ObeliskV6.Bridges.ConeFluxProbes.axis b) ==
            1,
          false, false))
      (ObeliskV6.Bridges.QuaternionClass.mul
        (ObeliskV6.Bridges.ConeBoundaryGroup.toQ (t, ObeliskV6.Bridges.ConeFluxProbes.axis b))
        (ObeliskV6.Bridges.ConeBoundaryGroup.toQ (s, g)))
-/
#guard_msgs in
#check ObeliskV6.Bridges.ConeFluxProbes.probe_reorders

/--
info: 'ObeliskV6.Bridges.ConeFluxProbes.class_reorders' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.ConeFluxProbes.class_reorders

/--
info: ObeliskV6.Bridges.ConeFluxProbes.class_reorders (g : ObeliskV6.Cocycles.Z2xZ2.G)
  (f : ObeliskV6.Bridges.KleinFluxProbes.Co)
  (h : ObeliskV6.Bridges.KleinFluxProbes.same f (ObeliskV6.Bridges.KleinFluxProbes.F g)) (b s t : Bool) :
  ObeliskV6.Bridges.QuaternionClass.mul (ObeliskV6.Bridges.ConeBoundaryGroup.toQ (s, g))
      (ObeliskV6.Bridges.ConeBoundaryGroup.toQ (t, ObeliskV6.Bridges.ConeFluxProbes.axis b)) =
    ObeliskV6.Bridges.QuaternionClass.mul
      (ObeliskV6.Bridges.ConeBoundaryGroup.toQ
        (ObeliskV6.Bridges.KleinFluxProbes.probe f (ObeliskV6.Bridges.ConeFluxProbes.axis b) == 1, false, false))
      (ObeliskV6.Bridges.QuaternionClass.mul
        (ObeliskV6.Bridges.ConeBoundaryGroup.toQ (t, ObeliskV6.Bridges.ConeFluxProbes.axis b))
        (ObeliskV6.Bridges.ConeBoundaryGroup.toQ (s, g)))
-/
#guard_msgs in
#check ObeliskV6.Bridges.ConeFluxProbes.class_reorders

/--
info: 'ObeliskV6.Bridges.ConeFluxProbes.class_iff_lift' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.ConeFluxProbes.class_iff_lift

/--
info: ObeliskV6.Bridges.ConeFluxProbes.class_iff_lift (g h : ObeliskV6.Cocycles.Z2xZ2.G) (s : Bool) :
  ObeliskV6.Bridges.KleinFluxProbes.same (ObeliskV6.Bridges.KleinFluxProbes.F g)
      (ObeliskV6.Bridges.KleinFluxProbes.F h) ↔
    ∃ (t : Bool), ObeliskV6.Bridges.ConeBoundaryGroup.toQ (s, g) = ObeliskV6.Bridges.ConeBoundaryGroup.toQ (t, h)
-/
#guard_msgs in
#check ObeliskV6.Bridges.ConeFluxProbes.class_iff_lift

/--
info: 'ObeliskV6.Bridges.ConeFluxProbes.diagonal_limit' does not depend on any axioms
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.ConeFluxProbes.diagonal_limit

/--
info: ObeliskV6.Bridges.ConeFluxProbes.diagonal_limit :
  (∀ (g : ObeliskV6.Cocycles.Z2xZ2.G),
      ObeliskV6.Bridges.KleinFluxProbes.probe (ObeliskV6.Bridges.KleinFluxProbes.F g) (true, true) = 0) ∧
    ObeliskV6.Bridges.QuaternionClass.mul
        (ObeliskV6.Bridges.ConeBoundaryGroup.toQ (false, ObeliskV6.Bridges.ConeFluxProbes.axis false))
        (ObeliskV6.Bridges.ConeBoundaryGroup.toQ (false, true, true)) ≠
      ObeliskV6.Bridges.QuaternionClass.mul (ObeliskV6.Bridges.ConeBoundaryGroup.toQ (false, true, true))
        (ObeliskV6.Bridges.ConeBoundaryGroup.toQ (false, ObeliskV6.Bridges.ConeFluxProbes.axis false))
-/
#guard_msgs in
#check ObeliskV6.Bridges.ConeFluxProbes.diagonal_limit
