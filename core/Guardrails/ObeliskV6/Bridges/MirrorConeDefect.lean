import ObeliskV6.Bridges.MirrorConeDefect

/-! # Guard entries for `ObeliskV6.Bridges.MirrorConeDefect`. See `Guardrails.lean` for the rules. -/

set_option pp.funBinderTypes true
set_option pp.coercions.types true

/-! ## ObeliskV6.Bridges.MirrorConeDefect — `core/ObeliskV6/Bridges/MirrorConeDefect.lean` -/

/--
info: def ObeliskV6.Bridges.MirrorConeDefect.coneGt : Bool →
  ObeliskV6.Cocycles.Z2xZ2.G → ObeliskV6.Bridges.SwapExtension.Gt :=
fun (s : Bool) (g : ObeliskV6.Cocycles.Z2xZ2.G) =>
  ⟨(↑(ObeliskV6.Bridges.QuaternionFourClass.ι (ObeliskV6.Bridges.ConeBoundaryGroup.toQ (s, g))) : Nat), ⋯⟩
-/
#guard_msgs in
#print ObeliskV6.Bridges.MirrorConeDefect.coneGt

/--
info: def ObeliskV6.Bridges.MirrorConeDefect.diagProbe : ObeliskV6.Bridges.KleinFluxProbes.Co → Int :=
fun (f : ObeliskV6.Bridges.KleinFluxProbes.Co) =>
  (ObeliskV6.Bridges.KleinFluxProbes.probe f (ObeliskV6.Bridges.ConeFluxProbes.axis false) +
      ObeliskV6.Bridges.KleinFluxProbes.probe f (ObeliskV6.Bridges.ConeFluxProbes.axis true)) %
    2
-/
#guard_msgs in
#print ObeliskV6.Bridges.MirrorConeDefect.diagProbe

/--
info: 'ObeliskV6.Bridges.MirrorConeDefect.diagProbe_invariant' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.MirrorConeDefect.diagProbe_invariant

/--
info: ObeliskV6.Bridges.MirrorConeDefect.diagProbe_invariant {f h : ObeliskV6.Bridges.KleinFluxProbes.Co}
  (e : ObeliskV6.Bridges.KleinFluxProbes.same f h) :
  ObeliskV6.Bridges.MirrorConeDefect.diagProbe f = ObeliskV6.Bridges.MirrorConeDefect.diagProbe h
-/
#guard_msgs in
#check ObeliskV6.Bridges.MirrorConeDefect.diagProbe_invariant

/--
info: 'ObeliskV6.Bridges.MirrorConeDefect.chi_reorders' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.MirrorConeDefect.chi_reorders

/--
info: ObeliskV6.Bridges.MirrorConeDefect.chi_reorders (g h : ObeliskV6.Cocycles.Z2xZ2.G) (s t : Bool) :
  ObeliskV6.Bridges.QuaternionClass.mul (ObeliskV6.Bridges.ConeBoundaryGroup.toQ (s, g))
      (ObeliskV6.Bridges.ConeBoundaryGroup.toQ (t, h)) =
    ObeliskV6.Bridges.QuaternionClass.mul
      (ObeliskV6.Bridges.ConeBoundaryGroup.toQ
        (ObeliskV6.Bridges.LadderSurface.chi g h == 1, ObeliskV6.Cocycles.Z2xZ2.zero))
      (ObeliskV6.Bridges.QuaternionClass.mul (ObeliskV6.Bridges.ConeBoundaryGroup.toQ (t, h))
        (ObeliskV6.Bridges.ConeBoundaryGroup.toQ (s, g)))
-/
#guard_msgs in
#check ObeliskV6.Bridges.MirrorConeDefect.chi_reorders

/--
info: 'ObeliskV6.Bridges.MirrorConeDefect.chi_from_ordered_probes' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.MirrorConeDefect.chi_from_ordered_probes

/--
info: ObeliskV6.Bridges.MirrorConeDefect.chi_from_ordered_probes (g : ObeliskV6.Cocycles.Z2xZ2.G)
  (f : ObeliskV6.Bridges.KleinFluxProbes.Co)
  (hf : ObeliskV6.Bridges.KleinFluxProbes.same f (ObeliskV6.Bridges.KleinFluxProbes.F g)) :
  ObeliskV6.Bridges.LadderSurface.chi g ObeliskV6.Cocycles.Z2xZ2.zero = 0 ∧
    ObeliskV6.Bridges.LadderSurface.chi g (ObeliskV6.Bridges.ConeFluxProbes.axis false) =
        ObeliskV6.Bridges.KleinFluxProbes.probe f (ObeliskV6.Bridges.ConeFluxProbes.axis false) ∧
      ObeliskV6.Bridges.LadderSurface.chi g (ObeliskV6.Bridges.ConeFluxProbes.axis true) =
          ObeliskV6.Bridges.KleinFluxProbes.probe f (ObeliskV6.Bridges.ConeFluxProbes.axis true) ∧
        ObeliskV6.Bridges.LadderSurface.chi g (true, true) = ObeliskV6.Bridges.MirrorConeDefect.diagProbe f
-/
#guard_msgs in
#check ObeliskV6.Bridges.MirrorConeDefect.chi_from_ordered_probes

/--
info: 'ObeliskV6.Bridges.MirrorConeDefect.diagonal_commutator_from_sum' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.MirrorConeDefect.diagonal_commutator_from_sum

/--
info: ObeliskV6.Bridges.MirrorConeDefect.diagonal_commutator_from_sum (g : ObeliskV6.Cocycles.Z2xZ2.G)
  (f : ObeliskV6.Bridges.KleinFluxProbes.Co)
  (hf : ObeliskV6.Bridges.KleinFluxProbes.same f (ObeliskV6.Bridges.KleinFluxProbes.F g)) (s t : Bool) :
  ObeliskV6.Bridges.KleinFluxProbes.probe (ObeliskV6.Bridges.KleinFluxProbes.F g) (true, true) = 0 ∧
    ObeliskV6.Bridges.QuaternionClass.mul (ObeliskV6.Bridges.ConeBoundaryGroup.toQ (s, g))
        (ObeliskV6.Bridges.ConeBoundaryGroup.toQ (t, true, true)) =
      ObeliskV6.Bridges.QuaternionClass.mul
        (ObeliskV6.Bridges.ConeBoundaryGroup.toQ
          (ObeliskV6.Bridges.MirrorConeDefect.diagProbe f == 1, ObeliskV6.Cocycles.Z2xZ2.zero))
        (ObeliskV6.Bridges.QuaternionClass.mul (ObeliskV6.Bridges.ConeBoundaryGroup.toQ (t, true, true))
          (ObeliskV6.Bridges.ConeBoundaryGroup.toQ (s, g)))
-/
#guard_msgs in
#check ObeliskV6.Bridges.MirrorConeDefect.diagonal_commutator_from_sum

/--
info: 'ObeliskV6.Bridges.MirrorConeDefect.odd_conj_cone_lift' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.MirrorConeDefect.odd_conj_cone_lift

/--
info: ObeliskV6.Bridges.MirrorConeDefect.odd_conj_cone_lift (u : ObeliskV6.Bridges.SwapExtension.Gt) (hu : (↑u : Nat) ≥ 16) :
  (ObeliskV6.Bridges.SwapExtension.toD u).snd = true ∧
    ∀ (s : Bool) (g : ObeliskV6.Cocycles.Z2xZ2.G),
      ∃ (s' : Bool),
        ObeliskV6.Bridges.SwapExtension.tconj u (ObeliskV6.Bridges.MirrorConeDefect.coneGt s g) =
          ObeliskV6.Bridges.MirrorConeDefect.coneGt s' (ObeliskV6.Bridges.MirrorExtension.sw g)
-/
#guard_msgs in
#check ObeliskV6.Bridges.MirrorConeDefect.odd_conj_cone_lift

/--
info: 'ObeliskV6.Bridges.MirrorConeDefect.odd_conj_swaps_axes_fixes_XZ' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.MirrorConeDefect.odd_conj_swaps_axes_fixes_XZ

/--
info: ObeliskV6.Bridges.MirrorConeDefect.odd_conj_swaps_axes_fixes_XZ (u : ObeliskV6.Bridges.SwapExtension.Gt) :
  (↑u : Nat) ≥ 16 →
    ∀ (s : Bool),
      (∃ (s' : Bool),
          ObeliskV6.Bridges.SwapExtension.tconj u
              (ObeliskV6.Bridges.MirrorConeDefect.coneGt s (ObeliskV6.Bridges.ConeFluxProbes.axis false)) =
            ObeliskV6.Bridges.MirrorConeDefect.coneGt s' (ObeliskV6.Bridges.ConeFluxProbes.axis true)) ∧
        (∃ (s' : Bool),
            ObeliskV6.Bridges.SwapExtension.tconj u
                (ObeliskV6.Bridges.MirrorConeDefect.coneGt s (ObeliskV6.Bridges.ConeFluxProbes.axis true)) =
              ObeliskV6.Bridges.MirrorConeDefect.coneGt s' (ObeliskV6.Bridges.ConeFluxProbes.axis false)) ∧
          ∃ (s' : Bool),
            ObeliskV6.Bridges.SwapExtension.tconj u (ObeliskV6.Bridges.MirrorConeDefect.coneGt s (true, true)) =
              ObeliskV6.Bridges.MirrorConeDefect.coneGt s' (true, true)
-/
#guard_msgs in
#check ObeliskV6.Bridges.MirrorConeDefect.odd_conj_swaps_axes_fixes_XZ

/--
info: 'ObeliskV6.Bridges.MirrorConeDefect.mirror_swaps_probes' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.MirrorConeDefect.mirror_swaps_probes

/--
info: ObeliskV6.Bridges.MirrorConeDefect.mirror_swaps_probes (g : ObeliskV6.Cocycles.Z2xZ2.G)
  (f : ObeliskV6.Bridges.KleinFluxProbes.Co)
  (hf : ObeliskV6.Bridges.KleinFluxProbes.same f (ObeliskV6.Bridges.KleinFluxProbes.F g)) (b : Bool) :
  ObeliskV6.Bridges.KleinFluxProbes.probe (ObeliskV6.Bridges.KleinFluxProbes.F (ObeliskV6.Bridges.MirrorExtension.sw g))
        (ObeliskV6.Bridges.ConeFluxProbes.axis b) =
      ObeliskV6.Bridges.KleinFluxProbes.probe f (ObeliskV6.Bridges.ConeFluxProbes.axis !b) ∧
    ObeliskV6.Bridges.KleinFluxProbes.decode
          (ObeliskV6.Bridges.KleinFluxProbes.F (ObeliskV6.Bridges.MirrorExtension.sw g)) =
        ObeliskV6.Bridges.MirrorExtension.sw (ObeliskV6.Bridges.KleinFluxProbes.decode f) ∧
      ObeliskV6.Bridges.MirrorConeDefect.diagProbe
          (ObeliskV6.Bridges.KleinFluxProbes.F (ObeliskV6.Bridges.MirrorExtension.sw g)) =
        ObeliskV6.Bridges.MirrorConeDefect.diagProbe f
-/
#guard_msgs in
#check ObeliskV6.Bridges.MirrorConeDefect.mirror_swaps_probes

/--
info: 'ObeliskV6.Bridges.MirrorConeDefect.chi_mirror_invariant' does not depend on any axioms
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.MirrorConeDefect.chi_mirror_invariant

/--
info: ObeliskV6.Bridges.MirrorConeDefect.chi_mirror_invariant (g h : ObeliskV6.Cocycles.Z2xZ2.G) :
  ObeliskV6.Bridges.LadderSurface.chi (ObeliskV6.Bridges.MirrorExtension.sw g)
      (ObeliskV6.Bridges.MirrorExtension.sw h) =
    ObeliskV6.Bridges.LadderSurface.chi g h
-/
#guard_msgs in
#check ObeliskV6.Bridges.MirrorConeDefect.chi_mirror_invariant

/--
info: 'ObeliskV6.Bridges.MirrorConeDefect.cosetX_iff_probe' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.MirrorConeDefect.cosetX_iff_probe

/--
info: ObeliskV6.Bridges.MirrorConeDefect.cosetX_iff_probe (g h : ObeliskV6.Cocycles.Z2xZ2.G) :
  (ObeliskV6.Bridges.MirrorTwoCategory.Hset.any fun (h1 : ObeliskV6.Bridges.MirrorExtension.D) =>
      ObeliskV6.Bridges.MirrorTwoCategory.Hset.any fun (h2 : ObeliskV6.Bridges.MirrorExtension.D) =>
        ObeliskV6.Bridges.MirrorExtension.mul
            (ObeliskV6.Bridges.MirrorExtension.mul h1 (ObeliskV6.Bridges.MirrorExtension.iota g)) h2 ==
          ObeliskV6.Bridges.MirrorExtension.iota h) =
    (ObeliskV6.Bridges.KleinFluxProbes.probe (ObeliskV6.Bridges.KleinFluxProbes.F g)
        (ObeliskV6.Bridges.ConeFluxProbes.axis false) ==
      ObeliskV6.Bridges.KleinFluxProbes.probe (ObeliskV6.Bridges.KleinFluxProbes.F h)
        (ObeliskV6.Bridges.ConeFluxProbes.axis false))
-/
#guard_msgs in
#check ObeliskV6.Bridges.MirrorConeDefect.cosetX_iff_probe

/--
info: 'ObeliskV6.Bridges.MirrorConeDefect.ty_fusion_transversal_by_probe' does not depend on any axioms
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.MirrorConeDefect.ty_fusion_transversal_by_probe

/--
info: ObeliskV6.Bridges.MirrorConeDefect.ty_fusion_transversal_by_probe :
  List.map ObeliskV6.Bridges.MirrorExtension.iota
        [ObeliskV6.Cocycles.Z2xZ2.zero, ObeliskV6.Bridges.ConeFluxProbes.axis true] =
      [ObeliskV6.Bridges.MirrorExtension.one, ObeliskV6.Bridges.MirrorExtension.iota (false, true)] ∧
    ObeliskV6.Bridges.MirrorTwoCategory.d8X.conjH ObeliskV6.Bridges.MirrorExtension.mirror =
        [ObeliskV6.Bridges.MirrorExtension.one, ObeliskV6.Bridges.MirrorExtension.iota (false, true)] ∧
      ObeliskV6.Bridges.KleinFluxProbes.probe (ObeliskV6.Bridges.KleinFluxProbes.F ObeliskV6.Cocycles.Z2xZ2.zero)
            (ObeliskV6.Bridges.ConeFluxProbes.axis false) =
          0 ∧
        ObeliskV6.Bridges.KleinFluxProbes.probe
              (ObeliskV6.Bridges.KleinFluxProbes.F (ObeliskV6.Bridges.ConeFluxProbes.axis true))
              (ObeliskV6.Bridges.ConeFluxProbes.axis false) =
            1 ∧
          ∀ (g : ObeliskV6.Cocycles.Z2xZ2.G),
            ∃ (c : Bool),
              ObeliskV6.Bridges.KleinFluxProbes.probe (ObeliskV6.Bridges.KleinFluxProbes.F g)
                    (ObeliskV6.Bridges.ConeFluxProbes.axis false) =
                  ObeliskV6.Bridges.KleinFluxProbes.probe
                    (ObeliskV6.Bridges.KleinFluxProbes.F
                      (if c = true then ObeliskV6.Bridges.ConeFluxProbes.axis true else ObeliskV6.Cocycles.Z2xZ2.zero))
                    (ObeliskV6.Bridges.ConeFluxProbes.axis false) ∧
                ∀ (c' : Bool),
                  ObeliskV6.Bridges.KleinFluxProbes.probe (ObeliskV6.Bridges.KleinFluxProbes.F g)
                        (ObeliskV6.Bridges.ConeFluxProbes.axis false) =
                      ObeliskV6.Bridges.KleinFluxProbes.probe
                        (ObeliskV6.Bridges.KleinFluxProbes.F
                          (if c' = true then ObeliskV6.Bridges.ConeFluxProbes.axis true
                          else ObeliskV6.Cocycles.Z2xZ2.zero))
                        (ObeliskV6.Bridges.ConeFluxProbes.axis false) →
                    c' = c
-/
#guard_msgs in
#check ObeliskV6.Bridges.MirrorConeDefect.ty_fusion_transversal_by_probe

/--
info: 'ObeliskV6.Bridges.MirrorConeDefect.mirror_defect_fusion_reads_X_commutator' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.MirrorConeDefect.mirror_defect_fusion_reads_X_commutator

/--
info: ObeliskV6.Bridges.MirrorConeDefect.mirror_defect_fusion_reads_X_commutator
  (fusionIs : List ObeliskV6.Bridges.MirrorExtension.D → Prop)
  (hDY : ObeliskV6.Cited.FusionExtensions.TYDefectFusion ObeliskV6.Bridges.MirrorTwoCategory.d8X fusionIs) :
  fusionIs
      (List.map ObeliskV6.Bridges.MirrorExtension.iota
        [ObeliskV6.Cocycles.Z2xZ2.zero, ObeliskV6.Bridges.ConeFluxProbes.axis true]) ∧
    (∀ (s t : Bool),
        ObeliskV6.Bridges.QuaternionClass.mul
            (ObeliskV6.Bridges.ConeBoundaryGroup.toQ (s, ObeliskV6.Cocycles.Z2xZ2.zero))
            (ObeliskV6.Bridges.ConeBoundaryGroup.toQ (t, ObeliskV6.Bridges.ConeFluxProbes.axis false)) =
          ObeliskV6.Bridges.QuaternionClass.mul
            (ObeliskV6.Bridges.ConeBoundaryGroup.toQ (t, ObeliskV6.Bridges.ConeFluxProbes.axis false))
            (ObeliskV6.Bridges.ConeBoundaryGroup.toQ (s, ObeliskV6.Cocycles.Z2xZ2.zero))) ∧
      ∀ (s t : Bool),
        ObeliskV6.Bridges.QuaternionClass.mul
            (ObeliskV6.Bridges.ConeBoundaryGroup.toQ (s, ObeliskV6.Bridges.ConeFluxProbes.axis true))
            (ObeliskV6.Bridges.ConeBoundaryGroup.toQ (t, ObeliskV6.Bridges.ConeFluxProbes.axis false)) =
          ObeliskV6.Bridges.QuaternionClass.mul
            (ObeliskV6.Bridges.ConeBoundaryGroup.toQ (true, ObeliskV6.Cocycles.Z2xZ2.zero))
            (ObeliskV6.Bridges.QuaternionClass.mul
              (ObeliskV6.Bridges.ConeBoundaryGroup.toQ (t, ObeliskV6.Bridges.ConeFluxProbes.axis false))
              (ObeliskV6.Bridges.ConeBoundaryGroup.toQ (s, ObeliskV6.Bridges.ConeFluxProbes.axis true)))
-/
#guard_msgs in
#check ObeliskV6.Bridges.MirrorConeDefect.mirror_defect_fusion_reads_X_commutator
