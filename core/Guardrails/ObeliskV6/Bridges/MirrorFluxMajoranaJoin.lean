import ObeliskV6.Bridges.MirrorFluxMajoranaJoin

/-! # Guard entries for `ObeliskV6.Bridges.MirrorFluxMajoranaJoin`. See `Guardrails.lean` for the rules. -/

set_option pp.funBinderTypes true
set_option pp.coercions.types true

/-! ## ObeliskV6.Bridges.MirrorFluxMajoranaJoin — `core/ObeliskV6/Bridges/MirrorFluxMajoranaJoin.lean` -/

/--
info: def ObeliskV6.Bridges.MirrorFluxMajoranaJoin.fromG : ObeliskV6.Cocycles.Z2xZ2.G →
  ObeliskV6.Bridges.DistinctionGroup.Name :=
fun (x : ObeliskV6.Cocycles.Z2xZ2.G) =>
  match x with
  | (false, false) => ObeliskV6.Bridges.DistinctionGroup.Name.neither
  | (true, false) => ObeliskV6.Bridges.DistinctionGroup.Name.is
  | (false, true) => ObeliskV6.Bridges.DistinctionGroup.Name.isNot
  | (true, true) => ObeliskV6.Bridges.DistinctionGroup.Name.both
-/
#guard_msgs in
#print ObeliskV6.Bridges.MirrorFluxMajoranaJoin.fromG

/--
info: 'ObeliskV6.Bridges.MirrorFluxMajoranaJoin.distinction_klein_bijection' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.MirrorFluxMajoranaJoin.distinction_klein_bijection

/--
info: ObeliskV6.Bridges.MirrorFluxMajoranaJoin.distinction_klein_bijection :
  (∀ (n : ObeliskV6.Bridges.DistinctionGroup.Name),
      ObeliskV6.Bridges.MirrorFluxMajoranaJoin.fromG (ObeliskV6.Bridges.DistinctionGroup.toG n) = n) ∧
    (∀ (g : ObeliskV6.Cocycles.Z2xZ2.G),
        ObeliskV6.Bridges.DistinctionGroup.toG (ObeliskV6.Bridges.MirrorFluxMajoranaJoin.fromG g) = g) ∧
      (∀ (n : ObeliskV6.Bridges.DistinctionGroup.Name),
          ObeliskV6.Bridges.MirrorFluxMajoranaJoin.fromG
              (ObeliskV6.Bridges.KleinFluxProbes.decode
                (ObeliskV6.Bridges.KleinFluxProbes.F (ObeliskV6.Bridges.DistinctionGroup.toG n))) =
            n) ∧
        (∀ (n : ObeliskV6.Bridges.DistinctionGroup.Name) (f : ObeliskV6.Bridges.KleinFluxProbes.Co),
            ObeliskV6.Bridges.KleinFluxProbes.same f
                (ObeliskV6.Bridges.KleinFluxProbes.F (ObeliskV6.Bridges.DistinctionGroup.toG n)) →
              ObeliskV6.Bridges.MirrorFluxMajoranaJoin.fromG (ObeliskV6.Bridges.KleinFluxProbes.decode f) = n) ∧
          ObeliskV6.Bridges.DistinctionGroup.toPort (ObeliskV6.Bridges.MirrorFluxMajoranaJoin.fromG (false, false)) =
              Obelisk.Distinctions.neither ∧
            ObeliskV6.Bridges.DistinctionGroup.toPort (ObeliskV6.Bridges.MirrorFluxMajoranaJoin.fromG (true, false)) =
                Obelisk.Distinctions.is ∧
              ObeliskV6.Bridges.DistinctionGroup.toPort (ObeliskV6.Bridges.MirrorFluxMajoranaJoin.fromG (false, true)) =
                  Obelisk.Distinctions.isNot ∧
                ObeliskV6.Bridges.DistinctionGroup.toPort
                    (ObeliskV6.Bridges.MirrorFluxMajoranaJoin.fromG (true, true)) =
                  Obelisk.Distinctions.both
-/
#guard_msgs in
#check ObeliskV6.Bridges.MirrorFluxMajoranaJoin.distinction_klein_bijection

/--
info: def ObeliskV6.Bridges.MirrorFluxMajoranaJoin.mirrorSwapK : ObeliskV6.Cocycles.Z2xZ2.G → ObeliskV6.Cocycles.Z2xZ2.G :=
fun (g : ObeliskV6.Cocycles.Z2xZ2.G) => (g.snd, g.fst)
-/
#guard_msgs in
#print ObeliskV6.Bridges.MirrorFluxMajoranaJoin.mirrorSwapK

/--
info: 'ObeliskV6.Bridges.MirrorFluxMajoranaJoin.d8_mirror_conj_iota' does not depend on any axioms
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.MirrorFluxMajoranaJoin.d8_mirror_conj_iota

/--
info: ObeliskV6.Bridges.MirrorFluxMajoranaJoin.d8_mirror_conj_iota (g : ObeliskV6.Cocycles.Z2xZ2.G) :
  ObeliskV6.Bridges.MirrorTwoCategory.conj (ObeliskV6.Cocycles.Z2xZ2.zero, true)
      (ObeliskV6.Bridges.MirrorExtension.iota g) =
    ObeliskV6.Bridges.MirrorExtension.iota (ObeliskV6.Bridges.MirrorFluxMajoranaJoin.mirrorSwapK g)
-/
#guard_msgs in
#check ObeliskV6.Bridges.MirrorFluxMajoranaJoin.d8_mirror_conj_iota

/--
info: 'ObeliskV6.Bridges.MirrorFluxMajoranaJoin.mirror_swap_matches_distinction_exchIs' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.MirrorFluxMajoranaJoin.mirror_swap_matches_distinction_exchIs

/--
info: ObeliskV6.Bridges.MirrorFluxMajoranaJoin.mirror_swap_matches_distinction_exchIs
  (n : ObeliskV6.Bridges.DistinctionGroup.Name) :
  ObeliskV6.Bridges.MirrorFluxMajoranaJoin.mirrorSwapK (ObeliskV6.Bridges.DistinctionGroup.toG n) =
      ObeliskV6.Bridges.DistinctionGroup.dIs (ObeliskV6.Bridges.DistinctionGroup.toG n) ∧
    ObeliskV6.Bridges.MirrorFluxMajoranaJoin.fromG
          (ObeliskV6.Bridges.MirrorFluxMajoranaJoin.mirrorSwapK (ObeliskV6.Bridges.DistinctionGroup.toG n)) =
        ObeliskV6.Bridges.DistinctionGroup.onIs n ∧
      Obelisk.ExteriorField.Coincide (Obelisk.Distinctions.exchIs (ObeliskV6.Bridges.DistinctionGroup.toPort n))
        (ObeliskV6.Bridges.DistinctionGroup.toPort
          (ObeliskV6.Bridges.MirrorFluxMajoranaJoin.fromG
            (ObeliskV6.Bridges.MirrorFluxMajoranaJoin.mirrorSwapK (ObeliskV6.Bridges.DistinctionGroup.toG n))))
-/
#guard_msgs in
#check ObeliskV6.Bridges.MirrorFluxMajoranaJoin.mirror_swap_matches_distinction_exchIs

/--
info: 'ObeliskV6.Bridges.MirrorFluxMajoranaJoin.byproduct_add_boundary' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.MirrorFluxMajoranaJoin.byproduct_add_boundary

/--
info: ObeliskV6.Bridges.MirrorFluxMajoranaJoin.byproduct_add_boundary (g₁ g₂ : ObeliskV6.Cocycles.Z2xZ2.G) (o₁ o₂ : Bool)
  (b : ObeliskV6.Bridges.AdaptiveMajorana.Boundary4) :
  ObeliskV6.Bridges.AdaptiveMajorana.boundaryStep4 (ObeliskV6.Bridges.AdaptiveMajorana.Action4.byproduct g₁.fst g₁.snd)
      o₁
      (ObeliskV6.Bridges.AdaptiveMajorana.boundaryStep4
        (ObeliskV6.Bridges.AdaptiveMajorana.Action4.byproduct g₂.fst g₂.snd) o₂ b) =
    ObeliskV6.Bridges.AdaptiveMajorana.boundaryStep4
      (ObeliskV6.Bridges.AdaptiveMajorana.Action4.byproduct (ObeliskV6.Cocycles.Z2xZ2.add g₁ g₂).fst
        (ObeliskV6.Cocycles.Z2xZ2.add g₁ g₂).snd)
      false b
-/
#guard_msgs in
#check ObeliskV6.Bridges.MirrorFluxMajoranaJoin.byproduct_add_boundary

/--
info: 'ObeliskV6.Bridges.MirrorFluxMajoranaJoin.byproduct_add_carrier' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.MirrorFluxMajoranaJoin.byproduct_add_carrier

/--
info: ObeliskV6.Bridges.MirrorFluxMajoranaJoin.byproduct_add_carrier (g₁ g₂ : ObeliskV6.Cocycles.Z2xZ2.G)
  (ψ : ObeliskV6.Bridges.AdaptiveMajorana.Carrier4) :
  ObeliskV6.Bridges.AdaptiveMajorana.byproductConj g₁.fst g₁.snd
      (ObeliskV6.Bridges.AdaptiveMajorana.byproductConj g₂.fst g₂.snd ψ) =
    ObeliskV6.Bridges.AdaptiveMajorana.byproductConj (ObeliskV6.Cocycles.Z2xZ2.add g₁ g₂).fst
      (ObeliskV6.Cocycles.Z2xZ2.add g₁ g₂).snd ψ
-/
#guard_msgs in
#check ObeliskV6.Bridges.MirrorFluxMajoranaJoin.byproduct_add_carrier

/--
info: 'ObeliskV6.Bridges.MirrorFluxMajoranaJoin.klein_probes_read_byproduct_signs' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.MirrorFluxMajoranaJoin.klein_probes_read_byproduct_signs

/--
info: ObeliskV6.Bridges.MirrorFluxMajoranaJoin.klein_probes_read_byproduct_signs (g : ObeliskV6.Cocycles.Z2xZ2.G) :
  have kX := (true, false);
  have kZ := (false, true);
  ObeliskV6.Bridges.AdaptiveMajorana.boundaryStep4 (ObeliskV6.Bridges.AdaptiveMajorana.Action4.byproduct g.fst g.snd)
        false (1, 1, 1) =
      (1, 1 - 2 * ObeliskV6.Bridges.KleinFluxProbes.probe (ObeliskV6.Bridges.KleinFluxProbes.F g) kX,
        1 - 2 * ObeliskV6.Bridges.KleinFluxProbes.probe (ObeliskV6.Bridges.KleinFluxProbes.F g) kZ) ∧
    ObeliskV6.Bridges.KleinFluxProbes.decode (ObeliskV6.Bridges.KleinFluxProbes.F g) = g
-/
#guard_msgs in
#check ObeliskV6.Bridges.MirrorFluxMajoranaJoin.klein_probes_read_byproduct_signs

/--
info: 'ObeliskV6.Bridges.MirrorFluxMajoranaJoin.braid_intertwines_mirror_conj_boundary' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.MirrorFluxMajoranaJoin.braid_intertwines_mirror_conj_boundary

/--
info: ObeliskV6.Bridges.MirrorFluxMajoranaJoin.braid_intertwines_mirror_conj_boundary (g : ObeliskV6.Cocycles.Z2xZ2.G)
  (b : ObeliskV6.Bridges.AdaptiveMajorana.Boundary4) :
  ObeliskV6.Bridges.AdaptiveMajorana.boundaryStep4
      (ObeliskV6.Bridges.AdaptiveMajorana.Action4.byproduct (ObeliskV6.Bridges.MirrorFluxMajoranaJoin.mirrorSwapK g).fst
        (ObeliskV6.Bridges.MirrorFluxMajoranaJoin.mirrorSwapK g).snd)
      false
      (ObeliskV6.Bridges.AdaptiveMajorana.boundaryStep4 ObeliskV6.Bridges.AdaptiveMajorana.Action4.braidSwap false b) =
    ObeliskV6.Bridges.AdaptiveMajorana.boundaryStep4 ObeliskV6.Bridges.AdaptiveMajorana.Action4.braidSwap false
      (ObeliskV6.Bridges.AdaptiveMajorana.boundaryStep4
        (ObeliskV6.Bridges.AdaptiveMajorana.Action4.byproduct g.fst g.snd) false b)
-/
#guard_msgs in
#check ObeliskV6.Bridges.MirrorFluxMajoranaJoin.braid_intertwines_mirror_conj_boundary

/--
info: 'ObeliskV6.Bridges.MirrorFluxMajoranaJoin.braid_intertwines_mirror_conj_carrier' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.MirrorFluxMajoranaJoin.braid_intertwines_mirror_conj_carrier

/--
info: ObeliskV6.Bridges.MirrorFluxMajoranaJoin.braid_intertwines_mirror_conj_carrier (g : ObeliskV6.Cocycles.Z2xZ2.G)
  (ψ : ObeliskV6.Bridges.AdaptiveMajorana.Carrier4) :
  ObeliskV6.Bridges.AdaptiveMajorana.byproductConj (ObeliskV6.Bridges.MirrorFluxMajoranaJoin.mirrorSwapK g).fst
      (ObeliskV6.Bridges.MirrorFluxMajoranaJoin.mirrorSwapK g).snd (ObeliskV6.Bridges.AdaptiveMajorana.braidConj ψ) =
    ObeliskV6.Bridges.AdaptiveMajorana.braidConj (ObeliskV6.Bridges.AdaptiveMajorana.byproductConj g.fst g.snd ψ)
-/
#guard_msgs in
#check ObeliskV6.Bridges.MirrorFluxMajoranaJoin.braid_intertwines_mirror_conj_carrier

/--
info: 'ObeliskV6.Bridges.MirrorFluxMajoranaJoin.single_pairings_condense_full_klein_obstructed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.MirrorFluxMajoranaJoin.single_pairings_condense_full_klein_obstructed

/--
info: ObeliskV6.Bridges.MirrorFluxMajoranaJoin.single_pairings_condense_full_klein_obstructed :
  (ObeliskV6.Bridges.MirrorFluxMajoranaJoin.mirrorSwapK (true, true) = (true, true) ∧
      ObeliskV6.Bridges.KleinFluxProbes.probe (ObeliskV6.Bridges.KleinFluxProbes.F (true, true)) (true, false) = 1 ∧
        ObeliskV6.Bridges.KleinFluxProbes.probe (ObeliskV6.Bridges.KleinFluxProbes.F (true, true)) (false, true) = 1 ∧
          ObeliskV6.Bridges.SpinBoundary.tX.matrix.mul ObeliskV6.Bridges.SpinBoundary.tZ.matrix =
              ObeliskV6.Bridges.SpinBoundary.tXZ.matrix ∧
            ObeliskV6.Bridges.Information.MemoryInvariant.inv ObeliskV6.Bridges.SpinBoundary.tX.matrix
                ObeliskV6.Bridges.SpinBoundary.tZ.matrix =
              2) ∧
    ObeliskV6.Bridges.MirrorGappedBoundaries.rep 5 = 3 ∧
      ObeliskV6.Bridges.MirrorGappedBoundaries.freeMasks.contains 3 = true ∧
        ObeliskV6.Bridges.MirrorGappedBoundaries.freeMasks.contains 5 = true ∧
          ObeliskV6.Bridges.MirrorGappedBoundaries.freeMasks.contains 9 = true ∧
            ObeliskV6.Bridges.MirrorGappedBoundaries.freeMasks.contains 15 = false ∧
              ObeliskV6.Bridges.SwapGappedBoundaries.freeMasks.contains
                    (ObeliskV6.Bridges.SwapGappedBoundaries.preD 3) =
                  true ∧
                ObeliskV6.Bridges.SwapGappedBoundaries.freeMasks.contains
                      (ObeliskV6.Bridges.SwapGappedBoundaries.preD 5) =
                    true ∧
                  ObeliskV6.Bridges.SwapGappedBoundaries.freeMasks.contains
                        (ObeliskV6.Bridges.SwapGappedBoundaries.preD 9) =
                      true ∧
                    ObeliskV6.Bridges.SwapGappedBoundaries.freeMasks.contains
                        (ObeliskV6.Bridges.SwapGappedBoundaries.preD 15) =
                      false
-/
#guard_msgs in
#check ObeliskV6.Bridges.MirrorFluxMajoranaJoin.single_pairings_condense_full_klein_obstructed

/--
info: 'ObeliskV6.Bridges.MirrorFluxMajoranaJoin.mirror_boundary_count_and_defect_join' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.MirrorFluxMajoranaJoin.mirror_boundary_count_and_defect_join

/--
info: ObeliskV6.Bridges.MirrorFluxMajoranaJoin.mirror_boundary_count_and_defect_join :
  (ObeliskV6.Bridges.MirrorBoundaryCount.PairEquiv 3 (ObeliskV6.Bridges.MirrorBoundaryCount.psiQ (3, [1])) 3
        (ObeliskV6.Bridges.MirrorBoundaryCount.psiQ (3, [0])) ∧
      ObeliskV6.Bridges.MirrorBoundaryCount.PairEquiv 5 (ObeliskV6.Bridges.MirrorBoundaryCount.psiQ (5, [0])) 3
          (ObeliskV6.Bridges.MirrorBoundaryCount.psiQ (3, [0])) ∧
        ObeliskV6.Bridges.MirrorBoundaryCount.PairEquiv 5 (ObeliskV6.Bridges.MirrorBoundaryCount.psiQ (5, [1])) 3
            (ObeliskV6.Bridges.MirrorBoundaryCount.psiQ (3, [0])) ∧
          ¬ObeliskV6.Bridges.MirrorBoundaryCount.PairEquiv 9 (ObeliskV6.Bridges.MirrorBoundaryCount.psiQ (9, [0])) 9
                (ObeliskV6.Bridges.MirrorBoundaryCount.psiQ (9, [1])) ∧
            ∀ (Bd : Type),
              ObeliskV6.Bridges.MirrorBoundaryCount.MinimalBoundaryClassification Bd →
                ∃ (l : List Bd), l.length = 14 ∧ l.Nodup ∧ ∀ (b : Bd), b ∈ l) ∧
    (∀ (n : ObeliskV6.Bridges.DistinctionGroup.Name) (f : ObeliskV6.Bridges.KleinFluxProbes.Co),
        ObeliskV6.Bridges.KleinFluxProbes.same f
            (ObeliskV6.Bridges.KleinFluxProbes.F (ObeliskV6.Bridges.DistinctionGroup.toG n)) →
          ObeliskV6.Bridges.KleinFluxProbes.probe
                (ObeliskV6.Bridges.KleinFluxProbes.F (ObeliskV6.Bridges.DistinctionGroup.toG n))
                (ObeliskV6.Bridges.DistinctionGroup.toG ObeliskV6.Bridges.DistinctionGroup.Name.both) =
              0 ∧
            ObeliskV6.Bridges.MirrorConeDefect.diagProbe f =
              ObeliskV6.Bridges.LadderSurface.chi (ObeliskV6.Bridges.DistinctionGroup.toG n)
                (ObeliskV6.Bridges.DistinctionGroup.toG ObeliskV6.Bridges.DistinctionGroup.Name.both)) ∧
      ∀ (g h : ObeliskV6.Cocycles.Z2xZ2.G),
        (ObeliskV6.Bridges.MirrorTwoCategory.Hset.any fun (h1 : ObeliskV6.Bridges.MirrorExtension.D) =>
            ObeliskV6.Bridges.MirrorTwoCategory.Hset.any fun (h2 : ObeliskV6.Bridges.MirrorExtension.D) =>
              ObeliskV6.Bridges.MirrorExtension.mul
                  (ObeliskV6.Bridges.MirrorExtension.mul h1 (ObeliskV6.Bridges.MirrorExtension.iota g)) h2 ==
                ObeliskV6.Bridges.MirrorExtension.iota h) =
          ((ObeliskV6.Bridges.AdaptiveMajorana.boundaryStep4
                  (ObeliskV6.Bridges.AdaptiveMajorana.Action4.byproduct g.fst g.snd) false (1, 1, 1)).snd.fst ==
            (ObeliskV6.Bridges.AdaptiveMajorana.boundaryStep4
                  (ObeliskV6.Bridges.AdaptiveMajorana.Action4.byproduct h.fst h.snd) false (1, 1, 1)).snd.fst)
-/
#guard_msgs in
#check ObeliskV6.Bridges.MirrorFluxMajoranaJoin.mirror_boundary_count_and_defect_join

/--
info: 'ObeliskV6.Bridges.MirrorFluxMajoranaJoin.mirror_flux_majorana_witness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.MirrorFluxMajoranaJoin.mirror_flux_majorana_witness

/--
info: ObeliskV6.Bridges.MirrorFluxMajoranaJoin.mirror_flux_majorana_witness :
  List.map
        (fun (n : ObeliskV6.Bridges.DistinctionGroup.Name) =>
          ObeliskV6.Bridges.MirrorFluxMajoranaJoin.fromG
            (ObeliskV6.Bridges.KleinFluxProbes.decode
              (ObeliskV6.Bridges.KleinFluxProbes.F (ObeliskV6.Bridges.DistinctionGroup.toG n))))
        [ObeliskV6.Bridges.DistinctionGroup.Name.neither, ObeliskV6.Bridges.DistinctionGroup.Name.is,
          ObeliskV6.Bridges.DistinctionGroup.Name.isNot, ObeliskV6.Bridges.DistinctionGroup.Name.both] =
      [ObeliskV6.Bridges.DistinctionGroup.Name.neither, ObeliskV6.Bridges.DistinctionGroup.Name.is,
        ObeliskV6.Bridges.DistinctionGroup.Name.isNot, ObeliskV6.Bridges.DistinctionGroup.Name.both] ∧
    List.map
          (fun (n : ObeliskV6.Bridges.DistinctionGroup.Name) =>
            ObeliskV6.Bridges.MirrorFluxMajoranaJoin.fromG
              (ObeliskV6.Bridges.MirrorFluxMajoranaJoin.mirrorSwapK (ObeliskV6.Bridges.DistinctionGroup.toG n)))
          [ObeliskV6.Bridges.DistinctionGroup.Name.neither, ObeliskV6.Bridges.DistinctionGroup.Name.is,
            ObeliskV6.Bridges.DistinctionGroup.Name.isNot, ObeliskV6.Bridges.DistinctionGroup.Name.both] =
        [ObeliskV6.Bridges.DistinctionGroup.Name.neither, ObeliskV6.Bridges.DistinctionGroup.Name.isNot,
          ObeliskV6.Bridges.DistinctionGroup.Name.is, ObeliskV6.Bridges.DistinctionGroup.Name.both] ∧
      ObeliskV6.Bridges.AdaptiveMajorana.carrierStep4 ObeliskV6.Bridges.AdaptiveMajorana.Action4.braidSwap false
            (ObeliskV6.Bridges.AdaptiveMajorana.ofMSt ObeliskPairing.Majorana.Majorana.A4) =
          ObeliskV6.Bridges.AdaptiveMajorana.scaleC 2
            (ObeliskV6.Bridges.AdaptiveMajorana.ofMSt ObeliskPairing.Majorana.Majorana.C4) ∧
        (ObeliskV6.Bridges.MirrorBoundaryCount.classReps.length = 14 ∧
            (List.filter (fun (p : Nat × List Nat) => ObeliskV6.Bridges.MirrorGappedBoundaries.rep p.fst == 3)
                    ObeliskV6.Bridges.MirrorBoundaryCount.reps).length =
                4 ∧
              (List.filter (fun (p : Nat × List Nat) => ObeliskV6.Bridges.MirrorGappedBoundaries.rep p.fst == 3)
                    ObeliskV6.Bridges.MirrorBoundaryCount.classReps).length =
                1) ∧
          ObeliskV6.Bridges.MirrorConeDefect.diagProbe
                (ObeliskV6.Bridges.KleinFluxProbes.F
                  (ObeliskV6.Bridges.DistinctionGroup.toG ObeliskV6.Bridges.DistinctionGroup.Name.neither)) =
              0 ∧
            ObeliskV6.Bridges.MirrorConeDefect.diagProbe
                  (ObeliskV6.Bridges.KleinFluxProbes.F
                    (ObeliskV6.Bridges.DistinctionGroup.toG ObeliskV6.Bridges.DistinctionGroup.Name.is)) =
                1 ∧
              ObeliskV6.Bridges.MirrorConeDefect.diagProbe
                    (ObeliskV6.Bridges.KleinFluxProbes.F
                      (ObeliskV6.Bridges.DistinctionGroup.toG ObeliskV6.Bridges.DistinctionGroup.Name.isNot)) =
                  1 ∧
                ObeliskV6.Bridges.MirrorConeDefect.diagProbe
                    (ObeliskV6.Bridges.KleinFluxProbes.F
                      (ObeliskV6.Bridges.DistinctionGroup.toG ObeliskV6.Bridges.DistinctionGroup.Name.both)) =
                  0
-/
#guard_msgs in
#check ObeliskV6.Bridges.MirrorFluxMajoranaJoin.mirror_flux_majorana_witness
