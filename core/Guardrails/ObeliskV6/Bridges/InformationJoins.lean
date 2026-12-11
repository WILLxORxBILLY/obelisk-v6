import ObeliskV6.Bridges.InformationJoins

/-! # Guard entries for `ObeliskV6.Bridges.InformationJoins`. See `Guardrails.lean` for the rules. -/

set_option pp.funBinderTypes true
set_option pp.coercions.types true

/-! ## ObeliskV6.Bridges.InformationJoins — `core/ObeliskV6/Bridges/InformationJoins.lean` -/

/--
info: def ObeliskV6.Bridges.InformationJoins.twoPointW : Rat → Rat → Rat :=
fun (m u : Rat) => if u = -1 then m else if u = 1 then 1 - m else 0
-/
#guard_msgs in
#print ObeliskV6.Bridges.InformationJoins.twoPointW

/--
info: def ObeliskV6.Bridges.InformationJoins.twoPointLaw : (m : Rat) →
  0 ≤ m → m ≤ 1 → ObeliskV6.Bridges.Information.OneBit.Law :=
fun (m : Rat) (hm0 : 0 ≤ m) (hm1 : m ≤ 1) =>
  { atoms := [-1, 1], w := ObeliskV6.Bridges.InformationJoins.twoPointW m,
    nodup := ObeliskV6.Bridges.InformationJoins.twoPointLaw._proof_1, nonneg := ⋯, support := ⋯,
    nonzero := ObeliskV6.Bridges.InformationJoins.twoPointLaw._proof_5, total := ⋯ }
-/
#guard_msgs in
#print ObeliskV6.Bridges.InformationJoins.twoPointLaw

/--
info: 'ObeliskV6.Bridges.InformationJoins.twoPointLaw_collision' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.InformationJoins.twoPointLaw_collision

/--
info: ObeliskV6.Bridges.InformationJoins.twoPointLaw_collision (m : Rat) (hm0 : 0 ≤ m) (hm1 : m ≤ 1) :
  (ObeliskV6.Bridges.InformationJoins.twoPointLaw m hm0 hm1).Symmetric ∧
    (ObeliskV6.Bridges.InformationJoins.twoPointLaw m hm0 hm1).C = m * m + (1 - m) * (1 - m) ∧
      ((ObeliskV6.Bridges.InformationJoins.twoPointLaw m hm0 hm1).C = 1 / 2 ↔ m = 1 / 2)
-/
#guard_msgs in
#check ObeliskV6.Bridges.InformationJoins.twoPointLaw_collision

/--
info: def ObeliskV6.Bridges.InformationJoins.nappeLagrangian : ObeliskV6.Bridges.QuaternionFourClass.G → List Nat :=
fun (g : ObeliskV6.Bridges.QuaternionFourClass.G) =>
  if
      ObeliskV6.Bridges.BoundaryCharacters.dot3 (false, false, true) (ObeliskV6.Bridges.BoundaryCharacters.ab g) =
        true then
    [0, 3, 12, 15]
  else [0, 1, 2, 3]
-/
#guard_msgs in
#print ObeliskV6.Bridges.InformationJoins.nappeLagrangian

/--
info: 'ObeliskV6.Bridges.InformationJoins.nappe_bit_selects_area_entropy' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.InformationJoins.nappe_bit_selects_area_entropy

/--
info: ObeliskV6.Bridges.InformationJoins.nappe_bit_selects_area_entropy (g : ObeliskV6.Bridges.QuaternionFourClass.G)
  (e e' : Bool) :
  (↑(ObeliskV6.Bridges.Information.AreaLaw.purity16 (ObeliskV6.Bridges.InformationJoins.nappeLagrangian g) e e') :
        Rat) /
      16 =
    if
        ObeliskV6.Bridges.BoundaryCharacters.dot3 (false, false, true) (ObeliskV6.Bridges.BoundaryCharacters.ab g) =
          true then
      1 / 2
    else 1
-/
#guard_msgs in
#check ObeliskV6.Bridges.InformationJoins.nappe_bit_selects_area_entropy

/--
info: def ObeliskV6.Bridges.InformationJoins.bitProbe : Rat → ObeliskV6.Forms.SquareClass.T Rat :=
fun (C : Rat) => { a := 0, b := 1, c := 2 * C - 1 }
-/
#guard_msgs in
#print ObeliskV6.Bridges.InformationJoins.bitProbe

/--
info: 'ObeliskV6.Bridges.InformationJoins.bitProbe_square_class' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.InformationJoins.bitProbe_square_class

/--
info: ObeliskV6.Bridges.InformationJoins.bitProbe_square_class :
  (∀ (C : Rat), (ObeliskV6.Bridges.InformationJoins.bitProbe C).sq = 2 * C - 1) ∧
    (ObeliskV6.Bridges.InformationJoins.bitProbe ObeliskV6.Bridges.Information.OneBit.sharp.C).sq = 0 ∧
      (∀ (m : Rat) (hm0 : 0 ≤ m) (hm1 : m ≤ 1),
          (ObeliskV6.Bridges.InformationJoins.bitProbe
                  (ObeliskV6.Bridges.InformationJoins.twoPointLaw m hm0 hm1).C).sq =
              (2 * m - 1) * (2 * m - 1) ∧
            ∃ (u : Rat),
              ∃ (w : Rat),
                ObeliskV6.Forms.SquareClass.IsPort
                  (ObeliskV6.Bridges.InformationJoins.bitProbe
                    (ObeliskV6.Bridges.InformationJoins.twoPointLaw m hm0 hm1).C)
                  u w) ∧
        ∀ (μ : ObeliskV6.Bridges.Information.OneBit.Law),
          μ.C < 1 / 2 →
            (¬∃ (u : Rat),
                  ∃ (w : Rat),
                    ObeliskV6.Forms.SquareClass.IsPort (ObeliskV6.Bridges.InformationJoins.bitProbe μ.C) u w) ∧
              ObeliskV6.Forms.Diagonal.Escape ObeliskV6.Forms.SquareClass.SameDir
                (ObeliskV6.Forms.SquareClass.act (ObeliskV6.Bridges.InformationJoins.bitProbe μ.C))
-/
#guard_msgs in
#check ObeliskV6.Bridges.InformationJoins.bitProbe_square_class

/--
info: 'ObeliskV6.Bridges.InformationJoins.memory_quarter_collision' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.InformationJoins.memory_quarter_collision

/--
info: ObeliskV6.Bridges.InformationJoins.memory_quarter_collision (Ival : Rat) (h0 : 0 ≤ Ival) (h4 : Ival ≤ 4) :
  ((ObeliskV6.Bridges.InformationJoins.twoPointLaw (Ival / 4) ⋯ ⋯).C = 1 / 2 ↔ Ival = 2) ∧
    ObeliskV6.Bridges.Information.MemoryInvariant.inv ObeliskV6.Bridges.SpinBoundary.tX.matrix
        ObeliskV6.Bridges.SpinBoundary.tZ.matrix =
      2
-/
#guard_msgs in
#check ObeliskV6.Bridges.InformationJoins.memory_quarter_collision

/--
info: 'ObeliskV6.Bridges.InformationJoins.gram_overlap_collision' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.InformationJoins.gram_overlap_collision

/--
info: ObeliskV6.Bridges.InformationJoins.gram_overlap_collision (d m : Rat) (hd : 0 < d) (hm0 : 0 ≤ m) (hm1 : m ≤ 1)
  (hm : m = ObeliskV6.Bridges.PairingGram.overlapSq d) :
  ((ObeliskV6.Bridges.InformationJoins.twoPointLaw m hm0 hm1).C = 1 ↔
      ObeliskV6.Bridges.PairingGram.det
          (ObeliskV6.Bridges.PairingGram.gram d [ObeliskV6.Bridges.PairingGram.p₁, ObeliskV6.Bridges.PairingGram.p₂]) =
        0) ∧
    ((ObeliskV6.Bridges.InformationJoins.twoPointLaw m hm0 hm1).C = 1 / 2 ↔ d ^ 2 = 2)
-/
#guard_msgs in
#check ObeliskV6.Bridges.InformationJoins.gram_overlap_collision

/--
info: 'ObeliskV6.Bridges.InformationJoins.toric_anyon_pair_purity' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.InformationJoins.toric_anyon_pair_purity

/--
info: ObeliskV6.Bridges.InformationJoins.toric_anyon_pair_purity :
  ObeliskV6.Bridges.ToricDatum.toricDatum.qA ObeliskV6.Bridges.LadderBoundaries.gX = 0 ∧
    ObeliskV6.Bridges.ToricDatum.toricDatum.qA ObeliskV6.Bridges.LadderBoundaries.gZ = 0 ∧
      ObeliskV6.Bridges.ToricDatum.toricDatum.qA ObeliskV6.Bridges.LadderBoundaries.gXZ = 1 ∧
        [0, ObeliskV6.Bridges.ToricSquare.pack ObeliskV6.Bridges.LadderBoundaries.gZ ObeliskV6.Cocycles.Z2xZ2.zero,
              ObeliskV6.Bridges.ToricSquare.pack ObeliskV6.Cocycles.Z2xZ2.zero ObeliskV6.Bridges.LadderBoundaries.gZ,
              ObeliskV6.Bridges.ToricSquare.pack ObeliskV6.Bridges.LadderBoundaries.gZ
                ObeliskV6.Bridges.LadderBoundaries.gZ] =
            [0, 1, 2, 3] ∧
          [0, ObeliskV6.Bridges.ToricSquare.pack ObeliskV6.Bridges.LadderBoundaries.gX ObeliskV6.Cocycles.Z2xZ2.zero,
                ObeliskV6.Bridges.ToricSquare.pack ObeliskV6.Cocycles.Z2xZ2.zero ObeliskV6.Bridges.LadderBoundaries.gX,
                ObeliskV6.Bridges.ToricSquare.pack ObeliskV6.Bridges.LadderBoundaries.gX
                  ObeliskV6.Bridges.LadderBoundaries.gX] =
              [0, 4, 8, 12] ∧
            [0,
                  ObeliskV6.Bridges.ToricSquare.pack ObeliskV6.Bridges.LadderBoundaries.gZ
                    ObeliskV6.Bridges.LadderBoundaries.gZ,
                  ObeliskV6.Bridges.ToricSquare.pack ObeliskV6.Bridges.LadderBoundaries.gX
                    ObeliskV6.Bridges.LadderBoundaries.gX,
                  ObeliskV6.Bridges.ToricSquare.pack ObeliskV6.Bridges.LadderBoundaries.gXZ
                    ObeliskV6.Bridges.LadderBoundaries.gXZ] =
                [0, 3, 12, 15] ∧
              ObeliskV6.Bridges.Information.AreaLaw.purity16 [0, 1, 2, 3] false false = 16 ∧
                ObeliskV6.Bridges.Information.AreaLaw.purity16 [0, 4, 8, 12] false false = 16 ∧
                  ObeliskV6.Bridges.Information.AreaLaw.purity16 [0, 3, 12, 15] false false = 8 ∧
                    (ObeliskV6.Bridges.Games.LagrangianSquare.bosonic.all fun (S : List Nat) =>
                        !S.contains
                            (ObeliskV6.Bridges.ToricSquare.pack ObeliskV6.Bridges.LadderBoundaries.gXZ
                              ObeliskV6.Cocycles.Z2xZ2.zero)) =
                      true
-/
#guard_msgs in
#check ObeliskV6.Bridges.InformationJoins.toric_anyon_pair_purity
