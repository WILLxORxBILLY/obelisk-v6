import ObeliskV6.Bridges.CharacterWordMap

/-! # Guard entries for `ObeliskV6.Bridges.CharacterWordMap`. See `Guardrails.lean` for the rules. -/

set_option pp.funBinderTypes true
set_option pp.coercions.types true

/-! ## ObeliskV6.Bridges.CharacterWordMap — `core/ObeliskV6/Bridges/CharacterWordMap.lean` -/

/--
info: def ObeliskV6.Bridges.CharacterWordMap.charWord : ObeliskV6.Bridges.QuaternionFourClass.G →
  ObeliskV6.Forms.Traceless.Traceless :=
fun (g : ObeliskV6.Bridges.QuaternionFourClass.G) =>
  ObeliskV6.Bridges.ToricGenerators.anyonWord
    ((ObeliskV6.Bridges.BoundaryCharacters.ab g).snd.fst, (ObeliskV6.Bridges.BoundaryCharacters.ab g).fst)
-/
#guard_msgs in
#print ObeliskV6.Bridges.CharacterWordMap.charWord

/--
info: def ObeliskV6.Bridges.CharacterWordMap.diagSquare : ObeliskV6.Bridges.QuaternionFourClass.G → Nat :=
fun (g : ObeliskV6.Bridges.QuaternionFourClass.G) =>
  ObeliskV6.Bridges.ToricSquare.pack
    ((ObeliskV6.Bridges.BoundaryCharacters.ab g).snd.fst, (ObeliskV6.Bridges.BoundaryCharacters.ab g).fst)
    ((ObeliskV6.Bridges.BoundaryCharacters.ab g).snd.fst, (ObeliskV6.Bridges.BoundaryCharacters.ab g).fst)
-/
#guard_msgs in
#print ObeliskV6.Bridges.CharacterWordMap.diagSquare

/--
info: 'ObeliskV6.Bridges.CharacterWordMap.char_decides_ports' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.CharacterWordMap.char_decides_ports

/--
info: ObeliskV6.Bridges.CharacterWordMap.char_decides_ports (g : ObeliskV6.Bridges.QuaternionFourClass.G) :
  ((ObeliskV6.Bridges.PortSquareClass.tracelessPart (ObeliskV6.Bridges.CharacterWordMap.charWord g).matrix).sq = 1 ↔
      ObeliskV6.Bridges.BoundaryCharacters.dot3 (true, true, false) (ObeliskV6.Bridges.BoundaryCharacters.ab g) =
        true) ∧
    ((ObeliskV6.Bridges.PortSquareClass.tracelessPart (ObeliskV6.Bridges.CharacterWordMap.charWord g).matrix).sq = -1 ↔
        (ObeliskV6.Bridges.BoundaryCharacters.ab g).fst = true ∧
          (ObeliskV6.Bridges.BoundaryCharacters.ab g).snd.fst = true) ∧
      ((ObeliskV6.Bridges.PortSquareClass.tracelessPart (ObeliskV6.Bridges.CharacterWordMap.charWord g).matrix).sq = 0 ↔
          (ObeliskV6.Bridges.BoundaryCharacters.ab g).fst = false ∧
            (ObeliskV6.Bridges.BoundaryCharacters.ab g).snd.fst = false) ∧
        ((∃ (u : Rat),
            ∃ (w : Rat),
              ObeliskV6.Forms.SquareClass.IsPort
                (ObeliskV6.Bridges.PortSquareClass.tracelessPart (ObeliskV6.Bridges.CharacterWordMap.charWord g).matrix)
                u w) ↔
          ¬((ObeliskV6.Bridges.BoundaryCharacters.ab g).fst = true ∧
              (ObeliskV6.Bridges.BoundaryCharacters.ab g).snd.fst = true))
-/
#guard_msgs in
#check ObeliskV6.Bridges.CharacterWordMap.char_decides_ports

/--
info: 'ObeliskV6.Bridges.CharacterWordMap.holonomy_trace_from_ab' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.CharacterWordMap.holonomy_trace_from_ab

/--
info: ObeliskV6.Bridges.CharacterWordMap.holonomy_trace_from_ab (g h : ObeliskV6.Bridges.QuaternionFourClass.G)
  (hg :
    ObeliskV6.Bridges.BoundaryCharacters.dot3 (true, true, false) (ObeliskV6.Bridges.BoundaryCharacters.ab g) = true)
  (hh :
    ObeliskV6.Bridges.BoundaryCharacters.dot3 (true, true, false) (ObeliskV6.Bridges.BoundaryCharacters.ab h) = true) :
  (ObeliskV6.Bridges.SelfDualHolonomy.mat
            (ObeliskV6.Bridges.SelfDualHolonomy.app
              (ObeliskV6.Bridges.MemoryHolonomy.embed
                ((ObeliskV6.Bridges.CharacterWordMap.charWord g).matrix.mul
                  (ObeliskV6.Bridges.CharacterWordMap.charWord h).matrix)))).a.re +
      (ObeliskV6.Bridges.SelfDualHolonomy.mat
            (ObeliskV6.Bridges.SelfDualHolonomy.app
              (ObeliskV6.Bridges.MemoryHolonomy.embed
                ((ObeliskV6.Bridges.CharacterWordMap.charWord g).matrix.mul
                  (ObeliskV6.Bridges.CharacterWordMap.charWord h).matrix)))).d.re =
    if ((ObeliskV6.Bridges.BoundaryCharacters.ab g).fst == (ObeliskV6.Bridges.BoundaryCharacters.ab h).fst) = true then
      2
    else 0
-/
#guard_msgs in
#check ObeliskV6.Bridges.CharacterWordMap.holonomy_trace_from_ab

/--
info: 'ObeliskV6.Bridges.CharacterWordMap.char_memory_and_gram' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.CharacterWordMap.char_memory_and_gram

/--
info: ObeliskV6.Bridges.CharacterWordMap.char_memory_and_gram (g h : ObeliskV6.Bridges.QuaternionFourClass.G) (d : Rat)
  (hd : 0 < d)
  (hg :
    ObeliskV6.Bridges.BoundaryCharacters.dot3 (true, true, false) (ObeliskV6.Bridges.BoundaryCharacters.ab g) = true)
  (hh :
    ObeliskV6.Bridges.BoundaryCharacters.dot3 (true, true, false) (ObeliskV6.Bridges.BoundaryCharacters.ab h) = true)
  (hne : (ObeliskV6.Bridges.BoundaryCharacters.ab g).fst ≠ (ObeliskV6.Bridges.BoundaryCharacters.ab h).fst) :
  ObeliskV6.Bridges.Information.MemoryInvariant.inv (ObeliskV6.Bridges.CharacterWordMap.charWord g).matrix
        (ObeliskV6.Bridges.CharacterWordMap.charWord h).matrix =
      2 ∧
    (ObeliskV6.Bridges.PairingGram.det
          (ObeliskV6.Bridges.PairingGram.gram d (ObeliskV6.Bridges.PairingGram.ncPairings 6)) =
        0 ↔
      4 / d ^ 2 = 4 ∨
        4 / d ^ 2 =
          ObeliskV6.Bridges.Information.MemoryInvariant.inv (ObeliskV6.Bridges.CharacterWordMap.charWord g).matrix
            (ObeliskV6.Bridges.CharacterWordMap.charWord h).matrix)
-/
#guard_msgs in
#check ObeliskV6.Bridges.CharacterWordMap.char_memory_and_gram

/--
info: 'ObeliskV6.Bridges.CharacterWordMap.diagSquare_hom_to_bell' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.CharacterWordMap.diagSquare_hom_to_bell

/--
info: ObeliskV6.Bridges.CharacterWordMap.diagSquare_hom_to_bell :
  (∀ (g h : ObeliskV6.Bridges.QuaternionFourClass.G),
      ObeliskV6.Bridges.CharacterWordMap.diagSquare (ObeliskV6.Bridges.QuaternionFourClass.gmul g h) =
        ObeliskV6.Bridges.CharacterWordMap.diagSquare g ^^^ ObeliskV6.Bridges.CharacterWordMap.diagSquare h) ∧
    List.map ObeliskV6.Bridges.CharacterWordMap.diagSquare [0, 2, 1, ObeliskV6.Bridges.QuaternionFourClass.gmul 1 2] =
        [0, 3, 12, 15] ∧
      ObeliskV6.Bridges.Games.LagrangianSquare.bosonic.contains [0, 3, 12, 15] = true ∧
        (List.filter
              (fun (g : ObeliskV6.Bridges.QuaternionFourClass.G) =>
                ObeliskV6.Bridges.CharacterWordMap.diagSquare g == 0)
              (List.finRange 16)).length =
          4
-/
#guard_msgs in
#check ObeliskV6.Bridges.CharacterWordMap.diagSquare_hom_to_bell

/--
info: 'ObeliskV6.Bridges.CharacterWordMap.square_lines_memory' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.CharacterWordMap.square_lines_memory

/--
info: ObeliskV6.Bridges.CharacterWordMap.square_lines_memory :
  ObeliskV6.Bridges.Games.LagrangianSquare.bosonic.contains [0, 1, 2, 3] = true ∧
    ObeliskV6.Bridges.Games.LagrangianSquare.bosonic.contains [0, 4, 8, 12] = true ∧
      [0, 4, 8, 12].contains ObeliskV6.Bridges.ToricGenerators.genX1 = true ∧
        [0, 1, 2, 3].contains ObeliskV6.Bridges.ToricGenerators.genZ1 = true ∧
          ObeliskV6.Bridges.Information.MemoryInvariant.inv
                (ObeliskV6.Bridges.ToricGenerators.anyonWord
                    (ObeliskV6.Bridges.ToricSquare.k1 ObeliskV6.Bridges.ToricGenerators.genX1)).matrix
                (ObeliskV6.Bridges.ToricGenerators.anyonWord
                    (ObeliskV6.Bridges.ToricSquare.k1 ObeliskV6.Bridges.ToricGenerators.genX1)).matrix =
              0 ∧
            ObeliskV6.Bridges.Information.MemoryInvariant.inv
                (ObeliskV6.Bridges.ToricGenerators.anyonWord
                    (ObeliskV6.Bridges.ToricSquare.k1 ObeliskV6.Bridges.ToricGenerators.genX1)).matrix
                (ObeliskV6.Bridges.ToricGenerators.anyonWord
                    (ObeliskV6.Bridges.ToricSquare.k1 ObeliskV6.Bridges.ToricGenerators.genZ1)).matrix =
              2
-/
#guard_msgs in
#check ObeliskV6.Bridges.CharacterWordMap.square_lines_memory

/--
info: 'ObeliskV6.Bridges.CharacterWordMap.square_lagrangians_match_pairings' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.CharacterWordMap.square_lagrangians_match_pairings

/--
info: ObeliskV6.Bridges.CharacterWordMap.square_lagrangians_match_pairings :
  ObeliskV6.Bridges.PairingGram.ncPairings 4 = [ObeliskV6.Bridges.PairingGram.p₁, ObeliskV6.Bridges.PairingGram.p₂] ∧
    ObeliskV6.Bridges.Information.FoldedWall.graphOf ObeliskV6.Bridges.Information.FoldedWall.idK = [0, 3, 12, 15] ∧
      ObeliskV6.Bridges.Games.LagrangianSquare.bosonic.contains
            (ObeliskV6.Bridges.Information.FoldedWall.graphOf ObeliskV6.Bridges.Information.FoldedWall.idK) =
          true ∧
        ObeliskV6.Bridges.PairingGram.loops ObeliskV6.Bridges.PairingGram.p₁ ObeliskV6.Bridges.PairingGram.p₁ =
            (ObeliskV6.Bridges.Information.AreaLaw.onFirst [0, 1, 2, 3]).length ∧
          ObeliskV6.Bridges.PairingGram.loops ObeliskV6.Bridges.PairingGram.p₂ ObeliskV6.Bridges.PairingGram.p₂ =
              (ObeliskV6.Bridges.Information.AreaLaw.onFirst [0, 4, 8, 12]).length ∧
            ObeliskV6.Bridges.PairingGram.loops ObeliskV6.Bridges.PairingGram.p₁ ObeliskV6.Bridges.PairingGram.p₂ =
                (ObeliskV6.Bridges.Information.AreaLaw.onFirst
                    (ObeliskV6.Bridges.Information.FoldedWall.graphOf
                      ObeliskV6.Bridges.Information.FoldedWall.idK)).length ∧
              (ObeliskV6.Bridges.Information.AreaLaw.onSecond
                    (ObeliskV6.Bridges.Information.FoldedWall.graphOf
                      ObeliskV6.Bridges.Information.FoldedWall.idK)).length =
                1
-/
#guard_msgs in
#check ObeliskV6.Bridges.CharacterWordMap.square_lagrangians_match_pairings
