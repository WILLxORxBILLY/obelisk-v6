import ObeliskV6.Bridges.ToricGenerators

/-! # Guard entries for `ObeliskV6.Bridges.ToricGenerators`. See `Guardrails.lean` for the rules. -/

set_option pp.funBinderTypes true
set_option pp.coercions.types true

/-! ## ObeliskV6.Bridges.ToricGenerators — `core/ObeliskV6/Bridges/ToricGenerators.lean` -/

/--
info: def ObeliskV6.Bridges.ToricGenerators.anyonWord : ObeliskV6.Cocycles.Z2xZ2.G → ObeliskV6.Forms.Traceless.Traceless :=
fun (x : ObeliskV6.Cocycles.Z2xZ2.G) =>
  match x with
  | (false, false) => { a := 0, b := 0, c := 0 }
  | (false, true) => ObeliskV6.Bridges.SpinBoundary.tX
  | (true, false) => ObeliskV6.Bridges.SpinBoundary.tZ
  | (true, true) => ObeliskV6.Bridges.SpinBoundary.tXZ
-/
#guard_msgs in
#print ObeliskV6.Bridges.ToricGenerators.anyonWord

/--
info: 'ObeliskV6.Bridges.ToricGenerators.anyonWord_values' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.ToricGenerators.anyonWord_values

/--
info: ObeliskV6.Bridges.ToricGenerators.anyonWord_values :
  ObeliskV6.Bridges.ToricGenerators.anyonWord ObeliskV6.Cocycles.Z2xZ2.zero = { a := 0, b := 0, c := 0 } ∧
    ObeliskV6.Bridges.ToricGenerators.anyonWord ObeliskV6.Bridges.LadderBoundaries.gX =
        ObeliskV6.Bridges.SpinBoundary.tX ∧
      ObeliskV6.Bridges.ToricGenerators.anyonWord ObeliskV6.Bridges.LadderBoundaries.gZ =
          ObeliskV6.Bridges.SpinBoundary.tZ ∧
        ObeliskV6.Bridges.ToricGenerators.anyonWord ObeliskV6.Bridges.LadderBoundaries.gXZ =
          ObeliskV6.Bridges.SpinBoundary.tXZ
-/
#guard_msgs in
#check ObeliskV6.Bridges.ToricGenerators.anyonWord_values

/--
info: 'ObeliskV6.Bridges.ToricGenerators.toric_form_from_sq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.ToricGenerators.toric_form_from_sq

/--
info: ObeliskV6.Bridges.ToricGenerators.toric_form_from_sq (a : ObeliskV6.Cocycles.Z2xZ2.G)
  (ha : a ≠ ObeliskV6.Cocycles.Z2xZ2.zero) :
  (ObeliskV6.Bridges.ToricGenerators.anyonWord a).sq = 1 - 2 * (↑(ObeliskV6.Bridges.ToricDatum.toricDatum.qA a) : Rat)
-/
#guard_msgs in
#check ObeliskV6.Bridges.ToricGenerators.toric_form_from_sq

/--
info: 'ObeliskV6.Bridges.ToricGenerators.boson_iff_exterior' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.ToricGenerators.boson_iff_exterior

/--
info: ObeliskV6.Bridges.ToricGenerators.boson_iff_exterior (a : ObeliskV6.Cocycles.Z2xZ2.G)
  (ha : a ≠ ObeliskV6.Cocycles.Z2xZ2.zero) :
  (ObeliskV6.Bridges.ToricDatum.toricDatum.qA a = 0 ↔ (ObeliskV6.Bridges.ToricGenerators.anyonWord a).sq = 1) ∧
    (ObeliskV6.Bridges.ToricDatum.toricDatum.qA a = 1 ↔ (ObeliskV6.Bridges.ToricGenerators.anyonWord a).sq = -1)
-/
#guard_msgs in
#check ObeliskV6.Bridges.ToricGenerators.boson_iff_exterior

/--
info: 'ObeliskV6.Bridges.ToricGenerators.polar_iff_anticomm' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.ToricGenerators.polar_iff_anticomm

/--
info: ObeliskV6.Bridges.ToricGenerators.polar_iff_anticomm :
  ObeliskV6.Bridges.ToricSquare.polar ObeliskV6.Bridges.LadderBoundaries.gX ObeliskV6.Bridges.LadderBoundaries.gZ =
      true ∧
    ObeliskV6.Bridges.SpinBoundary.tX.matrix.mul ObeliskV6.Bridges.SpinBoundary.tZ.matrix =
      (ObeliskV6.Bridges.SpinBoundary.tZ.matrix.mul ObeliskV6.Bridges.SpinBoundary.tX.matrix).neg
-/
#guard_msgs in
#check ObeliskV6.Bridges.ToricGenerators.polar_iff_anticomm

/--
info: def ObeliskV6.Bridges.ToricGenerators.genX1 : Nat :=
ObeliskV6.Bridges.ToricSquare.pack ObeliskV6.Bridges.LadderBoundaries.gX ObeliskV6.Cocycles.Z2xZ2.zero
-/
#guard_msgs in
#print ObeliskV6.Bridges.ToricGenerators.genX1

/--
info: def ObeliskV6.Bridges.ToricGenerators.genZ1 : Nat :=
ObeliskV6.Bridges.ToricSquare.pack ObeliskV6.Bridges.LadderBoundaries.gZ ObeliskV6.Cocycles.Z2xZ2.zero
-/
#guard_msgs in
#print ObeliskV6.Bridges.ToricGenerators.genZ1

/--
info: def ObeliskV6.Bridges.ToricGenerators.genX2 : Nat :=
ObeliskV6.Bridges.ToricSquare.pack ObeliskV6.Cocycles.Z2xZ2.zero ObeliskV6.Bridges.LadderBoundaries.gX
-/
#guard_msgs in
#print ObeliskV6.Bridges.ToricGenerators.genX2

/--
info: def ObeliskV6.Bridges.ToricGenerators.genZ2 : Nat :=
ObeliskV6.Bridges.ToricSquare.pack ObeliskV6.Cocycles.Z2xZ2.zero ObeliskV6.Bridges.LadderBoundaries.gZ
-/
#guard_msgs in
#print ObeliskV6.Bridges.ToricGenerators.genZ2

/--
info: 'ObeliskV6.Bridges.ToricGenerators.two_cell_generators' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.ToricGenerators.two_cell_generators

/--
info: ObeliskV6.Bridges.ToricGenerators.two_cell_generators :
  ObeliskV6.Bridges.ToricGenerators.anyonWord
        (ObeliskV6.Bridges.ToricSquare.k1 ObeliskV6.Bridges.ToricGenerators.genX1) =
      ObeliskV6.Bridges.SpinBoundary.tX ∧
    ObeliskV6.Bridges.ToricGenerators.anyonWord
          (ObeliskV6.Bridges.ToricSquare.k2 ObeliskV6.Bridges.ToricGenerators.genX1) =
        { a := 0, b := 0, c := 0 } ∧
      ObeliskV6.Bridges.ToricGenerators.anyonWord
            (ObeliskV6.Bridges.ToricSquare.k1 ObeliskV6.Bridges.ToricGenerators.genZ1) =
          ObeliskV6.Bridges.SpinBoundary.tZ ∧
        ObeliskV6.Bridges.ToricGenerators.anyonWord
              (ObeliskV6.Bridges.ToricSquare.k2 ObeliskV6.Bridges.ToricGenerators.genZ1) =
            { a := 0, b := 0, c := 0 } ∧
          ObeliskV6.Bridges.ToricGenerators.anyonWord
                (ObeliskV6.Bridges.ToricSquare.k1 ObeliskV6.Bridges.ToricGenerators.genX2) =
              { a := 0, b := 0, c := 0 } ∧
            ObeliskV6.Bridges.ToricGenerators.anyonWord
                  (ObeliskV6.Bridges.ToricSquare.k2 ObeliskV6.Bridges.ToricGenerators.genX2) =
                ObeliskV6.Bridges.SpinBoundary.tX ∧
              ObeliskV6.Bridges.ToricGenerators.anyonWord
                    (ObeliskV6.Bridges.ToricSquare.k1 ObeliskV6.Bridges.ToricGenerators.genZ2) =
                  { a := 0, b := 0, c := 0 } ∧
                ObeliskV6.Bridges.ToricGenerators.anyonWord
                      (ObeliskV6.Bridges.ToricSquare.k2 ObeliskV6.Bridges.ToricGenerators.genZ2) =
                    ObeliskV6.Bridges.SpinBoundary.tZ ∧
                  ObeliskV6.Bridges.Games.SquareCocycle.beta ObeliskV6.Bridges.ToricGenerators.genX1
                        ObeliskV6.Bridges.ToricGenerators.genX1 =
                      false ∧
                    ObeliskV6.Bridges.Games.SquareCocycle.beta ObeliskV6.Bridges.ToricGenerators.genZ1
                          ObeliskV6.Bridges.ToricGenerators.genZ1 =
                        false ∧
                      ObeliskV6.Bridges.Games.SquareCocycle.beta ObeliskV6.Bridges.ToricGenerators.genX2
                            ObeliskV6.Bridges.ToricGenerators.genX2 =
                          false ∧
                        ObeliskV6.Bridges.Games.SquareCocycle.beta ObeliskV6.Bridges.ToricGenerators.genZ2
                              ObeliskV6.Bridges.ToricGenerators.genZ2 =
                            false ∧
                          ∀ (v : Fin 16),
                            ((((if (ObeliskV6.Bridges.ToricSquare.k1 (↑v : Nat)).snd = true then
                                      ObeliskV6.Bridges.ToricGenerators.genX1
                                    else 0) ^^^
                                    if (ObeliskV6.Bridges.ToricSquare.k1 (↑v : Nat)).fst = true then
                                      ObeliskV6.Bridges.ToricGenerators.genZ1
                                    else 0) ^^^
                                  if (ObeliskV6.Bridges.ToricSquare.k2 (↑v : Nat)).snd = true then
                                    ObeliskV6.Bridges.ToricGenerators.genX2
                                  else 0) ^^^
                                if (ObeliskV6.Bridges.ToricSquare.k2 (↑v : Nat)).fst = true then
                                  ObeliskV6.Bridges.ToricGenerators.genZ2
                                else 0) =
                              (↑v : Nat)
-/
#guard_msgs in
#check ObeliskV6.Bridges.ToricGenerators.two_cell_generators
