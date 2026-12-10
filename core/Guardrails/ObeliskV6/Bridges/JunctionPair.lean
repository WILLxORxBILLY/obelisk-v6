import ObeliskV6.Bridges.JunctionPair

/-! # Guard entries for `ObeliskV6.Bridges.JunctionPair`. See `Guardrails.lean` for the rules. -/

set_option pp.funBinderTypes true
set_option pp.coercions.types true

/-! ## ObeliskV6.Bridges.JunctionPair — `ObeliskV6/Bridges/JunctionPair.lean` -/

/--
info: 'ObeliskV6.Bridges.JunctionPair.junction_phase' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.JunctionPair.junction_phase

/--
info: ObeliskV6.Bridges.JunctionPair.junction_phase :
  ObeliskV6.Forms.CodePair.beta [0, 0, 1, 1] [0, 2, 0, 2] / 2 = 1 ∧
    ObeliskV6.Forms.HarmonicQuadruple.X.mul ObeliskV6.Forms.HarmonicQuadruple.Z =
        (ObeliskV6.Forms.HarmonicQuadruple.Z.mul ObeliskV6.Forms.HarmonicQuadruple.X).neg ∧
      (ObeliskV6.Bridges.SignedWords.omega (true, false) (false, true) -
            ObeliskV6.Bridges.SignedWords.omega (false, true) (true, false)) %
          2 =
        1
-/
#guard_msgs in
#check ObeliskV6.Bridges.JunctionPair.junction_phase

/--
info: 'ObeliskV6.Bridges.JunctionPair.junction_ports' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.JunctionPair.junction_ports

/--
info: ObeliskV6.Bridges.JunctionPair.junction_ports :
  ObeliskV6.Forms.CodePair.enriques.contains [0, 0, 1, 1] = true ∧
    ObeliskV6.Forms.CodePair.gtvw.contains [0, 2, 0, 2] = true ∧
      ObeliskV6.Forms.PortCrossRatio.Xt.matrix =
          ObeliskV6.Forms.HarmonicQuadruple.toRat ObeliskV6.Forms.HarmonicQuadruple.X ∧
        ObeliskV6.Forms.PortCrossRatio.Zt.matrix =
            ObeliskV6.Forms.HarmonicQuadruple.toRat ObeliskV6.Forms.HarmonicQuadruple.Z ∧
          (∀ (u w : Rat),
              ObeliskV6.Forms.PortCrossRatio.Xt.fixPoly u w = 0 ↔
                ObeliskV6.Forms.HarmonicQuadruple.bracket ObeliskV6.Forms.HarmonicQuadruple.one (u, w) = 0 ∨
                  ObeliskV6.Forms.HarmonicQuadruple.bracket (ObeliskV6.Forms.HarmonicQuadruple.pt (-1)) (u, w) = 0) ∧
            (∀ (u w : Rat),
                ObeliskV6.Forms.PortCrossRatio.Zt.fixPoly u w = 0 ↔
                  ObeliskV6.Forms.HarmonicQuadruple.bracket ObeliskV6.Forms.HarmonicQuadruple.zero (u, w) = 0 ∨
                    ObeliskV6.Forms.HarmonicQuadruple.bracket ObeliskV6.Forms.HarmonicQuadruple.infty (u, w) = 0) ∧
              ObeliskV6.Forms.PortCrossRatio.crossRatio ObeliskV6.Forms.HarmonicQuadruple.zero
                    ObeliskV6.Forms.HarmonicQuadruple.infty ObeliskV6.Forms.HarmonicQuadruple.one
                    (ObeliskV6.Forms.HarmonicQuadruple.pt (-1)) =
                  -1 ∧
                (ObeliskV6.Forms.PortCrossRatio.Xt.comm ObeliskV6.Forms.PortCrossRatio.Zt).sq < 0
-/
#guard_msgs in
#check ObeliskV6.Bridges.JunctionPair.junction_ports
