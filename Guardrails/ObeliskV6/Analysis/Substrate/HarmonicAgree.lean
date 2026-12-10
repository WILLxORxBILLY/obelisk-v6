import ObeliskV6.Analysis.Substrate.HarmonicAgree

/-! # Guard entries for `ObeliskV6.Analysis.Substrate.HarmonicAgree`. See `Guardrails.lean` for the rules. -/

set_option pp.funBinderTypes true
set_option pp.coercions.types true

/-! ## ObeliskV6.Analysis.Substrate.HarmonicAgree — `ObeliskV6/Analysis/Substrate/HarmonicAgree.lean` -/

/--
info: def ObeliskV6.Analysis.Substrate.HarmonicAgree.realOf : ObeliskV6.Forms.HarmonicQuadruple.M2 ℤ →
  Matrix (Fin 2) (Fin 2) ℝ :=
fun (M : ObeliskV6.Forms.HarmonicQuadruple.M2 ℤ) => !![(↑M.a : ℝ), (↑M.b : ℝ); (↑M.c : ℝ), (↑M.d : ℝ)]
-/
#guard_msgs in
#print ObeliskV6.Analysis.Substrate.HarmonicAgree.realOf

/--
info: 'ObeliskV6.Analysis.Substrate.HarmonicAgree.Z_agree' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Substrate.HarmonicAgree.Z_agree

/--
info: ObeliskV6.Analysis.Substrate.HarmonicAgree.Z_agree :
  Obelisk.Substrate.axisOp 1 0 = ObeliskV6.Analysis.Substrate.HarmonicAgree.realOf ObeliskV6.Forms.HarmonicQuadruple.Z
-/
#guard_msgs in
#check ObeliskV6.Analysis.Substrate.HarmonicAgree.Z_agree

/--
info: 'ObeliskV6.Analysis.Substrate.HarmonicAgree.X_agree' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Substrate.HarmonicAgree.X_agree

/--
info: ObeliskV6.Analysis.Substrate.HarmonicAgree.X_agree :
  Obelisk.Substrate.axisOp 0 1 = ObeliskV6.Analysis.Substrate.HarmonicAgree.realOf ObeliskV6.Forms.HarmonicQuadruple.X
-/
#guard_msgs in
#check ObeliskV6.Analysis.Substrate.HarmonicAgree.X_agree

/--
info: 'ObeliskV6.Analysis.Substrate.HarmonicAgree.portForm_agree' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Substrate.HarmonicAgree.portForm_agree

/--
info: ObeliskV6.Analysis.Substrate.HarmonicAgree.portForm_agree (t x z u v : ℚ) :
  Obelisk.Substrate.Harmonic.portForm (↑t : ℝ) (↑z : ℝ) (↑x : ℝ) (↑u : ℝ) (↑v : ℝ) =
    (↑({ t := t, x := x, z := z }.val u v) : ℝ)
-/
#guard_msgs in
#check ObeliskV6.Analysis.Substrate.HarmonicAgree.portForm_agree

/--
info: 'ObeliskV6.Analysis.Substrate.HarmonicAgree.det_agree' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Substrate.HarmonicAgree.det_agree

/--
info: ObeliskV6.Analysis.Substrate.HarmonicAgree.det_agree (t x z : ℚ) :
  (Obelisk.Substrate.pairingOp ((↑t : ℝ), (↑z : ℝ), (↑x : ℝ))).det = (↑{ t := t, x := x, z := z }.det : ℝ)
-/
#guard_msgs in
#check ObeliskV6.Analysis.Substrate.HarmonicAgree.det_agree

/--
info: 'ObeliskV6.Analysis.Substrate.HarmonicAgree.fixPoly_agree' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Substrate.HarmonicAgree.fixPoly_agree

/--
info: ObeliskV6.Analysis.Substrate.HarmonicAgree.fixPoly_agree (t x z u v : ℚ) :
  (↑((ObeliskV6.Forms.Traceless.ofForm { t := t, x := x, z := z }).fixPoly u v) : ℝ) =
    Obelisk.Substrate.Harmonic.portForm (↑t : ℝ) (↑z : ℝ) (↑x : ℝ) (↑u : ℝ) (↑v : ℝ)
-/
#guard_msgs in
#check ObeliskV6.Analysis.Substrate.HarmonicAgree.fixPoly_agree

/--
info: 'ObeliskV6.Analysis.Substrate.HarmonicAgree.ising_is_binary_angle' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Substrate.HarmonicAgree.ising_is_binary_angle

/--
info: ObeliskV6.Analysis.Substrate.HarmonicAgree.ising_is_binary_angle (d s : ℝ) (hd : d ≠ 0) (hs : s ^ 2 = d ^ 2 - 1) :
  Obelisk.Substrate.axisOp 1 0 *
          (Obelisk.Substrate.recouplingOf d s * Obelisk.Substrate.axisOp 1 0 * Obelisk.Substrate.recouplingOf d s) *
        Obelisk.Substrate.axisOp 1 0 =
      -(Obelisk.Substrate.recouplingOf d s * Obelisk.Substrate.axisOp 1 0 * Obelisk.Substrate.recouplingOf d s) ↔
    1 / d ^ 2 = (↑(1 / (↑(ObeliskV6.Fusion.ty2.outcomes 2 2) : ℚ)) : ℝ)
-/
#guard_msgs in
#check ObeliskV6.Analysis.Substrate.HarmonicAgree.ising_is_binary_angle
