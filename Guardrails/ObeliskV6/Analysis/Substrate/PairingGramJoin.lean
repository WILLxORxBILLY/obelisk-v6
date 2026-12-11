import ObeliskV6.Analysis.Substrate.PairingGramJoin

/-! # Guard entries for `ObeliskV6.Analysis.Substrate.PairingGramJoin`. See `Guardrails.lean` for the rules. -/

set_option pp.funBinderTypes true
set_option pp.coercions.types true

/-! ## ObeliskV6.Analysis.Substrate.PairingGramJoin — `ObeliskV6/Analysis/Substrate/PairingGramJoin.lean` -/

/--
info: def Obelisk.Substrate.gramCReal : ℝ → ℝ :=
fun (d : ℝ) =>
  2 *
      ((d ^ ObeliskV6.Bridges.PairingGram.loops ObeliskV6.Bridges.PairingGram.p₁ ObeliskV6.Bridges.PairingGram.p₂) ^ 2 /
        (d ^ ObeliskV6.Bridges.PairingGram.loops ObeliskV6.Bridges.PairingGram.p₁ ObeliskV6.Bridges.PairingGram.p₁ *
          d ^ ObeliskV6.Bridges.PairingGram.loops ObeliskV6.Bridges.PairingGram.p₂ ObeliskV6.Bridges.PairingGram.p₂)) -
    1
-/
#guard_msgs in
#print Obelisk.Substrate.gramCReal

/--
info: 'Obelisk.Substrate.gramCReal_eq_twoChanC' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.gramCReal_eq_twoChanC

/--
info: Obelisk.Substrate.gramCReal_eq_twoChanC (d : ℝ) (hd : d ≠ 0) :
  Obelisk.Substrate.gramCReal d = Obelisk.Substrate.twoChanC d
-/
#guard_msgs in
#check Obelisk.Substrate.gramCReal_eq_twoChanC

/--
info: 'Obelisk.Substrate.gramC_cast' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.gramC_cast

/--
info: Obelisk.Substrate.gramC_cast (d : ℚ) (hd : d ≠ 0) :
  (↑(ObeliskV6.Bridges.PairingGram.gramC d) : ℝ) = Obelisk.Substrate.twoChanC (↑d : ℝ)
-/
#guard_msgs in
#check Obelisk.Substrate.gramC_cast

/--
info: 'Obelisk.Substrate.twoChan_anticomm_loops' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.twoChan_anticomm_loops

/--
info: Obelisk.Substrate.twoChan_anticomm_loops (d s : ℝ) (hd : d ≠ 0) (hs : s ^ 2 = d ^ 2 - 1) :
  Obelisk.Substrate.recouplingOf d s * Obelisk.Substrate.axisOp 1 0 * Obelisk.Substrate.recouplingOf d s *
        Obelisk.Substrate.axisOp 1 0 +
      Obelisk.Substrate.axisOp 1 0 *
        (Obelisk.Substrate.recouplingOf d s * Obelisk.Substrate.axisOp 1 0 * Obelisk.Substrate.recouplingOf d s) =
    (2 * Obelisk.Substrate.gramCReal d) • 1
-/
#guard_msgs in
#check Obelisk.Substrate.twoChan_anticomm_loops

/--
info: 'Obelisk.Substrate.gramCReal_four' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.gramCReal_four

/--
info: Obelisk.Substrate.gramCReal_four (d : ℝ) (hd : d ^ 2 = 2) : Obelisk.Substrate.gramCReal d = 0
-/
#guard_msgs in
#check Obelisk.Substrate.gramCReal_four
