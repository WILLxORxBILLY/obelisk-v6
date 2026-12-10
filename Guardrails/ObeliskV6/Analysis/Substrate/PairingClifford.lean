import ObeliskV6.Analysis.Substrate.PairingClifford

/-! # Guard entries for `ObeliskV6.Analysis.Substrate.PairingClifford`. See `Guardrails.lean` for the rules. -/

set_option pp.funBinderTypes true
set_option pp.coercions.types true

/-! ## ObeliskV6.Analysis.Substrate.PairingClifford — `ObeliskV6/Analysis/Substrate/PairingClifford.lean` -/

/--
info: 'Obelisk.Substrate.chanSign_sq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.chanSign_sq

/--
info: Obelisk.Substrate.chanSign_sq (u v : ℝ) (h : u ^ 2 + v ^ 2 = 1) :
  Obelisk.Substrate.axisOp u v * Obelisk.Substrate.axisOp u v = 1
-/
#guard_msgs in
#check Obelisk.Substrate.chanSign_sq

/--
info: 'Obelisk.Substrate.chanSign_anticomm' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.chanSign_anticomm

/--
info: Obelisk.Substrate.chanSign_anticomm (u v : ℝ) :
  Obelisk.Substrate.axisOp u v * Obelisk.Substrate.axisOp 1 0 +
      Obelisk.Substrate.axisOp 1 0 * Obelisk.Substrate.axisOp u v =
    (2 * u) • 1
-/
#guard_msgs in
#check Obelisk.Substrate.chanSign_anticomm

/--
info: def Obelisk.Substrate.cliffRep : ℝ → ℝ → ObeliskV6.Forms.HarmonicQuadruple.CliffordC → Matrix (Fin 2) (Fin 2) ℝ :=
fun (u v : ℝ) (p : ObeliskV6.Forms.HarmonicQuadruple.CliffordC) =>
  !![(↑p.e0 : ℝ) + (↑p.e1 : ℝ) * u + (↑p.e2 : ℝ) + (↑p.e3 : ℝ) * u, (↑p.e1 : ℝ) * v - (↑p.e3 : ℝ) * v;
    (↑p.e1 : ℝ) * v + (↑p.e3 : ℝ) * v, (↑p.e0 : ℝ) - (↑p.e1 : ℝ) * u - (↑p.e2 : ℝ) + (↑p.e3 : ℝ) * u]
-/
#guard_msgs in
#print Obelisk.Substrate.cliffRep

/--
info: 'Obelisk.Substrate.cliffRep_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.cliffRep_eq

/--
info: Obelisk.Substrate.cliffRep_eq (u v : ℝ) (p : ObeliskV6.Forms.HarmonicQuadruple.CliffordC) :
  Obelisk.Substrate.cliffRep u v p =
    (↑p.e0 : ℝ) • 1 + (↑p.e1 : ℝ) • Obelisk.Substrate.axisOp u v + (↑p.e2 : ℝ) • Obelisk.Substrate.axisOp 1 0 +
      (↑p.e3 : ℝ) • (Obelisk.Substrate.axisOp u v * Obelisk.Substrate.axisOp 1 0)
-/
#guard_msgs in
#check Obelisk.Substrate.cliffRep_eq

/--
info: 'Obelisk.Substrate.cliffRep_one' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.cliffRep_one

/--
info: Obelisk.Substrate.cliffRep_one (u v : ℝ) : Obelisk.Substrate.cliffRep u v { e0 := 1, e1 := 0, e2 := 0, e3 := 0 } = 1
-/
#guard_msgs in
#check Obelisk.Substrate.cliffRep_one

/--
info: 'Obelisk.Substrate.cliffRep_mul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.cliffRep_mul

/--
info: Obelisk.Substrate.cliffRep_mul (c : ℚ) (u v : ℝ) (hc : (↑c : ℝ) = u) (h : u ^ 2 + v ^ 2 = 1)
  (p q : ObeliskV6.Forms.HarmonicQuadruple.CliffordC) :
  Obelisk.Substrate.cliffRep u v (ObeliskV6.Forms.HarmonicQuadruple.mulC c p q) =
    Obelisk.Substrate.cliffRep u v p * Obelisk.Substrate.cliffRep u v q
-/
#guard_msgs in
#check Obelisk.Substrate.cliffRep_mul

/--
info: 'Obelisk.Substrate.cliffRep_square' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.cliffRep_square

/--
info: Obelisk.Substrate.cliffRep_square (c : ℚ) (u v : ℝ) (hc : (↑c : ℝ) = u) (h : u ^ 2 + v ^ 2 = 1) (a b : ℚ) :
  Obelisk.Substrate.cliffRep u v { e0 := 0, e1 := a, e2 := b, e3 := 0 } *
      Obelisk.Substrate.cliffRep u v { e0 := 0, e1 := a, e2 := b, e3 := 0 } =
    (↑(ObeliskV6.Forms.HarmonicQuadruple.qc c a b) : ℝ) • 1
-/
#guard_msgs in
#check Obelisk.Substrate.cliffRep_square

/--
info: 'Obelisk.Substrate.cliffRep_injective_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.cliffRep_injective_iff

/--
info: Obelisk.Substrate.cliffRep_injective_iff (u v : ℝ) (h : u ^ 2 + v ^ 2 = 1) :
  Function.Injective (Obelisk.Substrate.cliffRep u v) ↔ v ≠ 0
-/
#guard_msgs in
#check Obelisk.Substrate.cliffRep_injective_iff

/--
info: def Obelisk.Substrate.twoChanC : ℝ → ℝ :=
fun (d : ℝ) => 2 / d ^ 2 - 1
-/
#guard_msgs in
#print Obelisk.Substrate.twoChanC

/--
info: 'Obelisk.Substrate.twoChan_second_sign' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.twoChan_second_sign

/--
info: Obelisk.Substrate.twoChan_second_sign (d s : ℝ) (hd : d ≠ 0) (hs : s ^ 2 = d ^ 2 - 1) :
  Obelisk.Substrate.recouplingOf d s * Obelisk.Substrate.axisOp 1 0 * Obelisk.Substrate.recouplingOf d s =
    Obelisk.Substrate.axisOp (Obelisk.Substrate.twoChanC d) (2 * s / d ^ 2)
-/
#guard_msgs in
#check Obelisk.Substrate.twoChan_second_sign

/--
info: 'Obelisk.Substrate.twoChan_cliffRep_mul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.twoChan_cliffRep_mul

/--
info: Obelisk.Substrate.twoChan_cliffRep_mul (c : ℚ) (d s : ℝ) (hd : d ≠ 0) (hs : s ^ 2 = d ^ 2 - 1)
  (hc : (↑c : ℝ) = Obelisk.Substrate.twoChanC d) (p q : ObeliskV6.Forms.HarmonicQuadruple.CliffordC) :
  Obelisk.Substrate.cliffRep (Obelisk.Substrate.twoChanC d) (2 * s / d ^ 2)
      (ObeliskV6.Forms.HarmonicQuadruple.mulC c p q) =
    Obelisk.Substrate.cliffRep (Obelisk.Substrate.twoChanC d) (2 * s / d ^ 2) p *
      Obelisk.Substrate.cliffRep (Obelisk.Substrate.twoChanC d) (2 * s / d ^ 2) q
-/
#guard_msgs in
#check Obelisk.Substrate.twoChan_cliffRep_mul

/--
info: 'Obelisk.Substrate.twoChan_anticomm' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.twoChan_anticomm

/--
info: Obelisk.Substrate.twoChan_anticomm (d s : ℝ) (hd : d ≠ 0) (hs : s ^ 2 = d ^ 2 - 1) :
  Obelisk.Substrate.recouplingOf d s * Obelisk.Substrate.axisOp 1 0 * Obelisk.Substrate.recouplingOf d s *
        Obelisk.Substrate.axisOp 1 0 +
      Obelisk.Substrate.axisOp 1 0 *
        (Obelisk.Substrate.recouplingOf d s * Obelisk.Substrate.axisOp 1 0 * Obelisk.Substrate.recouplingOf d s) =
    (2 * Obelisk.Substrate.twoChanC d) • 1
-/
#guard_msgs in
#check Obelisk.Substrate.twoChan_anticomm

/--
info: 'Obelisk.Substrate.twoChanC_zero_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.twoChanC_zero_iff

/--
info: Obelisk.Substrate.twoChanC_zero_iff (d : ℝ) (hd : d ≠ 0) : Obelisk.Substrate.twoChanC d = 0 ↔ d ^ 2 = 2
-/
#guard_msgs in
#check Obelisk.Substrate.twoChanC_zero_iff

/--
info: 'Obelisk.Substrate.twoChanC_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.twoChanC_eq

/--
info: Obelisk.Substrate.twoChanC_eq (n : ℕ) (hn : 3 ≤ n) :
  Obelisk.Substrate.twoChanC (Obelisk.Substrate.twoChanDim n) * (1 + Real.cos (2 * Real.pi / (↑n : ℝ))) =
    -Real.cos (2 * Real.pi / (↑n : ℝ))
-/
#guard_msgs in
#check Obelisk.Substrate.twoChanC_eq

/--
info: 'Obelisk.Substrate.one_add_cos_pos' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.one_add_cos_pos

/--
info: Obelisk.Substrate.one_add_cos_pos (n : ℕ) (hn : 3 ≤ n) : 0 < 1 + Real.cos (2 * Real.pi / (↑n : ℝ))
-/
#guard_msgs in
#check Obelisk.Substrate.one_add_cos_pos

/--
info: 'Obelisk.Substrate.twoChanC_three' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.twoChanC_three

/--
info: Obelisk.Substrate.twoChanC_three : Obelisk.Substrate.twoChanC (Obelisk.Substrate.twoChanDim 3) = 1
-/
#guard_msgs in
#check Obelisk.Substrate.twoChanC_three

/--
info: 'Obelisk.Substrate.twoChanC_four' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.twoChanC_four

/--
info: Obelisk.Substrate.twoChanC_four : Obelisk.Substrate.twoChanC (Obelisk.Substrate.twoChanDim 4) = 0
-/
#guard_msgs in
#check Obelisk.Substrate.twoChanC_four

/--
info: 'Obelisk.Substrate.twoChanC_six' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.twoChanC_six

/--
info: Obelisk.Substrate.twoChanC_six : Obelisk.Substrate.twoChanC (Obelisk.Substrate.twoChanDim 6) = -1 / 3
-/
#guard_msgs in
#check Obelisk.Substrate.twoChanC_six

/--
info: 'Obelisk.Substrate.twoChanC_lt' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.twoChanC_lt

/--
info: Obelisk.Substrate.twoChanC_lt (n : ℕ) (hn : 3 ≤ n) :
  -1 / 2 < Obelisk.Substrate.twoChanC (Obelisk.Substrate.twoChanDim n) ∧
    Obelisk.Substrate.twoChanC (Obelisk.Substrate.twoChanDim n) ≤ 1
-/
#guard_msgs in
#check Obelisk.Substrate.twoChanC_lt

/--
info: 'Obelisk.Substrate.twoChanC_rational_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.twoChanC_rational_iff

/--
info: Obelisk.Substrate.twoChanC_rational_iff (n : ℕ) (hn : 3 ≤ n) :
  (∃ (q : ℚ), Obelisk.Substrate.twoChanC (Obelisk.Substrate.twoChanDim n) = (↑q : ℝ)) ↔ n = 3 ∨ n = 4 ∨ n = 6
-/
#guard_msgs in
#check Obelisk.Substrate.twoChanC_rational_iff

/--
info: 'Obelisk.Substrate.twoChan_three_degenerate' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.twoChan_three_degenerate

/--
info: Obelisk.Substrate.twoChan_three_degenerate :
  Obelisk.Substrate.recouplingOf 1 0 * Obelisk.Substrate.axisOp 1 0 * Obelisk.Substrate.recouplingOf 1 0 =
    Obelisk.Substrate.axisOp 1 0
-/
#guard_msgs in
#check Obelisk.Substrate.twoChan_three_degenerate

/--
info: def Obelisk.Substrate.formElt : ObeliskV6.Forms.BinaryForm.Form → Obelisk.Substrate.Spin3 :=
fun (Q : ObeliskV6.Forms.BinaryForm.Form) => ((↑Q.t : ℝ), (↑Q.z : ℝ), (↑Q.x : ℝ))
-/
#guard_msgs in
#print Obelisk.Substrate.formElt

/--
info: 'Obelisk.Substrate.pairingOp_formElt' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.pairingOp_formElt

/--
info: Obelisk.Substrate.pairingOp_formElt (Q : ObeliskV6.Forms.BinaryForm.Form) :
  Obelisk.Substrate.pairingOp (Obelisk.Substrate.formElt Q) =
    !![(↑Q.matrix.a : ℝ), (↑Q.matrix.b : ℝ); (↑Q.matrix.c : ℝ), (↑Q.matrix.d : ℝ)]
-/
#guard_msgs in
#check Obelisk.Substrate.pairingOp_formElt

/--
info: 'Obelisk.Substrate.norm_formElt' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.norm_formElt

/--
info: Obelisk.Substrate.norm_formElt (Q : ObeliskV6.Forms.BinaryForm.Form) :
  Obelisk.Substrate.spin3Law.norm (Obelisk.Substrate.formElt Q) = (↑Q.det : ℝ)
-/
#guard_msgs in
#check Obelisk.Substrate.norm_formElt

/--
info: 'Obelisk.Substrate.trace_formElt' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.trace_formElt

/--
info: Obelisk.Substrate.trace_formElt (Q : ObeliskV6.Forms.BinaryForm.Form) :
  (Obelisk.Substrate.spin3Law.trace : Obelisk.Substrate.Spin3 → ℝ) (Obelisk.Substrate.formElt Q) = (↑Q.t : ℝ)
-/
#guard_msgs in
#check Obelisk.Substrate.trace_formElt

/--
info: 'Obelisk.Substrate.portForm_formElt' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.portForm_formElt

/--
info: Obelisk.Substrate.portForm_formElt (Q : ObeliskV6.Forms.BinaryForm.Form) (u v : ℚ) :
  Obelisk.Substrate.Harmonic.portForm (↑Q.t : ℝ) (↑Q.z : ℝ) (↑Q.x : ℝ) (↑u : ℝ) (↑v : ℝ) = (↑(Q.val u v) : ℝ)
-/
#guard_msgs in
#check Obelisk.Substrate.portForm_formElt

/--
info: 'Obelisk.Substrate.repair_formElt' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.repair_formElt

/--
info: Obelisk.Substrate.repair_formElt (Q : ObeliskV6.Forms.BinaryForm.Form) :
  (Obelisk.Substrate.repair : Obelisk.Substrate.Spin3 → Obelisk.Substrate.Spin3) (Obelisk.Substrate.formElt Q) =
    Obelisk.Substrate.formElt { t := Q.t, x := Q.z, z := Q.x }
-/
#guard_msgs in
#check Obelisk.Substrate.repair_formElt

/--
info: 'Obelisk.Substrate.repair_formElt_det' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.repair_formElt_det

/--
info: Obelisk.Substrate.repair_formElt_det (Q : ObeliskV6.Forms.BinaryForm.Form) :
  { t := Q.t, x := Q.z, z := Q.x }.det = Q.det
-/
#guard_msgs in
#check Obelisk.Substrate.repair_formElt_det

/--
info: 'Obelisk.Substrate.pairingOp_pairRotation' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.pairingOp_pairRotation

/--
info: Obelisk.Substrate.pairingOp_pairRotation (u v : ℝ) (h : u ^ 2 + v ^ 2 = 1) (x : Obelisk.Substrate.Spin3) :
  Obelisk.Substrate.pairingOp (Obelisk.Substrate.pairRotation u v x) =
    Obelisk.Substrate.axisOp u v * Obelisk.Substrate.axisOp 1 0 * Obelisk.Substrate.pairingOp x *
      (Obelisk.Substrate.axisOp 1 0 * Obelisk.Substrate.axisOp u v)
-/
#guard_msgs in
#check Obelisk.Substrate.pairingOp_pairRotation

/--
info: 'Obelisk.Substrate.pairingOp_pairRotation_iterate' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.pairingOp_pairRotation_iterate

/--
info: Obelisk.Substrate.pairingOp_pairRotation_iterate (u v : ℝ) (h : u ^ 2 + v ^ 2 = 1) (k : ℕ)
  (x : Obelisk.Substrate.Spin3) :
  Obelisk.Substrate.pairingOp ((Obelisk.Substrate.pairRotation u v)^[k] x) =
    (Obelisk.Substrate.axisOp u v * Obelisk.Substrate.axisOp 1 0) ^ k * Obelisk.Substrate.pairingOp x *
      (Obelisk.Substrate.axisOp 1 0 * Obelisk.Substrate.axisOp u v) ^ k
-/
#guard_msgs in
#check Obelisk.Substrate.pairingOp_pairRotation_iterate

/--
info: 'Obelisk.Substrate.chanSign_prod_ising' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.chanSign_prod_ising

/--
info: Obelisk.Substrate.chanSign_prod_ising : (Obelisk.Substrate.axisOp 0 1 * Obelisk.Substrate.axisOp 1 0) ^ 2 = -1
-/
#guard_msgs in
#check Obelisk.Substrate.chanSign_prod_ising

/--
info: 'Obelisk.Substrate.twoChan_chanSign_prod_pow_ne_one' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.twoChan_chanSign_prod_pow_ne_one

/--
info: Obelisk.Substrate.twoChan_chanSign_prod_pow_ne_one (n : ℕ) (hn : 5 ≤ n) (s : ℝ)
  (hs : s ^ 2 = Obelisk.Substrate.twoChanDim n ^ 2 - 1) (k : ℕ) (hk : 0 < k) :
  (Obelisk.Substrate.axisOp (Obelisk.Substrate.twoChanC (Obelisk.Substrate.twoChanDim n))
          (2 * s / Obelisk.Substrate.twoChanDim n ^ 2) *
        Obelisk.Substrate.axisOp 1 0) ^
      k ≠
    1
-/
#guard_msgs in
#check Obelisk.Substrate.twoChan_chanSign_prod_pow_ne_one
