import ObeliskV6.Bridges.ExcitationJoin

/-! # Guard entries for `ObeliskV6.Bridges.ExcitationJoin`. See `Guardrails.lean` for the rules. -/

set_option pp.funBinderTypes true
set_option pp.coercions.types true

/-! ## ObeliskV6.Bridges.ExcitationJoin — `ObeliskV6/Bridges/ExcitationJoin.lean` -/

/--
info: def ObeliskV6.Bridges.ExcitationJoin.pr : Obelisk.ExteriorField.Port Rat → Rat × Rat :=
fun (p : Obelisk.ExteriorField.Port Rat) => (p.u, p.v)
-/
#guard_msgs in
#print ObeliskV6.Bridges.ExcitationJoin.pr

/--
info: def ObeliskV6.Bridges.ExcitationJoin.elt : Obelisk.ExteriorField.Excitation Rat → ObeliskV6.Forms.Traceless.Traceless :=
fun (E : Obelisk.ExteriorField.Excitation Rat) =>
  ObeliskV6.Forms.PortCrossRatio.portElt (ObeliskV6.Bridges.ExcitationJoin.pr E.p)
    (ObeliskV6.Bridges.ExcitationJoin.pr E.q)
-/
#guard_msgs in
#print ObeliskV6.Bridges.ExcitationJoin.elt

/--
info: 'ObeliskV6.Bridges.ExcitationJoin.bracket_agree' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.ExcitationJoin.bracket_agree

/--
info: ObeliskV6.Bridges.ExcitationJoin.bracket_agree (p q : Obelisk.ExteriorField.Port Rat) :
  Obelisk.ExteriorField.bracket p q =
    ObeliskV6.Forms.HarmonicQuadruple.bracket (ObeliskV6.Bridges.ExcitationJoin.pr p)
      (ObeliskV6.Bridges.ExcitationJoin.pr q)
-/
#guard_msgs in
#check ObeliskV6.Bridges.ExcitationJoin.bracket_agree

/--
info: 'ObeliskV6.Bridges.ExcitationJoin.form_agree' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.ExcitationJoin.form_agree

/--
info: ObeliskV6.Bridges.ExcitationJoin.form_agree (E : Obelisk.ExteriorField.Excitation Rat)
  (w : Obelisk.ExteriorField.Port Rat) :
  Obelisk.ExteriorField.form E w = (ObeliskV6.Bridges.ExcitationJoin.elt E).fixPoly w.u w.v
-/
#guard_msgs in
#check ObeliskV6.Bridges.ExcitationJoin.form_agree

/--
info: 'ObeliskV6.Bridges.ExcitationJoin.norm_agree' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.ExcitationJoin.norm_agree

/--
info: ObeliskV6.Bridges.ExcitationJoin.norm_agree (E : Obelisk.ExteriorField.Excitation Rat) :
  Obelisk.ExteriorField.norm E = -4 * (ObeliskV6.Bridges.ExcitationJoin.elt E).sq
-/
#guard_msgs in
#check ObeliskV6.Bridges.ExcitationJoin.norm_agree

/--
info: 'ObeliskV6.Bridges.ExcitationJoin.cross_agree' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.ExcitationJoin.cross_agree

/--
info: ObeliskV6.Bridges.ExcitationJoin.cross_agree (E F : Obelisk.ExteriorField.Excitation Rat)
  (w : Obelisk.ExteriorField.Port Rat) :
  Obelisk.SharedPorts.cross E F w =
    -2 * ((ObeliskV6.Bridges.ExcitationJoin.elt E).comm (ObeliskV6.Bridges.ExcitationJoin.elt F)).fixPoly w.u w.v
-/
#guard_msgs in
#check ObeliskV6.Bridges.ExcitationJoin.cross_agree

/--
info: 'ObeliskV6.Bridges.ExcitationJoin.sq_comm_eq_resultant' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.ExcitationJoin.sq_comm_eq_resultant

/--
info: ObeliskV6.Bridges.ExcitationJoin.sq_comm_eq_resultant (E F : Obelisk.ExteriorField.Excitation Rat) :
  ((ObeliskV6.Bridges.ExcitationJoin.elt E).comm (ObeliskV6.Bridges.ExcitationJoin.elt F)).sq =
    Obelisk.SharedPorts.resultant E F
-/
#guard_msgs in
#check ObeliskV6.Bridges.ExcitationJoin.sq_comm_eq_resultant

/--
info: 'ObeliskV6.Bridges.ExcitationJoin.trichotomy_agree' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.ExcitationJoin.trichotomy_agree

/--
info: ObeliskV6.Bridges.ExcitationJoin.trichotomy_agree (E F : Obelisk.ExteriorField.Excitation Rat) :
  (Obelisk.SharedPorts.Shares E F ↔
      ((ObeliskV6.Bridges.ExcitationJoin.elt E).comm (ObeliskV6.Bridges.ExcitationJoin.elt F)).sq = 0) ∧
    (Obelisk.SharedPorts.Linked E F ↔
        ((ObeliskV6.Bridges.ExcitationJoin.elt E).comm (ObeliskV6.Bridges.ExcitationJoin.elt F)).sq < 0) ∧
      (0 < Obelisk.SharedPorts.resultant E F ↔
        0 < ((ObeliskV6.Bridges.ExcitationJoin.elt E).comm (ObeliskV6.Bridges.ExcitationJoin.elt F)).sq)
-/
#guard_msgs in
#check ObeliskV6.Bridges.ExcitationJoin.trichotomy_agree

/--
info: 'ObeliskV6.Bridges.ExcitationJoin.distinctions_agree' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.ExcitationJoin.distinctions_agree

/--
info: ObeliskV6.Bridges.ExcitationJoin.distinctions_agree :
  Obelisk.SharedPorts.Linked Obelisk.Distinctions.isPair Obelisk.Distinctions.bothPair ∧
    ((ObeliskV6.Bridges.ExcitationJoin.elt Obelisk.Distinctions.isPair).comm
            (ObeliskV6.Bridges.ExcitationJoin.elt Obelisk.Distinctions.bothPair)).sq <
        0 ∧
      (ObeliskV6.Forms.PortCrossRatio.Xt.comm ObeliskV6.Forms.PortCrossRatio.Zt).sq < 0
-/
#guard_msgs in
#check ObeliskV6.Bridges.ExcitationJoin.distinctions_agree

/--
info: 'ObeliskV6.Bridges.ExcitationJoin.resultant_crossRatio' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.ExcitationJoin.resultant_crossRatio

/--
info: ObeliskV6.Bridges.ExcitationJoin.resultant_crossRatio (P Q R S : Rat × Rat)
  (hd : ObeliskV6.Forms.HarmonicQuadruple.bracket P S * ObeliskV6.Forms.HarmonicQuadruple.bracket Q R ≠ 0) :
  Obelisk.SharedPorts.resultant { p := { u := P.fst, v := P.snd }, q := { u := Q.fst, v := Q.snd } }
      { p := { u := R.fst, v := R.snd }, q := { u := S.fst, v := S.snd } } =
    ObeliskV6.Forms.PortCrossRatio.crossRatio P Q R S *
      (ObeliskV6.Forms.HarmonicQuadruple.bracket P S * ObeliskV6.Forms.HarmonicQuadruple.bracket Q R *
        (ObeliskV6.Forms.HarmonicQuadruple.bracket P S * ObeliskV6.Forms.HarmonicQuadruple.bracket Q R))
-/
#guard_msgs in
#check ObeliskV6.Bridges.ExcitationJoin.resultant_crossRatio

/--
info: 'ObeliskV6.Bridges.ExcitationJoin.sign_mul_sq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.ExcitationJoin.sign_mul_sq

/--
info: ObeliskV6.Bridges.ExcitationJoin.sign_mul_sq (x D : Rat) (hD : D ≠ 0) :
  (x * (D * D) < 0 ↔ x < 0) ∧ (0 < x * (D * D) ↔ 0 < x)
-/
#guard_msgs in
#check ObeliskV6.Bridges.ExcitationJoin.sign_mul_sq

/--
info: 'ObeliskV6.Bridges.ExcitationJoin.commutator_trichotomy' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.ExcitationJoin.commutator_trichotomy

/--
info: ObeliskV6.Bridges.ExcitationJoin.commutator_trichotomy (P Q R S : Rat × Rat)
  (hd : ObeliskV6.Forms.HarmonicQuadruple.bracket P S * ObeliskV6.Forms.HarmonicQuadruple.bracket Q R ≠ 0) :
  (((ObeliskV6.Forms.PortCrossRatio.portElt P Q).comm (ObeliskV6.Forms.PortCrossRatio.portElt R S)).sq < 0 ↔
      ObeliskV6.Forms.PortCrossRatio.crossRatio P Q R S < 0) ∧
    (0 < ((ObeliskV6.Forms.PortCrossRatio.portElt P Q).comm (ObeliskV6.Forms.PortCrossRatio.portElt R S)).sq ↔
      0 < ObeliskV6.Forms.PortCrossRatio.crossRatio P Q R S)
-/
#guard_msgs in
#check ObeliskV6.Bridges.ExcitationJoin.commutator_trichotomy

/--
info: 'ObeliskV6.Bridges.ExcitationJoin.mul_neg_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.ExcitationJoin.mul_neg_iff

/--
info: ObeliskV6.Bridges.ExcitationJoin.mul_neg_iff (a b : Rat) : a * b < 0 ↔ a < 0 ∧ 0 < b ∨ 0 < a ∧ b < 0
-/
#guard_msgs in
#check ObeliskV6.Bridges.ExcitationJoin.mul_neg_iff

/--
info: 'ObeliskV6.Bridges.ExcitationJoin.between_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.ExcitationJoin.between_iff

/--
info: ObeliskV6.Bridges.ExcitationJoin.between_iff (p q x : Rat) (hpq : p < q) : (p - x) * (q - x) < 0 ↔ p < x ∧ x < q
-/
#guard_msgs in
#check ObeliskV6.Bridges.ExcitationJoin.between_iff

/--
info: 'ObeliskV6.Bridges.ExcitationJoin.interleave_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.ExcitationJoin.interleave_iff

/--
info: ObeliskV6.Bridges.ExcitationJoin.interleave_iff (p q r s : Rat) (hpq : p < q) (hr1 : r ≠ p) (hr2 : r ≠ q) (hs1 : s ≠ p)
  (hs2 : s ≠ q) :
  ObeliskV6.Forms.PortCrossRatio.crossRatio (p, 1) (q, 1) (r, 1) (s, 1) < 0 ↔
    (p < r ∧ r < q) ∧ ¬(p < s ∧ s < q) ∨ ¬(p < r ∧ r < q) ∧ p < s ∧ s < q
-/
#guard_msgs in
#check ObeliskV6.Bridges.ExcitationJoin.interleave_iff
