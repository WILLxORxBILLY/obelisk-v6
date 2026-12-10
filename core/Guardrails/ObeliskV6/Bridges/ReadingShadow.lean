import ObeliskV6.Bridges.ReadingShadow

/-! # Guard entries for `ObeliskV6.Bridges.ReadingShadow`. See `Guardrails.lean` for the rules. -/

set_option pp.funBinderTypes true
set_option pp.coercions.types true

/-! ## ObeliskV6.Bridges.ReadingShadow — `core/ObeliskV6/Bridges/ReadingShadow.lean` -/

/--
info: def ObeliskV6.Bridges.ReadingShadow.perm : ObeliskV6.Forms.HarmonicQuadruple.M2 Rat → Rat :=
fun (M : ObeliskV6.Forms.HarmonicQuadruple.M2 Rat) => M.a * M.d + M.b * M.c
-/
#guard_msgs in
#print ObeliskV6.Bridges.ReadingShadow.perm

/--
info: 'ObeliskV6.Bridges.ReadingShadow.fix_e0' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.ReadingShadow.fix_e0

/--
info: ObeliskV6.Bridges.ReadingShadow.fix_e0 (A : ObeliskV6.Forms.Traceless.Traceless) : A.fixPoly 1 0 = A.c
-/
#guard_msgs in
#check ObeliskV6.Bridges.ReadingShadow.fix_e0

/--
info: 'ObeliskV6.Bridges.ReadingShadow.fix_e1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.ReadingShadow.fix_e1

/--
info: ObeliskV6.Bridges.ReadingShadow.fix_e1 (A : ObeliskV6.Forms.Traceless.Traceless) : A.fixPoly 0 1 = -A.b
-/
#guard_msgs in
#check ObeliskV6.Bridges.ReadingShadow.fix_e1

/--
info: 'ObeliskV6.Bridges.ReadingShadow.perm_flow' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.ReadingShadow.perm_flow

/--
info: ObeliskV6.Bridges.ReadingShadow.perm_flow (A : ObeliskV6.Forms.Traceless.Traceless) (p q : Rat) :
  ObeliskV6.Bridges.ReadingShadow.perm (ObeliskV6.Bridges.FlowShadow.flow A p q) =
    p * p - A.sq * q * q - 2 * (q * q) * (A.fixPoly 1 0 * A.fixPoly 0 1)
-/
#guard_msgs in
#check ObeliskV6.Bridges.ReadingShadow.perm_flow

/--
info: 'ObeliskV6.Bridges.ReadingShadow.perm_flow_conic' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.ReadingShadow.perm_flow_conic

/--
info: ObeliskV6.Bridges.ReadingShadow.perm_flow_conic (A : ObeliskV6.Forms.Traceless.Traceless) (p q : Rat)
  (h : p * p - A.sq * q * q = 1) :
  ObeliskV6.Bridges.ReadingShadow.perm (ObeliskV6.Bridges.FlowShadow.flow A p q) =
    1 - 2 * (q * q) * (A.fixPoly 1 0 * A.fixPoly 0 1)
-/
#guard_msgs in
#check ObeliskV6.Bridges.ReadingShadow.perm_flow_conic

/--
info: 'ObeliskV6.Bridges.ReadingShadow.never_singular' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.ReadingShadow.never_singular

/--
info: ObeliskV6.Bridges.ReadingShadow.never_singular (A : ObeliskV6.Forms.Traceless.Traceless)
  (hF : A.fixPoly 1 0 * A.fixPoly 0 1 ≤ 0) (p q : Rat) (h : p * p - A.sq * q * q = 1) :
  1 ≤ ObeliskV6.Bridges.ReadingShadow.perm (ObeliskV6.Bridges.FlowShadow.flow A p q)
-/
#guard_msgs in
#check ObeliskV6.Bridges.ReadingShadow.never_singular

/--
info: 'ObeliskV6.Bridges.ReadingShadow.singular_exactly_at' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.ReadingShadow.singular_exactly_at

/--
info: ObeliskV6.Bridges.ReadingShadow.singular_exactly_at (A : ObeliskV6.Forms.Traceless.Traceless) (p q : Rat)
  (h : p * p - A.sq * q * q = 1) :
  ObeliskV6.Bridges.ReadingShadow.perm (ObeliskV6.Bridges.FlowShadow.flow A p q) = 0 ↔
    2 * (q * q) * (A.fixPoly 1 0 * A.fixPoly 0 1) = 1
-/
#guard_msgs in
#check ObeliskV6.Bridges.ReadingShadow.singular_exactly_at

/--
info: 'ObeliskV6.Bridges.ReadingShadow.colNorm_ne' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.ReadingShadow.colNorm_ne

/--
info: ObeliskV6.Bridges.ReadingShadow.colNorm_ne (M : ObeliskV6.Forms.HarmonicQuadruple.M2 Rat)
  (hM : ObeliskV6.Bridges.FlowShadow.det M ≠ 0) (j : Nat) (hj : j < 2) : ObeliskV6.Bridges.FlowShadow.colNorm M j ≠ 0
-/
#guard_msgs in
#check ObeliskV6.Bridges.ReadingShadow.colNorm_ne

/--
info: 'ObeliskV6.Bridges.ReadingShadow.shadow_singular_of_perm' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.ReadingShadow.shadow_singular_of_perm

/--
info: ObeliskV6.Bridges.ReadingShadow.shadow_singular_of_perm (M : ObeliskV6.Forms.HarmonicQuadruple.M2 Rat)
  (hM : ObeliskV6.Bridges.FlowShadow.det M ≠ 0) (hp : ObeliskV6.Bridges.ReadingShadow.perm M = 0) :
  ObeliskV6.Bridges.FlowShadow.shadowM M 0 0 = ObeliskV6.Bridges.FlowShadow.shadowM M 0 1 ∧
    ObeliskV6.Bridges.FlowShadow.shadowM M 1 0 = ObeliskV6.Bridges.FlowShadow.shadowM M 1 1
-/
#guard_msgs in
#check ObeliskV6.Bridges.ReadingShadow.shadow_singular_of_perm

/--
info: 'ObeliskV6.Bridges.ReadingShadow.shadow_regular_of_perm' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.ReadingShadow.shadow_regular_of_perm

/--
info: ObeliskV6.Bridges.ReadingShadow.shadow_regular_of_perm (M : ObeliskV6.Forms.HarmonicQuadruple.M2 Rat)
  (hM : ObeliskV6.Bridges.FlowShadow.det M ≠ 0) (hp : ObeliskV6.Bridges.ReadingShadow.perm M ≠ 0) :
  ObeliskV6.Bridges.FlowShadow.shadowM M 0 0 ≠ ObeliskV6.Bridges.FlowShadow.shadowM M 0 1
-/
#guard_msgs in
#check ObeliskV6.Bridges.ReadingShadow.shadow_regular_of_perm

/--
info: 'ObeliskV6.Bridges.ReadingShadow.fails_across' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.ReadingShadow.fails_across

/--
info: ObeliskV6.Bridges.ReadingShadow.fails_across (M₁ M₂ : ObeliskV6.Forms.HarmonicQuadruple.M2 Rat)
  (h₁ : ObeliskV6.Bridges.FlowShadow.det M₁ ≠ 0) (h₂ : ObeliskV6.Bridges.FlowShadow.det M₂ ≠ 0)
  (hp₁ : ObeliskV6.Bridges.ReadingShadow.perm M₁ = 0) (hp₂ : ObeliskV6.Bridges.ReadingShadow.perm M₂ ≠ 0) :
  ¬∃ (K : Obelisk.Readings.Dynamics.ChanceTable),
      Obelisk.Readings.Dynamics.Joins 2 K (ObeliskV6.Bridges.FlowShadow.shadowM M₁)
        (ObeliskV6.Bridges.FlowShadow.shadowM M₂)
-/
#guard_msgs in
#check ObeliskV6.Bridges.ReadingShadow.fails_across

/--
info: 'ObeliskV6.Bridges.ReadingShadow.det_flow_conic' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.ReadingShadow.det_flow_conic

/--
info: ObeliskV6.Bridges.ReadingShadow.det_flow_conic (A : ObeliskV6.Forms.Traceless.Traceless) (p q : Rat)
  (h : p * p - A.sq * q * q = 1) : ObeliskV6.Bridges.FlowShadow.det (ObeliskV6.Bridges.FlowShadow.flow A p q) ≠ 0
-/
#guard_msgs in
#check ObeliskV6.Bridges.ReadingShadow.det_flow_conic

/--
info: 'ObeliskV6.Bridges.ReadingShadow.sign_is_cross_ratio' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.ReadingShadow.sign_is_cross_ratio

/--
info: ObeliskV6.Bridges.ReadingShadow.sign_is_cross_ratio (P Q : Rat × Rat)
  (hD : ObeliskV6.Forms.HarmonicQuadruple.bracket (1, 0) Q * ObeliskV6.Forms.HarmonicQuadruple.bracket (0, 1) P ≠ 0) :
  (ObeliskV6.Forms.PortCrossRatio.portElt P Q).fixPoly 1 0 * (ObeliskV6.Forms.PortCrossRatio.portElt P Q).fixPoly 0 1 =
    ObeliskV6.Forms.PortCrossRatio.crossRatio (1, 0) (0, 1) P Q *
      (ObeliskV6.Forms.HarmonicQuadruple.bracket (1, 0) Q * ObeliskV6.Forms.HarmonicQuadruple.bracket (0, 1) P *
        (ObeliskV6.Forms.HarmonicQuadruple.bracket (1, 0) Q * ObeliskV6.Forms.HarmonicQuadruple.bracket (0, 1) P))
-/
#guard_msgs in
#check ObeliskV6.Bridges.ReadingShadow.sign_is_cross_ratio

/--
info: 'ObeliskV6.Bridges.ReadingShadow.interior_reached' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.ReadingShadow.interior_reached

/--
info: ObeliskV6.Bridges.ReadingShadow.interior_reached (A : ObeliskV6.Forms.Traceless.Traceless) (hA : A.sq < 0) :
  0 < A.fixPoly 1 0 * A.fixPoly 0 1 ∧
    ∃ (P2 : Rat), ∃ (Q2 : Rat), 0 ≤ P2 ∧ 0 < Q2 ∧ P2 - A.sq * Q2 = 1 ∧ 2 * Q2 * (A.fixPoly 1 0 * A.fixPoly 0 1) = 1
-/
#guard_msgs in
#check ObeliskV6.Bridges.ReadingShadow.interior_reached

/--
info: 'ObeliskV6.Bridges.ReadingShadow.exterior_reached' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.ReadingShadow.exterior_reached

/--
info: ObeliskV6.Bridges.ReadingShadow.exterior_reached (A : ObeliskV6.Forms.Traceless.Traceless) (hA : 0 < A.sq)
  (hF : 0 < A.fixPoly 1 0 * A.fixPoly 0 1) :
  ∃ (P2 : Rat), ∃ (Q2 : Rat), 1 ≤ P2 ∧ 0 < Q2 ∧ P2 - A.sq * Q2 = 1 ∧ 2 * Q2 * (A.fixPoly 1 0 * A.fixPoly 0 1) = 1
-/
#guard_msgs in
#check ObeliskV6.Bridges.ReadingShadow.exterior_reached

/--
info: 'ObeliskV6.Bridges.ReadingShadow.boundary_reading' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.ReadingShadow.boundary_reading

/--
info: ObeliskV6.Bridges.ReadingShadow.boundary_reading (A : ObeliskV6.Forms.Traceless.Traceless) (h : A.sq = 0) :
  A.fixPoly 1 0 * A.fixPoly 0 1 = A.a * A.a ∧
    (A.a = 0 →
        ∀ (p q : Rat),
          p * p - A.sq * q * q = 1 →
            1 ≤ ObeliskV6.Bridges.ReadingShadow.perm (ObeliskV6.Bridges.FlowShadow.flow A p q)) ∧
      (A.a ≠ 0 →
        ∀ (q : Rat),
          ObeliskV6.Bridges.ReadingShadow.perm (ObeliskV6.Bridges.FlowShadow.flow A 1 q) = 0 ↔
            2 * (q * q) * (A.a * A.a) = 1)
-/
#guard_msgs in
#check ObeliskV6.Bridges.ReadingShadow.boundary_reading
