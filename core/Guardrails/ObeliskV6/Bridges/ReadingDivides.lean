import ObeliskV6.Bridges.ReadingDivides

/-! # Guard entries for `ObeliskV6.Bridges.ReadingDivides`. See `Guardrails.lean` for the rules. -/

set_option pp.funBinderTypes true
set_option pp.coercions.types true

/-! ## ObeliskV6.Bridges.ReadingDivides — `core/ObeliskV6/Bridges/ReadingDivides.lean` -/

/--
info: 'ObeliskV6.Bridges.ReadingDivides.nested_divides' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.ReadingDivides.nested_divides

/--
info: ObeliskV6.Bridges.ReadingDivides.nested_divides (S₁ S₂ : Obelisk.Readings.Dynamics.ChanceTable)
  (h₁ : Obelisk.Readings.Dynamics.Stochastic 2 S₁) (h₂ : Obelisk.Readings.Dynamics.Stochastic 2 S₂)
  (hb : S₁ 0 1 ≤ S₂ 0 1) (hba : S₂ 0 1 ≤ S₂ 0 0) (ha : S₂ 0 0 ≤ S₁ 0 0) (hlt : S₁ 0 1 < S₁ 0 0) :
  Obelisk.Readings.Dynamics.DividesFrom 2 S₁ S₂
-/
#guard_msgs in
#check ObeliskV6.Bridges.ReadingDivides.nested_divides

/--
info: structure ObeliskV6.Bridges.ReadingDivides.FlowPt (A : ObeliskV6.Forms.Traceless.Traceless) : Type
number of parameters: 1
fields:
  ObeliskV6.Bridges.ReadingDivides.FlowPt.p : Rat
  ObeliskV6.Bridges.ReadingDivides.FlowPt.q : Rat
  ObeliskV6.Bridges.ReadingDivides.FlowPt.conic : self.p * self.p - A.sq * self.q * self.q = 1
  ObeliskV6.Bridges.ReadingDivides.FlowPt.pos : 0 < self.p
  ObeliskV6.Bridges.ReadingDivides.FlowPt.fwd : 0 ≤ self.q
constructor:
  ObeliskV6.Bridges.ReadingDivides.FlowPt.mk {A : ObeliskV6.Forms.Traceless.Traceless} (p q : Rat)
    (conic : p * p - A.sq * q * q = 1) (pos : 0 < p) (fwd : 0 ≤ q) : ObeliskV6.Bridges.ReadingDivides.FlowPt A
-/
#guard_msgs in
#print ObeliskV6.Bridges.ReadingDivides.FlowPt

/--
info: def ObeliskV6.Bridges.ReadingDivides.shadowAlong : (A : ObeliskV6.Forms.Traceless.Traceless) →
  ObeliskV6.Bridges.ReadingDivides.FlowPt A → Obelisk.Readings.Dynamics.ChanceTable :=
fun (A : ObeliskV6.Forms.Traceless.Traceless) (x : ObeliskV6.Bridges.ReadingDivides.FlowPt A) =>
  ObeliskV6.Bridges.FlowShadow.shadowM (ObeliskV6.Bridges.FlowShadow.flow A x.p x.q)
-/
#guard_msgs in
#print ObeliskV6.Bridges.ReadingDivides.shadowAlong

/--
info: 'ObeliskV6.Bridges.ReadingDivides.xy_pos' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.ReadingDivides.xy_pos

/--
info: ObeliskV6.Bridges.ReadingDivides.xy_pos (A : ObeliskV6.Forms.Traceless.Traceless) (hbc : 0 ≤ A.b * A.c) (p q : Rat)
  (hc : p * p - A.sq * q * q = 1) (hp : 0 < p) :
  0 < p + q * A.a ∧ 0 < p - q * A.a ∧ (p + q * A.a) * (p - q * A.a) = 1 + q * q * (A.b * A.c)
-/
#guard_msgs in
#check ObeliskV6.Bridges.ReadingDivides.xy_pos

/--
info: 'ObeliskV6.Bridges.ReadingDivides.slope_falls' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.ReadingDivides.slope_falls

/--
info: ObeliskV6.Bridges.ReadingDivides.slope_falls (A : ObeliskV6.Forms.Traceless.Traceless)
  (x y : ObeliskV6.Bridges.ReadingDivides.FlowPt A) (h : x ≤ y) : y.p * x.q ≤ x.p * y.q
-/
#guard_msgs in
#check ObeliskV6.Bridges.ReadingDivides.slope_falls

/--
info: 'ObeliskV6.Bridges.ReadingDivides.separated_divisible' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.ReadingDivides.separated_divisible

/--
info: ObeliskV6.Bridges.ReadingDivides.separated_divisible (A : ObeliskV6.Forms.Traceless.Traceless)
  (hF : A.fixPoly 1 0 * A.fixPoly 0 1 ≤ 0) :
  Obelisk.Readings.Dynamics.Divisible 2 (ObeliskV6.Bridges.ReadingDivides.shadowAlong A)
-/
#guard_msgs in
#check ObeliskV6.Bridges.ReadingDivides.separated_divisible

/--
info: 'ObeliskV6.Bridges.ReadingDivides.collapse_fails' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.ReadingDivides.collapse_fails

/--
info: ObeliskV6.Bridges.ReadingDivides.collapse_fails (A : ObeliskV6.Forms.Traceless.Traceless)
  (xc y : ObeliskV6.Bridges.ReadingDivides.FlowPt A) (hc : 2 * (xc.q * xc.q) * (A.fixPoly 1 0 * A.fixPoly 0 1) = 1)
  (hlt : xc.q < y.q) :
  ¬Obelisk.Readings.Dynamics.DividesFrom 2 (ObeliskV6.Bridges.ReadingDivides.shadowAlong A xc)
      (ObeliskV6.Bridges.ReadingDivides.shadowAlong A y)
-/
#guard_msgs in
#check ObeliskV6.Bridges.ReadingDivides.collapse_fails

/--
info: 'ObeliskV6.Bridges.ReadingDivides.one_sided_indivisible' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.ReadingDivides.one_sided_indivisible

/--
info: ObeliskV6.Bridges.ReadingDivides.one_sided_indivisible (A : ObeliskV6.Forms.Traceless.Traceless)
  (xc y : ObeliskV6.Bridges.ReadingDivides.FlowPt A) (hc : 2 * (xc.q * xc.q) * (A.fixPoly 1 0 * A.fixPoly 0 1) = 1)
  (hlt : xc.q < y.q) :
  Obelisk.Readings.Dynamics.Indivisible 2
    (ObeliskV6.Bridges.FlowShadow.proc (ObeliskV6.Bridges.FlowShadow.flow A xc.p xc.q)
      (ObeliskV6.Bridges.FlowShadow.flow A y.p y.q))
-/
#guard_msgs in
#check ObeliskV6.Bridges.ReadingDivides.one_sided_indivisible

/--
info: def ObeliskV6.Bridges.ReadingDivides.FlowPt.double : {A : ObeliskV6.Forms.Traceless.Traceless} →
  ObeliskV6.Bridges.ReadingDivides.FlowPt A → 0 ≤ A.sq → ObeliskV6.Bridges.ReadingDivides.FlowPt A :=
fun {A : ObeliskV6.Forms.Traceless.Traceless} (x : ObeliskV6.Bridges.ReadingDivides.FlowPt A) (hs : 0 ≤ A.sq) =>
  { p := x.p * x.p + A.sq * x.q * x.q, q := 2 * x.p * x.q, conic := ⋯, pos := ⋯, fwd := ⋯ }
-/
#guard_msgs in
#print ObeliskV6.Bridges.ReadingDivides.FlowPt.double

/--
info: 'ObeliskV6.Bridges.ReadingDivides.one_sided_flow_indivisible' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.ReadingDivides.one_sided_flow_indivisible

/--
info: ObeliskV6.Bridges.ReadingDivides.one_sided_flow_indivisible (A : ObeliskV6.Forms.Traceless.Traceless) (hs : 0 ≤ A.sq)
  (xc : ObeliskV6.Bridges.ReadingDivides.FlowPt A) (hc : 2 * (xc.q * xc.q) * (A.fixPoly 1 0 * A.fixPoly 0 1) = 1) :
  Obelisk.Readings.Dynamics.Indivisible 2 (ObeliskV6.Bridges.ReadingDivides.shadowAlong A)
-/
#guard_msgs in
#check ObeliskV6.Bridges.ReadingDivides.one_sided_flow_indivisible

/--
info: 'ObeliskV6.Bridges.ReadingDivides.Ac_divisible' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.ReadingDivides.Ac_divisible

/--
info: ObeliskV6.Bridges.ReadingDivides.Ac_divisible (c : Rat) (hc : 0 ≤ c) :
  Obelisk.Readings.Dynamics.Divisible 2
    (ObeliskV6.Bridges.ReadingDivides.shadowAlong (ObeliskV6.Bridges.FlowShadow.Ac c))
-/
#guard_msgs in
#check ObeliskV6.Bridges.ReadingDivides.Ac_divisible

/--
info: 'ObeliskV6.Bridges.ReadingDivides.Ac_interior_indivisible' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.ReadingDivides.Ac_interior_indivisible

/--
info: ObeliskV6.Bridges.ReadingDivides.Ac_interior_indivisible (c : Rat) (hc : c < 0) :
  ∃ (p : Rat),
    ∃ (q : Rat),
      p * p - c * q * q = 1 ∧
        0 < q ∧
          Obelisk.Readings.Dynamics.Indivisible 2
            (ObeliskV6.Bridges.FlowShadow.proc
              (ObeliskV6.Bridges.FlowShadow.flow (ObeliskV6.Bridges.FlowShadow.Ac c) p q)
              (ObeliskV6.Bridges.FlowShadow.flow (ObeliskV6.Bridges.FlowShadow.Ac c) (-1) 0))
-/
#guard_msgs in
#check ObeliskV6.Bridges.ReadingDivides.Ac_interior_indivisible
