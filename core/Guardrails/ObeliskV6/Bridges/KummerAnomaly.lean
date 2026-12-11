import ObeliskV6.Bridges.KummerAnomaly

/-! # Guard entries for `ObeliskV6.Bridges.KummerAnomaly`. See `Guardrails.lean` for the rules. -/

set_option pp.funBinderTypes true
set_option pp.coercions.types true

/-! ## ObeliskV6.Bridges.KummerAnomaly — `core/ObeliskV6/Bridges/KummerAnomaly.lean` -/

/--
info: def ObeliskV6.Bridges.KummerAnomaly.Itil : ObeliskV6.Bridges.QuaternionClass.Twisted.E → Int :=
fun (g : ObeliskV6.Bridges.QuaternionClass.Twisted.E) => (↑((↑g : Nat) % 4) : Int)
-/
#guard_msgs in
#print ObeliskV6.Bridges.KummerAnomaly.Itil

/--
info: def ObeliskV6.Bridges.KummerAnomaly.sgnb : ObeliskV6.Bridges.QuaternionClass.Twisted.E → Int :=
fun (g : ObeliskV6.Bridges.QuaternionClass.Twisted.E) => if (↑g : Nat) / 4 % 2 = 0 then 1 else -1
-/
#guard_msgs in
#print ObeliskV6.Bridges.KummerAnomaly.sgnb

/--
info: def ObeliskV6.Bridges.KummerAnomaly.Wnum : ObeliskV6.Bridges.QuaternionClass.Twisted.E →
  ObeliskV6.Bridges.QuaternionClass.Twisted.E → Int :=
fun (g h : ObeliskV6.Bridges.QuaternionClass.Twisted.E) =>
  ObeliskV6.Bridges.KummerAnomaly.sgnb g * ObeliskV6.Bridges.KummerAnomaly.Itil h -
      ObeliskV6.Bridges.KummerAnomaly.Itil (ObeliskV6.Bridges.QuaternionClass.Twisted.emul g h) +
    ObeliskV6.Bridges.KummerAnomaly.Itil g
-/
#guard_msgs in
#print ObeliskV6.Bridges.KummerAnomaly.Wnum

/--
info: def ObeliskV6.Bridges.KummerAnomaly.W : ObeliskV6.Bridges.QuaternionClass.Twisted.E →
  ObeliskV6.Bridges.QuaternionClass.Twisted.E → Int :=
fun (g h : ObeliskV6.Bridges.QuaternionClass.Twisted.E) => ObeliskV6.Bridges.KummerAnomaly.Wnum g h / 4
-/
#guard_msgs in
#print ObeliskV6.Bridges.KummerAnomaly.W

/--
info: 'ObeliskV6.Bridges.KummerAnomaly.W_integral' does not depend on any axioms
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.KummerAnomaly.W_integral

/--
info: ObeliskV6.Bridges.KummerAnomaly.W_integral (g h : ObeliskV6.Bridges.QuaternionClass.Twisted.E) :
  ObeliskV6.Bridges.KummerAnomaly.Wnum g h % 4 = 0
-/
#guard_msgs in
#check ObeliskV6.Bridges.KummerAnomaly.W_integral

/--
info: 'ObeliskV6.Bridges.KummerAnomaly.carry_is_nu' does not depend on any axioms
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.KummerAnomaly.carry_is_nu

/--
info: ObeliskV6.Bridges.KummerAnomaly.carry_is_nu (g h : ObeliskV6.Bridges.QuaternionClass.Twisted.E) :
  (ObeliskV6.Bridges.KummerAnomaly.W g h - (↑(ObeliskV6.Bridges.QuaternionClass.Twisted.ν g h) : Int)) % 2 = 0
-/
#guard_msgs in
#check ObeliskV6.Bridges.KummerAnomaly.carry_is_nu

/--
info: 'ObeliskV6.Bridges.KummerAnomaly.kummer_anomaly' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.KummerAnomaly.kummer_anomaly

/--
info: ObeliskV6.Bridges.KummerAnomaly.kummer_anomaly (g h k : ObeliskV6.Bridges.QuaternionClass.Twisted.E) :
  ∃ (m : Int),
    (↑(↑(ObeliskV6.Bridges.QuaternionClass.Twisted.α g) : Int) : Rat) *
            (↑(ObeliskV6.Bridges.KummerAnomaly.W h k) : Rat) /
          2 -
        ObeliskV6.Bridges.QuaternionClass.half ObeliskV6.Bridges.QuaternionClass.Twisted.c3 g h k =
      (↑m : Rat)
-/
#guard_msgs in
#check ObeliskV6.Bridges.KummerAnomaly.kummer_anomaly

/--
info: 'ObeliskV6.Bridges.KummerAnomaly.kummer_not_coboundary' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.KummerAnomaly.kummer_not_coboundary

/--
info: ObeliskV6.Bridges.KummerAnomaly.kummer_not_coboundary :
  ¬∃ (η : ObeliskV6.Bridges.QuaternionClass.Twisted.E → ObeliskV6.Bridges.QuaternionClass.Twisted.E → Rat),
      ∀ (g h k : ObeliskV6.Bridges.QuaternionClass.Twisted.E),
        ∃ (m : Int),
          (↑(↑(ObeliskV6.Bridges.QuaternionClass.Twisted.α g) : Int) : Rat) *
                  (↑(ObeliskV6.Bridges.KummerAnomaly.W h k) : Rat) /
                2 -
              ObeliskV6.Bridges.QuaternionClass.δ2 ObeliskV6.Bridges.QuaternionClass.Twisted.emul
                ObeliskV6.Bridges.QuaternionClass.Twisted.sgα η g h k =
            (↑m : Rat)
-/
#guard_msgs in
#check ObeliskV6.Bridges.KummerAnomaly.kummer_not_coboundary

/--
info: 'ObeliskV6.Bridges.KummerAnomaly.kummer_abelian_blind' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.KummerAnomaly.kummer_abelian_blind

/--
info: ObeliskV6.Bridges.KummerAnomaly.kummer_abelian_blind (A : ObeliskV6.Bridges.QuaternionClass.Twisted.E → Bool)
  (hA :
    ∀ (a b : ObeliskV6.Bridges.QuaternionClass.Twisted.E),
      A a = true →
        A b = true →
          ObeliskV6.Bridges.QuaternionClass.Twisted.emul a b = ObeliskV6.Bridges.QuaternionClass.Twisted.emul b a) :
  ∃ (η : ObeliskV6.Bridges.QuaternionClass.Twisted.E → ObeliskV6.Bridges.QuaternionClass.Twisted.E → Rat),
    ∀ (g h k : ObeliskV6.Bridges.QuaternionClass.Twisted.E),
      A g = true →
        A h = true →
          A k = true →
            ∃ (m : Int),
              (↑(↑(ObeliskV6.Bridges.QuaternionClass.Twisted.α g) : Int) : Rat) *
                      (↑(ObeliskV6.Bridges.KummerAnomaly.W h k) : Rat) /
                    2 -
                  ObeliskV6.Bridges.QuaternionClass.δ2 ObeliskV6.Bridges.QuaternionClass.Twisted.emul
                    ObeliskV6.Bridges.QuaternionClass.Twisted.sgα η g h k =
                (↑m : Rat)
-/
#guard_msgs in
#check ObeliskV6.Bridges.KummerAnomaly.kummer_abelian_blind

/--
info: def ObeliskV6.Bridges.KummerAnomaly.Galois.toE : ObeliskV6.Forms.CyclotomicCarry.E →
  ObeliskV6.Bridges.QuaternionClass.Twisted.E :=
fun (g : ObeliskV6.Forms.CyclotomicCarry.E) => ⟨4 * (↑g.y : Nat) + (↑g.x : Nat), ⋯⟩
-/
#guard_msgs in
#print ObeliskV6.Bridges.KummerAnomaly.Galois.toE

/--
info: 'ObeliskV6.Bridges.KummerAnomaly.Galois.toE_mul' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.KummerAnomaly.Galois.toE_mul

/--
info: ObeliskV6.Bridges.KummerAnomaly.Galois.toE_mul (a b c d : Fin 4) :
  ObeliskV6.Bridges.KummerAnomaly.Galois.toE ({ x := a, y := b } * { x := c, y := d }) =
    ObeliskV6.Bridges.QuaternionClass.Twisted.emul (ObeliskV6.Bridges.KummerAnomaly.Galois.toE { x := a, y := b })
      (ObeliskV6.Bridges.KummerAnomaly.Galois.toE { x := c, y := d })
-/
#guard_msgs in
#check ObeliskV6.Bridges.KummerAnomaly.Galois.toE_mul

/--
info: 'ObeliskV6.Bridges.KummerAnomaly.Galois.toE_onto' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.KummerAnomaly.Galois.toE_onto

/--
info: ObeliskV6.Bridges.KummerAnomaly.Galois.toE_onto (g : ObeliskV6.Bridges.QuaternionClass.Twisted.E) :
  ∃ (a : Fin 4), ∃ (b : Fin 4), ObeliskV6.Bridges.KummerAnomaly.Galois.toE { x := a, y := b } = g
-/
#guard_msgs in
#check ObeliskV6.Bridges.KummerAnomaly.Galois.toE_onto

/--
info: 'ObeliskV6.Bridges.KummerAnomaly.Galois.carry_matches' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.KummerAnomaly.Galois.carry_matches

/--
info: ObeliskV6.Bridges.KummerAnomaly.Galois.carry_matches (a b c d : Fin 4) :
  ObeliskV6.Forms.CyclotomicCarry.db ObeliskV6.Forms.CyclotomicCarry.bE ObeliskV6.Forms.CyclotomicCarry.Iz
      { x := a, y := b } { x := c, y := d } =
    ObeliskV6.Bridges.KummerAnomaly.Wnum (ObeliskV6.Bridges.KummerAnomaly.Galois.toE { x := a, y := b })
      (ObeliskV6.Bridges.KummerAnomaly.Galois.toE { x := c, y := d })
-/
#guard_msgs in
#check ObeliskV6.Bridges.KummerAnomaly.Galois.carry_matches
