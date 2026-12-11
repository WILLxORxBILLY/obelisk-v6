import ObeliskV6.Bridges.MirrorFlux

/-! # Guard entries for `ObeliskV6.Bridges.MirrorFlux`. See `Guardrails.lean` for the rules. -/

set_option pp.funBinderTypes true
set_option pp.coercions.types true

/-! ## ObeliskV6.Bridges.MirrorFlux — `core/ObeliskV6/Bridges/MirrorFlux.lean` -/

/--
info: def ObeliskV6.Bridges.MirrorFlux.flux : ObeliskV6.Bridges.MirrorExtension.D →
  ObeliskV6.Bridges.MirrorExtension.D → ObeliskV6.Bridges.MirrorExtension.D → Int :=
fun (a b c : ObeliskV6.Bridges.MirrorExtension.D) =>
  ObeliskV6.Bridges.MirrorTwoCategory.pt ObeliskV6.Bridges.MirrorFlux.z✝ a b c -
        ObeliskV6.Bridges.MirrorTwoCategory.pt a ObeliskV6.Bridges.MirrorFlux.z✝ b c +
      ObeliskV6.Bridges.MirrorTwoCategory.pt a b ObeliskV6.Bridges.MirrorFlux.z✝ c -
    ObeliskV6.Bridges.MirrorTwoCategory.pt a b c ObeliskV6.Bridges.MirrorFlux.z✝
-/
#guard_msgs in
#print ObeliskV6.Bridges.MirrorFlux.flux

/--
info: 'ObeliskV6.Bridges.MirrorFlux.flux_formula' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.MirrorFlux.flux_formula

/--
info: ObeliskV6.Bridges.MirrorFlux.flux_formula (a b c : ObeliskV6.Bridges.MirrorExtension.D) :
  ObeliskV6.Bridges.MirrorFlux.flux a b c % 2 =
    (ObeliskV6.Bridges.MirrorTwoCategory.x a + ObeliskV6.Bridges.MirrorExtension.bv a.snd) *
          ObeliskV6.Bridges.MirrorTwoCategory.x b *
        ObeliskV6.Bridges.MirrorTwoCategory.x c %
      2
-/
#guard_msgs in
#check ObeliskV6.Bridges.MirrorFlux.flux_formula

/--
info: 'ObeliskV6.Bridges.MirrorFlux.flux_cocycle' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.MirrorFlux.flux_cocycle

/--
info: ObeliskV6.Bridges.MirrorFlux.flux_cocycle (a b c d : ObeliskV6.Bridges.MirrorExtension.D) :
  ObeliskV6.Bridges.MirrorExtension.d4 ObeliskV6.Bridges.MirrorFlux.flux a b c d % 2 = 0
-/
#guard_msgs in
#check ObeliskV6.Bridges.MirrorFlux.flux_cocycle

/--
info: def ObeliskV6.Bridges.MirrorFlux.cob : (ObeliskV6.Bridges.MirrorExtension.D →
    ObeliskV6.Bridges.MirrorExtension.D → Rat) →
  ObeliskV6.Bridges.MirrorExtension.D →
    ObeliskV6.Bridges.MirrorExtension.D → ObeliskV6.Bridges.MirrorExtension.D → Rat :=
fun (B : ObeliskV6.Bridges.MirrorExtension.D → ObeliskV6.Bridges.MirrorExtension.D → Rat)
    (a b c : ObeliskV6.Bridges.MirrorExtension.D) =>
  B b c - B (ObeliskV6.Bridges.MirrorExtension.mul a b) c + B a (ObeliskV6.Bridges.MirrorExtension.mul b c) - B a b
-/
#guard_msgs in
#print ObeliskV6.Bridges.MirrorFlux.cob

/--
info: 'ObeliskV6.Bridges.MirrorFlux.flux_not_coboundary' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.MirrorFlux.flux_not_coboundary

/--
info: ObeliskV6.Bridges.MirrorFlux.flux_not_coboundary :
  ¬∃ (B : ObeliskV6.Bridges.MirrorExtension.D → ObeliskV6.Bridges.MirrorExtension.D → Rat),
      ∀ (a b c : ObeliskV6.Bridges.MirrorExtension.D),
        ∃ (n : Int),
          (↑(ObeliskV6.Bridges.MirrorFlux.flux a b c) : Rat) / 2 - ObeliskV6.Bridges.MirrorFlux.cob B a b c = (↑n : Rat)
-/
#guard_msgs in
#check ObeliskV6.Bridges.MirrorFlux.flux_not_coboundary
