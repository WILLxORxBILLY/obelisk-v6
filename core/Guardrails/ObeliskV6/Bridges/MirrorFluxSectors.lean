import ObeliskV6.Bridges.MirrorFluxSectors

/-! # Guard entries for `ObeliskV6.Bridges.MirrorFluxSectors`. See `Guardrails.lean` for the rules. -/

set_option pp.funBinderTypes true
set_option pp.coercions.types true

/-! ## ObeliskV6.Bridges.MirrorFluxSectors — `core/ObeliskV6/Bridges/MirrorFluxSectors.lean` -/

/--
info: def ObeliskV6.Bridges.MirrorFluxSectors.insertFlux : ObeliskV6.Bridges.MirrorExtension.D →
  ObeliskV6.Bridges.MirrorExtension.D →
    ObeliskV6.Bridges.MirrorExtension.D → ObeliskV6.Bridges.MirrorExtension.D → Int :=
fun (g a b c : ObeliskV6.Bridges.MirrorExtension.D) =>
  ObeliskV6.Bridges.MirrorTwoCategory.pt g a b c - ObeliskV6.Bridges.MirrorTwoCategory.pt a g b c +
      ObeliskV6.Bridges.MirrorTwoCategory.pt a b g c -
    ObeliskV6.Bridges.MirrorTwoCategory.pt a b c g
-/
#guard_msgs in
#print ObeliskV6.Bridges.MirrorFluxSectors.insertFlux

/--
info: def ObeliskV6.Bridges.MirrorFluxSectors.cent : ObeliskV6.Bridges.MirrorExtension.D →
  List ObeliskV6.Bridges.MirrorExtension.D :=
fun (g : ObeliskV6.Bridges.MirrorExtension.D) =>
  List.filter
    (fun (a : ObeliskV6.Bridges.MirrorExtension.D) =>
      ObeliskV6.Bridges.MirrorExtension.mul g a == ObeliskV6.Bridges.MirrorExtension.mul a g)
    ObeliskV6.Bridges.MirrorExtension.allD
-/
#guard_msgs in
#print ObeliskV6.Bridges.MirrorFluxSectors.cent

/--
info: def ObeliskV6.Bridges.MirrorFluxSectors.detects : ObeliskV6.Bridges.MirrorExtension.D → Bool :=
fun (g : ObeliskV6.Bridges.MirrorExtension.D) => !g.snd && (g.fst.fst || g.fst.snd)
-/
#guard_msgs in
#print ObeliskV6.Bridges.MirrorFluxSectors.detects

/--
info: def ObeliskV6.Bridges.MirrorFluxSectors.trivial : ObeliskV6.Bridges.MirrorExtension.D → Prop :=
fun (g : ObeliskV6.Bridges.MirrorExtension.D) =>
  ∃ (B : ObeliskV6.Bridges.MirrorExtension.D → ObeliskV6.Bridges.MirrorExtension.D → Rat),
    ∀ (a : ObeliskV6.Bridges.MirrorExtension.D),
      a ∈ ObeliskV6.Bridges.MirrorFluxSectors.cent g →
        ∀ (b : ObeliskV6.Bridges.MirrorExtension.D),
          b ∈ ObeliskV6.Bridges.MirrorFluxSectors.cent g →
            ∀ (c : ObeliskV6.Bridges.MirrorExtension.D),
              c ∈ ObeliskV6.Bridges.MirrorFluxSectors.cent g →
                ∃ (n : Int),
                  (↑(ObeliskV6.Bridges.MirrorFluxSectors.insertFlux g a b c) : Rat) / 2 -
                      ObeliskV6.Bridges.MirrorFlux.cob B a b c =
                    (↑n : Rat)
-/
#guard_msgs in
#print ObeliskV6.Bridges.MirrorFluxSectors.trivial

/--
info: 'ObeliskV6.Bridges.MirrorFluxSectors.cocycle' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.MirrorFluxSectors.cocycle

/--
info: ObeliskV6.Bridges.MirrorFluxSectors.cocycle (g a b c d : ObeliskV6.Bridges.MirrorExtension.D)
  (ha : a ∈ ObeliskV6.Bridges.MirrorFluxSectors.cent g) (hb : b ∈ ObeliskV6.Bridges.MirrorFluxSectors.cent g)
  (hc : c ∈ ObeliskV6.Bridges.MirrorFluxSectors.cent g) (hd : d ∈ ObeliskV6.Bridges.MirrorFluxSectors.cent g) :
  ObeliskV6.Bridges.MirrorExtension.d4 (ObeliskV6.Bridges.MirrorFluxSectors.insertFlux g) a b c d % 2 = 0
-/
#guard_msgs in
#check ObeliskV6.Bridges.MirrorFluxSectors.cocycle

/--
info: 'ObeliskV6.Bridges.MirrorFluxSectors.zero_cochain' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.MirrorFluxSectors.zero_cochain

/--
info: ObeliskV6.Bridges.MirrorFluxSectors.zero_cochain (g : ObeliskV6.Bridges.MirrorExtension.D)
  (hg : ObeliskV6.Bridges.MirrorFluxSectors.detects g = false) (a b c : ObeliskV6.Bridges.MirrorExtension.D)
  (ha : a ∈ ObeliskV6.Bridges.MirrorFluxSectors.cent g) (hb : b ∈ ObeliskV6.Bridges.MirrorFluxSectors.cent g)
  (hc : c ∈ ObeliskV6.Bridges.MirrorFluxSectors.cent g) : ObeliskV6.Bridges.MirrorFluxSectors.insertFlux g a b c = 0
-/
#guard_msgs in
#check ObeliskV6.Bridges.MirrorFluxSectors.zero_cochain

/--
info: 'ObeliskV6.Bridges.MirrorFluxSectors.trivial_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.MirrorFluxSectors.trivial_iff

/--
info: ObeliskV6.Bridges.MirrorFluxSectors.trivial_iff (g : ObeliskV6.Bridges.MirrorExtension.D) :
  ObeliskV6.Bridges.MirrorFluxSectors.trivial g ↔ ObeliskV6.Bridges.MirrorFluxSectors.detects g = false
-/
#guard_msgs in
#check ObeliskV6.Bridges.MirrorFluxSectors.trivial_iff
