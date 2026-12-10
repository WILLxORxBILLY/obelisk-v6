import Obelisk.Readings.MirrorQuotient

/-! # Guard entries for `Obelisk.Readings.MirrorQuotient`. See `Guardrails.lean` for the rules. -/

set_option pp.funBinderTypes true
set_option pp.coercions.types true

/-! ## `Obelisk/Readings/MirrorQuotient.lean` -/

/--
info: def Obelisk.siteReading : {H α : Type} → [Lean.Grind.CommRing α] → (H → α) → Obelisk.State H α → α :=
fun {H α : Type} [Lean.Grind.CommRing α] (test : H → α) (s : Obelisk.State H α) =>
  List.foldr (fun (e : H × α) (acc : α) => e.snd * test e.fst + acc) 0 s
-/
#guard_msgs in
#print Obelisk.siteReading

/--
info: def Obelisk.transfer : {H α : Type} → [Lean.Grind.CommRing α] → H → H → α → Obelisk.State H α → Obelisk.State H α :=
fun {H α : Type} [Lean.Grind.CommRing α] (p q : H) (a : α) (s : Obelisk.State H α) => (p, -a) :: (q, a) :: s
-/
#guard_msgs in
#print Obelisk.transfer

/--
info: 'Obelisk.siteReading_transfer' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.siteReading_transfer

/--
info: Obelisk.siteReading_transfer {H α : Type} [Lean.Grind.CommRing α] (test : H → α) (p q : H) (a : α)
  (s : Obelisk.State H α) :
  Obelisk.siteReading test (Obelisk.transfer p q a s) = a * (test q - test p) + Obelisk.siteReading test s
-/
#guard_msgs in
#check Obelisk.siteReading_transfer

/--
info: def Obelisk.MirrorOrbit : (H : Type) →
  {α : Type} → [inst : Lean.Grind.CommRing α] → [inst_1 : LE α] → [Obelisk.Meridional2D H α] → Type :=
fun (H : Type) {α : Type} [Lean.Grind.CommRing α] [LE α] [Obelisk.Meridional2D H α] =>
  Quot fun (p q : H) => q = Obelisk.Meridional2D.partner p
-/
#guard_msgs in
#print Obelisk.MirrorOrbit

/--
info: def Obelisk.mirrorOrbit : {H α : Type} →
  [inst : Lean.Grind.CommRing α] → [inst_1 : LE α] → [inst_2 : Obelisk.Meridional2D H α] → H → Obelisk.MirrorOrbit H :=
fun {H α : Type} [Lean.Grind.CommRing α] [LE α] [Obelisk.Meridional2D H α] (p : H) =>
  Quot.mk (fun (p q : H) => q = Obelisk.Meridional2D.partner p) p
-/
#guard_msgs in
#print Obelisk.mirrorOrbit

/--
info: 'Obelisk.mirror_transfer_iff_factors' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.mirror_transfer_iff_factors

/--
info: Obelisk.mirror_transfer_iff_factors {H α : Type} [Lean.Grind.CommRing α] [LE α] [Obelisk.Meridional2D H α]
  (test : H → α) :
  (∀ (p : H) (a : α) (s : Obelisk.State H α),
      Obelisk.siteReading test (Obelisk.transfer p (Obelisk.Meridional2D.partner p) a s) = Obelisk.siteReading test s) ↔
    ∃ (f : Obelisk.MirrorOrbit H → α), ∀ (p : H), test p = f (Obelisk.mirrorOrbit p)
-/
#guard_msgs in
#check Obelisk.mirror_transfer_iff_factors

/--
info: def Obelisk.orbitPairTest : {H α : Type} →
  [inst : Lean.Grind.CommRing α] →
    [inst_1 : LE α] →
      [inst_2 : Obelisk.Meridional2D H α] →
        (test : α → α → α) → (∀ (x y : α), test x y = test y x) → Obelisk.MirrorOrbit H → α :=
fun {H α : Type} [Lean.Grind.CommRing α] [LE α] [Obelisk.Meridional2D H α] (test : α → α → α)
    (hs : ∀ (x y : α), test x y = test y x) =>
  Quot.lift (fun (p : H) => test (Obelisk.PairSpace.depthX p) (Obelisk.PairSpace.depthY p)) ⋯
-/
#guard_msgs in
#print Obelisk.orbitPairTest
