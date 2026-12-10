import Obelisk.Primitives

/-! # Guard entries for `Obelisk.Primitives`. See `Guardrails.lean` for the rules. -/

set_option pp.funBinderTypes true
set_option pp.coercions.types true

/-! ## The locked primitives — `Obelisk/Primitives.lean` -/

/--
info: structure Obelisk.Pt (α Θ : Type) : Type
number of parameters: 2
fields:
  Obelisk.Pt.r : α
  Obelisk.Pt.θ : Θ
  Obelisk.Pt.h : α
constructor:
  Obelisk.Pt.mk {α Θ : Type} (r : α) (θ : Θ) (h : α) : Obelisk.Pt α Θ
-/
#guard_msgs in
#print Obelisk.Pt

/--
info: def Obelisk.apex : {α Θ : Type} → [Lean.Grind.CommRing α] → Θ → Obelisk.Pt α Θ :=
fun {α Θ : Type} [Lean.Grind.CommRing α] (θ : Θ) => { r := 0, θ := θ, h := 1 }
-/
#guard_msgs in
#print Obelisk.apex

/--
info: def Obelisk.InCone : {α Θ : Type} → [Lean.Grind.CommRing α] → [LE α] → Obelisk.Pt α Θ → Prop :=
fun {α Θ : Type} [Lean.Grind.CommRing α] [LE α] (p : Obelisk.Pt α Θ) => 0 ≤ p.h ∧ p.h ≤ 1 ∧ 0 ≤ p.r ∧ p.r ≤ 1 - p.h
-/
#guard_msgs in
#print Obelisk.InCone

/--
info: def Obelisk.InInterior : {α Θ : Type} → [Lean.Grind.CommRing α] → [LE α] → [LT α] → Obelisk.Pt α Θ → Prop :=
fun {α Θ : Type} [Lean.Grind.CommRing α] [LE α] [LT α] (p : Obelisk.Pt α Θ) =>
  0 ≤ p.h ∧ p.h < 1 ∧ 0 ≤ p.r ∧ p.r < 1 - p.h
-/
#guard_msgs in
#print Obelisk.InInterior

/--
info: def Obelisk.InStrictInterior : {α Θ : Type} → [Lean.Grind.CommRing α] → [LE α] → [LT α] → Obelisk.Pt α Θ → Prop :=
fun {α Θ : Type} [Lean.Grind.CommRing α] [LE α] [LT α] (p : Obelisk.Pt α Θ) =>
  0 ≤ p.h ∧ p.h < 1 ∧ 0 < p.r ∧ p.r < 1 - p.h
-/
#guard_msgs in
#print Obelisk.InStrictInterior

/--
info: def Obelisk.OnLateralInterface : {α Θ : Type} → [Lean.Grind.CommRing α] → [LE α] → [LT α] → Obelisk.Pt α Θ → Prop :=
fun {α Θ : Type} [Lean.Grind.CommRing α] [LE α] [LT α] (p : Obelisk.Pt α Θ) => 0 ≤ p.h ∧ p.h < 1 ∧ p.r = 1 - p.h
-/
#guard_msgs in
#print Obelisk.OnLateralInterface

/--
info: def Obelisk.IsExteriorSite : {α Θ : Type} → [Lean.Grind.CommRing α] → [LE α] → [LT α] → Obelisk.Pt α Θ → Prop :=
fun {α Θ : Type} [Lean.Grind.CommRing α] [LE α] [LT α] (p : Obelisk.Pt α Θ) => 0 ≤ p.h ∧ p.h < 1 ∧ 1 - p.h ≤ p.r
-/
#guard_msgs in
#print Obelisk.IsExteriorSite

/--
info: def Obelisk.radialSetpoint : {α Θ : Type} → [Lean.Grind.CommRing α] → Obelisk.Pt α Θ → Obelisk.Pt α Θ :=
fun {α Θ : Type} [Lean.Grind.CommRing α] (p : Obelisk.Pt α Θ) => { r := 1 - p.h, θ := p.θ, h := p.h }
-/
#guard_msgs in
#print Obelisk.radialSetpoint

/--
info: def Obelisk.verticalSetpoint : {α Θ : Type} → [Lean.Grind.CommRing α] → Obelisk.Pt α Θ → Obelisk.Pt α Θ :=
fun {α Θ : Type} [Lean.Grind.CommRing α] (p : Obelisk.Pt α Θ) => { r := p.r, θ := p.θ, h := 1 - p.r }
-/
#guard_msgs in
#print Obelisk.verticalSetpoint

/--
info: def Obelisk.TwoSetpointAdmissible : {α Θ : Type} → [Lean.Grind.CommRing α] → [LE α] → Obelisk.Pt α Θ → Prop :=
fun {α Θ : Type} [Lean.Grind.CommRing α] [LE α] (p : Obelisk.Pt α Θ) =>
  Obelisk.InCone (Obelisk.radialSetpoint p) ∧ Obelisk.InCone (Obelisk.verticalSetpoint p)
-/
#guard_msgs in
#print Obelisk.TwoSetpointAdmissible

/--
info: def Obelisk.IsCell : {α Θ : Type} → [Lean.Grind.CommRing α] → [LE α] → [LT α] → Obelisk.Pt α Θ → Prop :=
fun {α Θ : Type} [Lean.Grind.CommRing α] [LE α] [LT α] (p : Obelisk.Pt α Θ) =>
  Obelisk.IsExteriorSite p ∧ Obelisk.TwoSetpointAdmissible p
-/
#guard_msgs in
#print Obelisk.IsCell

/--
info: def Obelisk.sampleCell : Obelisk.Pt Rat Unit :=
{ r := 3 / 4, θ := (), h := 1 / 2 }
-/
#guard_msgs in
#print Obelisk.sampleCell

/--
info: def Obelisk.sampleInterfacePt : Obelisk.Pt Rat Unit :=
{ r := 1 / 2, θ := (), h := 1 / 2 }
-/
#guard_msgs in
#print Obelisk.sampleInterfacePt

/--
info: def Obelisk.sampleInteriorPt : Obelisk.Pt Rat Unit :=
{ r := 1 / 2, θ := (), h := 1 / 4 }
-/
#guard_msgs in
#print Obelisk.sampleInteriorPt

/--
info: 'Obelisk.isCell_nonempty' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.isCell_nonempty

/--
info: Obelisk.isCell_nonempty : ∃ (p : Obelisk.Pt Rat Unit), Obelisk.IsCell p
-/
#guard_msgs in
#check Obelisk.isCell_nonempty

/--
info: 'Obelisk.lateralInterface_nonempty' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.lateralInterface_nonempty

/--
info: Obelisk.lateralInterface_nonempty : ∃ (p : Obelisk.Pt Rat Unit), Obelisk.OnLateralInterface p
-/
#guard_msgs in
#check Obelisk.lateralInterface_nonempty

/--
info: 'Obelisk.strictInterior_nonempty' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.strictInterior_nonempty

/--
info: Obelisk.strictInterior_nonempty : ∃ (p : Obelisk.Pt Rat Unit), Obelisk.InStrictInterior p
-/
#guard_msgs in
#check Obelisk.strictInterior_nonempty
